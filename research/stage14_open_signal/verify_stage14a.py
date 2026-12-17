"""End-to-End Local & Live Public-Data Verification Runner for Stage 14A Go/No-Go Gates."""
from __future__ import annotations

import argparse
import copy
import datetime as dt
import json
import math
import time
from pathlib import Path
from typing import Any

import numpy as np
import torch

from .analytic_sim import (
    apply_physical_counterfactual,
    evaluate_weak_component_recovery,
    generate_c5_phase_collision_pairs,
    generate_stress_suite_1000,
    generate_weak_component_suite,
)
from .gated_lora import (
    CacheIdentityKey,
    ConversationSignalSession,
    PrefixLatchedLoRALinear,
    TinyHybridQwen35,
    audit_injected_modules,
    build_causal_gate_mask,
    inject_gated_lora_qwen35,
    modality_gate_context,
)
from .iq_frontend import (
    NUM_RAW_TOKENS,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    TOTAL_PAGE_TOKENS,
    TypedCSIEncoder,
)
from .public_datasets import (
    assign_parent_group_split,
    decode_ci16_le_pages,
    decode_intel_multix_csi_csv,
    decode_sigmf_metadata,
    fetch_public_asset,
    verify_zero_group_overlap,
)


def check_isometry_and_unit_norms(hidden_size: int = 2560) -> dict[str, Any]:
    """Verify FP32 Householder column isometry before & after AdamW gradient step + exact unit feature norms."""
    fe = ReversibleIQFrontend(hidden_size=hidden_size, beta_init=0.5, seed=14001)
    csi_enc = TypedCSIEncoder(hidden_size=hidden_size, beta_init=0.5, seed=14501)

    pre_iso = fe.max_isometry_error()
    pre_csi_iso = csi_enc.csi_proj.isometry_error()

    # Check exact unit feature norms on a batch of mixed signals
    pages, metas, _ = generate_stress_suite_1000(num_pages=16, seed=14001)
    rf, sf, mf = fe.encode_features(pages, metas)
    norm_err_raw = float((rf.norm(dim=-1) - 1.0).abs().max().item())
    norm_err_spec = float((sf.norm(dim=-1) - 1.0).abs().max().item())
    norm_err_meta = float((mf.norm(dim=-1) - 1.0).abs().max().item())

    # Take a real gradient step on all orthogonal projectors and verify Q^T Q = I holds after update
    opt = torch.optim.AdamW(list(fe.parameters()) + list(csi_enc.parameters()), lr=1e-2)
    opt.zero_grad()
    emb = fe(pages[:4], metas[:4])
    dummy_csi = torch.randn((8, 2, 30), dtype=torch.complex64)
    from .iq_frontend import CSIMetadata

    c_emb = csi_enc.encode_csi_tensor(dummy_csi, CSIMetadata(num_antennas=2, num_subcarriers=30, num_packets=8))
    loss = (emb.pow(2).mean() + c_emb.pow(2).mean() - 0.5).pow(2)
    loss.backward()
    opt.step()

    post_iso = fe.max_isometry_error()
    post_csi_iso = csi_enc.csi_proj.isometry_error()

    max_iso_all = max(pre_iso["max"], post_iso["max"], pre_csi_iso, post_csi_iso)
    max_norm_err = max(norm_err_raw, norm_err_spec, norm_err_meta)
    return {
        "hidden_size": hidden_size,
        "pre_step_iq_isometry_err": pre_iso,
        "post_step_iq_isometry_err": post_iso,
        "pre_step_csi_isometry_err": pre_csi_iso,
        "post_step_csi_isometry_err": post_csi_iso,
        "max_isometry_err_all": max_iso_all,
        "max_token_unit_norm_err": max_norm_err,
        "passed": (max_iso_all < 1e-4) and (max_norm_err < 1e-5),
    }


def check_stress_suite_1000_bf16(hidden_size: int = 2560, batch_size: int = 64) -> dict[str, Any]:
    """Run all 1,000 synthetic stress pages through BF16 ReversibleIQFrontend and verify inversion."""
    fe = ReversibleIQFrontend(hidden_size=hidden_size, beta_init=0.5, seed=14001)
    pages, metas, records = generate_stress_suite_1000(num_pages=1000, seed=14001)

    recon = np.zeros_like(pages)
    with torch.no_grad():
        for st in range(0, len(records), batch_size):
            en = min(st + batch_size, len(records))
            emb_bf16 = fe(pages[st:en], metas[st:en], out_dtype=torch.bfloat16)
            assert emb_bf16.dtype == torch.bfloat16
            assert emb_bf16.shape == (en - st, TOTAL_PAGE_TOKENS, hidden_size)
            x_hat = fe.reconstruct_raw_from_embeddings(emb_bf16).cpu().numpy()
            recon[st:en] = x_hat

    silence_total = 0
    silence_exact_zero = 0
    nz_inrange_nrmse: list[float] = []
    per_cat: dict[str, list[float]] = {}

    for i, rec in enumerate(records):
        if not rec.is_nonzero:
            silence_total += 1
            if float(np.max(np.abs(recon[i]))) == 0.0:
                silence_exact_zero += 1
        else:
            ref = pages[i].astype(np.complex128)
            hat = recon[i].astype(np.complex128)
            nrmse = float(np.linalg.norm(hat - ref) / max(np.linalg.norm(ref), 1e-30))
            per_cat.setdefault(rec.category, []).append(nrmse)
            if rec.in_operating_range:
                nz_inrange_nrmse.append(nrmse)

    arr = np.array(nz_inrange_nrmse, dtype=np.float64)
    frac_under_2pct = float(np.mean(arr < 0.02)) if arr.size > 0 else 0.0
    cat_summary = {
        cat: {
            "count": len(vals),
            "median_nrmse_pct": float(np.median(vals) * 100.0),
            "p99_nrmse_pct": float(np.percentile(vals, 99) * 100.0),
            "max_nrmse_pct": float(np.max(vals) * 100.0),
        }
        for cat, vals in sorted(per_cat.items())
    }
    return {
        "num_pages": len(records),
        "silence_total": silence_total,
        "silence_exact_zero": silence_exact_zero,
        "nonzero_inrange_count": int(arr.size),
        "frac_under_2pct_nrmse": frac_under_2pct,
        "median_nrmse_pct": float(np.median(arr) * 100.0),
        "p99_nrmse_pct": float(np.percentile(arr, 99) * 100.0),
        "max_nrmse_pct": float(np.max(arr) * 100.0),
        "per_category": cat_summary,
        "passed": (silence_exact_zero == silence_total) and (frac_under_2pct >= 0.99),
    }


def check_weak_30dbc_bf16(hidden_size: int = 2560, num_cases: int = 200) -> dict[str, Any]:
    """Verify >= 95% sign & phase recovery of -30 dBc faint components after BF16 frontend round-trip."""
    fe = ReversibleIQFrontend(hidden_size=hidden_size, beta_init=0.5, seed=14001)
    pages, metas, records = generate_weak_component_suite(num_cases=num_cases, dbc=-30.0, seed=14099)
    recon = np.zeros_like(pages)
    with torch.no_grad():
        for st in range(0, num_cases, 64):
            en = min(st + 64, num_cases)
            emb_bf16 = fe(pages[st:en], metas[st:en], out_dtype=torch.bfloat16)
            recon[st:en] = fe.reconstruct_raw_from_embeddings(emb_bf16).cpu().numpy()
    metrics = evaluate_weak_component_recovery(pages, recon, records)
    metrics["passed"] = metrics["joint_sign_phase_recovery"] >= 0.95
    return metrics


def check_c5_phase_collisions(hidden_size: int = 2560) -> dict[str, Any]:
    """Verify exact C5 power-only collisions vs strong full complex separation."""
    fe_full = ReversibleIQFrontend(hidden_size=hidden_size, beta_init=0.5, ablation_mode="full", seed=14001)
    fe_pow = ReversibleIQFrontend(hidden_size=hidden_size, beta_init=0.5, ablation_mode="power_only", seed=14001)
    pairs = generate_c5_phase_collision_pairs(num_pairs=32, seed=14555)

    with torch.no_grad():
        # 1. Separated coherent pulse pairs: power_only MUST be exactly identical, full MUST separate
        sp_p, sp_m, sp_meta = pairs["separated_pulse_pairs"]
        e_pow_p = fe_pow(sp_p, sp_meta)
        e_pow_m = fe_pow(sp_m, sp_meta)
        sep_pow_diff = float((e_pow_p - e_pow_m).abs().max().item())

        e_full_p = fe_full(sp_p, sp_meta)
        e_full_m = fe_full(sp_m, sp_meta)
        sep_full_l2 = float((e_full_p - e_full_m).flatten(1).norm(dim=-1).mean().item())

        # 2. Intra-band chirality pairs: compare ONLY spec tokens (24 tokens) under power_only vs full
        ib_p, ib_m, ib_meta = pairs["intra_band_chirality_pairs"]
        _, sf_pow_p, _ = fe_pow.encode_features(ib_p, ib_meta)
        _, sf_pow_m, _ = fe_pow.encode_features(ib_m, ib_meta)
        ib_pow_spec_l2 = float((sf_pow_p - sf_pow_m).flatten(1).norm(dim=-1).mean().item())

        _, sf_full_p, _ = fe_full.encode_features(ib_p, ib_meta)
        _, sf_full_m, _ = fe_full.encode_features(ib_m, ib_meta)
        ib_full_spec_l2 = float((sf_full_p - sf_full_m).flatten(1).norm(dim=-1).mean().item())

    ratio = ib_full_spec_l2 / max(ib_pow_spec_l2, 1e-9)
    return {
        "separated_pulses_power_only_max_diff": sep_pow_diff,
        "separated_pulses_full_mean_l2": sep_full_l2,
        "intra_band_power_only_spec_l2": ib_pow_spec_l2,
        "intra_band_full_c5_spec_l2": ib_full_spec_l2,
        "intra_band_c5_over_power_ratio": ratio,
        "passed": (sep_pow_diff < 5e-5) and (sep_full_l2 > 0.5) and (ratio > 10.0),
    }


def check_counterfactual_operator() -> dict[str, Any]:
    """Verify exact physical invariants of apply_physical_counterfactual."""
    fs = 1_000_000.0
    t = np.arange(PAGE_SAMPLES, dtype=np.float64)
    # Compact burst inside [1000..3000] so shift of +250 samples stays completely inside page
    x = np.zeros(PAGE_SAMPLES, dtype=np.complex128)
    f0 = 75_000.0
    x[1000:3000] = np.exp(1j * 2.0 * math.pi * (f0 / fs) * t[1000:3000])
    x = x.astype(np.complex64)

    amp_scale = 3.5
    delay = 250
    df_hz = -120_000.0
    phi = 1.15
    xp = apply_physical_counterfactual(
        x, fs_hz=fs, amp_scale=amp_scale, delay_samples=delay, freq_shift_hz=df_hz, global_phase_rad=phi
    )

    # Check amplitude ratio
    amp_ratio = float(np.linalg.norm(xp) / np.linalg.norm(x))
    amp_err = abs(amp_ratio - amp_scale)

    # Check shifted burst support
    nz_idx = np.where(np.abs(xp) > 0.5)[0]
    start_ok = int(nz_idx[0]) == 1000 + delay and int(nz_idx[-1]) == 2999 + delay

    # Check exact frequency shift via DFT peak on burst
    seg = xp[1000 + delay : 3000 + delay].astype(np.complex128)
    k_vec = np.fft.fftfreq(len(seg), d=1.0 / fs)
    peak_hz = float(k_vec[int(np.argmax(np.abs(np.fft.fft(seg))))])
    freq_err_hz = abs(peak_hz - (f0 + df_hz))

    # Check global phase invariance of power spectrum
    p_orig = np.abs(np.fft.fft(x)) ** 2
    xp_phi = apply_physical_counterfactual(x, fs_hz=fs, global_phase_rad=2.345)
    p_phi = np.abs(np.fft.fft(xp_phi)) ** 2
    phi_pow_err = float(np.max(np.abs(p_phi - p_orig)) / np.max(p_orig))

    return {
        "amp_ratio_err": amp_err,
        "delay_support_exact": start_ok,
        "peak_freq_hz": peak_hz,
        "expected_freq_hz": f0 + df_hz,
        "freq_err_hz": freq_err_hz,
        "global_phase_power_rel_err": phi_pow_err,
        "passed": (amp_err < 1e-5) and start_ok and (freq_err_hz <= fs / len(seg)) and (phi_pow_err < 1e-5),
    }


def check_stateful_hybrid_lora_and_cache() -> dict[str, Any]:
    """Exhaustive causal gate, bit-exact bypass & KV+DeltaNet cache isolation audit on TinyHybridQwen35."""
    torch.manual_seed(14007)
    base_model = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    adapted_model = copy.deepcopy(base_model).eval()
    audit = inject_gated_lora_qwen35(adapted_model, rank=16, alpha=16.0)

    # Deliberately set NON-ZERO lora_B weights so any gate or cache leak is loudly exposed!
    with torch.no_grad():
        for mod in adapted_model.modules():
            if isinstance(mod, PrefixLatchedLoRALinear):
                mod.lora_B.copy_(torch.randn_like(mod.lora_B) * 0.08)

    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.5, seed=14001).eval()

    # 1. Bit-exact clean-text bypass across 32 diverse prompts (prefill + 16 incremental decode steps)
    clean_bitwise_ok = True
    clean_max_diff = 0.0
    with torch.no_grad():
        for p_idx in range(32):
            prompt = torch.randint(0, 512, (1, 12 + (p_idx % 9)))
            out_ref = base_model(input_ids=prompt, use_cache=True)
            st_gate, latched = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=prompt.shape[1])
            assert st_gate.clean_bypass is True and not bool(latched.any().item())
            with modality_gate_context(st_gate):
                out_ada = adapted_model(input_ids=prompt, use_cache=True)
            if not torch.equal(out_ref["logits"], out_ada["logits"]):
                clean_bitwise_ok = False
            clean_max_diff = max(clean_max_diff, float((out_ref["logits"] - out_ada["logits"]).abs().max().item()))

            pkv_ref, pkv_ada = out_ref["past_key_values"], out_ada["past_key_values"]
            next_tok = out_ref["logits"][:, -1, :].argmax(dim=-1, keepdim=True)
            for _ in range(16):
                out_ref = base_model(input_ids=next_tok, past_key_values=pkv_ref, use_cache=True)
                st_dec, latched = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=1, prev_latched=latched)
                with modality_gate_context(st_dec):
                    out_ada = adapted_model(input_ids=next_tok, past_key_values=pkv_ada, use_cache=True)
                if not torch.equal(out_ref["logits"], out_ada["logits"]):
                    clean_bitwise_ok = False
                clean_max_diff = max(clean_max_diff, float((out_ref["logits"] - out_ada["logits"]).abs().max().item()))
                pkv_ref, pkv_ada = out_ref["past_key_values"], out_ada["past_key_values"]
                next_tok = out_ref["logits"][:, -1, :].argmax(dim=-1, keepdim=True)

    # Prepare two distinct real-layout 92-token signal attachments
    pages, metas, _ = generate_stress_suite_1000(num_pages=4, seed=14123)
    with torch.no_grad():
        sig_a = fe(pages[2:3], metas[2:3])  # (1, 92, 320)
        sig_b = fe(pages[3:4], metas[3:4])  # (1, 92, 320)
        emb_tok = adapted_model.get_input_embeddings()

        # 2. Prefill vs Incremental Decode parity + Pre-signal prefix bitwise preservation
        prefix_ids = torch.randint(0, 512, (1, 8))
        q1_ids = torch.randint(0, 512, (1, 10))
        distractor_ids = torch.randint(0, 512, (1, 12))
        q2_ids = torch.randint(0, 512, (1, 6))

        prefix_emb = emb_tok(prefix_ids)
        q1_emb = emb_tok(q1_ids)
        dist_emb = emb_tok(distractor_ids)
        q2_emb = emb_tok(q2_ids)

        full_emb = torch.cat([prefix_emb, sig_a, q1_emb, dist_emb, q2_emb], dim=1)
        sig_mask_full = torch.zeros((1, full_emb.shape[1]), dtype=torch.bool)
        sig_mask_full[:, 8 : 8 + TOTAL_PAGE_TOKENS] = True

        # Full single-pass prefill
        st_full, _ = build_causal_gate_mask(
            "prefix_latched", batch_size=1, seq_len=full_emb.shape[1], signal_token_mask=sig_mask_full
        )
        with modality_gate_context(st_full):
            logits_full = adapted_model(inputs_embeds=full_emb, use_cache=False)["logits"]

        # Verify pre-signal prefix (positions 0..7) is BIT-EXACT identical to untouched native full pass
        # AND causally independent of future signal tokens (matches standalone length-8 prefix pass)!
        logits_native_prefix = base_model(inputs_embeds=prefix_emb, use_cache=False)["logits"]
        logits_native_full = base_model(inputs_embeds=full_emb, use_cache=False)["logits"]
        prefix_bitwise_ok = bool(torch.equal(logits_full[:, :8, :], logits_native_full[:, :8, :]))
        prefix_causal_diff = float((logits_full[:, :8, :] - logits_native_prefix).abs().max().item())
        # Verify post-signal positions ACTUALLY changed (adapter active!)
        post_signal_delta = float((logits_full[:, 8:, :] - logits_native_full[:, 8:, :]).abs().max().item())

        # Incremental multi-turn chunked execution (prefix -> sig_a -> q1 -> distractor -> q2 token-by-token)
        pkv = None
        latched = torch.zeros((1,), dtype=torch.bool)
        chunks = [
            (prefix_emb, torch.zeros((1, prefix_emb.shape[1]), dtype=torch.bool)),
            (sig_a, torch.ones((1, sig_a.shape[1]), dtype=torch.bool)),
            (q1_emb, torch.zeros((1, q1_emb.shape[1]), dtype=torch.bool)),
            (dist_emb, torch.zeros((1, dist_emb.shape[1]), dtype=torch.bool)),
        ]
        inc_logits_list: list[torch.Tensor] = []
        for ch_emb, ch_mask in chunks:
            st_ch, latched = build_causal_gate_mask(
                "prefix_latched", batch_size=1, seq_len=ch_emb.shape[1], signal_token_mask=ch_mask, prev_latched=latched
            )
            with modality_gate_context(st_ch):
                out_ch = adapted_model(inputs_embeds=ch_emb, past_key_values=pkv, use_cache=True)
            inc_logits_list.append(out_ch["logits"])
            pkv = out_ch["past_key_values"]
        # Decode q2 token-by-token after distractor
        for t in range(q2_emb.shape[1]):
            st_t, latched = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=1, prev_latched=latched)
            with modality_gate_context(st_t):
                out_t = adapted_model(inputs_embeds=q2_emb[:, t : t + 1, :], past_key_values=pkv, use_cache=True)
            inc_logits_list.append(out_t["logits"])
            pkv = out_t["past_key_values"]
        logits_inc = torch.cat(inc_logits_list, dim=1)
        prefill_vs_inc_max_diff = float((logits_full - logits_inc).abs().max().item())

        # 3. Two sequential attachments in order (prefix -> sig_a -> mid -> sig_b -> tail)
        two_emb = torch.cat([prefix_emb, sig_a, q1_emb, sig_b, q2_emb], dim=1)
        two_mask = torch.zeros((1, two_emb.shape[1]), dtype=torch.bool)
        two_mask[:, 8 : 8 + TOTAL_PAGE_TOKENS] = True
        p2_start = 8 + TOTAL_PAGE_TOKENS + q1_emb.shape[1]
        two_mask[:, p2_start : p2_start + TOTAL_PAGE_TOKENS] = True
        st_two, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=two_emb.shape[1], signal_token_mask=two_mask)
        with modality_gate_context(st_two):
            logits_two_full = adapted_model(inputs_embeds=two_emb, use_cache=False)["logits"]

        session = ConversationSignalSession(model_revision="tiny_v1", adapter_revision="lora_r16", gate_mode="prefix_latched")
        h_a = CacheIdentityKey.hash_attachment_tensor(sig_a)
        h_b = CacheIdentityKey.hash_attachment_tensor(sig_b)
        session.append_attachment(h_a)
        session.append_attachment(h_b)
        pkv2 = None
        lat2 = torch.zeros((1,), dtype=torch.bool)
        two_inc: list[torch.Tensor] = []
        for ch_emb, is_sig in [(prefix_emb, False), (sig_a, True), (q1_emb, False), (sig_b, True), (q2_emb, False)]:
            cm = torch.ones((1, ch_emb.shape[1]), dtype=torch.bool) if is_sig else torch.zeros((1, ch_emb.shape[1]), dtype=torch.bool)
            st_c, lat2 = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=ch_emb.shape[1], signal_token_mask=cm, prev_latched=lat2)
            with modality_gate_context(st_c):
                oc = adapted_model(inputs_embeds=ch_emb, past_key_values=pkv2, use_cache=True)
            two_inc.append(oc["logits"])
            pkv2 = oc["past_key_values"]
        two_attach_diff = float((logits_two_full - torch.cat(two_inc, dim=1)).abs().max().item())

        # 4. Attachment replacement invalidates cache cleanly
        key_before = session.cache_key
        key_after = session.replace_attachment(0, h_b)
        replacement_invalidated = (key_before != key_after) and (session.past_key_values is None) and (session.cache_invalidations >= 1)

        # 5. Mixed batch isolation: row 0 clean text, row 1 has signal attached
        seq_len = 8 + TOTAL_PAGE_TOKENS + 6
        row0_ids = torch.randint(0, 512, (1, seq_len))
        row0_emb = emb_tok(row0_ids)
        row1_emb = torch.cat([prefix_emb, sig_a, q2_emb], dim=1)
        mixed_emb = torch.cat([row0_emb, row1_emb], dim=0)  # (2, seq_len, 320)
        mixed_mask = torch.zeros((2, seq_len), dtype=torch.bool)
        mixed_mask[1, 8 : 8 + TOTAL_PAGE_TOKENS] = True

        st_mix, lat_mix = build_causal_gate_mask("prefix_latched", batch_size=2, seq_len=seq_len, signal_token_mask=mixed_mask)
        with modality_gate_context(st_mix):
            logits_mix = adapted_model(inputs_embeds=mixed_emb, use_cache=False)["logits"]
        logits_mix_native = base_model(inputs_embeds=mixed_emb, use_cache=False)["logits"]
        mixed_row0_bitwise_ok = bool(torch.equal(logits_mix[0], logits_mix_native[0]))
        logits_row0_ref = base_model(inputs_embeds=row0_emb, use_cache=False)["logits"]
        mixed_row0_max_diff = float((logits_mix[0:1] - logits_row0_ref).abs().max().item())
        logits_row1_ref = base_model(inputs_embeds=row1_emb, use_cache=False)["logits"]
        mixed_row1_delta = float((logits_mix[1:2, 8:, :] - logits_row1_ref[:, 8:, :]).abs().max().item())

    return {
        "module_audit": audit,
        "clean_32prompts_16decode_bitwise_equal": clean_bitwise_ok,
        "clean_max_abs_diff": clean_max_diff,
        "pre_signal_prefix_bitwise_equal": prefix_bitwise_ok,
        "pre_signal_prefix_causal_diff": prefix_causal_diff,
        "post_signal_lora_active_delta": post_signal_delta,
        "prefill_vs_incremental_followup_max_diff": prefill_vs_inc_max_diff,
        "two_sequential_attachments_max_diff": two_attach_diff,
        "replacement_cache_invalidated": replacement_invalidated,
        "mixed_batch_clean_row_bitwise_equal": mixed_row0_bitwise_ok,
        "mixed_batch_clean_row_max_diff": mixed_row0_max_diff,
        "mixed_batch_signal_row_delta": mixed_row1_delta,
        "mixed_batch_latched_flags": [bool(x) for x in lat_mix.tolist()],
        "passed": (
            audit["audit_passed"]
            and clean_bitwise_ok
            and prefix_bitwise_ok
            and (prefix_causal_diff < 1e-5)
            and (post_signal_delta > 1e-2)
            and (prefill_vs_inc_max_diff < 1e-4)
            and (two_attach_diff < 1e-4)
            and replacement_invalidated
            and mixed_row0_bitwise_ok
            and (mixed_row0_max_diff < 1e-5)
            and (mixed_row1_delta > 1e-2)
            and (lat_mix.tolist() == [False, True])
        ),
    }


def check_live_public_datasets(
    *,
    repo_root: Path,
    hidden_size: int = 2560,
    max_iq_pages_per_source: int = 64,
    full_camras: bool = True,
) -> dict[str, Any]:
    """Download (to external cache), checksum-verify, decode & BF16-reconstruct real public RF/CSI sources."""
    fe = ReversibleIQFrontend(hidden_size=hidden_size, beta_init=0.5, seed=14001).eval()
    csi_enc = TypedCSIEncoder(hidden_size=hidden_size, beta_init=0.5, seed=14501).eval()

    sources_report: dict[str, Any] = {}
    group_records: list[dict[str, str]] = []

    # 1. Intel MultiX Wi-Fi Complex CSI (4.23 MB full download + MD5 verified)
    t0 = time.perf_counter()
    p_csi, m_csi = fetch_public_asset("intel_multix_csi_walk", repo_root=repo_root)
    csi_sample = decode_intel_multix_csi_csv(p_csi, max_packets=128)
    with torch.no_grad():
        csi_emb = csi_enc.encode_csi_tensor(csi_sample.csi, csi_sample.metadata, out_dtype=torch.bfloat16)
    csi_finite = bool(torch.isfinite(csi_emb.float()).all().item())
    csi_split = assign_parent_group_split("Intel_MultiX_CSI_Zenodo_20122379", "intel_multix_session_01")
    group_records.append({"source_family": "Intel_MultiX_CSI_Zenodo_20122379", "parent_group_id": "intel_multix_session_01", "split": csi_split})
    sources_report["intel_multix_csi_walk"] = {
        "manifest": m_csi,
        "decoded_shape": list(csi_sample.csi.shape),
        "csi_emb_shape": list(csi_emb.shape),
        "csi_emb_finite": csi_finite,
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "passed": bool(m_csi["full_checksum_verified"]) and csi_finite and csi_sample.csi.shape[2] >= 30,
    }

    # 2. CAMRAS SatNOGS Real Satellite I/Q (48 kHz ci16_le; full 115.26 MB download or bounded range)
    t0 = time.perf_counter()
    camras_max_bytes = None if full_camras else (4 * PAGE_SAMPLES * max_iq_pages_per_source)
    p_cam, m_cam = fetch_public_asset("camras_satnogs_7883687", repo_root=repo_root, max_bytes=camras_max_bytes)
    cam_pages = decode_ci16_le_pages(p_cam, sample_rate_hz=48_000.0, center_freq_hz=None, max_pages=max_iq_pages_per_source)
    cam_nrmses = _eval_bf16_iq_pages(fe, cam_pages)
    cam_split = assign_parent_group_split("CAMRAS_SatNOGS_Archive", "camras_overpass_7883687")
    for _ in cam_pages:
        group_records.append({"source_family": "CAMRAS_SatNOGS_Archive", "parent_group_id": "camras_overpass_7883687", "split": cam_split})
    sources_report["camras_satnogs_7883687"] = {
        "manifest": m_cam,
        "num_decoded_pages": len(cam_pages),
        "bf16_reconstruction": cam_nrmses,
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "passed": len(cam_pages) == max_iq_pages_per_source and cam_nrmses["frac_under_2pct"] >= 0.99,
    }

    # 3. Madrid ADS-B SigMF (full meta MD5 verified + 64-page bounded range from 640 MB ci16_le @ 8 MS/s, 1090 MHz)
    t0 = time.perf_counter()
    p_meta, m_meta = fetch_public_asset("madrid_adsb_sigmf_meta", repo_root=repo_root)
    sigmf_info = decode_sigmf_metadata(p_meta)
    adsb_bytes = 4 * PAGE_SAMPLES * max_iq_pages_per_source
    p_adsb, m_adsb = fetch_public_asset("madrid_adsb_sigmf_data", repo_root=repo_root, max_bytes=adsb_bytes)
    adsb_pages = decode_ci16_le_pages(
        p_adsb,
        sample_rate_hz=sigmf_info["sample_rate_hz"],
        center_freq_hz=sigmf_info["center_freq_hz"],
        max_pages=max_iq_pages_per_source,
    )
    adsb_nrmses = _eval_bf16_iq_pages(fe, adsb_pages)
    adsb_split = assign_parent_group_split("Madrid_ADSB_SigMF_Zenodo_23360412", "madrid_adsb_capture_01")
    for _ in adsb_pages:
        group_records.append({"source_family": "Madrid_ADSB_SigMF_Zenodo_23360412", "parent_group_id": "madrid_adsb_capture_01", "split": adsb_split})
    sources_report["madrid_adsb_sigmf"] = {
        "meta_manifest": m_meta,
        "sigmf_parsed": {k: v for k, v in sigmf_info.items() if k != "expected_sha512"},
        "data_manifest": m_adsb,
        "num_decoded_pages": len(adsb_pages),
        "bf16_reconstruction": adsb_nrmses,
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "passed": bool(m_meta["full_checksum_verified"]) and len(adsb_pages) == max_iq_pages_per_source and adsb_nrmses["frac_under_2pct"] >= 0.99,
    }

    split_audit = verify_zero_group_overlap(group_records)
    all_ok = all(v["passed"] for v in sources_report.values()) and split_audit["zero_overlap_passed"]
    return {
        "sources": sources_report,
        "split_overlap_audit": split_audit,
        "passed": all_ok,
    }


def _eval_bf16_iq_pages(fe: ReversibleIQFrontend, pages: list[Any]) -> dict[str, Any]:
    iq_arr = np.stack([p.iq for p in pages], axis=0)
    metas = [p.metadata for p in pages]
    with torch.no_grad():
        emb_bf16 = fe(iq_arr, metas, out_dtype=torch.bfloat16)
        x_hat = fe.reconstruct_raw_from_embeddings(emb_bf16).cpu().numpy()
    nrmses: list[float] = []
    peaks: list[float] = []
    for i in range(len(pages)):
        ref = iq_arr[i].astype(np.complex128)
        hat = x_hat[i].astype(np.complex128)
        pk = float(np.max(np.abs(ref)))
        peaks.append(pk)
        if pk > 0.0:
            nrmses.append(float(np.linalg.norm(hat - ref) / np.linalg.norm(ref)))
    arr = np.array(nrmses, dtype=np.float64)
    return {
        "nonzero_pages": int(arr.size),
        "peak_min": float(np.min(peaks)) if peaks else 0.0,
        "peak_max": float(np.max(peaks)) if peaks else 0.0,
        "median_nrmse_pct": float(np.median(arr) * 100.0) if arr.size else 0.0,
        "p99_nrmse_pct": float(np.percentile(arr, 99) * 100.0) if arr.size else 0.0,
        "max_nrmse_pct": float(np.max(arr) * 100.0) if arr.size else 0.0,
        "frac_under_2pct": float(np.mean(arr < 0.02)) if arr.size else 0.0,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 14A local + real-public-data verification harness")
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--output-json", type=str, default="research/stage14_open_signal/results_stage14a/local_stage14a_report.json")
    ap.add_argument("--skip-public-download", action="store_true")
    ap.add_argument("--partial-camras", action="store_true", help="Fetch bounded prefix of CAMRAS instead of full 115 MB file")
    args = ap.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    t_all = time.perf_counter()

    print("[Stage14A] 1/6 Checking FP32 Householder isometry & unit-norm conservation...", flush=True)
    g1 = check_isometry_and_unit_norms(hidden_size=2560)
    print(f"  -> passed={g1['passed']} max_iso={g1['max_isometry_err_all']:.2e} max_norm_err={g1['max_token_unit_norm_err']:.2e}", flush=True)

    print("[Stage14A] 2/6 Checking 1,000-page physical stress suite in BF16 (D=2560)...", flush=True)
    g2 = check_stress_suite_1000_bf16(hidden_size=2560)
    print(
        f"  -> passed={g2['passed']} frac<2%={g2['frac_under_2pct_nrmse']*100:.2f}% "
        f"median={g2['median_nrmse_pct']:.3f}% p99={g2['p99_nrmse_pct']:.3f}% max={g2['max_nrmse_pct']:.3f}% "
        f"silence_zero={g2['silence_exact_zero']}/{g2['silence_total']}",
        flush=True,
    )

    print("[Stage14A] 3/6 Checking -30 dBc weak component sign & phase recovery in BF16...", flush=True)
    g3 = check_weak_30dbc_bf16(hidden_size=2560)
    print(
        f"  -> passed={g3['passed']} joint={g3['joint_sign_phase_recovery']*100:.2f}% "
        f"sign={g3['sign_accuracy']*100:.2f}% phase={g3['phase_accuracy']*100:.2f}% "
        f"median_ph_err={g3['median_phase_err_rad']:.4f} rad",
        flush=True,
    )

    print("[Stage14A] 4/6 Checking C5 power-only phase-collision vs full complex separation...", flush=True)
    g4 = check_c5_phase_collisions(hidden_size=2560)
    print(
        f"  -> passed={g4['passed']} sep_pow_diff={g4['separated_pulses_power_only_max_diff']:.2e} "
        f"sep_full_l2={g4['separated_pulses_full_mean_l2']:.3f} intra_ratio={g4['intra_band_c5_over_power_ratio']:.1f}x",
        flush=True,
    )

    print("[Stage14A] 5/6 Checking counterfactual operator & hybrid Attention+DeltaNet causal LoRA/cache...", flush=True)
    g5_cf = check_counterfactual_operator()
    g5_lora = check_stateful_hybrid_lora_and_cache()
    print(
        f"  -> cf_passed={g5_cf['passed']} lora_passed={g5_lora['passed']} "
        f"clean_bitwise={g5_lora['clean_32prompts_16decode_bitwise_equal']} "
        f"inc_diff={g5_lora['prefill_vs_incremental_followup_max_diff']:.2e} "
        f"mixed_row0_diff={g5_lora['mixed_batch_clean_row_max_diff']:.2e}",
        flush=True,
    )

    if args.skip_public_download:
        g6: dict[str, Any] = {"skipped": True, "passed": True}
    else:
        print("[Stage14A] 6/6 Live downloading, checksum-verifying & BF16-testing real public RF/CSI sources...", flush=True)
        g6 = check_live_public_datasets(
            repo_root=repo_root,
            hidden_size=2560,
            max_iq_pages_per_source=64,
            full_camras=(not args.partial_camras),
        )
        for sname, srep in g6["sources"].items():
            print(f"  -> {sname}: passed={srep['passed']} elapsed={srep['elapsed_s']}s", flush=True)

    all_passed = all(x["passed"] for x in (g1, g2, g3, g4, g5_cf, g5_lora, g6))
    report = {
        "schema": "stage14a_local_verification_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "total_elapsed_s": round(time.perf_counter() - t_all, 2),
        "all_passed": all_passed,
        "gate1_isometry_and_unit_norms": g1,
        "gate2_stress_suite_1000_bf16": g2,
        "gate3_weak_30dbc_recovery_bf16": g3,
        "gate4_c5_phase_collisions": g4,
        "gate5a_counterfactual_operator": g5_cf,
        "gate5b_hybrid_lora_and_cache": g5_lora,
        "gate6_live_public_datasets": g6,
    }

    out_path = Path(args.output_json)
    if not out_path.is_absolute():
        out_path = repo_root / out_path
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[Stage14A] ALL_PASSED={all_passed} ({report['total_elapsed_s']}s) -> {out_path.name}", flush=True)
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
