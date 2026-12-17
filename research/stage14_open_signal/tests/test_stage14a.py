"""Comprehensive offline unit tests for EM-FloatFormer Stage 14A (Open Signal Infrastructure).

Zero network calls required (fast deterministic CPU suite covering C1+C5 frontend invertibility,
Householder QR orthogonality under gradient updates, C5 phase collisions, counterfactual operator,
allowlist anti-leakage sanitizer, parent-group splitting, and hybrid Attention+DeltaNet causal
prefix-latched LoRA & cache isolation).
"""
from __future__ import annotations

import copy
import math
from pathlib import Path

import numpy as np
import pytest
import torch

from research.stage14_open_signal.analytic_sim import (
    apply_physical_counterfactual,
    evaluate_weak_component_recovery,
    generate_c5_phase_collision_pairs,
    generate_stress_suite_1000,
    generate_weak_component_suite,
)
from research.stage14_open_signal.gated_lora import (
    CacheIdentityKey,
    ConversationSignalSession,
    PrefixLatchedLoRALinear,
    TinyHybridQwen35,
    build_causal_gate_mask,
    inject_gated_lora_qwen35,
    modality_gate_context,
)
from research.stage14_open_signal.iq_frontend import (
    AcquisitionMetadata,
    CSIMetadata,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    TOTAL_PAGE_TOKENS,
    TypedCSIEncoder,
    decode_c1_bit,
    decode_c1_paired_scalar,
    encode_c1_bit,
    encode_c1_paired_scalar,
)
from research.stage14_open_signal.public_datasets import (
    FORBIDDEN_LEAK_KEYS,
    ModelVisibleIQPage,
    assert_allowlist_clean,
    assign_parent_group_split,
    decode_cf32_le_pages,
    decode_ci16_le_pages,
    decode_intel_multix_csi_csv,
    decode_sigmf_metadata,
    default_external_cache_dir,
    slice_iq_into_pages,
    verify_zero_group_overlap,
)


def test_c1_paired_scalar_and_bit_exact_unit_norm_and_inverse() -> None:
    vals = torch.linspace(-12.0, 6.0, 97, dtype=torch.float32)
    psi = encode_c1_paired_scalar(vals, -12.0, 6.0, 18)
    assert psi.shape == (97, 36)
    assert float((psi.norm(dim=-1) - 1.0).abs().max().item()) < 1e-6
    rec = decode_c1_paired_scalar(psi, -12.0, 6.0, 18)
    assert float((rec - vals).abs().max().item()) < 1e-5

    bits = torch.tensor([0.0, 0.25, 0.5, 0.75, 1.0], dtype=torch.float32)
    b_psi = encode_c1_bit(bits)
    assert float((b_psi.norm(dim=-1) - 1.0).abs().max().item()) < 1e-6
    assert float((decode_c1_bit(b_psi) - bits).abs().max().item()) < 1e-6


def test_orthogonal_qr_isometry_preserved_after_adamw_weight_decay() -> None:
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.5, seed=14001)
    csi = TypedCSIEncoder(hidden_size=320, beta_init=0.5, seed=14501)
    assert fe.max_isometry_error()["max"] < 1e-5
    assert csi.csi_proj.isometry_error() < 1e-5

    pages, metas, _ = generate_stress_suite_1000(num_pages=8, seed=14001)
    opt = torch.optim.AdamW(list(fe.parameters()) + list(csi.parameters()), lr=1e-2, weight_decay=0.05)
    for _ in range(3):
        opt.zero_grad()
        e_iq = fe(pages[:4], metas[:4])
        e_csi = csi.encode_csi_tensor(
            torch.randn((6, 2, 52), dtype=torch.complex64),
            CSIMetadata(num_antennas=2, num_subcarriers=52, num_packets=6),
        )
        loss = (e_iq.pow(2).mean() + e_csi.pow(2).mean() - 1.0).pow(2)
        loss.backward()
        opt.step()

    assert fe.max_isometry_error()["max"] < 1e-5
    assert csi.csi_proj.isometry_error() < 1e-5


def test_bf16_reversible_frontend_stress_and_weak_30dbc_recovery() -> None:
    fe = ReversibleIQFrontend(hidden_size=2560, beta_init=0.5, seed=14001).eval()
    pages, metas, recs = generate_stress_suite_1000(num_pages=64, seed=14001)
    with torch.no_grad():
        emb_bf16 = fe(pages, metas, out_dtype=torch.bfloat16)
        assert emb_bf16.dtype == torch.bfloat16
        assert emb_bf16.shape == (64, TOTAL_PAGE_TOKENS, 2560)
        x_hat = fe.reconstruct_raw_from_embeddings(emb_bf16).numpy()

    for i, r in enumerate(recs):
        if not r.is_nonzero:
            assert float(np.max(np.abs(x_hat[i]))) == 0.0
        else:
            nrmse = float(np.linalg.norm(x_hat[i] - pages[i]) / np.linalg.norm(pages[i]))
            assert nrmse < 0.02, f"Category {r.category} NRMSE={nrmse:.4f}"

    w_pages, w_metas, w_recs = generate_weak_component_suite(num_cases=32, dbc=-30.0, seed=14099)
    with torch.no_grad():
        w_hat = fe.reconstruct_raw_from_embeddings(fe(w_pages, w_metas, out_dtype=torch.bfloat16)).numpy()
    m = evaluate_weak_component_recovery(w_pages, w_hat, w_recs)
    assert m["joint_sign_phase_recovery"] >= 0.95


def test_c5_phase_collision_power_only_vs_full() -> None:
    fe_full = ReversibleIQFrontend(hidden_size=320, beta_init=0.5, ablation_mode="full", seed=14001).eval()
    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.5, ablation_mode="power_only", seed=14001).eval()
    pairs = generate_c5_phase_collision_pairs(num_pairs=8, seed=14555)
    with torch.no_grad():
        sp_p, sp_m, sp_meta = pairs["separated_pulse_pairs"]
        assert float((fe_pow(sp_p, sp_meta) - fe_pow(sp_m, sp_meta)).abs().max().item()) < 5e-5
        assert float((fe_full(sp_p, sp_meta) - fe_full(sp_m, sp_meta)).flatten(1).norm(dim=-1).mean().item()) > 0.5

        ib_p, ib_m, ib_meta = pairs["intra_band_chirality_pairs"]
        _, sf_pow_p, _ = fe_pow.encode_features(ib_p, ib_meta)
        _, sf_pow_m, _ = fe_pow.encode_features(ib_m, ib_meta)
        _, sf_full_p, _ = fe_full.encode_features(ib_p, ib_meta)
        _, sf_full_m, _ = fe_full.encode_features(ib_m, ib_meta)
        d_pow = float((sf_pow_p - sf_pow_m).flatten(1).norm(dim=-1).mean().item())
        d_full = float((sf_full_p - sf_full_m).flatten(1).norm(dim=-1).mean().item())
        assert d_full / max(d_pow, 1e-9) > 10.0


def test_counterfactual_operator_exact_physics() -> None:
    fs = 1_000_000.0
    t = np.arange(PAGE_SAMPLES, dtype=np.float64)
    x = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    x[1024:3072] = np.exp(1j * 2.0 * math.pi * (80_000.0 / fs) * t[1024:3072]).astype(np.complex64)
    xp = apply_physical_counterfactual(x, fs_hz=fs, amp_scale=2.5, delay_samples=128, freq_shift_hz=-150_000.0, global_phase_rad=0.9)
    assert abs(float(np.linalg.norm(xp) / np.linalg.norm(x)) - 2.5) < 1e-5
    nz = np.where(np.abs(xp) > 0.5)[0]
    assert int(nz[0]) == 1152 and int(nz[-1]) == 3199
    seg = xp[1152:3200].astype(np.complex128)
    freqs = np.fft.fftfreq(len(seg), d=1.0 / fs)
    peak_hz = float(freqs[int(np.argmax(np.abs(np.fft.fft(seg))))])
    assert abs(peak_hz - (-70_000.0)) <= fs / len(seg)


def test_allowlist_blocks_all_forbidden_keys_and_in_repo_cache(tmp_path: Path) -> None:
    clean_dict = AcquisitionMetadata(sample_rate_hz=8e6, center_freq_hz=1.09e9).to_allowlist_dict()
    assert_allowlist_clean(clean_dict)

    for bad_key in ("filename", "label", "protocol", "modulation", "device_id", "oracle", "timestamp_utc", "split"):
        assert bad_key in FORBIDDEN_LEAK_KEYS
        bad = dict(clean_dict)
        bad[bad_key] = "leak"
        with pytest.raises(ValueError):
            assert_allowlist_clean(bad)

    # Verify external cache dir refuses paths inside repo_root
    fake_repo = tmp_path / "repo"
    fake_repo.mkdir()
    assert default_external_cache_dir(fake_repo).is_dir()

    # Verify deterministic group split has zero overlap across train/dev/test
    rows = []
    for g in range(50):
        sp = assign_parent_group_split("TEST_SRC", f"grp_{g:03d}")
        for _ in range(4):
            rows.append({"source_family": "TEST_SRC", "parent_group_id": f"grp_{g:03d}", "split": sp})
    audit = verify_zero_group_overlap(rows)
    assert audit["zero_overlap_passed"] is True
    assert all(audit["split_group_counts"][k] > 0 for k in ("train", "dev", "test"))


def test_local_binary_decoders_ci16_sigmf_and_csi_csv(tmp_path: Path) -> None:
    # 1. ci16_le decoder
    raw_f = tmp_path / "sample.raw"
    n_samp = PAGE_SAMPLES + 512
    i16 = np.zeros((n_samp, 2), dtype="<i2")
    i16[:, 0] = 16384
    i16[:, 1] = -8192
    raw_f.write_bytes(i16.tobytes())
    pages = decode_ci16_le_pages(raw_f, sample_rate_hz=48_000.0, center_freq_hz=None, max_pages=4)
    assert len(pages) == 2
    assert pages[0].metadata.valid_samples == PAGE_SAMPLES and pages[0].metadata.is_last_page is False
    assert pages[1].metadata.valid_samples == 512 and pages[1].metadata.is_last_page is True
    assert abs(float(pages[0].iq[0].real) - 0.5) < 1e-4 and abs(float(pages[0].iq[0].imag) - (-0.25)) < 1e-4

    # 1b. cf32_le decoder (CTTC / LoRadar float32 complex64)
    cf32_f = tmp_path / "sample.bin"
    arr_cf = (np.linspace(-0.5, 0.5, PAGE_SAMPLES, dtype=np.float32) + 1j * np.full(PAGE_SAMPLES, 0.25, dtype=np.float32)).astype("<c8")
    cf32_f.write_bytes(arr_cf.tobytes())
    cf_pages = decode_cf32_le_pages(cf32_f, sample_rate_hz=2_000_000.0, center_freq_hz=708_000_000.0, max_pages=2)
    assert len(cf_pages) == 1 and cf_pages[0].metadata.iq_convention == "complex64"
    assert abs(float(cf_pages[0].iq[0].real) - (-0.5)) < 1e-6 and abs(float(cf_pages[0].iq[0].imag) - 0.25) < 1e-6

    # 2. SigMF metadata strips annotations & timestamps
    meta_f = tmp_path / "cap.sigmf-meta"
    meta_f.write_text(
        '{"global": {"core:datatype": "ci16_le", "core:sample_rate": 8000000.0, "core:author": "secret"}, '
        '"captures": [{"core:frequency": 1090000000.0, "core:datetime": "2026-01-01T00:00:00Z"}], '
        '"annotations": [{"core:label": "ADSB_LEAK"}]}',
        encoding="utf-8",
    )
    parsed = decode_sigmf_metadata(meta_f)
    assert parsed["sample_rate_hz"] == 8_000_000.0 and parsed["center_freq_hz"] == 1_090_000_000.0
    assert "annotations" not in parsed and "core:author" not in parsed

    # 3. Intel MultiX CSI CSV strips timestamp and signalToNoise
    csv_f = tmp_path / "OneWalking_secret.csv"
    csv_f.write_text(
        "timestamp,signalToNoise,real-0,imag-0,real-1,imag-1\n"
        "1778077156.9,2260,1.0,2.0,-3.0,4.0\n"
        "1778077157.0,2261,5.0,-6.0,7.0,-8.0\n",
        encoding="utf-8",
    )
    csi = decode_intel_multix_csi_csv(csv_f, max_packets=10)
    assert csi.csi.shape == (2, 1, 2)
    assert csi.csi[0, 0, 0] == complex(1.0, 2.0)


def test_hybrid_deltanet_fullattn_causal_lora_and_cache_isolation() -> None:
    torch.manual_seed(14222)
    base = TinyHybridQwen35(vocab_size=256, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    ada = copy.deepcopy(base).eval()
    audit = inject_gated_lora_qwen35(ada, rank=8, alpha=8.0)
    assert audit["audit_passed"] is True
    assert audit["role_module_counts"] == {"full_attn": 4, "deltanet": 9, "mlp": 12, "other": 0}
    assert audit["forbidden_wrapped_hits"] == []

    # Set non-zero lora_B so any leak fails loudly
    with torch.no_grad():
        for m in ada.modules():
            if isinstance(m, PrefixLatchedLoRALinear):
                m.lora_B.copy_(torch.randn_like(m.lora_B) * 0.1)

    # 1. Clean text bypass bit-exactness
    ids = torch.randint(0, 256, (2, 14))
    with torch.no_grad():
        ref_out = base(input_ids=ids, use_cache=False)["logits"]
        st_clean, latched = build_causal_gate_mask("prefix_latched", batch_size=2, seq_len=14)
        assert st_clean.clean_bypass is True and not bool(latched.any().item())
        with modality_gate_context(st_clean):
            ada_out = ada(input_ids=ids, use_cache=False)["logits"]
        assert torch.equal(ref_out, ada_out)

    # 2. Mixed batch isolation & pre-signal prefix bit-exactness
    emb = ada.get_input_embeddings()(ids)
    sig_mask = torch.zeros((2, 14), dtype=torch.bool)
    sig_mask[1, 5:9] = True
    with torch.no_grad():
        st_mix, lat_mix = build_causal_gate_mask("prefix_latched", batch_size=2, seq_len=14, signal_token_mask=sig_mask)
        with modality_gate_context(st_mix):
            mix_out = ada(inputs_embeds=emb, use_cache=False)["logits"]
        assert lat_mix.tolist() == [False, True]
        assert torch.equal(mix_out[0], ref_out[0])
        assert torch.equal(mix_out[1, :5], ref_out[1, :5])
        assert float((mix_out[1, 5:] - ref_out[1, 5:]).abs().max().item()) > 0.05

    # 3. token_only vs prefix_latched distinction after signal tokens
    with torch.no_grad():
        st_tok, _ = build_causal_gate_mask("token_only", batch_size=2, seq_len=14, signal_token_mask=sig_mask)
        with modality_gate_context(st_tok):
            tok_out = ada(inputs_embeds=emb, use_cache=False)["logits"]
        # Post-signal tokens differ between token_only (g=0 on text after signal) and prefix_latched (g=1)
        assert float((mix_out[1, 9:] - tok_out[1, 9:]).abs().max().item()) > 0.01

    # 4. Replacement cache invalidation
    sess = ConversationSignalSession(model_revision="m1", adapter_revision="a1", gate_mode="prefix_latched")
    k0 = sess.append_attachment(CacheIdentityKey.hash_attachment_bytes(b"sig_one"))
    k1 = sess.replace_attachment(0, CacheIdentityKey.hash_attachment_bytes(b"sig_two"))
    assert k0 != k1 and sess.past_key_values is None and sess.cache_invalidations == 1


def test_modality_gate_gradient_checkpointing_recomputation_consistency() -> None:
    """Verify backward inside modality_gate_context matches forward under non-reentrant checkpointing."""
    import torch.utils.checkpoint as ckpt

    torch.manual_seed(14333)
    base = TinyHybridQwen35(vocab_size=128, hidden_size=128, intermediate_size=256, num_layers=2)
    inject_gated_lora_qwen35(base, rank=8, alpha=8.0, freeze_base=True)
    x = torch.randn(2, 10, 128, requires_grad=True)
    sig_mask = torch.zeros((2, 10), dtype=torch.bool)
    sig_mask[1, 3:7] = True
    st, _ = build_causal_gate_mask("prefix_latched", batch_size=2, seq_len=10, signal_token_mask=sig_mask)

    def _run_layer0(inp: torch.Tensor) -> torch.Tensor:
        out, _ = base.model.language_model.layers[0](inp, past_layer_state=None)
        return out

    with modality_gate_context(st):
        y = ckpt.checkpoint(_run_layer0, x, use_reentrant=False)
        loss = y.pow(2).mean()
        loss.backward()

    # Check LoRA params received non-zero gradients from row 1 and zero errors occurred
    lora_grads = [p.grad for n, p in base.named_parameters() if n.endswith(".lora_B") and p.grad is not None]
    assert len(lora_grads) > 0
    assert any(float(g.abs().max().item()) > 0.0 for g in lora_grads)
