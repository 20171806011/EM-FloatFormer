"""Comprehensive Offline CPU Unit Tests for Stage 14B (F1.1–F1.5)."""
from __future__ import annotations

import copy
import io
import json
import math
import tarfile
from pathlib import Path

import numpy as np
import pytest
import torch
import torch.nn.functional as F
import torch.utils.checkpoint as ckpt

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal.atomic_suite import (
    ALL_ATOMIC_FAMILIES,
    generate_atomic_family_batch,
    generate_atomic_manifest,
    generate_primary_dev_500_pairs,
    verify_train_dev_zero_leakage,
)
from research.stage14_open_signal.e2e_tests import gate_auditor_e2e as ga
from research.stage14_open_signal.gated_lora import TinyHybridQwen35
from research.stage14_open_signal.iq_frontend import (
    AcquisitionMetadata,
    MAX_PAGES_2K_CONTEXT,
    MAX_PAGES_4K_CONTEXT,
    MULTIPAGE_HOP_SAMPLES,
    MULTIPAGE_OVERLAP_SAMPLES,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    TOTAL_PAGE_TOKENS,
    build_multipage_token_valid_mask,
    compute_multipage_sample_ownership,
    declare_window_scope,
    max_pages_for_budget,
    stitch_reconstructed_pages,
)
from research.stage14_open_signal.plotting import (
    plot_stage14b_reversibility_c5,
    plot_stage14b_summary,
)
from research.stage14_open_signal.public_datasets import (
    assert_allowlist_clean,
    decode_cf32_le_pages,
    decode_ci16_le_pages,
    load_cttc_tar_pages,
    parent_interval_to_window,
    slice_iq_into_pages,
    window_interval_to_parent,
)
from research.stage14_open_signal.stage14b_align import (
    build_frontend_optimizer,
    chunked_vocab_ce_sum,
    evaluate_stage14b_gates_local,
    format_qwen35_signal_prompt,
    load_stage14b_config,
    run_frozen_qwen_forward_step,
)
from research.stage14_open_signal.structured_eval import (
    FROZEN_ABSTENTION_REASONS,
    STAGE14B_PRIMARY_FAMILIES,
    parse_and_validate_json_v1,
    score_structured_v1_example,
)


def test_f1_1_multipage_layout_budget_ownership_and_bf16_stitch() -> None:
    assert MULTIPAGE_OVERLAP_SAMPLES == 1024
    assert MULTIPAGE_HOP_SAMPLES == 7168
    assert MAX_PAGES_2K_CONTEXT == 16
    assert MAX_PAGES_4K_CONTEXT == 32
    assert max_pages_for_budget(2048) == 16
    assert max_pages_for_budget(4096) == 32
    assert max_pages_for_budget(2048, prompt_tokens=400, reserved_answer_tokens=200) == 15

    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, seed=14001).eval()
    rng = np.random.default_rng(14141)
    n_total = PAGE_SAMPLES + 2 * MULTIPAGE_HOP_SAMPLES + 512
    stream = (rng.normal(0.0, 0.25, n_total) + 1j * rng.normal(0.0, 0.25, n_total)).astype(np.complex64)
    pages = slice_iq_into_pages(stream, sample_rate_hz=8e6, center_freq_hz=1.09e9, overlap_samples=1024)
    assert len(pages) == 4
    iq_pages = np.stack([p.iq for p in pages], axis=0)
    metas = [p.metadata for p in pages]

    # P=1 bitwise parity with single-page forward
    with torch.no_grad():
        e_single = fe(pages[0].iq, pages[0].metadata, out_dtype=torch.bfloat16)
        e_p1 = fe.forward_pages(iq_pages[:1], metas[:1], out_dtype=torch.bfloat16)
        assert torch.equal(e_single, e_p1)

        # P=4 contiguous [1, 92*4, 320] without inter-page delimiters
        e_p4 = fe.forward_pages(
            iq_pages,
            metas,
            context_budget_tokens=2048,
            prompt_tokens=128,
            reserved_answer_tokens=128,
            out_dtype=torch.bfloat16,
        )
        assert e_p4.shape == (1, 4 * TOTAL_PAGE_TOKENS, 320)

        rec_pages = fe.reconstruct_pages_from_embeddings(e_p4)
        assert rec_pages.shape == (1, 4, PAGE_SAMPLES)
        stitched, valid_mask = stitch_reconstructed_pages(rec_pages[0], metas)
        assert stitched.shape == (n_total,)
        assert bool(valid_mask.all().item())
        nrmse = float(np.linalg.norm(stitched.numpy() - stream) / np.linalg.norm(stream))
        assert nrmse < 0.02

    # Ownership & window scope checks
    own = compute_multipage_sample_ownership(metas)
    assert own["unique_valid_samples"] == n_total
    scope = declare_window_scope(metas)
    assert scope["whole_record_permitted"] is True
    assert scope["gaps"] == []

    # Truncated prefix window cannot declare whole_record_permitted
    scope_trunc = declare_window_scope(metas[:-1])
    assert scope_trunc["whole_record_permitted"] is False

    # Budget exceedance check
    with pytest.raises(ValueError):
        fe.forward_pages(iq_pages, metas, context_budget_tokens=2048, prompt_tokens=1800, reserved_answer_tokens=100)

    # Batched padding page mask zeroes embeddings & marks tokens invalid
    pvm = torch.tensor([[True, True, False, False]], dtype=torch.bool)
    with torch.no_grad():
        e_masked = fe.forward_pages(iq_pages[None, ...], [metas], page_valid_mask=pvm, out_dtype=torch.bfloat16)
    tok_mask = build_multipage_token_valid_mask([metas], page_valid_mask=pvm)
    assert tok_mask.shape == (1, 4 * TOTAL_PAGE_TOKENS)
    assert bool(tok_mask[0, : 2 * TOTAL_PAGE_TOKENS].all().item())
    assert not bool(tok_mask[0, 2 * TOTAL_PAGE_TOKENS :].any().item())
    assert float(e_masked[0, 2 * TOTAL_PAGE_TOKENS :, :].abs().max().item()) == 0.0


def test_f1_1_public_datasets_defensive_hardenings(tmp_path: Path) -> None:
    dummy_bin = tmp_path / "cap.bin"
    dummy_bin.write_bytes(b"\x00" * (PAGE_SAMPLES * 8))
    with pytest.raises(ValueError, match="non-negative"):
        decode_ci16_le_pages(dummy_bin, sample_rate_hz=1e6, center_freq_hz=None, sample_offset=-1)
    with pytest.raises(ValueError, match="non-negative"):
        decode_cf32_le_pages(dummy_bin, sample_rate_hz=1e6, center_freq_hz=None, sample_offset=-5)

    # CTTC skip_tx_silence >= total_samples returns []
    tar_p = tmp_path / "short_cttc.tar.gz"
    cfg_txt = b"frx,2412000000\nrx_samp_rate,1000000\nrx_decim,1\nsilence_per,1.0\n"
    short_dat = np.ones(1024, dtype="<c8").tobytes()  # < 1,000,000 samples (1.0s)
    with tarfile.open(tar_p, "w:gz") as tf:
        for name, data in (("config.txt", cfg_txt), ("file_1.dat", short_dat)):
            ti = tarfile.TarInfo(name)
            ti.size = len(data)
            tf.addfile(ti, io.BytesIO(data))
    assert load_cttc_tar_pages(tar_p, skip_tx_silence=True) == []

    # Window <-> parent interval mapper
    p0, p1 = window_interval_to_parent(100, 500, window_start_sample=7168, window_total_samples=8192)
    assert (p0, p1) == (7268, 7668)
    w0, w1 = parent_interval_to_window(p0, p1, window_start_sample=7168, window_total_samples=8192)
    assert (w0, w1) == (100, 500)
    with pytest.raises(ValueError):
        window_interval_to_parent(100, 9000, window_start_sample=0, window_total_samples=8192)


def test_f1_2_atomic_train_vs_dev_zero_leakage_and_allowlist() -> None:
    train_all: list = []
    dev_all: list = []
    for fam in ALL_ATOMIC_FAMILIES:
        tr_b = generate_atomic_family_batch(fam, split="train", num_examples=21)
        dv_b = generate_atomic_family_batch(fam, split="dev", num_examples=21)
        assert len(tr_b) == 21 and len(dv_b) == 21
        for ex in tr_b + dv_b:
            for m in ex.metadata:
                assert_allowlist_clean(m.to_allowlist_dict())
        train_all.extend(tr_b)
        dev_all.extend(dv_b)

    leak = verify_train_dev_zero_leakage(train_all, dev_all)
    assert leak["zero_group_overlap"] is True
    assert leak["zero_param_sig_overlap"] is True
    assert leak["passed"] is True


def test_f1_2_all_7_atomic_families_gold_self_consistency() -> None:
    seen_reasons: set[str] = set()
    saw_answerable_twin = False
    saw_k0_mixture = False
    saw_multipage = False

    for split in ("train", "dev"):
        for fam in ALL_ATOMIC_FAMILIES:
            batch = generate_atomic_family_batch(fam, split=split, num_examples=28)
            for ex in batch:
                if len(ex.pages) > 1:
                    saw_multipage = True
                if fam == "multisource_description" and ex.targets[0].value == 0:
                    saw_k0_mixture = True
                if fam == "unidentifiable_abstention":
                    if ex.answerable:
                        saw_answerable_twin = True
                    else:
                        seen_reasons.add(str(ex.targets[0].reason))

                # Must pass both structured_eval and gate_auditor_e2e identically
                parsed_local = parse_and_validate_json_v1(
                    ex.gold_json,
                    ex.required_slots,
                    window_total_samples=ex.window_total_samples,
                )
                parsed_e2e = ga.validate_structured_json_v1(ex.gold_json, ex.required_slots)
                assert parsed_local == parsed_e2e

                scored = score_structured_v1_example(
                    ex.gold_json,
                    targets=ex.targets,
                    fs_hz=ex.metadata[0].sample_rate_hz,
                    window_total_samples=ex.window_total_samples,
                )
                assert scored["parsed_ok"] is True
                assert scored["correct"] is True, f"Failed gold self-score on {ex.example_id}: {scored}"

    assert seen_reasons == set(FROZEN_ABSTENTION_REASONS)
    assert saw_answerable_twin
    assert saw_k0_mixture
    assert saw_multipage


def test_f1_2_500_pair_balanced_dev_and_within_stratum_swaps() -> None:
    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="power_only", seed=14001).eval()

    for fam in STAGE14B_PRIMARY_FAMILIES:
        suite = generate_primary_dev_500_pairs(fam, num_pairs=500, c5_power_check_frontend=fe_pow)
        assert len(suite.pairs) == 500
        assert len(suite.swapped_pairs) == 500
        assert suite.polarity_0_pos_count == 250
        assert suite.polarity_1_pos_count == 250
        assert suite.opposite_binary_pairs is True
        assert suite.declared_pair_chance == 0.50
        assert len(suite.stratum_counts) == 10
        assert all(v == 50 for v in suite.stratum_counts.values())

        if fam == "c5_relative_phase":
            assert suite.c5_bf16_power_equal_count == 500

        const_both = 0
        const_marg = 0
        swap_const_both = 0
        for pair, sw in zip(suite.pairs, suite.swapped_pairs):
            assert pair.member_0.metadata == pair.member_1.metadata
            assert pair.member_0.prompt_text == pair.member_1.prompt_text
            assert sw.member_0.metadata == pair.member_0.metadata
            assert sw.member_0.prompt_text == pair.member_0.prompt_text
            assert sw.stratum_id == pair.stratum_id
            assert not np.array_equal(sw.member_0.pages[0], pair.member_0.pages[0])

            # Constant-prediction baseline must yield 0.0 both-correct on opposite binary pairs
            const_json = pair.member_0.gold_json
            r0 = score_structured_v1_example(
                const_json,
                targets=pair.member_0.targets,
                fs_hz=pair.member_0.metadata[0].sample_rate_hz,
            )
            r1 = score_structured_v1_example(
                const_json,
                targets=pair.member_1.targets,
                fs_hz=pair.member_1.metadata[0].sample_rate_hz,
            )
            s0 = score_structured_v1_example(
                const_json,
                targets=sw.member_0.targets,
                fs_hz=sw.member_0.metadata[0].sample_rate_hz,
            )
            s1 = score_structured_v1_example(
                const_json,
                targets=sw.member_1.targets,
                fs_hz=sw.member_1.metadata[0].sample_rate_hz,
            )
            const_marg += int(r0["correct"]) + int(r1["correct"])
            if r0["correct"] and r1["correct"]:
                const_both += 1
            if s0["correct"] and s1["correct"]:
                swap_const_both += 1

        assert const_both == 0
        assert const_marg == 500  # 50% marginal chance
        assert swap_const_both == 0


def test_f1_3_json_v1_parser_unit_conversions_and_exact_tolerances() -> None:
    # Out-of-window bounds rejected
    bad_ev = '{"v":1,"items":[{"slot":"s","kind":"count","value":1}],"evidence":[[0,9000]]}'
    with pytest.raises(ValueError, match="window_total_samples"):
        parse_and_validate_json_v1(bad_ev, ["s"], window_total_samples=8192)

    bad_evt = (
        '{"v":1,"items":[{"slot":"c","kind":"events","value":'
        '[{"id":"e1","on_sample":10,"off_sample":8200,"offset_hz":100.0}]}],"evidence":[]}'
    )
    with pytest.raises(ValueError, match="window_total_samples"):
        parse_and_validate_json_v1(bad_evt, ["c"], window_total_samples=8192)

    # Signed frequency offset: unit conversion Hz <-> kHz, tolerance 1/T, sign enforcement
    from research.stage14_open_signal.structured_eval import AtomicSlotTarget

    t_freq = (
        AtomicSlotTarget(
            slot="freq_offset",
            kind="scalar",
            value=1000.0,
            unit="Hz",
            quantity="signed_freq_offset",
            tol_abs=125.0,
            require_sign=True,
        ),
    )
    ok_khz = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":1.10,"unit":"kHz"}],"evidence":[[0,8192]]}'
    bad_tol = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":1.20,"unit":"kHz"}],"evidence":[[0,8192]]}'
    bad_dim = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":1.0,"unit":"ms"}],"evidence":[[0,8192]]}'
    assert score_structured_v1_example(ok_khz, targets=t_freq)["correct"] is True
    assert score_structured_v1_example(bad_tol, targets=t_freq)["correct"] is False
    assert score_structured_v1_example(bad_dim, targets=t_freq)["correct"] is False

    # Sign enforcement when tolerance is wide enough to include negative values
    t_sign = (
        AtomicSlotTarget(
            slot="freq_offset",
            kind="scalar",
            value=50.0,
            unit="Hz",
            quantity="signed_freq_offset",
            tol_abs=100.0,
            require_sign=True,
        ),
    )
    wrong_sign = '{"v":1,"items":[{"slot":"freq_offset","kind":"scalar","value":-10.0,"unit":"Hz"}],"evidence":[[0,8192]]}'
    assert score_structured_v1_example(wrong_sign, targets=t_sign)["correct"] is False

    # Amplitude ratio 1.0 dB boundary & C5 phase pi/8 boundary with deg conversion
    t_amp = (
        AtomicSlotTarget(
            slot="amp_ratio",
            kind="scalar",
            value=2.0,
            unit="linear",
            quantity="amplitude_ratio",
            tol_abs=1.0,
        ),
    )
    # 20*log10(2.24 / 2.0) = 0.984 dB <= 1.0 dB -> pass; 2.25/2.0 = 1.023 dB -> fail
    assert (
        score_structured_v1_example(
            '{"v":1,"items":[{"slot":"amp_ratio","kind":"scalar","value":2.24,"unit":"linear"}],"evidence":[[0,8192]]}',
            targets=t_amp,
        )["correct"]
        is True
    )
    assert (
        score_structured_v1_example(
            '{"v":1,"items":[{"slot":"amp_ratio","kind":"scalar","value":2.25,"unit":"linear"}],"evidence":[[0,8192]]}',
            targets=t_amp,
        )["correct"]
        is False
    )

    t_phase = (
        AtomicSlotTarget(
            slot="rel_phase",
            kind="scalar",
            value=math.pi / 2.0,
            unit="rad",
            quantity="c5_relative_phase",
            tol_abs=math.pi / 8.0,
        ),
    )
    # 90 deg + 20 deg = 110 deg (err 20 deg <= 22.5 deg = pi/8) -> pass; 115 deg -> fail
    assert (
        score_structured_v1_example(
            '{"v":1,"items":[{"slot":"rel_phase","kind":"scalar","value":110.0,"unit":"deg"}],"evidence":[[0,8192]]}',
            targets=t_phase,
        )["correct"]
        is True
    )
    assert (
        score_structured_v1_example(
            '{"v":1,"items":[{"slot":"rel_phase","kind":"scalar","value":115.0,"unit":"deg"}],"evidence":[[0,8192]]}',
            targets=t_phase,
        )["correct"]
        is False
    )

    # Timing ms <-> samples conversion via fs_hz
    t_time = (
        AtomicSlotTarget(
            slot="onset",
            kind="scalar",
            value=1000.0,
            unit="samples",
            quantity="timing_samples",
            tol_abs=2.0,
        ),
    )
    # At fs=1e6, 1.0015 ms == 1001.5 samples (err 1.5 <= 2.0)
    assert (
        score_structured_v1_example(
            '{"v":1,"items":[{"slot":"onset","kind":"scalar","value":1.0015,"unit":"ms"}],"evidence":[[1000,2000]]}',
            targets=t_time,
            fs_hz=1_000_000.0,
        )["correct"]
        is True
    )


def _wrap_tiny_backbone_checkpointed(tiny_qwen: TinyHybridQwen35) -> torch.nn.Module:
    class _CkptBackbone(torch.nn.Module):
        def __init__(self, inner: TinyHybridQwen35) -> None:
            super().__init__()
            self.lm = inner.model.language_model

        def forward(
            self,
            inputs_embeds: torch.Tensor,
            attention_mask: torch.Tensor | None = None,
            position_ids: torch.Tensor | None = None,
            use_cache: bool = False,
        ) -> dict[str, torch.Tensor]:
            h = inputs_embeds
            for layer in self.lm.layers:
                def _fn(inp: torch.Tensor, ly=layer) -> torch.Tensor:
                    out, _ = ly(inp, past_layer_state=None)
                    return out
                h = ckpt.checkpoint(_fn, h, use_reentrant=False)
            h = self.lm.norm(h)
            return {"last_hidden_state": h}

    return _CkptBackbone(tiny_qwen)


def test_f1_4_frozen_decoder_checkpointing_chunked_ce_and_accum_grad() -> None:
    torch.manual_seed(14404)
    base = TinyHybridQwen35(vocab_size=128, hidden_size=320, intermediate_size=640, num_layers=2)
    for p in base.parameters():
        p.requires_grad_(False)
    backbone = _wrap_tiny_backbone_checkpointed(base)

    class _DummyTok:
        eos_token_id = 2

        def apply_chat_template(self, msgs, tokenize=False, add_generation_prompt=True, enable_thinking=False):
            return f"<|im_start|>user\n{msgs[0]['content']}<|im_end|>\n<|im_start|>assistant\n"

    pre_s, post_s = format_qwen35_signal_prompt(_DummyTok(), "Test prompt", enable_thinking=False)
    assert "<think>" not in post_s

    rng = np.random.default_rng(14405)
    iq = (rng.normal(0.0, 0.2, (2, PAGE_SAMPLES)) + 1j * rng.normal(0.0, 0.2, (2, PAGE_SAMPLES))).astype(np.complex64)
    metas = [AcquisitionMetadata(sample_rate_hz=1e6, center_freq_hz=2.45e9) for _ in range(2)]

    # 1. Verify gradient flow into full and raw_only frontends under frozen checkpointed backbone
    for mode in ("full", "raw_only"):
        fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode=mode, seed=14001)
        opt = build_frontend_optimizer(fe, lr=2e-4)
        opt.zero_grad(set_to_none=True)

        txt_pre = base.get_input_embeddings()(torch.randint(0, 128, (1, 4))).detach()
        sig_e = fe.forward_pages(iq[:1], metas[:1], out_dtype=torch.float32)
        txt_post = base.get_input_embeddings()(torch.randint(0, 128, (1, 8))).detach()
        inp = torch.cat([txt_pre, sig_e, txt_post], dim=1)
        assert inp.requires_grad is True

        seq_len = inp.shape[1]
        labels = torch.full((1, seq_len), -100, dtype=torch.long)
        labels[:, -6:] = torch.randint(0, 128, (1, 6))
        attn = torch.ones((1, seq_len), dtype=torch.long)
        pos = torch.arange(seq_len, dtype=torch.long).unsqueeze(0)

        loss_sum, n_sup = run_frozen_qwen_forward_step(
            backbone,
            base.lm_head,
            inp,
            attn,
            pos,
            labels,
            chunk_size=2,
        )
        assert n_sup == 6
        (loss_sum / float(n_sup)).backward()

        assert fe.raw_proj.raw_weight.grad is not None
        assert float(fe.raw_proj.raw_weight.grad.abs().max().item()) > 0.0
        assert fe.meta_proj.raw_weight.grad is not None
        assert fe.raw_proj.log_beta.grad is not None
        if mode == "full":
            assert fe.spec_proj.raw_weight.grad is not None
            assert float(fe.spec_proj.raw_weight.grad.abs().max().item()) > 0.0
        else:
            assert fe.spec_proj.raw_weight.grad is None
        opt.step()
        assert fe.max_isometry_error()["max"] < 1e-5

    # 2. Verify window-normalized chunked accumulation gradient matches full-vocab FP32 CE exactly
    fe_a = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, ablation_mode="full", seed=14001)
    fe_b = copy.deepcopy(fe_a)

    # Two examples with unequal supervised answer lengths (n_sup=4 and n_sup=7, N_sup_W=11)
    seqs = []
    for k, n_ans in enumerate((4, 7)):
        pre = base.get_input_embeddings()(torch.tensor([[1, 2, 3]])).detach()
        ans = base.get_input_embeddings()(torch.randint(0, 128, (1, n_ans))).detach()
        lbl = torch.full((1, 3 + TOTAL_PAGE_TOKENS + n_ans), -100, dtype=torch.long)
        lbl[:, -n_ans:] = torch.randint(0, 128, (1, n_ans))
        seqs.append((iq[k : k + 1], metas[k : k + 1], pre, ans, lbl))

    # Path A: chunked accumulation normalized by N_sup_W = 11
    n_sup_w = 11
    for iq_k, m_k, pre_k, ans_k, lbl_k in seqs:
        sig_k = fe_a.forward_pages(iq_k, m_k, out_dtype=torch.float32)
        inp_k = torch.cat([pre_k, sig_k, ans_k], dim=1)
        pos_k = torch.arange(inp_k.shape[1], dtype=torch.long).unsqueeze(0)
        attn_k = torch.ones((1, inp_k.shape[1]), dtype=torch.long)
        ls, _ = run_frozen_qwen_forward_step(backbone, base.lm_head, inp_k, attn_k, pos_k, lbl_k, chunk_size=3)
        (ls / float(n_sup_w)).backward()

    # Path B: explicit full-vocab FP32 cross-entropy over concatenated supervised logits
    total_ce = torch.zeros((), dtype=torch.float32)
    for iq_k, m_k, pre_k, ans_k, lbl_k in seqs:
        sig_k = fe_b.forward_pages(iq_k, m_k, out_dtype=torch.float32)
        inp_k = torch.cat([pre_k, sig_k, ans_k], dim=1)
        pos_k = torch.arange(inp_k.shape[1], dtype=torch.long).unsqueeze(0)
        attn_k = torch.ones((1, inp_k.shape[1]), dtype=torch.long)
        h_k = backbone(inputs_embeds=inp_k, attention_mask=attn_k, position_ids=pos_k, use_cache=False)["last_hidden_state"]
        logits_k = base.lm_head(h_k[:, :-1, :]).reshape(-1, 128).float()
        targets_k = lbl_k[:, 1:].reshape(-1)
        total_ce = total_ce + F.cross_entropy(logits_k, targets_k, ignore_index=-100, reduction="sum")
    (total_ce / float(n_sup_w)).backward()

    for (na, pa), (nb, pb) in zip(fe_a.named_parameters(), fe_b.named_parameters()):
        assert na == nb
        assert pa.grad is not None and pb.grad is not None
        diff = float((pa.grad - pb.grad).abs().max().item())
        assert diff < 1e-5, f"Gradient mismatch on {na}: {diff}"


def test_f1_5_config_report_gating_and_plotting_png(tmp_path: Path) -> None:
    cfg = load_stage14b_config()
    assert cfg["model_id"] == "Qwen/Qwen3.5-4B"
    assert cfg["model_revision"] == "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
    assert cfg["baselines"] == ["full", "raw_only"]
    assert cfg["training"]["target_student_tokens"] == 250000
    assert cfg["eval"]["dev_pairs_per_primary_family"] == 500
    assert set(cfg["frozen_abstention_reasons"]) == set(FROZEN_ABSTENTION_REASONS)

    rep = {
        "step5_telemetry": {"saved": True, "steps": 30, "peak_vram_gb": 10.08, "tokens_per_sec": 341.5},
        "primary_families": {
            "amplitude_ordering": {"num_pairs": 500, "both_correct_acc": 0.80, "evidence_swap_acc": 0.50, "opposite_binary_pairs": True, "declared_pair_chance": 0.50, "marginal_acc": 0.88},
            "signed_frequency_offset": {"num_pairs": 500, "both_correct_acc": 0.76, "evidence_swap_acc": 0.12, "opposite_binary_pairs": True, "declared_pair_chance": 0.50, "marginal_acc": 0.84},
            "c5_relative_phase": {"num_pairs": 500, "both_correct_acc": 0.74, "evidence_swap_acc": 0.10, "opposite_binary_pairs": True, "declared_pair_chance": 0.50, "marginal_acc": 0.82},
        },
        "secondary_families": {
            "timing_onset_offset_duration": {"accuracy": 0.78},
            "unit_conversion": {"accuracy": 0.81},
            "multisource_description": {"event_f1": 0.82},
            "unidentifiable_abstention": {"rate": 0.91, "answerable_coverage": 0.85},
        },
        "reversibility_audit": {
            "isometry_max_error": 5.8e-7,
            "bf16_nrmse_lt_2pct_frac": 1.0,
            "stress_median_nrmse_pct": 0.23,
            "stress_p99_nrmse_pct": 0.27,
            "stress_max_nrmse_pct": 0.30,
            "silence_max_abs": 0.0,
            "weak_30dbc_recovery": 1.0,
        },
        "raw_only_primary_families": {
            "amplitude_ordering": {"num_pairs": 500, "both_correct_acc": 0.78, "evidence_swap_acc": 0.50},
            "signed_frequency_offset": {"num_pairs": 500, "both_correct_acc": 0.74, "evidence_swap_acc": 0.10},
            "c5_relative_phase": {"num_pairs": 500, "both_correct_acc": 0.52, "evidence_swap_acc": 0.10},
        },
    }
    assert evaluate_stage14b_gates_local(rep)["stage14b_status"] == ga.evaluate_stage14b_gates(rep)["stage14b_status"] == "PASSED"

    rep_fb = copy.deepcopy(rep)
    rep_fb["primary_families"]["c5_relative_phase"]["both_correct_acc"] = 0.55
    assert (
        evaluate_stage14b_gates_local(rep_fb)["stage14b_status"]
        == ga.evaluate_stage14b_gates(rep_fb)["stage14b_status"]
        == "FAILED_FALLBACK_ELIGIBLE"
    )

    p1 = plot_stage14b_summary(
        rep,
        tmp_path / "stage14b_summary.png",
        train_history={
            "full": [{"tokens": 4096, "loss": 3.2}, {"tokens": 8192, "loss": 2.4}],
            "raw_only": [{"tokens": 4096, "loss": 3.3}, {"tokens": 8192, "loss": 2.7}],
        },
    )
    p2 = plot_stage14b_reversibility_c5(
        rep["reversibility_audit"],
        {"full_both_correct_acc": 0.74, "full_evidence_swap_acc": 0.10, "raw_only_both_correct_acc": 0.52, "raw_only_evidence_swap_acc": 0.10},
        tmp_path / "stage14b_reversibility_c5.png",
    )
    for png_p in (p1, p2):
        assert png_p.is_file()
        assert png_p.read_bytes()[:8] == b"\x89PNG\r\n\x1a\n"

    # Hygiene check on new M2 source/config files
    s14_dir = Path(__file__).resolve().parents[1]
    for rel in (
        "iq_frontend.py",
        "public_datasets.py",
        "analytic_sim.py",
        "atomic_suite.py",
        "structured_eval.py",
        "stage14b_align.py",
        "plotting.py",
        "launch_colab_stage14b.py",
        "configs/stage14b_align.json",
        "tests/test_stage14b.py",
    ):
        assert check_hygiene(s14_dir / rel)["hygiene_hits"] == 0
