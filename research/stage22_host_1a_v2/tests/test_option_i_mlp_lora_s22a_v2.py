"""Standalone CPU regressions for Dot #77 opt-in `P3.3` 8L Prefix-Latched MLP LoRA (`r=8`)."""
from __future__ import annotations

import hashlib
import math
from pathlib import Path

import pytest
import torch
import torch.nn as nn

from research.stage20_rcg_rnd.lora_cache_s20 import (
    build_causal_gate_mask,
    load_s20_host_bundle,
    modality_gate_context,
    render_s20_chat_segments,
)
from research.stage22_host_1a_v2.option_i_mlp_lora_s22a_v2 import (
    MLP_LORA_P33_DEFAULT_ENABLED,
    MLP_LORA_P33_EXPECTED_ADDED_PARAMS_4B,
    MLP_LORA_P33_EXPECTED_TOTAL_PARAMS_4B,
    MLP_LORA_P33_EXPECTED_WRAPPERS_4B,
    MLP_LORA_P33_FULL_ATTN_LAYERS,
    MLP_LORA_P33_RANK,
    MLP_LORA_P33_SCALING,
    QWEN35_4B_HIDDEN_SIZE,
    QWEN35_4B_INTERMEDIATE_SIZE,
    audit_p33_arm1_whitelist,
    collect_p33_split_lora_params,
    compare_paired_root_outcomes,
    compute_qkvo_mlp_grad_and_delta_norms,
    create_p33_optimizer,
    evaluate_p3_3_stage1_part2_gate,
    inject_p33_arm1_qkvo_plus_mlp_lora,
    verify_shared_qkvo_init_equality,
)
from research.stage22_host_1a_v2.train_eval_s22a_v2 import (
    S22AV2TrainConfig,
    audit_s22a_v2_lora_whitelist,
    inject_s22a_v2_lora,
    snapshot_s22a_v2_lora_weights,
)

PKG_DIR = Path(__file__).resolve().parents[1]


def test_01_default_off_and_legacy_sha256sums_intact() -> None:
    assert MLP_LORA_P33_DEFAULT_ENABLED is False
    assert abs(MLP_LORA_P33_SCALING - math.sqrt(2.0)) < 1e-12
    sums_path = PKG_DIR / "SHA256SUMS"
    assert sums_path.is_file()
    checked = 0
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected_hex, rel = line.split(None, 1)
        rel = rel.lstrip("*")
        actual_hex = hashlib.sha256((PKG_DIR / rel).read_bytes()).hexdigest()
        assert actual_hex == expected_hex, f"Legacy frozen file drifted: {rel}"
        checked += 1
    assert checked >= 6


def test_02_arm0_legacy_whitelist_untouched_and_arm1_strict_whitelist() -> None:
    b0 = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
    m0 = inject_s22a_v2_lora(b0.model, init_seed=22100, p0_act_active_q_only=True, isolate_q_gate=True)
    assert m0["audit_passed"] is True

    b1 = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
    m1 = inject_p33_arm1_qkvo_plus_mlp_lora(b1.model, init_seed=22100)
    assert m1["arm1_whitelist_audit"]["passed"] is True
    assert m1["arm1_whitelist_audit"]["n_mlp_wrappers"] == 2 * len(m1["arm1_whitelist_audit"]["allowed_layer_indices"])
    assert m1["arm1_whitelist_audit"]["n_qkvo_wrappers"] == 4 * len(m1["arm1_whitelist_audit"]["allowed_layer_indices"])

    # Legacy whitelist MUST still reject Arm 1 (proves legacy audit was NOT weakened!)
    with pytest.raises(RuntimeError):
        audit_s22a_v2_lora_whitelist(
            b1.model,
            allowed_layer_indices=m1["arm1_whitelist_audit"]["allowed_layer_indices"],
            is_qwen35_4b=False,
        )

    # Unfreezing a frozen base parameter MUST fail Arm 1 strict audit!
    first_frozen = next(p for n, p in b1.model.named_parameters() if not p.requires_grad)
    first_frozen.requires_grad_(True)
    with pytest.raises(RuntimeError, match="non_lora_trainable"):
        audit_p33_arm1_whitelist(
            b1.model,
            allowed_layer_indices=m1["arm1_whitelist_audit"]["allowed_layer_indices"],
            is_qwen35_4b=False,
        )


def test_03_exact_4b_meta_shape_param_counts_and_shape_guard() -> None:
    class _FakeAttn(nn.Module):
        def __init__(self, hidden: int = QWEN35_4B_HIDDEN_SIZE, n_heads: int = 16, n_kv: int = 4, hd: int = 256) -> None:
            super().__init__()
            self.head_dim = hd
            self.q_proj = nn.Linear(hidden, 2 * n_heads * hd, bias=False, device="meta")
            self.k_proj = nn.Linear(hidden, n_kv * hd, bias=False, device="meta")
            self.v_proj = nn.Linear(hidden, n_kv * hd, bias=False, device="meta")
            self.o_proj = nn.Linear(n_heads * hd, hidden, bias=False, device="meta")

    class _FakeMLP(nn.Module):
        def __init__(self, hidden: int = QWEN35_4B_HIDDEN_SIZE, inter: int = QWEN35_4B_INTERMEDIATE_SIZE) -> None:
            super().__init__()
            self.gate_proj = nn.Linear(hidden, inter, bias=False, device="meta")
            self.up_proj = nn.Linear(hidden, inter, bias=False, device="meta")
            self.down_proj = nn.Linear(inter, hidden, bias=False, device="meta")

    class _FakeLayer(nn.Module):
        def __init__(self, is_full: bool, inter: int = QWEN35_4B_INTERMEDIATE_SIZE) -> None:
            super().__init__()
            if is_full:
                self.self_attn = _FakeAttn()
            else:
                self.linear_attn = nn.Linear(QWEN35_4B_HIDDEN_SIZE, QWEN35_4B_HIDDEN_SIZE, bias=False, device="meta")
            self.mlp = _FakeMLP(inter=inter)

    class _Fake4B(nn.Module):
        def __init__(self, inter: int = QWEN35_4B_INTERMEDIATE_SIZE) -> None:
            super().__init__()
            self.layers = nn.ModuleList(
                [_FakeLayer(is_full=(i in MLP_LORA_P33_FULL_ATTN_LAYERS), inter=inter) for i in range(32)]
            )

    m4b = _Fake4B()
    res = inject_p33_arm1_qkvo_plus_mlp_lora(m4b, init_seed=22100)
    wl = res["arm1_whitelist_audit"]
    assert wl["passed"] is True
    assert wl["n_qkvo_wrappers"] == 32
    assert wl["n_mlp_wrappers"] == 24
    assert wl["n_total_wrappers"] == MLP_LORA_P33_EXPECTED_WRAPPERS_4B == 56
    assert wl["n_trainable_tensors"] == 112
    assert wl["qkvo_trainable_params"] == 2_621_440
    assert wl["mlp_trainable_params"] == MLP_LORA_P33_EXPECTED_ADDED_PARAMS_4B == 2_260_992
    assert wl["total_trainable_params"] == MLP_LORA_P33_EXPECTED_TOTAL_PARAMS_4B == 4_882_432

    # Wrong intermediate_size MUST fail closed with CPU HOLD!
    m_bad = _Fake4B(inter=8192)
    with pytest.raises(RuntimeError, match="CPU HOLD"):
        inject_p33_arm1_qkvo_plus_mlp_lora(m_bad, init_seed=22100)


def test_04_matched_init_tensor_equality_and_step0_signal_logits_identical() -> None:
    b0 = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
    b1 = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
    # Sync base weights explicitly so both mock bundles share identical base weights
    b1.model.load_state_dict(b0.model.state_dict())

    inject_s22a_v2_lora(b0.model, init_seed=22100, p0_act_active_q_only=True, isolate_q_gate=True)
    snap0 = snapshot_s22a_v2_lora_weights(b0.model)

    m1 = inject_p33_arm1_qkvo_plus_mlp_lora(b1.model, init_seed=22100, shared_qkvo_snap=snap0)
    assert m1["matched_init_audit"]["shared_qkvo_bitwise_equal"] is True
    assert m1["matched_init_audit"]["mlp_b_zero_at_init"] is True
    verify_shared_qkvo_init_equality(b1.model, snap0)

    # Initial signal-on forward logits at step 0 (B=0 on MLP) MUST be bit-identical between Arm 0 and Arm 1!
    p_ids, sig_ids, s_ids = render_s20_chat_segments(b0.tokenizer, user_suffix="\n</iq_signal>\nTask: SIGN\nReply:", signal_text="T0")
    assert sig_ids is not None
    seq = list(p_ids) + list(sig_ids) + list(s_ids)
    ids_t = torch.tensor([seq], dtype=torch.long)
    sig_m = torch.zeros((1, len(seq)), dtype=torch.bool)
    sig_m[0, len(p_ids) : len(p_ids) + len(sig_ids)] = True
    g_s, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=len(seq), signal_token_mask=sig_m, device=torch.device("cpu"))
    with torch.no_grad(), modality_gate_context(g_s):
        out0 = b0.model(input_ids=ids_t, attention_mask=torch.ones_like(ids_t), use_cache=False).logits
        out1 = b1.model(input_ids=ids_t, attention_mask=torch.ones_like(ids_t), use_cache=False).logits
    assert torch.equal(out0, out1)


def test_05_nonzero_mlp_adapter_clean_bypass_deceptive_text_and_nan_direct_return() -> None:
    b = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
    # 1. Plain text AND deceptive text containing literal '<iq_signal>' BEFORE any LoRA injection
    plain_ids = torch.tensor([[1, 2, 3, 4, 5, 6]], dtype=torch.long)
    dec_p, dec_sig, dec_s = render_s20_chat_segments(
        b.tokenizer, user_suffix="Plain question about <iq_signal>fake table</iq_signal> without signal", signal_text=None
    )
    assert dec_sig is None
    deceptive_ids = torch.tensor([list(dec_p) + list(dec_s)], dtype=torch.long)

    p_ids, sig_ids, s_ids = render_s20_chat_segments(b.tokenizer, user_suffix="\n</iq_signal>\nTask: JUMP\nReply:", signal_text="ROW0|ROW1")
    assert sig_ids is not None
    sig_seq = torch.tensor([list(p_ids) + list(sig_ids) + list(s_ids)], dtype=torch.long)
    sig_start, sig_end = len(p_ids), len(p_ids) + len(sig_ids)

    with torch.no_grad():
        native_plain = b.model(input_ids=plain_ids, attention_mask=torch.ones_like(plain_ids), use_cache=False).logits.clone()
        native_deceptive = b.model(input_ids=deceptive_ids, attention_mask=torch.ones_like(deceptive_ids), use_cache=False).logits.clone()
        native_sig = b.model(input_ids=sig_seq, attention_mask=torch.ones_like(sig_seq), use_cache=False).logits.clone()

    # 2. Inject Arm 1 and set NON-ZERO weights on MLP lora_B ONLY (keeping QKVO B=0 to isolate MLP!)
    inject_p33_arm1_qkvo_plus_mlp_lora(b.model, init_seed=22100)
    split = collect_p33_split_lora_params(b.model)
    with torch.no_grad():
        for name, p in split["mlp"]:
            if name.endswith(".lora_B"):
                p.fill_(0.05)

    # 2a. state=None -> bitwise identical!
    with torch.no_grad():
        got_none = b.model(input_ids=plain_ids, attention_mask=torch.ones_like(plain_ids), use_cache=False).logits
    assert torch.equal(got_none, native_plain)

    # 2b. mode="frozen" -> bitwise identical!
    g_frz, _ = build_causal_gate_mask("frozen", batch_size=1, seq_len=plain_ids.shape[1], signal_token_mask=torch.ones_like(plain_ids, dtype=torch.bool), device=torch.device("cpu"))
    with torch.no_grad(), modality_gate_context(g_frz):
        got_frz = b.model(input_ids=plain_ids, attention_mask=torch.ones_like(plain_ids), use_cache=False).logits
    assert torch.equal(got_frz, native_plain)

    # 2c. Deceptive literal "<iq_signal>" text with zero signal mask -> bitwise identical!
    g_dec, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=deceptive_ids.shape[1], signal_token_mask=torch.zeros_like(deceptive_ids, dtype=torch.bool), device=torch.device("cpu"))
    assert g_dec.clean_bypass is True
    with torch.no_grad(), modality_gate_context(g_dec):
        got_dec = b.model(input_ids=deceptive_ids, attention_mask=torch.ones_like(deceptive_ids), use_cache=False).logits
    assert torch.equal(got_dec, native_deceptive)

    # 2d. Real signal prefix_latched: tokens BEFORE sig_start == 0 delta; tokens AT/AFTER sig_start strictly NON-ZERO!
    sig_m = torch.zeros_like(sig_seq, dtype=torch.bool)
    sig_m[0, sig_start:sig_end] = True
    g_sig, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=sig_seq.shape[1], signal_token_mask=sig_m, device=torch.device("cpu"))
    assert g_sig.clean_bypass is False
    with torch.no_grad(), modality_gate_context(g_sig):
        got_sig = b.model(input_ids=sig_seq, attention_mask=torch.ones_like(sig_seq), use_cache=False).logits
    if sig_start > 0:
        assert torch.equal(got_sig[:, :sig_start, :], native_sig[:, :sig_start, :])
    after_diff = float((got_sig[:, sig_start:, :] - native_sig[:, sig_start:, :]).abs().max().item())
    assert after_diff > 1e-4, f"Non-zero MLP LoRA failed to affect signal-on logits: diff={after_diff}"

    # 2e. Consecutive clean call after exiting signal context -> bitwise identical!
    with torch.no_grad():
        got_after = b.model(input_ids=plain_ids, attention_mask=torch.ones_like(plain_ids), use_cache=False).logits
    assert torch.equal(got_after, native_plain)

    # 2f. NaN direct-return proof: put NaN in MLP lora_B -> clean bypass MUST STILL return exact finite native_plain!
    with torch.no_grad():
        for name, p in split["mlp"]:
            if name.endswith(".lora_B"):
                p.fill_(float("nan"))
    with torch.no_grad(), modality_gate_context(g_dec):
        got_nan_guard = b.model(input_ids=deceptive_ids, attention_mask=torch.ones_like(deceptive_ids), use_cache=False).logits
    assert torch.isfinite(got_nan_guard).all() and torch.equal(got_nan_guard, native_deceptive)


def test_06_signal_state_gradients_step1_b_step2_a_and_frozen_base_untouched() -> None:
    b = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
    inject_p33_arm1_qkvo_plus_mlp_lora(b.model, init_seed=22100)
    init_snap = snapshot_s22a_v2_lora_weights(b.model)
    frozen_snap = {n: p.detach().clone() for n, p in b.model.named_parameters() if not p.requires_grad}

    cfg = S22AV2TrainConfig(stage_name="a_s1", lr_peak=1e-2, micro_batch_size=1)
    opt, opt_meta = create_p33_optimizer(b.model, cfg, arm="arm1_qkvo_plus_8l_mlp_r8", device_type="cpu")
    assert opt_meta["n_mlp_tensors"] > 0 and opt_meta["n_qkvo_tensors"] > 0

    ids = torch.tensor([[1, 2, 3, 4, 5, 6]], dtype=torch.long)
    sig_m = torch.tensor([[False, True, True, False, False, False]], dtype=torch.bool)
    g_s, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=6, signal_token_mask=sig_m, device=torch.device("cpu"))
    split = collect_p33_split_lora_params(b.model)

    # Step 1: B=0 -> MLP B receives finite non-zero grad & updates; MLP A grad is zero at step 1
    b.model.train(True)
    opt.zero_grad(set_to_none=True)
    with modality_gate_context(g_s):
        loss1 = b.model(input_ids=ids, attention_mask=torch.ones_like(ids), use_cache=False).logits[:, -1, 0].sum()
        loss1.backward()
    norms1 = compute_qkvo_mlp_grad_and_delta_norms(b.model, init_snap)
    assert math.isfinite(norms1["grad_norm_mlp"]) and norms1["grad_norm_mlp"] > 0.0
    mlp_b_grads_1 = [p.grad for n, p in split["mlp"] if n.endswith(".lora_B")]
    assert all(g is not None and torch.isfinite(g).all() and float(g.abs().max().item()) > 0.0 for g in mlp_b_grads_1)
    opt.step()

    # Step 2: now B != 0 -> BOTH MLP A and B receive finite non-zero gradients and updates!
    opt.zero_grad(set_to_none=True)
    with modality_gate_context(g_s):
        loss2 = b.model(input_ids=ids, attention_mask=torch.ones_like(ids), use_cache=False).logits[:, -1, 0].sum()
        loss2.backward()
    mlp_a_grads_2 = [p.grad for n, p in split["mlp"] if n.endswith(".lora_A")]
    assert all(g is not None and torch.isfinite(g).all() and float(g.abs().max().item()) > 0.0 for g in mlp_a_grads_2)
    opt.step()

    norms2 = compute_qkvo_mlp_grad_and_delta_norms(b.model, init_snap)
    assert norms2["delta_norm_mlp"] > 0.0 and norms2["delta_norm_qkvo"] > 0.0
    # ALL frozen parameters strictly unchanged!
    for n, p in b.model.named_parameters():
        if not p.requires_grad:
            assert torch.equal(p.detach(), frozen_snap[n]), f"Frozen param mutated: {n}"


def test_07_paired_four_cell_comparator_and_stage1_stoploss_gate() -> None:
    a0 = [{"root_id": f"r{i}", "strict_pair_full_grounded": (i < 2)} for i in range(8)]
    a1 = [{"root_id": f"r{i}", "strict_pair_full_grounded": (i < 6)} for i in range(8)]
    cmp = compare_paired_root_outcomes(a0, a1)
    assert cmp["four_cell_counts"] == {"both_pass": 2, "arm0_only": 0, "arm1_only": 4, "neither": 2}
    assert cmp["net_arm1_minus_arm0"] == 4

    prim = {
        tk: {"full_grounded": 7, "final_ans": 7, "ev_flips": 0, "power68_ans": 0, "null68_ans": 0, "wr_orig_full": 0}
        for tk in ("SIGN", "AXIS", "PHASE", "SEL")
    }
    prim["JUMP"] = {
        "full_grounded": 7, "final_ans": 7, "ev_flips": 0, "power68_ans": 0, "null68_ans": 0, "wr_orig_full": 0,
        "jump_anchors": 8, "jump_axes": 7, "jump_both_signs": 7, "jump_edges": 7, "jump_e_vector": 7,
        "jump_degrees": 7, "jump_clean_page_ans": 7, "jump_star_page_ans": 7,
    }
    g_go = evaluate_p3_3_stage1_part2_gate(primary_summary_by_task=prim, bypass_all_zero=True, n_part2_pages_scored=140)
    assert g_go["proceed_to_paired_part3"] is True

    prim_bad = dict(prim)
    prim_bad["JUMP"] = dict(prim["JUMP"], jump_axes=6)
    g_stop = evaluate_p3_3_stage1_part2_gate(primary_summary_by_task=prim_bad, bypass_all_zero=True, n_part2_pages_scored=140)
    assert g_stop["proceed_to_paired_part3"] is False
    assert "JUMP_axes_ge_7_of_8" in g_stop["failed_checks"]
