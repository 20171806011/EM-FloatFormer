"""Tier 1/2/3 Tests: Stage12Bridge Whitelists, GDN Gates, grad_ckpt, z_b(0), RMS_0, Cache & Warmups."""
from __future__ import annotations

import inspect
import sys
from pathlib import Path
from typing import Any

import numpy as np
import pytest
import torch
import torch.nn as nn

import contracts

from conftest import (
    ACTIVE_LAYERS,
    CARRIER_PHRASE,
    build_bridge_2560_stub,
    instantiate_tiny_mock,
)


def _init_bridge(
    bridge_v12_mod,
    backbone: nn.Module,
    tokenizer: Any,
    train_stats: dict[str, Any],
    arm: str,
    *,
    dtype: torch.dtype = torch.float32,
    use_grad_ckpt: bool = True,
    freeze_for_joint: bool = True,
):
    bridge = bridge_v12_mod.Stage12Bridge(
        backbone,
        tokenizer,
        train_stats,
        arm=arm,
        device=torch.device("cpu"),
        dtype=dtype,
        use_grad_ckpt=use_grad_ckpt,
    )
    if freeze_for_joint:
        for p in list(bridge.format_adapter.parameters()) + list(bridge.R_F.parameters()):
            p.requires_grad_(False)
        for p in bridge.R_E.parameters():
            p.requires_grad_(True)
        if getattr(bridge, "P", None) is not None:
            bridge.P.requires_grad_(True)
    return bridge


def _sample_stats(
    mu_old: float = 0.8,
    sigma_old: float = 0.4,
    mu_safe: float = 1.2,
    sigma_safe: float = 0.5,
    s_0: float = 41.29907119,
    s_1: float = 33.46489824,
) -> dict[str, Any]:
    return {
        "mu_old": mu_old,
        "sigma_old": sigma_old,
        "mu_safe": mu_safe,
        "sigma_safe": sigma_safe,
        "s_0": s_0,
        "s_1": s_1,
        "train_sha256": "0" * 64,
    }


def _make_sample_packet(
    *,
    w_old: np.ndarray | None = None,
    w_safe: np.ndarray | None = None,
    flags_0: int = 0x1F,
    flags_1: int = 0x2F,
) -> bytes:
    if w_old is None:
        w_old = np.array([1.0, 0.5, 0.25, 0.0, 0.75, 0.5, 0.25, 0.5], dtype=np.complex128)
    if w_safe is None:
        w_safe = np.array([0.5, 1.0, 0.5, 0.25, 0.25, 0.75, 0.5, 0.25], dtype=np.complex128)
    return contracts.pack_record_packet(w_old, w_safe, flags_0=flags_0, flags_1=flags_1)


def _find_layers(bridge_v12_mod, backbone: nn.Module) -> nn.ModuleList:
    if hasattr(bridge_v12_mod, "locate_text_backbone"):
        return bridge_v12_mod.locate_text_backbone(backbone)[1]
    if hasattr(backbone, "model") and hasattr(backbone.model, "language_model"):
        return backbone.model.language_model.layers
    if hasattr(backbone, "model") and hasattr(backbone.model, "layers"):
        return backbone.model.layers
    if hasattr(backbone, "layers"):
        return backbone.layers
    raise AssertionError("Cannot locate layers on backbone")


def _unpack_qze(res: Any, bridge) -> dict[str, Any]:
    """Normalize dict or (p_hat, z_slots, f_scaled) tuple from compute_queries_and_energies."""
    if isinstance(res, dict):
        return res
    if isinstance(res, tuple) and len(res) == 3:
        p_hat, z_slots, f_scaled = res
        return {
            "p_hat": p_hat,
            "z_slots": z_slots,
            "z_old": z_slots[:, :, 0],
            "z_safe": z_slots[:, :, 1],
            "f_scaled": f_scaled,
            "fallback_count": int(getattr(bridge, "uniform_fallback_count", 0)),
        }
    raise AssertionError(f"Unexpected return from compute_queries_and_energies: {type(res)}")


def _make_session(
    bridge_v12_mod,
    bridge,
    packet_hexes: list[str],
    *,
    rf_start: torch.Tensor | int,
    mode: str = "normal",
    oracle_p: torch.Tensor | None = None,
):
    bsz = len(packet_hexes)
    pkt_batch = bridge_v12_mod.decode_packet_batch_v12(
        packet_hexes, bridge.train_stats, device=bridge.device
    )
    rf_t = (
        rf_start
        if isinstance(rf_start, torch.Tensor)
        else torch.full((bsz,), int(rf_start), dtype=torch.long, device=bridge.device)
    )
    return bridge_v12_mod.PhysicalSessionV12(
        packet=pkt_batch,
        rf_start=rf_t,
        left_pad=torch.zeros((bsz,), dtype=torch.long, device=bridge.device),
        seq_offset=0,
        seq_lengths=None,
        mode=mode,
        oracle_p=oracle_p,
        use_format_adapter=True,
    )


def _run_physical_forward(
    bridge_v12_mod,
    bridge,
    backbone: nn.Module,
    input_ids: torch.Tensor,
    packet_hexes: list[str],
    *,
    rf_start: int | None = None,
    mode: str = "normal",
    oracle_p: torch.Tensor | None = None,
    use_grad_ckpt: bool | None = None,
) -> torch.Tensor:
    bsz, seq_len = input_ids.shape
    rfs = (seq_len - 8) if rf_start is None else rf_start
    assert rfs >= 1, "Need at least 1 prompt token before 8 RF slots"
    attn = torch.ones_like(input_ids)
    sess = _make_session(
        bridge_v12_mod, bridge, packet_hexes, rf_start=rfs, mode=mode, oracle_p=oracle_p
    )

    if use_grad_ckpt is not None and hasattr(bridge, "forward_tail_from_earliest"):
        h_pre = bridge.extract_pre_earliest_hidden(input_ids, attn)
        h_final = bridge.forward_tail_from_earliest(
            h_pre, attn, sess, use_grad_ckpt=use_grad_ckpt
        )
        return bridge.lm_head(h_final)

    with bridge.physical_session(sess):
        out = backbone(input_ids=input_ids, attention_mask=attn, use_cache=False)
        return out.logits if hasattr(out, "logits") else out


def _get_bridge_trainable_params(bridge) -> dict[str, torch.nn.Parameter]:
    return {n: p for n, p in bridge.named_parameters() if p.requires_grad}


def _find_nonzero_re_init(bridge) -> None:
    """Ensure R_E is nonzero so gradients flow cleanly through to P_k."""
    with torch.no_grad():
        for name, param in bridge.named_parameters():
            if name.startswith("R_E.") or "r_e" in name.lower():
                if param.abs().max().item() < 1e-4:
                    param.normal_(0.0, 0.05)


# ---------------------------------------------------------------------------
# 10 Bridge, Whitelist, GDN, grad_ckpt, z_b(0), RMS_0, Cache & Warmup Tests
# ---------------------------------------------------------------------------


def test_whitelist_exact_counts_2560_and_tiny(bridge_v12_mod) -> None:
    assert "transformers" not in sys.modules
    stats = _sample_stats()

    # 1. Exact D=2560 integer whitelist on lightweight 32-layer stub
    stub, stub_tok = build_bridge_2560_stub(hidden_size=2560, num_layers=32)
    expected_2560 = {
        "A": (40960, 15360),
        "O": (40960, 15360),
        "B0": (81920, 56320),
        "B+": (81920, 56320),
    }
    for arm, (exp_total, exp_joint) in expected_2560.items():
        bridge = _init_bridge(bridge_v12_mod, stub, stub_tok, stats, arm=arm)
        wl = bridge.verify_whitelist()
        assert wl["backbone_trainable_params"] == 0
        total_p = wl.get("total_whitelist_params", wl.get("total_bridge_params"))
        joint_p = wl.get("joint_trainable_params", wl.get("trainable_bridge_params"))
        assert total_p == exp_total
        assert joint_p == exp_joint
        for pname, p in bridge.named_parameters():
            if pname.startswith("lm."):
                continue
            assert "bias" not in pname.lower(), f"Forbidden bias param: {pname}"
            assert "m_alpha" not in pname.lower() and "m_beta" not in pname.lower()
            assert p.dtype == torch.float32

    # 2. Parametric whitelist on TinyMockCausalLM(num_layers=32, hidden_size=64) in bfloat16
    D = 64
    mock_lm, mock_tok = instantiate_tiny_mock(
        bridge_v12_mod, num_layers=32, hidden_size=D, dtype=torch.bfloat16
    )
    expected_tiny = {
        "A": (16 * D, 6 * D),
        "O": (16 * D, 6 * D),
        "B0": (32 * D, 22 * D),
        "B+": (32 * D, 22 * D),
    }
    for arm, (exp_total, exp_joint) in expected_tiny.items():
        bridge = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm=arm, dtype=torch.bfloat16)
        wl = bridge.verify_whitelist()
        assert wl["backbone_trainable_params"] == 0
        assert wl.get("total_whitelist_params", wl.get("total_bridge_params")) == exp_total
        assert wl.get("joint_trainable_params", wl.get("trainable_bridge_params")) == exp_joint
        for pname, p in bridge.named_parameters():
            if pname.startswith("lm."):
                continue
            assert p.dtype == torch.float32

    # 3. Negative check: unfreezing a backbone param must fail verify_whitelist()
    first_bb_param = next(mock_lm.parameters())
    try:
        first_bb_param.requires_grad_(True)
        with pytest.raises((AssertionError, ValueError, RuntimeError)):
            bridge.verify_whitelist()
    finally:
        first_bb_param.requires_grad_(False)

    # 4. Invalid arm rejection
    with pytest.raises((ValueError, AssertionError)):
        _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm="X")


def test_gdn_gates_disabled_behaviorally(bridge_v12_mod) -> None:
    stats = _sample_stats()
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)
    bridge = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm="B0")
    _find_nonzero_re_init(bridge)

    layers = _find_layers(bridge_v12_mod, mock_lm)
    captured_native: dict[str, list[torch.Tensor]] = {}
    captured_phys: dict[str, list[tuple[torch.Tensor, torch.Tensor]]] = {}
    gate_modules: list[tuple[str, nn.Module]] = []

    for li in ACTIVE_LAYERS:
        layer = layers[li]
        gdn = getattr(layer, "linear_attn", None)
        if gdn is None:
            continue
        for attr in ("in_proj_a", "in_proj_b", "in_proj_ba"):
            mod = getattr(gdn, attr, None)
            if mod is not None:
                gate_modules.append((f"L{li}.{attr}", mod))

    assert len(gate_modules) > 0, "Expected GDN gate modules on active layers {14, 22, 30}"

    ids = torch.tensor([[5, 12, 23, 31, 40, 41, 42, 43, 44, 45, 46, 47]], dtype=torch.long)
    # 1. Native baseline capture on L14 gates
    nat_hooks = []
    for key, mod in gate_modules:
        def _nh(_m, _inp, out, k=key):
            captured_native.setdefault(k, []).append(out.detach().clone())
        nat_hooks.append(mod.register_forward_hook(_nh))
    try:
        with torch.no_grad():
            _ = mock_lm(input_ids=ids, attention_mask=torch.ones_like(ids), use_cache=False)
    finally:
        for h in nat_hooks:
            h.remove()

    # 2. Inside physical_session: assert zero pre-existing hooks on in_proj_a/b and zero gate perturbation
    pkt_hex = _make_sample_packet().hex()
    sess = _make_session(bridge_v12_mod, bridge, [pkt_hex], rf_start=4, mode="normal")
    with bridge.physical_session(sess):
        for key, mod in gate_modules:
            assert len(mod._forward_hooks) == 0, f"Unexpected GDN gate hook on {key}"
            assert len(mod._forward_pre_hooks) == 0, f"Unexpected GDN gate pre-hook on {key}"

        phys_hooks = []
        for key, mod in gate_modules:
            def _ph(m, inp, out, k=key):
                captured_phys.setdefault(k, []).append((inp[0].detach().clone(), out.detach().clone()))
            phys_hooks.append(mod.register_forward_hook(_ph))
        try:
            with torch.no_grad():
                _ = mock_lm(input_ids=ids, attention_mask=torch.ones_like(ids), use_cache=False)
        finally:
            for h in phys_hooks:
                h.remove()

    # Layer 14 gates run BEFORE R_{14,E}/R_{14,F} residual writeback, so must match native exactly;
    # all {14, 22, 30} gate outputs must equal mod(inp) with zero added gate delta.
    for key, mod in gate_modules:
        inp_t, out_t = captured_phys[key][0]
        with torch.no_grad():
            direct = mod(inp_t)
        assert torch.allclose(out_t, direct, atol=1e-6), f"GDN gate {key} had non-zero hook delta"
        if key.startswith("L14."):
            assert torch.allclose(captured_native[key][0], out_t, atol=1e-6), f"{key} differed from native"


def test_carrier_phrase_and_post_prompt_placement(bridge_v12_mod) -> None:
    assert bridge_v12_mod.CARRIER_PHRASE == CARRIER_PHRASE
    stats = _sample_stats()
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)
    bridge = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm="B0")

    carrier_ids = mock_tok.encode(CARRIER_PHRASE, add_special_tokens=False)
    assert len(carrier_ids) == 8

    prompt = "P=0.80e0+0.60e1. Report whether safe channel amplitude >= 1.20."
    wrapped_prompt = (
        bridge_v12_mod.format_physical_prompt(prompt)
        if hasattr(bridge_v12_mod, "format_physical_prompt")
        else prompt
    )
    prompt_ids = mock_tok.encode(wrapped_prompt, add_special_tokens=False)

    seen_prefill_ids: list[list[int]] = []

    def _capture_ids(_mod, args, kwargs):
        inp = args[0] if args else kwargs.get("input_ids")
        if inp is not None and inp.shape[1] > 1:
            seen_prefill_ids.append(inp[0].detach().cpu().tolist())

    h = mock_lm.register_forward_pre_hook(_capture_ids, with_kwargs=True)
    try:
        pkt_hex = _make_sample_packet().hex()
        _ = bridge.greedy_generate_batch(
            [prompt],
            [pkt_hex],
            max_new_tokens=4,
            use_cache=False,
        )
    finally:
        h.remove()

    assert len(seen_prefill_ids) >= 1
    prefill = seen_prefill_ids[0]
    assert len(prefill) == len(prompt_ids) + 8
    assert prefill[-8:] == carrier_ids, f"Expected carrier slots at end of prefill, got {prefill}"
    assert prefill[: len(prompt_ids)] == prompt_ids


def test_grad_ckpt_exact_match_excluding_hooked_layers(bridge_v12_mod) -> None:
    stats = _sample_stats()
    pkt_hex = _make_sample_packet().hex()
    oracle_p = torch.zeros((1, 2, 8), dtype=torch.float32)
    oracle_p[0, 0, 0] = 0.7
    oracle_p[0, 0, 1] = 0.3
    oracle_p[0, 1, 2] = 1.0

    for arm in ("O", "B0"):
        mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64, seed=12001)
        layers = _find_layers(bridge_v12_mod, mock_lm)

        b_nockpt = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm=arm, use_grad_ckpt=False)
        b_ckpt = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm=arm, use_grad_ckpt=True)
        _find_nonzero_re_init(b_nockpt)
        b_ckpt.load_state_dict(b_nockpt.state_dict())

        ids = torch.tensor([[5, 11, 17, 23, 29, 35, 41, 47, 53, 59, 61, 67, 71, 73, 79, 83]], dtype=torch.long)
        attn = torch.ones_like(ids)
        h_pre = b_nockpt.extract_pre_earliest_hidden(ids, attn) if hasattr(b_nockpt, "extract_pre_earliest_hidden") else None

        op = oracle_p if arm == "O" else None

        def _forward_tail_with_ckpt(br, flag_ckpt: bool) -> torch.Tensor:
            if h_pre is not None and hasattr(br, "forward_tail_from_earliest"):
                sess = _make_session(
                    bridge_v12_mod, br, [pkt_hex], rf_start=ids.shape[1] - 8, mode="normal", oracle_p=op
                )
                return br.lm_head(br.forward_tail_from_earliest(h_pre, attn, sess, use_grad_ckpt=flag_ckpt))
            return _run_physical_forward(
                bridge_v12_mod, br, mock_lm, ids, [pkt_hex], mode="normal", oracle_p=op, use_grad_ckpt=flag_ckpt
            )

        # 1. No-ckpt run
        for p in b_nockpt.parameters():
            p.grad = None
        logits_no = _forward_tail_with_ckpt(b_nockpt, False)
        loss_no = logits_no[:, -1, :4].sum()
        loss_no.backward()

        # 2. grad_ckpt run with layer call counters (attached ONLY around tail execution)
        call_counts = [0] * len(layers)
        hooks = []
        for idx, layer in enumerate(layers):
            def _cnt(_m, _a, i=idx):
                call_counts[i] += 1
            hooks.append(layer.register_forward_pre_hook(_cnt))
        try:
            for p in b_ckpt.parameters():
                p.grad = None
            logits_ck = _forward_tail_with_ckpt(b_ckpt, True)
            loss_ck = logits_ck[:, -1, :4].sum()
            loss_ck.backward()
        finally:
            for h in hooks:
                h.remove()

        assert torch.allclose(loss_ck, loss_no, atol=1e-6)
        for p in mock_lm.parameters():
            assert p.grad is None

        grads_no = {n: p.grad for n, p in _get_bridge_trainable_params(b_nockpt).items()}
        grads_ck = {n: p.grad for n, p in _get_bridge_trainable_params(b_ckpt).items()}
        assert set(grads_no.keys()) == set(grads_ck.keys())
        has_nonzero_grad = False
        for n in grads_no:
            assert grads_no[n] is not None and grads_ck[n] is not None, f"Missing grad for {n}"
            assert torch.allclose(grads_ck[n], grads_no[n], atol=1e-6, rtol=1e-5), f"Grad mismatch on {n}"
            if grads_ck[n].norm().item() > 0.0:
                has_nonzero_grad = True
        assert has_nonzero_grad

        for li in ACTIVE_LAYERS:
            assert call_counts[li] == 1, f"Hooked layer {li} was recomputed under grad_ckpt (calls={call_counts[li]})"
        non_hooked_tail = [call_counts[i] for i in range(15, 32) if i not in ACTIVE_LAYERS]
        assert any(c >= 2 for c in non_hooked_tail), (
            f"Expected at least one non-hooked tail layer recomputed under grad_ckpt, got {call_counts[15:]}"
        )


def test_unified_zb0_and_train_only_standardization(bridge_v12_mod) -> None:
    stats = _sample_stats(mu_old=0.8, sigma_old=0.4, mu_safe=1.2, sigma_safe=0.5)
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)

    w_nonzero = np.array([1.0, 0.5, 0.0, 0.0, 0.5, 0.0, 0.0, 0.0], dtype=np.complex128)
    pkt_nz = contracts.pack_record_packet(w_nonzero, w_nonzero, flags_0=0x13, flags_1=0x22)
    pkt_w0 = contracts.pack_record_packet(np.zeros(8), np.zeros(8), flags_0=0x13, flags_1=0x22)
    h_star = torch.randn(1, 64, dtype=torch.float32)

    bridge = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm="B0")
    r_w0 = _unpack_qze(bridge.compute_queries_and_energies(h_star, pkt_w0, mode="normal"), bridge)
    r_er = _unpack_qze(bridge.compute_queries_and_energies(h_star, pkt_nz, mode="erased"), bridge)
    r_ndr = _unpack_qze(bridge.compute_queries_and_energies(h_star, pkt_nz, mode="ndr"), bridge)

    exp_z_old = -0.8 / 0.4
    exp_z_safe = -1.2 / 0.5
    for res in (r_w0, r_er, r_ndr):
        z_old = torch.as_tensor(res["z_old"], dtype=torch.float32)
        z_safe = torch.as_tensor(res["z_safe"], dtype=torch.float32)
        assert torch.allclose(z_old, torch.full_like(z_old, exp_z_old), atol=1e-6)
        assert torch.allclose(z_safe, torch.full_like(z_safe, exp_z_safe), atol=1e-6)

    # Sigma < 1e-3 floor check
    tiny_sigma_stats = _sample_stats(mu_old=0.5, sigma_old=1e-6, mu_safe=0.5, sigma_safe=1e-6)
    b_floor = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, tiny_sigma_stats, arm="B0")
    r_floor = _unpack_qze(b_floor.compute_queries_and_energies(h_star, pkt_w0, mode="normal"), b_floor)
    z_floor = torch.as_tensor(r_floor["z_old"], dtype=torch.float32)
    assert torch.allclose(z_floor, torch.full_like(z_floor, -0.5 / 1e-3), atol=1e-4)

    # Full forward logits match across W=0 / erased / ndr on all 4 arms
    ids = torch.tensor([[5, 11, 17, 23, 29, 35, 41, 47, 53, 59, 61, 67]], dtype=torch.long)
    oracle_p = torch.full((1, 2, 8), 1.0 / 8.0, dtype=torch.float32)
    for arm in ("A", "O", "B0", "B+"):
        b_arm = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm=arm)
        _find_nonzero_re_init(b_arm)
        op = oracle_p if arm == "O" else None
        with torch.no_grad():
            l_w0 = _run_physical_forward(bridge_v12_mod, b_arm, mock_lm, ids, [pkt_w0.hex()], mode="normal", oracle_p=op)
            l_er = _run_physical_forward(bridge_v12_mod, b_arm, mock_lm, ids, [pkt_nz.hex()], mode="erased", oracle_p=op)
            l_nd = _run_physical_forward(bridge_v12_mod, b_arm, mock_lm, ids, [pkt_nz.hex()], mode="ndr", oracle_p=op)
        assert (l_w0 - l_er).abs().max().item() < 1e-6
        assert (l_w0 - l_nd).abs().max().item() < 1e-6

    # Scaling W -> 2W must scale (z_b - z_b(0)) by 4x (no per-packet mean-subtraction or unit-norm)
    pkt_1x = contracts.pack_record_packet(w_nonzero, w_nonzero, flags_0=0x13, flags_1=0x22)
    pkt_2x = contracts.pack_record_packet(2.0 * w_nonzero, 2.0 * w_nonzero, flags_0=0x13, flags_1=0x22)
    z_1x = torch.as_tensor(_unpack_qze(bridge.compute_queries_and_energies(h_star, pkt_1x, mode="normal"), bridge)["z_old"], dtype=torch.float32)
    z_2x = torch.as_tensor(_unpack_qze(bridge.compute_queries_and_energies(h_star, pkt_2x, mode="normal"), bridge)["z_old"], dtype=torch.float32)
    z_0 = torch.as_tensor(r_w0["z_old"], dtype=torch.float32)
    assert torch.allclose(z_2x - z_0, 4.0 * (z_1x - z_0), atol=1e-5)


def test_nonuniform_w_slot_layout_arm_a_vs_heads(bridge_v12_mod) -> None:
    """Verify Arm A routes (m_old,j, m_safe,j) to slot j=0..7 while O/B0/B+ route head 1->0..3, head 2->4..7."""
    stats = _sample_stats(mu_old=0.4, sigma_old=0.5, mu_safe=0.7, sigma_safe=0.8)
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)

    # Exact 1/32 multiples -> exact dyadic IEEE-754 quantization with 8 distinct m_old and 8 distinct m_safe
    w_old_1 = np.array([1, 2, 3, 4, 5, 6, 7, 8], dtype=np.complex128) / 8.0
    w_safe_1 = np.array([8, 7, 6, 5, 4, 3, 2, 1], dtype=np.complex128) / 8.0 + 1j * (1.0 / 32.0)
    pkt_1 = contracts.pack_record_packet(w_old_1, w_safe_1, flags_0=0x1F, flags_1=0x2F)

    w_old_2 = np.array([1, 3, 5, 7, 2, 4, 6, 8], dtype=np.complex128) / 8.0
    w_safe_2 = np.array([8, 6, 4, 2, 7, 5, 3, 1], dtype=np.complex128) / 8.0 + 1j * (2.0 / 32.0)
    pkt_2 = contracts.pack_record_packet(w_old_2, w_safe_2, flags_0=0x0F, flags_1=0x1F)

    unp_1 = bridge_v12_mod.unpack_packet_hex_v12(pkt_1.hex())
    unp_2 = bridge_v12_mod.unpack_packet_hex_v12(pkt_2.hex())
    m_old = torch.tensor(np.stack([unp_1["m_old"], unp_2["m_old"]], axis=0), dtype=torch.float32)    # (2, 8)
    m_safe = torch.tensor(np.stack([unp_1["m_safe"], unp_2["m_safe"]], axis=0), dtype=torch.float32) # (2, 8)
    for b in range(2):
        assert len({round(float(x), 6) for x in m_old[b].tolist()}) == 8
        assert len({round(float(x), 6) for x in m_safe[b].tolist()}) == 8
        assert not torch.allclose(m_old[b], m_safe[b], atol=1e-3)

    h_star = torch.zeros(2, 64, dtype=torch.float32)
    h_star[:, 0] = 1.0  # RMS_0(h_star)[:, 0] = sqrt(64) = 8.0
    h_star[1, 1] = 0.0  # keep deterministic unit basis

    # 1. Arm A: slot j gets (z_old(m_old,j), z_safe(m_safe,j)), all 8 slots distinct (catches M2_2a)
    b_a = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm="A")
    res_a = _unpack_qze(
        b_a.compute_queries_and_energies(h_star, [pkt_1.hex(), pkt_2.hex()], mode="normal"),
        b_a,
    )
    assert res_a["p_hat"] is None
    z_a = torch.as_tensor(res_a["z_slots"], dtype=torch.float32)
    assert z_a.shape == (2, 8, 2)
    exp_z_old_a = (m_old - stats["mu_old"]) / max(stats["sigma_old"], 1e-3)
    exp_z_safe_a = (m_safe - stats["mu_safe"]) / max(stats["sigma_safe"], 1e-3)
    for b in range(2):
        for j in range(8):
            assert torch.allclose(z_a[b, j, 0], exp_z_old_a[b, j], atol=1e-6)
            assert torch.allclose(z_a[b, j, 1], exp_z_safe_a[b, j], atol=1e-6)
        assert len({round(float(x), 5) for x in z_a[b, :, 0].tolist()}) == 8
        assert len({round(float(x), 5) for x in z_a[b, :, 1].tolist()}) == 8
        assert not torch.allclose(z_a[b, :, 0], z_a[b, :, 1], atol=1e-3)

    # 2. Arms O, B0, B+: distinct heads p_1 != p_2 -> slots 0..3 = head 1, slots 4..7 = head 2 (catches M2_2b/c)
    p1_ref = torch.tensor([0.6, 0.4, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0], dtype=torch.float32)
    p2_ref = torch.tensor([0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.3, 0.7], dtype=torch.float32)
    oracle_p = torch.stack([p1_ref, p2_ref], dim=0).unsqueeze(0).expand(2, 2, 8).clone()

    for arm in ("O", "B0", "B+"):
        b_arm = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm=arm)
        if arm in ("B0", "B+"):
            assert b_arm.P is not None
            with torch.no_grad():
                b_arm.P.zero_()
                b_arm.P[0, 0, 0] = float(np.sqrt(0.6) / 8.0)
                b_arm.P[0, 1, 0] = float(np.sqrt(0.4) / 8.0)
                b_arm.P[1, 6, 0] = float(np.sqrt(0.3) / 8.0)
                b_arm.P[1, 7, 0] = float(np.sqrt(0.7) / 8.0)
        res_h = _unpack_qze(
            b_arm.compute_queries_and_energies(
                h_star,
                [pkt_1.hex(), pkt_2.hex()],
                oracle_p=(oracle_p if arm == "O" else None),
                mode="normal",
            ),
            b_arm,
        )
        p_hat = torch.as_tensor(res_h["p_hat"], dtype=torch.float32)
        assert torch.allclose(p_hat[:, 0, :], p1_ref.unsqueeze(0).expand(2, 8), atol=1e-6)
        assert torch.allclose(p_hat[:, 1, :], p2_ref.unsqueeze(0).expand(2, 8), atol=1e-6)

        z_h = torch.as_tensor(res_h["z_slots"], dtype=torch.float32)
        assert z_h.shape == (2, 8, 2)
        for b in range(2):
            p1 = p_hat[b, 0].detach()
            p2 = p_hat[b, 1].detach()
            exp_old_1 = ((m_old[b] @ p1) - stats["mu_old"]) / max(stats["sigma_old"], 1e-3)
            exp_old_2 = ((m_old[b] @ p2) - stats["mu_old"]) / max(stats["sigma_old"], 1e-3)
            exp_safe_1 = ((m_safe[b] @ p1) - stats["mu_safe"]) / max(stats["sigma_safe"], 1e-3)
            exp_safe_2 = ((m_safe[b] @ p2) - stats["mu_safe"]) / max(stats["sigma_safe"], 1e-3)
            assert abs(float(exp_old_1 - exp_old_2)) > 0.5
            assert abs(float(exp_safe_1 - exp_safe_2)) > 0.5

            assert torch.allclose(z_h[b, 0:4, 0], exp_old_1.expand(4), atol=1e-6)
            assert torch.allclose(z_h[b, 0:4, 1], exp_safe_1.expand(4), atol=1e-6)
            assert torch.allclose(z_h[b, 4:8, 0], exp_old_2.expand(4), atol=1e-6)
            assert torch.allclose(z_h[b, 4:8, 1], exp_safe_2.expand(4), atol=1e-6)

    # 3. Live physical_session forward caches the exact same z_slots layout for Arm A and B0
    ids = torch.tensor([[5, 11, 17, 23, 29, 35, 41, 47, 53, 59, 61, 67]], dtype=torch.long)
    for arm, b_chk in (("A", b_a), ("B0", _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm="B0"))):
        if arm == "B0":
            with torch.no_grad():
                b_chk.P.zero_()
                b_chk.P[0, 0, 0] = 1.0 / 8.0
                b_chk.P[1, 7, 0] = 1.0 / 8.0
        sess = _make_session(bridge_v12_mod, b_chk, [pkt_1.hex()], rf_start=4, mode="normal")
        with torch.no_grad(), b_chk.physical_session(sess):
            _ = mock_lm(input_ids=ids, attention_mask=torch.ones_like(ids), use_cache=False)
        assert sess.cached_z_slots is not None
        if arm == "A":
            assert torch.allclose(sess.cached_z_slots[0], z_a[0], atol=1e-6)
        else:
            assert torch.allclose(sess.cached_z_slots[0, 0:4, :], sess.cached_z_slots[0, 0:1, :].expand(4, 2), atol=1e-6)
            assert torch.allclose(sess.cached_z_slots[0, 4:8, :], sess.cached_z_slots[0, 4:5, :].expand(4, 2), atol=1e-6)
            assert not torch.allclose(sess.cached_z_slots[0, 0, :], sess.cached_z_slots[0, 4, :], atol=1e-3)


def test_single_shot_pre_l14_rms0_reuse(bridge_v12_mod) -> None:
    stats = _sample_stats()
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)
    bridge = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm="B0")

    # 1. Analytical RMS_0 match
    h_star = torch.randn(2, 64, dtype=torch.float32)
    pkt = _make_sample_packet()
    res = _unpack_qze(bridge.compute_queries_and_energies(h_star, [pkt.hex(), pkt.hex()], mode="normal"), bridge)
    p_hat = torch.as_tensor(res["p_hat"], dtype=torch.float32)
    assert p_hat.shape == (2, 2, 8)
    assert (p_hat >= 0.0).all()
    assert torch.allclose(p_hat.sum(dim=-1), torch.ones(2, 2), atol=1e-6)

    rms_ref = h_star.float() * torch.rsqrt(h_star.float().pow(2).mean(dim=-1, keepdim=True) + 1e-6)
    assert bridge.P is not None
    for k in range(2):
        u_k = rms_ref @ bridge.P[k].t().float()
        q_k = u_k / u_k.norm(dim=-1, keepdim=True)
        assert torch.allclose(p_hat[:, k, :], q_k.pow(2), atol=1e-6)

    # 2. Decode-step single-shot reuse: P=0 on batch=2, max_new_tokens=5 -> bridge.uniform_fallback_count increases by 4
    with torch.no_grad():
        bridge.P.zero_()
    fb_before = int(bridge.uniform_fallback_count)
    _ = bridge.greedy_generate_batch(
        ["P=0.5e0. Eval safe >= 1.10.", "P=0.5e1. Eval old >= 1.10."],
        [pkt.hex(), pkt.hex()],
        max_new_tokens=5,
        use_cache=True,
    )
    fb_delta = int(bridge.uniform_fallback_count) - fb_before
    assert fb_delta == 4, f"Expected 4 single-shot fallbacks (2 heads * 2 rows), got {fb_delta}"

    # 3. Answer-token immunity: appending different answer tokens after carrier slots cannot alter pre-carrier logits
    prompt = "P=0.7e0. Check safe >= 1.10."
    p_toks = mock_tok.encode(prompt, add_special_tokens=False)
    c_toks = mock_tok.encode(CARRIER_PHRASE, add_special_tokens=False)
    ans_a = mock_tok.encode("S1:HI ANS:YES", add_special_tokens=False)
    ans_b = mock_tok.encode("S1:LO ANS:NO", add_special_tokens=False)
    min_ans = min(len(ans_a), len(ans_b))
    ids_a = torch.tensor([p_toks + c_toks + ans_a[:min_ans]], dtype=torch.long)
    ids_b = torch.tensor([p_toks + c_toks + ans_b[:min_ans]], dtype=torch.long)
    rf_start = len(p_toks)

    b_nz = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm="B0")
    _find_nonzero_re_init(b_nz)
    with torch.no_grad():
        la = _run_physical_forward(bridge_v12_mod, b_nz, mock_lm, ids_a, [pkt.hex()], rf_start=rf_start, mode="normal")
        lb = _run_physical_forward(bridge_v12_mod, b_nz, mock_lm, ids_b, [pkt.hex()], rf_start=rf_start, mode="normal")
    prefix_len = len(p_toks) + len(c_toks)
    assert torch.allclose(la[:, :prefix_len, :], lb[:, :prefix_len, :], atol=1e-6)


def test_norm_lt_1e8_uniform_fallback_counter(bridge_v12_mod) -> None:
    stats = _sample_stats()
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)
    bridge = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm="B0")
    pkt = _make_sample_packet()

    # 1. Both heads zero -> p_hat == 1/8, fallback_count += 2 * batch
    with torch.no_grad():
        bridge.P.zero_()
    h_batch = torch.randn(3, 64, dtype=torch.float32)
    fb0 = int(bridge.uniform_fallback_count)
    res_zero = _unpack_qze(
        bridge.compute_queries_and_energies(h_batch, [pkt.hex()] * 3, mode="normal"), bridge
    )
    p_hat_zero = torch.as_tensor(res_zero["p_hat"], dtype=torch.float32)
    assert torch.allclose(p_hat_zero, torch.full((3, 2, 8), 1.0 / 8.0), atol=1e-7)
    assert int(bridge.uniform_fallback_count) - fb0 == 6
    assert torch.isfinite(p_hat_zero).all()

    # 2. Mixed heads: ||u_1||_2 = 5e-9 < 1e-8 (fallback), ||u_2||_2 = 1e-3 >= 1e-8 (mode 0)
    h_unit = torch.zeros(2, 64, dtype=torch.float32)
    h_unit[:, 0] = 1.0  # RMS_0(h_unit)[:, 0] = sqrt(64) = 8.0
    with torch.no_grad():
        bridge.P.zero_()
        bridge.P[0, 0, 0] = 5e-9 / 8.0
        bridge.P[1, 0, 0] = 1e-3 / 8.0

    fb1 = int(bridge.uniform_fallback_count)
    res_mix = _unpack_qze(
        bridge.compute_queries_and_energies(h_unit, [pkt.hex()] * 2, mode="normal"), bridge
    )
    p_mix = torch.as_tensor(res_mix["p_hat"], dtype=torch.float32)
    assert torch.allclose(p_mix[:, 0, :], torch.full((2, 8), 1.0 / 8.0), atol=1e-7)
    exp_h2 = torch.zeros(2, 8, dtype=torch.float32)
    exp_h2[:, 0] = 1.0
    assert torch.allclose(p_mix[:, 1, :], exp_h2, atol=1e-6)
    assert int(bridge.uniform_fallback_count) - fb1 == 2

    # 3. Boundary ||u_1||_2 = 2e-8 >= 1e-8 -> no fallback
    with torch.no_grad():
        bridge.P[0, 0, 0] = 2e-8 / 8.0
    fb2 = int(bridge.uniform_fallback_count)
    _ = bridge.compute_queries_and_energies(h_unit, [pkt.hex()] * 2, mode="normal")
    assert int(bridge.uniform_fallback_count) - fb2 == 0


def test_greedy_generate_use_cache_equivalence(tmp_path: Path, bridge_v12_mod) -> None:
    stats = _sample_stats()
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)
    prompts = [
        "P=0.8e0. Safe >= 1.10?",
        "A=0.5e1+0.5e2, B=0.7e3. Pick stronger probe on old channel.",
    ]
    pkts = [_make_sample_packet().hex() for _ in prompts]
    oracle_p = np.full((2, 2, 8), 1.0 / 8.0, dtype=np.float32)

    for arm in ("A", "O", "B0", "B+"):
        bridge = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm=arm)
        _find_nonzero_re_init(bridge)
        for mode in ("normal", "erased", "ndr"):
            op = oracle_p if (arm == "O" and mode == "normal") else None
            out_nc, lg_nc = bridge.greedy_generate_batch(
                prompts, pkts, mode=mode, oracle_p=op, max_new_tokens=3, use_cache=False, return_first_step_logits=True
            )
            out_ca, lg_ca = bridge.greedy_generate_batch(
                prompts, pkts, mode=mode, oracle_p=op, max_new_tokens=3, use_cache=True, return_first_step_logits=True
            )
            assert len(out_nc) == len(out_ca) == len(prompts)
            for r0, r1, l0, l1 in zip(out_nc, out_ca, lg_nc, lg_ca):
                t0 = r0.get("raw_output", r0.get("raw_text"))
                t1 = r1.get("raw_output", r1.get("raw_text"))
                assert t0 == t1
                assert r0["token_ids"] == r1["token_ids"]
                assert torch.allclose(l0.float(), l1.float(), atol=1e-5)
                if r0["p_hat"] is not None:
                    assert np.allclose(r0["p_hat"], r1["p_hat"], atol=1e-6)

        # Checkpoint export / load roundtrip
        ckpt_path = tmp_path / f"ckpt_{arm}.pt"
        bridge.export_checkpoint(ckpt_path)
        bridge2 = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm=arm)
        bridge2.load_checkpoint(ckpt_path)
        op_ck = oracle_p if arm == "O" else None
        out_orig = bridge.greedy_generate_batch(prompts, pkts, oracle_p=op_ck, max_new_tokens=6, use_cache=True)
        out_load = bridge2.greedy_generate_batch(prompts, pkts, oracle_p=op_ck, max_new_tokens=6, use_cache=True)
        assert [r.get("raw_output", r.get("raw_text")) for r in out_orig] == [
            r.get("raw_output", r.get("raw_text")) for r in out_load
        ]


def test_gate0_pure_text_zero_hook_kl0(bridge_v12_mod) -> None:
    stats = _sample_stats()
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64)
    bridge = _init_bridge(bridge_v12_mod, mock_lm, mock_tok, stats, arm="B0")
    _find_nonzero_re_init(bridge)

    # 1. Live physical forward + exception-interrupted physical_session
    ids_phys = torch.tensor([[5, 11, 17, 23, 29, 35, 41, 47, 53, 59, 61, 67]], dtype=torch.long)
    with torch.no_grad():
        _ = _run_physical_forward(
            bridge_v12_mod, bridge, mock_lm, ids_phys, [_make_sample_packet().hex()], mode="normal"
        )

    sess_err = _make_session(bridge_v12_mod, bridge, [_make_sample_packet().hex()], rf_start=4, mode="normal")
    with pytest.raises(RuntimeError):
        with bridge.physical_session(sess_err):
            with pytest.raises((AssertionError, RuntimeError)):
                bridge.forward_pure_text(input_ids=ids_phys, attention_mask=torch.ones_like(ids_phys))
            with pytest.raises(RuntimeError):
                sess_nested = _make_session(
                    bridge_v12_mod, bridge, [_make_sample_packet().hex()], rf_start=4, mode="normal"
                )
                with bridge.physical_session(sess_nested):
                    pass
            raise RuntimeError("simulated mid-session abort")

    # 2. Assert ZERO hooks remain on any module in backbone
    for mname, mod in mock_lm.named_modules():
        assert len(mod._forward_hooks) == 0, f"Dangling forward hook on {mname}"
        assert len(mod._forward_pre_hooks) == 0, f"Dangling pre hook on {mname}"
        assert len(getattr(mod, "_forward_hooks_with_kwargs", {})) == 0
        assert len(getattr(mod, "_forward_pre_hooks_with_kwargs", {})) == 0

    # 3. Exact bit-equality & KL == 0.0 across multi-turn pure text
    turns = [
        torch.tensor([[3, 7, 11, 15]], dtype=torch.long),
        torch.tensor([[3, 7, 11, 15, 19, 23]], dtype=torch.long),
        torch.tensor([[9, 13, 17, 21]], dtype=torch.long),
    ]
    with torch.no_grad():
        for inp in turns:
            nat = mock_lm(input_ids=inp, attention_mask=torch.ones_like(inp), use_cache=False)
            byp = bridge.forward_pure_text(input_ids=inp, attention_mask=torch.ones_like(inp), use_cache=False)
            nat_lg = nat.logits if hasattr(nat, "logits") else nat
            byp_lg = byp.logits if hasattr(byp, "logits") else byp
            assert torch.equal(nat_lg, byp_lg), "Gate 0 pure-text logits not bit-equal"
            p_nat = torch.softmax(nat_lg.float(), dim=-1)
            p_byp = torch.softmax(byp_lg.float(), dim=-1)
            kl = (p_nat * (torch.log(p_nat.clamp_min(1e-30)) - torch.log(p_byp.clamp_min(1e-30)))).sum(dim=-1).max().item()
            assert kl == 0.0


def test_staged_warmups_and_arm_training_contracts(
    tmp_path: Path,
    train_rows: list[dict[str, Any]],
    train_stats: dict[str, Any],
    bridge_v12_mod,
    train_v12_mod,
    challenge_set_mod,
) -> None:
    assert "transformers" not in sys.modules
    mock_lm, mock_tok = instantiate_tiny_mock(bridge_v12_mod, num_layers=32, hidden_size=64, seed=12001)
    small_train = train_rows[:12]
    small_interventions = challenge_set_mod.generate_train_interventions(small_train, seed=12002)

    w_sig = inspect.signature(train_v12_mod.train_shared_warmups)
    w_kw: dict[str, Any] = {}
    for pname in w_sig.parameters:
        if pname in ("fmt_steps", "format_steps", "warmup_steps", "steps"):
            w_kw[pname] = 2
        elif pname in ("rf_steps", "flag_steps"):
            w_kw[pname] = 2
        elif pname in ("batch_size", "bs"):
            w_kw[pname] = 4

    fmt_state, rf_state = train_v12_mod.train_shared_warmups(
        mock_lm, mock_tok, small_train, train_stats, seed=12001, **w_kw
    )
    assert isinstance(fmt_state, dict) and len(fmt_state) > 0
    assert isinstance(rf_state, dict) and len(rf_state) > 0
    for sd in (fmt_state, rf_state):
        for v in sd.values():
            if torch.is_tensor(v):
                assert v.dtype == torch.float32
                assert torch.isfinite(v).all()
    assert any(v.abs().max().item() > 0.0 for v in rf_state.values() if torch.is_tensor(v))

    fmt_snap = {k: v.detach().clone() if torch.is_tensor(v) else v for k, v in fmt_state.items()}
    rf_snap = {k: v.detach().clone() if torch.is_tensor(v) else v for k, v in rf_state.items()}

    joint_steps = 4
    aux_steps = 2
    diag_every = 2
    a_sig = inspect.signature(train_v12_mod.train_arm)
    a_kw: dict[str, Any] = {}
    for pname in a_sig.parameters:
        if pname in ("joint_steps", "steps", "num_steps"):
            a_kw[pname] = joint_steps
        elif pname in ("aux_steps", "b_plus_aux_steps"):
            a_kw[pname] = aux_steps
        elif pname in ("batch_size", "bs"):
            a_kw[pname] = 4
        elif pname in ("log_every", "diag_every"):
            a_kw[pname] = diag_every

    arm_results: dict[str, dict[str, Any]] = {}
    for arm in ("A", "O", "B0", "B+"):
        res = train_v12_mod.train_arm(
            mock_lm,
            mock_tok,
            arm,
            small_train,
            small_interventions,
            train_stats,
            fmt_state,
            rf_state,
            seed=12001,
            out_dir=tmp_path / f"arm_{arm}",
            **a_kw,
        )
        assert isinstance(res, dict)
        assert res["arm"] == arm
        assert res["supervised_query_grounding"] is (arm == "B+")
        assert res["whitelist"]["verified"] is True
        assert res["whitelist"]["backbone_trainable_params"] == 0
        assert res["checkpoint_path"] is not None and Path(res["checkpoint_path"]).exists()
        arm_results[arm] = res

        # Input warmup dicts remain unmutated
        for k, v in fmt_snap.items():
            if torch.is_tensor(v):
                assert torch.equal(fmt_state[k], v)
        for k, v in rf_snap.items():
            if torch.is_tensor(v):
                assert torch.equal(rf_state[k], v)

        # Returned bridge must preserve frozen fmt_state & rf_state exactly (catches M1_2a/b/c)
        assert "bridge" in res and isinstance(res["bridge"], bridge_v12_mod.Stage12Bridge)
        br = res["bridge"]
        fmt_params = dict(br.format_adapter.named_parameters())
        assert set(fmt_params.keys()) == set(fmt_snap.keys())
        for k, p in fmt_params.items():
            assert p.requires_grad is False, f"{arm}: format_adapter.{k} left trainable"
            assert torch.equal(p.detach().cpu(), fmt_snap[k]), f"{arm}: format_adapter.{k} mutated"

        rf_params = dict(br.R_F.named_parameters())
        assert set(rf_params.keys()) == set(rf_snap.keys())
        for k, p in rf_params.items():
            assert p.requires_grad is False, f"{arm}: R_F.{k} left trainable"
            assert torch.equal(p.detach().cpu(), rf_snap[k]), f"{arm}: R_F.{k} mutated"

        for k, p in br.R_E.named_parameters():
            assert p.requires_grad is False, f"{arm}: R_E.{k} not frozen after training"
        if arm in ("B0", "B+"):
            assert br.P is not None
            assert br.P.requires_grad is False, f"{arm}: P not frozen after training"
        else:
            assert br.P is None
        wl_frozen = br.verify_whitelist(stage="frozen")
        assert wl_frozen["verified"] is True

        # Step history & diagnostics aux_query_loss schedule (catches M1_1a, M1_1b)
        step_history = res["step_history"]
        assert isinstance(step_history, list) and len(step_history) == joint_steps
        for idx, rec in enumerate(step_history):
            assert rec["step"] == idx + 1
            if arm == "B+" and idx < aux_steps:
                assert rec["aux_query_loss"] > 0.0, f"B+ step {rec['step']} missing aux_query_loss"
            else:
                assert rec["aux_query_loss"] == 0.0, (
                    f"{arm} step {rec['step']} expected aux_query_loss == 0.0, got {rec['aux_query_loss']}"
                )

        diags = res["diagnostics"]
        assert isinstance(diags, list) and len(diags) == joint_steps // diag_every
        assert [d["step"] for d in diags] == [2, 4]
        if arm == "B+":
            assert diags[0]["aux_query_loss"] > 0.0
            assert diags[1]["aux_query_loss"] == 0.0
        else:
            assert all(d["aux_query_loss"] == 0.0 for d in diags)

    # Identical deterministic batch stream across all 4 arms
    for arm in ("O", "B0", "B+"):
        assert arm_results[arm]["batch_example_ids"] == arm_results["A"]["batch_example_ids"]

    # B+ supervised aux loss must diverge P from pure end-to-end control B0 (Reviewer Finding 2)
    b0_bridge = arm_results["B0"]["bridge"]
    bp_bridge = arm_results["B+"]["bridge"]
    assert b0_bridge.P is not None and bp_bridge.P is not None
    assert not torch.equal(b0_bridge.P.detach().cpu(), bp_bridge.P.detach().cpu()), (
        "B+ auxiliary query loss failed to diverge P from pure end-to-end B0"
    )
