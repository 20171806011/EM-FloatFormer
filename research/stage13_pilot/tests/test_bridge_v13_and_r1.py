"""Unit tests for Stage13Bridge, R1 fixes, Gate 0, and 1x S1/ANS symmetrization."""
from __future__ import annotations

import copy
import torch

from research.stage13_pilot import bridge_v13 as b13
from research.stage13_pilot import data_loader_v13 as dl
from research.stage13_pilot import train_v13 as tr13
from research.stage13_pilot.tests.conftest import instantiate_tiny_mock


def test_r1_rf_primitive_gated_routing_zero_delta_on_p1_p2(train_rows: list[dict], train_stats: dict) -> None:
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    bridge = b13.Stage13Bridge(lm, tok, train_stats, arm="O", active_layers=(14, 22))
    with torch.no_grad():
        for p in bridge.R_F.parameters():
            p.fill_(0.5)

    p1_row = next(r for r in train_rows if r["primitive"] == "P1" and bytes.fromhex(r["packet_hex"])[32] != 0)
    p2_row = next(r for r in train_rows if r["primitive"] == "P2" and bytes.fromhex(r["packet_hex"])[32] != 0)
    p3_row = next(r for r in train_rows if r["primitive"] == "P3" and bytes.fromhex(r["packet_hex"])[32] != 0)
    rows = [p1_row, p2_row, p3_row]

    audit_records: list[dict] = []
    oracle_p = torch.full((3, 2, 8), 1.0 / 8.0, dtype=torch.float32)
    bridge.greedy_generate_batch(
        [dl.format_physical_prompt(r["prompt"]) for r in rows],
        [r["packet_hex"] for r in rows],
        mode="normal",
        oracle_p=oracle_p,
        primitive_ids=[0, 1, 2],
        max_new_tokens=2,
        use_cache=False,
        audit_records=audit_records,
    )
    assert len(audit_records) == 6  # 3 rows x 2 active layers
    for rec in audit_records:
        if rec["primitive"] in ("P1", "P2"):
            assert rec["delta_F_norm"] == 0.0
            assert rec["f_eff"] == [0.0, 0.0]
            assert rec["rf_gate"] == 0.0
        else:
            assert rec["rf_gate"] == 1.0
            assert rec["delta_F_norm"] > 0.0


def test_r1_re_equal_norm_orthogonalization_kappa2_one(train_stats: dict) -> None:
    lm, tok = b13.build_bridge_2560_stub()
    bridge = b13.Stage13Bridge(lm, tok, train_stats, arm="O", active_layers=(14, 22))
    for p in bridge.parameters():
        p.requires_grad_(False)
    wl = bridge.verify_whitelist(stage="frozen")
    assert wl["backbone_trainable_params"] == 0
    geom = bridge.geometry_summary()
    assert abs(geom["max_kappa2_G"] - 1.0) < 1e-4
    assert geom["max_isometry_err"] < 1e-4
    assert geom["max_cross_err"] < 1e-5


def test_r1_symmetrized_s1_ans_decision_weights_1x() -> None:
    tok = b13.TinyMockTokenizer(vocab_size=2048)
    targets = [
        ("S1:HI ANS:YES", "P1"),
        ("S1:LO ANS:NO", "P1"),
        ("S1:A ANS:A", "P2"),
        ("S1:B ANS:B", "P2"),
        ("S1:SAFE ANS:YES", "P3"),
        ("S1:SAFE ANS:NO", "P3"),
        ("S1:OLD ANS:YES", "P3"),
        ("S1:OLD ANS:NO", "P3"),
    ]
    for t_str, prim in targets:
        info = tr13._locate_decision_tokens(tok, t_str, prim)
        assert info["idx_s1"] is not None
        assert info["idx_ans"] is not None
        assert 0 <= info["idx_s1"] < info["idx_ans"] < len(info["t_ids"])
        # Also verify tokenizer=None fallback
        info_none = tr13._locate_decision_tokens(None, t_str, prim)
        assert 0 <= info_none["idx_s1"] < info_none["idx_ans"] < len(info_none["t_ids"])


def test_format_adapter_decoupled_for_early_layers_and_use_cache(train_rows: list[dict], train_stats: dict) -> None:
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    bridge = b13.Stage13Bridge(lm, tok, train_stats, arm="O", active_layers=(0, 14, 22))
    with torch.no_grad():
        bridge.format_adapter.F_up.fill_(0.05)

    p = [dl.format_physical_prompt(train_rows[0]["prompt"])]
    pkt = [train_rows[0]["packet_hex"]]
    oracle = torch.full((1, 2, 8), 1.0 / 8.0)

    out_with_fmt, lg_with_fmt = bridge.greedy_generate_batch(
        p, pkt, mode="format_only", use_format_adapter=True, max_new_tokens=2, return_first_step_logits=True
    )
    out_no_fmt, lg_no_fmt = bridge.greedy_generate_batch(
        p, pkt, mode="format_only", use_format_adapter=False, max_new_tokens=2, return_first_step_logits=True
    )
    assert out_with_fmt and out_no_fmt
    # FormatAdapter at Layer 30 must still execute even though 30 is NOT in active_layers=(0,14,22)
    assert float((lg_with_fmt[0] - lg_no_fmt[0]).abs().max().item()) > 1e-4

    # Check use_cache equivalence
    g_nc = bridge.greedy_generate_batch(
        p, pkt, mode="normal", oracle_p=oracle, primitive_ids=[0], use_cache=False, max_new_tokens=4
    )
    g_wc = bridge.greedy_generate_batch(
        p, pkt, mode="normal", oracle_p=oracle, primitive_ids=[0], use_cache=True, max_new_tokens=4
    )
    assert g_nc[0]["token_ids"] == g_wc[0]["token_ids"]


def test_gate0_forward_pure_text_zero_hooks_and_exception_recovery(train_rows: list[dict], train_stats: dict) -> None:
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    bridge = b13.Stage13Bridge(lm, tok, train_stats, arm="O", active_layers=(14, 22))
    ids = torch.tensor([[5, 6, 7, 8]], dtype=torch.long)
    out_ref = lm(input_ids=ids, use_cache=False).logits
    out_g0 = bridge.forward_pure_text(input_ids=ids, use_cache=False).logits
    assert torch.equal(out_ref, out_g0)

    # Simulate exception inside physical_session -> hooks must still be cleaned up
    pkt_b = b13.decode_packet_batch_v13([train_rows[0]["packet_hex"]], train_stats)
    sess = b13.PhysicalSessionV13(
        packet=pkt_b,
        rf_start=torch.tensor([4]),
        left_pad=torch.tensor([0]),
        mode="erased",
    )
    try:
        with bridge.physical_session(sess):
            raise RuntimeError("synthetic abort")
    except RuntimeError:
        pass
    assert bridge._active_session is None
    out_after = bridge.forward_pure_text(input_ids=ids, use_cache=False).logits
    assert torch.equal(out_ref, out_after)
