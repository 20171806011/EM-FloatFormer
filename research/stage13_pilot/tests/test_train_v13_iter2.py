"""Unit tests for Stage 13 Iteration 2 repairs (decoupled query layer, Stage 2 R_F loss, paired contrastive batching, microbatch invariance, format calibration, and R_F ANS diagnostic)."""
from __future__ import annotations

from pathlib import Path

import pytest
import torch

from research.stage13_pilot import bridge_v13 as b13
from research.stage13_pilot import challenge_set_v13 as cs13
from research.stage13_pilot import eval_v13 as ev13
from research.stage13_pilot import train_v13 as tr13
from research.stage13_pilot.tests.conftest import instantiate_tiny_mock


def test_decoupled_query_layer_and_load_checkpoint_rf_layers(
    train_rows: list[dict], train_stats: dict, tmp_path: Path
) -> None:
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    bridge = b13.Stage13Bridge(
        lm,
        tok,
        train_stats,
        arm="O",
        active_layers=(2, 6, 10, 14, 18, 22),
        rf_layers=(14, 22),
        beta_init=2.0,
        learn_beta=False,
    )
    assert bridge.earliest_phys_layer_idx == 2
    assert bridge.gate_query_layer_idx == 14
    assert float(bridge.R_E["L14"].get_beta().item()) == pytest.approx(2.0)

    # Verify audit_neural_rf_gate uses pre-14 hidden state and runs cleanly
    with torch.no_grad():
        bridge.w_rf_gate.normal_(0.0, 0.1)
    audit = ev13.audit_neural_rf_gate(bridge, train_rows[:12], max_bucket_bs=6)
    assert audit["n_rows"] == 12

    # Export and reload checkpoint validating/restoring rf_layers
    ckpt = tmp_path / "decoupled.pt"
    for p in bridge.parameters():
        p.requires_grad_(False)
    bridge.export_checkpoint(ckpt)

    bridge2 = b13.Stage13Bridge(
        lm,
        tok,
        train_stats,
        arm="O",
        active_layers=(2, 6, 10, 14, 18, 22),
        rf_layers=(2, 6, 10, 14, 18, 22),
        beta_init=2.0,
        learn_beta=False,
    )
    bridge2.load_checkpoint(ckpt)
    assert bridge2.rf_layers == (14, 22)
    assert bridge2.gate_query_layer_idx == 14

    # Corrupt rf_layers in checkpoint -> must raise ValueError
    payload = torch.load(ckpt, map_location="cpu", weights_only=False)
    payload["rf_layers"] = [30]
    bad_ckpt = tmp_path / "bad_rf.pt"
    torch.save(payload, bad_ckpt)
    with pytest.raises(ValueError):
        bridge2.load_checkpoint(bad_ckpt)


def test_stage2_rf_warmup_excludes_ans_ce_and_penalizes_mf_minus_m0(
    train_rows: list[dict], train_stats: dict
) -> None:
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    bridge = b13.Stage13Bridge(lm, tok, train_stats, arm="A", active_layers=(14, 22), beta_init=2.0, learn_beta=False)
    for p in bridge.R_E.parameters():
        p.requires_grad_(False)
    for p in bridge.format_adapter.parameters():
        p.requires_grad_(False)
    for p in bridge.R_F.parameters():
        p.requires_grad_(True)
    bridge.w_rf_gate.requires_grad_(True)

    p3_safe = next(r for r in train_rows if r["primitive"] == "P3" and "S1:SAFE" in str(r["target"]))
    row_yes = dict(p3_safe, example_id="p3_yes", target="S1:SAFE ANS:YES")
    row_no = dict(p3_safe, example_id="p3_no", target="S1:SAFE ANS:NO")

    c_yes = tr13._build_cached_sequences_v13(bridge, [row_yes])
    c_no = tr13._build_cached_sequences_v13(bridge, [row_no])

    # With rf_ans_inv_lambda=0.0, flipping ANS target (YES vs NO) must NOT change R_F grad at all
    bridge.zero_grad()
    tr13._run_cached_step_accum(
        bridge,
        c_yes,
        packet_hexes=[row_yes["packet_hex"]],
        mode="erased_keep_flags",
        use_format_adapter=True,
        use_grad_ckpt=False,
        train_rf_gate=True,
        m0_ref_batch=[0.0],
        rf_ans_inv_lambda=0.0,
    )
    g_yes = [p.grad.detach().clone() for p in bridge.R_F.parameters()]

    bridge.zero_grad()
    tr13._run_cached_step_accum(
        bridge,
        c_no,
        packet_hexes=[row_no["packet_hex"]],
        mode="erased_keep_flags",
        use_format_adapter=True,
        use_grad_ckpt=False,
        train_rf_gate=True,
        m0_ref_batch=[0.0],
        rf_ans_inv_lambda=0.0,
    )
    g_no = [p.grad.detach().clone() for p in bridge.R_F.parameters()]
    for gy, gn in zip(g_yes, g_no):
        torch.testing.assert_close(gy, gn, atol=1e-6, rtol=1e-6)

    # With rf_ans_inv_lambda=0.1 and nonzero R_F, ans_inv_loss >= 0 is reported cleanly
    with torch.no_grad():
        for p in bridge.R_F.parameters():
            p.fill_(0.25)
    bridge.zero_grad()
    m0_refs = tr13._precompute_stage2_m0_refs(bridge, c_yes)
    m_res = tr13._run_cached_step_accum(
        bridge,
        c_yes,
        packet_hexes=[row_yes["packet_hex"]],
        mode="erased_keep_flags",
        use_format_adapter=True,
        use_grad_ckpt=False,
        train_rf_gate=True,
        m0_ref_batch=m0_refs,
        rf_ans_inv_lambda=0.1,
    )
    assert m_res["rf_ans_inv_loss"] >= 0.0
    assert m_res["rf_s1_cand_ce"] > 0.0


def test_crossed_pairs_break_shortcuts_and_microbatch_invariance(
    train_rows: list[dict], train_stats: dict
) -> None:
    interv = cs13.generate_train_interventions(train_rows, seed=12002)
    div = cs13.generate_train_diverse_format_rows(train_rows, seed=12002, n_rows=60)
    assert len(div) == 60
    t_pairs = cs13.generate_crossed_threshold_pairs(train_rows, seed=12002, n_pairs=120)
    d_pairs = cs13.generate_p2_direction_pairs(train_rows, seed=12002, n_pairs=60)

    # Verify tau < 1.0 includes BOTH YES and NO, and tau > 1.4 includes BOTH YES and NO
    low_yes, low_no, hi_yes, hi_no = 0, 0, 0, 0
    for ra, rb in t_pairs:
        for r in (ra, rb):
            ev = cs13.evaluate_quantized_atomic(r["prompt"], r["packet_hex"])
            tau = float(ev["threshold"])
            is_yes = str(r["target"]).endswith("ANS:YES")
            if tau < 1.0:
                low_yes += int(is_yes)
                low_no += int(not is_yes)
            if tau > 1.4:
                hi_yes += int(is_yes)
                hi_no += int(not is_yes)
    assert low_yes > 0 and low_no > 0
    assert hi_yes > 0 and hi_no > 0

    # Verify paired stream composition: 8 pairs/batch -> 16 rows/batch
    stream, pflags = tr13._build_paired_joint_stream(
        train_rows,
        interv,
        joint_steps=2,
        batch_size=16,
        seed=12001,
        crossed_thresh_pairs=t_pairs,
        p2_dir_pairs=d_pairs,
    )
    assert len(stream) == 32
    assert pflags is not None and len(pflags) == 16

    # Verify microbatch invariance: mbs=16 vs mbs=4 vs mbs=2 give identical R_E gradients
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    bridge = b13.Stage13Bridge(lm, tok, train_stats, arm="O", active_layers=(14, 22), beta_init=2.0, learn_beta=False)
    for p in bridge.R_E.parameters():
        p.requires_grad_(True)
    batch16 = stream[:16]
    cached16 = tr13._build_cached_sequences_v13(bridge, batch16, batch_size=16)
    oracle16 = tr13._resolve_oracle_queries(batch16)
    pkts16 = [str(x["packet_hex"]) for x in cached16]
    pf8 = pflags[:8]

    grads_by_mbs: dict[int, list[torch.Tensor]] = {}
    for mbs in (16, 4, 2):
        bridge.zero_grad()
        tr13._run_cached_step_accum(
            bridge,
            cached16,
            packet_hexes=pkts16,
            mode="normal",
            use_format_adapter=True,
            use_grad_ckpt=False,
            ce_lambda=0.50,
            margin_lambda=0.25,
            legal_prefix_lambda=0.25,
            micro_batch_size=mbs,
            oracle_p_batch=oracle16,
            pass_primitive_ids=True,
            equal_prim_weight=True,
            pair_flags=pf8,
        )
        grads_by_mbs[mbs] = [p.grad.detach().clone() for p in bridge.R_E.parameters()]

    for mbs in (4, 2):
        for g_ref, g_cur in zip(grads_by_mbs[16], grads_by_mbs[mbs]):
            torch.testing.assert_close(g_cur, g_ref, atol=1e-5, rtol=1e-5)


def test_format_calibration_and_rf_ans_diagnostic(
    train_rows: list[dict], dev_rows: list[dict], train_stats: dict, tmp_path: Path
) -> None:
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    fmt_s, rf_s, rf_g, wdiag = tr13.train_shared_warmups(
        lm,
        tok,
        train_rows[:64],
        train_stats,
        seed=12001,
        format_steps=2,
        rf_steps=2,
        batch_size=8,
        use_grad_ckpt=False,
        return_diagnostics=True,
    )
    assert len(wdiag["rf_s1_cand_ces"]) == 2
    assert len(wdiag["rf_ans_inv_losses"]) == 2

    interv = cs13.generate_train_interventions(train_rows[:64], seed=12002)
    div = cs13.generate_train_diverse_format_rows(train_rows[:64], seed=12002, n_rows=24)
    t_pairs = cs13.generate_crossed_threshold_pairs(train_rows[:64], seed=12002, n_pairs=16)
    d_pairs = cs13.generate_p2_direction_pairs(train_rows[:64], seed=12002, n_pairs=16)

    res = tr13.train_arm(
        lm,
        tok,
        "O",
        train_rows[:64],
        interv,
        train_stats,
        fmt_s,
        rf_s,
        rf_g,
        seed=12001,
        joint_steps=2,
        batch_size=16,
        micro_batch_size=4,
        beta_init=2.0,
        learn_beta=False,
        use_grad_ckpt=False,
        crossed_thresh_pairs=t_pairs,
        p2_dir_pairs=d_pairs,
    )
    bridge = res["bridge"]
    re_before = {k: v.detach().clone() for k, v in bridge.R_E.state_dict().items()}
    rf_before = {k: v.detach().clone() for k, v in bridge.R_F.state_dict().items()}
    fmt_before = {k: v.detach().clone() for k, v in bridge.format_adapter.state_dict().items()}

    ckpt_path = tmp_path / "calibrated.pt"
    cal = tr13.calibrate_format_adapter(
        bridge,
        train_rows[:64],
        interv,
        div,
        seed=12001,
        calib_steps=2,
        batch_size=16,
        micro_batch_size=4,
        use_grad_ckpt=False,
        save_path=ckpt_path,
        crossed_thresh_pairs=t_pairs,
        p2_dir_pairs=d_pairs,
    )
    assert len(cal["calib_losses"]) == 2
    assert ckpt_path.is_file()
    bridge.verify_whitelist(stage="frozen")

    for k, v in bridge.R_E.state_dict().items():
        assert torch.equal(v, re_before[k])
    for k, v in bridge.R_F.state_dict().items():
        assert torch.equal(v, rf_before[k])
    assert any(not torch.equal(v, fmt_before[k]) for k, v in bridge.format_adapter.state_dict().items())

    p3_rows = [r for r in dev_rows if r["primitive"] == "P3"][:8]
    rf_ans = ev13.evaluate_p3_rf_ans_diagnostic(bridge, p3_rows, max_bucket_bs=8)
    assert "delta_rf_normal_S1_OLD" in rf_ans
    assert "delta_rf_erased_keep_flags_S1_SAFE" in rf_ans
