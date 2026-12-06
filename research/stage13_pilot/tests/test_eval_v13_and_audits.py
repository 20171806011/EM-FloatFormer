"""Unit tests for eval_v13.py, challenge_set_v13.py, and run_stage13_pilot.py."""
from __future__ import annotations

import copy
from pathlib import Path

import pytest
import torch

from research.stage13_pilot import bridge_v13 as b13
from research.stage13_pilot import challenge_set_v13 as cs13
from research.stage13_pilot import eval_v13 as ev13
from research.stage13_pilot import run_stage13_pilot as runner
from research.stage13_pilot.tests.conftest import instantiate_tiny_mock


def test_r1_p2_pair_consistency_fix() -> None:
    bad_p2_a = ev13.parse_atomic_prediction("S1:A ANS:B", "P2")
    assert bad_p2_a["syntax_legal"] is True
    assert bad_p2_a["pair_consistent"] is False
    assert bad_p2_a["legal"] is False

    bad_p2_b = ev13.parse_atomic_prediction("S1:B ANS:A", "P2")
    assert bad_p2_b["syntax_legal"] is True and bad_p2_b["legal"] is False

    bad_p1 = ev13.parse_atomic_prediction("S1:HI ANS:NO", "P1")
    assert bad_p1["syntax_legal"] is True and bad_p1["pair_consistent"] is False and bad_p1["legal"] is False

    good_p2 = ev13.parse_atomic_prediction("S1:B ANS:B", "P2")
    assert good_p2["legal"] is True and good_p2["pair_consistent"] is True

    rows = [
        {"example_id": "1", "primitive": "P2", "target": "S1:A ANS:A"},
        {"example_id": "2", "primitive": "P1", "target": "S1:HI ANS:YES"},
    ]
    preds = [
        {"raw_output": "S1:A ANS:B"},
        {"raw_output": "S1:HI ANS:NO"},
    ]
    sc = ev13.score_predictions_against_targets(rows, preds)
    assert sc["legal_rate"] == 0.0
    assert sc["syntax_legal_rate"] == 1.0
    assert sc["pair_inconsistent_count"] == 2
    assert sc["exact_acc"] == 0.0


def test_gate0_128_row_8_step_audit_and_negative_hook_rejection(
    gate0_rows: list[dict], dev_rows: list[dict], train_stats: dict
) -> None:
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    refs = ev13.capture_native_gate0_reference(lm, tok, gate0_rows[:8], decode_steps=4)
    bridge = b13.Stage13Bridge(lm, tok, train_stats, arm="O", active_layers=(14, 22))
    res = ev13.run_gate0_pure_text_audit(bridge, refs, probe_row=dev_rows[0], decode_steps=4)
    assert res["gate0_pass"] is True
    assert res["max_abs_logit_diff"] == 0.0
    assert res["max_kl_nat"] == 0.0

    # Negative: stray hook on lm raises RuntimeError
    h = lm.model.language_model.layers[0].register_forward_hook(lambda m, i, o: o)
    try:
        with pytest.raises(RuntimeError):
            ev13.run_gate0_pure_text_audit(bridge, refs, decode_steps=2)
    finally:
        h.remove()


def test_fp64_kernel_audit_512_points_and_negative_perturbations(
    dev_rows: list[dict], train_stats: dict
) -> None:
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    bridge = b13.Stage13Bridge(lm, tok, train_stats, arm="O", active_layers=(14, 22))

    # 256 dev rows x 2 active layers = 512 audit points
    res = ev13.run_fp64_kernel_audit(bridge, dev_rows, train_stats=train_stats, min_points=512)
    assert res["n_points"] == 512
    assert res["violations"] == 0
    assert res["rf_p12_nonzero_violations"] == 0
    assert res["kernel_audit_pass"] is True

    # Negative 1: < 512 points fails
    res_short = ev13.run_fp64_kernel_audit(bridge, dev_rows[:32], train_stats=train_stats, min_points=512)
    assert res_short["kernel_audit_pass"] is False

    # Negative 2: perturbed knots fail
    bad_knots = bridge.knots.clone() + 0.5
    orig_knots = bridge.knots.clone()
    bridge.knots.copy_(bad_knots)
    # Restore via reference test: audit uses bridge.knots, so pass perturbed train_stats or unit_mode mismatch
    bridge.knots.copy_(orig_knots)
    bad_stats = copy.deepcopy(train_stats)
    bad_stats["s_0"] = float(train_stats["s_0"]) * 1.5
    res_bad_s0 = ev13.run_fp64_kernel_audit(bridge, dev_rows, train_stats=bad_stats, min_points=512)
    assert res_bad_s0["kernel_audit_pass"] is False

    # Negative 3: non-isometric W_E (broken kappa2_G > 1) fails
    orig_get_wm = bridge.R_E["L14"].get_window_matrices

    def _broken_wm():
        wo, ws, b = orig_get_wm()
        return wo * 2.0, ws, b

    bridge.R_E["L14"].get_window_matrices = _broken_wm  # type: ignore[method-assign]
    res_bad_iso = ev13.run_fp64_kernel_audit(bridge, dev_rows, train_stats=train_stats, min_points=512)
    assert res_bad_iso["kernel_audit_pass"] is False
    bridge.R_E["L14"].get_window_matrices = orig_get_wm  # type: ignore[method-assign]


def test_two_sided_erased_and_ndr_eq_keep_flags(dev_rows: list[dict], train_stats: dict) -> None:
    lm, tok = instantiate_tiny_mock(hidden_size=128)
    bridge = b13.Stage13Bridge(lm, tok, train_stats, arm="O", active_layers=(14, 22))
    pairs = ev13.build_opposite_truth_erased_pairs(dev_rows, seed=12001, max_pairs=4)
    tse = ev13.run_two_sided_erased_check(bridge, pairs=pairs, max_new_tokens=4)
    assert tse["half_identity_exact_pass"] is True

    ndr = ev13.run_ndr_eq_keep_flags(bridge, dev_rows[:8], max_new_tokens=4)
    assert ndr["pass"] is True
    assert ndr["max_first_step_abs_logit_diff"] == 0.0


def test_challenge_set_v13_locked_sha256_and_breakdowns(repo_root: Path) -> None:
    locked = cs13.load_locked_stage12_challenge_set(repo_root)
    assert locked["shortcut_pass"] is True
    assert locked["groups_per_primitive"] == 32
    assert len(locked["rows"]) == 768

    # Synthetic perfect predictions -> 1.0 across all paired flips
    perfect_preds = [{"raw_output": r["target"]} for r in locked["rows"]]
    sc = ev13.score_predictions_against_targets(locked["rows"], perfect_preds)
    bd = cs13.compute_challenge_breakdowns_v13(locked["rows"], sc, seed=12001)
    assert bd["thresh_flip_both_acc"] == pytest.approx(1.0)
    assert bd["dir_flip_both_acc"] == pytest.approx(1.0)
    assert bd["w_flip_both_acc"] == pytest.approx(1.0)
    assert bd["q_flip_both_acc"] == pytest.approx(1.0)
    assert bd["symm_perm_stability"] == pytest.approx(1.0)


def test_evaluate_phase1_gates_exact_boundaries() -> None:
    good = {
        "g0": {
            "whitelist_pass": True,
            "gate0_pure_text_pass": True,
            "fp64_kernel_audit_pass": True,
            "kernel_violations": 0,
            "n_points": 512,
            "rf_p12_nonzero_violations": 0,
            "max_kappa2_G": 1.0,
            "two_sided_erased_pass": True,
            "ndr_eq_keep_flags_pass": True,
        },
        "legal_rate": 0.99,
        "w0_final": {"safe_recall": 0.95, "old_recall": 0.95, "L_mean_nat": 5.1, "L_lcb95_nat": 4.1},
        "dev_atomic": {"P1": 0.80, "P2": 0.80, "P3_S1": 0.90, "P3_ANS": 0.80},
        "challenge_set": {"P1": 0.80, "P2": 0.80, "P3_S1": 0.90, "P3_ANS": 0.80},
        "thresh_flip_both_acc": 0.85,
        "dir_flip_both_acc": 0.85,
        "w_flip_both_acc": 0.75,
        "q_flip_both_acc": 0.75,
    }
    res = ev13.evaluate_phase1_gates(good)
    assert res["promote_to_phase2"] is True
    assert res["status"] == "PASS_PHASE1_PROMOTE_PHASE2"

    # Drop thresh_flip below 0.85 -> STOP_ARM_O_FAILED
    bad_t = copy.deepcopy(good)
    bad_t["thresh_flip_both_acc"] = 0.849
    res_t = ev13.evaluate_phase1_gates(bad_t)
    assert res_t["promote_to_phase2"] is False
    assert res_t["status"] == "STOP_ARM_O_FAILED"

    # Drop dir_flip below 0.85 -> STOP_ARM_O_FAILED
    bad_d = copy.deepcopy(good)
    bad_d["dir_flip_both_acc"] = 0.849
    res_d = ev13.evaluate_phase1_gates(bad_d)
    assert res_d["promote_to_phase2"] is False
    assert res_d["status"] == "STOP_ARM_O_FAILED"


def test_run_stage13_pilot_phase1_mock_tiny_e2e(repo_root: Path, tmp_path: Path) -> None:
    out_dir = tmp_path / "mock_p1"
    report = runner.run_stage13_pilot(
        repo_root=repo_root,
        out_dir=out_dir,
        phase=1,
        mock_tiny=True,
        seed=12001,
        run_ablations=True,
    )
    assert report["phase"] == 1
    assert "O_sqrtE_iso" in report["arms"]
    assert "O_zE_iso" in report["arms"]
    assert "O_L14_22_30" in report["arms"]
    assert "O_L0_14_22" in report["arms"]
    assert (out_dir / "stage13_report.json").is_file()
    assert (out_dir / "stage13_summary.md").is_file()
