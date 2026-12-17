"""Unified Runner & Pre-Registered Acceptance Verifier for Stage 19 LV5 Bridge.

Loads frozen `PREREGISTERED_PREDICTIONS.json` (recording its SHA-256), executes all three
continuous complex64 I/Q + B0 operator experiments (E1, E2, E3), verifies every
pre-registered acceptance assertion fail-closed, and writes `results/stage19_lv5_bridge_report.json`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Any

from research.stage17_route_ab.route_b_operator import extract_prompt_blind_operator_state
from research.stage18_operator_host.panels_s18 import render_s18_struct_table
from research.stage19_lv5_bridge.drift_timing_flip import (
    BURST_LEN,
    _build_two_burst_page,
    _cn_noise,
    _rng,
    _unit_qpsk,
    run_multi_query_b0_reuse,
    run_timing_reversal_sweep,
    run_two_world_private_timing_minimax,
)
from research.stage19_lv5_bridge.fallible_audit_gate import (
    run_correlated_reference_twin_experiment,
    run_priced_audit_experiment,
    verify_zero_metadata_leak,
)
from research.stage19_lv5_bridge.holonomy_k2_vs_k3_budget import (
    build_stage19_slot_budget_table,
    verify_b0_u1_holonomy_and_k2_vs_k3_twins,
    verify_exact_rational_hermite_obstructions,
)

PKG_DIR = Path(__file__).resolve().parent
PRED_PATH = PKG_DIR / "PREREGISTERED_PREDICTIONS.json"
DEFAULT_OUT = PKG_DIR / "results" / "stage19_lv5_bridge_report.json"


def _run_metadata_gate_check() -> dict[str, Any]:
    rng = _rng("E2_metadata_check")
    p = _unit_qpsk(rng, BURST_LEN)
    page = _build_two_burst_page(p + _cn_noise(rng, 6.0, BURST_LEN), p + _cn_noise(rng, 6.0, BURST_LEN))
    st = extract_prompt_blind_operator_state(page, mode="full")
    clean_table = render_s18_struct_table(st)
    leaked_table = f"HEADER detected={st.num_detected} status={st.detection_status}\n" + clean_table
    pos = verify_zero_metadata_leak(st, clean_table)
    neg = verify_zero_metadata_leak(st, leaked_table)
    return {
        "clean_bstruct_pass": bool(pos["passed"]),
        "injected_leak_caught": bool(not neg["passed"] and len(neg["leaked_tokens"]) >= 2),
        "clean_report": pos,
        "negative_control_report": neg,
    }


def run_all(*, quick: bool = False) -> dict[str, Any]:
    pred_bytes = PRED_PATH.read_bytes()
    pred_sha256 = hashlib.sha256(pred_bytes).hexdigest()
    pred = json.loads(pred_bytes.decode("utf-8"))

    n_sweep = 400 if quick else int(pred["E1_drift_timing_flip"]["n_trials_per_point"])
    n_tw = 1500 if quick else int(pred["E1_drift_timing_flip"]["two_world_private_timing_minimax"]["n_trials_per_world"])
    n_reuse = 1500 if quick else int(pred["E1_drift_timing_flip"]["multi_query_reuse_nonuniform_vs_uniform"]["n_trials"])
    n_twin = int(pred["E2_fallible_audit_gate"]["twin_blindspot"]["n_samples_per_arm"])
    n_priced = 800 if quick else int(pred["E2_fallible_audit_gate"]["priced_sequential_auditor"]["n_requests"])
    b_priced = 160 if quick else int(pred["E2_fallible_audit_gate"]["priced_sequential_auditor"]["hard_audit_budget"])
    n_hol = 16 if quick else int(pred["E3_holonomy_k2_vs_k3_budget"]["b0_u1_holonomy_invariance"]["n_pages"])

    e1_sweep = run_timing_reversal_sweep(
        snr_db=float(pred["E1_drift_timing_flip"]["snr_db_equal"]),
        drift_grid=tuple(float(x) for x in pred["E1_drift_timing_flip"]["analytical_predictions"]["drift_grid_rad"]),
        n_trials=n_sweep,
    )
    e1_minimax = run_two_world_private_timing_minimax(n_trials_per_world=n_tw)
    e1_reuse = run_multi_query_b0_reuse(n_trials=n_reuse)

    e2_meta = _run_metadata_gate_check()
    e2_twin = run_correlated_reference_twin_experiment(n_samples=n_twin)
    e2_priced = run_priced_audit_experiment(n_requests=n_priced, hard_budget=b_priced)

    e3_hol = verify_b0_u1_holonomy_and_k2_vs_k3_twins(n_pages=n_hol)
    e3_rat = verify_exact_rational_hermite_obstructions()
    e3_tbl = build_stage19_slot_budget_table()

    # Evaluate ALL pre-registered acceptance assertions fail-closed
    a1 = pred["E1_drift_timing_flip"]["analytical_predictions"]["acceptance_assertions"]
    row_low = next(r for r in e1_sweep["sweep"] if abs(r["sigma_drift_rad"] - 0.25) < 1e-6)
    row_high = next(r for r in e1_sweep["sweep"] if abs(r["sigma_drift_rad"] - 1.15) < 1e-6)
    cross = e1_sweep["empirical_b0_crossover_rad"]

    a1_tw = pred["E1_drift_timing_flip"]["two_world_private_timing_minimax"]["acceptance_assertions"]
    tw_emp = e1_minimax["empirical"]

    a2_tw = pred["E2_fallible_audit_gate"]["twin_blindspot"]["acceptance_assertions"]
    a3_h = pred["E3_holonomy_k2_vs_k3_budget"]["b0_u1_holonomy_invariance"]

    gates: dict[str, bool] = {
        "E1_low_drift_early_wins": (row_low["empirical_late_b0_err"] - row_low["empirical_early_b0_err"]) >= a1["low_drift_0p25_early_beats_late_by_at_least"],
        "E1_high_drift_late_wins": (row_high["empirical_early_b0_err"] - row_high["empirical_late_b0_err"]) >= a1["high_drift_1p15_late_beats_early_by_at_least"],
        "E1_crossover_in_preregistered_bracket": (cross is not None) and (a1["empirical_crossover_bracket_rad"][0] <= cross <= a1["empirical_crossover_bracket_rad"][1]),
        "E1_power68_control_random": a1["power68_control_err_within"][0] <= e1_sweep["power68_control_err"] <= a1["power68_control_err_within"][1],
        "E1_blind_detector_100pct_ok": e1_sweep["blind_detector_ok_rate"] == 1.0,
        "E1_private_mix_beats_pure_early": tw_emp["gain_over_pure_early"] >= a1_tw["private_mix_beats_pure_early_by_at_least"],
        "E1_private_mix_beats_pure_late": tw_emp["gain_over_pure_late"] >= a1_tw["private_mix_beats_pure_late_by_at_least"],
        "E1_exposed_coin_destroys_advantage": (tw_emp["exposed_coin_worst"] - tw_emp["private_mix_worst"]) >= a1_tw["exposed_coin_worse_than_private_mix_by_at_least"],
        "E1_multi_query_nonuniform_beats_uniform": e1_reuse["joint_error_reduction"] >= pred["E1_drift_timing_flip"]["multi_query_reuse_nonuniform_vs_uniform"]["min_joint_error_reduction"],
        "E2_bstruct_zero_metadata_leak_and_neg_caught": e2_meta["clean_bstruct_pass"] and e2_meta["injected_leak_caught"],
        "E2_twin_logs_indistinguishable": e2_twin["blindspot_identical_logs"]["observed_log_tv_diff"] <= a2_tw["max_marginal_log_tv_diff"],
        "E2_locked_audit_certifies_healthy": e2_twin["locked_context_audit_healthy"]["conservative_upper_bound"] < a2_tw["healthy_locked_upper_lt"],
        "E2_locked_audit_certifies_broken": e2_twin["locked_context_audit_broken"]["conservative_lower_bound"] > a2_tw["broken_locked_lower_gt"],
        "E2_priced_auditor_fail_closed_covers_truth": e2_priced["envelope_covers_true_error"] and e2_priced["naive_covered_only_would_underestimate"],
        "E3_global_u1_pair_invariance": e3_hol["max_global_u1_pair_diff"] <= a3_h["max_global_u1_pair_diff"],
        "E3_local_u1_bargmann_invariance": e3_hol["max_local_u1_bargmann_diff"] <= a3_h["max_local_u1_bargmann_diff"],
        "E3_k2_matched_k3_chirality_twin_gap": e3_hol["k2_matched_k3_chirality_twin"]["chirality_im_gap"] >= a3_h["k2_matched_k3_chirality_twin_im_gap_min"],
        "E3_power68_annihilates_chirality": e3_hol["k2_matched_k3_chirality_twin"]["power68_state_sha256_identical"] and (e3_hol["k2_matched_k3_chirality_twin"]["power68_chirality_gap"] == 0.0),
        "E3_exact_rational_bsc48_obstructions": e3_rat["k3_matches_minus_27_over_2"] and e3_rat["k4_matches_minus_27_over_8"],
    }

    return {
        "schema": "emff_stage19_lv5_bridge_report_v1",
        "preregistered_predictions_sha256": pred_sha256,
        "quick_mode": bool(quick),
        "all_gates_passed": all(gates.values()),
        "gates_passed_count": sum(1 for v in gates.values() if v),
        "gates_total_count": len(gates),
        "gates": gates,
        "E1_drift_timing_flip": {
            "timing_reversal_sweep": e1_sweep,
            "two_world_private_timing_minimax": e1_minimax,
            "multi_query_b0_reuse": e1_reuse,
        },
        "E2_fallible_audit_gate": {
            "metadata_gate": e2_meta,
            "correlated_reference_twin": e2_twin,
            "priced_sequential_auditor": e2_priced,
        },
        "E3_holonomy_k2_vs_k3_budget": {
            "b0_u1_holonomy": e3_hol,
            "exact_rational_obstructions": e3_rat,
            "stage19_slot_budget_table": e3_tbl,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Stage 19 LV5-to-EM-FloatFormer bridge suite.")
    parser.add_argument("--quick", action="store_true", help="Run reduced trial counts for fast CI smoke.")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT)
    args = parser.parse_args()

    report = run_all(quick=args.quick)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"[Stage 19 LV5 Bridge] gates={report['gates_passed_count']}/{report['gates_total_count']} all_passed={report['all_gates_passed']} out={args.out}")
    if not report["all_gates_passed"]:
        failed = [k for k, v in report["gates"].items() if not v]
        print(f"[FAILED GATES] {failed}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
