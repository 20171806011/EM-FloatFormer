"""Offline contract & regression test suite for Stage 19 LV5-to-EM-FloatFormer Bridge."""
from __future__ import annotations

import math

from research.stage19_lv5_bridge.drift_timing_flip import (
    analytical_early_error,
    analytical_flip_threshold,
    analytical_late_error,
)
from research.stage19_lv5_bridge.fallible_audit_gate import (
    PricedSequentialAuditor,
    external_partition_hint_bits,
    run_fallible_reference_audit,
)
from research.stage19_lv5_bridge.holonomy_k2_vs_k3_budget import (
    hermite_largest_root,
    verify_b0_u1_holonomy_and_k2_vs_k3_twins,
    verify_exact_rational_hermite_obstructions,
)
from research.stage19_lv5_bridge.run_stage19_lv5_bridge import run_all


def test_analytical_timing_flip_monotone_and_exact() -> None:
    d_star = analytical_flip_threshold(-12.0)
    assert 0.67 < d_star < 0.69
    p_late = analytical_late_error(-12.0, -12.0)
    assert analytical_early_error(0.0, -12.0) < p_late
    assert abs(analytical_early_error(d_star, -12.0) - p_late) < 1e-6
    assert analytical_early_error(1.15, -12.0) > p_late


def test_hermite_roots_and_rational_obstructions() -> None:
    assert hermite_largest_root(1) == 0.0
    assert hermite_largest_root(2) == 1.0
    assert abs(hermite_largest_root(3) - math.sqrt(3.0)) < 1e-12
    assert abs(hermite_largest_root(4) - math.sqrt(3.0 + math.sqrt(6.0))) < 1e-12
    rat = verify_exact_rational_hermite_obstructions()
    assert rat["k3_matches_minus_27_over_2"] is True
    assert rat["k4_matches_minus_27_over_8"] is True


def test_b0_u1_holonomy_and_chirality_twins() -> None:
    rep = verify_b0_u1_holonomy_and_k2_vs_k3_twins(n_pages=16)
    assert rep["max_global_u1_pair_diff"] < 1e-5
    assert rep["max_local_u1_bargmann_diff"] < 1e-5
    tw = rep["k2_matched_k3_chirality_twin"]
    assert tw["b0_pos_status"] == "OK"
    assert tw["b0_neg_status"] == "OK"
    assert tw["max_pairwise_modulus_diff"] < 1e-5
    assert tw["chirality_im_gap"] >= 1.9
    assert tw["power68_state_sha256_identical"] is True
    assert tw["power68_chirality_gap"] == 0.0


def test_metadata_tax_and_fallible_reference_inversion() -> None:
    assert external_partition_hint_bits(2) == 1
    assert external_partition_hint_bits(4) == 19
    # Exact noiseless recovery check: yhat=0 always, true positive rate = 0.25 -> error = 0.25
    # With q0=0.1, q1=0.9 -> p_obs = 0.1*0.75 + 0.9*0.25 = 0.30 -> (0.30 - 0.1)/0.8 = 0.25
    n = 1000
    rs = [1] * 300 + [0] * 700
    audit = run_fallible_reference_audit(
        primary_preds=[0] * n,
        ref_preds=rs,
        contexts=[0] * n,
        kernel_q0_by_ctx={(0, 0): 0.10},
        kernel_q1_by_ctx={(0, 0): 0.90},
        tv_transport_bound=0.01,
        threshold=0.15,
    )
    assert abs(audit["estimated_primary_error"] - 0.25) < 1e-6
    assert audit["verdict"] == "CERTIFIED_BROKEN_ABOVE_THRESHOLD"


def test_priced_auditor_budget_hard_cap() -> None:
    aud = PricedSequentialAuditor(hard_budget=10, base_sample_prob=0.5, seed_tag="unit_test_priced")
    for t in range(100):
        aud.step(t, 0, 0, lambda: 1)
    rep = aud.summary()
    assert rep["audits_spent"] <= 10
    assert rep["uncovered_zero_budget_requests"] > 0
    assert rep["fail_closed_upper_rate"] >= 0.9


def test_full_bridge_quick_all_gates_pass() -> None:
    rep = run_all(quick=True)
    assert rep["all_gates_passed"] is True, f"Failed gates: {[k for k, v in rep['gates'].items() if not v]}"
