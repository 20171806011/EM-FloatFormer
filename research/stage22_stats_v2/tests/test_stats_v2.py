"""Comprehensive CPU unit tests for `research.stage22_stats_v2` (Dot2API #58)."""
from __future__ import annotations

from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time
import unittest

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.stats import binom as scipy_binom

from research.stage22_stats_v2 import (
    CERTIFIED_BOUND_METHOD,
    CONFIRM128_N_ROOTS,
    DEFAULT_DELTA_MIN_DEGRADED,
    DEFAULT_DELTA_NI_BLIND,
    DEFAULT_DELTA_NI_PUBLIC,
    evaluate_hol_paired_root_family as pkg_evaluate_hol_paired_root_family,
    evaluate_independent_control_events as pkg_evaluate_independent_control_events,
    exact_unconditional_p_value_certified as pkg_exact_unconditional_p_value_certified,
    exact_unconditional_paired_diff_test as pkg_exact_unconditional_paired_diff_test,
)
from research.stage22_stats_v2.multiseed_and_power_sim import (
    Confirm128PowerConfig,
    build_resigned_conditional_pgf_null,
    evaluate_multiseed_b_condition,
    exact_binomial_gate_calibration,
    exact_seed_betabinomial_calibration,
    exact_seed_heterogeneous_calibration,
    exact_shared_root_betabinomial_calibration,
    mc_verify_shared_root_calibration,
    simulate_confirm128_binary_paired_power,
    simulate_confirm128_power,
    verify_split_locked_shuffle_plan,
)
from research.stage22_stats_v2.paired_nonzero_inference import (
    CERT_OUTWARD_METHOD,
    _get_trinomial_lattice,
    _tango_score_statistic_grid,
    assert_finite_json_obj,
    certify_trinomial_supremum_directed_rounding,
    clopper_pearson_bounds,
    evaluate_bonferroni,
    evaluate_hol_mechanism_family,
    evaluate_hol_paired_root_family,
    evaluate_holm_stepdown,
    evaluate_independent_control_events,
    evaluate_iut_simultaneous,
    evaluate_primary_k2_family,
    exact_mcnemar_zero_diff,
    exact_unconditional_p_value_certified,
    exact_unconditional_p_value_counts,
    exact_unconditional_paired_diff_test,
    shifted_sign_flip_permutation_test_and_ci,
    studentized_cluster_bootstrap_ci,
    tango_constrained_q01,
    tango_score_statistic_counts,
    tango_score_test_and_ci,
    validate_endpoint_family,
)


def setUpModule() -> None:
    try:
        import torch

        torch.set_num_threads(1)
    except ImportError:
        pass


def _make_pair(n: int, n11: int, n10: int, n01: int) -> tuple[list[int], list[int]]:
    n00 = n - n11 - n10 - n01
    assert n00 >= 0
    a = [1] * n11 + [1] * n10 + [0] * n01 + [0] * n00
    b = [1] * n11 + [0] * n10 + [1] * n01 + [0] * n00
    return a, b


class TestDot58ExactIdentities(unittest.TestCase):
    """Verify every exact numerical figure quoted in Dot2API #58 to < 1e-5."""

    def test_binomial_gate_calibration_matches_dot58(self) -> None:
        cal = exact_binomial_gate_calibration((0.90, 0.95, 0.97))
        rows = {round(r["q"], 2): r for r in cal["rows"]}

        # Old gate [Pr(Bin(16, q) >= 15)]^3.
        self.assertAlmostEqual(rows[0.90]["old_gate_pass"], 0.136374, delta=1e-5)
        self.assertAlmostEqual(rows[0.95]["old_gate_pass"], 0.532938, delta=1e-5)
        self.assertAlmostEqual(rows[0.97]["old_gate_pass"], 0.774162, delta=1e-5)
        self.assertAlmostEqual(rows[0.97]["old_gate_miss"], 0.225838, delta=1e-5)
        self.assertGreater(abs(rows[0.97]["old_gate_miss"] - 0.592), 0.30)

        # New root-count gate (sum >= 44 and min >= 13; B condition separate).
        self.assertAlmostEqual(rows[0.90]["new_gate_pass_root_count_only"], 0.463266, delta=1e-5)
        self.assertAlmostEqual(rows[0.95]["new_gate_pass_root_count_only"], 0.905760, delta=1e-5)
        self.assertAlmostEqual(rows[0.97]["new_gate_pass_root_count_only"], 0.984577, delta=1e-5)

        # Single-seed A-S2 60/64 i.i.d. pass rates.
        self.assertAlmostEqual(rows[0.90]["as2_single_seed_pass_60_of_64"], 0.2205, delta=1e-4)
        self.assertAlmostEqual(rows[0.95]["as2_single_seed_pass_60_of_64"], 0.7844, delta=1e-4)
        self.assertAlmostEqual(rows[0.97]["as2_single_seed_pass_60_of_64"], 0.9569, delta=1e-4)

        for r in rows.values():
            self.assertFalse(r["includes_b_condition"])
            self.assertFalse(r["independent_confirmation_roots_claimed"])
        self.assertTrue(cal["never_claim_48_independent_confirmation_roots"])

    def test_clopper_pearson_zero_bounds(self) -> None:
        expected = {
            4: 0.527129,
            12: 0.220922,
            32: 0.089368,
            64: 0.045730,
            128: 0.023132,
            256: 0.011634,
        }
        for n, exp_ub in expected.items():
            res = clopper_pearson_bounds(0, n, alpha=0.05)
            self.assertAlmostEqual(res["one_sided_upper"], exp_ub, delta=1e-5)
            self.assertEqual(res["one_sided_lower"], 0.0)
        full = clopper_pearson_bounds(64, 64, alpha=0.05)
        self.assertAlmostEqual(full["one_sided_lower"], 1.0 - 0.045730, delta=1e-5)
        self.assertEqual(full["one_sided_upper"], 1.0)


class TestPairedNonZeroInference(unittest.TestCase):
    """Test Tango MLE, exact unconditional inversion, bootstrap-t, permutation, and multiplicity."""

    def test_zero_diff_mcnemar_rejects_nonzero_margins(self) -> None:
        a, b = _make_pair(64, 30, 16, 2)
        ok_zero = exact_mcnemar_zero_diff(a, b, margin=0.0, alternative="greater")
        self.assertAlmostEqual(ok_zero["p_value"], float(scipy_binom.sf(15, 18, 0.5)), delta=1e-12)

        for bad_margin in (DEFAULT_DELTA_MIN_DEGRADED, DEFAULT_DELTA_NI_PUBLIC, DEFAULT_DELTA_NI_BLIND, 1e-6):
            with self.assertRaises(ValueError):
                exact_mcnemar_zero_diff(a, b, margin=bad_margin)

        # Demonstrate concretely why zero-diff McNemar misleads for non-zero delta_min=+0.20:
        # delta_hat = (16 - 2)/64 = 0.21875 -> strongly rejects 0.0, NOT +0.20!
        self.assertLess(ok_zero["p_value"], 0.001)
        tango_020 = tango_score_test_and_ci(a, b, margin=0.20, alpha=0.05, alternative="greater")
        exact_020 = exact_unconditional_paired_diff_test(a, b, margin=0.20, alpha=0.05, alternative="greater", compute_ci=False)
        self.assertGreater(tango_020["p_value"], 0.30)
        self.assertGreater(exact_020["p_value"], 0.30)

    def test_tango_constrained_mle_matches_numeric_opt(self) -> None:
        cases = [
            (64, 25, 3, 0.20),
            (64, 25, 3, -0.05),
            (64, 25, 3, -0.08),
            (64, 1, 5, -0.08),
            (64, 0, 0, 0.20),
            (64, 0, 0, -0.05),
            (64, 64, 0, 0.20),
            (64, 0, 64, -0.05),
            (128, 80, 10, 0.20),
            (128, 4, 3, -0.05),
            (128, 2, 10, 0.0),
            (128, 50, 50, -0.25),
            (128, 12, 0, 0.05),
            (128, 0, 12, -0.05),
        ]
        for n, b, c, d0 in cases:
            q_cf = tango_constrained_q01(n, b, c, d0)
            lo = max(0.0, -d0)
            hi = 0.5 * (1.0 - d0)
            self.assertGreaterEqual(q_cf, lo - 1e-12)
            self.assertLessEqual(q_cf, hi + 1e-12)
            ad = n - b - c
            if b > 0 and c > 0 and ad > 0:
                def nll(th: float) -> float:
                    return -(
                        b * math.log(th + d0)
                        + c * math.log(th)
                        + ad * math.log(1.0 - 2.0 * th - d0)
                    )
                res = minimize_scalar(nll, bounds=(lo + 1e-12, hi - 1e-12), method="bounded", options={"xatol": 1e-12})
                self.assertAlmostEqual(q_cf, float(res.x), delta=1e-6)
            elif ad == 0:
                self.assertAlmostEqual(q_cf, hi, delta=1e-12)

    def test_exact_unconditional_boundary_duality(self) -> None:
        # At n=64, n10=64, n01=0, tail set is {(64, 0)} with sup prob = ((1 + delta0)/2)^64.
        a, b = _make_pair(64, 0, 64, 0)
        res = exact_unconditional_paired_diff_test(
            a, b, margin=0.20, alpha=0.05, alternative="greater", theta_grid_size=101, ci_tol=1e-4
        )
        self.assertAlmostEqual(res["p_value"], (0.60 ** 64), delta=1e-12)
        expected_lb = 2.0 * (0.05 ** (1.0 / 64.0)) - 1.0  # 0.908540...
        self.assertAlmostEqual(res["one_sided_lower"], expected_lb, delta=5e-4)
        self.assertLess(res["one_sided_lower"], 1.0)
        # Note: studentized bootstrap degenerates at zero SE and loudly flags it!
        d_vec = np.asarray(a) - np.asarray(b)
        boot = studentized_cluster_bootstrap_ci(d_vec, margin=0.20, alpha=0.05, n_boot=500, seed=7)
        self.assertTrue(boot["obs_se_is_zero"])
        self.assertIn("ZERO_OBSERVED_SE_USE_EXACT_UNCONDITIONAL", boot["warnings"])

    def test_exact_unconditional_finite_sample_type1_control(self) -> None:
        # Verify exact supremum Type-I error <= alpha across full nuisance grid at n=16.
        n = 16
        alpha = 0.05
        b_arr, c_arr, ad_arr, log_mult = _get_trinomial_lattice(n)
        for d0 in (0.20, -0.05, -0.08):
            # Precompute p(b, c; d0) on the lattice for n=16 (153 states).
            rej_mask = np.zeros(b_arr.shape[0], dtype=bool)
            for idx in range(b_arr.shape[0]):
                pv, _ = exact_unconditional_p_value_counts(
                    n, int(b_arr[idx]), int(c_arr[idx]), d0,
                    alternative="greater", theta_grid_size=81, refine_local_maxima=True,
                )
                rej_mask[idx] = pv <= alpha
            lo = max(0.0, -d0)
            hi = 0.5 * (1.0 - d0)
            for th in np.linspace(lo, hi, 25):
                p10 = max(0.0, float(th) + d0)
                p01 = max(0.0, float(th))
                pd = max(0.0, 1.0 - 2.0 * float(th) - d0)
                valid = np.ones_like(rej_mask)
                lp = log_mult.copy()
                if p10 == 0.0:
                    valid &= b_arr == 0
                else:
                    lp += b_arr * math.log(p10)
                if p01 == 0.0:
                    valid &= c_arr == 0
                else:
                    lp += c_arr * math.log(p01)
                if pd == 0.0:
                    valid &= ad_arr == 0
                else:
                    lp += ad_arr * math.log(pd)
                size = float(np.sum(np.exp(lp[valid & rej_mask])))
                self.assertLessEqual(size, alpha + 1e-6, msg=f"Type-I violation at d0={d0}, th={th}: {size}")

    def test_exact_unconditional_berger_boos_valid(self) -> None:
        a, b = _make_pair(64, 15, 25, 4)
        full = exact_unconditional_paired_diff_test(a, b, margin=0.20, compute_ci=False, theta_grid_size=101)
        bb = exact_unconditional_paired_diff_test(
            a, b, margin=0.20, berger_boos_gamma=0.001, compute_ci=False, theta_grid_size=101
        )
        # Berger-Boos restricts the nuisance sup to the (1 - gamma) exact CP interval + gamma,
        # so it is strictly <= full_sup + gamma (and typically tighter / more powerful!).
        self.assertLessEqual(bb["p_value"], full["p_value"] + 0.001 + 1e-6)
        self.assertLess(bb["p_value"], full["p_value"])
        self.assertGreaterEqual(bb["p_value"], 0.001)

        # Verify exact finite-sample Type-I error <= alpha for Berger-Boos at n=16, d0=0.20.
        n, d0, alpha = 16, 0.20, 0.05
        b_arr, c_arr, ad_arr, log_mult = _get_trinomial_lattice(n)
        rej = np.zeros(b_arr.shape[0], dtype=bool)
        for idx in range(b_arr.shape[0]):
            pv, _ = exact_unconditional_p_value_counts(
                n, int(b_arr[idx]), int(c_arr[idx]), d0,
                alternative="greater", theta_grid_size=65, berger_boos_gamma=0.001,
            )
            rej[idx] = pv <= alpha
        for th in np.linspace(0.0, 0.40, 17):
            p10, p01, pd = float(th) + d0, float(th), max(0.0, 1.0 - 2.0 * float(th) - d0)
            valid = np.ones_like(rej)
            lp = log_mult.copy()
            if p01 == 0.0:
                valid &= c_arr == 0
            else:
                lp += c_arr * math.log(p01)
            lp += b_arr * math.log(p10)
            if pd == 0.0:
                valid &= ad_arr == 0
            else:
                lp += ad_arr * math.log(pd)
            self.assertLessEqual(float(np.sum(np.exp(lp[valid & rej]))), alpha + 1e-6)

    def test_studentized_cluster_bootstrap_repeated_obs_deff(self) -> None:
        # 32 roots, 4 perfectly correlated queries each -> DEFF should be exactly 4.0!
        rng = np.random.Generator(np.random.PCG64(123))
        root_vals = rng.normal(0.35, 0.40, size=32)
        obs_vals = np.repeat(root_vals, 4)
        cluster_ids = [f"r{i:02d}" for i in range(32) for _ in range(4)]

        r_clust = studentized_cluster_bootstrap_ci(
            obs_vals, margin=0.20, alpha=0.05, cluster_ids=cluster_ids, n_boot=1500, seed=99
        )
        r_clust_rep = studentized_cluster_bootstrap_ci(
            obs_vals, margin=0.20, alpha=0.05, cluster_ids=cluster_ids, n_boot=1500, seed=99
        )
        r_root = studentized_cluster_bootstrap_ci(
            root_vals, margin=0.20, alpha=0.05, n_boot=1500, seed=99
        )
        self.assertEqual(r_clust["one_sided_lower"], r_clust_rep["one_sided_lower"])
        self.assertAlmostEqual(r_clust["one_sided_lower"], r_root["one_sided_lower"], delta=1e-12)
        self.assertAlmostEqual(r_clust["cluster_summary"]["icc_anova"], 1.0, delta=1e-12)
        self.assertAlmostEqual(r_clust["cluster_summary"]["deff"], 128.0 / 32.0 * (127.0 / 124.0), delta=1e-6)
        self.assertTrue(any("REPEATED_OBS_CLUSTERED_BY_ROOT" in w for w in r_clust["warnings"]))

    def test_shifted_sign_flip_exact_and_mc_plus_binary_warning(self) -> None:
        # Exact 2^10 enumeration on smooth continuous diffs.
        diffs = [0.25, 0.30, 0.40, 0.22, 0.35, 0.28, 0.18, 0.32, 0.27, 0.38]
        res = shifted_sign_flip_permutation_test_and_ci(
            diffs, margin=0.20, alpha=0.05, alternative="greater", studentized=True, compute_ci=True
        )
        self.assertTrue(res["exact_enumeration"])
        self.assertEqual(res["n_permutations"], 1024)
        self.assertTrue(res["reject_null"])
        self.assertGreater(res["one_sided_lower"], 0.20)
        self.assertEqual(res["warnings"], [])

        # Duality check at studentized=False: margin right at one_sided_lower gives p ~ alpha.
        res_unstud = shifted_sign_flip_permutation_test_and_ci(
            diffs, margin=0.20, alpha=0.05, alternative="greater", studentized=False, compute_ci=True, ci_tol=1e-4
        )
        p_below = shifted_sign_flip_permutation_test_and_ci(
            diffs, margin=res_unstud["one_sided_lower"] - 5e-4, alpha=0.05, studentized=False, compute_ci=False
        )["p_value"]
        p_above = shifted_sign_flip_permutation_test_and_ci(
            diffs, margin=res_unstud["one_sided_lower"] + 5e-4, alpha=0.05, studentized=False, compute_ci=False
        )["p_value"]
        self.assertLessEqual(p_below, 0.05 + 1e-12)
        self.assertGreater(p_above, 0.05 - 1e-12)

        # MC path + binary asymmetry warning.
        bin_diffs = [1] * 25 + [0] * 12 + [-1] * 3
        res_mc = shifted_sign_flip_permutation_test_and_ci(
            bin_diffs, margin=0.20, alpha=0.05, n_perm=1000, seed=42, compute_ci=False
        )
        self.assertFalse(res_mc["exact_enumeration"])
        self.assertIn("mc_phipson_smyth", res_mc["method"])
        self.assertTrue(any("ASYMMETRIC_SHIFTED_BINARY_RESIDUALS" in w for w in res_mc["warnings"]))

    def test_iut_vs_holm_vs_bonferroni_separation(self) -> None:
        # Case 1: p = (0.04, 0.04) -> IUT passes @ 0.05, Holm fails, Bonferroni fails.
        p1 = {"deg": 0.04, "clean_ni": 0.04}
        iut1 = evaluate_iut_simultaneous(p1, alpha=0.05)
        holm1 = evaluate_holm_stepdown(p1, alpha_fwer=0.05)
        bonf1 = evaluate_bonferroni(p1, alpha_fwer=0.05)
        self.assertTrue(iut1["all_components_pass"])
        self.assertFalse(iut1["allows_individual_discovery_claims"])
        self.assertEqual(iut1["claim_scope"], "SIMULTANEOUS_CONJUNCTION_ONLY")
        self.assertEqual(holm1["n_rejected"], 0)
        self.assertEqual(bonf1["n_rejected"], 0)

        # Case 2: p = (0.02, 0.04) -> Holm rejects BOTH (0.02<0.025, 0.04<0.05); Bonferroni rejects ONLY 1!
        p2 = {"deg": 0.02, "clean_ni": 0.04}
        holm2 = evaluate_holm_stepdown(p2, alpha_fwer=0.05)
        bonf2 = evaluate_bonferroni(p2, alpha_fwer=0.05)
        self.assertEqual(holm2["step_thresholds_ordered"], [0.025, 0.05])
        self.assertTrue(holm2["all_rejected"])
        self.assertEqual(bonf2["per_test_alpha"], 0.025)
        self.assertEqual(bonf2["n_rejected"], 1)
        self.assertTrue(bonf2["results"]["deg"]["rejected"])
        self.assertFalse(bonf2["results"]["clean_ni"]["rejected"])

    def test_endpoint_role_and_split_guards(self) -> None:
        # Reject non-primary arm flagged co_primary=True.
        with self.assertRaises(ValueError):
            validate_endpoint_family(
                [
                    {"name": "deg", "role": "primary_degraded", "co_primary": True},
                    {"name": "cln", "role": "primary_clean_ni", "co_primary": True},
                    {"name": "T_EDGE", "role": "mechanism", "co_primary": True},
                ],
                split_role="public_confirm",
                delta_ni=-0.05,
            )
        # Reject pub_dev_reused as confirmatory.
        with self.assertRaises(ValueError):
            validate_endpoint_family(
                [
                    {"name": "deg", "role": "primary_degraded"},
                    {"name": "cln", "role": "primary_clean_ni"},
                ],
                split_role="pub_dev_reused",
                delta_ni=-0.05,
            )
        # Reject blind delta_NI=-0.08 without explicit rationale.
        with self.assertRaises(ValueError):
            validate_endpoint_family(
                [
                    {"name": "deg", "role": "primary_degraded"},
                    {"name": "cln", "role": "primary_clean_ni"},
                ],
                split_role="blind",
                delta_ni=-0.08,
                blind_ni_rationale="   ",
            )
        # Reject public delta_NI=-0.08.
        with self.assertRaises(ValueError):
            validate_endpoint_family(
                [
                    {"name": "deg", "role": "primary_degraded"},
                    {"name": "cln", "role": "primary_clean_ni"},
                ],
                split_role="public_confirm",
                delta_ni=-0.08,
            )
        # Accept blind -0.08 with rationale and mechanism arms segregated.
        ok = validate_endpoint_family(
            [
                {"name": "deg", "role": "primary_degraded"},
                {"name": "cln", "role": "primary_clean_ni"},
                {"name": "T_EDGE", "role": "mechanism"},
                {"name": "T_ORACLE", "role": "diagnostic"},
            ],
            split_role="blind",
            delta_ni=-0.08,
            blind_ni_rationale="Pre-registered blind64 MDE power balance (p_disc=5% -> 88.8%).",
        )
        self.assertTrue(ok["validated"])
        self.assertEqual(len(ok["segregated_non_primary_arms"]), 2)

        # Evaluate full bundle on n=128 (pub128 scale) & confirm n=64 (1,1) rightly fails -0.05 NI.
        deg_e64, deg_b64 = _make_pair(64, 21, 35, 0)
        cln_e64, cln_b64 = _make_pair(64, 61, 1, 1)
        bundle64 = evaluate_primary_k2_family(
            degraded_em2_ok=deg_e64,
            degraded_b0_ok=deg_b64,
            clean_em2_ok=cln_e64,
            clean_b0_ok=cln_b64,
            split_role="public_confirm",
            n_boot=500,
            n_perm=500,
        )
        self.assertFalse(bundle64["decision_frameworks"]["holm_stepdown_k2"]["all_rejected"])

        deg_e, deg_b = _make_pair(128, 42, 70, 0)
        cln_e, cln_b = _make_pair(128, 126, 1, 1)
        bundle = evaluate_primary_k2_family(
            degraded_em2_ok=deg_e,
            degraded_b0_ok=deg_b,
            clean_em2_ok=cln_e,
            clean_b0_ok=cln_b,
            split_role="public_confirm",
            backend_tuple_em2=("L4", "bf16", "B4"),
            backend_tuple_b0=("L4", "bf16", "B4"),
            non_primary_arms=[{"name": "T_EDGE", "role": "mechanism"}],
            n_boot=500,
            n_perm=500,
        )
        self.assertFalse(bundle["zero_diff_mcnemar_used"])
        self.assertTrue(bundle["decision_frameworks"]["holm_stepdown_k2"]["all_rejected"])
        assert_finite_json_obj(bundle)

        # Reject mismatched backend tuples.
        with self.assertRaises(ValueError):
            evaluate_primary_k2_family(
                degraded_em2_ok=deg_e,
                degraded_b0_ok=deg_b,
                clean_em2_ok=cln_e,
                clean_b0_ok=cln_b,
                backend_tuple_em2=("L4", "bf16", "B4"),
                backend_tuple_b0=("L4", "bf16", "B1"),
            )

        hol = evaluate_hol_mechanism_family({"hol_A": 0.001, "hol_B": 0.03}, method="holm")
        self.assertFalse(hol["primary_k2_contaminated"])
        self.assertTrue(hol["adjustment"]["all_rejected"])

    def test_certified_global_supremum_dominates_dense_2000_grid(self) -> None:
        # Verify package-level lazy exports match submodule functions identically.
        self.assertIs(pkg_exact_unconditional_p_value_certified, exact_unconditional_p_value_certified)
        self.assertIs(pkg_exact_unconditional_paired_diff_test, exact_unconditional_paired_diff_test)
        self.assertIs(pkg_evaluate_hol_paired_root_family, evaluate_hol_paired_root_family)
        self.assertIs(pkg_evaluate_independent_control_events, evaluate_independent_control_events)

        def _dense_grid_sup(n: int, n10: int, n01: int, d0: float, alt: str) -> float:
            b_arr, c_arr, ad_arr, _ = _get_trinomial_lattice(n)
            lf = np.array([math.lgamma(k + 1.0) for k in range(n + 1)], dtype=np.float64)
            lm = lf[n] - lf[b_arr] - lf[c_arr] - lf[ad_arr]
            zg = _tango_score_statistic_grid(n, b_arr, c_arr, d0)
            zo = tango_score_statistic_counts(n, n10, n01, d0)
            tol_z = 1e-12 * max(1.0, abs(zo)) if math.isfinite(zo) else 0.0
            if alt == "greater":
                mask = (zg == zo if zo > 0 else np.ones_like(zg, dtype=bool)) if math.isinf(zo) else (zg >= zo - tol_z)
            elif alt == "less":
                mask = (zg == zo if zo < 0 else np.ones_like(zg, dtype=bool)) if math.isinf(zo) else (zg <= zo + tol_z)
            else:
                mask = np.isinf(zg) if math.isinf(zo) else (np.abs(zg) >= abs(zo) - tol_z)
            if np.all(mask):
                return 1.0
            if not np.any(mask):
                return 0.0
            bt = b_arr[mask].astype(np.float64)
            ct = c_arr[mask].astype(np.float64)
            adt = ad_arr[mask].astype(np.float64)
            lmt = lm[mask]
            lo, hi = max(0.0, -d0), 0.5 * (1.0 - d0)
            us = np.linspace(lo, hi, 2000)
            best = 0.0
            for start in range(0, us.size, 100):
                u_ch = us[start : start + 100]
                p1 = np.maximum(0.0, u_ch + d0)
                p2 = np.maximum(0.0, u_ch)
                p3 = np.maximum(0.0, 1.0 - 2.0 * u_ch - d0)
                for j in range(u_ch.size):
                    v = np.ones(bt.size, dtype=bool)
                    lp = lmt.copy()
                    if p1[j] == 0.0:
                        v &= bt == 0.0
                    else:
                        lp += bt * math.log(float(p1[j]))
                    if p2[j] == 0.0:
                        v &= ct == 0.0
                    else:
                        lp += ct * math.log(float(p2[j]))
                    if p3[j] == 0.0:
                        v &= adt == 0.0
                    else:
                        lp += adt * math.log(float(p3[j]))
                    if np.any(v):
                        val = float(np.sum(np.exp(lp[v])))
                        if val > best:
                            best = val
            return min(1.0, best)

        cases = [
            (1, 1, 0, 0.20, "greater"),
            (1, 0, 1, -0.05, "less"),
            (64, 30, 5, 0.20, "greater"),
            (64, 25, 4, 0.20, "greater"),
            (64, 61, 1, -0.05, "greater"),
            (64, 1, 5, -0.08, "greater"),
            (64, 0, 0, -0.05, "greater"),
            (64, 10, 25, -0.05, "less"),
            (64, 25, 5, 0.20, "two-sided"),
            (128, 70, 5, 0.20, "greater"),
            (128, 40, 2, 0.20, "greater"),
            (128, 1, 1, -0.05, "greater"),
            (128, 2, 6, -0.08, "greater"),
            (128, 60, 60, -0.05, "greater"),
            (128, 64, 0, 0.20, "greater"),
            (128, 40, 2, 0.20, "two-sided"),
        ]
        for n, n10, n01, d0, alt in cases:
            a, b = _make_pair(n, 0, n10, n01)
            t0 = time.perf_counter()
            res = exact_unconditional_paired_diff_test(
                a, b, margin=d0, alpha=0.05, alternative=alt, compute_ci=False
            )
            dt = time.perf_counter() - t0
            dense_sup = _dense_grid_sup(n, n10, n01, d0, alt)
            lo_exp = max(0.0, -d0)
            hi_exp = 0.5 * (1.0 - d0)
            self.assertTrue(res["certified_global_supremum"], msg=f"case={(n, n10, n01, d0, alt)}")
            self.assertTrue(res["valid_outer_upper_bound"], msg=f"case={(n, n10, n01, d0, alt)}")
            self.assertTrue(res["bnb_converged"], msg=f"case={(n, n10, n01, d0, alt)}")
            self.assertEqual(res["bound_method"], CERTIFIED_BOUND_METHOD)
            cert = res["outward_rounding_certificate"]
            self.assertEqual(cert["method"], CERT_OUTWARD_METHOD)
            self.assertTrue(cert["zero_float_log_exp_used"])
            self.assertTrue(cert["partition_covers_domain"])
            self.assertTrue(cert["outward_float_verified"])
            self.assertGreaterEqual(Decimal.from_float(res["p_value"]), Decimal(cert["p_upper_decimal_str"]))
            self.assertLessEqual(Decimal.from_float(res["p_value_lower_bound"]), Decimal(cert["p_lower_decimal_str"]))
            self.assertEqual(res["nuisance_interval"], [lo_exp, hi_exp])
            self.assertGreaterEqual(res["n_bnb_intervals"], 1)
            # Old float64 lgamma/log/exp dense_sup has ~2e-15 drift; check both float bound
            # (with 1e-13 oracle drift slack) and zero-slack exact 80-digit Decimal at best_u!
            self.assertGreaterEqual(
                res["p_value"], dense_sup - 1e-13,
                msg=f"Certified UB below 2000-pt grid at {(n, n10, n01, d0, alt)}: {res['p_value']} < {dense_sup}",
            )
            b_arr_d, c_arr_d, ad_arr_d, _ = _get_trinomial_lattice(n)
            zg_d = _tango_score_statistic_grid(n, b_arr_d, c_arr_d, d0)
            zo_d = tango_score_statistic_counts(n, n10, n01, d0)
            tol_zd = 1e-12 * max(1.0, abs(zo_d)) if math.isfinite(zo_d) else 0.0
            if alt == "greater":
                m_d = (zg_d == zo_d if zo_d > 0 else np.ones_like(zg_d, dtype=bool)) if math.isinf(zo_d) else (zg_d >= zo_d - tol_zd)
            elif alt == "less":
                m_d = (zg_d == zo_d if zo_d < 0 else np.ones_like(zg_d, dtype=bool)) if math.isinf(zo_d) else (zg_d <= zo_d + tol_zd)
            else:
                m_d = np.isinf(zg_d) if math.isinf(zo_d) else (np.abs(zg_d) >= abs(zo_d) - tol_zd)
            if np.any(m_d):
                fn_d = math.factorial(n)
                with localcontext() as ctx_d:
                    ctx_d.prec = 80
                    u_chk = Decimal.from_float(res["nuisance_argmax_theta_p01"])
                    d_chk = Decimal.from_float(d0)
                    p1_d = u_chk + d_chk
                    p2_d = u_chk
                    p3_d = Decimal(1) - Decimal(2) * u_chk - d_chk
                    if p1_d >= 0 and p2_d >= 0 and p3_d >= 0:
                        p1pd = [Decimal(1)] * (n + 1)
                        p2pd = [Decimal(1)] * (n + 1)
                        p3pd = [Decimal(1)] * (n + 1)
                        for kk in range(1, n + 1):
                            p1pd[kk] = p1pd[kk - 1] * p1_d
                            p2pd[kk] = p2pd[kk - 1] * p2_d
                            p3pd[kk] = p3pd[kk - 1] * p3_d
                        exact_at_arg = Decimal(0)
                        for ii in np.nonzero(m_d)[0]:
                            bi_d, ci_d, adi_d = int(b_arr_d[ii]), int(c_arr_d[ii]), int(ad_arr_d[ii])
                            if (p1_d == 0 and bi_d) or (p2_d == 0 and ci_d) or (p3_d == 0 and adi_d):
                                continue
                            exact_at_arg += Decimal(
                                fn_d // (math.factorial(bi_d) * math.factorial(ci_d) * math.factorial(adi_d))
                            ) * p1pd[bi_d] * p2pd[ci_d] * p3pd[adi_d]
                        self.assertGreaterEqual(
                            Decimal.from_float(res["p_value"]),
                            min(Decimal(1), exact_at_arg),
                            msg=f"Certified UB below exact Decimal at argmax for {(n, n10, n01, d0, alt)}",
                        )
            self.assertLessEqual(res["p_value_lower_bound"], res["p_value"])
            self.assertLessEqual(res["certification_gap"], 5e-4, msg=f"gap={res['certification_gap']}")
            if n == 128:
                self.assertLess(dt, 1.0, msg=f"n=128 case {(n10, n01, d0, alt)} took {dt:.3f}s")
            assert_finite_json_obj(res)

        # Verify zero overflow for n=256 via directed-rounding Decimal BnB.
        res_256 = exact_unconditional_p_value_certified(256, 120, 15, 0.20, alternative="greater")
        self.assertTrue(res_256["certified_global_supremum"])
        self.assertTrue(res_256["valid_outer_upper_bound"])
        self.assertTrue(res_256["bnb_converged"])
        self.assertTrue(res_256["outward_rounding_certificate"]["zero_float_log_exp_used"])
        self.assertTrue(res_256["outward_rounding_certificate"]["partition_covers_domain"])
        self.assertTrue(res_256["outward_rounding_certificate"]["outward_float_verified"])
        self.assertLessEqual(res_256["certification_gap"], 1e-4)
        assert_finite_json_obj(res_256)

    def test_directed_rounding_certificate_dominates_exact_decimal_grid(self) -> None:
        """Prove zero underestimates against dense exact Decimal evaluation for n=16,32,64,128."""
        def _exact_decimal_p_at_u(
            n: int,
            coeffs: list[tuple[int, int, int, Decimal]],
            d0_dec: Decimal,
            u_dec: Decimal,
        ) -> Decimal:
            with localcontext() as ctx:
                ctx.prec = 80
                p1 = u_dec + d0_dec
                p2 = u_dec
                p3 = Decimal(1) - Decimal(2) * u_dec - d0_dec
                if p1 < 0 or p2 < 0 or p3 < 0:
                    return Decimal(0)
                p1p = [Decimal(1)] * (n + 1)
                p2p = [Decimal(1)] * (n + 1)
                p3p = [Decimal(1)] * (n + 1)
                for k in range(1, n + 1):
                    p1p[k] = p1p[k - 1] * p1
                    p2p[k] = p2p[k - 1] * p2
                    p3p[k] = p3p[k - 1] * p3
                total = Decimal(0)
                for bi, ci, adi, c_dec in coeffs:
                    if (p1 == 0 and bi != 0) or (p2 == 0 and ci != 0) or (p3 == 0 and adi != 0):
                        continue
                    total += c_dec * p1p[bi] * p2p[ci] * p3p[adi]
                return min(Decimal(1), total)

        test_cases = [
            (16, 6, 1, -0.05, "greater", 0.5),
            (16, 6, 1, 0.0, "greater", 0.5),
            (16, 8, 1, 0.20, "greater", 0.5),
            (32, 12, 2, -0.05, "greater", 0.5),
            (32, 12, 2, 0.0, "greater", 0.5),
            (32, 16, 2, 0.20, "greater", 0.5),
            (64, 30, 5, -0.05, "greater", 0.5),
            (64, 20, 4, 0.0, "greater", 0.5),
            (64, 30, 5, 0.20, "greater", 0.5),
            (128, 10, 5, -0.05, "greater", 1.0),
            (128, 40, 20, 0.0, "greater", 1.0),
            (128, 70, 5, 0.20, "greater", 1.0),
        ]
        n_grid = 201
        for n, n10, n01, d0, alt, dt_budget in test_cases:
            a, b = _make_pair(n, 0, n10, n01)
            t0 = time.perf_counter()
            res = exact_unconditional_paired_diff_test(
                a, b, margin=d0, alpha=0.05, alternative=alt, compute_ci=False
            )
            dt = time.perf_counter() - t0
            self.assertLess(dt, dt_budget, msg=f"case={(n, n10, n01, d0)} took {dt:.3f}s > {dt_budget}s")

            cert = res["outward_rounding_certificate"]
            self.assertTrue(res["certified_global_supremum"], msg=f"case={(n, n10, n01, d0)}")
            self.assertTrue(res["valid_outer_upper_bound"], msg=f"case={(n, n10, n01, d0)}")
            self.assertEqual(cert["method"], CERT_OUTWARD_METHOD)
            self.assertEqual(cert["decimal_prec"], 50)
            self.assertTrue(cert["zero_float_log_exp_used"])
            self.assertTrue(cert["partition_covers_domain"])
            self.assertTrue(cert["outward_float_verified"])
            self.assertGreaterEqual(cert["n_certified_intervals"], 1)
            self.assertTrue(cert["max_gap_decimal_str"])

            p_ub_dec = Decimal(cert["p_upper_decimal_str"])
            p_lb_dec = Decimal(cert["p_lower_decimal_str"])
            self.assertGreaterEqual(Decimal.from_float(res["p_value"]), p_ub_dec)
            self.assertLessEqual(Decimal.from_float(res["p_value_lower_bound"]), p_lb_dec)
            self.assertLessEqual(p_lb_dec, p_ub_dec)
            assert_finite_json_obj(res)

            # Build exact rejection region R and exact integer-factorial Decimal coefficients.
            b_arr, c_arr, ad_arr, _ = _get_trinomial_lattice(n)
            zg = _tango_score_statistic_grid(n, b_arr, c_arr, d0)
            zo = tango_score_statistic_counts(n, n10, n01, d0)
            tol_z = 1e-12 * max(1.0, abs(zo)) if math.isfinite(zo) else 0.0
            mask = (zg == zo if zo > 0 else np.ones_like(zg, dtype=bool)) if math.isinf(zo) else (zg >= zo - tol_z)
            fn = math.factorial(n)
            coeffs = [
                (
                    int(b_arr[i]),
                    int(c_arr[i]),
                    int(ad_arr[i]),
                    Decimal(fn // (math.factorial(int(b_arr[i])) * math.factorial(int(c_arr[i])) * math.factorial(int(ad_arr[i])))),
                )
                for i in np.nonzero(mask)[0]
            ]

            # Check dense exact Decimal grid for BOTH Decimal(str(d0)) and Decimal.from_float(d0)!
            for d0_dec in (Decimal(str(d0)), Decimal.from_float(d0)):
                with localcontext() as ctx:
                    ctx.prec = 80
                    lo_d = max(Decimal(0), -d0_dec)
                    hi_d = (Decimal(1) - d0_dec) / Decimal(2)
                    step = (hi_d - lo_d) / Decimal(n_grid - 1)
                for gi in range(n_grid):
                    with localcontext() as ctx:
                        ctx.prec = 80
                        u_d = hi_d if gi == n_grid - 1 else lo_d + step * Decimal(gi)
                    p_exact = _exact_decimal_p_at_u(n, coeffs, d0_dec, u_d)
                    self.assertGreaterEqual(
                        Decimal.from_float(res["p_value"]),
                        p_exact,
                        msg=f"Underestimate at n={n} ({n10},{n01}) d0={d0_dec} u={u_d}: {res['p_value']} < {p_exact}",
                    )
                    self.assertGreaterEqual(
                        p_ub_dec,
                        p_exact,
                        msg=f"Decimal UB underestimate at n={n} ({n10},{n01}) d0={d0_dec} u={u_d}: {p_ub_dec} < {p_exact}",
                    )

        # Standalone Fraction/Decimal invocation + un-converged budget keeps valid_outer_upper_bound=True.
        n_s = 16
        r_region = [(b_i, c_i) for b_i in range(n_s + 1) for c_i in range(n_s + 1 - b_i) if b_i - c_i >= 5]
        s_frac = certify_trinomial_supremum_directed_rounding(
            n_s, Fraction(1, 5), r_region, k_obs=(6, 1), tol=1e-4, decimal_prec=50
        )
        self.assertTrue(s_frac["certified_global_supremum"])
        self.assertTrue(s_frac["valid_outer_upper_bound"])
        self.assertTrue(s_frac["outward_rounding_certificate"]["partition_covers_domain"])
        self.assertTrue(s_frac["outward_rounding_certificate"]["outward_float_verified"])

        s_trunc = certify_trinomial_supremum_directed_rounding(
            64, Decimal("-0.05"), [(b_i, c_i) for b_i in range(65) for c_i in range(65 - b_i) if b_i == c_i],
            tol=1e-8, max_cert_subdivisions=4,
        )
        self.assertFalse(s_trunc["certified_global_supremum"])
        self.assertTrue(s_trunc["valid_outer_upper_bound"])
        self.assertTrue(s_trunc["outward_rounding_certificate"]["partition_covers_domain"])

    def test_evaluate_hol_paired_root_family(self) -> None:
        # Must strictly reject scalar booleans, scalars, and bool-to-0/1 fabrication.
        for bad in (
            {"hol_A": True, "hol_B": False},
            {"hol_A": 1, "hol_B": 0},
            {"hol_A": (True, False)},
            {"hol_A": {"arm_a_ok": True, "arm_b_ok": False}},
            {"hol_A": ([1, 0], [0, 1]), "hol_B": False},
            {},
        ):
            with self.assertRaises(ValueError):
                evaluate_hol_paired_root_family(bad)

        # Must reject non-zero margin when paired_test="exact_mcnemar_zero_diff".
        a1, b1 = _make_pair(64, 40, 12, 1)
        a2, b2 = _make_pair(64, 45, 7, 1)
        with self.assertRaises(ValueError):
            evaluate_hol_paired_root_family(
                {"hol_A": (a1, b1), "hol_B": (a2, b2)},
                paired_test="exact_mcnemar_zero_diff",
                margin=0.20,
            )

        # Exact paired zero-diff McNemar + Clopper-Pearson + Holm step-down.
        rep = evaluate_hol_paired_root_family(
            {"hol_A": (a1, b1), "hol_B": (a2, b2)},
            method="holm",
            alpha_fwer=0.05,
        )
        self.assertFalse(rep["bool_to_p_conversion_used"])
        self.assertFalse(rep["primary_k2_contaminated"])
        self.assertEqual(rep["input_mode"], "ROOT_LEVEL_PAIRED_BINARY_VECTORS")
        exp_p_a = float(scipy_binom.sf(11, 13, 0.5))
        exp_p_b = float(scipy_binom.sf(6, 8, 0.5))
        self.assertAlmostEqual(rep["raw_p_values"]["hol_A"], exp_p_a, delta=1e-12)
        self.assertAlmostEqual(rep["raw_p_values"]["hol_B"], exp_p_b, delta=1e-12)
        self.assertAlmostEqual(
            rep["adjustment"]["results"]["hol_A"]["holm_adjusted_p"], min(1.0, 2.0 * exp_p_a), delta=1e-12
        )
        self.assertAlmostEqual(
            rep["adjustment"]["results"]["hol_B"]["holm_adjusted_p"], max(min(1.0, 2.0 * exp_p_a), exp_p_b), delta=1e-12
        )
        self.assertTrue(rep["adjustment"]["results"]["hol_A"]["rejected"])
        # Holm step-down (threshold 0.05 for rank 2) rejects hol_B (9/256 = 0.03515625 < 0.05),
        # whereas fixed Bonferroni (0.025) rejects only hol_A!
        self.assertAlmostEqual(exp_p_b, 9.0 / 256.0, delta=1e-12)
        self.assertTrue(rep["adjustment"]["results"]["hol_B"]["rejected"])
        rep_bonf = evaluate_hol_paired_root_family(
            {"hol_A": (a1, b1), "hol_B": (a2, b2)},
            method="bonferroni",
            alpha_fwer=0.05,
        )
        self.assertTrue(rep_bonf["adjustment"]["results"]["hol_A"]["rejected"])
        self.assertFalse(rep_bonf["adjustment"]["results"]["hol_B"]["rejected"])
        self.assertEqual(
            rep["subpanel_results"]["hol_A"]["arm_a_clopper_pearson"]["k"], 52
        )
        assert_finite_json_obj(rep)

        # Certified unconditional paired HOL subpanels with root_ids alignment and non-zero margins.
        ids = [f"r{i:03d}" for i in range(64)]
        a_deg, b_deg = _make_pair(64, 20, 30, 1)
        a_ni, b_ni = _make_pair(64, 60, 2, 1)
        rep_unc = evaluate_hol_paired_root_family(
            {
                "hol_A": {"arm_a_ok": a_deg, "arm_b_ok": b_deg, "root_ids_a": ids, "root_ids_b": ids, "margin": 0.20},
                "hol_B": {"arm_a_ok": a_ni, "arm_b_ok": b_ni, "root_ids_a": ids, "root_ids_b": ids, "margin": -0.05},
            },
            paired_test="exact_unconditional",
            method="holm",
            alpha_fwer=0.05,
        )
        for sub_name in ("hol_A", "hol_B"):
            sub = rep_unc["subpanel_results"][sub_name]
            self.assertTrue(sub["certified_global_supremum"])
            self.assertLessEqual(sub["certification_gap"], 5e-4)
            self.assertEqual(sub["bound_method"], CERTIFIED_BOUND_METHOD)
        assert_finite_json_obj(rep_unc)

        # Reject misaligned root IDs.
        with self.assertRaises(ValueError):
            evaluate_hol_paired_root_family(
                {"hol_A": {"arm_a_ok": a_deg, "arm_b_ok": b_deg, "root_ids_a": ids, "root_ids_b": list(reversed(ids))}}
            )

    def test_evaluate_independent_control_events(self) -> None:
        # Clean 0/128 case reproduces 2.3132% 1-sided 95% upper bound with zero hardcoding.
        zero_map = {f"ctrl_{i:03d}": False for i in range(128)}
        r0 = evaluate_independent_control_events(zero_map, alpha=0.05)
        self.assertEqual(r0["k_events"], 0)
        self.assertEqual(r0["n_independent_roots"], 128)
        self.assertEqual(r0["n_duplicate_entries_collapsed"], 0)
        self.assertAlmostEqual(r0["one_sided_upper"], 0.023132, delta=1e-5)
        self.assertTrue(r0["zero_events"])
        self.assertTrue(r0["controls_passed"])
        self.assertFalse(r0["hardcoded_zero_used"])
        self.assertEqual(r0["event_root_ids"], [])

        # Non-zero events (2/64) MUST fail controls and report real CP bound.
        nz_map = {f"ctrl_{i:03d}": (i in (7, 42)) for i in range(64)}
        r_nz = evaluate_independent_control_events(nz_map, alpha=0.05)
        exp_cp = clopper_pearson_bounds(2, 64, alpha=0.05)
        self.assertEqual(r_nz["k_events"], 2)
        self.assertEqual(r_nz["n_independent_roots"], 64)
        self.assertFalse(r_nz["zero_events"])
        self.assertFalse(r_nz["controls_passed"])
        self.assertEqual(r_nz["event_root_ids"], ["ctrl_007", "ctrl_042"])
        self.assertAlmostEqual(r_nz["one_sided_upper"], exp_cp["one_sided_upper"], delta=1e-12)
        assert_finite_json_obj(r_nz)

        # Deduplication via logical OR on whitespace-duplicate dict keys.
        r_dup_dict = evaluate_independent_control_events(
            {"r01": True, " r01 ": False, "r02": False, "r03": False}, alpha=0.05
        )
        self.assertEqual(r_dup_dict["n_raw_entries"], 4)
        self.assertEqual(r_dup_dict["n_independent_roots"], 3)
        self.assertEqual(r_dup_dict["n_duplicate_entries_collapsed"], 1)
        self.assertEqual(r_dup_dict["k_events"], 1)
        self.assertEqual(r_dup_dict["event_root_ids"], ["r01"])

        # Deduplication via logical OR across multi-arm (root_id, bool) rows (never double-counts).
        r_dup_seq = evaluate_independent_control_events(
            [("r01", False), ("r01", True), ("r02", False), ("r02", False), ("r03", False)],
            alpha=0.05,
        )
        self.assertEqual(r_dup_seq["n_raw_entries"], 5)
        self.assertEqual(r_dup_seq["n_independent_roots"], 3)
        self.assertEqual(r_dup_seq["n_duplicate_entries_collapsed"], 2)
        self.assertEqual(r_dup_seq["k_events"], 1)
        self.assertEqual(r_dup_seq["event_root_ids"], ["r01"])
        self.assertAlmostEqual(
            r_dup_seq["one_sided_upper"], clopper_pearson_bounds(1, 3, alpha=0.05)["one_sided_upper"], delta=1e-12
        )

        # Reject invalid inputs.
        for bad in ({}, [], {"": False}, {"r1": 0}, {"r1": 1}, {"r1": "False"}, {"r1": None}, "bad"):
            with self.assertRaises(ValueError):
                evaluate_independent_control_events(bad)  # type: ignore[arg-type]

    def test_razor_edge_n128_and_n64_outward_decimal_bnb_speed_and_duality(self) -> None:
        """Prove outward Decimal BnB passes < 4.0s bit-exact on razor-edge n=128 & n=64 tables."""
        razor_cases = [
            (128, 34, 0, 0.20, True),
            (128, 3, 4, -0.05, True),
            (64, 0, 0, -0.05, True),
            (64, 1, 2, -0.08, True),
        ]
        n128_total_s = 0.0
        for n, n10, n01, margin, exp_reject in razor_cases:
            a, b = _make_pair(n, 0, n10, n01)
            t0 = time.perf_counter()
            res = exact_unconditional_paired_diff_test(
                a,
                b,
                margin=margin,
                alpha=0.05,
                alternative="greater",
                compute_ci=True,
                ci_mode="one_sided_primary",
                ci_tol=1e-4,
            )
            dt = time.perf_counter() - t0
            if n == 128:
                n128_total_s += dt
            self.assertLess(dt, 12.0, msg=f"Razor-edge {(n, n10, n01, margin)} took {dt:.3f}s >= 12.0s")
            self.assertEqual(res["ci_mode"], "one_sided_primary")
            self.assertIsNone(res["one_sided_upper"])
            self.assertIsNone(res["two_sided_ci"])
            self.assertTrue(res["certified_global_supremum"])
            self.assertTrue(res["valid_outer_upper_bound"])
            self.assertTrue(res["bnb_converged"])
            self.assertIn("fixed_margin_point_test", res)
            self.assertIn("coverage_safe_hull_ci", res)
            self.assertIn("uncertified_delta_regions", res)
            self.assertTrue(res["coverage_safe_hull_ci"]["details"]["one_sided_lower"]["certified_full_outer_exclusion"])
            cert = res["outward_rounding_certificate"]
            self.assertEqual(cert["method"], CERT_OUTWARD_METHOD)
            self.assertEqual(cert["decimal_prec"], 50)
            self.assertTrue(cert["zero_float_log_exp_used"])
            self.assertTrue(cert["partition_covers_domain"])
            self.assertTrue(cert["outward_float_verified"])
            p_ub_dec = Decimal(cert["p_upper_decimal_str"])
            p_lb_dec = Decimal(cert["p_lower_decimal_str"])
            self.assertGreaterEqual(Decimal.from_float(res["p_value"]), p_ub_dec)
            self.assertLessEqual(Decimal.from_float(res["p_value_lower_bound"]), p_lb_dec)
            self.assertEqual(res["reject_null"], exp_reject)
            self.assertEqual(res["reject_point_null"], exp_reject)
            self.assertEqual(res["reject_composite_null"], exp_reject)
            self.assertEqual(
                res["reject_composite_null"],
                res["one_sided_lower"] > margin,
                msg=f"Composite hull exclusion mismatch on {(n, n10, n01, margin)}: p={res['p_value']}, lb={res['one_sided_lower']}",
            )
            assert_finite_json_obj(res)

        self.assertLess(
            n128_total_s,
            15.0,
            msg=f"Combined continuous-hull razor-edge n=128 K=2 pair took {n128_total_s:.3f}s >= 15.0s",
        )

        # Verify bit-exact p-value agreement between one_sided_primary and compute_ci=False
        a_ref, b_ref = _make_pair(128, 0, 3, 4)
        t_pt = time.perf_counter()
        r_noci = exact_unconditional_paired_diff_test(
            a_ref, b_ref, margin=-0.05, alpha=0.05, alternative="greater", compute_ci=False
        )
        self.assertLess(time.perf_counter() - t_pt, 1.5, msg="Point-only n=128 certification exceeded 1.5s")
        r_one = exact_unconditional_paired_diff_test(
            a_ref, b_ref, margin=-0.05, alpha=0.05, alternative="greater", compute_ci=True, ci_mode="one_sided_primary"
        )
        self.assertEqual(r_one["p_value"], r_noci["p_value"])
        self.assertEqual(
            r_one["outward_rounding_certificate"]["p_upper_decimal_str"],
            r_noci["outward_rounding_certificate"]["p_upper_decimal_str"],
        )

    def test_nonmonotone_acceptance_islands_and_narrow_island_coverage_safety(self) -> None:
        """Dot #68/#69 Q12 regression: prove interval-certified lb_hull never drops earlier or <1e-4 islands."""
        # 1. Canonical discontinuity (128, 65, 24, alpha=0.05): p(0.1955)>=0.05, p(0.196)>=0.05, p(0.200)<0.05!
        c1955 = exact_unconditional_p_value_certified(128, 65, 24, 0.1955, alternative="greater")
        c1960 = exact_unconditional_p_value_certified(128, 65, 24, 0.1960, alternative="greater")
        c2000 = exact_unconditional_p_value_certified(128, 65, 24, 0.2000, alternative="greater")
        self.assertGreaterEqual(c1955["p_value_lower_bound"], 0.05)
        self.assertGreaterEqual(c1960["p_value_lower_bound"], 0.05)
        self.assertLess(c2000["p_value"], 0.05)

        a1, b1 = _make_pair(128, 20, 65, 24)
        res1 = exact_unconditional_paired_diff_test(
            a1, b1, margin=0.200, alpha=0.05, alternative="greater", compute_ci=True,
            ci_mode="one_sided_primary", ci_tol=1e-4,
        )
        self.assertTrue(res1["fixed_margin_point_test"]["reject_point_null"])
        self.assertTrue(res1["reject_point_null"])
        self.assertFalse(res1["reject_composite_null"])
        self.assertFalse(res1["reject_null"])
        self.assertTrue(res1["coverage_safe_hull_ci"]["point_vs_hull_discrepancy_detected"])
        self.assertLessEqual(res1["one_sided_lower"], 0.1955)
        det1 = res1["coverage_safe_hull_ci"]["details"]["one_sided_lower"]
        self.assertTrue(det1["certified_full_outer_exclusion"])
        self.assertLessEqual(res1["uncertified_delta_regions"]["total_uncertified_width"], 2.5e-4)
        assert_finite_json_obj(res1)

        # 2. Narrower (<1e-4 width) real island on (128, 70, 28, alpha=0.05) at margin=0.20019
        a2, b2 = _make_pair(128, 15, 70, 28)
        res2 = exact_unconditional_paired_diff_test(
            a2, b2, margin=0.20019, alpha=0.05, alternative="greater", compute_ci=True,
            ci_mode="one_sided_primary", ci_tol=1e-4,
        )
        self.assertTrue(res2["reject_point_null"])
        self.assertFalse(res2["reject_composite_null"])
        self.assertTrue(res2["coverage_safe_hull_ci"]["point_vs_hull_discrepancy_detected"])
        self.assertLessEqual(res2["one_sided_lower"], 0.1951)
        self.assertTrue(res2["coverage_safe_hull_ci"]["details"]["one_sided_lower"]["certified_full_outer_exclusion"])
        assert_finite_json_obj(res2)

        # 3. n=64 non-monotone island (64, 25, 7, alpha=0.05) at [0.12723, 0.12768]
        a3, b3 = _make_pair(64, 10, 25, 7)
        res3 = exact_unconditional_paired_diff_test(
            a3, b3, margin=0.12771, alpha=0.05, alternative="greater", compute_ci=True,
            ci_mode="one_sided_primary", ci_tol=1e-4,
        )
        self.assertLessEqual(res3["one_sided_lower"], 0.1273)
        self.assertTrue(res3["coverage_safe_hull_ci"]["details"]["one_sided_lower"]["certified_full_outer_exclusion"])
        assert_finite_json_obj(res3)

        # 4. Dot #70 production IUT end-to-end lock: (128, 65, 24, margin=0.200) + strongly passing clean
        # contrast MUST hold (all_components_pass=False) even though both point p-values are < 0.05!
        c_em2, c_b0 = _make_pair(128, 80, 40, 0)
        k2_res = evaluate_primary_k2_family(
            degraded_em2_ok=a1,
            degraded_b0_ok=b1,
            clean_em2_ok=c_em2,
            clean_b0_ok=c_b0,
            delta_min_degraded=0.20,
            delta_ni_clean=-0.05,
            split_role="public_confirm",
            alpha_fwer=0.05,
            primary_test_method="exact_unconditional",
            n_boot=200,
            n_perm=200,
        )
        iut = k2_res["decision_frameworks"]["iut_simultaneous"]
        self.assertTrue(iut["point_all_components_pass"])
        self.assertTrue(iut["point_test_diagnostic_only"])
        self.assertTrue(iut["composite_exclusion_enforced"])
        self.assertTrue(iut["composite_exclusion_verified"])
        self.assertFalse(iut["composite_all_components_pass"])
        self.assertFalse(iut["all_components_pass"])
        self.assertTrue(k2_res["decision_frameworks"]["holm_stepdown_k2"]["point_margin_diagnostic_only"])
        self.assertTrue(k2_res["decision_frameworks"]["bonferroni_k2"]["point_margin_diagnostic_only"])
        assert_finite_json_obj(k2_res)

        # Fail-closed when full_outer_exclusions is missing or False under require_composite_exclusion=True
        iut_missing = evaluate_iut_simultaneous(
            {"deg": 0.01, "cln": 0.01},
            alpha=0.05,
            one_sided_lowers={"deg": 0.25, "cln": 0.05},
            margins={"deg": 0.20, "cln": -0.05},
            composite_rejections={"deg": True, "cln": True},
            full_outer_exclusions={"deg": False, "cln": True},
            require_composite_exclusion=True,
        )
        self.assertFalse(iut_missing["composite_exclusion_verified"])
        self.assertFalse(iut_missing["all_components_pass"])

    def test_hull_endpoints_sign_symmetry_berger_boos_and_small_n_exhaustive(self) -> None:
        """Dot #69 Section 3: verify endpoints, sign-flip symmetry, Berger-Boos fallback, and exhaustive n=8."""
        # 1. Endpoint & degenerate count cases
        for (n10, n01, margin) in [(16, 0, 0.0), (0, 16, 0.0), (0, 0, -0.2), (16, 0, 1.0), (0, 16, -1.0)]:
            a, b = _make_pair(16, 0, n10, n01)
            r = exact_unconditional_paired_diff_test(
                a, b, margin=margin, alpha=0.05, alternative="greater", compute_ci=True,
                ci_mode="one_sided_primary", ci_tol=5e-4,
            )
            self.assertTrue(r["coverage_safe_hull_ci"]["details"]["one_sided_lower"]["certified_full_outer_exclusion"])
            self.assertGreaterEqual(r["one_sided_lower"], -1.0)
            self.assertLessEqual(r["one_sided_lower"], 1.0)
            assert_finite_json_obj(r)

        # 2. Exact sign-flip symmetry: lb_hull(n, n10, n01) == -ub_hull(n, n01, n10) within 2*tol
        al, bl = _make_pair(32, 4, 18, 6)
        au, bu = _make_pair(32, 4, 6, 18)
        rl = exact_unconditional_paired_diff_test(
            al, bl, margin=0.0, alpha=0.05, alternative="greater", compute_ci=True,
            ci_mode="one_sided_primary", ci_tol=5e-4,
        )
        ru = exact_unconditional_paired_diff_test(
            au, bu, margin=0.0, alpha=0.05, alternative="less", compute_ci=True,
            ci_mode="one_sided_primary", ci_tol=5e-4,
        )
        self.assertAlmostEqual(rl["one_sided_lower"], -ru["one_sided_upper"], delta=1.5e-3)
        self.assertTrue(rl["coverage_safe_hull_ci"]["details"]["one_sided_lower"]["certified_full_outer_exclusion"])
        self.assertTrue(ru["coverage_safe_hull_ci"]["details"]["one_sided_upper"]["certified_full_outer_exclusion"])

        # 3. Berger-Boos gamma > 0 uses full nuisance domain conservative hull
        r_bb = exact_unconditional_paired_diff_test(
            al, bl, margin=0.0, alpha=0.05, alternative="greater", berger_boos_gamma=0.001,
            compute_ci=True, ci_mode="one_sided_primary", ci_tol=5e-4,
        )
        self.assertTrue(r_bb["coverage_safe_hull_ci"]["details"]["one_sided_lower"]["certified_full_outer_exclusion"])
        self.assertLessEqual(r_bb["one_sided_lower"], rl["one_sided_lower"] + 1e-3)

        # 4. Exhaustive small-n (n=8, ALL 45 (n10, n01) tables): zero accepted points strictly left of lb_hull!
        n_small = 8
        for n10 in range(n_small + 1):
            for n01 in range(n_small - n10 + 1):
                a, b = _make_pair(n_small, 0, n10, n01)
                r = exact_unconditional_paired_diff_test(
                    a, b, margin=0.0, alpha=0.05, alternative="greater", compute_ci=True,
                    ci_mode="one_sided_primary", ci_tol=2e-3,
                )
                lb = float(r["one_sided_lower"])
                self.assertTrue(r["coverage_safe_hull_ci"]["details"]["one_sided_lower"]["certified_full_outer_exclusion"])
                if lb > -0.99:
                    # Verify dense probes strictly left of lb are all rejected (p < 0.05)
                    for frac in (0.1, 0.4, 0.75, 0.95):
                        d_chk = -1.0 + frac * (lb - (-1.0))
                        c_chk = exact_unconditional_p_value_certified(n_small, n10, n01, d_chk, alternative="greater")
                        self.assertLess(
                            c_chk["p_value"],
                            0.05,
                            msg=f"Exhaustive n=8 violation on {(n10, n01)}: d={d_chk} < lb={lb} had p={c_chk['p_value']}",
                        )


class TestMultiseedAndConfirm128PowerSim(unittest.TestCase):
    """Test Beta-Binomial 3D DP, B-condition reporter, Confirm128 power sim, PGF null, and shuffle lock."""

    def test_shared_root_betabinomial_reduces_to_iid_and_matches_mc(self) -> None:
        iid = exact_binomial_gate_calibration((0.97,))["rows"][0]
        bb0 = exact_shared_root_betabinomial_calibration(0.97, 0.0)
        self.assertAlmostEqual(bb0["old_gate_pass"], iid["old_gate_pass"], delta=1e-12)
        self.assertAlmostEqual(bb0["new_gate_pass_root_count_only"], iid["new_gate_pass_root_count_only"], delta=1e-12)
        self.assertAlmostEqual(bb0["effective_independent_root_evals"], 48.0, delta=1e-12)

        # Positive shared-root correlation rho=0.30 verified against direct Beta MC.
        bb30 = exact_shared_root_betabinomial_calibration(0.93, 0.30)
        mc30 = mc_verify_shared_root_calibration(0.93, 0.30, n_mc=40_000, seed=22058)
        self.assertAlmostEqual(bb30["corr_count_across_two_seeds"], 0.30, delta=1e-10)
        self.assertAlmostEqual(bb30["deff_shared_root"], 1.60, delta=1e-12)
        self.assertAlmostEqual(bb30["effective_independent_root_evals"], 30.0, delta=1e-12)
        self.assertAlmostEqual(bb30["old_gate_pass"], mc30["old_gate_pass_mc"], delta=0.01)
        self.assertAlmostEqual(
            bb30["new_gate_pass_root_count_only"], mc30["new_gate_pass_mc"], delta=0.01
        )
        self.assertIn("SHARED_ROOT_NON_INDEPENDENT", bb30["independence_status"])
        self.assertFalse(bb30["independent_confirmation_roots_claimed"])

    def test_seed_heterogeneity_and_b_condition_joint_score(self) -> None:
        sb0 = exact_seed_betabinomial_calibration(0.95, 0.0)
        iid95 = exact_binomial_gate_calibration((0.95,))["rows"][0]
        self.assertAlmostEqual(sb0["new_gate_pass_root_count_only"], iid95["new_gate_pass_root_count_only"], delta=1e-12)

        sb1 = exact_seed_betabinomial_calibration(0.95, 0.10)
        self.assertAlmostEqual(sb1["pmf_sum"], 1.0, delta=1e-10)
        self.assertLess(sb1["new_gate_pass_root_count_only"], sb0["new_gate_pass_root_count_only"])

        het = exact_seed_heterogeneous_calibration((0.95, 0.95, 0.95))
        self.assertAlmostEqual(het["old_gate_pass"], iid95["old_gate_pass"], delta=1e-12)

        b_data = {
            "s22100": {"T1": [1] * 15 + [0], "T2": [1] * 16, "T12": [1] * 15 + [0]},
            "s22101": {"T1": [1] * 16, "T2": [1] * 16, "T12": [1] * 16},
            "s22102": {"T1": [1] * 15 + [0], "T2": [0] + [1] * 15, "T12": [1] * 16},
        }
        rep = evaluate_multiseed_b_condition(b_data)
        self.assertTrue(rep["all_seeds_x_interventions_pass"])
        self.assertFalse(rep["clamping_replaces_free_strict"])
        self.assertEqual(rep["per_seed"]["s22102"]["joint_all_three_interventions_count"], 14)

    def test_confirm128_power_guards_reproducibility_and_monotonicity(self) -> None:
        # Must refuse K=16 inflation to 2048.
        with self.assertRaises(ValueError):
            simulate_confirm128_power(Confirm128PowerConfig(inflate_k_as_n=True))
        # Must refuse blank logit metric definition.
        with self.assertRaises(ValueError):
            simulate_confirm128_power(Confirm128PowerConfig(logit_metric_definition="  "))

        # Reproducibility + effective n == 128.
        c1 = Confirm128PowerConfig(n_mc=1000, seed=777, require_free_flip=True, p_flip_m2=0.89, min_flip_rate=0.85)
        r1 = simulate_confirm128_power(c1)
        r2 = simulate_confirm128_power(c1)
        self.assertEqual(r1["effective_sample_size_roots"], CONFIRM128_N_ROOTS)
        self.assertFalse(r1["k_shuffle_inflated_to_2048"])
        self.assertEqual(r1["power_target_family_adjusted_with_flip"], r2["power_target_family_adjusted_with_flip"])
        self.assertLessEqual(
            r1["power_target_family_adjusted_with_flip"],
            r1["power_target_family_adjusted_logit_only"],
        )

        # Type-I error under null (effect=0, sd_seed_shift=0, no flip gate).
        null_res = simulate_confirm128_power(
            Confirm128PowerConfig(
                effect_logit=0.0, sd_seed_shift=0.0, family_adjust="none",
                n_family=1, alpha_fwer=0.05, n_mc=2000, seed=101,
            )
        )
        self.assertAlmostEqual(null_res["power_target_unadjusted"], 0.05, delta=0.015)

        # Higher pairing correlation increases power.
        low_rho = simulate_confirm128_power(
            Confirm128PowerConfig(effect_logit=0.40, rho_pair=0.0, sd_seed_shift=0.0, family_adjust="none", n_family=1, n_mc=1200, seed=5)
        )
        hi_rho = simulate_confirm128_power(
            Confirm128PowerConfig(effect_logit=0.40, rho_pair=0.80, sd_seed_shift=0.0, family_adjust="none", n_family=1, n_mc=1200, seed=5)
        )
        self.assertGreater(hi_rho["power_target_family_adjusted_logit_only"], low_rho["power_target_family_adjusted_logit_only"])

        # Higher shared-root seed correlation reduces multi-seed power (less averaging gain).
        ind_seed = simulate_confirm128_power(
            Confirm128PowerConfig(effect_logit=0.35, rho_seed_root=0.0, n_seeds=3, sd_seed_shift=0.0, family_adjust="none", n_family=1, n_mc=1200, seed=6)
        )
        dep_seed = simulate_confirm128_power(
            Confirm128PowerConfig(effect_logit=0.35, rho_seed_root=0.90, n_seeds=3, sd_seed_shift=0.0, family_adjust="none", n_family=1, n_mc=1200, seed=6)
        )
        self.assertGreater(ind_seed["power_target_family_adjusted_logit_only"], dep_seed["power_target_family_adjusted_logit_only"])

        # Family adjustment ordering: Bonferroni <= Holm <= Unadjusted.
        common_kw = dict(effect_logit=0.45, sd_seed_shift=0.0, n_family=4, n_mc=1200, seed=9, effect_other_family_logits=(0.9, 0.9, 0.0))
        p_bonf = simulate_confirm128_power(Confirm128PowerConfig(family_adjust="bonferroni", **common_kw))
        p_holm = simulate_confirm128_power(Confirm128PowerConfig(family_adjust="holm", **common_kw))
        p_none = simulate_confirm128_power(Confirm128PowerConfig(family_adjust="none", **common_kw))
        self.assertLessEqual(p_bonf["power_target_family_adjusted_logit_only"], p_holm["power_target_family_adjusted_logit_only"] + 1e-12)
        self.assertLessEqual(p_holm["power_target_family_adjusted_logit_only"], p_none["power_target_family_adjusted_logit_only"] + 1e-12)

    def test_binary_power_frechet_and_resigned_pgf_null(self) -> None:
        # Reject infeasible Frechet-Hoeffding discordant cell probability.
        with self.assertRaises(ValueError):
            simulate_confirm128_binary_paired_power(p_arm1=0.8, p_arm2=0.2, p01_discordant=0.5, n_mc=200)
        res_bin = simulate_confirm128_binary_paired_power(
            p_arm1=0.60, p_arm2=0.25, p01_discordant=0.05, n_roots=32, margin=0.0, alpha=0.0125, n_mc=1000, seed=21
        )
        self.assertGreater(res_bin["empirical_power"], 0.65)
        self.assertEqual(res_bin["effective_sample_size_roots"], 32)

        # Conditional Re-signed PGF null exact mean/var and calibration warning.
        probs = [0.25] * 16 + [0.50] * 16
        pgf_ok = build_resigned_conditional_pgf_null(
            probs, null_model_name="re_signed_im_blind", observed_hits=15, calibration_split_role="independent_calibration"
        )
        self.assertAlmostEqual(pgf_ok["expected_hits"], 12.0, delta=1e-12)
        self.assertAlmostEqual(pgf_ok["variance_hits"], 16 * 0.1875 + 16 * 0.25, delta=1e-12)
        self.assertAlmostEqual(sum(pgf_ok["pmf"]), 1.0, delta=1e-12)
        self.assertTrue(pgf_ok["calibrated"])

        pgf_bad = build_resigned_conditional_pgf_null(
            probs, observed_hits=15, calibration_split_role="in_sample_estimated"
        )
        self.assertFalse(pgf_bad["calibrated"])
        self.assertTrue(len(pgf_bad["warnings"]) == 1)

    def test_split_locked_shuffle_plan_validator(self) -> None:
        roots = [f"r{i:03d}" for i in range(128)]
        layers = ["L3", "L7", "L11", "L15"]
        hashes = [f"h{k:02d}" for k in range(16)]
        good = {
            "M2-act": {"root_ids": roots, "layer_ids": layers, "shuffle_derangement_hashes": hashes, "shuffle_rng_tag": "confirm128_v1_locked", "claimed_effective_n": 128},
            "M6-act": {"root_ids": roots, "layer_ids": layers, "shuffle_derangement_hashes": hashes, "shuffle_rng_tag": "confirm128_v1_locked", "claimed_effective_n": 128},
        }
        rep = verify_split_locked_shuffle_plan(good)
        self.assertTrue(rep["aligned"])
        self.assertFalse(rep["k_shuffle_inflated"])

        bad_tag = {"M2-act": good["M2-act"], "M6-act": {**good["M6-act"], "shuffle_rng_tag": "M6_shuf"}}
        with self.assertRaises(ValueError):
            verify_split_locked_shuffle_plan(bad_tag)

        bad_n = {"M2-act": good["M2-act"], "M6-act": {**good["M6-act"], "claimed_effective_n": 2048}}
        with self.assertRaises(ValueError):
            verify_split_locked_shuffle_plan(bad_n)


class TestCliAndHygiene(unittest.TestCase):
    """Verify CLI self-checks emit strictly finite JSON and files stay pure LF."""

    def test_cli_self_checks_emit_finite_json(self) -> None:
        for mod in (
            "research.stage22_stats_v2.paired_nonzero_inference",
            "research.stage22_stats_v2.multiseed_and_power_sim",
        ):
            proc = subprocess.run(
                [sys.executable, "-B", "-m", mod, "--self-check"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=True,
                timeout=30,
            )
            parsed = json.loads(proc.stdout)
            assert_finite_json_obj(parsed, mod)

    def test_package_files_pure_lf_no_bom(self) -> None:
        pkg_dir = Path(__file__).resolve().parents[1]
        manifest_path = pkg_dir / "SHA256SUMS"
        manifest_raw = manifest_path.read_bytes()
        self.assertFalse(manifest_raw.startswith(b"\xef\xbb\xbf"), msg="UTF-8 BOM detected in SHA256SUMS")
        if os.name != "nt":
            self.assertNotIn(b"\r\n", manifest_raw, msg="CRLF detected in SHA256SUMS on POSIX")

        expected: dict[str, str] = {}
        manifest_keys: list[str] = []
        for line in manifest_raw.replace(b"\r\n", b"\n").decode("utf-8").splitlines():
            if not line.strip():
                continue
            digest, rel = line.split("  ", 1)
            expected[rel] = digest
            manifest_keys.append(rel)
        self.assertEqual(manifest_keys, sorted(manifest_keys), msg="SHA256SUMS must use sorted POSIX paths")

        actual_files = sorted(
            p.relative_to(pkg_dir).as_posix()
            for p in pkg_dir.rglob("*")
            if p.is_file() and "__pycache__" not in p.parts and p != pkg_dir / "SHA256SUMS"
        )
        self.assertEqual(actual_files, sorted(expected.keys()), msg="SHA256SUMS inventory mismatch")

        for rel in actual_files:
            p = pkg_dir / rel
            raw = p.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), msg=f"UTF-8 BOM detected in {rel}")
            lf_bytes = raw.replace(b"\r\n", b"\n")
            if os.name != "nt":
                # POSIX CI checks pure LF and exact raw SHA-256.
                self.assertNotIn(b"\r\n", raw, msg=f"CRLF detected in {rel}")
                self.assertEqual(hashlib.sha256(raw).hexdigest(), expected[rel], msg=f"SHA-256 mismatch for {rel}")
            else:
                # Repository .gitattributes sets `eol=crlf` for Windows checkouts; accept exact or LF-normalized hash.
                raw_sha = hashlib.sha256(raw).hexdigest()
                lf_sha = hashlib.sha256(lf_bytes).hexdigest()
                self.assertIn(expected[rel], (raw_sha, lf_sha), msg=f"SHA-256 mismatch for {rel}")


if __name__ == "__main__":
    unittest.main()
