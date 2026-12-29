"""Black-box acceptance & regression test suite for M01 v2.0 (Tracks 1-6).

Verifies mathematical invariants, edge cases, soundness, duality, anytime Type-I
control, Farkas/CRI localization, static Lean CI hygiene, and strict <200 MB
process RSS budget without touching product code or invoking local Lean/LLM CLIs.
"""
from __future__ import annotations

import math
import re
import sys
import unittest
from pathlib import Path
from typing import Callable

import numpy as np

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from m01_v2.common import (
    EvidenceTier,
    audit_lean_static,
    check_memory_budget,
    get_process_rss_mb,
    orthonormal_nullspace_basis,
    whiten_conic_problem,
)
from m01_v2.track1_conic_saddle import (
    analyze_conic_saddle_gap,
    build_rand_gain_kink_witness,
    build_t9_kink_fixture,
    solve_conic_anisotropic_v2,
    solve_randomized_conic_minimax,
)
from m01_v2.track2_matrix_pep import (
    compare_matrix_vs_scalar_pep,
    solve_joint_matrix_pep,
    solve_scalar_outer_pep_envelope,
)
from m01_v2.track3_anytime_socp import (
    anytime_paired_socp_eprocess,
    compute_rademacher_dudley_uniform_socp,
    load_s17_paired_stats,
    run_s17_and_mc_stopping_benchmark,
)
from m01_v2.track4_trajectory_lora import (
    analyze_bilinear_lora_radius,
    analyze_multistep_safe_trajectory,
    run_lora_regime_dichotomy,
    run_track4_trajectory_fixtures,
)
from m01_v2.track6_sparse_farkas import (
    certify_farkas_forbidden_group,
    compute_subset_impossibility_bound,
    evaluate_cri_certificate,
    run_track6_localization_fixtures,
    solve_group_sparse_safe_socp,
)


def _independent_jacobian_fd(
    fn: Callable[[np.ndarray], np.ndarray],
    u: np.ndarray,
    eps: float = 1e-4,
) -> np.ndarray:
    """Central finite-difference Jacobian independent of analytical derivatives."""
    u = np.asarray(u, dtype=float)
    f0 = np.asarray(fn(u), dtype=float)
    m = f0.shape[0]
    p = u.shape[0]
    J = np.zeros((m, p), dtype=float)
    for k in range(p):
        step = np.zeros(p, dtype=float)
        step[k] = eps
        J[:, k] = (np.asarray(fn(u + step), dtype=float) - np.asarray(fn(u - step), dtype=float)) / (2.0 * eps)
    return J


def _dist_to_cone_orig(
    y: np.ndarray,
    b_obj: np.ndarray,
    tau_reg: np.ndarray,
    D_t: np.ndarray,
    D_p: np.ndarray,
) -> float:
    """Independent whitened Euclidean distance to T_K from original-scale vector y."""
    m_obj = len(b_obj)
    parts = []
    if m_obj > 0:
        parts.append((y[:m_obj] - b_obj) / D_t)
    if len(tau_reg) > 0:
        parts.append(np.maximum(0.0, (-tau_reg - y[m_obj:]) / D_p))
    return float(np.linalg.norm(np.concatenate(parts))) if parts else 0.0


class TestTrack1ConicSaddle(unittest.TestCase):
    """Track 1: Conic saddle-point gap bounds & randomized zero-gap theorem."""

    def tearDown(self) -> None:
        check_memory_budget(200.0)

    def test_t9_kink_witness_and_closed_form_chain(self) -> None:
        fix = build_t9_kink_fixture()
        anchors = fix["v1_anchors"]

        sol = solve_conic_anisotropic_v2(
            J=fix["J"],
            b_obj=fix["b_obj"],
            W=fix["W"],
            D_t=fix["D_t"],
            D_p=fix["D_p"],
            tau_reg=fix["tau_reg"],
            R_ball=fix["R_ball"],
            eta_jac=fix["eta_jac"],
            L_lip=fix["L_lip"],
        )
        gap_info = analyze_conic_saddle_gap(
            J=fix["J"],
            b_obj=fix["b_obj"],
            W=fix["W"],
            D_t=fix["D_t"],
            D_p=fix["D_p"],
            tau_reg=fix["tau_reg"],
            R_ball=fix["R_ball"],
            eta_jac=fix["eta_jac"],
            L_lip=fix["L_lip"],
        )
        rand_info = solve_randomized_conic_minimax(
            J=fix["J"],
            b_obj=fix["b_obj"],
            W=fix["W"],
            D_t=fix["D_t"],
            D_p=fix["D_p"],
            tau_reg=fix["tau_reg"],
            R_ball=fix["R_ball"],
            eta_jac=fix["eta_jac"],
            L_lip=fix["L_lip"],
        )

        # Match v1.0 anchors closely
        self.assertAlmostEqual(sol["v_star_low"], anchors["v_star_low"], delta=2e-6)
        self.assertAlmostEqual(sol["v_star_up"], anchors["v_star_up"], delta=2e-6)
        self.assertAlmostEqual(sol["v_plus"], anchors["v_plus"], delta=2e-6)
        self.assertAlmostEqual(sol["r_star"], anchors["r_star"], delta=2e-5)
        self.assertAlmostEqual(gap_info["r_star"], anchors["r_star"], delta=2e-5)
        self.assertAlmostEqual(sol["d_K_at_r_star"], anchors["d_K_at_r_star"], delta=2.5e-5)
        self.assertAlmostEqual(gap_info["d_K_at_r_star"], anchors["d_K_at_r_star"], delta=2.5e-5)
        self.assertAlmostEqual(
            gap_info["exact_kink_gap"],
            anchors["interior_cone_kink_gap"],
            delta=2e-6,
        )

        # Sandwich ordering & monotone closed-form gap chain
        self.assertLessEqual(gap_info["v_minus"], gap_info["v_star_low"] + 1e-12)
        self.assertLessEqual(gap_info["v_star_low"], gap_info["v_star_up"] + 1e-12)
        self.assertLessEqual(gap_info["v_star_up"], gap_info["v_plus"] + 1e-12)

        self.assertGreater(gap_info["exact_kink_gap"], 0.0)
        self.assertLessEqual(gap_info["exact_kink_gap"], gap_info["sharp_slope_gap_bound"] + 1e-12)
        self.assertLessEqual(
            gap_info["sharp_slope_gap_bound"],
            gap_info["closed_form_aperture_bound"] + 1e-12,
        )
        self.assertLessEqual(
            gap_info["closed_form_aperture_bound"],
            gap_info["closed_form_angle_bound"] + 1e-12,
        )

        self.assertEqual(gap_info["regime"], "INTERIOR_KINK_GAP")
        self.assertGreaterEqual(len({tuple(f) for f in gap_info["active_cone_faces"]}), 2)
        self.assertLess(gap_info["s_min_active"], gap_info["g_prime_at_r_star"])
        self.assertLess(gap_info["g_prime_at_r_star"], gap_info["s_max_active"])

        # Randomized minimax eliminates the kink gap completely
        self.assertLess(abs(rand_info["v_star_rand"] - gap_info["v_star_low"]), 1e-8)
        self.assertEqual(gap_info["evidence_tier"], EvidenceTier.PROVED_EXACT.value)
        self.assertEqual(rand_info["evidence_tier"], EvidenceTier.PROVED_EXACT.value)

    def test_zero_gap_regimes_and_anisotropic_whitening(self) -> None:
        # Table-driven zero-gap edge cases per Theorem 1A(1)
        cases = [
            # L_lip = 0.0 (affine uncertainty only)
            dict(
                name="zero_L_lip",
                J=np.array([[1.2, -0.4], [0.3, 0.8], [-0.5, 0.7]]),
                b_obj=np.array([1.0, -0.5]),
                W=np.eye(2),
                D_t=np.ones(2),
                D_p=np.array([1.0]),
                tau_reg=0.1,
                R_ball=1.5,
                eta_jac=0.15,
                L_lip=0.0,
            ),
            # Boundary r* = 0 (huge eta_jac makes g'(0) > s_max)
            dict(
                name="boundary_r0",
                J=np.array([[0.5, 0.1], [0.2, -0.3]]),
                b_obj=np.array([0.8]),
                W=np.eye(2),
                D_t=np.array([1.0]),
                D_p=np.array([1.0]),
                tau_reg=0.1,
                R_ball=1.0,
                eta_jac=3.0,
                L_lip=1.0,
            ),
            # Boundary r* = R_ball (small R_ball with strong slope)
            dict(
                name="boundary_R_ball",
                J=np.array([[2.0, 0.0], [0.0, 1.5]]),
                b_obj=np.array([1.5]),
                W=np.eye(2),
                D_t=np.array([1.0]),
                D_p=np.array([1.0]),
                tau_reg=0.05,
                R_ball=0.1,
                eta_jac=0.05,
                L_lip=0.5,
            ),
            # Pure inequality mode m_obj = 0
            dict(
                name="pure_ineq_mobj0",
                J=np.array([[1.0, -0.5], [0.4, 0.9]]),
                b_obj=np.zeros(0),
                W=np.eye(2),
                D_t=np.zeros(0),
                D_p=np.array([1.0, 1.0]),
                tau_reg=0.2,
                R_ball=1.0,
                eta_jac=0.1,
                L_lip=0.8,
            ),
            # Anisotropic W != I, D_t != I, D_p != I
            dict(
                name="anisotropic_WD",
                J=np.array([[1.4, -0.6], [0.5, 1.1], [0.2, -0.8]]),
                b_obj=np.array([0.9, -0.4]),
                W=np.array([[2.0, 0.4], [0.4, 1.5]]),
                D_t=np.array([0.8, 1.3]),
                D_p=np.array([0.6]),
                tau_reg=0.15,
                R_ball=1.2,
                eta_jac=0.1,
                L_lip=0.9,
            ),
        ]

        for case in cases:
            with self.subTest(case=case["name"]):
                res = analyze_conic_saddle_gap(
                    J=case["J"],
                    b_obj=case["b_obj"],
                    W=case["W"],
                    D_t=case["D_t"],
                    D_p=case["D_p"],
                    tau_reg=case["tau_reg"],
                    R_ball=case["R_ball"],
                    eta_jac=case["eta_jac"],
                    L_lip=case["L_lip"],
                )
                self.assertLessEqual(res["v_minus"], res["v_star_low"] + 1e-10)
                self.assertLessEqual(res["v_star_low"], res["v_star_up"] + 1e-10)
                self.assertLessEqual(res["v_star_up"], res["v_plus"] + 1e-10)

                if case["name"] in ("zero_L_lip", "boundary_r0", "boundary_R_ball", "pure_ineq_mobj0"):
                    self.assertLess(res["exact_kink_gap"], 1e-8)
                if case["name"] == "zero_L_lip":
                    self.assertEqual(res["sharp_slope_gap_bound"], 0.0)
                    self.assertEqual(res["closed_form_aperture_bound"], 0.0)
                    self.assertEqual(res["closed_form_angle_bound"], 0.0)
                if case["name"] == "boundary_r0":
                    self.assertAlmostEqual(res["r_star"], 0.0, delta=1e-8)
                if case["name"] == "boundary_R_ball":
                    self.assertAlmostEqual(res["r_star"], case["R_ball"], delta=1e-8)
                if case["name"] == "pure_ineq_mobj0":
                    self.assertEqual(res["v_star_up"], 0.0)
                    self.assertEqual(res["v_plus"], 0.0)
                if case["name"] == "anisotropic_WD":
                    # Explicit whitening invariance check: solving in whitened coords must match identically
                    wh = whiten_conic_problem(
                        case["J"],
                        case["b_obj"],
                        case["W"],
                        case["D_t"],
                        case["D_p"],
                        case["tau_reg"],
                    )
                    m_obj = wh["m_obj"]
                    m_prot = wh["m_prot"]
                    p_dim = wh["p_dim"]
                    res_wh = analyze_conic_saddle_gap(
                        J=wh["J_tilde"],
                        b_obj=wh["b_eff"][:m_obj],
                        W=np.eye(p_dim),
                        D_t=np.ones(m_obj),
                        D_p=np.ones(m_prot),
                        tau_reg=-wh["b_eff"][m_obj:],
                        R_ball=case["R_ball"],
                        eta_jac=case["eta_jac"],
                        L_lip=case["L_lip"],
                    )
                    self.assertAlmostEqual(res["v_star_low"], res_wh["v_star_low"], delta=1e-8)
                    self.assertAlmostEqual(res["v_star_up"], res_wh["v_star_up"], delta=1e-8)
                    self.assertAlmostEqual(res["v_plus"], res_wh["v_plus"], delta=1e-8)

    def test_rand_gain_kink_witness_independent_fd_and_caratheodory(self) -> None:
        wit = build_rand_gain_kink_witness()
        F_kink = wit["F_kink"]
        L_lip = float(wit["L_lip"])
        eta_jac = float(wit["eta_jac"])
        R_ball = float(wit["R_ball"])
        W = np.asarray(wit["W"], dtype=float)
        J_nom = np.asarray(wit["J"], dtype=float)

        # Independent finite-difference Jacobian check over a dense grid inside B_R
        p_dim = J_nom.shape[1]
        self.assertEqual(p_dim, 1)
        u_grid = np.linspace(-R_ball, R_ball, 201)[:, None]
        fd_jacs = np.array([_independent_jacobian_fd(F_kink, u) for u in u_grid])

        j0_fd = _independent_jacobian_fd(F_kink, np.zeros(1))
        self.assertLessEqual(float(np.linalg.norm(j0_fd - J_nom, ord=2)), eta_jac + 1e-9)

        max_fd_lip = 0.0
        for i in range(len(u_grid)):
            for j in range(i + 1, len(u_grid)):
                du = float(np.linalg.norm(u_grid[i] - u_grid[j]))
                dj = float(np.linalg.norm(fd_jacs[i] - fd_jacs[j], ord=2))
                max_fd_lip = max(max_fd_lip, dj / du)
        self.assertLessEqual(max_fd_lip, L_lip + 1e-8)

        res = solve_randomized_conic_minimax(
            J=wit["J"],
            b_obj=wit["b_obj"],
            W=wit["W"],
            D_t=wit["D_t"],
            D_p=wit["D_p"],
            tau_reg=wit["tau_reg"],
            R_ball=R_ball,
            eta_jac=eta_jac,
            L_lip=L_lip,
            F_eval=F_kink,
        )

        m_total = J_nom.shape[0]
        self.assertLess(abs(res["v_star_rand"] - res["v_star_low"]), 1e-8)
        self.assertLessEqual(res["rand_loss"], res["v_star_low"] + 1e-8)
        self.assertLess(res["rand_loss"], res["det_loss"])
        self.assertGreater(res["strict_gain"], 0.1)
        self.assertGreaterEqual(res["support_count"], 1)
        self.assertLessEqual(res["support_count"], m_total + 1)

        # Independently verify weights, ball feasibility, and exact mixture distance
        weights = np.asarray(res["weights"], dtype=float)
        pts = np.asarray(res["support_points"], dtype=float)
        self.assertEqual(len(weights), res["support_count"])
        self.assertEqual(pts.shape[0], res["support_count"])
        self.assertTrue(np.all(weights >= -1e-12))
        self.assertAlmostEqual(float(np.sum(weights)), 1.0, delta=1e-9)

        y_mix = np.zeros(m_total, dtype=float)
        for w_k, u_k in zip(weights, pts):
            w_norm_u = math.sqrt(float(u_k @ W @ u_k))
            self.assertLessEqual(w_norm_u, R_ball + 1e-8)
            y_mix += w_k * np.asarray(F_kink(u_k), dtype=float)
        recomputed_loss = _dist_to_cone_orig(
            y_mix,
            np.asarray(wit["b_obj"], dtype=float),
            np.atleast_1d(wit["tau_reg"]),
            np.asarray(wit["D_t"], dtype=float),
            np.asarray(wit["D_p"], dtype=float),
        )
        self.assertAlmostEqual(recomputed_loss, res["rand_loss"], delta=1e-7)


class TestTrack2MatrixPEP(unittest.TestCase):
    """Track 2: Joint Matrix-PEP soundness, gap reduction, tightness & counterexample."""

    def tearDown(self) -> None:
        check_memory_budget(200.0)

    def test_independent_smooth_c11_soundness_probe(self) -> None:
        rng = np.random.default_rng(4242)
        u_obs = np.array([[-0.6, -0.3], [0.65, -0.25], [0.05, 0.7]], dtype=float)
        u_query = np.array([0.1, 0.15], dtype=float)
        L_lip = 1.8

        # Underlying true C^{1,1} quadratic + sine map
        W0 = np.array([[0.4, -0.25], [0.3, 0.5], [-0.2, 0.35]], dtype=float)
        Q_sym = np.array([[0.5, 0.1], [0.1, -0.4]], dtype=float)
        q_dir = np.array([0.35, -0.2, 0.25], dtype=float)
        freq = np.array([1.0, -0.8], dtype=float)
        c_sin = np.array([0.12, -0.1, 0.08], dtype=float)

        def f_base(u: np.ndarray) -> np.ndarray:
            return (
                W0 @ u
                + 0.5 * float(u @ Q_sym @ u) * q_dir
                + c_sin * math.sin(float(freq @ u) + 0.2)
            )

        def j_base(u: np.ndarray) -> np.ndarray:
            return (
                W0
                + np.outer(q_dir, Q_sym @ u)
                + math.cos(float(freq @ u) + 0.2) * np.outer(c_sin, freq)
            )

        F_hat = np.vstack([f_base(u_obs[i]) for i in range(3)])
        J_hat = np.stack([j_base(u_obs[i]) for i in range(3)], axis=0)
        eps_obs = np.full(3, 0.10, dtype=float)
        eta_obs = np.full(3, 0.18, dtype=float)
        b_tgt = f_base(u_query)

        # Solve directional support bounds and worst L2 bound
        dirs = [np.array([1.0, 0.0, 0.0]), np.array([0.0, 1.0, 0.0]), np.array([1.0, -1.0, 1.0]) / math.sqrt(3.0)]
        bounds_dir = []
        for z in dirs:
            r_hi = solve_joint_matrix_pep(
                u_obs, F_hat, eps_obs, J_hat, eta_obs, L_lip, u_query, direction=z, mode="support_max"
            )
            r_lo = solve_joint_matrix_pep(
                u_obs, F_hat, eps_obs, J_hat, eta_obs, L_lip, u_query, direction=z, mode="support_min"
            )
            self.assertLess(r_hi["max_lmi_violation"], 1e-7)
            self.assertLess(r_lo["max_lmi_violation"], 1e-7)
            self.assertGreaterEqual(r_hi["duality_gap"], -1e-9)
            self.assertGreaterEqual(r_lo["duality_gap"], -1e-9)
            bounds_dir.append((z, float(r_lo["dual_cert_bound"]), float(r_hi["dual_cert_bound"])))

        res_l2 = solve_joint_matrix_pep(
            u_obs, F_hat, eps_obs, J_hat, eta_obs, L_lip, u_query, b_tgt=b_tgt, mode="worst_l2_err"
        )
        self.assertLess(res_l2["max_lmi_violation"], 1e-7)
        self.assertEqual(res_l2["evidence_tier"], EvidenceTier.CERTIFIED_OUTER.value)

        # Sample fresh perturbed C^{1,1}(L_lip) maps (quadratic + sine) and verify soundness
        probe_pts = np.vstack([u_obs, u_query[None, :], 0.5 * (u_obs + u_query[None, :])])
        checked = 0
        for _ in range(40):
            df = rng.normal(size=3)
            df = df / max(1e-8, float(np.linalg.norm(df))) * rng.uniform(0.0, 0.4 * eps_obs[0])
            dW = rng.normal(size=(3, 2))
            dW = dW / max(1e-8, float(np.linalg.norm(dW, ord=2))) * rng.uniform(0.0, 0.35 * eta_obs[0])
            w_p = rng.normal(size=2)
            w_p = w_p / max(1e-8, float(np.linalg.norm(w_p))) * 1.1
            c_p = rng.normal(size=3)
            c_p = c_p / max(1e-8, float(np.linalg.norm(c_p))) * 0.03
            ph = float(rng.uniform(0.0, 2.0 * math.pi))

            def f_probe(u: np.ndarray, df=df, dW=dW, w_p=w_p, c_p=c_p, ph=ph) -> np.ndarray:
                return f_base(u) + df + dW @ u + c_p * math.sin(float(w_p @ u) + ph)

            def j_probe(u: np.ndarray, dW=dW, w_p=w_p, c_p=c_p, ph=ph) -> np.ndarray:
                return j_base(u) + dW + math.cos(float(w_p @ u) + ph) * np.outer(c_p, w_p)

            # Independent Lipschitz & anchor verification
            jacs = [j_probe(pt) for pt in probe_pts]
            max_lip = 0.0
            for i in range(len(probe_pts)):
                for j in range(i + 1, len(probe_pts)):
                    du = float(np.linalg.norm(probe_pts[i] - probe_pts[j]))
                    if du > 1e-12:
                        max_lip = max(max_lip, float(np.linalg.norm(jacs[i] - jacs[j], ord=2)) / du)
            if max_lip > L_lip - 1e-6:
                continue
            if any(
                float(np.linalg.norm(f_probe(u_obs[i]) - F_hat[i])) > eps_obs[i] - 1e-9
                or float(np.linalg.norm(j_probe(u_obs[i]) - J_hat[i], ord=2)) > eta_obs[i] - 1e-9
                for i in range(3)
            ):
                continue

            fq = f_probe(u_query)
            for z, lo_b, hi_b in bounds_dir:
                val = float(z @ fq)
                self.assertGreaterEqual(val, lo_b - 1e-7)
                self.assertLessEqual(val, hi_b + 1e-7)
            self.assertLessEqual(float(np.linalg.norm(fq - b_tgt)), res_l2["dual_cert_bound"] + 1e-7)
            checked += 1

        self.assertGreaterEqual(checked, 10)

    def test_strict_gap_reduction_m2_3_4_and_exactness_vs_counterexample(self) -> None:
        bench = compare_matrix_vs_scalar_pep(dims=(2, 3, 4), N=3, seed=20261229)
        for m in (2, 3, 4):
            entry = bench["per_dim"][f"m_{m}"]
            self.assertLess(entry["matrix_pep_bound"], entry["scalar_outer_bound"])
            self.assertGreater(entry["gap_reduction_pct"], 0.0)
            self.assertLess(entry["max_lmi_violation"], 1e-7)
            self.assertGreaterEqual(entry["duality_gap"], 0.0)
            self.assertTrue(entry["soundness_verified"])
            self.assertEqual(entry["evidence_tier"], EvidenceTier.CERTIFIED_OUTER.value)

        # Exact tightness (< 1e-6) on m=1, p_dim=1 and M=2
        self.assertLess(bench["tightness_m1_or_M2_gap"], 1e-6)
        td = bench["tightness_details"]
        self.assertEqual(td["m1_p1_N3_tier"], EvidenceTier.PROVED_EXACT.value)
        self.assertEqual(td["M2_m1_p2_tier"], EvidenceTier.PROVED_EXACT.value)
        self.assertEqual(td["M2_rank1_m2_p2_tier"], EvidenceTier.PROVED_EXACT.value)

        # Independent p_dim=1, m=2, M=2 counterexample check (Slater-degenerate boundary)
        cex = bench["p1_m2_counterexample"]
        self.assertTrue(cex["pairwise_lmi_feasible_yet_c11_impossible"])
        self.assertGreaterEqual(cex["kirszbraun_min_eig"], -1e-12)
        self.assertGreaterEqual(cex["slemma_lmi_min_eig"], -1e-6)
        self.assertLessEqual(cex["max_slemma_lhs"], cex["delta_rhs"] + 1e-12)
        self.assertEqual(cex["evidence_tier"], EvidenceTier.CERTIFIED_OUTER.value)

        # Directly invoke solve_joint_matrix_pep on the SPEC §2.2 p_dim=1, m=2 counterexample
        res_cex = solve_joint_matrix_pep(
            u_obs=np.array([[0.0], [1.0]]),
            F_hat=np.array([[0.0, 0.0], [0.25, 0.3]]),
            eps_obs=np.array([0.0, 0.0]),
            J_hat=np.array([[[0.0], [0.0]], [[0.0], [0.6]]]),
            eta_obs=np.array([0.0, 0.0]),
            L_lip=1.0,
            u_query=np.array([0.5]),
            direction=np.array([0.0, 1.0]),
            mode="support_max",
        )
        self.assertEqual(res_cex["evidence_tier"], EvidenceTier.CERTIFIED_OUTER.value)


class TestTrack3AnytimeSOCP(unittest.TestCase):
    """Track 3: Localized Bousquet uniform SOCP & anytime paired-SOCP E-process."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.stats = load_s17_paired_stats()

    def tearDown(self) -> None:
        check_memory_budget(200.0)

    def test_matched_confidence_uniform_bounds_s17(self) -> None:
        self.assertTrue(self.stats["integrity_verified"])
        self.assertEqual(self.stats["N"], 2**24)
        self.assertEqual(self.stats["K"], 4)
        self.assertEqual(self.stats["B"], 16)
        self.assertEqual(self.stats["m"], 3)

        b_tgt = np.array([0.01, 0.01, 0.0], dtype=float)
        res_t17 = compute_rademacher_dudley_uniform_socp(self.stats, b_tgt, alpha_conf=0.05, t_conf=17.0)
        res_a05 = compute_rademacher_dudley_uniform_socp(self.stats, b_tgt, alpha_conf=0.05, t_conf=None)

        for label, res in (("t_conf=17.0", res_t17), ("alpha_conf=0.05", res_a05)):
            with self.subTest(conf=label):
                self.assertLess(res["v_plus_rademacher_dudley_binned16"], res["v_plus_covering_net_naive"])
                self.assertTrue(res["uniform_beats_naive_net"])
                self.assertTrue(res["split_beats_box"])
                self.assertLess(res["v_plus_socp_split_875"], res["v_plus_box"])
                self.assertEqual(res["S_peel"], 98)
                self.assertEqual(res["evidence_tier"], EvidenceTier.PROVED_EXACT.value)
                for d_eff in res["d_eff_rd_per_channel"]:
                    self.assertGreater(d_eff, 0.0)
                    self.assertLessEqual(d_eff, self.stats["K"] * self.stats["B"] + 1e-9)

        self.assertAlmostEqual(res_t17["t_conf_used"], 17.0, delta=1e-12)
        self.assertAlmostEqual(res_a05["alpha_conf_used"], 0.05, delta=1e-12)

    def test_cross_batch_predictability_invariance_and_peeking_null(self) -> None:
        # Adversarial intra-batch spike in batch 1:
        # Since lambda_k^{(0)} = 0 strictly before batch 1 ends, log E_t MUST remain 0
        # throughout batch 1 regardless of how favorable batch 1 samples are.
        batch_calls = 0

        def adversarial_batch1_gen(nb: int) -> np.ndarray:
            nonlocal batch_calls
            batch_calls += 1
            if batch_calls == 1:
                # Maximum possible favorable spike in batch 1
                return np.ones((nb, 1, 1), dtype=float)
            # Subsequent batches follow strict unsafe null (mean -0.5 < 0)
            return np.full((nb, 1, 1), -0.5, dtype=float)

        res_adv = anytime_paired_socp_eprocess(
            sample_generator=adversarial_batch1_gen,
            b_tgt=np.array([0.0]),
            tol=0.0,
            p_mix=np.array([1.0]),
            alpha=0.05,
            max_samples=512,
            batch_size=256,
            method="betting_kelly",
            side="lower",
        )
        self.assertTrue(res_adv["strictly_lagged_predictability"])
        self.assertFalse(res_adv["stopped"])
        self.assertEqual(res_adv["verdict"], "INCONCLUSIVE")
        self.assertEqual(res_adv["batches_processed"], 2)

        # Direct continuous-peeking null simulation across multiple trials calling the public API
        rng = np.random.default_rng(7788)
        n_null_trials = 60
        false_certs = 0
        for _ in range(n_null_trials):
            def null_gen(nb: int, r=rng) -> np.ndarray:
                # Mean 0 on boundary of null H0: E[Y] = 0 <= 0
                vals = r.choice(np.array([-1.0, 1.0]), size=(nb, 1, 1))
                return vals

            out = anytime_paired_socp_eprocess(
                sample_generator=null_gen,
                b_tgt=np.array([0.0]),
                tol=0.0,
                p_mix=np.array([1.0]),
                alpha=0.05,
                max_samples=4096,
                batch_size=256,
                method="betting_kelly",
                side="lower",
            )
            if out["stopped"]:
                false_certs += 1
        self.assertLessEqual(false_certs / n_null_trials, 0.05 + 1e-12)

    def test_result10_and_s17_paired_replay_stopping(self) -> None:
        bench = run_s17_and_mc_stopping_benchmark(
            self.stats,
            alpha=0.05,
            n_mc_trials=60,
            seed=20261229,
            max_samples=300000,
        )
        r10 = bench["result_10_mc"]
        self.assertLess(r10["feasible_P_kelly_mean_stopping_time"], 121258.0)
        self.assertTrue(r10["feasible_P_beats_fixed_N"])
        self.assertLessEqual(r10["null_Q_prime_type1_false_cert_rate"], 0.05)
        self.assertTrue(r10["null_Q_prime_type1_controlled"])
        self.assertLessEqual(r10["null_Q_prime_eb_false_cert_rate"], 0.05)

        replay = bench["s17_multinomial_replay"]
        n910 = replay["N_9_10_baseline"]
        self.assertEqual(n910, 2**24)
        for key in ("delta_4_fixed", "delta_4_16_fixed", "delta_4_16_adaptive"):
            run = replay[key]
            self.assertTrue(run["stopped"])
            self.assertEqual(run["verdict"], "CERTIFY_SAFE")
            self.assertLess(run["stopping_time"], n910 // 100)
            self.assertTrue(run["strictly_lagged_predictability"])


class TestTrack4TrajectoryAndLoRA(unittest.TestCase):
    """Track 4: Multi-step trajectory consolidation & bilinear LoRA dichotomy."""

    def tearDown(self) -> None:
        check_memory_budget(200.0)

    def test_nl_zero_drift_and_consolidation_triggers(self) -> None:
        # Non-zero J_NL constraining coordinate 0 and 1 (couples two directions)
        J_NL = np.array([[1.0, 0.5, 0.0, 0.0], [0.0, 0.0, 1.0, 0.0]], dtype=float)
        J_prot_0 = np.array([[0.0, 0.0, 0.0, 1.0]], dtype=float)

        # Case 1: Budget-limited consolidation trigger at T_max_budget + 1
        # J_obj has non-zero components along J_NL rows AND orthogonal norm gamma_0 on ker(J_NL)
        Z_NL = orthonormal_nullspace_basis(J_NL, 4)
        J_obj_row = np.array([[0.4, 1.0, 0.3, 0.0]], dtype=float)
        gamma_0_b = float(np.linalg.svd(J_obj_row @ Z_NL, compute_uv=False)[-1])
        J_obj_budget = [J_obj_row.copy() for _ in range(8)]
        res_b = analyze_multistep_safe_trajectory(
            J_obj_seq=J_obj_budget,
            J_prot_0=J_prot_0,
            J_NL_basis=J_NL,
            tau_cum=0.10,
            R_tot=3.0,
            eta_0=0.05,
            L_lip=0.2,
            delta_req=0.16,
            gamma_0=gamma_0_b,
        )
        self.assertEqual(res_b["nl_zero_drift_norm"], 0.0)
        self.assertLess(res_b["nl_orthogonality_residual"], 1e-11)
        self.assertEqual(res_b["T_max_consolidation"], min(res_b["T_max_budget"], res_b["T_max_ctrl"]))
        self.assertEqual(res_b["T_max_consolidation"], res_b["T_max_budget"])
        self.assertEqual(res_b["consolidation_triggered_at_step"], res_b["T_max_consolidation"] + 1)
        self.assertFalse(res_b["cone_intersection_nonempty_by_step"][res_b["T_max_consolidation"]])
        self.assertEqual(res_b["evidence_tier"], EvidenceTier.PROVED_EXACT.value)

        # Case 2: Controllability-limited consolidation trigger at T_max_ctrl + 1
        J_obj_ctrl = [np.array([[0.0, 0.5, 0.0, 0.0]], dtype=float) for _ in range(8)]
        res_c = analyze_multistep_safe_trajectory(
            J_obj_seq=J_obj_ctrl,
            J_prot_0=J_prot_0,
            J_NL_basis=J_NL,
            tau_cum=5.0,
            R_tot=5.0,
            eta_0=0.1,
            L_lip=0.55,
            delta_req=0.1,
            gamma_0=0.5,
        )
        self.assertEqual(res_c["nl_zero_drift_norm"], 0.0)
        self.assertEqual(res_c["T_max_consolidation"], min(res_c["T_max_budget"], res_c["T_max_ctrl"]))
        self.assertEqual(res_c["T_max_consolidation"], res_c["T_max_ctrl"])
        self.assertEqual(res_c["consolidation_triggered_at_step"], res_c["T_max_consolidation"] + 1)

        # Also validate canonical Track 4 fixture runner
        fixtures = run_track4_trajectory_fixtures()
        self.assertEqual(fixtures["trajectory_budget_limited"]["nl_zero_drift_norm"], 0.0)
        self.assertEqual(fixtures["trajectory_ctrl_collapse"]["nl_zero_drift_norm"], 0.0)
        self.assertEqual(fixtures["trajectory_farkas_evolving"]["nl_zero_drift_norm"], 0.0)
        self.assertTrue(
            fixtures["trajectory_farkas_evolving"]["farkas_dual_check"]["by_step"][2]["farkas_exclusion_certified"]
        )

    def test_bilinear_lora_hessian_identity_and_dichotomy(self) -> None:
        rng = np.random.default_rng(13579)
        for _ in range(25):
            dA = rng.normal(size=(4, 6))
            dB = rng.normal(size=(5, 4))
            nA = float(np.linalg.norm(dA, ord="fro"))
            nB = float(np.linalg.norm(dB, ord="fro"))
            hess_norm = 2.0 * float(np.linalg.norm(dB @ dA, ord="fro"))
            self.assertLessEqual(hess_norm, 2.0 * nB * nA + 1e-12)
            self.assertLessEqual(2.0 * nB * nA, nA**2 + nB**2 + 1e-12)

        # Exact equality when rank-1 aligned and ||dA||_F = ||dB||_F
        u = np.array([[0.6], [0.8], [0.0]])
        q = np.array([[1.0 / math.sqrt(2.0)], [1.0 / math.sqrt(2.0)]])
        v = np.array([[0.0, 0.6, 0.0, 0.8]])
        dB_eq = 1.5 * (u @ q.T)
        dA_eq = 1.5 * (q @ v)
        lhs_eq = 2.0 * float(np.linalg.norm(dB_eq @ dA_eq, ord="fro"))
        rhs_eq = float(np.linalg.norm(dA_eq, ord="fro") ** 2 + np.linalg.norm(dB_eq, ord="fro") ** 2)
        self.assertAlmostEqual(lhs_eq, rhs_eq, delta=1e-12)

        dich = run_lora_regime_dichotomy()
        self.assertTrue(dich["both_regimes_verified"])

        # Regime 1: ALTERNATING > JOINT
        r_alt = dich["alternating_wins_regime"]
        self.assertEqual(r_alt["winner"], "ALTERNATING")
        self.assertGreater(max(r_alt["r_safe_alt_A"], r_alt["r_safe_alt_B"]), r_alt["r_safe_joint"])
        self.assertGreater(r_alt["strict_radius_gain"], 0.0)

        # Regime 2: JOINT > ALTERNATING (complementary subspaces)
        r_joint = dich["joint_wins_regime"]
        self.assertEqual(r_joint["winner"], "JOINT")
        self.assertGreater(r_joint["r_safe_joint"], max(r_joint["r_safe_alt_A"], r_joint["r_safe_alt_B"]))
        self.assertGreater(r_joint["strict_radius_gain"], 0.0)

        # Zero-init LoRA (B0 = 0): gamma_alt_A = 0, alternating B handles column 0 cleanly
        r_zero = dich["zero_init_regime"]
        self.assertEqual(r_zero["gamma_alt_A"], 0.0)
        self.assertEqual(r_zero["r_safe_alt_A"], 0.0)

        # Pure zero-init rank-deficient joint regime where BOTH single sides fail alone
        B0_z = np.zeros((2, 1), dtype=float)
        A0_z = np.zeros((1, 2), dtype=float)
        # Note: at A0=0, B0=0, L0=0 so J_joint=0; instead test tiny rank-1 off-diagonal vs strong joint
        res_b0_partial = analyze_bilinear_lora_radius(
            A0=np.array([[1.0, 0.0]]),
            B0=np.zeros((2, 1)),
            dPsi_W0=np.array([[1.0, 0.0, 0.0, 0.0], [0.0, 0.0, 1.0, 0.0]]),
            eta_W=0.0,
            L_W=0.0,
            b_tgt=np.array([0.1, 0.1]),
            tau_tol=0.2,
            R_ball=0.5,
        )
        self.assertEqual(res_b0_partial["bilinear_hessian_spectral_bound"], 1.0)
        self.assertEqual(res_b0_partial["evidence_tier"], EvidenceTier.PROVED_EXACT.value)


class TestTrack6SparseFarkas(unittest.TestCase):
    """Track 6: Rational Farkas exclusion, subset necessity cap & CRI/superposition."""

    def tearDown(self) -> None:
        check_memory_budget(200.0)

    def test_rational_farkas_and_independent_primal_infeasibility(self) -> None:
        groups = [[0, 1], [2, 3], [4, 5]]
        g_target = np.array([2.0, 5.0, 1.0, -1.0, 4.0, 0.0], dtype=float)
        J_keep = np.array(
            [
                [-1.0, 0.0, -1.0, 0.0, 1.0, 0.0],
                [-1.0, 0.0, 0.0, 1.0, 1.0, 0.0],
            ],
            dtype=float,
        )
        J_NL = np.array([[0.0, 1.0, 0.0, 0.0, 0.0, 0.0]], dtype=float)

        cert = certify_farkas_forbidden_group(
            g_target=g_target,
            J_keep=J_keep,
            groups=groups,
            candidate_subset=[0, 1],
            J_NL=J_NL,
            L_eff=0.0,
            tau_reg=0.0,
            delta_req=0.0,
        )
        self.assertTrue(cert["is_forbidden_linear"])
        self.assertTrue(cert["exact_rational_verified"])
        self.assertLess(cert["dual_residual_norm"], 1e-12)
        self.assertTrue(np.all(np.asarray(cert["dual_lambda"]) >= -1e-15))
        self.assertEqual(cert["evidence_tier"], EvidenceTier.PROVED_EXACT.value)

        # Independent primal check on subspace V_S = E_S cap ker(J_NL):
        # random feasible cone directions dtheta_S with N_S dtheta_S = 0 and A_S dtheta_S >= 0
        # cannot achieve g_S^T dtheta_S > 0.
        idx_S = np.array([0, 1, 2, 3], dtype=int)
        Q_S = orthonormal_nullspace_basis(J_NL[:, idx_S], len(idx_S))
        g_S = Q_S.T @ g_target[idx_S]
        A_S = J_keep[:, idx_S] @ Q_S
        rng = np.random.default_rng(9991)
        for _ in range(500):
            z = rng.normal(size=Q_S.shape[1])
            if np.all(A_S @ z >= -1e-12):
                self.assertLessEqual(float(g_S @ z), 1e-12)

    def test_subset_cap_necessity_and_sharpness(self) -> None:
        groups = [[0, 1], [2, 3], [4, 5]]
        g_target = np.array([2.0, 0.0, 1.0, -1.0, 3.0, 0.0], dtype=float)
        J_keep = np.array(
            [
                [-1.0, 0.0, -1.0, 0.0, 2.0, 0.0],
                [-1.0, 0.0, 0.0, 1.0, 2.0, 0.0],
            ],
            dtype=float,
        )
        J_NL = np.array([[0.0, 1.0, 0.0, 0.0, 0.0, 0.0]], dtype=float)
        L_eff = 1.0
        tau_reg = 0.25
        delta_req = 1.2

        # Forbidden subset [0, 1]: necessity certified
        sub_cap = compute_subset_impossibility_bound(
            g_target=g_target,
            J_keep=J_keep,
            groups=groups,
            candidate_subset=[0, 1],
            L_eff=L_eff,
            tau_reg=tau_reg,
            delta_req=delta_req,
            J_NL=J_NL,
            R_ball=2.0,
        )
        self.assertTrue(sub_cap["subset_impossible"])
        self.assertTrue(sub_cap["necessity_certified"])
        self.assertLess(sub_cap["delta_max_sound"], delta_req)
        self.assertGreater(sub_cap["delta_max_opt"], sub_cap["delta_max_sound"])

        # Independent sharpness check on non-forbidden subset [2]:
        # Construct KKT primal point from dual_lambda_opt and verify feasible primal gain == delta_max_sound
        cap_g2 = compute_subset_impossibility_bound(
            g_target=g_target,
            J_keep=J_keep,
            groups=groups,
            candidate_subset=[2],
            L_eff=L_eff,
            tau_reg=tau_reg,
            delta_req=delta_req,
            J_NL=J_NL,
        )
        idx_2 = np.array([4, 5], dtype=int)
        Q_2 = orthonormal_nullspace_basis(J_NL[:, idx_2], 2)
        g_2 = Q_2.T @ g_target[idx_2]
        A_2 = J_keep[:, idx_2] @ Q_2
        lam_opt = np.asarray(cap_g2["dual_lambda_opt"], dtype=float)
        z_primal = (g_2 + A_2.T @ lam_opt) / (L_eff * (1.0 + float(np.sum(lam_opt))))
        norm2_z = float(np.dot(z_primal, z_primal))
        primal_gain = float(np.dot(g_2, z_primal)) - 0.5 * L_eff * norm2_z
        keep_margins = (A_2 @ z_primal) - 0.5 * L_eff * norm2_z + tau_reg
        self.assertGreaterEqual(float(np.min(keep_margins)), -1e-7)
        self.assertAlmostEqual(primal_gain, cap_g2["delta_max_sound"], delta=1e-6)

    def test_cri_recovery_and_superposition_counterexample(self) -> None:
        fixtures = run_track6_localization_fixtures()
        self.assertTrue(fixtures["all_passed"])

        fix_c = fixtures["fixture_c_cri_exact_recovery"]
        socp_c = fix_c["socp_result"]
        self.assertTrue(socp_c["feasible"])
        self.assertEqual(socp_c["recovered_support"], fix_c["true_minimal_support"])
        self.assertLess(socp_c["cri_ratio"], 1.0)
        self.assertTrue(socp_c["cri_satisfied"])
        self.assertLess(socp_c["nl_drift_norm"], 1e-12)
        self.assertEqual(socp_c["evidence_tier"], EvidenceTier.PROVED_EXACT.value)

        fix_d = fixtures["fixture_d_superposition_counterexample"]
        cri_d = fix_d["cri_on_true_support"]
        socp_d = fix_d["socp_result"]
        self.assertGreater(cri_d["cri_ratio"], 1.0)
        self.assertFalse(cri_d["cri_satisfied"])
        self.assertTrue(socp_d["feasible"])
        self.assertNotEqual(socp_d["recovered_support"], fix_d["true_minimal_support"])
        self.assertGreater(len(socp_d["recovered_support"]), len(fix_d["true_minimal_support"]))

        # Independent direct invocation with J_NL enforcing nl_drift_norm == 0.0
        groups = [[0, 1], [2, 3], [4, 5]]
        g_tgt = np.array([1.2, 0.7, 0.2, 0.1, 0.1, 0.0], dtype=float)
        J_keep = np.array([[0.5, 0.0, -0.3, 0.0, 0.0, 0.0]], dtype=float)
        J_NL = np.array([[0.0, 1.0, 0.0, 0.0, 0.0, 0.0]], dtype=float)
        sol = solve_group_sparse_safe_socp(
            g_target=g_tgt,
            J_keep=J_keep,
            groups=groups,
            L_eff=0.4,
            tau_reg=0.1,
            delta_req=0.5,
            J_NL=J_NL,
        )
        self.assertTrue(sol["feasible"])
        self.assertLess(sol["nl_drift_norm"], 1e-12)
        self.assertGreaterEqual(sol["target_gain_achieved"], 0.5 - 1e-8)
        self.assertGreaterEqual(sol["min_keep_margin"], -1e-8)

        # Direct CRI evaluator consistency check
        cri_eval = evaluate_cri_certificate(
            g_target=g_tgt,
            J_keep=J_keep,
            groups=groups,
            delta_theta=sol["delta_theta"],
            support=sol["recovered_support"],
            L_eff=0.4,
            tau_reg=0.1,
            J_NL=J_NL,
        )
        self.assertAlmostEqual(cri_eval["cri_ratio"], sol["cri_ratio"], delta=1e-7)


class TestTrack5LeanHygieneAndMemory(unittest.TestCase):
    """Track 5: Static Lean 4.36.0 CI hygiene & <200 MB process RSS check."""

    def test_lean_static_ci_hygiene(self) -> None:
        lean_path = PROJECT_ROOT / "lean_ci_ready" / "M01V2Core.lean"
        lakefile_path = PROJECT_ROOT / "lean_ci_ready" / "lakefile.toml"
        toolchain_path = PROJECT_ROOT / "lean_ci_ready" / "lean-toolchain"
        workflow_path = PROJECT_ROOT / ".github" / "workflows" / "m01-v2-lean-ci.yml"

        audit = audit_lean_static(
            lean_path=lean_path,
            workflow_path=workflow_path,
            lakefile_path=lakefile_path,
        )
        self.assertTrue(audit["passed"], msg=f"Lean static audit failed: {audit}")
        self.assertTrue(audit["utf8_no_bom"])
        self.assertTrue(audit["lf_only"])
        self.assertTrue(audit["comments_closed"])
        self.assertTrue(audit["delimiters_balanced"])
        self.assertEqual(audit["sorry_count"], 0)
        self.assertEqual(audit["admit_count"], 0)
        self.assertEqual(audit["native_decide_count"], 0)
        self.assertEqual(audit["custom_axiom_count"], 0)
        self.assertGreaterEqual(audit["print_axioms_count"], 9)
        self.assertTrue(audit["lakefile_passed"])
        self.assertTrue(audit["workflow_passed"])

        # Independent byte-level verification of all Lean CI files
        for fp in (lean_path, lakefile_path, toolchain_path, workflow_path):
            raw = fp.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), msg=f"BOM found in {fp}")
            self.assertNotIn(b"\r", raw, msg=f"CR/CRLF found in {fp}")
            text = raw.decode("utf-8")
            self.assertNotIn("[PROVISIONAL_PLACEHOLDER]", text, msg=f"Placeholder in {fp}")

        self.assertEqual(toolchain_path.read_text(encoding="utf-8").strip(), "leanprover/lean4:v4.36.0")
        lake_text = lakefile_path.read_text(encoding="utf-8")
        self.assertRegex(lake_text, r'defaultTargets\s*=\s*\[\s*"M01V2Core"\s*\]')
        self.assertRegex(lake_text, r'name\s*=\s*"M01V2Core"')

        wf_text = workflow_path.read_text(encoding="utf-8")
        self.assertIn("lake build M01V2Core", wf_text)

    def test_process_memory_budget_under_200mb(self) -> None:
        rss_mb = get_process_rss_mb()
        self.assertTrue(math.isfinite(rss_mb))
        self.assertLess(rss_mb, 200.0)
        checked = check_memory_budget(200.0)
        self.assertLess(checked, 200.0)


if __name__ == "__main__":
    unittest.main()
