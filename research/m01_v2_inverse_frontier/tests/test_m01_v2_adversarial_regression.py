"""Gate 2 Adversarial & Empirical Regression Test Suite for M01 v2.0 (Tracks 1-4 & 6).

Captures independent oracle differential checks, 50+ C^{1,1} vector-map soundness
probes, 200-trial adversarial peeking / optional stopping stress tests, bilinear
LoRA second-order Taylor remainder checks, Track 6 rank-deficient / optimistic-bound
stress probes, AND reproducible FAILURE probes for uncovered bugs.

Guardrails:
- Does NOT edit product code (`m01_v2/*`, `repro/*`, `lean_ci_ready/*`) or `test_m01_v2_acceptance.py`.
- Does NOT invoke `lake`, `lean`, `codex.exe`, `freehand`, or `OPENAI_API_KEY`.
- Enforces peak process RSS strictly < 200 MB.
"""
from __future__ import annotations

import math
import subprocess
import sys
import unittest
from pathlib import Path
from typing import Callable, List, Tuple

import numpy as np
from scipy.optimize import minimize, minimize_scalar

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from m01_v2.common import check_memory_budget, orthonormal_nullspace_basis, whiten_conic_problem
from m01_v2.track1_conic_saddle import (
    _enumerate_or_solve_conic,
    analyze_conic_saddle_gap,
    build_t9_kink_fixture,
    solve_randomized_conic_minimax,
)
from m01_v2.track2_matrix_pep import solve_joint_matrix_pep
from m01_v2.track3_anytime_socp import (
    _make_rd_bousquet_evaluator,
    _reconstruct_s17_multinomial_cdfs,
    anytime_paired_socp_eprocess,
    compute_rademacher_dudley_uniform_socp,
    load_s17_paired_stats,
)
from m01_v2.track4_trajectory_lora import (
    analyze_bilinear_lora_radius,
    analyze_multistep_safe_trajectory,
)
from m01_v2.track6_sparse_farkas import (
    certify_farkas_forbidden_group,
    compute_subset_impossibility_bound,
    solve_group_sparse_safe_socp,
)


def _independent_conic_oracle(
    J: np.ndarray,
    b_obj: np.ndarray,
    W: np.ndarray,
    D_t: np.ndarray,
    D_p: np.ndarray,
    tau_reg: np.ndarray,
    R_ball: float,
    eta_jac: float,
    L_lip: float,
    seed: int = 20261229,
) -> Tuple[float, float, float, float]:
    """Independent sphere-grid + SLSQP oracle for (v_star_low, v_star_up, d_K(r*), r*)."""
    rng = np.random.default_rng(seed)
    wh = whiten_conic_problem(J, b_obj, W, D_t, D_p, tau_reg)
    b_eff = wh["b_eff"]
    J_tilde = wh["J_tilde"]
    m_obj, m_prot, m = wh["m_obj"], wh["m_prot"], wh["m"]

    pts = rng.normal(size=(1500, m))
    if m_prot > 0:
        pts[:, m_obj:] = np.abs(pts[:, m_obj:])
    extra = [np.eye(m)]
    if m_obj > 0:
        extra.append(-np.eye(m)[:m_obj])
    if 0 < m_prot <= 6:
        for mask in range(1, 1 << m_prot):
            sub = pts[:400].copy()
            for j in range(m_prot):
                if (mask >> j) & 1:
                    sub[:, m_obj + j] = 0.0
            nrm = np.linalg.norm(sub, axis=1, keepdims=True)
            keep = nrm[:, 0] > 1e-12
            if np.any(keep):
                extra.append(sub[keep] / nrm[keep])
    all_pts = np.vstack([pts] + extra)
    all_pts /= np.linalg.norm(all_pts, axis=1, keepdims=True)
    pts_b = all_pts @ b_eff
    pts_a = np.linalg.norm(all_pts @ J_tilde, axis=1)

    def g_fn(r: float) -> float:
        return eta_jac * r + 0.5 * L_lip * (r**2)

    def h_fn(a: float) -> float:
        if a <= eta_jac:
            return 0.0
        ro = R_ball if L_lip == 0.0 else min(R_ball, (a - eta_jac) / L_lip)
        return ro * (a - eta_jac) - 0.5 * L_lip * (ro**2)

    bnds = [(None, None)] * m_obj + [(0.0, 1.0)] * m_prot
    cons = [{"type": "eq", "fun": lambda x: float(np.sum(x**2) - 1.0)}]

    def d_K_oracle(r: float) -> float:
        vals = pts_b - r * pts_a
        best_val = float(np.max(vals))
        for idx in np.argsort(-vals)[:2]:
            def obj(x: np.ndarray) -> float:
                lx = x / max(float(np.linalg.norm(x)), 1e-15)
                return -(float(lx @ b_eff) - r * float(np.linalg.norm(J_tilde.T @ lx)))

            res = minimize(obj, all_pts[idx], method="SLSQP", bounds=bnds, constraints=cons, options={"ftol": 1e-14, "maxiter": 200})
            lx = res.x.copy()
            if m_prot > 0:
                lx[m_obj:] = np.maximum(0.0, lx[m_obj:])
            lx /= max(float(np.linalg.norm(lx)), 1e-15)
            best_val = max(best_val, float(lx @ b_eff) - r * float(np.linalg.norm(J_tilde.T @ lx)))
        return best_val

    rs = np.linspace(0.0, R_ball, 121)
    up_grid = g_fn(rs) + np.max(pts_b[None, :] - rs[:, None] * pts_a[None, :], axis=1)
    bi = int(np.argmin(up_grid))
    lo = float(rs[max(0, bi - 3)])
    hi = float(rs[min(len(rs) - 1, bi + 3)])
    res_r = minimize_scalar(lambda r: g_fn(r) + d_K_oracle(r), bounds=(lo, hi), method="bounded", options={"xatol": 1e-12})
    cands_r = [0.0, R_ball, float(rs[bi]), float(res_r.x)]
    best_up, r_star_ind = min((g_fn(rc) + d_K_oracle(rc), rc) for rc in cands_r)
    v_up = max(0.0, best_up)
    d_at_r = d_K_oracle(r_star_ind)

    vals_l = pts_b - np.array([h_fn(float(a)) for a in pts_a])
    v_low = max(0.0, float(np.max(vals_l)))
    for idx in np.argsort(-vals_l)[:5]:
        def obj_l(x: np.ndarray) -> float:
            lx = x / max(float(np.linalg.norm(x)), 1e-15)
            return -(float(lx @ b_eff) - h_fn(float(np.linalg.norm(J_tilde.T @ lx))))

        res_l = minimize(obj_l, all_pts[idx], method="SLSQP", bounds=bnds, constraints=cons, options={"ftol": 1e-14, "maxiter": 250})
        lx = res_l.x.copy()
        if m_prot > 0:
            lx[m_obj:] = np.maximum(0.0, lx[m_obj:])
        lx /= max(float(np.linalg.norm(lx)), 1e-15)
        v_low = max(v_low, float(lx @ b_eff) - h_fn(float(np.linalg.norm(J_tilde.T @ lx))))
    return v_low, v_up, d_at_r, r_star_ind


class TestTrack1AdversarialRegression(unittest.TestCase):
    """Track 1 empirical probes: independent oracle, Caratheodory, and bug reproducers."""

    def tearDown(self) -> None:
        check_memory_budget(200.0)

    def test_t1_t9_independent_oracle_and_caratheodory_smooth_nonsmooth(self) -> None:
        t9 = build_t9_kink_fixture()
        res = analyze_conic_saddle_gap(
            t9["J"], t9["b_obj"], t9["W"], t9["D_t"], t9["D_p"], t9["tau_reg"], t9["R_ball"], t9["eta_jac"], t9["L_lip"]
        )
        olow, oup, od, _ = _independent_conic_oracle(
            t9["J"], t9["b_obj"], t9["W"], t9["D_t"], t9["D_p"], t9["tau_reg"], t9["R_ball"], t9["eta_jac"], t9["L_lip"]
        )
        self.assertAlmostEqual(res["v_star_low"], olow, delta=1e-6)
        self.assertAlmostEqual(res["v_star_up"], oup, delta=1e-6)
        self.assertAlmostEqual(res["d_K_at_r_star"], od, delta=1e-5)

        # Unclamped mathematical chain on t=9
        raw_ap = ((res["s_max_active"] - res["s_min_active"]) ** 2) / (8.0 * float(t9["L_lip"]))
        raw_ang = (float(np.linalg.norm(t9["J"], ord=2)) ** 2) * (math.sin(0.5 * res["max_dihedral_angle_rad"]) ** 2) / (2.0 * float(t9["L_lip"]))
        self.assertLessEqual(res["exact_kink_gap"], res["sharp_slope_gap_bound"] + 1e-12)
        self.assertLessEqual(res["sharp_slope_gap_bound"], raw_ap + 1e-12)
        self.assertLessEqual(raw_ap, raw_ang + 1e-12)

        # Non-smooth C^{1,1} (piecewise quadratic signed square) & smooth trig Caratheodory checks
        def f_nonsmooth_c11(u: np.ndarray) -> np.ndarray:
            x = float(u[0])
            return np.array([x, -x + 0.5 * math.copysign(x * x, x)], dtype=float)

        def f_smooth_trig(u: np.ndarray) -> np.ndarray:
            return np.array([math.sin(u[0]) + 0.5 * u[1], math.cos(u[0]) - 1.0 + 0.5 * u[1], 0.3 * u[0] * u[1]], dtype=float)

        for f_map, J0, b0, W0, Dt0, Dp0, tau0, R0, eta0, L0 in [
            (f_nonsmooth_c11, np.array([[1.0], [-1.0]]), np.array([0.9]), np.eye(1), np.ones(1), np.ones(1), 0.2, 1.5, 0.0, 1.0),
            (f_smooth_trig, np.array([[1.0, 0.5], [0.0, 0.5], [0.0, 0.0]]), np.array([0.8, 0.2]), np.eye(2), np.ones(2), np.ones(1), 0.05, 1.2, 0.0, 1.5),
        ]:
            rm = solve_randomized_conic_minimax(J0, b0, W0, Dt0, Dp0, tau0, R0, eta0, L0, F_eval=f_map)
            m_tot = J0.shape[0]
            self.assertGreaterEqual(rm["support_count"], 1)
            self.assertLessEqual(rm["support_count"], m_tot + 1)
            self.assertLessEqual(rm["rand_loss"], rm["det_loss"] + 1e-9)
            w_arr = np.asarray(rm["weights"], dtype=float)
            self.assertAlmostEqual(float(np.sum(w_arr)), 1.0, delta=1e-9)
            self.assertTrue(np.all(w_arr >= -1e-12))

    def test_t1_failure_boundary_face_bracketing_and_kink_gap_chain(self) -> None:
        """FAILURE REPRODUCER (Bug 1 in track1_conic_saddle.py):
        1) _solve_core brackets r_star using _deterministic_sphere_points without lower-dim
           boundary faces F_I, causing wrong r_star & spurious exact_kink_gap > sharp_slope_gap_bound (=0).
        2) analyze_conic_saddle_gap clamps closed_form_aperture_bound up to sharp_slope_gap_bound,
           masking cases where r_star misses the kink (1 active multiplier -> raw aperture bound = 0).
        """
        # Reproducer A: Trial 6 (m_obj=1, m_prot=3, p=2)
        rng = np.random.default_rng(20261229)
        for trial in range(7):
            m_obj = (trial % 3) + 1
            m_prot = ((trial // 3) % 3) + 1
            p_dim = int(rng.integers(2, 6))
            m = m_obj + m_prot
            J = rng.normal(size=(m, p_dim))
            b_obj = rng.normal(size=m_obj) * 1.2
            A = rng.normal(size=(p_dim, p_dim))
            W = A.T @ A + 0.3 * np.eye(p_dim)
            D_t = rng.uniform(0.5, 2.0, size=m_obj)
            D_p = rng.uniform(0.5, 2.0, size=m_prot)
            tau_reg = rng.uniform(0.0, 0.4, size=m_prot)
            R_ball = float(rng.uniform(0.5, 2.5))
            eta_jac = float(rng.uniform(0.0, 0.3))
            L_lip = float(rng.uniform(0.2, 2.5))
        # trial == 6 parameters are active now
        res6 = analyze_conic_saddle_gap(J, b_obj, W, D_t, D_p, tau_reg, R_ball, eta_jac, L_lip)
        wh6 = whiten_conic_problem(J, b_obj, W, D_t, D_p, tau_reg)
        rs = np.linspace(0.0, R_ball, 41)
        scan_vals = []
        for r in rs:
            dv, _, _ = _enumerate_or_solve_conic(
                wh6["b_eff"], wh6["J_tilde"], m_obj, m_prot, lambda a, rr=r: rr * a, lambda a, rr=r: rr
            )
            scan_vals.append(eta_jac * float(r) + 0.5 * L_lip * (float(r) ** 2) + dv)
        true_min_up = max(0.0, float(min(scan_vals)))

        self.assertLessEqual(
            res6["v_star_up"],
            true_min_up + 1e-5,
            msg=f"FAILURE: Trial 6 reported v_star_up={res6['v_star_up']:.6f} > true min_r fn_up={true_min_up:.6f}",
        )
        self.assertLessEqual(
            res6["exact_kink_gap"],
            res6["sharp_slope_gap_bound"] + 1e-9,
            msg=f"FAILURE: Trial 6 exact_kink_gap={res6['exact_kink_gap']:.6f} > sharp_slope_gap_bound={res6['sharp_slope_gap_bound']:.6f} (regime={res6['regime']})",
        )

        # Reproducer B: Trial 17 from kink scan (raw unclamped aperture bound == 0 < sharp_slope_gap_bound)
        rng2 = np.random.default_rng(999)
        for trial in range(18):
            m_obj2 = (trial % 2) + 1
            m_prot2 = ((trial // 2) % 2) + 1
            p_dim2 = 3
            m2 = m_obj2 + m_prot2
            J2 = rng2.normal(size=(m2, p_dim2)) * 1.1
            b_obj2 = rng2.normal(size=m_obj2) * 0.6
            tau_reg2 = rng2.uniform(0.05, 0.35, size=m_prot2)
        res17 = analyze_conic_saddle_gap(
            J2, b_obj2, np.eye(3), np.ones(m_obj2), np.ones(m_prot2), tau_reg2, 2.0, 0.1, 1.5
        )
        raw_aperture = ((res17["s_max_active"] - res17["s_min_active"]) ** 2) / (8.0 * 1.5)
        self.assertLessEqual(
            res17["sharp_slope_gap_bound"],
            raw_aperture + 1e-8,
            msg=f"FAILURE: Trial 17 sharp_slope_gap_bound={res17['sharp_slope_gap_bound']:.6f} > raw unclamped aperture={raw_aperture:.6f} (num_active={len(res17['active_lambdas'])})",
        )


class TestTrack2AdversarialRegression(unittest.TestCase):
    """Track 2 empirical probes: 55 smooth C^{1,1} vector maps + L_lip=0 failure probe."""

    def tearDown(self) -> None:
        check_memory_budget(200.0)

    def test_t2_55_diverse_smooth_c11_soundness_L_pos(self) -> None:
        rng = np.random.default_rng(20261230)
        l2_checked = 0
        for idx in range(55):
            N = int(rng.integers(3, 5))
            p_dim = int(rng.integers(2, 4))
            m = int(rng.integers(2, 5))
            u_obs = rng.normal(size=(N, p_dim)) * 0.7
            u_query = rng.normal(size=(p_dim,)) * 0.7
            eps_val = 0.0 if (idx % 5 == 0) else float(rng.uniform(0.02, 0.15))
            eta_val = 0.05 if (idx % 4 != 0) else 0.2
            L_lip = 2.0

            if idx < 12:
                # Radial quadratic
                A = rng.normal(size=(m, p_dim)) * 0.5
                c = rng.normal(size=(m,))
                c = c / max(1e-8, float(np.linalg.norm(c))) * (0.9 * L_lip)

                def f_fn(u, A=A, c=c):
                    return A @ u + 0.5 * float(np.dot(u, u)) * c

                def j_fn(u, A=A, c=c):
                    return A + np.outer(c, u)
            elif idx < 24:
                # Trigonometric
                A = rng.normal(size=(m, p_dim)) * 0.5
                w = rng.normal(size=(p_dim,))
                w = w / max(1e-8, float(np.linalg.norm(w))) * 1.3
                c = rng.normal(size=(m,))
                c = c / max(1e-8, float(np.linalg.norm(c))) * (0.9 * L_lip / float(np.linalg.norm(w) ** 2))
                ph = float(rng.uniform(0.0, 2.0 * math.pi))

                def f_fn(u, A=A, w=w, c=c, ph=ph):
                    return A @ u + c * math.sin(float(w @ u) + ph)

                def j_fn(u, A=A, w=w, c=c, ph=ph):
                    return A + math.cos(float(w @ u) + ph) * np.outer(c, w)
            elif idx < 34:
                # Bilinear-quadratic
                A = rng.normal(size=(m, p_dim)) * 0.5
                Qs = []
                for _ in range(m):
                    M_k = rng.normal(size=(p_dim, p_dim))
                    Qs.append(0.5 * (M_k + M_k.T))
                Qs_arr = np.array(Qs)
                lip_ub = float(sum(np.linalg.norm(Qk, ord=2) for Qk in Qs_arr))
                Qs_arr = Qs_arr * (0.85 * L_lip / max(1e-8, lip_ub))

                def f_fn(u, A=A, Qs_arr=Qs_arr):
                    return A @ u + 0.5 * np.einsum("kij,i,j->k", Qs_arr, u, u)

                def j_fn(u, A=A, Qs_arr=Qs_arr):
                    return A + np.einsum("kij,j->ki", Qs_arr, u)
            elif idx < 46:
                # Skew-symmetric J with large orthogonal variation
                p_dim = m
                u_obs = rng.normal(size=(N, p_dim)) * 0.6
                u_query = rng.normal(size=(p_dim,)) * 0.6
                L_lip = 5.0 if idx >= 40 else 2.0
                S_mat = rng.normal(size=(m, m))
                S_skew = S_mat - S_mat.T
                S_skew = S_skew / max(1e-8, float(np.linalg.norm(S_skew, ord=2))) * (0.4 * L_lip)
                q = rng.normal(size=(p_dim,))
                q = q / max(1e-8, float(np.linalg.norm(q)))
                v_orth = rng.normal(size=(m,))
                v_orth = v_orth / max(1e-8, float(np.linalg.norm(v_orth))) * (0.85 * L_lip)

                def f_fn(u, S_skew=S_skew, q=q, v_orth=v_orth):
                    return S_skew @ u + 0.5 * (float(q @ u) ** 2) * v_orth

                def j_fn(u, S_skew=S_skew, q=q, v_orth=v_orth):
                    return S_skew + float(q @ u) * np.outer(v_orth, q)
            else:
                # Extreme L_lip / eta_obs / far-query / Slater-degenerate edge cases (L_lip > 0)
                m, p_dim, N = 3, 3, 3
                u_obs = rng.normal(size=(N, p_dim)) * 0.7
                if idx == 46:
                    L_lip, eps_val, eta_val = 1e-5, 0.0, 1e-5
                    u_query = rng.normal(size=(p_dim,)) * 0.7
                elif idx == 47:
                    L_lip, eps_val, eta_val = 1e-5, 0.02, 1e-5
                    u_query = rng.normal(size=(p_dim,)) * 0.7
                elif idx == 48:
                    L_lip, eps_val, eta_val = 10.0, 0.0, 0.0
                    u_query = rng.normal(size=(p_dim,)) * 0.7
                elif idx == 49:
                    L_lip, eps_val, eta_val = 10.0, 0.05, 10.0
                    u_query = rng.normal(size=(p_dim,)) * 0.7
                elif idx == 50:
                    L_lip, eps_val, eta_val = 1.5, 0.02, 0.05
                    u_query = rng.normal(size=(p_dim,)) * 5.6
                elif idx == 51:
                    L_lip, eps_val, eta_val = 2.0, 0.0, 0.0
                    u_query = u_obs[0].copy()  # Slater-degenerate anchor coincidence
                elif idx == 52:
                    L_lip, eps_val, eta_val = 5.0, 0.0, 0.0
                    u_query = rng.normal(size=(p_dim,)) * 0.7
                elif idx == 53:
                    L_lip, eps_val, eta_val = 10.0, 0.0, 1e-5
                    u_query = rng.normal(size=(p_dim,)) * 3.5
                else:
                    L_lip, eps_val, eta_val = 0.2, 0.05, 1e-5
                    u_query = rng.normal(size=(p_dim,)) * 2.5

                A = rng.normal(size=(m, p_dim)) * 0.4
                w = rng.normal(size=(p_dim,))
                w = w / max(1e-8, float(np.linalg.norm(w))) * 0.8
                c = rng.normal(size=(m,))
                c = c / max(1e-8, float(np.linalg.norm(c))) * (0.8 * L_lip / float(np.linalg.norm(w) ** 2))

                def f_fn(u, A=A, w=w, c=c):
                    return A @ u + c * math.sin(float(w @ u))

                def j_fn(u, A=A, w=w, c=c):
                    return A + math.cos(float(w @ u)) * np.outer(c, w)

            F_true = np.vstack([f_fn(u_obs[i]) for i in range(N)])
            J_true = np.stack([j_fn(u_obs[i]) for i in range(N)], axis=0)
            eps_obs = np.full(N, eps_val)
            eta_obs = np.full(N, eta_val)
            F_hat = F_true.copy()
            J_hat = J_true.copy()
            if eps_val > 0.0:
                fn = rng.normal(size=(N, m))
                F_hat += fn / np.maximum(1e-12, np.linalg.norm(fn, axis=1, keepdims=True)) * (0.8 * eps_val)
            if eta_val > 0.0:
                jn = rng.normal(size=(N, m, p_dim))
                for i in range(N):
                    jn[i] *= (0.8 * eta_val) / max(1e-12, float(np.linalg.norm(jn[i], ord=2)))
                J_hat += jn

            fq_true = f_fn(u_query)
            z_dir = rng.normal(size=(m,))
            z_dir /= max(1e-12, float(np.linalg.norm(z_dir)))
            z_fq = float(z_dir @ fq_true)

            r_max = solve_joint_matrix_pep(u_obs, F_hat, eps_obs, J_hat, eta_obs, L_lip, u_query, direction=z_dir, mode="support_max")
            r_min = solve_joint_matrix_pep(u_obs, F_hat, eps_obs, J_hat, eta_obs, L_lip, u_query, direction=z_dir, mode="support_min")
            self.assertLessEqual(z_fq, r_max["dual_cert_bound"] + 1e-6, msg=f"idx={idx} support_max violated")
            self.assertGreaterEqual(z_fq, r_min["dual_cert_bound"] - 1e-6, msg=f"idx={idx} support_min violated")

            if idx in (0, 12, 24, 35, 42, 47, 48, 49, 50, 51, 52, 53, 54):
                b_tgt = np.zeros(m)
                r_l2 = solve_joint_matrix_pep(u_obs, F_hat, eps_obs, J_hat, eta_obs, L_lip, u_query, b_tgt=b_tgt, mode="worst_l2_err")
                self.assertLessEqual(float(np.linalg.norm(fq_true - b_tgt)), r_l2["dual_cert_bound"] + 1e-6, msg=f"idx={idx} worst_l2_err violated")
                l2_checked += 1

        self.assertGreaterEqual(l2_checked, 12)

    def test_t2_failure_l0_affine_degenerate_eps0_hang_and_nonconvergence(self) -> None:
        """FAILURE REPRODUCER (Bug 2 in track2_matrix_pep.py _solve_l0_affine):
        1) When L_lip == 0.0 and eps_obs == 0.0, _solve_l0_affine feeds non-differentiable
           constraint 0 - ||F_all[i] - F_hat[i]|| >= 0 to finite-diff SLSQP, yielding
           converged=False and max_anchor_violation > 1e-7 on 2x2.
        2) On 3x3 (N=3, m=3, p=3, L_lip=0, eps_obs=0, eta_obs=0.05), solve_joint_matrix_pep
           hangs past an 8-second subprocess timeout.
        """
        u_obs = np.array([[0.0, 0.0], [1.0, 0.0], [0.0, 1.0]])
        A_true = np.array([[1.0, 0.2], [-0.3, 0.8]])
        F_hat = u_obs @ A_true.T
        J_hat = np.broadcast_to(A_true, (3, 2, 2)).copy()
        res2 = solve_joint_matrix_pep(
            u_obs, F_hat, np.zeros(3), J_hat, np.full(3, 0.1), 0.0, np.array([2.0, 2.0]), direction=[1.0, 0.0], mode="support_max"
        )
        self.assertTrue(
            res2["converged"] and res2["max_anchor_violation"] < 1e-7,
            msg=f"FAILURE: L_lip=0 eps=0 SLSQP failed: converged={res2['converged']}, anc_viol={res2['max_anchor_violation']:.2e}",
        )

        # Subprocess 8s timeout check for 3x3 L_lip=0, eps_obs=0 hang
        code = (
            "import sys, numpy as np; "
            f"sys.path.insert(0, {str(PROJECT_ROOT)!r}); "
            "from m01_v2.track2_matrix_pep import solve_joint_matrix_pep; "
            "rng = np.random.default_rng(20261230); "
            "u_obs = rng.normal(size=(3,3))*0.7; u_q = rng.normal(size=(3,))*0.7; "
            "A = rng.normal(size=(3,3))*0.4; F = u_obs @ A.T; J = np.broadcast_to(A,(3,3,3)).copy(); "
            "solve_joint_matrix_pep(u_obs, F, np.zeros(3), J, np.full(3, 0.05), 0.0, u_q, direction=[1,0,0], mode='support_max')"
        )
        try:
            proc = subprocess.run([sys.executable, "-c", code], timeout=8.0, capture_output=True, text=True)
            self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        except subprocess.TimeoutExpired:
            self.fail("FAILURE: solve_joint_matrix_pep(..., L_lip=0.0, eps_obs=0.0, eta_obs=0.05) hung > 8.0s in _solve_l0_affine")


class TestTrack3AdversarialRegression(unittest.TestCase):
    """Track 3 empirical probes: 200-trial adversarial peeking & s17 empirical suprema."""

    def tearDown(self) -> None:
        check_memory_budget(200.0)

    def test_t3_200_null_adversarial_peeking_and_skewed_boundaries(self) -> None:
        rng = np.random.default_rng(20261231)
        alpha = 0.05
        # 200 trials with batch-1 poisoned to +1, followed by symmetric {-1, +1} boundary
        for method in ("betting_kelly", "empirical_bernstein"):
            false_certs = 0
            for _ in range(200):
                call_idx = 0

                def gen_poison(nb: int) -> np.ndarray:
                    nonlocal call_idx
                    call_idx += 1
                    if call_idx == 1:
                        return np.ones((nb, 1, 1), dtype=float)
                    return rng.choice(np.array([-1.0, 1.0]), size=(nb, 1, 1))

                res = anytime_paired_socp_eprocess(
                    gen_poison, b_tgt=np.array([0.0]), tol=0.0, p_mix=np.array([1.0]), alpha=alpha, max_samples=2048, batch_size=256, method=method, side="lower"
                )
                if res["stopped"]:
                    false_certs += 1
                    self.assertGreater(res["stopping_time"], 256)
            # 3-sigma upper binomial tolerance at p=0.05, n=200 is ~0.096
            self.assertLessEqual(false_certs / 200.0, 0.095, msg=f"{method} poisoned null exceeded tolerance: {false_certs}/200")

        # 200 trials skewed heavy-mass boundary {-0.25 (p=0.8), +1.0 (p=0.2)} (exact zero mean)
        false_skew = 0
        for _ in range(200):
            def gen_skew(nb: int) -> np.ndarray:
                u = rng.random(nb)
                return np.where(u < 0.8, -0.25, 1.0)[:, None, None]

            res = anytime_paired_socp_eprocess(
                gen_skew, b_tgt=np.array([0.0]), tol=0.0, p_mix=np.array([1.0]), alpha=alpha, max_samples=2048, batch_size=256, method="betting_kelly", side="lower"
            )
            if res["stopped"]:
                false_skew += 1
        self.assertLessEqual(false_skew / 200.0, 0.095)

        # 200 trials adaptive pathwise policy p_mix=None (B=4, K=3)
        false_adapt = 0
        for _ in range(200):
            def gen_adapt(nb: int):
                return rng.choice(np.array([-1.0, 1.0]), size=(nb, 2, 3)), rng.integers(0, 4, size=nb)

            res = anytime_paired_socp_eprocess(
                gen_adapt, b_tgt=np.zeros(2), tol=0.0, p_mix=None, alpha=alpha, max_samples=2048, batch_size=256, method="betting_kelly", side="lower"
            )
            if res["stopped"]:
                false_adapt += 1
        self.assertLessEqual(false_adapt / 200.0, 0.095)

    def test_t3_rademacher_dudley_vs_s17_multinomial_supremum(self) -> None:
        stats = load_s17_paired_stats()
        atoms, cdfs = _reconstruct_s17_multinomial_cdfs(stats)
        rng = np.random.default_rng(123456)
        m, B, K = stats["m"], stats["B"], stats["K"]
        N_sim = 120000
        n_atoms = atoms.shape[0]
        F_sim = np.zeros((m, B, K))
        M2_sim = np.zeros((m, B, K, K))
        bin_cnt_sim = np.zeros((m, B), dtype=np.int64)
        for j in range(m):
            u = rng.random(N_sim)
            flat = np.minimum(np.searchsorted(cdfs[j], u, side="right"), cdfs.shape[1] - 1)
            bs = flat // n_atoms
            ds = atoms[flat % n_atoms]
            bin_cnt_sim[j] = np.bincount(bs, minlength=B)
            for c in range(B):
                mask = bs == c
                if np.any(mask):
                    dc = ds[mask]
                    F_sim[j, c] = dc.sum(axis=0) / N_sim
                    M2_sim[j, c] = (dc.T @ dc) / N_sim

        stats_sim = {
            "N": N_sim, "K": K, "B": B, "m": m,
            "F_bin": F_sim, "M2_bin": M2_sim,
            "F_single": F_sim.sum(axis=1), "M2_single": M2_sim.sum(axis=1),
            "bin_counts": bin_cnt_sim[0], "bin_counts_per_channel": bin_cnt_sim,
        }
        b_tgt = np.array([0.01, 0.01, 0.0])
        res_sim = compute_rademacher_dudley_uniform_socp(stats_sim, b_tgt, alpha_conf=0.05)
        _, rd_diag, _, _ = _make_rd_bousquet_evaluator(F_sim, M2_sim, bin_cnt_sim, N_sim, res_sim["t_conf_used"])
        P_opt = np.asarray(res_sim["p_opt_rd_binned16"])
        _, r_opt = rd_diag(P_opt)
        F_true_bin = stats["F_bin"]

        for j in range(m):
            diff = F_sim[j] - F_true_bin[j]
            sup_pos = float(np.sum(np.max(diff, axis=1)))
            sup_neg = float(np.sum(np.min(diff, axis=1)))
            emp_sup = max(abs(sup_pos), abs(sup_neg))
            P_worst = np.zeros((B, K))
            idx_w = np.argmax(diff, axis=1) if abs(sup_pos) >= abs(sup_neg) else np.argmin(diff, axis=1)
            P_worst[np.arange(B), idx_w] = 1.0
            _, r_worst = rd_diag(P_worst)
            self.assertLessEqual(abs(float(np.sum(P_opt * diff))), float(r_opt[j]) + 1e-12)
            self.assertLessEqual(emp_sup, float(r_worst[j]) + 1e-12)


class TestTrack4AdversarialRegression(unittest.TestCase):
    """Track 4 empirical probes: 100-sample LoRA Taylor remainder & T_max edge cases."""

    def tearDown(self) -> None:
        check_memory_budget(200.0)

    def test_t4_100_sample_lora_bilinear_taylor_remainder_and_attainment(self) -> None:
        rng = np.random.default_rng(20270101)
        d_out, r_rank, d_in, m = 4, 2, 5, 3
        A0 = rng.normal(size=(r_rank, d_in)) * 0.6
        B0 = rng.normal(size=(d_out, r_rank)) * 0.6
        W0 = B0 @ A0

        C0 = rng.normal(size=(m, d_out * d_in)) * 0.4
        M0 = rng.normal(size=(d_out, d_in))
        M0 /= np.linalg.norm(M0, ord="fro")
        v0 = rng.normal(size=(m,))
        v0 /= np.linalg.norm(v0)
        v1 = rng.normal(size=(m,))
        v1 /= np.linalg.norm(v1)
        amp_sin, c_quad = 0.35, 0.25
        L_W_exact = amp_sin + c_quad

        def Psi(W: np.ndarray) -> np.ndarray:
            return C0 @ W.reshape(-1) + amp_sin * math.sin(float(np.sum(M0 * W))) * v0 + 0.5 * c_quad * float(np.sum(W * W)) * v1

        def DPsi(W: np.ndarray) -> np.ndarray:
            return C0 + amp_sin * math.cos(float(np.sum(M0 * W))) * np.outer(v0, M0.reshape(-1)) + c_quad * np.outer(v1, W.reshape(-1))

        dPsi_W0 = DPsi(W0)
        R_ball = 0.9
        res_lora = analyze_bilinear_lora_radius(A0, B0, dPsi_W0, eta_W=0.0, L_W=L_W_exact, b_tgt=np.zeros(m), tau_tol=1.0, R_ball=R_ball)
        L_eff_joint = res_lora["L_eff_joint"]
        eta_eff = res_lora["eta_eff_joint"]

        F0 = Psi(W0)
        J_A = np.einsum("moi,ok->mki", dPsi_W0.reshape(m, d_out, d_in), B0).reshape(m, r_rank * d_in)
        J_B = np.einsum("moi,ki->mok", dPsi_W0.reshape(m, d_out, d_in), A0).reshape(m, d_out * r_rank)
        J0 = np.hstack([J_A, J_B])

        for _ in range(100):
            du = rng.normal(size=(r_rank * d_in + d_out * r_rank))
            du = du / np.linalg.norm(du) * (rng.uniform(0.05, 1.0) * R_ball)
            dA = du[: r_rank * d_in].reshape(r_rank, d_in)
            dB = du[r_rank * d_in :].reshape(d_out, r_rank)
            W_new = (B0 + dB) @ (A0 + dA)
            rem = float(np.linalg.norm((Psi(W_new) - F0) - J0 @ du))
            ndu = float(np.linalg.norm(du))
            rhs = eta_eff * ndu + 0.5 * L_eff_joint * (ndu**2)
            self.assertLessEqual(rem, rhs + 1e-12)

        # Exact aligned rank-1 attainment ratio == 1.0
        dPsi_id = np.zeros((2, 9))
        dPsi_id[0, 0] = 1.0
        dPsi_id[1, 4] = 1.0
        res_att = analyze_bilinear_lora_radius(np.zeros((2, 3)), np.zeros((3, 2)), dPsi_id, eta_W=0.0, L_W=0.0, b_tgt=np.zeros(2), tau_tol=1.0, R_ball=1.0)
        self.assertAlmostEqual(0.5 * (1.0 / math.sqrt(2.0)) * (1.0 / math.sqrt(2.0)) * 2.0, 0.5 * res_att["L_eff_joint"] * 1.0, delta=1e-12)

    def test_t4_trajectory_exact_integer_t_max_ctrl_and_l0(self) -> None:
        J_obj_seq = [np.array([[1.0, 0.0]]) for _ in range(6)]
        J_prot_0 = np.array([[0.0, 1.0]])

        # Exact integer (gamma_0 - eta_0) / (L_lip * r_min) = 2.0 => T_max_ctrl = 3, exact equality hits at step 3
        tr_int = analyze_multistep_safe_trajectory(
            J_obj_seq=J_obj_seq, J_prot_0=J_prot_0, J_NL_basis=None,
            tau_cum=10.0, R_tot=10.0, eta_0=0.2, L_lip=0.4, delta_req=1.0, gamma_0=1.0,
        )
        self.assertEqual(tr_int["T_max_ctrl"], 3)
        self.assertEqual(tr_int["consolidation_triggered_at_step"], 3)
        self.assertEqual(tr_int["consolidation_reason"], "local_controllability_collapsed")

        # L_lip == 0.0: T_max_ctrl unbounded, triggers at T_max_budget + 1
        tr_l0 = analyze_multistep_safe_trajectory(
            J_obj_seq=J_obj_seq, J_prot_0=J_prot_0, J_NL_basis=None,
            tau_cum=0.05, R_tot=1.0, eta_0=0.1, L_lip=0.0, delta_req=0.2, gamma_0=1.0,
        )
        self.assertTrue(tr_l0["T_max_ctrl_unbounded"])
        self.assertEqual(tr_l0["T_max_budget"], 2)
        self.assertEqual(tr_l0["consolidation_triggered_at_step"], 3)


class TestTrack6AdversarialRegression(unittest.TestCase):
    """Track 6 empirical probes: rank-deficient J_keep, high L_eff, delta_max_opt & SOCP soundness."""

    def tearDown(self) -> None:
        check_memory_budget(200.0)

    def test_t6_random_polytope_rank_deficient_high_curv_and_delta_max_opt(self) -> None:
        rng = np.random.default_rng(20270102)
        for trial in range(15):
            G_grp = int(rng.integers(3, 6))
            dims = [int(rng.integers(1, 4)) for _ in range(G_grp)]
            p_tot = sum(dims)
            groups: List[List[int]] = []
            off = 0
            for d in dims:
                groups.append(list(range(off, off + d)))
                off += d

            g_target = rng.normal(size=p_tot)
            m_prot = int(rng.integers(2, 5))
            J_keep = rng.normal(size=(m_prot, p_tot))
            if m_prot >= 3:
                J_keep[-1] = 0.5 * J_keep[0] - 0.3 * J_keep[1]  # explicit rank deficiency
            m_NL = int(rng.integers(1, min(3, p_tot)))
            J_NL = rng.normal(size=(m_NL, p_tot))
            L_eff = float(rng.choice([0.5, 2.0, 8.0]))
            tau_reg = float(rng.uniform(0.05, 0.3))
            delta_req = float(rng.uniform(0.2, 1.0))
            R_ball = 2.0

            sub = list(range(min(2, G_grp)))
            cap = compute_subset_impossibility_bound(g_target, J_keep, groups, sub, L_eff, tau_reg, delta_req, J_NL=J_NL, R_ball=R_ball)
            idx_S = np.concatenate([np.array(groups[j]) for j in sub])
            Q_S = orthonormal_nullspace_basis(J_NL[:, idx_S], len(idx_S))
            if Q_S.shape[1] > 0:
                for _ in range(60):
                    z = rng.normal(size=Q_S.shape[1])
                    z = z / max(1e-12, float(np.linalg.norm(z))) * (rng.uniform(0.0, 1.0) * R_ball)
                    dt_S = Q_S @ z
                    n2 = float(np.dot(dt_S, dt_S))
                    gain_s = float(np.dot(g_target[idx_S], dt_S)) - 0.5 * L_eff * n2
                    marg_s = (J_keep[:, idx_S] @ dt_S) - 0.5 * L_eff * n2 + tau_reg
                    if np.all(marg_s >= -1e-12) and cap["delta_max_sound"] is not None:
                        self.assertLessEqual(gain_s, cap["delta_max_sound"] + 1e-6)
                    gain_o = float(np.dot(g_target[idx_S], dt_S)) + 0.5 * L_eff * n2
                    marg_o = (J_keep[:, idx_S] @ dt_S) + 0.5 * L_eff * n2 + tau_reg
                    if np.all(marg_o >= -1e-12) and cap["delta_max_opt"] is not None:
                        self.assertLessEqual(gain_o, cap["delta_max_opt"] + 1e-6)

            fark = certify_farkas_forbidden_group(g_target, J_keep, groups, sub, J_NL=J_NL, L_eff=L_eff, tau_reg=tau_reg, delta_req=delta_req)
            if fark["is_forbidden_linear"] and Q_S.shape[1] > 0:
                for _ in range(40):
                    z = rng.normal(size=Q_S.shape[1])
                    dt_S = Q_S @ z
                    if np.all(J_keep[:, idx_S] @ dt_S >= -1e-12):
                        self.assertLessEqual(float(np.dot(g_target[idx_S], dt_S)), 1e-7)

            sol = solve_group_sparse_safe_socp(g_target, J_keep, groups, L_eff, tau_reg, delta_req, J_NL=J_NL)
            if sol["feasible"]:
                dt = np.asarray(sol["delta_theta"], dtype=float)
                n2 = float(np.dot(dt, dt))
                tg = float(np.dot(g_target, dt)) - 0.5 * L_eff * n2
                km = float(np.min((J_keep @ dt) - 0.5 * L_eff * n2 + tau_reg))
                nl = float(np.linalg.norm(J_NL @ dt))
                self.assertGreaterEqual(tg, delta_req - 1e-6, msg=f"trial={trial} target gain failed")
                self.assertGreaterEqual(km, -1e-6, msg=f"trial={trial} keep margin failed")
                self.assertLess(nl, 1e-9, msg=f"trial={trial} NL drift failed")


if __name__ == "__main__":
    unittest.main()
