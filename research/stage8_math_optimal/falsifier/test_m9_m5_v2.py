"""
Adversarial numerical falsification suite for Track A Cluster beta:
M9_M5_DRAFT.md v2 (ref #52).
Pure CPU (numpy, scipy). Deterministic & reproducible.
"""
import json
import math
import os
import time
import numpy as np
from scipy import integrate, optimize, special, stats

OUT_JSON = os.path.join(os.path.dirname(os.path.abspath(__file__)), "report_m9_m5_v2.json")


def normal_cdf(x):
    return 0.5 * special.erfc(-np.asarray(x, dtype=float) / math.sqrt(2.0))


def gh_nodes_weights(n=120):
    """Gauss-Hermite nodes/weights for E[f(G)], G ~ N(0, 1)."""
    x, w = np.polynomial.hermite.hermgauss(n)
    return x * math.sqrt(2.0), w / math.sqrt(math.pi)


# ---------------------------------------------------------------------------
# 1. Line 108 exact N_cal factor 4 under CN(0, 2 sigma^2 I_K) (v2.1 patched)
# ---------------------------------------------------------------------------
def test_m9_1_line108_Ncal():
    rng = np.random.default_rng(103)
    violations = 0
    cases = []
    for K in [1, 4]:
        for sigma in [0.5, 1.0, 2.0]:
            for delta in [0.01, 0.05, 0.10]:
                mu1 = np.zeros(K, dtype=np.complex128)
                mu2 = np.zeros(K, dtype=np.complex128)
                mu2[0] = 0.7 + 0.5j
                if K > 1:
                    mu2[1] = -0.3 + 0.4j
                d2 = float(np.sum(np.abs(mu2 - mu1) ** 2))
                z = float(stats.norm.ppf(1.0 - delta))
                n_exact = math.ceil(4.0 * sigma**2 * z**2 / d2)
                err_at_4 = float(normal_cdf(-math.sqrt(n_exact) * math.sqrt(d2) / (2.0 * sigma)))
                err_at_4_minus_1 = (
                    float(normal_cdf(-math.sqrt(n_exact - 1) * math.sqrt(d2) / (2.0 * sigma)))
                    if n_exact > 1
                    else 0.5
                )
                # Verify n_exact attains <= delta and n_exact - 1 strictly exceeds delta
                ok = (err_at_4 <= delta + 1e-12) and (err_at_4_minus_1 > delta - 1e-12)
                if not ok:
                    violations += 1
                cases.append(
                    {
                        "K": K,
                        "sigma": sigma,
                        "delta": delta,
                        "d2": d2,
                        "N_cal_v21": n_exact,
                        "err_at_N": err_at_4,
                        "err_at_N_minus_1": err_at_4_minus_1,
                    }
                )
    # Monte Carlo confirmation on K=4, sigma=1.0, delta=0.05
    K, sigma, delta = 4, 1.0, 0.05
    mu1 = np.zeros(K, dtype=np.complex128)
    mu2 = np.array([0.7 + 0.5j, -0.3 + 0.4j, 0.0, 0.0])
    d2 = float(np.sum(np.abs(mu2 - mu1) ** 2))
    z = float(stats.norm.ppf(1.0 - delta))
    n4 = math.ceil(4.0 * sigma**2 * z**2 / d2)
    M = 200000
    re = rng.normal(0.0, sigma / math.sqrt(n4), size=(M, K))
    im = rng.normal(0.0, sigma / math.sqrt(n4), size=(M, K))
    ybar = mu1[None, :] + re + 1j * im
    dist1 = np.sum(np.abs(ybar - mu1[None, :]) ** 2, axis=1)
    dist2 = np.sum(np.abs(ybar - mu2[None, :]) ** 2, axis=1)
    mc_err_n4 = float(np.mean(dist2 < dist1))

    return {
        "test": "M9.1(5) line 108 exact N_cal factor 4 under CN(0, 2 sigma^2 I_K) (v2.1)",
        "violations": violations,
        "total_cases": len(cases),
        "mc_verify_K4_sigma1_delta005": {
            "N_cal_v21": n4,
            "exact_err_at_N": float(normal_cdf(-math.sqrt(n4 * d2) / (2.0 * sigma))),
            "mc_err_at_N": mc_err_n4,
            "delta": delta,
        },
        "witness_K1_sigma1_delta005": cases[4],
        "status": "PASS" if violations == 0 else "FAIL",
    }


# ---------------------------------------------------------------------------
# 2. Thm M9.1(5) exact QPSK all-order curve, Lean target #15 sign check,
#    BPSK 2D curved manifold, off-eq O(||theta||), single-pilot (df*T)^-2 blowup
# ---------------------------------------------------------------------------
def o_nl(theta, t, w, phi0, s):
    alpha, phi_p, w_cfo, tau_g, dphi_sym, gr, gi = theta
    gamma = gr + 1j * gi
    phase = phi0 + phi_p + w_cfo * t - tau_g * w + dphi_sym * s
    z = np.exp(alpha + 1j * phase)
    return z + gamma * np.conj(z)


def test_m9_1_part5_nonlinear_and_lean15():
    # (a) Exact QPSK K=4 all-order nonlinear curve
    t = np.array([0.0, 1.0, 2.0, 0.0])
    w = np.array([0.0, 0.0, 0.0, 1.5])
    s = np.array([0.0, 0.0, 1.0, 0.0])
    phi0 = np.array([0.0, math.pi / 2.0, math.pi, 3.0 * math.pi / 2.0])
    D = np.column_stack([np.ones(4), t, -w, s])
    assert abs(np.linalg.det(D)) > 1e-6
    c = np.cos(2.0 * phi0)  # [+1, -1, +1, -1]
    y_ref = np.exp(1j * phi0)

    max_curve_err = 0.0
    gs = np.linspace(-0.95, 0.95, 191)
    for g in gs:
        alpha = math.log(math.sqrt(1.0 + g * g) / (1.0 - g * g))
        beta = np.linalg.solve(D, -c * math.atan(g))
        theta = np.array([alpha, beta[0], beta[1], beta[2], beta[3], 0.0, g])
        err = float(np.max(np.abs(o_nl(theta, t, w, phi0, s) - y_ref)))
        if err > max_curve_err:
            max_curve_err = err

    # (b) Line 288 Lean target #15 (v2.1 patched): (u, v) -> (1, 0) and (v, u) -> (0, 1)
    lean15_max_uv_err = 0.0
    lean15_max_vu_err = 0.0
    for g in np.linspace(-0.95, 0.95, 191):
        u = 1.0 / math.sqrt(1.0 + g * g)
        v = -g / math.sqrt(1.0 + g * g)
        gain = math.sqrt(1.0 + g * g) / (1.0 - g * g)
        z_uv = gain * (u + 1j * v)
        out_uv = z_uv + 1j * g * np.conj(z_uv)
        z_vu = gain * (v + 1j * u)
        out_vu = z_vu + 1j * g * np.conj(z_vu)
        lean15_max_uv_err = max(lean15_max_uv_err, float(abs(out_uv - 1.0)))
        lean15_max_vu_err = max(lean15_max_vu_err, float(abs(out_vu - 1j)))

    # (c) BPSK 2D nonlinear manifold check
    phi0_bpsk = np.array([0.0, math.pi, 0.0, math.pi, 0.0])
    t_b = np.array([0.0, 0.5, 1.0, 1.5, 2.0])
    w_b = np.array([0.0, 1.0, 2.0, 0.5, 1.5])
    s_b = np.array([0.0, 0.0, 1.0, 1.0, 1.0])
    c0 = 1.25 * np.exp(0.3j)
    max_bpsk_err = 0.0
    for alpha in [-0.3, 0.0, 0.4]:
        for phi_p in [-0.7, 0.2, 1.1]:
            # Solve e^alpha (e^{i phi_p} + gamma e^{-i phi_p}) = c0
            gamma = (c0 * math.exp(-alpha) - np.exp(1j * phi_p)) * np.exp(1j * phi_p)
            theta = np.array([alpha, phi_p, 0.0, 0.0, 0.0, gamma.real, gamma.imag])
            y = o_nl(theta, t_b, w_b, phi0_bpsk, s_b)
            target = c0 * np.exp(1j * phi0_bpsk)
            max_bpsk_err = max(max_bpsk_err, float(np.max(np.abs(y - target))))

    # (d) Off-equilibrium rank 7 with sigma_min = O(||theta||)
    def jac_real(theta, t_v, w_v, phi0_v, s_v, eps=1e-7):
        y0 = o_nl(theta, t_v, w_v, phi0_v, s_v)
        J = np.zeros((2 * len(t_v), 7))
        for j in range(7):
            d = np.zeros(7)
            d[j] = eps
            yp = o_nl(theta + d, t_v, w_v, phi0_v, s_v)
            ym = o_nl(theta - d, t_v, w_v, phi0_v, s_v)
            dy = (yp - ym) / (2.0 * eps)
            J[0::2, j] = dy.real
            J[1::2, j] = dy.imag
        return J

    direction = np.array([0.1, 0.2, 0.7, 0.5, 0.6, 0.15, -0.25])
    direction = direction / np.linalg.norm(direction)
    sv_ratios = []
    for scale in [1e-1, 1e-2, 1e-3, 1e-4]:
        sv = np.linalg.svd(jac_real(scale * direction, t, w, phi0, s), compute_uv=False)
        sv_ratios.append({"scale": scale, "sv7": float(sv[-1]), "sv7_over_scale": float(sv[-1] / scale)})

    # (e) Single-pilot window small CFO blowup (df * T_win)^-2 on 5 params (w_cfo, phi_p, alpha, gr, gi)
    M_pts = 64
    t_win = np.linspace(0.0, 1.0, M_pts)  # T_win = 1
    w_zero = np.zeros(M_pts)
    s_zero = np.zeros(M_pts)
    phi0_zero = np.zeros(M_pts)
    cfo_blowup = []
    for df in [1e-1, 3e-2, 1e-2, 3e-3, 1e-3]:
        theta = np.array([0.0, 0.2, 2.0 * math.pi * df, 0.0, 0.0, 0.05, -0.03])
        J_full = jac_real(theta, t_win, w_zero, phi0_zero, s_zero)
        # 5 params: alpha (0), phi_p (1), w_cfo (2), gr (5), gi (6)
        J5 = J_full[:, [0, 1, 2, 5, 6]]
        sv5 = np.linalg.svd(J5, compute_uv=False)
        cfo_blowup.append(
            {
                "df_T": df,
                "sv5": float(sv5[-1]),
                "sv5_over_df2": float(sv5[-1] / (df**2)),
                "crlb_std_max_times_df2": float((1.0 / sv5[-1]) * (df**2)),
            }
        )
    # Fit power-law slope of log(sv5) vs log(df)
    dfs = np.array([x["df_T"] for x in cfo_blowup])
    sv5s = np.array([x["sv5"] for x in cfo_blowup])
    slope_sv5 = float(np.polyfit(np.log(dfs), np.log(sv5s), 1)[0])

    lean15_ok = (lean15_max_uv_err < 1e-13) and (lean15_max_vu_err < 1e-13)
    return {
        "test": "M9.1(5) QPSK exact nonlinear curve, Lean#15 (v,u) map (v2.1), BPSK manifold, off-eq & CFO blowup",
        "qpsk_max_curve_err": max_curve_err,
        "bpsk_2d_max_err": max_bpsk_err,
        "lean15_line288_max_uv_err": lean15_max_uv_err,
        "lean15_line288_max_vu_err": lean15_max_vu_err,
        "off_eq_sv7_scaling": sv_ratios,
        "single_pilot_sv5_power_law_slope": slope_sv5,
        "single_pilot_cfo_table": cfo_blowup,
        "status": "PASS" if (lean15_ok and max_curve_err < 1e-12 and max_bpsk_err < 1e-12) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 3. Thm M9.1(6) Exact Rank-1 Optimal k-Probe Fisher Allocation (incl. singular F)
# ---------------------------------------------------------------------------
def test_m9_1_part6_rank1_fisher():
    rng = np.random.default_rng(916)
    max_id_err = 0.0
    max_eq_err = 0.0
    adv_violations = 0
    total_adv = 0

    for d in [3, 6]:
        for rank_F in [0, 1, d // 2, d]:
            if rank_F == 0:
                F = np.zeros((d, d))
            else:
                A = rng.normal(size=(rank_F, d))
                F = A.T @ A
            for k in [1, 3, 10]:
                v = rng.normal(size=d)
                v = v / np.linalg.norm(v)
                z = np.linalg.solve(F + k * np.eye(d), v)
                a_star = z / np.linalg.norm(z)
                G_star = k * np.outer(a_star, a_star)
                # Verify (F + G_star) z == v
                eq_err = float(np.linalg.norm((F + G_star) @ z - v))
                max_eq_err = max(max_eq_err, eq_err)
                # Verify v^T (F + G_star)^+ v == v^T (F + k I)^-1 v
                r_star = float(v @ z)
                pinv_FG = np.linalg.pinv(F + G_star, rcond=1e-12)
                r_rank1 = float(v @ pinv_FG @ v)
                max_id_err = max(max_id_err, abs(r_rank1 - r_star))

                # Adversarial random k-probe allocations G = sum_{t=1}^k a_t a_t^T, ||a_t|| <= 1
                for _ in range(100):
                    total_adv += 1
                    U = rng.normal(size=(k, d))
                    norms = np.linalg.norm(U, axis=1, keepdims=True)
                    U = U / norms * rng.uniform(0.5, 1.0, size=(k, 1))
                    G = U.T @ U
                    FG = F + G
                    # Check if v in range(FG)
                    pinv = np.linalg.pinv(FG, rcond=1e-11)
                    proj_err = np.linalg.norm(FG @ (pinv @ v) - v)
                    if proj_err < 1e-8:
                        r_G = float(v @ pinv @ v)
                        if r_G < r_star - 1e-10:
                            adv_violations += 1

    return {
        "test": "M9.1(6) Rank-1 k-probe Fisher allocation (singular & nonsingular F)",
        "max_linear_eq_err": max_eq_err,
        "max_pinv_identity_err": max_id_err,
        "adversarial_alloc_tested": total_adv,
        "adversarial_violations": adv_violations,
        "status": "PASS" if (max_eq_err < 1e-12 and max_id_err < 1e-11 and adv_violations == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 4. Thm M9.2(1c) All-eta high-probability bound
# ---------------------------------------------------------------------------
def test_m9_2_part1c_all_eta():
    rng = np.random.default_rng(921)
    # (a) Deterministic algebraic kernel check (line 285)
    max_alg_viol = 0.0
    for eta in [0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 5.0, 20.0]:
        for u in [0.0, 0.3, 1.0, 5.0]:
            for s in [-u, u]:
                for b in [0.0, 0.5, 2.0]:
                    for h in [-b, 0.0, b]:
                        for t in [0.0, 0.5, 3.0]:
                            for z in [-t, 0.0, t]:
                                lhs = (s + h) ** 2 - ((1.0 - eta) * s + h - eta * z) ** 2
                                rhs = (
                                    2.0 * eta * u * (u - b)
                                    - eta**2 * u**2
                                    - 2.0 * eta * (abs(1.0 - eta) * u + b) * t
                                    - eta**2 * t**2
                                )
                                if rhs - lhs > max_alg_viol:
                                    max_alg_viol = float(rhs - lhs)

    # (b) Monte Carlo single-realization violation probability check
    mc_results = []
    mc_violations = 0
    M = 200000
    G = rng.normal(size=M)
    for eta in [0.0, 0.5, 1.0, 1.5, 2.0, 5.0]:
        for alpha in [0.01, 0.05, 0.10]:
            for u, b, V in [(2.0, 0.5, 1.0), (1.0, 0.9, 4.0), (0.2, 0.5, 0.25)]:
                t_val = math.sqrt(2.0 * V * math.log(2.0 / alpha))
                rhs = (
                    2.0 * eta * u * (u - b)
                    - eta**2 * u**2
                    - 2.0 * eta * (abs(1.0 - eta) * u + b) * t_val
                    - eta**2 * t_val**2
                )
                # Worst-case h in {-b, +b}
                worst_prob = 0.0
                for h in [-b, b]:
                    z = math.sqrt(V) * G
                    gain = (u + h) ** 2 - ((1.0 - eta) * u + h - eta * z) ** 2
                    p_viol = float(np.mean(gain < rhs - 1e-12))
                    if p_viol > worst_prob:
                        worst_prob = p_viol
                # Allow 4-sigma MC tolerance above alpha
                mc_tol = alpha + 4.0 * math.sqrt(alpha * (1.0 - alpha) / M)
                if worst_prob > mc_tol:
                    mc_violations += 1
                mc_results.append(
                    {"eta": eta, "alpha": alpha, "u": u, "b": b, "V": V, "worst_emp_viol": worst_prob}
                )
    worst_excess = max(r["worst_emp_viol"] - r["alpha"] for r in mc_results)
    return {
        "test": "M9.2(1c) All-eta high-probability bound (|1-eta|u + b fix)",
        "max_algebraic_violation": max_alg_viol,
        "mc_cases": len(mc_results),
        "mc_violations_above_alpha_4sigma": mc_violations,
        "max_emp_minus_alpha": float(worst_excess),
        "status": "PASS" if (max_alg_viol <= 1e-12 and mc_violations == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 5. Thm M9.2(1d) Moments-only soft-thresholding bound (Gaussian, skewed 2-pt, Student-t, opt)
# ---------------------------------------------------------------------------
def soft_thresh(s, t):
    return np.sign(s) * np.maximum(np.abs(s) - t, 0.0)


def test_m9_2_part1d_soft_thresholding():
    gnodes, gweights = gh_nodes_weights(120)
    violations = 0
    min_margin = float("inf")
    worst_case = None

    grid = [
        (u, b, V, t, eta)
        for u in [0.5, 1.5, 4.0]
        for b in [0.0, 0.4 * u, 0.85 * u]
        for V in [0.01, 0.5, 4.0, 25.0]
        for t in [0.1 * u, 0.5 * u, 0.9 * u]
        for eta in [0.1, (u - b) * (u - t) / (u * u + V), 1.5 * (u - b) * (u - t) / (u * u + V)]
    ]

    # (a) Gaussian noise
    for u, b, V, t, eta in grid:
        S = u + math.sqrt(V) * gnodes
        H = eta * soft_thresh(S, t)
        mu_h = float(np.sum(gweights * H))
        m2 = float(np.sum(gweights * H * H))
        exact_wc = 2.0 * u * mu_h - 2.0 * b * abs(mu_h) - m2
        lb = 2.0 * eta * (u - b) * (u - t) - eta**2 * (u**2 + V)
        margin = exact_wc - lb
        if margin < min_margin:
            min_margin = margin
            worst_case = {"law": "Gaussian", "u": u, "b": b, "V": V, "t": t, "eta": eta, "exact": exact_wc, "lb": lb}
        if margin < -1e-11:
            violations += 1

    # (b) Adversarial skewed two-point zero-mean variance-V laws
    for p in [1e-4, 1e-3, 0.01, 0.1, 0.5, 0.9, 0.99, 0.999, 0.9999]:
        x1 = math.sqrt((1.0 - p) / p)
        x2 = -math.sqrt(p / (1.0 - p))
        for u, b, V, t, eta in grid[::3]:
            S = u + math.sqrt(V) * np.array([x1, x2])
            H = eta * soft_thresh(S, t)
            probs = np.array([p, 1.0 - p])
            mu_h = float(np.sum(probs * H))
            m2 = float(np.sum(probs * H * H))
            exact_wc = 2.0 * u * mu_h - 2.0 * b * abs(mu_h) - m2
            lb = 2.0 * eta * (u - b) * (u - t) - eta**2 * (u**2 + V)
            margin = exact_wc - lb
            if margin < min_margin:
                min_margin = margin
                worst_case = {
                    "law": f"TwoPoint(p={p})",
                    "u": u,
                    "b": b,
                    "V": V,
                    "t": t,
                    "eta": eta,
                    "exact": exact_wc,
                    "lb": lb,
                }
            if margin < -1e-11:
                violations += 1

    # (c) Heavy-tail Student-t (df = 2.05, exact variance V)
    df = 2.05
    scale_unit = math.sqrt((df - 2.0) / df)  # so scale_unit * T_df has variance 1
    for u, b, V, t, eta in [(1.5, 0.8, 4.0, 0.5, 0.05), (4.0, 1.0, 10.0, 2.0, 0.2), (0.8, 0.5, 0.5, 0.4, 0.08)]:
        sc = math.sqrt(V) * scale_unit
        # Exact integration via adaptive quad split at +/- t
        def integrand_h(z):
            s = u + sc * z
            return float(eta * soft_thresh(s, t)) * stats.t.pdf(z, df)

        def integrand_h2(z):
            s = u + sc * z
            h = float(eta * soft_thresh(s, t))
            return h * h * stats.t.pdf(z, df)

        p0, p1 = (-t - u) / sc, (t - u) / sc
        # Integrand is identically 0 on [p0, p1]
        mu_l, _ = integrate.quad(integrand_h, -np.inf, p0, epsabs=1e-9, epsrel=1e-9, limit=200)
        mu_r, _ = integrate.quad(integrand_h, p1, np.inf, epsabs=1e-9, epsrel=1e-9, limit=200)
        m2_l, _ = integrate.quad(integrand_h2, -np.inf, p0, epsabs=1e-9, epsrel=1e-9, limit=200)
        m2_r, _ = integrate.quad(integrand_h2, p1, np.inf, epsabs=1e-9, epsrel=1e-9, limit=200)
        mu_h = mu_l + mu_r
        m2 = m2_l + m2_r
        exact_wc = 2.0 * u * mu_h - 2.0 * b * abs(mu_h) - m2
        lb = 2.0 * eta * (u - b) * (u - t) - eta**2 * (u**2 + V)
        margin = exact_wc - lb
        if margin < min_margin:
            min_margin = margin
            worst_case = {"law": f"StudentT(df={df})", "u": u, "b": b, "V": V, "t": t, "eta": eta, "exact": exact_wc, "lb": lb}
        if margin < -1e-8:
            violations += 1

    # (d) Uniform positivity for all u >= u0 > b under claimed eta
    u0_mono_viol = 0
    for b, V, u0, t in [(0.5, 2.0, 1.0, 0.5), (0.0, 10.0, 0.5, 0.2), (2.0, 0.01, 2.1, 1.5)]:
        eta_opt = (u0 - b) * (u0 - t) / (u0**2 + V)
        for u in np.geomspace(u0, 100.0 * u0, 50):
            lb = 2.0 * eta_opt * (u - b) * (u - t) - eta_opt**2 * (u**2 + V)
            if lb <= 0.0:
                u0_mono_viol += 1

    return {
        "test": "M9.2(1d) Moments-only soft-thresholding across Gaussian, skewed 2-pt, Student-t",
        "violations": violations,
        "u0_monotonicity_violations": u0_mono_viol,
        "min_margin_exact_minus_lb": float(min_margin),
        "worst_case": worst_case,
        "status": "PASS" if (violations == 0 and u0_mono_viol == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 6. Thm M9.2(2) & (3) Ridge numerator & 3-tier GLS Loewner hierarchy
# ---------------------------------------------------------------------------
def test_m9_2_ridge_and_3tier():
    rng = np.random.default_rng(923)
    max_ridge_err = 0.0
    for p0 in [0.1, 1.0, 5.0]:
        gammas = np.array([0.0, 0.05, 0.5, 2.0, 10.0])
        c = rng.normal(size=5)
        mu = 1.0 / p0
        lhs = np.sum(c**2 * gammas * (p0 * gammas + 2.0 * p0 * mu - 1.0) / (gammas + mu) ** 2)
        rhs_num = np.sum(c**2 * gammas * (p0 * gammas + 1.0) / (gammas + mu) ** 2)
        rhs_closed = np.sum(c**2 * p0 * (p0 * gammas) / (1.0 + p0 * gammas))
        max_ridge_err = max(max_ridge_err, abs(lhs - rhs_num), abs(lhs - rhs_closed))

    # 3-tier GLS Loewner hierarchy check
    n, dp, dd, dk = 16, 4, 3, 4
    O_phys = rng.normal(size=(n, dp))
    O_dev = rng.normal(size=(n, dd))
    O_pkt = rng.normal(size=(n, dk))
    sigma = 0.7
    G0 = (O_phys.T @ O_phys) / (sigma**2)
    P_pkt_perp = np.eye(n) - O_pkt @ np.linalg.pinv(O_pkt)
    G_same = (O_phys.T @ P_pkt_perp @ O_phys) / (sigma**2)
    O_both = np.hstack([O_pkt, O_dev])
    P_both_perp = np.eye(n) - O_both @ np.linalg.pinv(O_both)
    G_cross = (O_phys.T @ P_both_perp @ O_phys) / (sigma**2)

    S_same = sigma**2 * np.eye(n) + (1e4**2) * (O_pkt @ O_pkt.T)
    S_cross = sigma**2 * np.eye(n) + (1e4**2) * (O_pkt @ O_pkt.T) + (1e4**2) * (O_dev @ O_dev.T)
    G_same_lim = O_phys.T @ np.linalg.solve(S_same, O_phys)
    G_cross_lim = O_phys.T @ np.linalg.solve(S_cross, O_phys)

    loewner_min_eig = float(
        min(
            np.min(np.linalg.eigvalsh(G0 - G_same)),
            np.min(np.linalg.eigvalsh(G_same - G_cross)),
        )
    )
    lim_err_same = float(np.linalg.norm(G_same_lim - G_same))
    lim_err_cross = float(np.linalg.norm(G_cross_lim - G_cross))

    return {
        "test": "M9.2(2)&(3) Ridge numerator & 3-tier GLS Loewner hierarchy",
        "max_ridge_identity_err": float(max_ridge_err),
        "loewner_min_eig": loewner_min_eig,
        "lim_err_same_dev": lim_err_same,
        "lim_err_cross_dev": lim_err_cross,
        "status": "PASS" if (max_ridge_err < 1e-13 and loewner_min_eig > -1e-12 and lim_err_same < 1e-5 and lim_err_cross < 1e-5) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 7. Thm M9.3(2c) Huber-Chernoff Misspecified Posterior Bound — EQUAL & UNEQUAL PRIORS!
# ---------------------------------------------------------------------------
def psi_huber(delta, d2):
    if delta <= 2.0 * d2:
        return (delta * delta) / (4.0 * d2)
    return delta - d2


def exact_posterior_error_2hyp(mu1, mu2, mu_true, sigma, pi1, pi2):
    """Exact E[1 - w_1(Y)] for Y ~ N(mu_true, sigma^2), where m* = 1 (|mu_true - mu1| < |mu_true - mu2|)."""
    # Z = log(pi2/pi1) + ((Y - mu1)^2 - (Y - mu2)^2) / (2 sigma^2)
    #   = log(pi2/pi1) + (2 (mu2 - mu1) Y + mu1^2 - mu2^2) / (2 sigma^2)
    # Let Y = mu_true + sigma * G, G ~ N(0, 1)
    # Z = log(pi2/pi1) + (-(Delta) / (2 sigma^2)) + ((mu2 - mu1) / sigma) * G
    Delta = (mu_true - mu2) ** 2 - (mu_true - mu1) ** 2
    a = (mu2 - mu1) / sigma
    c = math.log(pi2 / pi1) - Delta / (2.0 * sigma**2)
    # E[expit(c + a G)], G ~ N(0,1)
    # Use adaptive quad with split at transition point g0 = -c / a
    g0 = -c / a if abs(a) > 0 else 0.0
    lo = min(-40.0, g0 - 20.0)
    hi = max(40.0, g0 + 20.0)

    def integrand(g):
        z = c + a * g
        return float(special.expit(z)) * math.exp(-0.5 * g * g) / math.sqrt(2.0 * math.pi)

    val, _ = integrate.quad(integrand, lo, hi, points=[g0], epsabs=1e-14, epsrel=1e-12, limit=400)
    return val


def test_m9_3_huber_chernoff():
    # (a) Equal priors across BOTH Voronoi-boundary and far-tail regimes
    eq_cases = [
        ("Voronoi_boundary_#44", 0.0, 1000.0, 499.99, 1.0, 0.5, 0.5),
        ("Voronoi_boundary_tight", 0.0, 100.0, 49.5, 1.0, 0.5, 0.5),
        ("Well_specified", 0.0, 2.0, 0.0, 1.0, 0.5, 0.5),
        ("Far_tail_neg10", 0.0, 1.0, -10.0, 1.0, 0.5, 0.5),
        ("Far_tail_neg50", 0.0, 1.0, -50.0, 1.0, 0.5, 0.5),
        ("Far_tail_exact_boundary_2d2", 0.0, 1.0, -0.5, 0.5, 0.5, 0.5),
    ]
    eq_results = []
    eq_viol = 0
    for name, mu1, mu2, mt, sig, p1, p2 in eq_cases:
        Delta = (mt - mu2) ** 2 - (mt - mu1) ** 2
        d2 = (mu2 - mu1) ** 2
        psi = psi_huber(Delta, d2)
        exact = exact_posterior_error_2hyp(mu1, mu2, mt, sig, p1, p2)
        rhs_draft = (p2 / p1) * math.exp(-psi / (2.0 * sig**2))
        viol = exact > rhs_draft * (1.0 + 1e-12)
        if viol:
            eq_viol += 1
        eq_results.append(
            {"name": name, "Delta": Delta, "d2": d2, "regime": "Delta<=2d2" if Delta <= 2 * d2 else "Delta>2d2", "exact": exact, "rhs_draft": rhs_draft, "ratio": exact / rhs_draft, "violated": viol}
        )

    # (b) UNEQUAL PRIORS — verify BOTH line 183 bounds: inf_{s in [0,1]} and (pi_m/pi_{m*})^{s_m*}!
    uneq_cases = [
        ("Misspec_Voronoi_pi2_1e-4", 0.0, 1000.0, 499.99, 1.0, 0.9999, 0.0001),
        ("Misspec_Voronoi_pi2_1e-2", 0.0, 100.0, 49.9, 1.0, 0.99, 0.01),
        ("WellSpec_d10_pi2_exp-10", 0.0, 10.0, 0.0, 1.0, 1.0 / (1.0 + math.exp(-10.0)), math.exp(-10.0) / (1.0 + math.exp(-10.0))),
        ("WellSpec_d6_pi2_1e-3", 0.0, 6.0, 0.0, 1.0, 0.999, 0.001),
        ("FarTail_pi2_1e-4", 0.0, 1.0, -5.0, 1.0, 0.9999, 0.0001),
        ("LargePi2_100x", 0.0, 10.0, 0.0, 1.0, 0.01, 0.99),
        ("TinyPi2_1e-8_FarTail", 0.0, 1.0, -2.0, 0.5, 1.0 - 1e-8, 1e-8),
        ("HugePi2_1e4_Misspec", 0.0, 10.0, 4.0, 0.5, 1e-4, 1.0 - 1e-4),
    ]
    uneq_results = []
    viol_inf_s = 0
    viol_s_star = 0
    for name, mu1, mu2, mt, sig, p1, p2 in uneq_cases:
        Delta = (mt - mu2) ** 2 - (mt - mu1) ** 2
        d2 = (mu2 - mu1) ** 2
        s_star = min(1.0, Delta / (2.0 * d2))
        psi = psi_huber(Delta, d2)
        exact = exact_posterior_error_2hyp(mu1, mu2, mt, sig, p1, p2)
        rhs_s_star = ((p2 / p1) ** s_star) * math.exp(-psi / (2.0 * sig**2))
        # Exact inf_{s in [0,1]} (p2/p1)^s exp(-(s Delta - s^2 d^2)/(2 sig^2))
        s_full = min(1.0, max(0.0, (Delta - 2.0 * sig**2 * math.log(p2 / p1)) / (2.0 * d2)))
        rhs_inf_s = ((p2 / p1) ** s_full) * math.exp(-(s_full * Delta - (s_full**2) * d2) / (2.0 * sig**2))
        v_inf = exact > rhs_inf_s * (1.0 + 1e-11)
        v_star = (exact > rhs_s_star * (1.0 + 1e-11)) or (rhs_inf_s > rhs_s_star * (1.0 + 1e-11))
        if v_inf:
            viol_inf_s += 1
        if v_star:
            viol_s_star += 1
        uneq_results.append(
            {
                "name": name,
                "s_star": s_star,
                "s_full_opt": s_full,
                "pi2_over_pi1": p2 / p1,
                "exact_E_1_minus_w": exact,
                "rhs_inf_s_v21": rhs_inf_s,
                "rhs_s_star_v21": rhs_s_star,
                "ratio_exact_over_inf": exact / rhs_inf_s if rhs_inf_s > 0 else 0.0,
                "violated": v_inf or v_star,
            }
        )

    # (c) Verify Lean Target #19 kernel: r / (1 + r) <= r^s for all r > 0, s in [0, 1]
    kernel19_viol = 0
    for r in np.geomspace(1e-8, 1e8, 50):
        for s in np.linspace(0.0, 1.0, 21):
            if r / (1.0 + r) > (r**s) + 1e-13:
                kernel19_viol += 1

    return {
        "test": "M9.3(2c) Huber-Chernoff misspecified & well-specified exponent v2.1 (line 183 & Lean #19)",
        "equal_prior_violations": eq_viol,
        "unequal_prior_inf_s_violations": viol_inf_s,
        "unequal_prior_s_star_violations": viol_s_star,
        "lean19_kernel_violations": kernel19_viol,
        "equal_prior_results": eq_results,
        "unequal_prior_results": uneq_results,
        "status": "PASS" if (eq_viol == 0 and viol_inf_s == 0 and viol_s_star == 0 and kernel19_viol == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 8. Thm M5.1(3) 2x sharpened adaptive Hellinger-Le Cam floor
# ---------------------------------------------------------------------------
def test_m5_1_hellinger_lecam():
    gnodes, gweights = gh_nodes_weights(120)
    viol = 0
    min_ratio = float("inf")
    for K in [1, 2, 5]:
        for tau in [0.5, 1.0, 2.0]:
            for sig in [0.5, 1.5, 3.0]:
                # Two points x=0, x'=1, T(x)=x, Q0 = N(x, tau^2), Pfut = N(x, sig^2)
                # Total SNR^2 = 1/tau^2 + K/sig^2
                snr = math.sqrt(1.0 / tau**2 + K / sig**2)
                theta = snr / 2.0
                # Exact 2-point symmetric Bayes MMSE = (1/4) E[sech^2(theta*(theta + G))]
                mmse = 0.25 * float(np.sum(gweights / np.cosh(theta * (theta + gnodes)) ** 2))
                alpha0 = math.exp(-1.0 / (8.0 * tau**2))
                alpha_fut = math.exp(-1.0 / (8.0 * sig**2))
                alpha_tot = alpha0 * (alpha_fut**K)
                lb_tight = 0.25 * (1.0 - math.sqrt(max(0.0, 1.0 - alpha_tot**2)))
                lb_quad = 0.125 * (alpha_tot**2)
                if mmse < lb_tight - 1e-12 or lb_tight < lb_quad - 1e-12:
                    viol += 1
                min_ratio = min(min_ratio, mmse / lb_tight)
    return {
        "test": "M5.1(3) 2x sharpened adaptive Bhattacharyya-Le Cam floor",
        "violations": viol,
        "min_mmse_over_tight_lb": float(min_ratio),
        "status": "PASS" if viol == 0 else "FAIL",
    }


# ---------------------------------------------------------------------------
# 9. Thm M5.2(1i) Tilted-prior cell-Fisher identity vs false P_X weighting
# ---------------------------------------------------------------------------
def test_m5_2_tilted_cell_fisher():
    # X on [0,1] with skewed p_X(x) concentrated on cell 1 (which has high I(Q_{X|M=1})),
    # phi0(x)=x, tau=0.25, 2-cell deterministic threshold encoder: M=1 if W < 0.25 else M=2
    tau = 0.25
    thresh = 0.25
    u, w = np.polynomial.legendre.leggauss(400)
    x = 0.5 * (u + 1.0)
    dx = 0.5 * w

    # Strongly left-skewed density p_X(x) = 0.05 + 9.5 * (1 - x)^9 (integrates to 0.05 + 0.95 = 1.0, c0=0.05, c1=9.55)
    pX = 0.05 + 9.5 * (1.0 - x) ** 9
    q0 = 2.0 * np.sin(math.pi * x) ** 2
    q0_p = 4.0 * math.pi * np.sin(math.pi * x) * np.cos(math.pi * x)

    z = (thresh - x) / tau
    h1 = normal_cdf(z)
    h2 = normal_cdf(-z)
    h1_p = -(1.0 / (tau * math.sqrt(2.0 * math.pi))) * np.exp(-0.5 * z * z)
    h2_p = -h1_p

    Q_m = [float(np.sum(dx * q0 * h1)), float(np.sum(dx * q0 * h2))]
    P_m = [float(np.sum(dx * pX * h1)), float(np.sum(dx * pX * h2))]

    I_Q_cells = []
    for hm, hmp, qm in [(h1, h1_p, Q_m[0]), (h2, h2_p, Q_m[1])]:
        term1 = 8.0 * (math.pi**2) * (np.cos(math.pi * x) ** 2) * hm
        term2 = 2.0 * q0_p * hmp
        term3 = q0 * (hmp**2) / np.maximum(hm, 1e-300)
        I_cell = float(np.sum(dx * (term1 + term2 + term3))) / qm
        I_Q_cells.append(I_cell)

    tilted_sum = Q_m[0] * I_Q_cells[0] + Q_m[1] * I_Q_cells[1]
    px_weighted_sum = P_m[0] * I_Q_cells[0] + P_m[1] * I_Q_cells[1]
    rhs_exact = 4.0 * math.pi**2 + float(
        np.sum(dx * q0 * ((h1_p**2) / np.maximum(h1, 1e-300) + (h2_p**2) / np.maximum(h2, 1e-300)))
    )
    upper_bound = 4.0 * math.pi**2 + 1.0 / (tau**2)

    return {
        "test": "M5.2(1i) Tilted-prior cell-Fisher identity vs false P_X weighting",
        "Q_m": Q_m,
        "P_m": P_m,
        "I_Q_cells": I_Q_cells,
        "tilted_sum": tilted_sum,
        "rhs_exact": rhs_exact,
        "tilted_identity_err": abs(tilted_sum - rhs_exact),
        "upper_bound_4pi2_plus_inv_tau2": upper_bound,
        "tilted_le_upper": tilted_sum <= upper_bound + 1e-10,
        "px_weighted_sum": px_weighted_sum,
        "px_violates_upper_bound": px_weighted_sum > upper_bound,
        "status": "PASS" if (abs(tilted_sum - rhs_exact) < 1e-6 and tilted_sum <= upper_bound + 1e-10 and px_weighted_sum > upper_bound) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 10. Thm M5.2(1iii) Quantile-Pairing lower bound vs Wyner-Ziv & Lloyd-Max codes
# ---------------------------------------------------------------------------
def modulo_lattice_mse(N, s, P):
    """Exact MSE of tau=0 modulo-N lattice quantization of X ~ Unif[0,1] with period P,
    unwrapped by Y = X + s*Z (Z ~ N(0,1)), with optimal clipping to [0,1].
    Within each bin of width d = P/N, midpoint error is U_bin ~ Unif[-d/2, d/2],
    unwrapping chooses nearest lattice point x_hat = x_rep + k*P to Y = X + s*Z.
    Error = x_hat - X = U_bin + P * round((s*Z - U_bin) / P) (ignoring helpful [0,1] clipping,
    so we compute exact expectation with [0,1] grid!).
    """
    # For large N, exact integration over U_bin and Z gives exact interior MSE (and we clip to [0,1] on grid).
    gnodes, gweights = gh_nodes_weights(80)
    # 20-point Gauss-Legendre on [-0.5, 0.5] for normalized bin offset
    lu, lw = np.polynomial.legendre.leggauss(20)
    u_off = 0.5 * lu  # in [-0.5, 0.5]
    u_w = 0.5 * lw
    d = P / N
    # Without boundary clipping (exact for interior):
    # err = d*u_off + P * round((s*Z - d*u_off) / P)
    err = d * u_off[:, None] + P * np.round((s * gnodes[None, :] - d * u_off[:, None]) / P)
    mse_unclipped = float(np.sum(u_w[:, None] * gweights[None, :] * (err**2)))
    # Also compute exact [0, 1]-clipped MSE on a 200-pt grid when N <= 16 (to be sure boundary doesn't beat LB!)
    if N <= 16:
        xs = (np.arange(200) + 0.5) / 200.0
        # bin center in [0, P)
        r = np.mod(xs, P)
        m = np.minimum(N - 1, np.floor(r / d).astype(int))
        rep = (m + 0.5) * d  # representative in [0, P)
        # For each x and noise z, decode nearest rep + k*P to Y = x + s*z, then clip to [0, 1]
        Y = xs[:, None] + s * gnodes[None, :]
        k = np.round((Y - rep[:, None]) / P)
        xhat = np.clip(rep[:, None] + k * P, 0.0, 1.0)
        mse_clipped = float(np.mean(np.sum(gweights[None, :] * (xhat - xs[:, None]) ** 2, axis=1)))
        return min(mse_unclipped, mse_clipped)
    return mse_unclipped


def optimal_n_cell_code_lloyd(N, s, n_grid=200, n_restarts=6, seed=521):
    """Find adversarial (possibly non-contiguous!) measurable N-cell encoder at tau=0
    for X ~ Unif[0,1], Y = X + s*Z via alternating minimization of exact Bayes risk."""
    rng = np.random.default_rng(seed)
    xs = (np.arange(n_grid) + 0.5) / n_grid
    # Discretize Y on [-4s, 1+4s] with 200 nodes for fast exact Bayes decoding
    y_lo, y_hi = -4.5 * s, 1.0 + 4.5 * s
    ny = 180
    ys = np.linspace(y_lo, y_hi, ny)
    dy = ys[1] - ys[0]
    # Likelihood matrix L[i, j] = P(Y = ys[j] | X = xs[i]) * dy
    L = np.exp(-0.5 * ((ys[None, :] - xs[:, None]) / s) ** 2) / (s * math.sqrt(2.0 * math.pi)) * dy
    L = L / np.sum(L, axis=1, keepdims=True)  # exact row normalization

    best_mse = float("inf")
    for r in range(n_restarts):
        if r == 0:
            # Contiguous uniform
            assign = np.floor(xs * N).astype(int)
        elif r == 1:
            # Periodic modulo-N with period ~ 4 s sqrt(1 + ln N)
            P = min(1.0, max(1e-3, 3.5 * s * math.sqrt(1.0 + math.log(max(1, N)))))
            assign = (np.floor(np.mod(xs, P) / (P / N)).astype(int)) % N
        elif r == 2:
            P = min(1.0, max(1e-3, 6.0 * s * math.sqrt(1.0 + math.log(max(1, N)))))
            assign = (np.floor(np.mod(xs, P) / (P / N)).astype(int)) % N
        else:
            assign = rng.integers(0, N, size=n_grid)

        for _ in range(25):
            # Compute optimal Bayes estimator g_m(y) = E[X | M=m, Y=y] and risk R[i, m] = E[(g_m(Y) - x_i)^2 | X=x_i]
            R = np.full((n_grid, N), np.inf)
            for m in range(N):
                idx = np.where(assign == m)[0]
                if len(idx) == 0:
                    continue
                Lm = L[idx, :]  # (|idx|, ny)
                denom = np.sum(Lm, axis=0) + 1e-300
                num = np.sum(Lm * xs[idx, None], axis=0)
                gm = num / denom  # (ny,)
                # Expected squared error for every x_i if assigned to cell m
                R[:, m] = np.sum(L * (gm[None, :] - xs[:, None]) ** 2, axis=1)
            new_assign = np.argmin(R, axis=1)
            mse = float(np.mean(R[np.arange(n_grid), new_assign]))
            if np.array_equal(new_assign, assign):
                break
            assign = new_assign
        best_mse = min(best_mse, mse)
    return best_mse


def test_m5_2_quantile_pairing():
    viol = 0
    min_ratio_wz = float("inf")
    min_ratio_lloyd = float("inf")
    records = []

    for N in [1, 2, 4, 8, 16, 64, 256]:
        for s in [1e-3, 1e-2, 0.05, 0.1, 0.25, 0.5, 1.0, 5.0]:
            Fn = min(1.0, (1.0 + math.log(N)) * s * s) / (N * N)
            lb = Fn / 1200.0
            # Compare against best of: decoder-only MMSE <= min(1/12, s^2), uniform N-bin (1/(12 N^2)), and optimized modulo-N lattice
            cand = [min(1.0 / 12.0, s * s), 1.0 / (12.0 * N * N)]
            if N >= 2:
                # Optimize period P on a grid around s*sqrt(1 + ln N)
                P_base = s * math.sqrt(1.0 + math.log(N))
                for mult in [2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0]:
                    P = min(1.0, mult * P_base)
                    if P > 1e-9:
                        cand.append(modulo_lattice_mse(N, s, P))
            ach_wz = min(cand)
            ratio = ach_wz / lb
            min_ratio_wz = min(min_ratio_wz, ratio)
            if ach_wz < lb - 1e-15:
                viol += 1
            records.append({"N": N, "s": s, "lb": lb, "ach_wz": ach_wz, "ratio_wz_over_lb": ratio})

    # Adversarial arbitrary-partition Lloyd-Max check for small N
    lloyd_records = []
    for N in [1, 2, 4, 8]:
        for s in [0.05, 0.1, 0.25, 0.5, 1.0]:
            Fn = min(1.0, (1.0 + math.log(N)) * s * s) / (N * N)
            lb = Fn / 1200.0
            mse_l = optimal_n_cell_code_lloyd(N, s)
            ratio = mse_l / lb
            min_ratio_lloyd = min(min_ratio_lloyd, ratio)
            if mse_l < lb - 1e-12:
                viol += 1
            lloyd_records.append({"N": N, "s": s, "lb": lb, "lloyd_mse": mse_l, "ratio": ratio})

    return {
        "test": "M5.2(1iii) Quantile-Pairing lower bound (1/1200) F_N(s_-) vs Wyner-Ziv & arbitrary Lloyd-Max",
        "violations": viol,
        "min_ratio_wz_over_lb": float(min_ratio_wz),
        "min_ratio_lloyd_over_lb": float(min_ratio_lloyd),
        "sample_lloyd": lloyd_records[:8],
        "status": "PASS" if viol == 0 else "FAIL",
    }


# ---------------------------------------------------------------------------
# 11. Thm M5.2(3i) (2K0-1)-free fold floor (kappa=6 on K0<=N<2K0, 12 otherwise)
#     against exact contiguous AND adversarial non-contiguous partitions!
# ---------------------------------------------------------------------------
def exact_piecewise_fold_mse(K0, shifts, assign, G):
    """Algebraically EXACT (to 1e-15!) sigma=0 fold MMSE for a piecewise-constant N-cell partition
    assign[0..G-1] on [0,1] (cell m = union of [i/G, (i+1)/G] where assign[i]==m) with shifts a_m.
    Between consecutive breakpoints in r in [0, D], the active set of branches x = a_m + j/K0 +/- r
    in cell m is CONSTANT, so the integrand sum(x_b(r) - mean(r))^2 is a pure quadratic in r,
    integrated EXACTLY by 2-point Gauss-Legendre!
    """
    N = len(shifts)
    D = 1.0 / (2.0 * K0)
    gl_t = np.array([-1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0)])  # 2-pt Gauss-Legendre on [-1, 1]

    # Pre-find boundary points x_b in [0, 1] where assign changes (plus 0 and 1)
    change_idx = np.where(assign[1:] != assign[:-1])[0] + 1
    boundaries = np.concatenate([[0.0], change_idx / float(G), [1.0]])

    total = 0.0
    for m in range(N):
        a = float(shifts[m])
        # Collect all breakpoints r in [0, D] where a + j/K0 +/- r hits any boundary x_b
        # Equivalently, r = dist(x_b - a, (1/K0)Z) in [0, D]
        u_b = np.mod((boundaries - a) * K0, 1.0)
        r_b = np.minimum(u_b, 1.0 - u_b) / K0
        r_pts = np.unique(np.concatenate([[0.0, D], r_b]))
        # Drop tiny duplicate gaps < 1e-14
        keep = np.concatenate([[True], np.diff(r_pts) > 1e-14])
        r_pts = r_pts[keep]
        if len(r_pts) < 2:
            continue

        # Vectorize over all sub-intervals [r_pts[k], r_pts[k+1]]
        r_lo = r_pts[:-1]
        r_hi = r_pts[1:]
        r_mid = 0.5 * (r_lo + r_hi)
        r_half = 0.5 * (r_hi - r_lo)

        j_min = math.floor(-a * K0) - 2
        j_max = math.ceil((1.0 - a) * K0) + 2
        js = np.arange(j_min, j_max + 1)

        # Determine active branches on each sub-interval using midpoint r_mid (guaranteed interior!)
        pts_mid = np.vstack([a + js[:, None] / K0 + r_mid[None, :], a + js[:, None] / K0 - r_mid[None, :]])
        in_unit = (pts_mid > 0.0) & (pts_mid < 1.0)
        idx_mid = np.clip(np.floor(pts_mid * G).astype(int), 0, G - 1)
        active = in_unit & (assign[idx_mid] == m)  # (2*len(js), n_sub)

        # Evaluate integrand at the two Gauss-Legendre nodes per sub-interval
        for sign_gl in gl_t:
            r_eval = r_mid + r_half * sign_gl
            pts = np.vstack([a + js[:, None] / K0 + r_eval[None, :], a + js[:, None] / K0 - r_eval[None, :]])
            counts = np.sum(active, axis=0)
            sums = np.sum(np.where(active, pts, 0.0), axis=0)
            sum_sq = np.sum(np.where(active, pts**2, 0.0), axis=0)
            sse = np.where(counts > 0, sum_sq - (sums**2) / np.maximum(counts, 1), 0.0)
            total += float(np.sum(sse * r_half))  # GL weight is 1.0 on [-1,1], so dx = r_half * 1.0
    return total


def exact_fold_mse_N1(K0, a):
    """Algebraically EXACT sigma=0, N=1 MMSE for X ~ Unif[0,1], Y = cos(2 pi K0 (X - a))."""
    return exact_piecewise_fold_mse(K0, [a], np.zeros(1, dtype=int), 1)


def adversarial_fold_mse_general_N(K0, N, n_restarts=10, seed=523):
    """Adversarially minimize sigma=0 fold MMSE over BOTH shifts a_1..a_N AND arbitrary
    (possibly non-contiguous!) measurable N-cell partitions of [0, 1], evaluated with
    algebraically EXACT (1e-15 precision, zero discretization bias) fiber integration."""
    rng = np.random.default_rng(seed)
    D = 1.0 / (2.0 * K0)
    G = 1200
    xs = (np.arange(G) + 0.5) / G

    best_exact = float("inf")
    best_info = None

    # Exact equal-interval contiguous partitions (monotone half-period centered in each cell)
    assign_eq = np.minimum(N - 1, np.floor(xs * N).astype(int))
    shifts_eq = np.array([(m + 0.5) / N - 0.5 * D for m in range(N)])
    mse_eq = exact_piecewise_fold_mse(K0, shifts_eq, assign_eq, G)
    best_exact = mse_eq
    best_info = {"type": "contiguous_centered", "shifts": shifts_eq.tolist()}

    # Also test turning-point-centered contiguous
    shifts_eq2 = np.array([(m + 0.5) / N for m in range(N)])
    mse_eq2 = exact_piecewise_fold_mse(K0, shifts_eq2, assign_eq, G)
    if mse_eq2 < best_exact:
        best_exact = mse_eq2
        best_info = {"type": "contiguous_turning_centered", "shifts": shifts_eq2.tolist()}

    # Adversarial multi-start alternating minimization over non-contiguous measurable partitions
    B = max(20, min(80, int(G / (4 * max(1, N * K0)))))
    for r in range(n_restarts):
        if r == 0:
            shifts = np.linspace(0.0, 1.0 / K0, N, endpoint=False)
            assign = np.floor(xs * N).astype(int)
        elif r == 1:
            shifts = np.array([(m + 0.5) / N - 0.5 * D for m in range(N)])
            assign = (np.floor(xs * 2 * K0).astype(int)) % N
        elif r == 2:
            shifts = np.zeros(N)
            assign = (np.floor(xs * 2 * K0).astype(int)) % N
        else:
            shifts = rng.uniform(0.0, 1.0 / K0, size=N)
            assign = rng.integers(0, N, size=G)

        bin_idx = np.zeros((N, G), dtype=int)
        for m in range(N):
            u = np.mod((xs - shifts[m]) * K0, 1.0)
            rm = np.minimum(u, 1.0 - u) / K0
            bin_idx[m] = np.minimum(B - 1, np.floor(rm / D * B).astype(int))

        for _ in range(15):
            cost = np.full((N, G), np.inf)
            for m in range(N):
                in_m = assign == m
                if not np.any(in_m):
                    continue
                b_m = bin_idx[m]
                cnt = np.bincount(b_m[in_m], minlength=B)
                sm = np.bincount(b_m[in_m], weights=xs[in_m], minlength=B)
                means = np.where(cnt > 0, sm / np.maximum(cnt, 1), 0.5)
                cost[m] = (xs - means[b_m]) ** 2
            new_assign = np.argmin(cost, axis=0)
            if np.array_equal(new_assign, assign):
                break
            assign = new_assign

        mse_ex = exact_piecewise_fold_mse(K0, shifts, assign, G)
        if mse_ex < best_exact:
            best_exact = mse_ex
            best_info = {"type": f"adversarial_restart_{r}", "shifts": shifts.tolist()}

    return best_exact, best_info


def test_m5_2_part3i_fold_floor():
    viol = 0
    results = []

    # (a) Exact N=1 optimization over shift a in [0, 1/K0] across K0 in (0.5, 10]
    for K0 in [0.6, 0.75, 0.9, 1.0, 1.05, 1.5, 2.0, 2.5, 3.0, 5.0, 10.0]:
        kappa = 6.0 if (K0 <= 1.0 < 2.0 * K0) else 12.0
        lb = (1.0 / kappa) * max(0.0, 1.0 - 1.0 / (2.0 * K0)) ** 3
        # Include exact optimal monotone-centered shift a = 0.5 - 1/(4 K0) alongside dense grid
        a_opt_cand = (0.5 - 0.25 / K0) % (1.0 / K0)
        a_grid = np.concatenate([[a_opt_cand], np.linspace(0.0, 1.0 / K0, 81, endpoint=False)])
        mses = [exact_fold_mse_N1(K0, float(a)) for a in a_grid]
        min_mse = min(mses)
        best_a = float(a_grid[int(np.argmin(mses))])
        if min_mse < lb - 1e-12:
            viol += 1
        results.append(
            {"N": 1, "K0": K0, "kappa": kappa, "lb": lb, "min_mse": min_mse, "ratio": min_mse / lb, "best_a": best_a}
        )

    # (b) General N >= 2 adversarial non-contiguous partition check
    gen_cases = [
        (2, 1.25),
        (2, 1.5),
        (2, 1.75),
        (2, 2.0),
        (2, 2.5),
        (2, 3.0),
        (2, 5.0),
        (3, 2.0),
        (3, 2.5),
        (3, 3.0),
        (3, 4.0),
        (4, 2.5),
        (4, 3.5),
        (4, 4.0),
        (4, 6.0),
    ]
    for N, K0 in gen_cases:
        kappa = 6.0 if (K0 <= N < 2.0 * K0) else 12.0
        lb = (1.0 / (kappa * N * N)) * max(0.0, 1.0 - N / (2.0 * K0)) ** 3
        best_mse, info = adversarial_fold_mse_general_N(K0, N, n_restarts=10, seed=523 + 17 * N + int(10 * K0))
        if best_mse < lb - 1e-12:
            viol += 1
        results.append(
            {
                "N": N,
                "K0": K0,
                "kappa": kappa,
                "lb": lb,
                "min_mse": best_mse,
                "ratio": best_mse / lb,
                "best_type": info["type"],
            }
        )

    # (c) Verify algebraic kernel in line 288: n >= 2 => sum(x_i - xbar)^2 >= (g^2 + (n-2)D^2)/2
    kernel_viol = 0
    for K0 in [1.0, 2.0, 3.0, 5.0]:
        D = 1.0 / (2.0 * K0)
        for r in np.linspace(0.0, D, 41):
            g = 2.0 * min(r, D - r)
            # Construct ordered fiber points spaced alternately by 2r and 2(D-r)
            for start_gap in [2.0 * r, 2.0 * (D - r)]:
                pts = [0.0]
                gaps = [start_gap, 2.0 * D - start_gap]
                for step in range(1, 6):
                    pts.append(pts[-1] + gaps[(step - 1) % 2])
                    n = len(pts)
                    arr = np.array(pts)
                    sse = float(np.sum((arr - np.mean(arr)) ** 2))
                    lb_k = 0.5 * (g * g + (n - 2) * D * D)
                    if sse < lb_k - 1e-12:
                        kernel_viol += 1

    min_ratio_k6 = min(r["ratio"] for r in results if r["kappa"] == 6.0)
    min_ratio_k12 = min(r["ratio"] for r in results if r["kappa"] == 12.0)
    return {
        "test": "M5.2(3i) (2K0-1)-free fold floor (kappa=6 & 12) + adversarial non-contiguous partitions",
        "violations": viol,
        "kernel_violations": kernel_viol,
        "min_ratio_kappa6": float(min_ratio_k6),
        "min_ratio_kappa12": float(min_ratio_k12),
        "exactness_K0_075_N1": [r for r in results if r["N"] == 1 and r["K0"] == 0.75][0],
        "exactness_K0_1_N1": [r for r in results if r["N"] == 1 and r["K0"] == 1.0][0],
        "tightest_kappa12": min([r for r in results if r["kappa"] == 12.0], key=lambda x: x["ratio"]),
        "all_results": results,
        "status": "PASS" if (viol == 0 and kernel_viol == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 12. Thm M5.2(3ii) 2x sharpened cycle-slip floor against exact Bayes MMSE
# ---------------------------------------------------------------------------
def exact_cycle_slip_bayes_mmse(K0, tau, n_r=100, n_gh=100):
    """Exact genie MMSE E[Var(X | W, X mod 1/K0)] for X ~ Unif[0,1], W = X + tau U.
    Strictly lower-bounds ANY shared-action decoder observing Y = cos(2 pi K0 (X - a)) even at b=inf, sigma=0!
    """
    gnodes, gweights = gh_nodes_weights(n_gh)
    rs = (np.arange(n_r) + 0.5) / n_r / K0  # r in [0, 1/K0)
    js = np.arange(K0, dtype=float) / K0  # shifts 0, 1/K0, ..., (K0-1)/K0
    # Wait: for X = r + j/K0, W = X + tau G, posterior over j' in {0..K0-1} depends ONLY on (j' - j) and G!
    # Wait: does Var(X | W, r) even depend on r?!
    # X = r + S where S in {0, 1/K0, ..., (K0-1)/K0} uniformly!
    # W - r = S + tau U! So Var(X | W, r) = Var(S | S + tau U) is INDEPENDENT OF r!!
    total_mmse = 0.0
    for j in range(K0):
        s_true = js[j]
        # W_rel = s_true + tau * gnodes  (shape: n_gh)
        W_rel = s_true + tau * gnodes
        # Log-weights for candidate s_k: - (W_rel - s_k)^2 / (2 tau^2)
        diff = W_rel[None, :] - js[:, None]  # (K0, n_gh)
        logw = -0.5 * (diff / tau) ** 2
        logw -= np.max(logw, axis=0, keepdims=True)
        w = np.exp(logw)
        w /= np.sum(w, axis=0, keepdims=True)
        mean_s = np.sum(w * js[:, None], axis=0)
        var_s = np.sum(w * (js[:, None] - mean_s[None, :]) ** 2, axis=0)
        total_mmse += float(np.sum(gweights * var_s)) / K0
    return total_mmse


def test_m5_2_part3ii_cycle_slip():
    viol = 0
    min_ratio = float("inf")
    tightest = None
    for K0 in [2, 3, 4, 5, 6]:
        for tau in [0.03, 0.05, 0.08, 0.1, 0.15, 0.25, 0.5, 1.0, 2.0, 5.0, 20.0]:
            mmse = exact_cycle_slip_bayes_mmse(K0, tau)
            best_lb = 0.0
            best_m = 1
            for m in range(1, K0):
                h = m / K0
                k_slip = 0.5 if h < 0.5 else 1.0
                lb = k_slip * (h**2) * (1.0 - h) * float(normal_cdf(-h / (2.0 * tau)))
                if lb > best_lb:
                    best_lb = lb
                    best_m = m
            ratio = mmse / best_lb if best_lb > 0 else float("inf")
            if ratio < min_ratio:
                min_ratio = ratio
                tightest = {"K0": K0, "tau": tau, "best_m": best_m, "mmse": mmse, "lb": best_lb, "ratio": ratio}
            if mmse < best_lb * (1.0 - 1e-10):
                viol += 1

    return {
        "test": "M5.2(3ii) 2x sharpened cycle-slip floor vs exact genie Bayes MMSE",
        "violations": viol,
        "min_ratio_mmse_over_lb": float(min_ratio),
        "tightest_case": tightest,
        "status": "PASS" if viol == 0 else "FAIL",
    }


def main():
    t0 = time.time()
    report = {
        "meta": {"draft": "M9_M5_DRAFT.md v2.1 (#59)", "timestamp": time.strftime("%Y-%m-%d %H:%M:%S")},
        "tests": {},
    }
    funcs = [
        ("m9_1_line108_Ncal", test_m9_1_line108_Ncal),
        ("m9_1_part5_nonlinear_and_lean15", test_m9_1_part5_nonlinear_and_lean15),
        ("m9_1_part6_rank1_fisher", test_m9_1_part6_rank1_fisher),
        ("m9_2_part1c_all_eta", test_m9_2_part1c_all_eta),
        ("m9_2_part1d_soft_thresholding", test_m9_2_part1d_soft_thresholding),
        ("m9_2_ridge_and_3tier", test_m9_2_ridge_and_3tier),
        ("m9_3_huber_chernoff", test_m9_3_huber_chernoff),
        ("m5_1_hellinger_lecam", test_m5_1_hellinger_lecam),
        ("m5_2_tilted_cell_fisher", test_m5_2_tilted_cell_fisher),
        ("m5_2_quantile_pairing", test_m5_2_quantile_pairing),
        ("m5_2_part3i_fold_floor", test_m5_2_part3i_fold_floor),
        ("m5_2_part3ii_cycle_slip", test_m5_2_part3ii_cycle_slip),
    ]
    for name, fn in funcs:
        t1 = time.time()
        res = fn()
        res["elapsed_s"] = round(time.time() - t1, 3)
        report["tests"][name] = res
        print(f"[{res['status']:24s}] {name} ({res['elapsed_s']:.2f}s)")

    failed = [k for k, v in report["tests"].items() if v["status"] != "PASS"]
    report["summary"] = {
        "total_tests": len(funcs),
        "passed": len(funcs) - len(failed),
        "failed": failed,
        "overall_verdict": "COUNTEREXAMPLES_FOUND" if failed else "CERTIFIED_PASS",
        "total_elapsed_s": round(time.time() - t0, 3),
    }

    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    print("\n=== SUMMARY ===")
    print(json.dumps(report["summary"], indent=2))
    if failed:
        print("\n=== FAILED TEST DETAILS ===")
        for k in failed:
            print(f"\n--- {k} ---")
            print(json.dumps(report["tests"][k], indent=2))


if __name__ == "__main__":
    main()
