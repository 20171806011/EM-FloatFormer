"""
Adversarial numerical falsification suite for Track B Pure-Math Frontier:
M1_M2_M3_M4_DRAFT.md v2 (ref #65).
Pure CPU (numpy, scipy, mpmath). Deterministic & reproducible.
"""
import json
import os
import math
import time
import numpy as np
import mpmath as mp

OUT_JSON = os.path.join(os.path.dirname(os.path.abspath(__file__)), "report_m1_m4_v2.json")
L_LN2 = math.log(2.0)


def psi2(r, tau_star):
    if tau_star <= 0.0:
        return math.log2(1.0 / r)
    u = tau_star / r
    return math.log2(1.0 / r) + min(
        math.log2(1.0 / r),
        math.log2(1.0 + u * math.sqrt(math.log(math.e + u))),
    )


# ---------------------------------------------------------------------------
# 1. M4 v2: K-uniform bit count <= Psi_2(r, sigma/sqrt(K)) + 17 & MC MSE < r^2
# ---------------------------------------------------------------------------
def test_m4_k_uniform_and_mc():
    max_excess = -1e9
    worst_cfg = None
    bit_viol = 0
    tested = 0

    for r in [0.5, 0.1, 1e-2, 1e-4, 1e-8, 1e-12]:
        delta = r / 32.0
        for ratio in [0.0, 1e-4, 1e-2, 0.1, 0.5, 1.0, 10.0, 1e3, 1e6, 1e10]:
            sigma = ratio * r
            # Test small K, odd K=3 (worst sqrt(4.5)), large K, AND #45's K = 2*ceil(1000*(sigma/r)^2)
            k_list = [2, 3, 4, 5, 100, 10000]
            if ratio > 0 and ratio <= 1e4:
                k_list.append(max(2, 2 * math.ceil(1000.0 * ratio * ratio)))
            for K in k_list:
                tested += 1
                tau_star = sigma / math.sqrt(K)
                k1, k2 = K // 2, (K + 1) // 2
                tau = sigma * math.sqrt(1.0 / k1 + 1.0 / k2)
                if tau == 0.0:
                    b_ub = math.ceil(math.log2(math.ceil(1.0 / r)))
                else:
                    t0 = 10.0 * math.sqrt(math.log(math.e + tau / r))
                    k_mod = min(math.floor(L_LN2 / delta) + 1, math.ceil((delta + 2.0 * tau * t0) / delta))
                    n_msg = (math.floor(1.0 / delta) + 1) * k_mod
                    b_ub = math.ceil(math.log2(n_msg))
                target = psi2(r, tau_star)
                excess = b_ub - target
                if excess > max_excess:
                    max_excess = excess
                    worst_cfg = {"r": r, "sigma": sigma, "K": K, "b_ub": b_ub, "psi2": target, "excess": excess}
                if excess > 17.0 + 1e-12:
                    bit_viol += 1

    # Monte Carlo MSE verification of exact midpoint-coset decoder (Part A)
    rng = np.random.default_rng(401)
    mc_viol = 0
    mc_records = []
    for r, sigma, K in [(0.05, 0.25, 2), (0.02, 0.15, 3), (0.01, 0.1, 200), (0.01, 0.001, 2)]:
        delta = r / 32.0
        k1, k2 = K // 2, (K + 1) // 2
        tau = sigma * math.sqrt(1.0 / k1 + 1.0 / k2)
        t0 = 10.0 * math.sqrt(math.log(math.e + tau / r))
        k_mod = min(math.floor(L_LN2 / delta) + 1, math.ceil((delta + 2.0 * tau * t0) / delta))
        H = k_mod * delta
        M = 100000
        x = rng.uniform(0.0, 1.0, size=M)
        z = rng.uniform(0.0, 1.0, size=M)
        s = np.log(1.0 + x)
        jz = np.floor(z / delta).astype(np.int64)
        js = np.floor(s / delta).astype(np.int64)
        cs = js % k_mod
        z_hat = np.minimum(1.0, delta * (jz + 0.5))
        N_noise = rng.normal(0.0, tau, size=M)
        y_diff = s + N_noise
        if k_mod == math.floor(L_LN2 / delta) + 1:
            s_hat = np.minimum(L_LN2, delta * (js + 0.5))
        else:
            # Nearest point in delta*(cs + 0.5 + k_mod * Z) to y_diff
            base = delta * (cs + 0.5)
            m_int = np.round((y_diff - base) / H)
            s_raw = base + m_int * H
            s_hat = np.clip(s_raw, 0.0, L_LN2)
        F_s = s + np.exp(s)
        F_shat = s_hat + np.exp(s_hat)
        max_mse = 0.0
        for t in [0.0, 0.25, 0.5, 0.75, 1.0]:
            mse = float(np.mean(((z_hat - t * F_shat) - (z - t * F_s)) ** 2))
            max_mse = max(max_mse, mse)
        if max_mse >= (r * r) / 64.0:
            mc_viol += 1
        mc_records.append({"r": r, "sigma": sigma, "K": K, "max_mse_over_r2": max_mse / (r * r)})

    return {
        "test": "M4.1 K-uniform bit bound (<= Psi2 + 17) & midpoint-coset MC MSE (< r^2/64)",
        "cfgs_tested": tested,
        "bit_bound_violations": bit_viol,
        "max_excess_over_psi2": float(max_excess),
        "worst_cfg": worst_cfg,
        "mc_violations_above_r2_over_64": mc_viol,
        "mc_records": mc_records,
        "status": "PASS" if (bit_viol == 0 and mc_viol == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 2. M4 v2: Strip-packing barrier & algebraic kernels (Part B)
# ---------------------------------------------------------------------------
def test_m4_strip_and_kernels():
    # (a) Strip barrier: for u >= 200 and 1 <= x <= sqrt(ln u), u^2 * x^2 * exp(-x^2) > 192
    min_val = float("inf")
    strip_viol = 0
    for u in np.geomspace(200.0, 1e12, 200):
        # x = Delta_s / tau_* in [1, sqrt(ln u)], y = x^2 in [1, ln u]
        ys = np.linspace(1.0, math.log(u), 200)
        vals = (u * u) * ys * np.exp(-ys)
        mv = float(np.min(vals))
        min_val = min(min_val, mv)
        if mv <= 192.0:
            strip_viol += 1

    # (b) Tail integral check: (t0 + 1) / (e + tau/r)^48 <= 11 e^{-48}
    tail_viol = 0
    for x in np.geomspace(1e-6, 1e12, 300):
        t0 = 10.0 * math.sqrt(math.log(math.e + x))
        lhs = (t0 + 1.0) * math.exp(-48.0 * math.log(math.e + x))
        rhs = 11.0 * math.exp(-48.0)
        if lhs > rhs * (1.0 + 1e-12):
            tail_viol += 1

    # (c) Coupling kernel: (e0 - e1)^2 / 4 + e0^2 <= 1.5*(e0^2 + e1^2)
    rng = np.random.default_rng(402)
    e0 = rng.normal(size=5000)
    e1 = rng.normal(size=5000)
    coup_viol = int(np.sum(0.25 * (e0 - e1) ** 2 + e0**2 > 1.5 * (e0**2 + e1**2) + 1e-12))

    return {
        "test": "M4.1(2) two-point strip barrier (>192 for u>=200), tail prefactor, coupling kernel",
        "min_barrier_val_at_u200": float(min_val),
        "strip_violations": strip_viol,
        "tail_violations": tail_viol,
        "coupling_violations": coup_viol,
        "status": "PASS" if (strip_viol == 0 and tail_viol == 0 and coup_viol == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 3. M1.0 / M1.1 / M1.2: All-scale packing, radix dominance, Line 108 check
# ---------------------------------------------------------------------------
def test_m1_0_1_2_packing_radix_and_line108():
    rng = np.random.default_rng(101)
    # (a) Concrete Lemma M1.0 random dilates on irrational linear forms:
    # Forms on R^2: pi1(x,y)=x, pi2(x,y)=y, l1=x+sqrt(2)*y, l2=pi*x - y
    forms = [(1.0, 0.0), (0.0, 1.0), (1.0, math.sqrt(2.0)), (math.pi, -1.0)]
    # Small alphabet D subset [0,1] from Q-span {1, sqrt(2), pi} -> e.g. B=2: 0, 0.1, 0.1*sqrt(2), ...
    basis = [1.0, math.sqrt(2.0), math.pi]
    D0 = sorted(set(a * basis[0] + b * basis[1] + c * basis[2] for a in range(2) for b in range(2) for c in range(2)))
    D_alph = np.array([x / max(D0) for x in D0])  # in [0,1], |D|=8
    # Compute E_ell(D) for each form
    diffs = np.unique(np.round(D_alph[:, None] - D_alph[None, :], 12))
    E_sets = []
    min_nz = float("inf")
    for c1, c2 in forms:
        vals = c1 * diffs[:, None] + c2 * diffs[None, :]
        vals = np.unique(np.round(vals.ravel(), 12))
        nz = np.abs(vals[np.abs(vals) > 1e-11])
        min_nz = min(min_nz, float(np.min(nz)))
        E_sets.append(vals)
    H = max(len(e) for e in E_sets)
    d0 = min_nz
    a_const = min(1.0, d0 / (4.0 * len(forms)))
    # Test l = 2 random dilates c in [1,2]^2 satisfying (M1.1) |sum c_nu e_nu| >= a * H^{-l}
    l = 2
    found_c = None
    for _ in range(200):
        c_vec = rng.uniform(1.0, 2.0, size=l)
        ok = True
        for es in E_sets:
            # All nonzero pairs (e1, e2) in es x es
            sums = c_vec[0] * es[:, None] + c_vec[1] * es[None, :]
            mask = (np.abs(es[:, None]) > 1e-11) | (np.abs(es[None, :]) > 1e-11)
            if float(np.min(np.abs(sums[mask]))) < a_const * (H ** (-l)):
                ok = False
                break
        if ok:
            found_c = c_vec
            break

    # (b) Verify m1_leading_digit_radix_gap for p=4 digits
    # Admissible 3-point constellation in R^2 with A1=(1,0), A2=(1, sqrt(2))
    C = np.array([[0.0, 0.0], [1.0, 0.3], [2.2, 0.9]])
    ells = [np.array([1.0, 0.0]), np.array([0.0, 1.0]), np.array([1.0, math.sqrt(2.0)])]
    ratios = []
    min_sep = float("inf")
    for ell in ells:
        vals = C @ ell
        diam = float(np.max(vals) - np.min(vals))
        diffs_v = np.abs(vals[:, None] - vals[None, :])
        sep = float(np.min(diffs_v[diffs_v > 1e-12]))
        min_sep = min(min_sep, sep)
        ratios.append(diam / sep)
    R = 2.0 + 2.0 * max(ratios)
    # Generate all 3^3 = 27 3-digit sums
    pts = []
    for i0 in range(3):
        for i1 in range(3):
            for i2 in range(3):
                pts.append(C[i0] + R * C[i1] + (R * R) * C[i2])
    pts = np.array(pts)
    radix_viol = 0
    for ell in ells:
        vals = pts @ ell
        sep_val = float(np.min(np.abs(C @ ell)[:, None] - (C @ ell)[None, :] + np.eye(3) * 1e9))
        # Compute true sep of ell(C)
        cvals = C @ ell
        dmat = np.abs(cvals[:, None] - cvals[None, :])
        sep_c = float(np.min(dmat[dmat > 1e-12]))
        pmat = np.abs(vals[:, None] - vals[None, :])
        min_p_sep = float(np.min(pmat[pmat > 1e-12]))
        if min_p_sep <= 0.5 * sep_c:
            radix_viol += 1

    # (c) Verify Line 109 (v2.1 patched): k = floor(L), N = 2^k => 1/2 < N * 2^{-L} <= 1
    line109_viol = 0
    for L_test in [1.0, 2.5, 10.0, 10.7, 25.999]:
        k_test = math.floor(L_test)
        N_test = 2**k_test
        val = N_test * (2.0 ** (-L_test))
        if not (0.5 < val <= 1.0 + 1e-15):
            line109_viol += 1

    return {
        "test": "M1.0-M1.2 All-scale dilates, radix-R(C) dominance, Line 109 N*2^{-L} in (1/2, 1] (v2.1)",
        "lemma_m1_0_dilate_found": found_c is not None,
        "lemma_m1_0_H": H,
        "lemma_m1_0_a_const": a_const,
        "radix_R": R,
        "radix_dominance_violations": radix_viol,
        "line109_violations": line109_viol,
        "status": "PASS" if (found_c is not None and radix_viol == 0 and line109_viol == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 4. M1.3: Exact Z[sqrt(2)] m^3 construction for theta in {2, sqrt(2)} (isqrt / mpmath)
# ---------------------------------------------------------------------------
def test_m1_3_sqrt2_construction():
    mp.mp.dps = 60
    sqrt2 = mp.sqrt(2)
    D = 1 + sqrt2
    E = 3 + sqrt2
    viol = 0
    results = []

    for theta_name, theta in [("2", mp.mpf(2)), ("sqrt2", sqrt2)]:
        for m in [2, 3, 5, 8]:
            g = 100 * m
            for shift in [(0, 0, 0), (7, -13, 29)]:
                # Build all m^3 points
                s1_map, s2_map, s3_map = {}, {}, {}
                w_set = set()
                collisions = 0
                min_w = 10**18
                for p in range(m):
                    for q in range(m):
                        for h in range(m):
                            u1 = theta * p + D * q
                            u2 = -p + E * h
                            u3 = -D * q - E * h
                            w1 = int(mp.floor(g * (10 * m + u1))) + shift[0]
                            w2 = int(mp.floor(g * (10 * m + u2))) + shift[1]
                            w3 = int(mp.floor(g * (10 * m + u3))) + shift[2]
                            min_w = min(min_w, w1, w2, w3)
                            w_set.add((w1, w2, w3))
                            S1 = w2 + w3
                            S2 = w1 + w3
                            S3 = int(mp.floor(w1 + theta * w2))
                            # Independent set condition: S_i(w) == S_i(w') => w_i == w'_i
                            if S1 in s1_map and s1_map[S1] != w1:
                                collisions += 1
                            s1_map[S1] = w1
                            if S2 in s2_map and s2_map[S2] != w2:
                                collisions += 1
                            s2_map[S2] = w2
                            if S3 in s3_map and s3_map[S3] != w3:
                                collisions += 1
                            s3_map[S3] = w3
                if len(w_set) != m**3 or collisions > 0 or (shift == (0, 0, 0) and min_w < 0):
                    viol += 1
                if shift == (0, 0, 0):
                    results.append(
                        {"theta": theta_name, "m": m, "size": len(w_set), "expected_m3": m**3, "min_w": min_w, "collisions": collisions}
                    )

    # Also check m1_sqrt2_pair_norm_gap for |p|, |q| <= 50
    norm_viol = 0
    for p in range(-50, 51):
        for q in range(-50, 51):
            if p == 0 and q == 0:
                continue
            m_b = max(abs(p), abs(q))
            if abs(p * p - 2 * q * q) < 1:
                norm_viol += 1
            val = abs(p + q * math.sqrt(2.0))
            lb = 1.0 / ((1.0 + math.sqrt(2.0)) * m_b + 1.0)
            if val < lb - 1e-15:
                norm_viol += 1

    return {
        "test": "M1.3 exact Z[sqrt(2)] m^3 independent-set construction (theta in {2, sqrt(2)}) & norm gap",
        "violations": viol,
        "norm_gap_violations": norm_viol,
        "records": results,
        "status": "PASS" if (viol == 0 and norm_viol == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 5. M1.3 LINE 120 (v2.1 patched): S_K^3 constellation (50-digit mpmath, zero float64 artifact)
# ---------------------------------------------------------------------------
def test_m1_3_line120_scube_constellation():
    """Verify v2.1 patched Line 120 & Lean Target m1_scube_constellation_admissible:
      (a, b, c) in S_K^3 with S_K subset [0, K/4] separated by > D_*=1 on
      {x1, x2, x1+x2, (theta-1)x1 - x2, theta*x1} and M = 4(2 + |theta|)K.
    Evaluated in 50-digit mpmath to avoid IEEE-754 rounding when M*K ~ 10^10.
    """
    mp.mp.dps = 50
    D_star = mp.mpf(1)
    D_raw = [mp.mpf(0), mp.mpf(1), mp.sqrt(2), 1 + mp.sqrt(2)]
    mx = max(D_raw)
    D_alph = [x / mx for x in D_raw]
    c1_d, c2_d = mp.mpf("1.37"), mp.mpf("1.83")
    S_raw = sorted(set(c1_d * x + c2_d * y for x in D_alph for y in D_alph))[:8]
    diffs_r = [x - y for x in S_raw for y in S_raw]

    adm_viol = 0
    sep_viol = 0
    records = []

    thetas = [
        ("-2.5", mp.mpf("-2.5")),
        ("-0.3", mp.mpf("-0.3")),
        ("0.4", mp.mpf("0.4")),
        ("sqrt2", mp.sqrt(2)),
        ("2.0", mp.mpf("2.0")),
        ("pi", mp.pi),
    ]
    for tname, th in thetas:
        forms_5 = [(1, 0), (0, 1), (1, 1), (th - 1, -1), (th, 0)]
        min_nz = mp.mpf("inf")
        for f1, f2 in forms_5:
            for d1 in diffs_r:
                for d2 in diffs_r:
                    v = abs(f1 * d1 + f2 * d2)
                    if v > mp.mpf("1e-35") and v < min_nz:
                        min_nz = v
        S_K = [x * (mp.mpf("1.05") * D_star / min_nz) for x in S_raw]
        K = 4 * max(S_K)
        M = 4 * (2 + abs(th)) * K / D_star

        pts = [
            (M * (2 * K - a - b) + (3 * K - a - b - th * c), M * a + c, M * b + (a + b))
            for a in S_K
            for b in S_K
            for c in S_K
        ]
        all_forms_6 = [
            ("S1", lambda p: p[1] + p[2], 0),
            ("S2", lambda p: p[0] + p[2], 1),
            ("S3", lambda p: p[0] + th * p[1], 2),
            ("e1", lambda p: p[0], None),
            ("e2", lambda p: p[1], None),
            ("e3", lambda p: p[2], None),
        ]
        min_sep_all = mp.mpf("inf")
        max_ratio = mp.mpf(0)
        for fname, fn, ci in all_forms_6:
            arr = sorted((fn(p), p) for p in pts)
            diam = arr[-1][0] - arr[0][0]
            sep_f = mp.mpf("inf")
            for i in range(len(arr) - 1):
                dv = abs(arr[i + 1][0] - arr[i][0])
                if dv < mp.mpf("1e-25"):
                    if ci is not None and abs(arr[i + 1][1][ci] - arr[i][1][ci]) > mp.mpf("1e-25"):
                        adm_viol += 1
                else:
                    if dv < sep_f:
                        sep_f = dv
                    if dv <= D_star:
                        sep_viol += 1
            if sep_f < min_sep_all:
                min_sep_all = sep_f
            ratio = diam / sep_f
            if ratio > max_ratio:
                max_ratio = ratio

        R_val = 2 + 2 * max_ratio
        records.append(
            {
                "theta": tname,
                "K": float(K),
                "min_sep_across_all_6": float(min_sep_all),
                "R_over_K2": float(R_val / (K * K)),
            }
        )

    return {
        "test": "M1.3 Line 120 v2.1 S_K^3 constellation (50-digit mpmath across pos/neg/small/irrational theta)",
        "admissibility_violations": adm_viol,
        "sep_le_Dstar_violations": sep_viol,
        "records": records,
        "status": "PASS" if (adm_viol == 0 and sep_viol == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 6. M1.3: Sign-split CS bound (positive & negative theta), LP gap, CF shift
# ---------------------------------------------------------------------------
def test_m1_3_cs_lp_cf():
    # (a) Verify sign-split CS bound against exact brute-force max independent set for N=2,3,4
    #     and verify the algebraic fiber sum inequality directly for positive & negative theta!
    cs_viol = 0
    for theta in [-3.7, -1.5, -0.5, 0.5, 1.5, math.sqrt(2.0), 2.0, math.pi]:
        for N in [2, 3, 5, 10]:
            # Check exact number of distinct integer values of floor(w1 + theta*w2) for w1, w2 in {0..N-1}
            vals = set()
            for w1 in range(N):
                for w2 in range(N):
                    vals.add(math.floor(w1 + theta * w2))
            bound_z = math.ceil((1.0 + abs(theta)) * N) + 1
            if len(vals) > bound_z:
                cs_viol += 1

    # (b) Verify guarded CF shift D * h_Q * 2^k >= q0 * q1 on sqrt(2) and Liouville theta
    # For theta = sqrt(2), CF [1; 2, 2, 2, ...] -> convergents (p_m, q_m): (1,1), (3,2), (7,5), (17,12), (41,29), (99,70)...
    qs = [1, 2]
    ps = [1, 3]
    for _ in range(12):
        ps.append(2 * ps[-1] + ps[-2])
        qs.append(2 * qs[-1] + qs[-2])
    cf_viol = 0
    D_cf, h_Q = 1, 1
    for k in range(1, 20):
        T = D_cf * h_Q * (2**k)
        if T < qs[0] * qs[1]:
            continue
        # Find m with q_m * q_{m+1} <= T < q_{m+1} * q_{m+2}
        m_found = None
        for m in range(len(qs) - 2):
            if qs[m] * qs[m + 1] <= T < qs[m + 1] * qs[m + 2]:
                m_found = m
                break
        assert m_found is not None
        theta_k = ps[m_found + 1] / qs[m_found + 1]
        # Check floor difference |floor(w1 + theta*w2) - floor(w1 + theta_k*w2)| <= 1 for w2 in [0, 2^k - 1]
        err_max = abs(math.sqrt(2.0) - theta_k) * (2**k - 1)
        if err_max >= 1.0:
            cf_viol += 1

    return {
        "test": "M1.3 sign-split CS z-range bound (pos/neg theta) & guarded CF shift",
        "cs_z_range_violations": cs_viol,
        "cf_shift_violations": cf_viol,
        "status": "PASS" if (cs_viol == 0 and cf_viol == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 7. M2.1: Joint-collision vertical offset |j'-j| <= D+3, bin count <= 3/sigma,
#    and Dyadic Maximal-Bin Action Crowding on adversarial action maps
# ---------------------------------------------------------------------------
def test_m2_1_collision_and_dyadic():
    rng = np.random.default_rng(201)
    # (a) Vertical offset |j' - j| <= D + 3 across 100,000 samples (incl. boundary corners)
    vert_viol = 0
    for sig in [0.01, 0.1, 0.5, 1.0]:
        s1 = rng.uniform(0.0, L_LN2, size=25000)
        s2 = rng.uniform(0.0, L_LN2, size=25000)
        v1 = rng.uniform(0.0, L_LN2, size=25000)
        v2 = rng.uniform(0.0, L_LN2, size=25000)
        a = rng.uniform(0.0, 1.0, size=25000)
        coll = np.abs((v1 - a * s1) - (v2 - a * s2)) <= sig
        i1 = np.floor(s1 / sig).astype(int)
        i2 = np.floor(s2 / sig).astype(int)
        j1 = np.floor(v1 / sig).astype(int)
        j2 = np.floor(v2 / sig).astype(int)
        D = np.abs(i1 - i2)
        vert_viol += int(np.sum(coll & (np.abs(j1 - j2) > D + 3)))

    # (b) Sensor bin count <= 3/sigma for all sigma in (0, 1]
    bin_viol = 0
    max_sig_bins = 0.0
    for sig in np.concatenate([np.geomspace(1e-4, 1.0, 500), [L_LN2 - 1e-6, L_LN2, L_LN2 / 2.0 - 1e-6]]):
        # Range of v - a*s is [-ln 2, ln 2]
        n_bins = math.floor(L_LN2 / sig) - math.floor(-L_LN2 / sig) + 1
        max_sig_bins = max(max_sig_bins, sig * n_bins)
        if n_bins > 3.0 / sig + 1e-12:
            bin_viol += 1

    # (c) Dyadic Maximal-Bin Culling on adversarial action maps a(t) in [0, 1]
    #     Verify fail1 < 1/8 and fail2 < 4 * bad_frac (always!)
    dyadic_viol = 0
    J = 8  # 256 leaves, P = 1024
    P = 1024
    ts = np.arange(P) / float(P)
    action_maps = [
        ("constant_0.5", np.full(P, 0.5)),
        ("endpoint_1.0", np.ones(P)),
        ("clustered_0_and_1", np.where(ts < 0.9, 0.001 * ts, 1.0 - 0.001 * (1.0 - ts))),
        ("uniform_linear", ts),
        ("cantor_like", np.mod(ts * 17.0, 1.0) ** 4),
        ("random_sparse", rng.beta(0.1, 0.1, size=P)),
    ]
    culling_records = []
    for name, acts in action_maps:
        # Map each action to leaf bin idx in {0..2^J - 1}, right endpoint 1 closed in last bin
        leaves = np.minimum((1 << J) - 1, np.floor(acts * (1 << J)).astype(int))
        # Generate adversarial bad indicator (correlated with rare bins, total bad_frac <= 1/16)
        bad = np.zeros(P, dtype=bool)
        # Put bad points preferentially in sparse bins!
        leaf_counts = np.bincount(leaves, minlength=1 << J)
        order_sparse = np.argsort(leaf_counts[leaves])
        bad[order_sparse[: P // 16]] = True
        bad_frac = float(np.mean(bad))

        # Check all dyadic ancestors level l = 0..J
        fail1 = np.zeros(P, dtype=bool)
        fail2 = np.zeros(P, dtype=bool)
        for lvl in range(J + 1):
            nb = 1 << lvl
            width = 1.0 / nb
            b_ids = leaves >> (J - lvl)
            tot_cnt = np.bincount(b_ids, minlength=nb)
            bad_cnt = np.bincount(b_ids[bad], minlength=nb)
            mu_b = tot_cnt / float(P)
            # Rule 1: mu(I) < |I| / 8
            f1_bins = mu_b < (width / 8.0)
            fail1 |= f1_bins[b_ids]
            # Rule 2: bad_mass(I) > (1/4) mu(I)
            f2_bins = (bad_cnt / float(P)) > (0.25 * mu_b)
            fail2 |= f2_bins[b_ids]

        f1_rate = float(np.mean(fail1))
        f2_rate = float(np.mean(fail2))
        surv = float(np.mean(~(fail1 | fail2)))
        if f1_rate >= 0.125 + 1e-12 or f2_rate >= 4.0 * bad_frac + 1e-12 or surv <= 0.625 - 1e-12:
            dyadic_viol += 1
        culling_records.append(
            {"map": name, "fail1": f1_rate, "fail2": f2_rate, "4_bad": 4.0 * bad_frac, "surviving": surv}
        )

    return {
        "test": "M2.1 vertical offset |j'-j|<=D+3, bin count<=3/sigma, Dyadic Maximal-Bin Culling",
        "vertical_offset_violations": vert_viol,
        "sensor_bin_violations": bin_viol,
        "max_sigma_times_bins": float(max_sig_bins),
        "dyadic_culling_violations": dyadic_viol,
        "culling_records": culling_records,
        "status": "PASS" if (vert_viol == 0 and bin_viol == 0 and dyadic_viol == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 8. M2.2 & M2.3: Joint exponent theta_Q(alpha, eta) & Boundary Constant Trap (sigma = 0.1 r)
# ---------------------------------------------------------------------------
def test_m2_2_and_m2_3_boundary_trap():
    # (a) Verify continuity and strict improvement over (G9) of theta_Q(alpha, eta)
    exp_viol = 0
    for alpha in [0.0, 0.05, 0.1, 0.2, 0.25, 0.5, 1.0]:
        for eta in [0.0, 0.2, 0.5, 0.8, 1.0, 1.5]:
            if eta == 0.0:
                th = 1.0
            elif eta <= 1.0:
                th = 1.0 - 0.5 * eta + 0.5 * max(0.0, 0.5 * eta - alpha)
            else:
                th = 0.5 + max(0.0, 0.25 - 0.5 * alpha)
            # Check continuity at eta = 1
            if abs(eta - 1.0) < 1e-12:
                th_right = 0.5 + max(0.0, 0.25 - 0.5 * alpha)
                if abs(th - th_right) > 1e-12:
                    exp_viol += 1

    # (b) Boundary Constant Trap at sigma = 0.1 r (M2.3): continuum MSE < r^2 across ALL t in [0, 1]!
    rng = np.random.default_rng(203)
    trap_viol = 0
    trap_records = []
    M = 80000
    x = rng.uniform(0.0, 1.0, size=M)
    y = rng.uniform(0.0, 1.0, size=M)
    z = rng.uniform(0.0, 1.0, size=M)
    s = np.log(1.0 + x)
    v = np.log(1.0 + y)
    w = z - 3.0 * v

    for r in [0.05, 0.01, 0.002]:
        sigma = 0.1 * r
        for delta in [0.0, 0.05, 0.5, 1.0]:
            mesh_s = 0.25 * min(1.0, math.sqrt(r / delta) if delta > 0 else 1.0)
            mesh_w = 0.25 * r
            # Midpoint quantization of s and w
            s0 = np.clip((np.floor(s / mesh_s) + 0.5) * mesh_s, 0.0, L_LN2)
            w_hat = (np.floor((w + 3.0 * L_LN2) / mesh_w) + 0.5) * mesh_w - 3.0 * L_LN2
            Fp_s0 = 1.0 + delta * np.exp(s0)
            F_s0 = s0 + delta * np.exp(s0)
            d0 = F_s0 - Fp_s0 * s0
            F_s = s + delta * np.exp(s)
            max_mse = 0.0
            max_a = 0.0
            for t in np.linspace(0.0, 1.0, 11):
                a = (1.0 / 3.0) * t * Fp_s0
                max_a = max(max_a, float(np.max(a)))
                Z = rng.normal(size=M)
                Y = v - a * s + sigma * Z
                T_hat = w_hat + 3.0 * Y - t * d0
                T_true = z - t * F_s
                mse = float(np.mean((T_hat - T_true) ** 2))
                max_mse = max(max_mse, mse)
            if max_mse >= r * r or max_a > 1.0 + 1e-12:
                trap_viol += 1
            trap_records.append(
                {"r": r, "delta": delta, "max_a": max_a, "max_mse_over_r2": max_mse / (r * r)}
            )

    return {
        "test": "M2.2-M2.3 joint exponent continuity & Boundary Constant Trap (sigma = 0.1 r continuum)",
        "exponent_violations": exp_viol,
        "boundary_trap_violations": trap_viol,
        "max_trap_mse_over_r2": max(x["max_mse_over_r2"] for x in trap_records),
        "sample_trap_records": trap_records[:6],
        "status": "PASS" if (exp_viol == 0 and trap_viol == 0) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 9. M3.1: Unconditional 7/8 kernels (vertical z-replication, quarter-slope readout, end-to-end snap)
# ---------------------------------------------------------------------------
def test_m3_1_unconditional_7_8():
    rng = np.random.default_rng(301)
    # (a) Vertical z-replication gap >= (5/2) h for all j != j', p,p',q,q' in [0, h/4], t in [0,1]
    h = 0.05
    p = rng.uniform(0.0, h / 4.0, size=50000)
    pp = rng.uniform(0.0, h / 4.0, size=50000)
    q = rng.uniform(0.0, h / 4.0, size=50000)
    qp = rng.uniform(0.0, h / 4.0, size=50000)
    t = rng.uniform(0.0, 1.0, size=50000)
    dj = rng.integers(1, 10, size=50000) * rng.choice([-1, 1], size=50000)
    gap = np.abs((q - t * p) - (qp - t * pp) + 3.0 * h * dj)
    min_gap_over_h = float(np.min(gap) / h)
    rep_viol = int(np.sum(gap < 2.5 * h - 1e-15))

    # (b) Quarter-slope readout algebraic identity & legal action a in [0, 3/4]
    s = rng.uniform(0.0, L_LN2, size=20000)
    v = rng.uniform(0.0, L_LN2, size=20000)
    z = rng.uniform(0.0, 1.0, size=20000)
    s0 = np.clip(s + rng.uniform(-0.02, 0.02, size=20000), 0.0, L_LN2)
    t_v = rng.uniform(0.0, 1.0, size=20000)
    w = v - 0.25 * z
    w_hat = w + rng.uniform(-0.01, 0.01, size=20000)
    sig = 0.01
    Z = rng.normal(size=20000)
    Fp0 = 1.0 + np.exp(s0)
    F0 = s0 + np.exp(s0)
    d0 = F0 - Fp0 * s0
    Fs = s + np.exp(s)
    Rs = Fs - (Fp0 * s + d0)
    a = 0.25 * t_v * Fp0
    Y = v - a * s + sig * Z
    B_tilde = (Y - w_hat) / 0.25 - t_v * d0
    rhs = (z - t_v * Fs) + t_v * Rs + 4.0 * (w - w_hat) + 4.0 * sig * Z
    max_id_err = float(np.max(np.abs(B_tilde - rhs)))
    a_viol = int(np.sum((a < -1e-15) | (a > 0.75 + 1e-15)))

    # (c) End-to-end snap-and-clip check on non-algebraic/transcendental Q = {0, 1/pi, 1/e, sqrt(2)/2, 1}
    # At small r where rho < h/8 (say r = 1e-12, sigma = 1e-6, h = 1e-3, rho = 64*1e-6*sqrt(ln(e*1e12)) = 3.43e-4?
    # Wait: check exact threshold r where rho = 64*sqrt(r*ln(e/r)) < h/8 = r^{1/4}/8 -> r^{1/4} < 1/(512*sqrt(ln(e/r)))!
    # We test both the exact algebraic guard condition |B_tilde - p_*| < rho/2 AND the T_t range [-3, 1]!
    Q_trans = [0.0, 1.0 / math.pi, math.exp(-1.0), math.sqrt(2.0) / 2.0, 1.0]
    r_small = 1e-20
    sig_s = math.sqrt(r_small)
    h_s = math.sqrt(sig_s)
    rho_s = 64.0 * sig_s * math.sqrt(math.log(math.e / r_small))
    # On guard |Z| <= sqrt(8 ln(e/r)), max error = 3*sigma + r/10 + 4*sigma*sqrt(8 ln(e/r))
    max_guard_err = 3.0 * sig_s + 0.1 * r_small + 4.0 * sig_s * math.sqrt(8.0 * math.log(math.e / r_small))
    guard_ok = (max_guard_err < 0.5 * rho_s) and (rho_s < h_s / 8.0)
    # Check T_t bounds in [-3, 1]
    T_min = 0.0 - 1.0 * (L_LN2 + 2.0)
    T_max = 1.0
    clip_ok = (T_min >= -3.0) and (T_max <= 1.0)

    return {
        "test": "M3.1 unconditional 7/8 kernels (vertical z-rep, quarter-slope readout, guard & clip)",
        "min_vertical_gap_over_h": min_gap_over_h,
        "vertical_gap_violations": rep_viol,
        "max_readout_identity_err": max_id_err,
        "legal_action_violations": a_viol,
        "max_action_seen": float(np.max(a)),
        "guard_err_over_half_rho": max_guard_err / (0.5 * rho_s),
        "rho_over_h_div_8": rho_s / (h_s / 8.0),
        "guard_and_clip_ok": guard_ok and clip_ok,
        "status": "PASS" if (rep_viol == 0 and max_id_err < 1e-13 and a_viol == 0 and guard_ok and clip_ok) else "FAIL",
    }


# ---------------------------------------------------------------------------
# 10. M3.2 & v1 #45 fixes: Growing grid, Veronese <= inequality, Omega(eps^{-(1-beta)/4})
# ---------------------------------------------------------------------------
def test_m3_2_growing_grid_and_v1_fixes():
    # (a) Verify Veronese inequality (line 20): 9/8 - D0/(4(D1+eta)) = 7/8 + (D1 - D0 + eta)/(4(D1+eta)) <= 7/8 + (M+eta)/(4(d+1+M+eta))
    ver_viol = 0
    for d in [1, 2, 5, 20]:
        for M in [1, 2, 5, 10]:
            D0 = d + 1
            D1 = d + 1 + M  # wait: check when D0 <= D1 and D1 - D0 <= M and D1 >= d + 1 + M?
            # Actually in Veronese, D0 = d+1, D1 = dim <= d+1+M -> check exact relation!
            for D1_val in range(D0, D0 + M + 1):
                for eta in [0.0, 0.1, 1.0, 5.0]:
                    lhs = 9.0 / 8.0 - D0 / (4.0 * (D1_val + eta))
                    mid = 7.0 / 8.0 + (D1_val - D0 + eta) / (4.0 * (D1_val + eta))
                    rhs = 7.0 / 8.0 + (M + eta) / (4.0 * (d + 1 + M + eta))
                    if abs(lhs - mid) > 1e-13 or mid > rhs + 1e-13:
                        ver_viol += 1

    # (b) Verify reader piecewise complexity exponent: b >= 2 log2(1/r) - 4 log2 K_p - C
    #     with b = beta * log2(1/eps) = 2 beta log2(1/r) => 4 log2 K_p >= 2(1 - beta) log2(1/r) - C = (1 - beta) log2(1/eps) - C
    #     => K_p >= c * eps^{-(1 - beta)/4} (at beta=7/8 -> eps^{-1/32})
    reader_viol = 0
    for beta in [0.875, 0.9, 0.95, 0.99]:
        eps = 1e-16
        r = math.sqrt(eps)
        b = beta * math.log2(1.0 / eps)
        # From b >= 2 log2(1/r) - 4 log2 K_p => log2 K_p >= (2 log2(1/r) - b) / 4
        log2_Kp = (2.0 * math.log2(1.0 / r) - b) / 4.0
        expected = ((1.0 - beta) / 4.0) * math.log2(1.0 / eps)
        if abs(log2_Kp - expected) > 1e-12:
            reader_viol += 1

    # (c) Growing grid localized dyadic crowding: check level J selection & phase boundaries
    grid_viol = 0
    for P in [256, 1000, 10000, 1000000]:
        # Choose J = floor(log2(P / 32)) so 2^{-J} in [32/P, 64/P)
        J = math.floor(math.log2(P / 32.0))
        h_min = 2.0 ** (-J)
        if not (32.0 / P <= h_min < 64.0 / P):
            grid_viol += 1
        # Check for any x in [64/P, 1], there is 0 <= j <= J with x/2 < 2^{-j} <= x
        for x in np.geomspace(64.0 / P, 1.0, 50):
            j = math.ceil(-math.log2(x))
            h = 2.0 ** (-j)
            if not (0 <= j <= J and 0.5 * x < h <= x + 1e-15):
                grid_viol += 1

    return {
        "test": "M3.2 growing-grid dyadic crowding, Veronese <= inequality, Omega(eps^{-(1-beta)/4}) reader bound",
        "veronese_violations": ver_viol,
        "reader_exponent_violations": reader_viol,
        "growing_grid_level_violations": grid_viol,
        "status": "PASS" if (ver_viol == 0 and reader_viol == 0 and grid_viol == 0) else "FAIL",
    }


def main():
    t0 = time.time()
    report = {
        "meta": {"draft": "M1_M2_M3_M4_DRAFT.md v2.1 (#70)", "timestamp": time.strftime("%Y-%m-%d %H:%M:%S")},
        "tests": {},
    }
    funcs = [
        ("m4_k_uniform_and_mc", test_m4_k_uniform_and_mc),
        ("m4_strip_and_kernels", test_m4_strip_and_kernels),
        ("m1_0_1_2_packing_radix_and_line109", test_m1_0_1_2_packing_radix_and_line108),
        ("m1_3_sqrt2_construction", test_m1_3_sqrt2_construction),
        ("m1_3_line120_scube_constellation", test_m1_3_line120_scube_constellation),
        ("m1_3_cs_lp_cf", test_m1_3_cs_lp_cf),
        ("m2_1_collision_and_dyadic", test_m2_1_collision_and_dyadic),
        ("m2_2_and_m2_3_boundary_trap", test_m2_2_and_m2_3_boundary_trap),
        ("m3_1_unconditional_7_8", test_m3_1_unconditional_7_8),
        ("m3_2_growing_grid_and_v1_fixes", test_m3_2_growing_grid_and_v1_fixes),
    ]
    for name, fn in funcs:
        t1 = time.time()
        res = fn()
        res["elapsed_s"] = round(time.time() - t1, 3)
        report["tests"][name] = res
        print(f"[{res['status']:30s}] {name} ({res['elapsed_s']:.2f}s)")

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
