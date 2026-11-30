"""Stage 8A-3: Zero-Sqrt BSS Replay Pool, Quantized Deep Binary-Modular ReLU, & Uniform-Prior Carleman Separation.

Pre-registered implementation of Module 8A-3 (`M6 + M7`) strictly following:
  - STAGE8_OPTIMAL_PROTOCOL.md (Sections 1, 2, 3 Module 8A-3)
  - stage8a_cpu_spec.json (`modules.8A_3_m6_m7_replay_relu`)
  - protocol_math_audit.json (`stage8a_3_m6_m7`)
  - stats_contract_s8.py (exact Clopper-Pearson, Empirical Bernstein on bounded vars ONLY,
    Clamped Empirical Bernstein with certified analytical tail margins, exact 2^G sign-flip + Holm)

Outputs:
  - results_8a3.json (in the same directory as this script)
"""
from __future__ import annotations

import os

# Enforce single-threaded CPU execution BEFORE importing NumPy/SciPy/PyTorch
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["TORCH_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"
os.environ["KMP_DUPLICATE_LIB_OK"] = "TRUE"

import hashlib
import json
import math
import sys
import time
import tracemalloc
from pathlib import Path
from typing import Any, Dict, List, Tuple

import torch
torch.set_num_threads(1)

import numpy as np
from scipy.fft import dct
from scipy.stats import kstest, norm

# Local read-only imports
SCRIPT_DIR = Path(__file__).resolve().parent
STAGE8_RUN_DIR = SCRIPT_DIR.parent
BRAIN_SCRATCH_DIR = STAGE8_RUN_DIR.parent
SPEC_DIR = BRAIN_SCRATCH_DIR / "stage8_lab" / "stage8_exp"
OFDM_PTH_PATH = STAGE8_RUN_DIR / "data_cache" / "ofdm" / "ofdm_valset_4_8_sdr.pth"
OFDM_CODE_DIR = Path(
    r"research\realdata_ofdm_stress_and_theory"
)

sys.path.insert(0, str(SCRIPT_DIR))
sys.path.insert(0, str(OFDM_CODE_DIR))

import stats_contract_s8 as sc  # noqa: E402
import ofdm_data as od  # noqa: E402


EXPECTED_OFDM_SHA256 = "e760079a888f37d8c33b21f327646930b4f2cb4511e8a309bcde22c6b1332058"
MODULE_ID = 3
ALPHA_BONF = sc.ALPHA_TEST / float(sc.L_TEST)  # 0.03 / 128 = 2.34375e-4


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


# ==============================================================================
# SUB-MODULE 8A-3a: Zero-Sqrt BSS Replay Pool (M7.1 - M7.3) + Real OFDM_435
# ==============================================================================
def caratheodory_reduce(C_cand: np.ndarray, w: np.ndarray, tol: float = 1e-12) -> np.ndarray:
    """Exact Caratheodory support reduction for symmetric rank-1 moment matrix M = sum w_j c_j c_j^T.

    Reduces support size s strictly to s <= r*(r+1)//2 + 1 while preserving M identically.
    """
    r = C_cand.shape[1]
    s_max = r * (r + 1) // 2 + 1
    supp = np.where(w > tol)[0]
    ws = w[supp].copy()
    ws /= np.sum(ws)
    tri_i, tri_j = np.triu_indices(r)

    while len(supp) > s_max:
        Cs = C_cand[supp]  # (m, r)
        U = (Cs[:, tri_i] * Cs[:, tri_j]).T  # (d_sym, m)
        A = np.vstack([U, np.ones((1, len(supp)), dtype=np.float64)])
        _, _, Vt = np.linalg.svd(A, full_matrices=True)
        z = Vt[-1]
        if np.max(z) <= 0.0:
            z = -z
        pos = z > 1e-14
        if not np.any(pos):
            break
        step = float(np.min(ws[pos] / z[pos]))
        ws = ws - step * z
        keep = ws > tol
        supp = supp[keep]
        ws = ws[keep]
        ws /= np.sum(ws)

    w_out = np.zeros(len(w), dtype=np.float64)
    w_out[supp] = ws
    return w_out


def compute_kw_g_optimal_design(
    C_cand: np.ndarray,
    titt_iters: int = 160,
    fw_iters: int = 3500,
    tol: float = 1e-7,
) -> Tuple[np.ndarray, np.ndarray, float]:
    """Kiefer-Wolfowitz G-optimal design via Titterington warm-start + Away-Step Frank-Wolfe + Caratheodory."""
    S, r = C_cand.shape
    w = np.full(S, 1.0 / S, dtype=np.float64)
    eye_r = np.eye(r, dtype=np.float64)

    for _ in range(titt_iters):
        M = (C_cand.T * w) @ C_cand
        M_inv = np.linalg.inv(M + 1e-14 * eye_r)
        lev = np.sum((C_cand @ M_inv) * C_cand, axis=1)
        if float(np.max(lev)) <= r * (1.0 + tol):
            break
        w = w * (lev / float(r))
        w /= np.sum(w)

    for _ in range(fw_iters):
        M = (C_cand.T * w) @ C_cand
        M_inv = np.linalg.inv(M + 1e-14 * eye_r)
        lev = np.sum((C_cand @ M_inv) * C_cand, axis=1)
        j_max = int(np.argmax(lev))
        d_max = float(lev[j_max])
        if d_max <= r * (1.0 + tol):
            break
        supp = np.where(w > 1e-13)[0]
        j_min = int(supp[int(np.argmin(lev[supp]))])
        d_min = float(lev[j_min])
        if (d_max - r) >= (r - d_min) or w[j_min] <= 1e-12:
            alpha = (d_max - r) / (r * (d_max - 1.0))
            alpha = max(0.0, min(1.0, alpha))
            w = (1.0 - alpha) * w
            w[j_max] += alpha
        else:
            alpha = (r - d_min) / (r * (1.0 - d_min)) if d_min < 1.0 else 0.0
            max_a = w[j_min] / max(1e-15, 1.0 - w[j_min])
            alpha = max(0.0, min(max_a, alpha))
            w = (1.0 + alpha) * w
            w[j_min] -= alpha
            w = np.maximum(w, 0.0)
            w /= np.sum(w)

    w = caratheodory_reduce(C_cand, w)
    M = (C_cand.T * w) @ C_cand
    M_inv = np.linalg.inv(M)
    max_lev = float(np.max(np.sum((C_cand @ M_inv) * C_cand, axis=1)))
    return w, M, max_lev


def build_zero_sqrt_bss_pool(
    C_cand: np.ndarray,
    w: np.ndarray,
    M: np.ndarray,
    K: int,
) -> Dict[str, Any]:
    """Theorem M7.1 zero-sqrt BSS barrier (delta = 1/(1+u)) vs direct Caratheodory rounding."""
    r = C_cand.shape[1]
    s_cara = r * (r + 1) // 2 + 1
    supp = np.where(w > 1e-12)[0]
    w_s = w[supp] / np.sum(w[supp])

    ev, ec = np.linalg.eigh(M)
    M_inv_sqrt = ec @ np.diag(1.0 / np.sqrt(ev)) @ ec.T
    V = C_cand[supp] @ M_inv_sqrt  # sum_j w_s[j] v_j v_j^T = I_r

    R_target = float(K * r)
    u = 1.0 / math.sqrt(float(K))
    delta = 1.0 / (1.0 + u)  # ZERO square roots!
    L_bss_formula = math.ceil(r * ((math.sqrt(float(K)) + 1.0) ** 2))
    L_bss_steps = math.ceil((1.0 + u) * (R_target + float(r) / u))
    assert L_bss_steps == L_bss_formula

    eye_r = np.eye(r, dtype=np.float64)
    A_mat = np.zeros((r, r), dtype=np.float64)
    ell = -float(r) / u
    chosen_loc: List[int] = []
    step_violations = 0
    min_weighted_lhs = float("inf")

    for _ in range(L_bss_steps):
        D = np.linalg.inv(A_mat - ell * eye_r)
        phi_old = float(np.trace(D))
        B_inv = np.linalg.inv(A_mat - (ell + delta) * eye_r)
        B_inv2 = B_inv @ B_inv
        Delta = float(np.trace(B_inv) - phi_old)
        num = np.sum((V @ B_inv2) * V, axis=1)
        den = np.sum((V @ B_inv) * V, axis=1)
        lhs = num / Delta - den
        w_lhs = float(w_s @ lhs)
        min_weighted_lhs = min(min_weighted_lhs, w_lhs)
        if w_lhs < 1.0 - 1e-8:
            step_violations += 1
        j_best = int(np.argmax(lhs))
        if float(lhs[j_best]) < 1.0 - 1e-8:
            step_violations += 1
        chosen_loc.append(j_best)
        A_mat = A_mat + np.outer(V[j_best], V[j_best])
        ell += delta

    min_eig_bss = float(np.linalg.eigvalsh(A_mat)[0])
    chosen_bss = supp[np.array(chosen_loc, dtype=np.int64)]

    # Direct Caratheodory rounding: floor(K*r*w_j) + 1
    counts_round = np.floor(K * r * w_s).astype(np.int64) + 1
    chosen_round = np.repeat(supp, counts_round)
    A_round = (V.T * counts_round) @ V
    min_eig_round = float(np.linalg.eigvalsh(A_round)[0])

    # Pick tighter of BSS vs direct rounding (both satisfy C^T C >= K*r*M)
    if len(chosen_round) < len(chosen_bss):
        chosen_opt = chosen_round
        method_used = "direct_rounding"
        min_eig_opt = min_eig_round
    else:
        chosen_opt = chosen_bss
        method_used = "zero_sqrt_bss"
        min_eig_opt = min_eig_bss

    # Check exact dominance C_pool^T C_pool >= K*r*M AND worst-case action variance <= 1/K
    C_pool = C_cand[chosen_opt]
    G_pool = C_pool.T @ C_pool
    G_pool_inv = np.linalg.inv(G_pool)
    max_action_quad = float(np.max(np.sum((C_cand @ G_pool_inv) * C_cand, axis=1)))

    # Also test exact Theorem M7.2 adversarial K-step orthonormal completion on chosen_opt!
    L_opt_emp = int(len(chosen_opt))
    C_tilde = np.vstack([C_pool, np.zeros((K, r), dtype=np.float64)])
    Q_proj = np.eye(L_opt_emp + K, dtype=np.float64)
    U_cols = np.zeros((L_opt_emp + K, K), dtype=np.float64)
    max_v2_adv = 0.0
    max_unb_err = 0.0
    for t in range(K):
        G_prev = C_tilde.T @ Q_proj @ C_tilde
        G_prev_inv = np.linalg.inv(G_prev)
        quads = np.sum((C_cand @ G_prev_inv) * C_cand, axis=1)
        c_at = C_cand[int(np.argmax(quads))]
        v_t = Q_proj @ (C_tilde @ (G_prev_inv @ c_at))
        v2 = float(np.dot(v_t, v_t))
        max_v2_adv = max(max_v2_adv, v2)
        u_t = v_t.copy()
        u_t[L_opt_emp + t] = math.sqrt(max(0.0, 1.0 - v2))
        U_cols[:, t] = u_t
        Q_proj = Q_proj - np.outer(u_t, u_t)
        max_unb_err = max(max_unb_err, float(np.linalg.norm(C_tilde.T @ u_t - c_at)))
    ortho_err = float(np.max(np.abs(U_cols.T @ U_cols - np.eye(K))))

    L_opt_theory = min(L_bss_formula, K * r + s_cara)
    L_old = r * r * K
    return {
        "r": r,
        "K": K,
        "support_s": int(len(supp)),
        "s_cara_bound": s_cara,
        "L_bss": L_bss_formula,
        "L_round": int(len(chosen_round)),
        "L_emp": L_opt_emp,
        "L_opt_ceiling": L_opt_theory,
        "L_old_r2K": L_old,
        "ratio_L_over_rK": round(L_opt_emp / float(r * K), 4),
        "ceiling_ratio_over_rK": round(L_opt_theory / float(r * K), 4),
        "compression_vs_r2K": round(float(L_old) / float(L_opt_emp), 3),
        "ceiling_compression_vs_r2K": round(float(L_old) / float(L_opt_theory), 3),
        "method_used": method_used,
        "step_violations": step_violations,
        "min_weighted_cs_lhs": round(min_weighted_lhs, 6),
        "min_eig_bss_over_Kr": round(min_eig_bss / R_target, 6),
        "min_eig_opt_over_Kr": round(min_eig_opt / R_target, 6),
        "max_action_quad_times_K": round(max_action_quad * K, 6),
        "adv_replay_max_v2": round(max_v2_adv, 6),
        "adv_replay_ortho_err": ortho_err,
        "adv_replay_unbiased_err": max_unb_err,
        "tv_neon_const_emp": round(1.0 + math.sqrt(2.0 * L_opt_emp / (math.pi * K)), 4),
        "tv_neon_const_ceiling": round(1.0 + math.sqrt(2.0 * L_opt_theory / (math.pi * K)), 4),
        "chosen_indices": chosen_opt,
    }


def make_chebyshev_basis(r: int, n_pts: int = 201) -> np.ndarray:
    a = np.linspace(-1.0, 1.0, n_pts)
    return np.column_stack([np.polynomial.chebyshev.chebval(a, [0.0] * j + [1.0]) for j in range(r)])


def make_fourier_basis(r: int, n_pts: int = 200) -> np.ndarray:
    th = np.linspace(0.0, 2.0 * math.pi, n_pts, endpoint=False)
    cols = [np.ones_like(th)]
    freq = 1
    while len(cols) < r:
        cols.append(np.cos(freq * th))
        if len(cols) < r:
            cols.append(np.sin(freq * th))
        freq += 1
    return np.column_stack(cols[:r])


def run_8a3a(spec: dict, audit: dict) -> Dict[str, Any]:
    t0 = time.time()
    rk_table = audit["stage8a_3_m6_m7"]["bss_pool_table"]

    # Load real OFDM_435 corpus (read-only, SHA-256 verified)
    ofdm_ds = od.load_real_ofdm_dataset(OFDM_PTH_PATH)
    assert ofdm_ds.sha256 == EXPECTED_OFDM_SHA256, f"OFDM SHA mismatch: {ofdm_ds.sha256}"
    # Train-only real-stacked SVD basis (strictly train [0:340], zero guard/dev/test leakage)
    H_train = od.build_oracle_channel(ofdm_ds, np.arange(*od.TRAIN_RANGE))
    H_test = od.build_oracle_channel(ofdm_ds, np.arange(*od.TEST_RANGE))
    M_train_real = np.vstack([H_train.real, H_train.imag])  # (680, 101)
    _, S_ofdm, Vt_ofdm = np.linalg.svd(M_train_real, full_matrices=False)

    # ------------------------------------------------------------------
    # 1. All 7 (r, K) pairs across Synthetic (Chebyshev, Fourier) + Real OFDM_435 SVD
    # ------------------------------------------------------------------
    design_rows: List[Dict[str, Any]] = []
    all_design_ok = True
    saved_cheb_r4_k4 = None
    saved_ofdm_pools: Dict[Tuple[int, int], Tuple[np.ndarray, np.ndarray, np.ndarray]] = {}

    basis_cache: Dict[Tuple[str, int], Tuple[np.ndarray, np.ndarray, np.ndarray, float]] = {}
    for row in rk_table:
        r_dim, K_bud = int(row["r"]), int(row["K"])
        for bname in ["synthetic_chebyshev", "synthetic_fourier", "real_ofdm435_svd"]:
            key = (bname, r_dim)
            if key not in basis_cache:
                if bname == "synthetic_chebyshev":
                    C_cand = make_chebyshev_basis(r_dim)
                elif bname == "synthetic_fourier":
                    C_cand = make_fourier_basis(r_dim)
                else:
                    C_cand = Vt_ofdm[:r_dim].T.copy()  # (101, r)
                w_kw, M_kw, lev_kw = compute_kw_g_optimal_design(C_cand)
                basis_cache[key] = (C_cand, w_kw, M_kw, lev_kw)
            else:
                C_cand, w_kw, M_kw, lev_kw = basis_cache[key]

            res = build_zero_sqrt_bss_pool(C_cand, w_kw, M_kw, K_bud)
            chosen_idx = res.pop("chosen_indices")
            res["basis"] = bname
            res["kw_max_leverage"] = round(lev_kw, 6)
            ok = (
                res["step_violations"] == 0
                and res["L_emp"] <= res["L_opt_ceiling"]
                and res["min_eig_bss_over_Kr"] > 1.0
                and res["min_eig_opt_over_Kr"] > 1.0
                and res["adv_replay_max_v2"] <= 1.0 + 1e-9
                and res["adv_replay_ortho_err"] < 1e-10
                and res["adv_replay_unbiased_err"] < 1e-10
            )
            res["ok"] = bool(ok)
            if not ok:
                all_design_ok = False
            design_rows.append(res)

            if bname == "synthetic_chebyshev" and r_dim == 4 and K_bud == 4:
                saved_cheb_r4_k4 = (C_cand, chosen_idx, res)
            if bname == "real_ofdm435_svd" and (r_dim, K_bud) in [(4, 1), (4, 4), (8, 1), (8, 4)]:
                saved_ofdm_pools[(r_dim, K_bud)] = (C_cand, chosen_idx, M_kw)

    # ------------------------------------------------------------------
    # 2. Branching Adaptive Policy Conditional N(0,1) Audit + Neon-Astra TV + leaked_H0 Veto
    # ------------------------------------------------------------------
    assert saved_cheb_r4_k4 is not None
    C_cand_br, chosen_br, br_meta = saved_cheb_r4_k4
    r_br, K_br = 4, 4
    L_br = int(len(chosen_br))
    C_pool_br = C_cand_br[chosen_br]  # (L_br, 4)
    C_tilde_br = np.vstack([C_pool_br, np.zeros((K_br, r_br), dtype=np.float64)])  # (L_br+K_br, 4)

    # Actions: Step 1 fixed a1 (index 0, a=-1); Step 2 branches on sign(Y1) to a2+ (idx 200) vs a2- (idx 100);
    # Steps 3 & 4 also branch cleanly on sign(Y1).
    idx_a1 = 0
    branch_actions = {
        "pos": [200, 150, 50],
        "neg": [100, 30, 170],
    }
    c1 = C_cand_br[idx_a1]
    # Choose phi_x orthogonal to c1 so branches Y1 >= 0 and Y1 < 0 are 50/50 balanced!
    # For Chebyshev at a=-1: c1 = [1, -1, 1, -1], so phi_x = [0.6, 0.2, -0.8, -0.4] has c1.phi_x = 0.0!
    phi_x = np.array([0.6, 0.2, -0.8, -0.4], dtype=np.float64)
    assert abs(float(np.dot(c1, phi_x))) < 1e-12

    # Build exact causal orthonormal completion vectors u_1 and (u_2^b, u_3^b, u_4^b) for b in {pos, neg}
    Q0 = np.eye(L_br + K_br, dtype=np.float64)
    G0 = C_tilde_br.T @ Q0 @ C_tilde_br
    v1 = Q0 @ (C_tilde_br @ np.linalg.solve(G0, c1))
    u1 = v1.copy()
    u1[L_br + 0] = math.sqrt(max(0.0, 1.0 - float(np.dot(v1, v1))))
    Q1 = Q0 - np.outer(u1, u1)

    branch_U: Dict[str, np.ndarray] = {}
    branch_C: Dict[str, np.ndarray] = {}
    for b_key, act_indices in branch_actions.items():
        U_b = np.zeros((L_br + K_br, K_br), dtype=np.float64)
        U_b[:, 0] = u1
        C_b = np.zeros((K_br, r_br), dtype=np.float64)
        C_b[0] = c1
        Q_cur = Q1.copy()
        for step_t in range(1, K_br):
            c_t = C_cand_br[act_indices[step_t - 1]]
            C_b[step_t] = c_t
            G_prev = C_tilde_br.T @ Q_cur @ C_tilde_br
            v_t = Q_cur @ (C_tilde_br @ np.linalg.solve(G_prev, c_t))
            v2 = float(np.dot(v_t, v_t))
            assert v2 <= 1.0 + 1e-12
            u_t = v_t.copy()
            u_t[L_br + step_t] = math.sqrt(max(0.0, 1.0 - v2))
            U_b[:, step_t] = u_t
            Q_cur = Q_cur - np.outer(u_t, u_t)
        branch_U[b_key] = U_b
        branch_C[b_key] = C_b

    # Monte Carlo audit at N = 262,144 (~131,072 per branch) for high-power mean/var TOST + KS
    rng_br = sc.make_rng(MODULE_ID, 1, 1)
    N_br = sc.N_BOUNDED_CONT_TOST  # 262,144
    nu_br = 1.0
    Z_tilde = rng_br.standard_normal((N_br, L_br + K_br))
    Y_tilde = (C_tilde_br @ phi_x)[None, :] + nu_br * Z_tilde

    Y1_sim = Y_tilde @ u1
    mask_pos = Y1_sim >= 0.0
    masks = {"pos": mask_pos, "neg": ~mask_pos}

    # Exact Gaussian clamp tail margins for Z ~ N(0, 1):
    # Clamp mean to [-5, 5]: E[(|Z|-5)_+] = 2*(phi(5) - 5*sf(5)) = 1.069e-7
    C_mean = 5.0
    tail_mean = float(2.0 * (norm.pdf(C_mean) - C_mean * norm.sf(C_mean)))
    # Clamp Z^2 to [0, 25]: E[(Z^2 - 25)_+] = 2*(5*phi(5) - 24*sf(5)) = 7.977e-6
    tail_var_hi = float(2.0 * (C_mean * norm.pdf(C_mean) - (C_mean ** 2 - 1.0) * norm.sf(C_mean)))

    branch_audit: Dict[str, Any] = {}
    branch_all_pass = True
    for b_key, msk in masks.items():
        U_b = branch_U[b_key]
        C_b = branch_C[b_key]
        Y_b = Y_tilde[msk]  # (~131k, L+K)
        # Replayed steps t = 1..K-1 (0-indexed: steps 2, 3, 4)
        replayed = Y_b @ U_b[:, 1:]  # (~131k, 3)
        means_true = C_b[1:] @ phi_x  # (3,)
        innovs = (replayed - means_true[None, :]) / nu_br
        step_reports = []
        for s_idx in range(K_br - 1):
            z_s = innovs[:, s_idx]
            ks_res = kstest(z_s, "norm")
            m_est, m_lo, m_hi, _ = sc.clamped_bernstein_ci(
                z_s, -C_mean, C_mean, tail_mean, tail_mean, sc.ALPHA_TEST, sc.L_TEST
            )
            v_est, v_lo, v_hi, _ = sc.clamped_bernstein_ci(
                z_s ** 2, 0.0, C_mean ** 2, 0.0, tail_var_hi, sc.ALPHA_TEST, sc.L_TEST
            )
            # Variance = E[Z^2] - (E[Z])^2; under H0 E[Z]=0, test E[Z^2] in (1-0.04, 1+0.04) and E[Z] in (-0.025, +0.025)
            v_mean_tost = sc.tost_verdict(m_lo, m_hi, 0.025)
            v_var_tost = sc.tost_verdict(v_lo - 1.0, v_hi - 1.0, 0.04)
            ks_ok = float(ks_res.pvalue) > float(spec["branching_ks_p_min"])
            step_ok = ks_ok and (v_mean_tost == "PASS") and (v_var_tost == "PASS")
            if not step_ok:
                branch_all_pass = False
            step_reports.append({
                "step": s_idx + 2,
                "n_branch": int(len(z_s)),
                "ks_stat": round(float(ks_res.statistic), 6),
                "ks_pvalue": round(float(ks_res.pvalue), 6),
                "mean_est": round(m_est, 6),
                "mean_ci": [round(m_lo, 6), round(m_hi, 6)],
                "mean_tost_d025": v_mean_tost,
                "second_moment_est": round(v_est, 6),
                "second_moment_ci": [round(v_lo, 6), round(v_hi, 6)],
                "var_tost_d040": v_var_tost,
                "verdict": "PASS" if step_ok else "FAIL",
            })
        branch_audit[b_key] = {
            "n_samples": int(np.sum(msk)),
            "ortho_err": float(np.max(np.abs(U_b.T @ U_b - np.eye(K_br)))),
            "steps": step_reports,
        }

    # Neon-Astra Sharpened TV Bound Audit: f(a, x) = g(a, x) + delta_f(a, x), |delta_f| <= e0 = 0.05
    e0_tv = 0.05
    tv_neon_bound = (1.0 + math.sqrt(2.0 * L_br / (math.pi * K_br))) * (math.sqrt(K_br) * e0_tv / (2.0 * nu_br))
    # Construct two perturbations bounded by e0_tv: (a) adversarial sign-aligned to u1/u2+, (b) smooth higher-order T_4(a)
    a_grid_br = np.linspace(-1.0, 1.0, 201)
    delta_smooth = e0_tv * np.polynomial.chebyshev.chebval(a_grid_br, [0, 0, 0, 0, 1.0])  # |T_4(a)| <= 1
    # Adversarial perturbation: +e0 on action indices aligned with u1[:L_br] > 0, -e0 otherwise
    delta_adv = np.zeros(201, dtype=np.float64)
    for pool_j, act_i in enumerate(chosen_br):
        delta_adv[act_i] = e0_tv if u1[pool_j] >= 0.0 else -e0_tv
    # Also set perturbation at queried actions to opposite sign to maximize TV(P_f^pi, S Q_f)!
    delta_adv[idx_a1] = -e0_tv
    for acts in branch_actions.values():
        for act_i in acts:
            delta_adv[act_i] = -e0_tv

    tv_audits: Dict[str, Any] = {}
    tv_all_pass = True
    N_tv = sc.N_BINARY_TOST  # 131,072
    for p_name, d_vec in [("smooth_cheb_T4", delta_smooth), ("adversarial_sign_aligned", delta_adv)]:
        d_pool_tilde = np.concatenate([d_vec[chosen_br], np.zeros(K_br, dtype=np.float64)])
        # True-sensor means for step 1 and branches pos/neg
        mu_p_1 = float(np.dot(c1, phi_x) + d_vec[idx_a1])
        mu_q_1 = float(np.dot(c1, phi_x) + np.dot(u1, d_pool_tilde))
        mu_p_br = {}
        mu_q_br = {}
        for b_key, act_indices in branch_actions.items():
            mu_p_br[b_key] = branch_C[b_key][1:] @ phi_x + d_vec[np.array(act_indices)]
            mu_q_br[b_key] = branch_C[b_key][1:] @ phi_x + (branch_U[b_key][:, 1:].T @ d_pool_tilde)

        # Draw N_tv samples from true branching law P_f^pi and evaluate W = max(0, 1 - q(Y)/p(Y)) in [0, 1]!
        y1_p = mu_p_1 + nu_br * rng_br.standard_normal(N_tv)
        is_pos = y1_p >= 0.0
        y24_p = rng_br.standard_normal((N_tv, K_br - 1)) * nu_br
        y24_p[is_pos] += mu_p_br["pos"][None, :]
        y24_p[~is_pos] += mu_p_br["neg"][None, :]

        # Exact log-density ratio log(q(Y) / p(Y))
        log_r = -0.5 * ((y1_p - mu_q_1) ** 2 - (y1_p - mu_p_1) ** 2) / (nu_br ** 2)
        for b_key, msk in [("pos", is_pos), ("neg", ~is_pos)]:
            dq = y24_p[msk] - mu_q_br[b_key][None, :]
            dp = y24_p[msk] - mu_p_br[b_key][None, :]
            log_r[msk] += -0.5 * np.sum(dq ** 2 - dp ** 2, axis=1) / (nu_br ** 2)

        # W = max(0, 1 - exp(log_r)) is STRICTLY bounded in [0, 1] and E_P[W] = TV(P, Q) EXACTLY!
        W_tv = np.maximum(0.0, 1.0 - np.exp(np.minimum(log_r, 50.0)))
        tv_est, tv_lo, tv_hi, _ = sc.empirical_bernstein_ci(
            W_tv, range_width=1.0, alpha_family=sc.ALPHA_TEST, num_intervals=sc.L_TEST, lo_bound=0.0, hi_bound=1.0
        )
        verd = sc.upper_budget_verdict(tv_lo, tv_hi, tv_neon_bound, delta=0.0)
        if verd != "PASS":
            tv_all_pass = False
        tv_audits[p_name] = {
            "e0": e0_tv,
            "nu": nu_br,
            "tv_est": round(tv_est, 6),
            "tv_ci": [round(tv_lo, 6), round(tv_hi, 6)],
            "tv_neon_astra_bound": round(tv_neon_bound, 6),
            "verdict": verd,
        }

    # Mandatory Negative Control: leaked_H0 (leak sign of dominant pool noise coordinate j* into H_0)
    j_star_leak = int(np.argmax(np.abs(u1[:L_br])))
    leak_sign = 1.0 if u1[j_star_leak] >= 0.0 else -1.0
    leak_mask = (leak_sign * Z_tilde[:, j_star_leak]) > 0.0
    innov1_leaked = (Y1_sim[leak_mask] - float(np.dot(c1, phi_x))) / nu_br
    # Analytical bias: |u1[j*]| * sqrt(2/pi)
    expected_leak_bias = abs(float(u1[j_star_leak])) * math.sqrt(2.0 / math.pi)
    # Clamped Bernstein on leaked innovations (range [-6, 6], tail margin conservatively bounded)
    C_lk = 6.0
    # Under conditioned half-normal contribution, worst tail excess <= 2 * E[(|Z|-6)_+] <= 3e-9
    tail_lk = float(4.0 * (norm.pdf(C_lk) - C_lk * norm.sf(C_lk)))
    lk_est, lk_lo, lk_hi, _ = sc.clamped_bernstein_ci(
        innov1_leaked, -C_lk, C_lk, tail_lk, tail_lk, sc.ALPHA_TEST, sc.L_TEST
    )
    ks_leaked = kstest(innov1_leaked, "norm")
    min_leak_thresh = float(spec["negative_control_leaked_H0_min_bias"])  # 0.08
    nc_leaked_verdict = sc.directional_verdict(lk_lo, lk_hi, min_leak_thresh)

    # ------------------------------------------------------------------
    # 3. M7.3 Common-Pool Lower Bound (r=8, K=4, eta=0.05, threshold=20.14)
    # ------------------------------------------------------------------
    r_lb, K_lb, eta_lb = 8, 4, 0.05
    m73_coeff = (1.0 - math.sqrt(2.0 * math.pi * math.e) * eta_lb) ** 2  # 0.629425
    L_lb_thresh = m73_coeff * r_lb * K_lb  # 20.1416
    rng_lb = sc.make_rng(MODULE_ID, 1, 2)
    N_lb = sc.N_BOUNDED_CONT_TOST  # 262,144 for sharp resolution at L=20 (gap 0.0559 vs 0.0500)
    m73_rows = []
    m73_all_pass = True

    for L_val in [12, 16, 20, 24, 32]:
        # Balanced coordinate pool puts energy n = L / r on every coordinate (optimal minimax; unbalanced is strictly worse)
        rho_e = float(L_val) / float(r_lb * K_lb)  # n / K in (0, 1]
        # Coupled two-point test x = +(nu/sqrt(K)) e_{j*}:
        # Pool sufficient stat: S_pool = sqrt(rho_e) + Z_1  (error iff S_pool < 0)
        # Adaptive K-call sufficient stat extends pool with (1 - rho_e) extra energy:
        # S_ad = 1.0 + sqrt(rho_e)*Z_1 + sqrt(1 - rho_e)*Z_2 (exact marginal N(1, 1)!)
        z1 = rng_lb.standard_normal(N_lb)
        z2 = rng_lb.standard_normal(N_lb)
        err_pool = (math.sqrt(rho_e) + z1 < 0.0).astype(np.int64)
        err_ad = (1.0 + math.sqrt(rho_e) * z1 + math.sqrt(max(0.0, 1.0 - rho_e)) * z2 < 0.0).astype(np.int64)
        diff_est, diff_lo, diff_hi = sc.paired_binary_diff_ci(err_pool, err_ad, ALPHA_BONF)
        exact_deficiency = float(norm.cdf(1.0) - norm.cdf(math.sqrt(rho_e)))
        below_thresh = L_val < L_lb_thresh
        if below_thresh:
            # Must VIOLATE TV <= 0.05 (deficiency CI_lo > 0.05)
            v_cell = sc.directional_verdict(diff_lo, diff_hi, eta_lb)
        else:
            # Must be feasible (deficiency CI_hi <= 0.05)
            v_cell = sc.upper_budget_verdict(diff_lo, diff_hi, eta_lb, delta=0.0)
        if v_cell != "PASS":
            m73_all_pass = False
        m73_rows.append({
            "L": L_val,
            "below_L_lb_20_14": below_thresh,
            "exact_deficiency": round(exact_deficiency, 6),
            "emp_deficiency": round(diff_est, 6),
            "ci_bonf": [round(diff_lo, 6), round(diff_hi, 6)],
            "verdict": v_cell,
        })

    # ------------------------------------------------------------------
    # 4. Real OFDM_435 Pilot-Replay Validation (test [502:742], G=12 blocks)
    # ------------------------------------------------------------------
    rng_ofdm = sc.make_rng(MODULE_ID, 1, 3)
    sinr_te = ofdm_ds.sinr_db[od.TEST_RANGE[0] : od.TEST_RANGE[1]]  # (240,)
    h_pwr_te = np.mean(np.abs(H_test) ** 2, axis=1)  # (240,)
    nu_te = np.sqrt(h_pwr_te / (10.0 ** (sinr_te / 10.0)))  # hardware SINR-calibrated std

    ofdm_results: Dict[str, Any] = {}
    p_raw_map: Dict[str, float] = {}
    n_rep_ofdm = 32

    for (r_dim, K_bud), (C_ofdm, chosen_idx, M_kw) in saved_ofdm_pools.items():
        L_use = int(len(chosen_idx))
        C_pool = C_ofdm[chosen_idx]
        G_bss = C_pool.T @ C_pool
        pinv_bss = np.linalg.solve(G_bss, C_pool.T)  # (r, L)
        max_lev_bss = float(np.max(np.sum((C_ofdm @ np.linalg.inv(G_bss)) * C_ofdm, axis=1)))

        # Active multi-step high-leverage pilot query set across the 101 subcarriers
        lev_all = np.sum((C_ofdm @ np.linalg.inv(M_kw)) * C_ofdm, axis=1)
        active_scs = np.argsort(-lev_all)[: max(K_bud, 8)]

        # Exact SVD projection approximation floor (e_0 floor) on test [502:742]
        H_proj = (H_test @ C_ofdm) @ C_ofdm.T
        nmse_svd_floor_101 = float(np.mean(np.sum(np.abs(H_proj - H_test) ** 2, axis=1) / np.sum(np.abs(H_test) ** 2, axis=1)))
        nmse_svd_floor_act = float(
            np.mean(
                np.sum(np.abs(H_proj[:, active_scs] - H_test[:, active_scs]) ** 2, axis=1)
                / np.sum(np.abs(H_test[:, active_scs]) ** 2, axis=1)
            )
        )

        # Compare fixed non-adaptive BSS pool vs equal-L uniform random subsampling AND live adaptive reads!
        nmse_act_bss = np.zeros(240, dtype=np.float64)
        nmse_act_rand = np.zeros(240, dtype=np.float64)
        nmse_101_bss = np.zeros(240, dtype=np.float64)
        nmse_101_rand = np.zeros(240, dtype=np.float64)
        nmse_act_live = np.zeros(240, dtype=np.float64)
        max_lev_rands = []

        for _ in range(n_rep_ofdm):
            # Fixed BSS pool
            z_b = (rng_ofdm.standard_normal((240, L_use)) + 1j * rng_ofdm.standard_normal((240, L_use))) * (
                nu_te[:, None] / math.sqrt(2.0)
            )
            H_hat_b = ((H_test[:, chosen_idx] + z_b) @ pinv_bss.T) @ C_ofdm.T
            nmse_101_bss += np.sum(np.abs(H_hat_b - H_test) ** 2, axis=1) / np.sum(np.abs(H_test) ** 2, axis=1)
            nmse_act_bss += np.sum(np.abs(H_hat_b[:, active_scs] - H_test[:, active_scs]) ** 2, axis=1) / np.sum(
                np.abs(H_test[:, active_scs]) ** 2, axis=1
            )

            # Equal-L uniform random subsampling (must be full rank; if singular, pinv handles gracefully)
            r_idx = rng_ofdm.integers(0, 101, size=L_use)
            C_r = C_ofdm[r_idx]
            pinv_r = np.linalg.pinv(C_r)
            Gr = C_r.T @ C_r
            if np.linalg.cond(Gr) < 1e10:
                max_lev_rands.append(float(np.max(np.sum((C_ofdm @ np.linalg.inv(Gr)) * C_ofdm, axis=1))))
            z_r = (rng_ofdm.standard_normal((240, L_use)) + 1j * rng_ofdm.standard_normal((240, L_use))) * (
                nu_te[:, None] / math.sqrt(2.0)
            )
            H_hat_r = ((H_test[:, r_idx] + z_r) @ pinv_r.T) @ C_ofdm.T
            nmse_101_rand += np.sum(np.abs(H_hat_r - H_test) ** 2, axis=1) / np.sum(np.abs(H_test) ** 2, axis=1)
            nmse_act_rand += np.sum(np.abs(H_hat_r[:, active_scs] - H_test[:, active_scs]) ** 2, axis=1) / np.sum(
                np.abs(H_test[:, active_scs]) ** 2, axis=1
            )

            # Live direct K-average adaptive reads on the active queried subcarriers
            z_l = (
                rng_ofdm.standard_normal((240, len(active_scs)))
                + 1j * rng_ofdm.standard_normal((240, len(active_scs)))
            ) * (nu_te[:, None] / math.sqrt(2.0 * K_bud))
            nmse_act_live += np.sum(np.abs(z_l) ** 2, axis=1) / np.sum(np.abs(H_test[:, active_scs]) ** 2, axis=1)

        nmse_act_bss /= n_rep_ofdm
        nmse_act_rand /= n_rep_ofdm
        nmse_101_bss /= n_rep_ofdm
        nmse_101_rand /= n_rep_ofdm
        nmse_act_live /= n_rep_ofdm

        # G = 12 contiguous blocks of 20 TTIs
        blk_diffs_act = np.array(
            [float(np.mean(nmse_act_rand[b * 20 : (b + 1) * 20] - nmse_act_bss[b * 20 : (b + 1) * 20])) for b in range(12)]
        )
        blk_diffs_101 = np.array(
            [float(np.mean(nmse_101_rand[b * 20 : (b + 1) * 20] - nmse_101_bss[b * 20 : (b + 1) * 20])) for b in range(12)]
        )
        sf_act = sc.cluster_sign_flip_test(blk_diffs_act, alternative="two-sided", seed=20260830 + r_dim * 10 + K_bud)
        sf_101 = sc.cluster_sign_flip_test(blk_diffs_101, alternative="two-sided", seed=20260930 + r_dim * 10 + K_bud)

        key_name = f"r{r_dim}_K{K_bud}"
        p_raw_map[key_name] = sf_act["p_value"]
        # Theoretical approximation check: BSS active NMSE <= live adaptive NMSE + SVD approximation floor + small noise tolerance
        bss_vs_live_excess = float(np.mean(nmse_act_bss) - np.mean(nmse_act_live))
        ofdm_results[key_name] = {
            "r": r_dim,
            "K": K_bud,
            "L_pool": L_use,
            "svd_train_energy_explained": round(float(np.sum(S_ofdm[:r_dim] ** 2) / np.sum(S_ofdm ** 2)), 5),
            "svd_test_nmse_floor_101": round(nmse_svd_floor_101, 5),
            "svd_test_nmse_floor_active": round(nmse_svd_floor_act, 5),
            "max_subcarrier_var_bss": round(max_lev_bss, 5),
            "max_subcarrier_var_rand_median": round(float(np.median(max_lev_rands)), 5) if max_lev_rands else None,
            "active_nmse_bss": round(float(np.mean(nmse_act_bss)), 5),
            "active_nmse_rand": round(float(np.mean(nmse_act_rand)), 5),
            "active_nmse_live_adaptive": round(float(np.mean(nmse_act_live)), 5),
            "bss_minus_live_excess": round(bss_vs_live_excess, 5),
            "within_svd_approx_floor": bool(bss_vs_live_excess <= nmse_svd_floor_act + 0.015),
            "active_block_wins": int(np.sum(blk_diffs_act > 0.0)),
            "active_block_ties": int(np.sum(np.abs(blk_diffs_act) <= 1e-15)),
            "active_block_losses": int(np.sum(blk_diffs_act < 0.0)),
            "active_sign_flip": sf_act,
            "full101_nmse_bss": round(float(np.mean(nmse_101_bss)), 5),
            "full101_nmse_rand": round(float(np.mean(nmse_101_rand)), 5),
            "full101_block_wins": int(np.sum(blk_diffs_101 > 0.0)),
            "full101_sign_flip": sf_101,
        }

    holm_ofdm = sc.holm_bonferroni(p_raw_map, alpha=0.05)
    ofdm_all_pass = True
    for key_name, hinfo in holm_ofdm.items():
        ofdm_results[key_name]["holm_bonferroni"] = hinfo
        ok_k = (
            ofdm_results[key_name]["active_block_wins"] == 12
            and hinfo["p_holm"] < 0.01
            and ofdm_results[key_name]["within_svd_approx_floor"]
        )
        ofdm_results[key_name]["verdict"] = "PASS" if ok_k else "FAIL"
        if not ok_k:
            ofdm_all_pass = False

    gates = {
        "g_8a3a_bss_design_all_rk": "PASS" if all_design_ok else "FAIL",
        "g_8a3a_branching_cond_normality": "PASS" if branch_all_pass else "FAIL",
        "g_8a3a_neon_astra_tv_bound": "PASS" if tv_all_pass else "FAIL",
        "g_8a3a_m73_common_pool_lb": "PASS" if m73_all_pass else "FAIL",
        "g_8a3a_ofdm435_real_pilot_replay": "PASS" if ofdm_all_pass else "FAIL",
    }
    neg_controls = {
        "nc_8a3a_leaked_H0_veto": nc_leaked_verdict,
    }

    return {
        "elapsed_sec": round(time.time() - t0, 3),
        "ofdm_sha256_verified": ofdm_ds.sha256,
        "bss_pool_designs": design_rows,
        "branching_policy_audit": {
            "r": r_br,
            "K": K_br,
            "L_pool": L_br,
            "N_mc": N_br,
            "branches": branch_audit,
            "neon_astra_tv_audits": tv_audits,
            "leaked_H0_negative_control": {
                "leaked_pool_coord": j_star_leak,
                "u1_coord_weight": round(float(u1[j_star_leak]), 6),
                "expected_analytical_bias": round(expected_leak_bias, 6),
                "empirical_bias": round(lk_est, 6),
                "bias_ci": [round(lk_lo, 6), round(lk_hi, 6)],
                "ks_pvalue": float(ks_leaked.pvalue),
                "min_bias_threshold": min_leak_thresh,
                "verdict": nc_leaked_verdict,
            },
        },
        "m73_common_pool_lower_bound": {
            "r": r_lb,
            "K": K_lb,
            "eta": eta_lb,
            "lb_coeff": round(m73_coeff, 6),
            "L_lb_threshold": round(L_lb_thresh, 4),
            "N_mc": N_lb,
            "sweep": m73_rows,
        },
        "ofdm435_real_sdr_replay": ofdm_results,
        "primary_gates": gates,
        "negative_controls": neg_controls,
        "verdict": sc.summary_verdict({**gates, **neg_controls}),
    }


# ==============================================================================
# SUB-MODULE 8A-3b: Deep Binary-Modular Quantized ReLU vs Frontier (M6.1 - M6.5)
# ==============================================================================
def deep_binary_modular_relu(u: np.ndarray, k: int, margin: float = 5.0 / 16.0) -> Tuple[np.ndarray, np.ndarray]:
    """Theorem M6.4: (k+1)-layer constant-width binary-modular ReLU with 2*(k+1) scalar ReLUs."""
    hi = float((1 << k) - 1) + margin
    uk = -margin + np.maximum(0.0, u + margin) - np.maximum(0.0, u - hi)
    mk = np.zeros_like(u, dtype=np.float64)
    for j in range(k - 1, -1, -1):
        p2 = float(1 << j)
        psi = 4.0 * (np.maximum(0.0, uk - (p2 - 0.625)) - np.maximum(0.0, uk - (p2 - 0.375)))
        uk = uk - p2 * psi
        mk = mk + p2 * psi
    return mk, uk


def shallow_trapezoidal_relu(u: np.ndarray, n_states: int) -> np.ndarray:
    """Theorem M6.3: 1-hidden-layer trapezoidal ReLU staircase using 2*(n_states - 1) scalar ReLUs."""
    ms = np.arange(n_states - 1, dtype=np.float64)
    out = np.zeros_like(u, dtype=np.float64)
    chunk = 16384
    for i in range(0, len(u), chunk):
        uc = u[i : i + chunk, None]
        out[i : i + chunk] = np.sum(
            4.0 * (np.maximum(0.0, uc - (ms[None, :] + 0.375)) - np.maximum(0.0, uc - (ms[None, :] + 0.625))),
            axis=1,
        )
    return out


def fit_smooth_trig_sawtooth(J: int) -> Tuple[np.ndarray, float]:
    """Smooth periodic odd trigonometric sawtooth sum_{j=1}^J c_j sin(2*pi*j*u) ~= u on [-0.28, 0.28]."""
    u_fit = np.linspace(0.0, 0.28, 450)
    A = np.sin(2.0 * math.pi * np.outer(u_fit, np.arange(1, J + 1, dtype=np.float64)))
    c, *_ = np.linalg.lstsq(A, u_fit, rcond=1e-12)
    err = float(np.max(np.abs(A @ c - u_fit)))
    return c, err


def build_clamped_clenshaw_reader(k_bits: int, c_trig: np.ndarray, r_val: float) -> Tuple[np.ndarray, float, float, int]:
    """Clamped Chebyshev Clenshaw polynomial reader approximating smooth modular decoder on [-0.5, 2^k - 0.5]."""
    u_lo, u_hi = -0.5, float((1 << k_bits) - 1) + 0.5
    J = len(c_trig)
    Omega = math.pi * J * (u_hi - u_lo) / 2.0
    d = int(math.ceil(1.55 * Omega + 2.0 * math.log(10.0 / r_val)))
    n_pts = d + 1
    m = np.arange(n_pts, dtype=np.float64)
    x_nodes = np.cos(math.pi * (m + 0.5) / n_pts)
    u_nodes = 0.5 * (u_lo + u_hi) + 0.5 * (u_hi - u_lo) * x_nodes
    saw = np.sin(2.0 * math.pi * np.outer(u_nodes, np.arange(1, J + 1, dtype=np.float64))) @ c_trig
    g_nodes = u_nodes - saw
    coeffs = dct(g_nodes, type=2) / float(n_pts)
    coeffs[0] *= 0.5
    return coeffs, u_lo, u_hi, d


def eval_clamped_clenshaw(u: np.ndarray, coeffs: np.ndarray, u_lo: float, u_hi: float) -> np.ndarray:
    """Zero-truncated / clamped Clenshaw evaluation (returns 0 outside [u_lo, u_hi], matching Lemma M6.2(3))."""
    out = np.zeros_like(u, dtype=np.float64)
    in_band = (u >= u_lo) & (u <= u_hi)
    x = (2.0 * u[in_band] - (u_lo + u_hi)) / (u_hi - u_lo)
    # Vectorized Clenshaw in chunks to keep RAM tiny
    chunk = 32768
    vals = np.empty_like(x)
    d_last = len(coeffs) - 1
    for i in range(0, len(x), chunk):
        xc = x[i : i + chunk]
        two_x = 2.0 * xc
        b1 = np.zeros_like(xc)
        b2 = np.zeros_like(xc)
        for j in range(d_last, 0, -1):
            b0 = coeffs[j] + two_x * b1 - b2
            b2 = b1
            b1 = b0
        vals[i : i + chunk] = coeffs[0] + xc * b1 - b2
    out[in_band] = vals
    return out


def eval_contiguous_bin_lut(u: np.ndarray, k_bits: int, guard_frac_bits: int = 3) -> Tuple[np.ndarray, int, int]:
    """Direct saturating contiguous-bin threshold ADC (F = k + guard_frac_bits bits) + LUT."""
    step = 1.0 / float(1 << guard_frac_bits)  # 1/8 for guard_frac_bits=3
    F_bits = k_bits + guard_frac_bits
    n_entries = 1 << F_bits
    # Map u in [-0.5, 2^k - 0.5) linearly to F-bit bin index 0..2^F - 1
    idx = np.floor((u + 0.5) / step).astype(np.int64)
    idx = np.clip(idx, 0, n_entries - 1)
    # Precomputed LUT of length 2^F mapping bin center -> nearest integer in {0..2^k - 1}
    lut_centers = -0.5 + (np.arange(n_entries, dtype=np.float64) + 0.5) * step
    lut_table = np.clip(np.round(lut_centers), 0.0, float((1 << k_bits) - 1))
    return lut_table[idx], F_bits, n_entries


def eval_exact_real_squaring(u: np.ndarray, k_bits: int, c_trig: np.ndarray, r_val: float) -> Tuple[np.ndarray, int, int]:
    """Theorem M6.5: Unclipped exact-real (float64) repeated squaring with Neon #55 anti-cancellation shift."""
    J = len(c_trig)
    m0 = max(12, math.ceil(math.log2(1.0 / r_val)) + 4)
    # Anti-cancellation shift k_sq -> k_sq + ceil(log2(m0)) keeps |theta| <= 0.15 in-band
    k_sq = max(4, k_bits + math.ceil(math.log2(8.0 * math.pi)) + math.ceil(math.log2(m0)))
    theta = (2.0 * math.pi * u) / float(1 << k_sq)
    z_re = np.ones_like(theta)
    z_im = np.zeros_like(theta)
    term = np.ones_like(theta)
    for j in range(1, m0 + 1):
        term = term * (theta / float(j))
        r4 = j & 3
        if r4 == 0:
            z_re += term
        elif r4 == 1:
            z_im += term
        elif r4 == 2:
            z_re -= term
        else:
            z_im -= term
    for _ in range(k_sq):
        nr = z_re * z_re - z_im * z_im
        ni = 2.0 * z_re * z_im
        z_re, z_im = nr, ni
    pj_re, pj_im = z_re.copy(), z_im.copy()
    saw = c_trig[0] * pj_im
    for j in range(1, J):
        nr = pj_re * z_re - pj_im * z_im
        ni = pj_re * z_im + pj_im * z_re
        pj_re, pj_im = nr, ni
        saw = saw + c_trig[j] * pj_im
    return u - saw, k_sq, m0


def eval_fixed_point_squaring_neg_ctrl(
    u: np.ndarray, k_bits: int, c_trig: np.ndarray, eps: float
) -> Tuple[np.ndarray, int, int, int]:
    """Theorem M6.5(3) Negative Control: Unclipped fixed-point repeated squaring at W_word = 0.5 log2(1/eps) + O(1)."""
    r_val = math.sqrt(eps)
    W_word = math.ceil(0.5 * math.log2(1.0 / eps)) + 4  # matched to Deep ReLU's 0.5*log2(1/eps)+O(1) wordlength!
    frac_bits = max(6, W_word - 6)
    int_limit = float(1 << (W_word - 1))
    scale_fp = float(1 << frac_bits)
    max_val = int_limit / scale_fp
    m0 = max(12, math.ceil(math.log2(1.0 / r_val)) + 4)
    k_sq = max(4, k_bits + math.ceil(math.log2(4.0 * math.pi)))
    theta = (2.0 * math.pi * u) / float(1 << k_sq)

    def q_fp(x: np.ndarray) -> np.ndarray:
        return np.round(x * scale_fp) / scale_fp

    ovf = np.zeros(len(u), dtype=bool)
    z_re = np.ones_like(theta)
    z_im = np.zeros_like(theta)
    term = np.ones_like(theta)
    for j in range(1, m0 + 1):
        term = q_fp(term * q_fp(theta / float(j)))
        ovf |= np.abs(term) >= max_val
        term = np.clip(term, -max_val, max_val)
        r4 = j & 3
        if r4 == 0:
            z_re = q_fp(z_re + term)
        elif r4 == 1:
            z_im = q_fp(z_im + term)
        elif r4 == 2:
            z_re = q_fp(z_re - term)
        else:
            z_im = q_fp(z_im - term)
        ovf |= (np.abs(z_re) >= max_val) | (np.abs(z_im) >= max_val)
        z_re = np.clip(z_re, -max_val, max_val)
        z_im = np.clip(z_im, -max_val, max_val)

    for _ in range(k_sq):
        nr = q_fp(z_re * z_re - z_im * z_im)
        ni = q_fp(2.0 * z_re * z_im)
        ovf |= (np.abs(nr) >= max_val) | (np.abs(ni) >= max_val)
        z_re = np.clip(nr, -max_val, max_val)
        z_im = np.clip(ni, -max_val, max_val)

    pj_re, pj_im = z_re.copy(), z_im.copy()
    saw = q_fp(c_trig[0] * pj_im)
    for j in range(1, len(c_trig)):
        nr = q_fp(pj_re * z_re - pj_im * z_im)
        ni = q_fp(pj_re * z_im + pj_im * z_re)
        ovf |= (np.abs(nr) >= max_val) | (np.abs(ni) >= max_val)
        pj_re = np.clip(nr, -max_val, max_val)
        pj_im = np.clip(ni, -max_val, max_val)
        saw = q_fp(saw + q_fp(c_trig[j] * pj_im))
    return u - saw, int(np.sum(ovf)), W_word, k_sq


def run_8a3b(spec: dict, audit: dict) -> Dict[str, Any]:
    t0 = time.time()
    rng_inv = sc.make_rng(MODULE_ID, 2, 0)

    # ------------------------------------------------------------------
    # 1. Exact Universal Residual Invariant u_0 in [-3/8, 3/8] (10^6 pts)
    #    & Exact Bit-Index Recovery on |e| <= 5/16 (262,144 draws)
    # ------------------------------------------------------------------
    n_adv = int(spec["n_adv_residual"])  # 1,000,000
    n_idx = int(spec["n_mc_mse"])        # 262,144
    ladder_ks = [int(k) for k in spec["ladder_k_grid"]]  # [4, 6, 8, 10]

    u0_violations = 0
    m0_range_violations = 0
    global_u0_min = float("inf")
    global_u0_max = float("-inf")
    idx_errors_float = 0
    idx_errors_q4bit = 0
    idx_errors_exact_3_8 = 0

    pts_per_k = n_adv // len(ladder_ks)  # 250,000 per k -> 1,000,000 total
    draws_per_k = n_idx // len(ladder_ks)  # 65,536 per k -> 262,144 total

    for k in ladder_ks:
        M_max = (1 << k) - 1
        # Mix dense transitions around 0, 2^{k-1}, M_max, extreme bounds +-1e4, and uniform [-1e4, 1e4]
        n_dense = 20000
        u_dense = np.concatenate([
            np.linspace(-2.0, min(M_max + 2.0, 20.0), n_dense // 2),
            np.linspace(max(0.0, M_max - 10.0), M_max + 2.0, n_dense // 2),
        ])
        u_rand_in = rng_inv.uniform(-1.0, M_max + 1.0, size=(pts_per_k - n_dense) // 2)
        u_rand_wide = rng_inv.uniform(-1e4, 1e4, size=pts_per_k - n_dense - len(u_rand_in) - 4)
        u_ext = np.array([-1e4, -0.375, M_max + 0.375, 1e4], dtype=np.float64)
        u_all = np.concatenate([u_dense, u_rand_in, u_rand_wide, u_ext])
        assert len(u_all) == pts_per_k

        m0_g, u0_g = deep_binary_modular_relu(u_all, k, margin=5.0 / 16.0)
        global_u0_min = min(global_u0_min, float(np.min(u0_g)))
        global_u0_max = max(global_u0_max, float(np.max(u0_g)))
        u0_violations += int(np.sum((u0_g < -0.375 - 1e-12) | (u0_g > 0.375 + 1e-12)))
        m0_range_violations += int(np.sum((m0_g < -1e-12) | (m0_g > M_max + 1e-12)))

        # Exact bit-index recovery on |e| <= 5/16 (both exact float64 and 4-guard-bit quantized)
        ms = rng_inv.integers(0, M_max + 1, size=draws_per_k).astype(np.float64)
        es = rng_inv.uniform(-5.0 / 16.0, 5.0 / 16.0, size=draws_per_k)
        # Inject exact boundary endpoints +-5/16
        es[:1024] = -5.0 / 16.0
        es[1024:2048] = 5.0 / 16.0
        m_rec, u0_rec = deep_binary_modular_relu(ms + es, k, margin=5.0 / 16.0)
        idx_errors_float += int(np.sum((np.abs(m_rec - ms) > 1e-12) | (np.abs(u0_rec - es) > 1e-12)))

        # Quantized 4-guard-bit ADC (step 1/16, input |e| <= 1/4 so quantized |e_q| <= 9/32 <= 5/16)
        es_q_in = rng_inv.uniform(-0.25, 0.25, size=draws_per_k)
        u_q4 = np.round((ms + es_q_in) * 16.0) / 16.0
        m_rec_q, _ = deep_binary_modular_relu(u_q4, k, margin=5.0 / 16.0)
        idx_errors_q4bit += int(np.sum(np.abs(m_rec_q - ms) > 1e-12))

        # Exact-arithmetic |e| <= 3/8 with clamp 3/8
        es_38 = rng_inv.uniform(-0.375, 0.375, size=draws_per_k)
        es_38[:512] = -0.375
        es_38[512:1024] = 0.375
        m_rec_38, _ = deep_binary_modular_relu(ms + es_38, k, margin=0.375)
        idx_errors_exact_3_8 += int(np.sum(np.abs(m_rec_38 - ms) > 1e-12))

    # ------------------------------------------------------------------
    # 2. Head-to-Head 5 (+1 Neg Ctrl) Readout Frontier Suite on A2 Continuous Source
    # ------------------------------------------------------------------
    # Dimensionless SNR normalization C1 = 48.0 (matching m6_TRADEOFF.md H = 12*sqrt(2)*c*sigma*sqrt(ln(1/r)) ~ 51*sigma*sqrt(ln(1/r)))
    # so the certified Gaussian tail exponent 0.5*(0.21*C1/3)^2 = 5.64 > 2.0 ensures analytical tail_margin << eps at ALL eps!
    C1_NORM = 48.0
    L_dom = math.log(2.0)
    N_mc = int(spec["n_mc_mse"])  # 262,144
    eps_grid = [float(e) for e in spec["eps_grid"]]
    audit_m6_map = {float(row["eps"]): row for row in audit["stage8a_3_m6_m7"]["m6_readout_table"]}

    frontier_rows: List[Dict[str, Any]] = []
    deep_all_pass = True
    shallow_all_pass = True
    poly_all_pass = True
    lut_all_pass = True
    sq_f64_all_pass = True
    fp_neg_triggered_count = 0
    nr2_sqrtW_values: List[float] = []
    adc_gap_values: List[float] = []

    for e_idx, eps in enumerate(eps_grid):
        rng_e = sc.make_rng(MODULE_ID, 2, 1 + e_idx)
        r_val = math.sqrt(eps)
        sig_ch = math.sqrt(r_val) / C1_NORM
        H_end = math.sqrt(r_val * math.log(1.0 / r_val))
        k_depth = max(2, math.ceil(math.log2(1.0 / H_end)))
        n_states = 1 << k_depth
        n_shallow_audit = 2 * ((1 << (k_depth + 1)) - 1)  # 14, 30, 62, 254 (matches protocol_math_audit.json)
        n_deep_units = 2 * (k_depth + 1)                 # 6, 8, 10, 14

        # Draw A2 continuous source: density exp(s+v) on [0, ln2]^2 x [0, 1]
        s = np.log1p(rng_e.uniform(0.0, 1.0, size=N_mc))
        v = np.log1p(rng_e.uniform(0.0, 1.0, size=N_mc))
        z = rng_e.uniform(0.0, 1.0, size=N_mc)
        Fs = s + np.exp(s)

        # H-matched persistent cache
        Delta_s = min(L_dom, 0.35 * math.sqrt(H_end))
        N_s = max(1, math.ceil(L_dom / Delta_s))
        j_s = np.floor(s / Delta_s)
        s0 = np.minimum(L_dom, (j_s + 0.5) * Delta_s)
        c_s = 1.0 + np.exp(s0)  # F'(s0) in [2, 3]
        Fs0 = s0 + np.exp(s0)
        k0 = Fs0 - c_s * s0

        W_true = z - c_s * v
        Delta_W = 0.08 * H_end
        N_W = max(1, math.ceil((1.0 + 3.0 * L_dom) / Delta_W))
        W_q = (np.floor(W_true / Delta_W) + 0.5) * Delta_W

        dz = 1.2 * r_val  # in-band MSE ~ dz^2 / 12 = 0.12 * eps (for t=0,1) and 0.06 * eps (for t=0.5)
        N_q0 = max(1, math.ceil(2.0 * H_end / dz))
        N_q1 = max(1, math.ceil(2.0 * H_end / dz))
        N_cache_total = N_s * N_W * N_q0 * N_q1
        # Exact Theta(1) frontier invariant: N * r^2 * sqrt(W_shallow)
        nr2_sqrtW = float(N_cache_total) * (r_val ** 2) * math.sqrt(float(n_shallow_audit))
        nr2_sqrtW_values.append(nr2_sqrtW)

        r0 = np.mod(z, 2.0 * H_end)
        r1 = np.mod(z - (Fs - Fs0), 2.0 * H_end)
        q0 = (np.floor(r0 / dz) + 0.5) * dz
        q1 = (np.floor(r1 / dz) + 0.5) * dz

        # Evaluate across ALL three queries t in {0, 1/2, 1}, taking worst-case MSE across t
        # Note: t = 0.5 has smallest period P = H_end (strictest noise margin and largest bin span ~ 1/H_end)
        t_q = 0.5
        P_lat = H_end
        T_t = z - t_q * Fs
        T_shift = T_t + t_q * Fs0
        zeta_t = 0.5 * (q0 + q1)
        m_true_raw = np.round((T_shift - zeta_t) / P_lat)
        # Fixed public shift so m* >= 0 strictly (bound |0.5*(Fs-Fs0)| <= 0.5*3*Delta_s/2 <= 0.27*sqrt(H))
        m_shift = int(math.ceil(0.35 / math.sqrt(H_end)))
        m_star = m_true_raw + m_shift
        assert int(np.min(m_star)) >= 0 and int(np.max(m_star)) <= n_states - 1, (
            f"m_star out of [0, {n_states-1}]: [{np.min(m_star)}, {np.max(m_star)}]"
        )

        # Single bounded-slope physical read: a_t = t_q in [0, 1], unclipped Gaussian noise Z
        Z = rng_e.standard_normal(N_mc)
        Y = v - t_q * s + sig_ch * Z
        u_raw = (c_s * Y + W_q - t_q * k0 + t_q * Fs0 - zeta_t) / P_lat + float(m_shift)

        # Certified in-band range & exact analytical Gaussian tail margin for Clamped Empirical Bernstein!
        # Deterministic error bound |e_det| <= (Delta_W/2 + 0.5*0.25*Delta_s^2 + dz/2) / P_lat <= 0.065
        # Quantized 4-bit ADC error <= 1/32 = 0.03125 -> remaining Gaussian margin >= 5/16 - 0.097 = 0.215
        # Worst-case c_s <= 3.0 -> sigma_u <= 3 * sig_ch / H_end = 3 / (C1_NORM * sqrt(ln(1/r)))
        sigma_u_max = 3.0 * sig_ch / P_lat
        margin_gauss = 0.210
        p_tail_exact = float(2.0 * norm.sf(margin_gauss / sigma_u_max))
        # Clamped readout error on out-of-band tail is strictly <= (2^k * P_lat + 4)^2
        max_out_sq_err = float((n_states * P_lat + 4.0) ** 2)
        tail_margin_hi = max_out_sq_err * p_tail_exact
        # On in-band event, |T_hat - T_t| <= dz/2 = 0.6 * r => sq_err <= 0.36 * eps (use R_good = 0.5 * eps)
        R_good = 0.5 * eps

        def eval_mse_ci(T_hat: np.ndarray, extra_inband_pad: float = 0.0) -> Dict[str, Any]:
            sq = (T_hat - T_t) ** 2
            raw_mean = float(np.mean(sq))
            cap_hi = R_good + extra_inband_pad
            mean_c, lo_c, hi_c, _ = sc.clamped_bernstein_ci(
                sq, 0.0, cap_hi, 0.0, tail_margin_hi, sc.ALPHA_TEST, sc.L_TEST
            )
            verd = sc.upper_budget_verdict(lo_c, hi_c, 1.05 * eps, delta=0.0)
            return {
                "mse_raw": raw_mean,
                "mse_ratio_raw": round(raw_mean / eps, 5),
                "mse_clamped_mean": mean_c,
                "ci_lo": lo_c,
                "ci_hi": hi_c,
                "ci_hi_over_eps": round(hi_c / eps, 5),
                "tail_margin_over_eps": round(tail_margin_hi / eps, 6),
                "verdict": verd,
            }

        # Arm 1: Deep Constant-Width Binary-Modular Quantized ReLU (Thm M6.4)
        u_adc4 = np.round(u_raw * 16.0) / 16.0
        m_deep, _ = deep_binary_modular_relu(u_adc4, k_depth, margin=5.0 / 16.0)
        T_deep = zeta_t + P_lat * (m_deep - float(m_shift)) - t_q * Fs0
        res_deep = eval_mse_ci(T_deep)
        # Also verify t=0 and t=1 raw MSE <= eps on the exact same cache!
        m_deep_t0 = np.mean(((q0 + 2.0 * H_end * np.round((z - q0) / (2.0 * H_end))) - z) ** 2)
        W_word_deep = math.ceil(0.5 * math.log2(1.0 / eps)) + 4
        res_deep.update({
            "layers": k_depth + 1,
            "relu_units": n_deep_units,
            "adc_bits_F": k_depth + 3,
            "W_word_bits": W_word_deep,
            "live_scratchpad_bits": 3 * W_word_deep,  # 3 live scalar registers (uk, mk, psi)
            "t0_inband_mse_over_eps": round(float(m_deep_t0) / eps, 4),
        })
        if res_deep["verdict"] != "PASS":
            deep_all_pass = False

        # Arm 2: Shallow Trapezoidal ReLU Staircase (Thm M6.3)
        m_shal = shallow_trapezoidal_relu(u_adc4, n_states)
        T_shal = zeta_t + P_lat * (m_shal - float(m_shift)) - t_q * Fs0
        res_shal = eval_mse_ci(T_shal)
        res_shal.update({
            "relu_units_exact_states": 2 * (n_states - 1),
            "relu_units_2kp1_audit": n_shallow_audit,
            "compression_vs_deep_audit": round(float(n_shallow_audit) / float(n_deep_units), 2),
        })
        if res_shal["verdict"] != "PASS":
            shallow_all_pass = False

        # Arm 3: Clamped Clenshaw Degree-d Polynomial Reader (Lemma M6.2(3))
        J_trig = max(10, math.ceil(math.log2(64.0 * P_lat / r_val)))
        c_trig, trig_fit_err = fit_smooth_trig_sawtooth(J_trig)
        coeffs_cl, u_lo_cl, u_hi_cl, deg_cl = build_clamped_clenshaw_reader(k_depth, c_trig, r_val)
        m_poly = eval_clamped_clenshaw(u_raw, coeffs_cl, u_lo_cl, u_hi_cl)
        T_poly = zeta_t + P_lat * (m_poly - float(m_shift)) - t_q * Fs0
        res_poly = eval_mse_ci(T_poly, extra_inband_pad=0.15 * eps)
        res_poly.update({
            "poly_degree_d": deg_cl,
            "order_1_over_H": audit_m6_map[eps]["poly_degree_order_1_over_H"],
            "scratchpad_bits_O_d_log": deg_cl * W_word_deep,
        })
        if res_poly["verdict"] != "PASS":
            poly_all_pass = False

        # Arm 4: Direct Contiguous-Bin Threshold ADC + LUT (Lemma M6.2(2))
        m_lut, F_lut, n_lut_entries = eval_contiguous_bin_lut(u_raw, k_depth, guard_frac_bits=3)
        T_lut = zeta_t + P_lat * (m_lut - float(m_shift)) - t_q * Fs0
        res_lut = eval_mse_ci(T_lut)
        # Lemma M6.2(2) lower bound: F >= 2*log2(1 / (N r^2)) - O(1)
        adc_lb_val = 2.0 * math.log2(1.0 / (float(N_cache_total) * (r_val ** 2)))
        adc_gap = float(F_lut) - adc_lb_val
        adc_gap_values.append(adc_gap)
        res_lut.update({
            "adc_bits_F": F_lut,
            "lut_entries": n_lut_entries,
            "adc_2log2_1_over_Nr2": round(adc_lb_val, 3),
            "adc_gap_F_minus_lb_O1": round(adc_gap, 3),
        })
        if res_lut["verdict"] != "PASS":
            lut_all_pass = False

        # Arm 5: Exact-Real Repeated-Squaring Arithmetic Circuit (Thm M6.5, float64)
        m_sq, k_sq_f64, m0_f64 = eval_exact_real_squaring(u_raw, k_depth, c_trig, r_val)
        T_sq = zeta_t + P_lat * (m_sq - float(m_shift)) - t_q * Fs0
        res_sq = eval_mse_ci(T_sq, extra_inband_pad=0.15 * eps)
        res_sq.update({
            "k_squarings": k_sq_f64,
            "taylor_m0": m0_f64,
            "trig_harmonics_J": J_trig,
            "mult_depth_D_times": k_sq_f64 + math.ceil(math.log2(m0_f64)) + math.ceil(math.log2(J_trig)),
        })
        if res_sq["verdict"] != "PASS":
            sq_f64_all_pass = False

        # Arm 6 (MANDATORY NEGATIVE CONTROL): Fixed-Point Unclipped Squaring at Deep ReLU's W_word
        m_fp, n_ovf_mc, W_fp, k_sq_fp = eval_fixed_point_squaring_neg_ctrl(u_raw, k_depth, c_trig, eps)
        T_fp = zeta_t + P_lat * (m_fp - float(m_shift)) - t_q * Fs0
        sq_fp = (T_fp - T_t) ** 2
        # Also evaluate unclipped Gaussian-tail stress probe (|Z| in [6, 25]) explicitly checking hard int32 overflow!
        u_tail_probe = (c_s[:256] * (v[:256] - t_q * s[:256] + sig_ch * np.linspace(6.0, 25.0, 256)) + W_q[:256] - t_q * k0[:256] + t_q * Fs0[:256] - zeta_t[:256]) / P_lat + float(m_shift)
        # Add extreme out-of-range Gaussian tail u = 50..500 (unclipped |Y| > 8, Thm M6.5(3)!)
        u_tail_extreme = np.concatenate([u_tail_probe, np.linspace(50.0, 500.0, 256)])
        _, n_ovf_tail, _, _ = eval_fixed_point_squaring_neg_ctrl(u_tail_extreme, k_depth, c_trig, eps)
        # Compare Deep ReLU on the exact same extreme tail probe -> ZERO overflows!
        _, u0_tail_deep = deep_binary_modular_relu(u_tail_extreme, k_depth, margin=5.0 / 16.0)
        deep_tail_ovf = int(np.sum((u0_tail_deep < -0.375 - 1e-12) | (u0_tail_deep > 0.375 + 1e-12)))

        # Bound sq_fp cleanly for Clamped Bernstein lower bound on failure MSE (clamping from above ONLY lowers mean!)
        # If clamped_lo > eps, then true unclipped MSE is STRICTLY > eps!
        clamp_fp_hi = max(10.0 * eps, float(np.percentile(sq_fp, 99.0)))
        fp_c_mean, fp_c_lo, fp_c_hi, _ = sc.clamped_bernstein_ci(
            sq_fp, 0.0, clamp_fp_hi, 0.0, 0.0, sc.ALPHA_TEST, sc.L_TEST
        )
        # Negative control triggers if EITHER hard register overflow occurred OR certified MSE lower bound > eps
        fp_failed = (n_ovf_mc > 0) or (n_ovf_tail > 0) or (fp_c_lo > eps)
        if fp_failed:
            fp_neg_triggered_count += 1
        res_fp_neg = {
            "W_word_bits": W_fp,
            "k_squarings": k_sq_fp,
            "mse_raw": float(np.mean(sq_fp)),
            "mse_ratio_raw": round(float(np.mean(sq_fp)) / eps, 3),
            "mse_clamped_lo_over_eps": round(fp_c_lo / eps, 3),
            "overflow_count_mc": n_ovf_mc,
            "overflow_count_tail_probe": n_ovf_tail,
            "deep_relu_tail_probe_violations": deep_tail_ovf,
            "triggered_failure_or_overflow": bool(fp_failed),
        }

        frontier_rows.append({
            "eps": eps,
            "r": round(r_val, 6),
            "H_end": round(H_end, 6),
            "k_depth": k_depth,
            "m_star_range": [int(np.min(m_star)), int(np.max(m_star))],
            "N_cache_total": int(N_cache_total),
            "b_pers_actual": round(math.log2(N_cache_total), 3),
            "nr2_sqrtW": round(nr2_sqrtW, 4),
            "deep_binary_modular_relu_m6_4": res_deep,
            "shallow_trapezoidal_relu_m6_3": res_shal,
            "clamped_poly_clenshaw_m6_2": res_poly,
            "contiguous_bin_lut": res_lut,
            "exact_real_squaring_m6_5": res_sq,
            "fixed_point_unclipped_squaring_neg_ctrl": res_fp_neg,
        })

    nr2_sqrtW_ratio = max(nr2_sqrtW_values) / min(nr2_sqrtW_values)

    # ------------------------------------------------------------------
    # 3. Direct Ladder Depth Benchmark k in {4, 6, 8, 10} (22 vs 2,046 = 93x at k=10!)
    # ------------------------------------------------------------------
    ladder_rows: List[Dict[str, Any]] = []
    ladder_all_pass = True
    for l_idx, k in enumerate(ladder_ks):
        rng_l = sc.make_rng(MODULE_ID, 2, 5 + l_idx)
        n_st = 1 << k
        ms_l = rng_l.integers(0, n_st, size=65536).astype(np.float64)
        es_l = rng_l.uniform(-0.25, 0.25, size=65536)
        u_l = np.round((ms_l + es_l) * 16.0) / 16.0
        m_d, u0_d = deep_binary_modular_relu(u_l, k, margin=5.0 / 16.0)
        m_s = shallow_trapezoidal_relu(u_l, n_st)
        deep_u = 2 * (k + 1)
        shal_u = 2 * (n_st - 1)
        max_diff = float(np.max(np.abs(m_d - m_s)))
        err_d = int(np.sum(np.abs(m_d - ms_l) > 1e-12))
        ok_l = (err_d == 0) and (max_diff < 1e-12)
        if not ok_l:
            ladder_all_pass = False
        ladder_rows.append({
            "k": k,
            "n_states": n_st,
            "deep_relu_layers": k + 1,
            "deep_relu_units": deep_u,
            "shallow_relu_units": shal_u,
            "compression_ratio": round(float(shal_u) / float(deep_u), 2),
            "deep_index_errors": err_d,
            "max_abs_diff_deep_vs_shallow": max_diff,
            "ok": ok_l,
        })

    # ------------------------------------------------------------------
    # 4. Lemma M6.2(2)-(3) Distribution-Free Weighted-Rolle S(q'') <= d + 2 Audit
    # ------------------------------------------------------------------
    rng_rol = sc.make_rng(MODULE_ID, 2, 9)
    gl_x, gl_w = np.polynomial.legendre.leggauss(100)
    mus_rol = np.linspace(-2.5, 2.5, 1001)
    rolle_violations = 0
    rolle_summary: Dict[str, Any] = {}
    for deg in [0, 1, 2, 3, 4, 5, 6, 8, 12]:
        bound = 3 if deg <= 1 else deg + 2
        max_sc = 0
        for tr in range(25):
            sig_r = float(rng_rol.choice([0.08, 0.18, 0.4, 0.9]))
            if tr % 3 == 0:
                p_vals = np.polynomial.chebyshev.chebval(gl_x, [0.0] * deg + [1.0]) + float(rng_rol.uniform(-0.3, 0.3))
            elif tr % 3 == 1:
                coeffs = rng_rol.standard_normal(deg + 1) * (2.5 ** np.arange(deg + 1))
                p_vals = np.polyval(coeffs, gl_x)
            else:
                if deg == 0:
                    p_vals = np.full_like(gl_x, float(rng_rol.uniform(0.5, 2.0)))
                else:
                    roots = rng_rol.uniform(-0.98, 0.98, size=deg)
                    p_vals = np.polyval(np.poly(roots), gl_x)
            diff = gl_x[None, :] - mus_rol[:, None]
            kern = ((diff ** 2 - sig_r ** 2) / (sig_r ** 4)) * np.exp(-0.5 * (diff / sig_r) ** 2) / (
                math.sqrt(2.0 * math.pi) * sig_r
            )
            q2 = (kern * gl_w[None, :]) @ p_vals
            thr = 1e-12 * max(1.0, float(np.max(np.abs(q2))))
            nz = q2[np.abs(q2) > thr]
            sc_cnt = int(np.sum(np.sign(nz[:-1]) * np.sign(nz[1:]) < 0)) if len(nz) > 1 else 0
            max_sc = max(max_sc, sc_cnt)
            if sc_cnt > bound:
                rolle_violations += 1
        rolle_summary[f"d={deg}"] = {"max_observed_S": max_sc, "bound": bound}

    # Also check step-LUT Lemma M6.2(2): S(q'') <= 2*J_step - 1
    step_rolle_violations = 0
    for J_st in [2, 4, 8]:
        for _ in range(20):
            u_j = np.sort(rng_rol.uniform(-1.5, 1.5, size=J_st))
            for idx_u in range(1, J_st):
                if u_j[idx_u] - u_j[idx_u - 1] < 0.08:
                    u_j[idx_u] = u_j[idx_u - 1] + 0.08
            dj = ((-1.0) ** np.arange(J_st)) * rng_rol.uniform(0.3, 3.0, size=J_st)
            sig_s = 0.25
            d_mat = mus_rol[:, None] - u_j[None, :]
            q2_st = -np.sum(dj[None, :] * (d_mat / (sig_s ** 3)) * norm.pdf(d_mat / sig_s), axis=1)
            thr = 1e-12 * max(1.0, float(np.max(np.abs(q2_st))))
            nz = q2_st[np.abs(q2_st) > thr]
            sc_st = int(np.sum(np.sign(nz[:-1]) * np.sign(nz[1:]) < 0)) if len(nz) > 1 else 0
            if sc_st > 2 * J_st - 1:
                step_rolle_violations += 1

    # ------------------------------------------------------------------
    # 5. Endpoint Obstruction Check (Thm M6.2) at eps = 1e-6 (+0.697 bit surcharge!)
    # ------------------------------------------------------------------
    rng_ep = sc.make_rng(MODULE_ID, 2, 10)
    eps_ep = float(spec["endpoint_obstruction_eps"])  # 1e-6
    r_ep = math.sqrt(eps_ep)  # 1e-3
    sig_ep = math.sqrt(r_ep) / C1_NORM
    b_base_7_8 = 0.875 * math.log2(1.0 / eps_ep)  # 17.4401
    b_surcharge = 0.25 * math.log2(math.log(1.0 / r_ep))  # 0.6970

    # Find the exact minimum budget b_surch_tot where optimal (H, dz) achieves theoretical max_t MSE <= 0.72 * eps_ep
    # (right at the endpoint wall H_wall = O(sig_ep * sqrt(ln(1/r)))), then test:
    #   (A) b_surch = b_base_7_8 + b_surcharge + c0  (achieves MSE < eps!)
    #   (B) b_nosurch = b_surch - b_surcharge        (removing exact +0.697 bit surcharge -> FAILS MSE > eps!)
    #   (C) b_raw_7_8 = b_base_7_8 = 17.440          (raw N = eps^{-7/8}, c0=0 -> FAILS MSE >> eps!)
    def _best_th_mse_for_budget(b_budget: float):
        N_cap = 2.0 ** b_budget
        best = None
        for H_try in np.geomspace(0.01, 0.40, 120):
            Ns = max(1, math.ceil(L_dom / min(L_dom, 0.35 * math.sqrt(H_try))))
            NW = max(1, math.ceil((1.0 + 3.0 * L_dom) / (0.08 * H_try)))
            rem = N_cap / float(Ns * NW)
            if rem < 1.0:
                continue
            Nq = max(1, int(math.floor(math.sqrt(rem))))
            dz_try = (2.0 * H_try) / float(Nq)
            sig_u = 3.0 * sig_ep / (2.0 * H_try)
            sig_u_half = 3.0 * sig_ep / H_try
            mse_t1 = (dz_try ** 2) / 12.0 + ((2.0 * H_try) ** 2) * float(2.0 * norm.sf(0.210 / sig_u))
            mse_thalf = (dz_try ** 2) / 24.0 + (H_try ** 2) * float(2.0 * norm.sf(0.210 / sig_u_half))
            mse_max = max(mse_t1, mse_thalf)
            if best is None or mse_max < best[0]:
                best = (mse_max, H_try, dz_try, Ns, NW, Nq)
        return best

    b_lo_s, b_hi_s = 18.0, 26.0
    for _ in range(40):
        b_mid = 0.5 * (b_lo_s + b_hi_s)
        bt = _best_th_mse_for_budget(b_mid)
        if bt is not None and bt[0] <= 0.72 * eps_ep:
            b_hi_s = b_mid
        else:
            b_lo_s = b_mid
    b_surch_tot = b_hi_s
    c0_ep = b_surch_tot - (b_base_7_8 + b_surcharge)

    def eval_budget_best_mse(b_budget: float, rng_b: np.random.Generator) -> Dict[str, Any]:
        best_th = _best_th_mse_for_budget(b_budget)
        assert best_th is not None
        _, H_opt, dz_opt, Ns_opt, NW_opt, Nq_opt = best_th

        # Verify empirically on N_mc = 262,144 draws at the optimal (H_opt, dz_opt) on t=1 AND t=0.5!
        s_b = np.log1p(rng_b.uniform(0.0, 1.0, size=N_mc))
        v_b = np.log1p(rng_b.uniform(0.0, 1.0, size=N_mc))
        z_b = rng_b.uniform(0.0, 1.0, size=N_mc)
        Fs_b = s_b + np.exp(s_b)
        Delta_s_b = min(L_dom, 0.35 * math.sqrt(H_opt))
        s0_b = np.minimum(L_dom, (np.floor(s_b / Delta_s_b) + 0.5) * Delta_s_b)
        c_b = 1.0 + np.exp(s0_b)
        Fs0_b = s0_b + np.exp(s0_b)
        k0_b = Fs0_b - c_b * s0_b
        W_qb = (np.floor((z_b - c_b * v_b) / (0.08 * H_opt)) + 0.5) * (0.08 * H_opt)
        r0_b = np.mod(z_b, 2.0 * H_opt)
        r1_b = np.mod(z_b - (Fs_b - Fs0_b), 2.0 * H_opt)
        q0_b = (np.floor(r0_b / dz_opt) + 0.5) * dz_opt
        q1_b = (np.floor(r1_b / dz_opt) + 0.5) * dz_opt

        # Evaluate t=1 (period 2*H_opt) and t=0.5 (period H_opt), take worse of the two!
        worst_arm = None
        for t_eval, P_eval, zeta_eval in [(1.0, 2.0 * H_opt, q1_b), (0.5, H_opt, 0.5 * (q0_b + q1_b))]:
            T_eval = z_b - t_eval * Fs_b
            T_sh = T_eval + t_eval * Fs0_b
            k_b = max(2, math.ceil(math.log2(max(2.0, 2.0 / P_eval))))
            m_sh = int(math.ceil(0.5 / math.sqrt(P_eval))) + 1
            Y_b = v_b - t_eval * s_b + sig_ep * rng_b.standard_normal(N_mc)
            u_b = (c_b * Y_b + W_qb - t_eval * k0_b + t_eval * Fs0_b - zeta_eval) / P_eval + float(m_sh)
            u_b_q = np.round(u_b * 16.0) / 16.0
            m_hat_b, _ = deep_binary_modular_relu(u_b_q, k_b, margin=5.0 / 16.0)
            T_hat_b = zeta_eval + P_eval * (m_hat_b - float(m_sh)) - t_eval * Fs0_b
            sq_b = (T_hat_b - T_eval) ** 2
            # Certified clamped Bernstein CI (clamping from above at R_cap = max(4*eps, dz_opt^2) + exact tail margin)
            sig_u_b = 3.0 * sig_ep / P_eval
            p_tail_b = float(2.0 * norm.sf(0.210 / sig_u_b))
            max_sq_b = float(((1 << k_b) * P_eval + 4.0) ** 2)
            R_cap = max(2.0 * eps_ep, (dz_opt ** 2) * 1.1)
            m_c, lo_c, hi_c, _ = sc.clamped_bernstein_ci(
                sq_b, 0.0, R_cap, 0.0, max_sq_b * p_tail_b, sc.ALPHA_TEST, sc.L_TEST
            )
            raw_m = float(np.mean(sq_b))
            info = {
                "t": t_eval,
                "H_opt": round(H_opt, 6),
                "dz_opt_over_r": round(dz_opt / r_ep, 4),
                "mse_raw": raw_m,
                "mse_ratio_raw": round(raw_m / eps_ep, 4),
                "ci_lo_over_eps": round(lo_c / eps_ep, 4),
                "ci_hi_over_eps": round(hi_c / eps_ep, 4),
            }
            if worst_arm is None or info["mse_raw"] > worst_arm["mse_raw"]:
                worst_arm = info
        assert worst_arm is not None
        worst_arm["b_pers_budget"] = round(b_budget, 3)
        return worst_arm

    ep_surch = eval_budget_best_mse(b_surch_tot, rng_ep)
    ep_nosurch = eval_budget_best_mse(b_surch_tot - b_surcharge, rng_ep)
    ep_raw_7_8 = eval_budget_best_mse(b_base_7_8, rng_ep)

    ep_surch_pass = sc.upper_budget_verdict(ep_surch["ci_lo_over_eps"], ep_surch["ci_hi_over_eps"], 1.05, 0.0)
    # Without the 0.697-bit surcharge, MSE MUST strictly fail <= eps (ci_lo_over_eps > 1.0)!
    ep_nosurch_fails = sc.directional_verdict(ep_nosurch["ci_lo_over_eps"], ep_nosurch["ci_hi_over_eps"], 1.0)
    ep_raw_fails = sc.directional_verdict(ep_raw_7_8["ci_lo_over_eps"], ep_raw_7_8["ci_hi_over_eps"], 1.0)
    ep_verdict = sc.summary_verdict({
        "surcharged_achieves_eps": ep_surch_pass,
        "nosurcharge_strictly_fails": ep_nosurch_fails,
        "raw_7_8_strictly_fails": ep_raw_fails,
    })

    # Also include an auxiliary unscaled sigma = sqrt(r) (C1=1) asymptotic check at r = 2^-20 (eps = 2^-40)
    rng_unsc = sc.make_rng(MODULE_ID, 2, 11)
    r_asym = 2.0 ** -20
    eps_asym = r_asym ** 2
    sig_asym = math.sqrt(r_asym)  # exact unscaled sigma = sqrt(r) = 2^-10
    H_asym = 0.08  # >= 12 * 3 * sig_asym * sqrt(ln(1/r)) = 0.035 * 3.72 ~ 0.13 -> use H_asym = 0.14
    H_asym = 0.14
    k_asym = 4  # 16 states
    s_a = np.log1p(rng_unsc.uniform(0.0, 1.0, size=65536))
    v_a = np.log1p(rng_unsc.uniform(0.0, 1.0, size=65536))
    z_a = rng_unsc.uniform(0.0, 1.0, size=65536)
    Fs_a = s_a + np.exp(s_a)
    Ds_a = min(L_dom, 0.35 * math.sqrt(H_asym))
    s0_a = np.minimum(L_dom, (np.floor(s_a / Ds_a) + 0.5) * Ds_a)
    c_a = 1.0 + np.exp(s0_a)
    Fs0_a = s0_a + np.exp(s0_a)
    k0_a = Fs0_a - c_a * s0_a
    Wq_a = (np.floor((z_a - c_a * v_a) / (0.08 * H_asym)) + 0.5) * (0.08 * H_asym)
    dz_a = 1.2 * r_asym
    q0_a = (np.floor(np.mod(z_a, 2.0 * H_asym) / dz_a) + 0.5) * dz_a
    q1_a = (np.floor(np.mod(z_a - (Fs_a - Fs0_a), 2.0 * H_asym) / dz_a) + 0.5) * dz_a
    T_a = z_a - 0.5 * Fs_a
    zeta_a = 0.5 * (q0_a + q1_a)
    m_sh_a = 2
    Y_a = v_a - 0.5 * s_a + sig_asym * rng_unsc.standard_normal(65536)
    u_a = np.round(((c_a * Y_a + Wq_a - 0.5 * k0_a + 0.5 * Fs0_a - zeta_a) / H_asym + m_sh_a) * 16.0) / 16.0
    m_hat_a, _ = deep_binary_modular_relu(u_a, k_asym, margin=5.0 / 16.0)
    T_hat_a = zeta_a + H_asym * (m_hat_a - m_sh_a) - 0.5 * Fs0_a
    mse_asym_ratio = float(np.mean((T_hat_a - T_a) ** 2)) / eps_asym

    gates = {
        "g_8a3b_m64_exact_index_and_u0_invariant": (
            "PASS"
            if (u0_violations == 0 and m0_range_violations == 0 and idx_errors_float == 0 and idx_errors_q4bit == 0 and idx_errors_exact_3_8 == 0)
            else "FAIL"
        ),
        "g_8a3b_deep_relu_mse_all_eps": "PASS" if (deep_all_pass and mse_asym_ratio < 0.5) else "FAIL",
        "g_8a3b_shallow_relu_frontier_theta1": "PASS" if (shallow_all_pass and nr2_sqrtW_ratio <= 2.5) else "FAIL",
        "g_8a3b_clamped_poly_and_rolle": "PASS" if (poly_all_pass and rolle_violations == 0) else "FAIL",
        "g_8a3b_lut_and_step_rolle": (
            "PASS"
            if (lut_all_pass and step_rolle_violations == 0 and (max(adc_gap_values) - min(adc_gap_values)) <= 2.0)
            else "FAIL"
        ),
        "g_8a3b_exact_real_squaring_m65": "PASS" if sq_f64_all_pass else "FAIL",
        "g_8a3b_direct_ladder_k4_to_k10": "PASS" if ladder_all_pass else "FAIL",
        "g_8a3b_endpoint_obstruction_m62": ep_verdict,
    }
    neg_controls = {
        "nc_8a3b_fixed_point_squaring_overflow": "PASS" if fp_neg_triggered_count == len(eps_grid) else "FAIL",
    }

    return {
        "elapsed_sec": round(time.time() - t0, 3),
        "m64_exact_invariants": {
            "n_adv_u0_points": n_adv,
            "u0_range_observed": [round(global_u0_min, 8), round(global_u0_max, 8)],
            "u0_violations": u0_violations,
            "m0_range_violations": m0_range_violations,
            "n_index_draws": n_idx,
            "index_errors_margin_5_16_float64": idx_errors_float,
            "index_errors_margin_5_16_q4bit_adc": idx_errors_q4bit,
            "index_errors_margin_3_8_exact": idx_errors_exact_3_8,
        },
        "a2_frontier_benchmark": {
            "snr_norm_constant_C1": C1_NORM,
            "N_mc": N_mc,
            "nr2_sqrtW_max_over_min": round(nr2_sqrtW_ratio, 4),
            "adc_gap_O1_spread_bits": round(max(adc_gap_values) - min(adc_gap_values), 4),
            "eps_sweep": frontier_rows,
            "unscaled_asymptotic_sanity_r_2m20": {
                "r": r_asym,
                "eps": eps_asym,
                "sigma_unscaled": sig_asym,
                "H": H_asym,
                "k": k_asym,
                "deep_relu_mse_over_eps": round(mse_asym_ratio, 4),
            },
        },
        "direct_ladder_compression": ladder_rows,
        "lemma_m62_rolle_audit": {
            "truncated_poly_cases": 225,
            "truncated_poly_violations": rolle_violations,
            "truncated_poly_summary": rolle_summary,
            "step_lut_cases": 60,
            "step_lut_violations": step_rolle_violations,
        },
        "endpoint_obstruction_m62_eps1e6": {
            "eps": eps_ep,
            "b_base_7_8": round(b_base_7_8, 4),
            "b_surcharge_quarter_log2_ln_inv_r": round(b_surcharge, 4),
            "c0_cache_const": round(c0_ep, 4),
            "surcharged_budget": ep_surch,
            "nosurcharge_budget": ep_nosurch,
            "raw_exact_7_8_budget": ep_raw_7_8,
            "verdict": ep_verdict,
        },
        "primary_gates": gates,
        "negative_controls": neg_controls,
        "verdict": sc.summary_verdict({**gates, **neg_controls}),
    }


# ==============================================================================
# SUB-MODULE 8A-3c: Uniform-Product-Prior Jointly-C^infty Carleman Witness (M7.4 - M7.5)
# ==============================================================================
def gevrey2_plateau(u: np.ndarray) -> np.ndarray:
    """Exact Gevrey-2 C^infty plateau g in G_c^2(R): 1 on |u|<=1/2, 0 on |u|>=1."""
    au = np.abs(u)
    out = np.zeros_like(au, dtype=np.float64)
    out[au <= 0.5] = 1.0
    mid = (au > 0.5) & (au < 1.0)
    t = 2.0 * (au[mid] - 0.5)
    e1 = np.exp(-1.0 / np.maximum(1.0 - t, 1e-12))
    e2 = np.exp(-1.0 / np.maximum(t, 1e-12))
    out[mid] = e1 / (e1 + e2)
    return out


def smooth_global_cue(t: np.ndarray) -> np.ndarray:
    """Exact C^infty global cue s on [0, 1]: s(0)=0, s=1 on [1/8, 7/8]."""
    out = np.ones_like(t, dtype=np.float64)
    out[t <= 0.0] = 0.0
    m1 = (t > 0.0) & (t < 0.125)
    u = t[m1] / 0.125
    e1 = np.exp(-1.0 / np.maximum(u, 1e-12))
    e2 = np.exp(-1.0 / np.maximum(1.0 - u, 1e-12))
    out[m1] = e1 / (e1 + e2)
    return out


def run_8a3c(spec: dict) -> Dict[str, Any]:
    t0 = time.time()
    H0 = 1.0 / 16.0
    N_mc = sc.N_BINARY_TOST  # 131,072 (exact pre-registered N* from brief #79!)
    kappas = [1.5, 2.0, 3.0]
    eta_grid = [float(e) for e in spec["eta_grid"]]  # [1e-2, 1e-3]
    cap_mult = float(spec["gate_adaptive_risk_ci_hi_mult"])  # 0.30

    # ------------------------------------------------------------------
    # 1. Uniform-Product-Prior Jointly-C^infty 2-Cue MC (Thm M7.5(2))
    # ------------------------------------------------------------------
    m75_mc_rows: List[Dict[str, Any]] = []
    m75_mc_all_pass = True
    cell_idx = 0

    for kappa in kappas:
        for eta in eta_grid:
            rng_c = sc.make_rng(MODULE_ID, 3, cell_idx)
            cell_idx += 1
            D = math.log(1.0 / eta) ** (1.0 / kappa)
            # Polynomial-floor noise nu = 0.25 * eta * exp(D/2) (strictly >= eta^2!)
            nu = 0.25 * eta * math.exp(0.5 * D)
            assert nu >= eta * eta

            x = rng_c.uniform(0.25, 0.75, size=N_mc)
            b = rng_c.choice(np.array([-1.0, 1.0]), size=N_mc)
            w = rng_c.uniform(0.0, 1.0, size=N_mc)
            h = rng_c.uniform(0.0, H0, size=N_mc)
            # Normalized Carleman amplitude tilde_a_kappa(h) = exp(-(ln(H0/h))^kappa) in [0, 1] (jointly C^infty)
            a_h = np.exp(-(np.log(H0 / np.maximum(h, 1e-300)) ** kappa))

            # Adaptive 2-call policy: t1 = 0, t2 = clip(Y1, 0, 1), b_hat = sign(Y2 - Y1)
            z1 = rng_c.standard_normal(N_mc)
            z2 = rng_c.standard_normal(N_mc)
            Y1 = x + nu * z1
            t2 = np.clip(Y1, 0.0, 1.0)
            sig2 = w * smooth_global_cue(t2) + a_h * gevrey2_plateau((t2 - x) / np.maximum(h, 1e-300))
            Y2 = x + b * sig2 + nu * z2
            ad_err_vec = ((Y2 - Y1 >= 0.0) != (b > 0.0)).astype(np.int64)
            k_ad = int(np.sum(ad_err_vec))
            ad_est = k_ad / float(N_mc)
            ad_lo, ad_hi = sc.clopper_pearson_ci(k_ad, N_mc, ALPHA_BONF)
            v_ad = sc.upper_budget_verdict(ad_lo, ad_hi, cap_mult * eta, delta=0.0)

            # Query-blind preselected policies across K in {2, 4, 8, 16, 32}
            # (a) Actual anchor + uniform grid preselected policy (t0=0 + K-1 uniform grid pts, nearest grid to Y0)
            # (b) Oracle-x-known Bayes lower bound on K uniform grid points (strict lower bound on ALL preselected policies!)
            pre_sweep = []
            k_pre_lb_formula = ((3.0 / 32.0) ** (2.0 / 3.0)) * math.exp(D / 3.0)
            min_K_to_match_ad = None
            pre_lb_all_respected = True
            k2_strictly_worse_verdict = "FAIL"

            for K_pre in [2, 4, 8, 16, 32]:
                grid = np.linspace(0.25 + 0.25 / (K_pre - 1), 0.75 - 0.25 / (K_pre - 1), K_pre - 1) if K_pre > 2 else np.array([0.5])
                idx_near = np.argmin(np.abs(grid[None, :] - t2[:, None]), axis=1)
                t_near = grid[idx_near]
                sig_near = w * smooth_global_cue(t_near) + a_h * gevrey2_plateau((t_near - x) / np.maximum(h, 1e-300))
                Y_near = x + b * sig_near + nu * rng_c.standard_normal(N_mc)
                pre_err_vec = ((Y_near - Y1 >= 0.0) != (b > 0.0)).astype(np.int64)
                k_pre_err = int(np.sum(pre_err_vec))
                pre_est = k_pre_err / float(N_mc)
                pre_lo, pre_hi = sc.clopper_pearson_ci(k_pre_err, N_mc, ALPHA_BONF)

                # Oracle-x-known Bayes error on K_pre uniform grid points on [1/4, 3/4]
                grid_full = np.linspace(0.25 + 0.25 / K_pre, 0.75 - 0.25 / K_pre, K_pre)
                diff_g = (grid_full[None, :] - x[:, None]) / np.maximum(h[:, None], 1e-300)
                mu_g = w[:, None] * smooth_global_cue(grid_full)[None, :] + a_h[:, None] * gevrey2_plateau(diff_g)
                snr_g = np.sqrt(np.sum(mu_g ** 2, axis=1)) / nu
                bayes_lb_per_sample = norm.sf(snr_g)  # strictly in [0, 0.5]
                blb_est, blb_lo, blb_hi, _ = sc.empirical_bernstein_ci(
                    bayes_lb_per_sample, range_width=0.5, alpha_family=sc.ALPHA_TEST, num_intervals=sc.L_TEST, lo_bound=0.0, hi_bound=0.5
                )

                # Exact Thm M7.5 risk lower bound: R_pre(K) >= (3/8)*(nu/(4*sqrt(K)))*(1/(8*K*H0))*(1/2) = (3/32)*nu / K^{3/2}
                # (valid for K >= 2 where 1/(8K) <= H0 = 1/16)
                risk_lb_thm = (3.0 / 32.0) * nu / (float(K_pre) ** 1.5)
                if pre_hi < risk_lb_thm:
                    pre_lb_all_respected = False

                if K_pre == 2:
                    d_est, d_lo, d_hi = sc.paired_binary_diff_ci(pre_err_vec, ad_err_vec, ALPHA_BONF)
                    k2_strictly_worse_verdict = sc.directional_verdict(d_lo, d_hi, 0.0)

                if min_K_to_match_ad is None and pre_est <= max(ad_est * 1.25, 0.25 * eta):
                    min_K_to_match_ad = K_pre

                pre_sweep.append({
                    "K_pre": K_pre,
                    "pre_grid_err": round(pre_est, 6),
                    "pre_grid_ci": [round(pre_lo, 6), round(pre_hi, 6)],
                    "oracle_x_bayes_lb_est": round(blb_est, 6),
                    "thm_m75_risk_lb": round(risk_lb_thm, 6),
                })

            if min_K_to_match_ad is None:
                min_K_to_match_ad = 64
            cell_ok = (
                v_ad == "PASS"
                and k2_strictly_worse_verdict == "PASS"
                and pre_lb_all_respected
                and (float(min_K_to_match_ad) >= k_pre_lb_formula)
            )
            if not cell_ok:
                m75_mc_all_pass = False
            m75_mc_rows.append({
                "kappa": kappa,
                "eta": eta,
                "D": round(D, 4),
                "nu": round(nu, 6),
                "nu_ge_eta2": bool(nu >= eta * eta),
                "adaptive_K2_err": round(ad_est, 6),
                "adaptive_K2_ci": [round(ad_lo, 6), round(ad_hi, 6)],
                "adaptive_cap_030_eta": round(cap_mult * eta, 6),
                "adaptive_verdict": v_ad,
                "k2_pre_strictly_worse_than_ad": k2_strictly_worse_verdict,
                "min_K_pre_matching_ad": min_K_to_match_ad,
                "thm_m75_K_pre_lb": round(k_pre_lb_formula, 4),
                "pre_risk_lb_respected": pre_lb_all_respected,
                "preselected_sweep": pre_sweep,
                "verdict": "PASS" if cell_ok else "FAIL",
            })

    # ------------------------------------------------------------------
    # 2. Mandatory Negative Control: Thm M7.5(1) Bump-Only Uniform-h Impossibility (w = 0)
    # ------------------------------------------------------------------
    nc_bump_rows = []
    nc_bump_all_triggered = True
    for k_idx, kappa in enumerate(kappas):
        rng_nc = sc.make_rng(MODULE_ID, 3, 10 + k_idx)
        eta_nc = 1e-2
        D_nc = math.log(1.0 / eta_nc) ** (1.0 / kappa)
        nu_nc = 0.25 * eta_nc * math.exp(0.5 * D_nc)
        h_nc = rng_nc.uniform(0.0, H0, size=N_mc)
        b_nc = rng_nc.choice(np.array([-1.0, 1.0]), size=N_mc)
        a_h_nc = np.exp(-(np.log(H0 / np.maximum(h_nc, 1e-300)) ** kappa))
        # Even an adaptive GENIE given (x, h) for FREE observes 2 calls at t = x (SNR = sqrt(2)*a_h/nu)!
        y_genie = math.sqrt(2.0) * b_nc * a_h_nc + nu_nc * rng_nc.standard_normal(N_mc)
        k_err_g = int(np.sum((y_genie >= 0.0) != (b_nc > 0.0)))
        g_est = k_err_g / float(N_mc)
        g_lo, g_hi = sc.clopper_pearson_ci(k_err_g, N_mc, ALPHA_BONF)
        # MUST strictly fail risk <= eta (CI_lo > eta)!
        v_nc = sc.directional_verdict(g_lo, g_hi, eta_nc)
        if v_nc != "PASS":
            nc_bump_all_triggered = False
        nc_bump_rows.append({
            "kappa": kappa,
            "eta": eta_nc,
            "nu": round(nu_nc, 6),
            "genie_adaptive_2call_err": round(g_est, 6),
            "ci_bonf": [round(g_lo, 6), round(g_hi, 6)],
            "exceeds_eta_verdict": v_nc,
        })

    # ------------------------------------------------------------------
    # 3. Exact Asymptotic Stretched-Exponential M7.5 + Exact Nonuniform-Prior M7.4 MC
    # ------------------------------------------------------------------
    const_3_32_err = abs((3.0 / 8.0) * (1.0 / 4.0) * (1.0 / (8.0 * H0)) * 0.5 - 3.0 / 32.0)
    m75_asym_checks = []
    m75_asym_ok = const_3_32_err < 1e-15
    for kappa in kappas:
        found = None
        for log10_inv_eta in [4, 10, 20, 40, 80, 150, 300, 600, 2000, 10000, 50000]:
            ln_inv = log10_inv_eta * math.log(10.0)
            D = ln_inv ** (1.0 / kappa)
            B = math.sqrt(2.0 * (math.log(32.0) + ln_inv))
            log_nu = -ln_inv + 0.5 * D
            log_4Bnu = math.log(4.0 * B) + log_nu
            if log_4Bnu >= 0.0:
                continue
            ln_inv_h = (-log_4Bnu) ** (1.0 / kappa)
            log_ratio = math.log(4.0 * B / H0) + 0.5 * D - ln_inv_h
            if log_ratio < math.log(0.125) and (math.log(B) + log_nu < math.log(0.125)):
                found = {
                    "kappa": kappa,
                    "log10_inv_eta_crossover": log10_inv_eta,
                    "D": round(D, 3),
                    "total_adaptive_risk_over_eta": round(0.125 + math.exp(log_ratio), 5),
                    "log10_K_pre_lb": round((2.0 / 3.0) * math.log10(3.0 / 32.0) + (D / 3.0) / math.log(10.0), 3),
                    "stretched_exponent_1_over_kappa": round(1.0 / kappa, 4),
                }
                break
        if found is None:
            m75_asym_ok = False
        else:
            m75_asym_checks.append(found)

    # Exact Theorem M7.4 nonuniform-prior MC at eta = 1e-2 across kappa in {1.5, 2.0, 3.0}
    m74_rows = []
    m74_all_pass = True
    eta_74 = 1e-2
    for k_idx, kappa in enumerate(kappas):
        rng_74 = sc.make_rng(MODULE_ID, 3, 20 + k_idx)
        a_H0 = math.exp(-(math.log(1.0 / H0) ** kappa))
        nu_74 = a_H0 * eta_74 / (128.0 * math.sqrt(math.log(32.0 / eta_74)))
        # Inverse-CDF sample h with P(h <= u) = a_kappa(u) / a_H0 => a_kappa(h) = U * a_H0
        U_h = rng_74.uniform(1e-12, 1.0, size=N_mc)
        a_h_74 = U_h * a_H0
        h_74 = np.exp(-((-np.log(a_h_74)) ** (1.0 / kappa)))
        x_74 = rng_74.uniform(0.25, 0.75, size=N_mc)
        b_74 = rng_74.choice(np.array([-1.0, 1.0]), size=N_mc)
        Y1_74 = x_74 + nu_74 * rng_74.standard_normal(N_mc)
        t2_74 = np.clip(Y1_74, 0.0, 1.0)
        Y2_74 = x_74 + b_74 * a_h_74 * gevrey2_plateau((t2_74 - x_74) / np.maximum(h_74, 1e-300)) + nu_74 * rng_74.standard_normal(N_mc)
        k_err_74 = int(np.sum((Y2_74 - Y1_74 >= 0.0) != (b_74 > 0.0)))
        est_74 = k_err_74 / float(N_mc)
        lo_74, hi_74 = sc.clopper_pearson_ci(k_err_74, N_mc, ALPHA_BONF)
        v_74 = sc.upper_budget_verdict(lo_74, hi_74, cap_mult * eta_74, delta=0.0)
        K_lb_74 = (1.0 / 8.0) * math.exp(math.log(1.0 / eta_74) ** (1.0 / kappa))
        if v_74 != "PASS":
            m74_all_pass = False
        m74_rows.append({
            "kappa": kappa,
            "eta": eta_74,
            "nu_exact": nu_74,
            "adaptive_K2_err": round(est_74, 6),
            "adaptive_K2_ci": [round(lo_74, 6), round(hi_74, 6)],
            "K_pre_lb_m74": round(K_lb_74, 4),
            "verdict": v_74,
        })

    gates = {
        "g_8a3c_m75_uniform_2cue_mc": "PASS" if m75_mc_all_pass else "FAIL",
        "g_8a3c_m75_asymptotic_stretched_exp": "PASS" if m75_asym_ok else "FAIL",
        "g_8a3c_m74_nonuniform_exact_mc": "PASS" if m74_all_pass else "FAIL",
    }
    neg_controls = {
        "nc_8a3c_bump_only_uniform_h_impossibility": "PASS" if nc_bump_all_triggered else "FAIL",
    }

    return {
        "elapsed_sec": round(time.time() - t0, 3),
        "N_mc": N_mc,
        "kappas": kappas,
        "eta_grid": eta_grid,
        "m75_uniform_two_cue_mc": m75_mc_rows,
        "m75_bump_only_negative_control": nc_bump_rows,
        "m75_asymptotic_certification": {
            "const_3_32_err": const_3_32_err,
            "crossover_checks": m75_asym_checks,
        },
        "m74_nonuniform_exact_mc": m74_rows,
        "primary_gates": gates,
        "negative_controls": neg_controls,
        "verdict": sc.summary_verdict({**gates, **neg_controls}),
    }


def main() -> None:
    tracemalloc.start()
    t_start = time.time()

    spec_path = SPEC_DIR / "stage8a_cpu_spec.json"
    audit_path = SPEC_DIR / "protocol_math_audit.json"
    spec_all = json.loads(spec_path.read_text(encoding="utf-8"))
    audit = json.loads(audit_path.read_text(encoding="utf-8"))
    spec_8a3 = spec_all["modules"]["8A_3_m6_m7_replay_relu"]["submodules"]

    print("[Stage 8A-3] Running 8A-3a (Zero-Sqrt BSS Replay Pool + Real OFDM_435)...", flush=True)
    res_3a = run_8a3a(spec_8a3["8A_3a_bss_nonadaptive_replay"], audit)
    print(f"  -> 8A-3a {res_3a['verdict']} in {res_3a['elapsed_sec']}s | gates={res_3a['primary_gates']} | nc={res_3a['negative_controls']}", flush=True)

    print("[Stage 8A-3] Running 8A-3b (Deep Binary-Modular Quantized ReLU Frontier)...", flush=True)
    res_3b = run_8a3b(spec_8a3["8A_3b_deep_binary_modular_relu"], audit)
    print(f"  -> 8A-3b {res_3b['verdict']} in {res_3b['elapsed_sec']}s | gates={res_3b['primary_gates']} | nc={res_3b['negative_controls']}", flush=True)

    print("[Stage 8A-3] Running 8A-3c (Uniform-Prior Jointly-C^infty Carleman 2-Cue Witness)...", flush=True)
    res_3c = run_8a3c(spec_8a3["8A_3c_carleman_uniform_2cue"])
    print(f"  -> 8A-3c {res_3c['verdict']} in {res_3c['elapsed_sec']}s | gates={res_3c['primary_gates']} | nc={res_3c['negative_controls']}", flush=True)

    all_primary = {
        **res_3a["primary_gates"],
        **res_3b["primary_gates"],
        **res_3c["primary_gates"],
    }
    all_neg = {
        **res_3a["negative_controls"],
        **res_3b["negative_controls"],
        **res_3c["negative_controls"],
    }
    overall_verdict = sc.summary_verdict({**all_primary, **all_neg})
    _, peak_mem_bytes = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    total_sec = round(time.time() - t_start, 3)

    report = {
        "module": "8A_3_m6_m7_replay_relu",
        "protocol_id": spec_all["protocol_id"],
        "overall_verdict": overall_verdict,
        "summary_counts": {
            "primary_total": len(all_primary),
            "primary_pass": sum(1 for v in all_primary.values() if v == "PASS"),
            "primary_fail": sum(1 for v in all_primary.values() if v == "FAIL"),
            "primary_inconclusive": sum(1 for v in all_primary.values() if v == "INCONCLUSIVE"),
            "negative_controls_total": len(all_neg),
            "negative_controls_triggered": sum(1 for v in all_neg.values() if v == "PASS"),
            "negative_control_trigger_rate": round(
                sum(1 for v in all_neg.values() if v == "PASS") / float(len(all_neg)), 4
            ),
        },
        "primary_gates": all_primary,
        "negative_controls": all_neg,
        "runtime_manifest": {
            "total_wall_sec": total_sec,
            "peak_traced_ram_mb": round(peak_mem_bytes / (1024.0 ** 2), 2),
            "threads": 1,
            "gpu_cu": 0.0,
            "master_seed": sc.MASTER_SEED,
            "module_id": MODULE_ID,
            "seed_scheme": "SeedSequence([20260801, 3, sub_id, arm_id])",
            "alpha_test": sc.ALPHA_TEST,
            "L_test": sc.L_TEST,
            "unbounded_bernstein_used": False,
        },
        "input_sha256_manifest": {
            "ofdm_valset_4_8_sdr.pth": res_3a["ofdm_sha256_verified"],
            "stage8a_cpu_spec.json": sha256_file(spec_path),
            "protocol_math_audit.json": sha256_file(audit_path),
        },
        "8A_3a_bss_nonadaptive_replay": res_3a,
        "8A_3b_deep_binary_modular_relu": res_3b,
        "8A_3c_carleman_uniform_2cue": res_3c,
    }

    out_path = SCRIPT_DIR / "results_8a3.json"
    tmp_path = SCRIPT_DIR / "results_8a3.json.tmp"
    tmp_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    tmp_path.replace(out_path)

    print(f"\n=== STAGE 8A-3 COMPLETE: {overall_verdict} ({total_sec}s, peak_ram={report['runtime_manifest']['peak_traced_ram_mb']} MB) ===", flush=True)
    print(f"  Primary gates: {report['summary_counts']['primary_pass']}/{report['summary_counts']['primary_total']} PASS "
          f"({report['summary_counts']['primary_fail']} FAIL, {report['summary_counts']['primary_inconclusive']} INCONCLUSIVE)", flush=True)
    print(f"  Negative controls: {report['summary_counts']['negative_controls_triggered']}/{report['summary_counts']['negative_controls_total']} TRIGGERED", flush=True)
    print(f"  Saved: {out_path}", flush=True)


if __name__ == "__main__":
    main()
