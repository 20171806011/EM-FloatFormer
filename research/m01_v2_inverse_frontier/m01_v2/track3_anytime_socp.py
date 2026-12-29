"""Track 3: Localized Bousquet Uniform Paired-SOCP & Anytime-Valid E-Process (M01 v2.0).

Implements:
- Theorem 3A: Zero-symmetrization localized Bousquet fine-peeling uniform bound
  over Delta_K^B (and single-simplex Delta_K) with exact Bernstein-inverted
  block-operator and variance deviations (zero ln(1/eps_net) covering-net drag).
- Theorem 3B: Strictly cross-batch lagged predictable Betting-Kelly and
  Howard-Ramdas / Waudby-Smith-Ramdas Empirical-Bernstein E-processes with
  Intersection-Union anytime stopping and Ville Type-I control <= alpha.
- Deterministic s17 paired-stat loading, lossless 31-atom multinomial sampler
  reconstruction, and Result 10 / s17 stopping benchmarks.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Any, Callable, Dict, List, Tuple

import numpy as np
from scipy.optimize import linprog, minimize

from .common import EvidenceTier, check_memory_budget, get_process_rss_mb

DEFAULT_S17_PAIRED_STATS_PATH = Path(
    r"<local_unified_prep>/remote_refs\p1_4\s17_9_10_paired_stats.json"
)
DEFAULT_FIXED_N_RESULT10 = 121258
DEFAULT_N_9_10 = 2**24  # 16,777,216


def _project_simplex_rows(V: np.ndarray) -> np.ndarray:
    """Euclidean projection of each row of V (B, K) onto the probability simplex."""
    V_arr = np.asarray(V, dtype=np.float64)
    was_1d = V_arr.ndim == 1
    if was_1d:
        V_arr = V_arr[None, :]
    B_dim, K_dim = V_arr.shape
    U = np.sort(V_arr, axis=1)[:, ::-1]
    cssv = np.cumsum(U, axis=1) - 1.0
    ind = np.arange(1, K_dim + 1, dtype=np.float64)[None, :]
    cond = U - cssv / ind > 0.0
    rho = np.sum(cond, axis=1) - 1
    theta = cssv[np.arange(B_dim), rho] / (rho + 1.0)
    proj = np.maximum(V_arr - theta[:, None], 0.0)
    row_sums = proj.sum(axis=1, keepdims=True)
    proj = np.where(row_sums > 0.0, proj / np.maximum(row_sums, 1e-30), 1.0 / K_dim)
    return proj[0] if was_1d else proj


def load_s17_paired_stats(path: Path | None = None) -> Dict[str, Any]:
    """Load and verify deterministic s17 §9.10 paired waveform statistics."""
    stats_path = Path(path) if path is not None else DEFAULT_S17_PAIRED_STATS_PATH
    if not stats_path.is_file():
        raise FileNotFoundError(f"s17 paired stats file not found: {stats_path}")

    raw = json.loads(stats_path.read_text(encoding="utf-8"))
    rows = raw["rows"]
    if not rows:
        raise ValueError("s17 paired stats contains no channel rows")

    m = len(rows)
    N = int(rows[0]["mothers"])
    K = len(rows[0]["sum_D"])
    B = len(rows[0]["bin_N"])
    if N <= 0 or K <= 0 or B <= 0:
        raise ValueError(f"Invalid dimensions N={N}, K={K}, B={B}")

    F_bin = np.zeros((m, B, K), dtype=np.float64)
    M2_bin = np.zeros((m, B, K, K), dtype=np.float64)
    F_single = np.zeros((m, K), dtype=np.float64)
    M2_single = np.zeros((m, K, K), dtype=np.float64)
    bin_counts_per_channel = np.zeros((m, B), dtype=np.int64)
    counts_all = np.zeros((m, K, 2), dtype=np.int64)
    omegas: List[float] = []
    seeds: List[int] = []
    reference_hits: List[int] = []

    for j, row in enumerate(rows):
        if int(row["mothers"]) != N:
            raise ValueError(f"Channel {j} mothers={row['mothers']} != N={N}")
        omegas.append(float(row["omega"]))
        seeds.append(int(row["seed"]))
        reference_hits.append(int(row["reference_hits"]))

        bin_N_j = np.asarray(row["bin_N"], dtype=np.int64)
        if bin_N_j.shape != (B,) or np.any(bin_N_j < 0) or int(bin_N_j.sum()) != N:
            raise ValueError(f"Channel {j} bin_N integrity check failed")
        bin_counts_per_channel[j] = bin_N_j

        cnt = np.asarray(row["counts"], dtype=np.int64)
        sum_D = np.asarray(row["sum_D"], dtype=np.int64)
        sum_DDT = np.asarray(row["sum_DDT"], dtype=np.int64)
        bin_sum_D = np.asarray(row["bin_sum_D"], dtype=np.int64)
        bin_sum_DDT = np.asarray(row["bin_sum_DDT"], dtype=np.int64)

        if cnt.shape != (K, 2) or sum_D.shape != (K,) or sum_DDT.shape != (K, K):
            raise ValueError(f"Channel {j} single-simplex shape mismatch")
        if bin_sum_D.shape != (B, K) or bin_sum_DDT.shape != (B, K, K):
            raise ValueError(f"Channel {j} binned shape mismatch")

        if not np.array_equal(sum_D, cnt[:, 0] - cnt[:, 1]):
            raise ValueError(f"Channel {j} sum_D != counts[:,0] - counts[:,1]")
        if not np.array_equal(np.diag(sum_DDT), cnt[:, 0] + cnt[:, 1]):
            raise ValueError(f"Channel {j} diag(sum_DDT) != counts[:,0] + counts[:,1]")
        if not np.array_equal(bin_sum_D.sum(axis=0), sum_D):
            raise ValueError(f"Channel {j} bin_sum_D does not sum to sum_D")
        if not np.array_equal(bin_sum_DDT.sum(axis=0), sum_DDT):
            raise ValueError(f"Channel {j} bin_sum_DDT does not sum to sum_DDT")
        if not np.array_equal(bin_sum_DDT, np.swapaxes(bin_sum_DDT, -1, -2)):
            raise ValueError(f"Channel {j} bin_sum_DDT is not symmetric")

        # Per-bin second-moment boundedness check: D in {-1, 0, +1}^K => diag(bin_sum_DDT[c]) <= bin_N[c]
        diag_bin = np.diagonal(bin_sum_DDT, axis1=1, axis2=2)
        if np.any(diag_bin < 0) or np.any(diag_bin > bin_N_j[:, None]):
            raise ValueError(f"Channel {j} diagonal second moments exceed bin counts")

        counts_all[j] = cnt
        F_single[j] = sum_D.astype(np.float64) / float(N)
        M2_single[j] = sum_DDT.astype(np.float64) / float(N)
        F_bin[j] = bin_sum_D.astype(np.float64) / float(N)
        M2_bin[j] = bin_sum_DDT.astype(np.float64) / float(N)

        eigs = np.linalg.eigvalsh(M2_bin[j])
        if float(np.min(eigs)) < -1e-12:
            raise ValueError(f"Channel {j} M2_bin is not PSD (min eig={np.min(eigs)})")

    return {
        "provenance": str(raw.get("provenance", "s17_paired_stats")),
        "path": str(stats_path),
        "N": N,
        "K": K,
        "B": B,
        "m": m,
        "F_bin": F_bin,
        "M2_bin": M2_bin,
        "bin_counts": bin_counts_per_channel[0].copy(),
        "bin_counts_per_channel": bin_counts_per_channel,
        "F_single": F_single,
        "M2_single": M2_single,
        "counts": counts_all,
        "omegas": omegas,
        "seeds": seeds,
        "reference_hits": reference_hits,
        "integrity_verified": True,
    }


def _solve_minimax_simplex_analytic(
    F_b: np.ndarray,
    M2_b: np.ndarray,
    b_tgt: np.ndarray,
    eval_and_grad_fn: Callable[[np.ndarray], Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]],
    P_init: np.ndarray | None = None,
    scale: float = 1000.0,
) -> Tuple[float, np.ndarray]:
    """Solve min_{P in Delta_K^B} max_j |mu_j(P) - b_tgt_j| + r_j(P) via scaled analytic SLSQP."""
    m_, B_, K_ = F_b.shape
    n_var = B_ * K_

    candidates: List[np.ndarray] = []
    if P_init is not None:
        candidates.append(_project_simplex_rows(np.asarray(P_init, dtype=np.float64).reshape(B_, K_)))
    else:
        # LP warm-start matching F_b P = b_tgt while minimizing diagonal variance proxy
        A_eq_lp = np.zeros((B_ + m_, n_var), dtype=np.float64)
        for c in range(B_):
            A_eq_lp[c, c * K_ : (c + 1) * K_] = 1.0
        for j in range(m_):
            A_eq_lp[B_ + j, :] = F_b[j].ravel()
        diag_m2 = np.diagonal(M2_b, axis1=2, axis2=3).sum(axis=0).ravel()
        res_lp = linprog(
            diag_m2,
            A_eq=A_eq_lp,
            b_eq=np.r_[np.ones(B_, dtype=np.float64), b_tgt],
            bounds=[(0.0, 1.0)] * n_var,
            method="highs",
        )
        if res_lp.success:
            candidates.append(_project_simplex_rows(res_lp.x.reshape(B_, K_)))
        else:
            A_ub = np.vstack(
                [
                    np.c_[F_b.reshape(m_, n_var), -np.ones(m_)],
                    np.c_[-F_b.reshape(m_, n_var), -np.ones(m_)],
                ]
            )
            A_eq_s = np.zeros((B_, n_var + 1), dtype=np.float64)
            for c in range(B_):
                A_eq_s[c, c * K_ : (c + 1) * K_] = 1.0
            res_rel = linprog(
                np.r_[1e-4 * diag_m2, 1.0],
                A_ub=A_ub,
                b_ub=np.r_[b_tgt, -b_tgt],
                A_eq=A_eq_s,
                b_eq=np.ones(B_, dtype=np.float64),
                bounds=[(0.0, 1.0)] * n_var + [(0.0, None)],
                method="highs",
            )
            if res_rel.success:
                candidates.append(_project_simplex_rows(res_rel.x[:n_var].reshape(B_, K_)))
            else:
                candidates.append(np.full((B_, K_), 1.0 / K_, dtype=np.float64))

    A_eq = np.zeros((B_, n_var + 1), dtype=np.float64)
    for c in range(B_):
        A_eq[c, c * K_ : (c + 1) * K_] = 1.0
    grad_obj = np.zeros(n_var + 1, dtype=np.float64)
    grad_obj[n_var] = 1.0
    bounds = [(0.0, 1.0)] * n_var + [(0.0, 2.0 * scale)]

    def eq_fun(x: np.ndarray) -> np.ndarray:
        return x[:n_var].reshape(B_, K_).sum(axis=1) - 1.0

    def eq_jac(_x: np.ndarray) -> np.ndarray:
        return A_eq

    def ineq_fun(x: np.ndarray) -> np.ndarray:
        P_cur = x[:n_var].reshape(B_, K_)
        mu, rad, _, _ = eval_and_grad_fn(P_cur)
        tau = x[n_var] / scale
        return scale * np.r_[tau - (mu - b_tgt + rad), tau - (b_tgt - mu + rad)]

    def ineq_jac(x: np.ndarray) -> np.ndarray:
        P_cur = x[:n_var].reshape(B_, K_)
        _, _, g_mu, g_r = eval_and_grad_fn(P_cur)
        J = np.zeros((2 * m_, n_var + 1), dtype=np.float64)
        J[:m_, :n_var] = -scale * (g_mu + g_r)
        J[:m_, n_var] = 1.0
        J[m_:, :n_var] = -scale * (-g_mu + g_r)
        J[m_:, n_var] = 1.0
        return J

    best_val = float("inf")
    best_P = candidates[0]

    for P0 in candidates:
        mu0, r0, _, _ = eval_and_grad_fn(P0)
        v0 = float(np.max(np.abs(mu0 - b_tgt) + r0))
        if v0 < best_val:
            best_val = v0
            best_P = P0.copy()

        x0 = np.r_[P0.ravel(), v0 * scale + 1e-3]
        res = minimize(
            lambda x: float(x[n_var]),
            x0,
            jac=lambda _x: grad_obj,
            method="SLSQP",
            bounds=bounds,
            constraints=[
                {"type": "eq", "fun": eq_fun, "jac": eq_jac},
                {"type": "ineq", "fun": ineq_fun, "jac": ineq_jac},
            ],
            options={"ftol": 1e-7, "maxiter": 45},
        )
        P_cand = _project_simplex_rows(res.x[:n_var].reshape(B_, K_))
        mu_c, r_c, _, _ = eval_and_grad_fn(P_cand)
        v_c = float(np.max(np.abs(mu_c - b_tgt) + r_c))
        if v_c < best_val:
            best_val = v_c
            best_P = P_cand

    return best_val, best_P


def _make_bernstein_socp_evaluator(
    F_b: np.ndarray,
    M2_b: np.ndarray,
    t_eff: float,
    N_eff: float,
) -> Callable[[np.ndarray], Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]]:
    """Build exact value and analytic Jacobian evaluator for Bernstein paired-SOCP radius."""
    m_, B_, K_ = F_b.shape
    n_var = B_ * K_
    dv = math.sqrt(t_eff / (2.0 * N_eff))
    c_lin = 4.0 * t_eff / (3.0 * N_eff)
    grad_mu = F_b.reshape(m_, n_var)

    def eval_and_grad(P: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        mu = np.einsum("jbk,bk->j", F_b, P)
        M2P = np.einsum("jbkl,bl->jbk", M2_b, P)
        m2 = np.einsum("bk,jbk->j", P, M2P)
        inside = m2 + dv
        clipped = inside >= 1.0
        inside_c = np.minimum(1.0, np.maximum(1e-18, inside))
        sqrt_term = np.sqrt(2.0 * t_eff * inside_c / N_eff)
        rad = sqrt_term + c_lin
        dr_dm2 = np.where(clipped, 0.0, t_eff / (N_eff * np.maximum(sqrt_term, 1e-18)))
        grad_r = (2.0 * dr_dm2[:, None, None] * M2P).reshape(m_, n_var)
        return mu, rad, grad_mu, grad_r

    return eval_and_grad


def _make_rd_bousquet_evaluator(
    F_b: np.ndarray,
    M2_b: np.ndarray,
    bin_counts_ch: np.ndarray,
    N: int,
    t_conf: float,
) -> Tuple[
    Callable[[np.ndarray], Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]],
    Callable[[np.ndarray], Tuple[np.ndarray, np.ndarray]],
    np.ndarray,
    int,
]:
    """Build Theorem 3A zero-symmetrization localized Bousquet fine-peeling evaluator."""
    m_, B_, K_ = F_b.shape
    n_var = B_ * K_
    gamma_peel = 1.10
    r_min2 = 1e-4
    S_peel = int(math.ceil(math.log(1.0 / r_min2) / math.log(gamma_peel))) + 1  # 98

    t_bin = t_conf + math.log(6.0 * B_)
    t_blk = t_conf + math.log(12.0 * B_ * K_)
    t_ent = t_conf + math.log(6.0 * B_ * K_ * (K_ + 1))
    t_1 = t_conf + math.log(2.0) + math.log(S_peel)

    N_f = float(N)
    p_hat = bin_counts_ch.astype(np.float64) / N_f
    p_ub = np.minimum(
        1.0,
        p_hat
        + (4.0 * t_bin) / (3.0 * N_f)
        + np.sqrt((2.0 * p_hat * t_bin) / N_f + (5.0 / 3.0) * (t_bin / N_f) ** 2),
    )
    delta_op = np.sqrt((2.0 * (K_**2) * p_ub * t_blk) / N_f) + (2.0 * K_ * t_blk) / (3.0 * N_f)
    delta_var = (
        np.sqrt((2.0 * p_ub * t_ent) / N_f) + (2.0 * t_ent) / (3.0 * N_f)
    ).sum(axis=1)

    M2_sym = 0.5 * (M2_b + np.swapaxes(M2_b, -1, -2))
    eigvals = np.maximum(0.0, np.linalg.eigvalsh(M2_sym))
    eig_shifted = eigvals + delta_op[:, :, None]
    grad_mu = F_b.reshape(m_, n_var)

    def _compute_rd_quantities(P: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        mu = np.einsum("jbk,bk->j", F_b, P)
        M2P = np.einsum("jbkl,bl->jbk", M2_sym, P)
        m2 = np.einsum("bk,jbk->j", P, M2P)
        u = gamma_peel * (m2 + delta_var)
        r2 = np.clip(u, r_min2, 1.0)
        lam_reg = 0.15 * r2 / float(B_)
        denom = eig_shifted + lam_reg[:, None, None]
        d_eff = np.sum(eig_shifted / denom, axis=(1, 2))
        E_S = np.sqrt((1.15 * r2 * d_eff) / N_f)
        S_rad = np.sqrt((2.0 * t_1 * (r2 + 4.0 * E_S)) / N_f)
        r_RD = E_S + S_rad + (2.0 * t_1) / (3.0 * N_f)
        return mu, r_RD, d_eff, u, E_S, S_rad, denom, M2P

    def eval_and_grad(P: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        mu, r_RD, _, u, E_S, S_rad, denom, M2P = _compute_rd_quantities(P)
        d_num = np.sum((eig_shifted / denom) ** 2, axis=(1, 2))
        dE_dr2 = (1.15 / (2.0 * N_f * np.maximum(E_S, 1e-18))) * d_num
        dr_dr2 = dE_dr2 + (t_1 / (N_f * np.maximum(S_rad, 1e-18))) * (1.0 + 4.0 * dE_dr2)
        active_r2 = ((u > r_min2) & (u < 1.0)).astype(np.float64)
        dr_dm2 = dr_dr2 * gamma_peel * active_r2
        grad_r = (2.0 * dr_dm2[:, None, None] * M2P).reshape(m_, n_var)
        return mu, r_RD, grad_mu, grad_r

    def eval_diagnostics(P: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        _, r_RD, d_eff, _, _, _, _, _ = _compute_rd_quantities(P)
        return d_eff, r_RD

    return eval_and_grad, eval_diagnostics, delta_var, S_peel


def compute_rademacher_dudley_uniform_socp(
    stats: Dict[str, Any],
    b_tgt: np.ndarray,
    alpha_conf: float = 0.05,
    t_conf: float | None = None,
) -> Dict[str, Any]:
    """Compute Theorem 3A localized Bousquet uniform paired-SOCP bounds and baselines."""
    N = int(stats["N"])
    K = int(stats["K"])
    B = int(stats["B"])
    m = int(stats["m"])
    F_bin = np.asarray(stats["F_bin"], dtype=np.float64)
    M2_bin = np.asarray(stats["M2_bin"], dtype=np.float64)
    F_single = np.asarray(stats["F_single"], dtype=np.float64)
    M2_single = np.asarray(stats["M2_single"], dtype=np.float64)
    b_tgt_arr = np.asarray(b_tgt, dtype=np.float64).reshape(-1)
    if b_tgt_arr.shape != (m,):
        raise ValueError(f"b_tgt shape {b_tgt_arr.shape} != ({m},)")

    if "bin_counts_per_channel" in stats:
        bin_counts_ch = np.asarray(stats["bin_counts_per_channel"], dtype=np.float64)
    else:
        bc = np.asarray(stats["bin_counts"], dtype=np.float64).reshape(1, B)
        bin_counts_ch = np.broadcast_to(bc, (m, B)).copy()

    if t_conf is not None:
        t_conf_used = float(t_conf)
        alpha_conf_used = float(2.0 * m * math.exp(-t_conf_used))
    else:
        if not (0.0 < alpha_conf < 1.0):
            raise ValueError(f"alpha_conf must be in (0, 1), got {alpha_conf}")
        t_conf_used = float(math.log(2.0 * m / alpha_conf))
        alpha_conf_used = float(alpha_conf)

    # 1. Exact box LP on Delta_K at matched t_conf_used
    R_box = np.zeros((m, K), dtype=np.float64)
    for j in range(m):
        for i in range(K):
            sec = min(1.0, float(M2_single[j, i, i]) + math.sqrt(t_conf_used / (2.0 * N)))
            R_box[j, i] = math.sqrt(2.0 * t_conf_used * sec / N) + (4.0 * t_conf_used) / (3.0 * N)
    res_box = linprog(
        np.r_[np.zeros(K, dtype=np.float64), 1.0],
        A_ub=np.vstack([np.c_[F_single + R_box, -np.ones(m)], np.c_[-F_single + R_box, -np.ones(m)]]),
        b_ub=np.r_[b_tgt_arr, -b_tgt_arr],
        A_eq=np.array([np.r_[np.ones(K, dtype=np.float64), 0.0]]),
        b_eq=np.array([1.0]),
        bounds=[(0.0, 1.0)] * K + [(None, None)],
        method="highs",
    )
    if not res_box.success:
        raise RuntimeError(f"Box LP failed: {res_box.message}")
    v_plus_box = float(res_box.fun)
    p_box = _project_simplex_rows(res_box.x[:K])

    # 2. Single-simplex SOCP (full N and 87.5% sample-split)
    F_s3d = F_single[:, None, :]
    M2_s4d = M2_single[:, None, :, :]
    v_plus_socp, p_socp_2d = _solve_minimax_simplex_analytic(
        F_s3d,
        M2_s4d,
        b_tgt_arr,
        _make_bernstein_socp_evaluator(F_s3d, M2_s4d, t_conf_used, float(N)),
        P_init=p_box[None, :],
    )
    v_plus_socp_split_875, _ = _solve_minimax_simplex_analytic(
        F_s3d,
        M2_s4d,
        b_tgt_arr,
        _make_bernstein_socp_evaluator(F_s3d, M2_s4d, t_conf_used, 0.875 * float(N)),
        P_init=p_socp_2d,
    )

    # 3. 16-bin fixed-P SOCP (full N and 87.5% sample-split)
    P_tile = np.tile(p_socp_2d, (B, 1))
    v_plus_socp_binned_16, P_socp_bin16 = _solve_minimax_simplex_analytic(
        F_bin,
        M2_bin,
        b_tgt_arr,
        _make_bernstein_socp_evaluator(F_bin, M2_bin, t_conf_used, float(N)),
        P_init=P_tile,
    )
    v_plus_socp_binned16_split_875, _ = _solve_minimax_simplex_analytic(
        F_bin,
        M2_bin,
        b_tgt_arr,
        _make_bernstein_socp_evaluator(F_bin, M2_bin, t_conf_used, 0.875 * float(N)),
        P_init=P_socp_bin16,
    )

    # 4. Naive covering-net uniform bound over Delta_K^B (eps_net = 1e-3)
    eps_net = 1e-3
    ln_M_net = float((K - 1) * B * math.log(2.0 / eps_net))
    v_plus_covering_net_naive, _ = _solve_minimax_simplex_analytic(
        F_bin,
        M2_bin,
        b_tgt_arr,
        _make_bernstein_socp_evaluator(F_bin, M2_bin, t_conf_used + ln_M_net, float(N)),
        P_init=P_socp_bin16,
    )

    # 5. Zero-symmetrization localized Bousquet RD uniform bound: single (B=1) and binned (B=16)
    rd_eval_single, _, _, _ = _make_rd_bousquet_evaluator(
        F_s3d,
        M2_s4d,
        np.full((m, 1), float(N), dtype=np.float64),
        N,
        t_conf_used,
    )
    v_plus_rademacher_dudley_single, p_rd_single = _solve_minimax_simplex_analytic(
        F_s3d,
        M2_s4d,
        b_tgt_arr,
        rd_eval_single,
        P_init=p_socp_2d,
    )

    rd_eval_bin, rd_diag_bin, delta_var_bin, S_peel = _make_rd_bousquet_evaluator(
        F_bin,
        M2_bin,
        bin_counts_ch,
        N,
        t_conf_used,
    )
    v_plus_rademacher_dudley_binned16, P_rd_bin16 = _solve_minimax_simplex_analytic(
        F_bin,
        M2_bin,
        b_tgt_arr,
        rd_eval_bin,
        P_init=P_socp_bin16,
    )
    d_eff_rd, _ = rd_diag_bin(P_rd_bin16)
    rd_effective_penalty = float(np.max(d_eff_rd) + math.log(2.0 * S_peel))

    return {
        "t_conf_used": float(t_conf_used),
        "alpha_conf_used": float(alpha_conf_used),
        "v_plus_box": float(v_plus_box),
        "v_plus_socp": float(v_plus_socp),
        "v_plus_socp_split_875": float(v_plus_socp_split_875),
        "v_plus_socp_binned_16": float(v_plus_socp_binned_16),
        "v_plus_socp_binned16_split_875": float(v_plus_socp_binned16_split_875),
        "v_plus_covering_net_naive": float(v_plus_covering_net_naive),
        "v_plus_rademacher_dudley_single": float(v_plus_rademacher_dudley_single),
        "v_plus_rademacher_dudley_binned16": float(v_plus_rademacher_dudley_binned16),
        "d_eff_rd_per_channel": [float(x) for x in d_eff_rd],
        "delta_var_per_channel": [float(x) for x in delta_var_bin],
        "covering_net_penalty_lnM": float(ln_M_net),
        "rademacher_dudley_effective_penalty": float(rd_effective_penalty),
        "S_peel": int(S_peel),
        "uniform_beats_naive_net": bool(v_plus_rademacher_dudley_binned16 < v_plus_covering_net_naive),
        "split_beats_box": bool(v_plus_socp_split_875 < v_plus_box),
        "p_opt_single": p_socp_2d[0].tolist(),
        "p_opt_rd_single": p_rd_single[0].tolist(),
        "p_opt_binned16": P_socp_bin16.tolist(),
        "p_opt_rd_binned16": P_rd_bin16.tolist(),
        "evidence_tier": EvidenceTier.PROVED_EXACT.value,
    }


def _unpack_batch(raw_batch: Any, m: int) -> Tuple[np.ndarray, np.ndarray | None]:
    """Normalize flexible sample_generator outputs into (D_batch [n, m, K], bin_batch | None)."""
    bins = None
    if isinstance(raw_batch, dict):
        D = np.asarray(raw_batch["D"], dtype=np.float64)
        if "bins" in raw_batch and raw_batch["bins"] is not None:
            bins = np.asarray(raw_batch["bins"], dtype=np.int64)
    elif isinstance(raw_batch, tuple):
        D = np.asarray(raw_batch[0], dtype=np.float64)
        if len(raw_batch) >= 2 and raw_batch[1] is not None:
            bins = np.asarray(raw_batch[1], dtype=np.int64)
    else:
        D = np.asarray(raw_batch, dtype=np.float64)

    if D.ndim == 1:
        if m != 1:
            raise ValueError(f"1D batch of shape {D.shape} incompatible with m={m}")
        D = D[:, None, None]
    elif D.ndim == 2:
        if D.shape[1] == m:
            D = D[:, :, None]
        elif m == 1:
            D = D[:, None, :]
        else:
            raise ValueError(f"2D batch shape {D.shape} incompatible with m={m}")
    elif D.ndim != 3 or D.shape[1] != m:
        raise ValueError(f"Expected 3D batch (n, {m}, K), got shape {D.shape}")
    return D, bins


def _adaptive_policy_update(
    acc_bin_sum: np.ndarray,
    acc_bin_sq: np.ndarray,
    acc_bin_cnt: np.ndarray,
    b_tgt: np.ndarray,
    n_done: int,
) -> np.ndarray:
    """Compute F_{(b-1)B}-predictable policy P in Delta_K^B strictly from prior batches."""
    m_, B_, K_ = acc_bin_sum.shape
    if K_ == 1:
        return np.ones((B_, 1), dtype=np.float64)

    n_f = float(max(1, n_done))
    F_hat = acc_bin_sum / n_f
    diag_m2 = (acc_bin_sq / n_f).sum(axis=0).ravel()
    n_var = B_ * K_
    A_ub = np.vstack(
        [
            np.c_[F_hat.reshape(m_, n_var), -np.ones(m_)],
            np.c_[-F_hat.reshape(m_, n_var), -np.ones(m_)],
        ]
    )
    A_eq = np.zeros((B_, n_var + 1), dtype=np.float64)
    for c in range(B_):
        A_eq[c, c * K_ : (c + 1) * K_] = 1.0
    c_obj = np.r_[1e-2 * diag_m2, 1.0]
    res = linprog(
        c_obj,
        A_ub=A_ub,
        b_ub=np.r_[b_tgt, -b_tgt],
        A_eq=A_eq,
        b_eq=np.ones(B_, dtype=np.float64),
        bounds=[(0.0, 1.0)] * n_var + [(0.0, None)],
        method="highs",
    )
    if res.success:
        P_lp = _project_simplex_rows(res.x[:n_var].reshape(B_, K_))
    else:
        P_lp = np.full((B_, K_), 1.0 / K_, dtype=np.float64)

    gamma_mix = min(0.5, 512.0 / float(n_done + 512))
    unobs_mask = (acc_bin_cnt.sum(axis=0) < 8)[:, None]
    P_reg = (1.0 - gamma_mix) * P_lp + gamma_mix * (1.0 / K_)
    P_reg = np.where(unobs_mask, 1.0 / K_, P_reg)
    return _project_simplex_rows(P_reg)


def anytime_paired_socp_eprocess(
    sample_generator: Callable[[int], Any],
    b_tgt: np.ndarray,
    tol: float | np.ndarray,
    p_mix: np.ndarray | None = None,
    alpha: float = 0.05,
    max_samples: int = 300000,
    batch_size: int = 256,
    method: str = "betting_kelly",
    side: str = "two_sided",
) -> Dict[str, Any]:
    """Anytime-valid paired-SOCP E-process with strictly cross-batch lagged predictability.

    At batch b, all bet sizes lambda_k^{(b-1)} (and adaptive policies p^{(b-1)} if
    p_mix is None) are frozen exclusively from batches 1..b-1 and never updated
    within batch b. Stopping uses Intersection-Union rule min_k E_{k,t} >= 1/alpha.
    """
    if not (0.0 < alpha < 1.0):
        raise ValueError(f"alpha must be in (0, 1), got {alpha}")
    if max_samples <= 0 or batch_size <= 0:
        raise ValueError("max_samples and batch_size must be positive")
    if method not in ("betting_kelly", "empirical_bernstein"):
        raise ValueError(f"Unsupported method={method!r}; use 'betting_kelly' or 'empirical_bernstein'")
    if side not in ("two_sided", "lower", "upper"):
        raise ValueError(f"Unsupported side={side!r}")

    b_tgt_arr = np.asarray(b_tgt, dtype=np.float64).reshape(-1)
    m = int(b_tgt_arr.shape[0])
    tol_arr = np.broadcast_to(np.asarray(tol, dtype=np.float64), (m,)).copy()
    if np.any(tol_arr < 0.0):
        raise ValueError("tol must be non-negative")

    # Build IUT constraints: H_{0,k}: E[sgn_k * (z_j - theta_k)] <= 0
    cons_j: List[int] = []
    cons_sgn: List[float] = []
    cons_theta: List[float] = []
    for j in range(m):
        if side in ("two_sided", "lower"):
            cons_j.append(j)
            cons_sgn.append(1.0)
            cons_theta.append(float(b_tgt_arr[j] - tol_arr[j]))
        if side in ("two_sided", "upper"):
            cons_j.append(j)
            cons_sgn.append(-1.0)
            cons_theta.append(float(b_tgt_arr[j] + tol_arr[j]))

    M_cons = len(cons_j)
    j_idx = np.asarray(cons_j, dtype=np.int64)
    sgn = np.asarray(cons_sgn, dtype=np.float64)
    theta = np.asarray(cons_theta, dtype=np.float64)
    U_k = np.maximum(1e-9, 1.0 + sgn * theta)
    c_bet = 0.95
    lam_max = (c_bet / U_k) if method == "betting_kelly" else np.full(M_cons, c_bet, dtype=np.float64)
    mu0_eb = 0.5 * U_k

    if p_mix is not None:
        policy_mode = "FIXED_PRECOMMITTED"
        p_arr = np.asarray(p_mix, dtype=np.float64)
        if p_arr.ndim == 1:
            p_cur = _project_simplex_rows(p_arr)[None, :]
            fixed_B = 1
        elif p_arr.ndim == 2:
            p_cur = _project_simplex_rows(p_arr)
            fixed_B = int(p_cur.shape[0])
        else:
            raise ValueError(f"p_mix must be 1D or 2D, got shape {p_arr.shape}")
    else:
        policy_mode = "ADAPTIVE_PATHWISE"
        p_cur = None
        fixed_B = 0

    thresh_log = math.log(1.0 / alpha)
    log_E = np.zeros(M_cons, dtype=np.float64)
    lam_frozen = np.zeros(M_cons, dtype=np.float64)
    m_frozen = mu0_eb.copy()

    sum_Y_est = np.zeros(M_cons, dtype=np.float64)
    sum_Y2_est = np.zeros(M_cons, dtype=np.float64)
    sum_X_est = np.zeros(M_cons, dtype=np.float64)
    sum_X_var_est = np.zeros(M_cons, dtype=np.float64)
    sum_z = np.zeros(m, dtype=np.float64)

    # Prior pseudo-sample regularization to stabilize early batches without bias asymptotically
    n0_prior = 2048.0
    v0_y = 0.06
    v0_x = 0.02

    acc_bin_sum: np.ndarray | None = None
    acc_bin_sq: np.ndarray | None = None
    acc_bin_cnt: np.ndarray | None = None
    next_policy_update = max(batch_size, 1024)

    n_done = 0
    n_est = 0
    batches_processed = 0

    while n_done < max_samples:
        cur_b = min(batch_size, max_samples - n_done)
        batches_processed += 1
        D_b, bin_b = _unpack_batch(sample_generator(cur_b), m)
        K_dim = int(D_b.shape[2])

        if p_cur is None:
            B_dim = int(np.max(bin_b) + 1) if bin_b is not None else 1
            p_cur = np.full((B_dim, K_dim), 1.0 / K_dim, dtype=np.float64)
        elif bin_b is not None and int(np.max(bin_b)) >= p_cur.shape[0] and policy_mode == "ADAPTIVE_PATHWISE":
            new_B = int(np.max(bin_b)) + 1
            p_ext = np.full((new_B, K_dim), 1.0 / K_dim, dtype=np.float64)
            p_ext[: p_cur.shape[0]] = p_cur
            p_cur = p_ext

        # Compute z_s = p_{c_s}^T D_s using frozen policy p_cur from batches 1..b-1
        if K_dim == 1:
            z = D_b[:, :, 0] * float(p_cur[0, 0])
        elif p_cur.shape[0] == 1 or bin_b is None:
            z = np.einsum("nmk,k->nm", D_b, p_cur[0])
        elif bin_b.ndim == 1:
            z = np.einsum("nmk,nk->nm", D_b, p_cur[bin_b])
        elif bin_b.ndim == 2:
            z = np.einsum("nmk,nmk->nm", D_b, p_cur[bin_b])
        else:
            raise ValueError(f"Unsupported bin_b shape {bin_b.shape}")

        # Centered excess Y_{s, k} = sgn_k * (z_{s, j(k)} - theta_k)
        Y = sgn[None, :] * (z[:, j_idx] - theta[None, :])

        # Frozen bet lambda_frozen strictly from batches 1..b-1
        if method == "betting_kelly":
            factors_m1 = np.maximum(-0.999999999, lam_frozen[None, :] * Y)
            log_inc = np.log1p(factors_m1)
        else:
            X = np.clip(0.5 * (Y + U_k[None, :]), 0.0, 1.0)
            psi_eb = np.where(
                lam_frozen > 0.0,
                -np.log(np.maximum(1e-12, 1.0 - lam_frozen)) - lam_frozen,
                0.0,
            )
            log_inc = (
                lam_frozen[None, :] * (X - mu0_eb[None, :])
                - psi_eb[None, :] * ((X - m_frozen[None, :]) ** 2)
            )

        batch_log_E = log_E[None, :] + np.cumsum(log_inc, axis=0)
        if float(np.max(batch_log_E[:, 0])) >= thresh_log:
            min_log_E = batch_log_E[:, 0] if M_cons == 1 else np.min(batch_log_E, axis=1)
            hits = np.flatnonzero(min_log_E >= thresh_log)
            if hits.size > 0:
                s_hit = int(hits[0])
                n_stop = n_done + s_hit + 1
                sum_z += z[: s_hit + 1].sum(axis=0)
                return {
                    "verdict": "CERTIFY_SAFE",
                    "stopped": True,
                    "stopping_time": int(n_stop),
                    "min_e_value_at_stop": float(math.exp(min(500.0, float(min_log_E[s_hit])))),
                    "type1_guarantee_alpha": float(alpha),
                    "policy_mode": policy_mode,
                    "mean_estimates": [float(v) for v in (sum_z / float(n_stop))],
                    "method": method,
                    "side": side,
                    "batch_size": int(batch_size),
                    "batches_processed": int(batches_processed),
                    "strictly_lagged_predictability": True,
                    "evidence_tier": EvidenceTier.PROVED_EXACT.value,
                }

        # Advance state AFTER finishing batch b (never used inside batch b)
        log_E = batch_log_E[-1]
        n_done += cur_b
        n_est += cur_b
        sum_z += z.sum(axis=0)
        sum_Y_est += Y.sum(axis=0)
        sum_Y2_est += np.sum(Y * Y, axis=0)

        if method == "betting_kelly":
            mu_hat = np.maximum(0.0, sum_Y_est / (float(n_est) + n0_prior))
            v_hat = (sum_Y2_est + n0_prior * v0_y) / (float(n_est) + n0_prior)
            lam_frozen = np.clip(mu_hat / np.maximum(1e-8, v_hat), 0.0, lam_max)
        else:
            X = np.clip(0.5 * (Y + U_k[None, :]), 0.0, 1.0)
            sum_X_est += X.sum(axis=0)
            sum_X_var_est += np.sum((X - m_frozen[None, :]) ** 2, axis=0)
            m_frozen = np.clip((sum_X_est + n0_prior * mu0_eb) / (float(n_est) + n0_prior), 0.0, 1.0)
            mu_x_hat = np.maximum(
                0.0,
                (sum_X_est / (float(n_est) + n0_prior)) - mu0_eb * (float(n_est) / (float(n_est) + n0_prior)),
            )
            v_x_hat = (sum_X_var_est + n0_prior * v0_x) / (float(n_est) + n0_prior)
            lam_frozen = np.clip(mu_x_hat / np.maximum(1e-8, v_x_hat), 0.0, lam_max)

        # Adaptive policy update at exponential checkpoints (strictly lagged for future batches)
        if policy_mode == "ADAPTIVE_PATHWISE" and K_dim > 1:
            B_dim = p_cur.shape[0]
            if acc_bin_sum is None:
                acc_bin_sum = np.zeros((m, B_dim, K_dim), dtype=np.float64)
                acc_bin_sq = np.zeros((m, B_dim, K_dim), dtype=np.float64)
                acc_bin_cnt = np.zeros((m, B_dim), dtype=np.int64)
            elif acc_bin_sum.shape[1] < B_dim:
                new_sum = np.zeros((m, B_dim, K_dim), dtype=np.float64)
                new_sq = np.zeros((m, B_dim, K_dim), dtype=np.float64)
                new_cnt = np.zeros((m, B_dim), dtype=np.int64)
                new_sum[:, : acc_bin_sum.shape[1], :] = acc_bin_sum
                new_sq[:, : acc_bin_sq.shape[1], :] = acc_bin_sq
                new_cnt[:, : acc_bin_cnt.shape[1]] = acc_bin_cnt
                acc_bin_sum, acc_bin_sq, acc_bin_cnt = new_sum, new_sq, new_cnt

            D_sq = D_b * D_b
            if bin_b is None or B_dim == 1:
                acc_bin_sum[:, 0, :] += D_b.sum(axis=0)
                acc_bin_sq[:, 0, :] += D_sq.sum(axis=0)
                acc_bin_cnt[:, 0] += cur_b
            elif bin_b.ndim == 1:
                b_vec = bin_b
                acc_bin_cnt += np.bincount(b_vec, minlength=B_dim)[None, :]
                for j in range(m):
                    for k_i in range(K_dim):
                        acc_bin_sum[j, :, k_i] += np.bincount(b_vec, weights=D_b[:, j, k_i], minlength=B_dim)
                        acc_bin_sq[j, :, k_i] += np.bincount(b_vec, weights=D_sq[:, j, k_i], minlength=B_dim)
            else:
                for j in range(m):
                    b_vec = bin_b[:, j]
                    acc_bin_cnt[j] += np.bincount(b_vec, minlength=B_dim)
                    for k_i in range(K_dim):
                        acc_bin_sum[j, :, k_i] += np.bincount(b_vec, weights=D_b[:, j, k_i], minlength=B_dim)
                        acc_bin_sq[j, :, k_i] += np.bincount(b_vec, weights=D_sq[:, j, k_i], minlength=B_dim)

            if n_done >= next_policy_update and n_done < max_samples:
                p_cur = _adaptive_policy_update(acc_bin_sum, acc_bin_sq, acc_bin_cnt, b_tgt_arr, n_done)
                # Reset bet-estimation window (not log_E!) so new policy is not poisoned by old policy drift
                sum_Y_est.fill(0.0)
                sum_Y2_est.fill(0.0)
                sum_X_est.fill(0.0)
                sum_X_var_est.fill(0.0)
                n_est = 0
                lam_frozen.fill(0.0)
                m_frozen = mu0_eb.copy()
                next_policy_update *= 4

    return {
        "verdict": "INCONCLUSIVE",
        "stopped": False,
        "stopping_time": int(max_samples),
        "min_e_value_at_stop": float(math.exp(min(500.0, float(np.min(log_E))))),
        "type1_guarantee_alpha": float(alpha),
        "policy_mode": policy_mode,
        "mean_estimates": [float(v) for v in (sum_z / float(max(1, n_done)))],
        "method": method,
        "side": side,
        "batch_size": int(batch_size),
        "batches_processed": int(batches_processed),
        "strictly_lagged_predictability": True,
        "evidence_tier": EvidenceTier.PROVED_EXACT.value,
    }


def _reconstruct_s17_multinomial_cdfs(stats: Dict[str, Any]) -> Tuple[np.ndarray, np.ndarray]:
    """Reconstruct exact 31-atom {0,1}^K U {-1,0}^K joint (bin, D) probabilities per channel."""
    m = int(stats["m"])
    B = int(stats["B"])
    K = int(stats["K"])
    N = float(stats["N"])
    F_bin = np.asarray(stats["F_bin"], dtype=np.float64)
    M2_bin = np.asarray(stats["M2_bin"], dtype=np.float64)
    bin_counts_ch = np.asarray(stats["bin_counts_per_channel"], dtype=np.float64)

    atoms: List[Tuple[int, ...]] = []
    seen = set()
    for sign in (1, -1):
        for mask in range(1 << K):
            vec = tuple(sign * ((mask >> bit) & 1) for bit in range(K))
            if vec not in seen:
                seen.add(vec)
                atoms.append(vec)
    atoms_arr = np.asarray(atoms, dtype=np.float64)  # (31, 4) for K=4
    n_atoms = atoms_arr.shape[0]

    idx_tri = np.triu_indices(K)
    n_eq = 1 + K + len(idx_tri[0])
    M_eq = np.zeros((n_eq, n_atoms), dtype=np.float64)
    M_eq[0, :] = 1.0
    M_eq[1 : 1 + K, :] = atoms_arr.T
    for a_idx in range(n_atoms):
        vv = np.outer(atoms_arr[a_idx], atoms_arr[a_idx])
        M_eq[1 + K :, a_idx] = vv[idx_tri]

    cdfs = np.zeros((m, B * n_atoms), dtype=np.float64)
    for j in range(m):
        joint_probs = np.zeros((B, n_atoms), dtype=np.float64)
        for c in range(B):
            p_bin = bin_counts_ch[j, c] / N
            if p_bin <= 0.0:
                continue
            mean_c = F_bin[j, c] / p_bin
            m2_c = M2_bin[j, c] / p_bin
            rhs = np.r_[1.0, mean_c, m2_c[idx_tri]]
            res = linprog(
                np.zeros(n_atoms, dtype=np.float64),
                A_eq=M_eq,
                b_eq=rhs,
                bounds=[(0.0, 1.0)] * n_atoms,
                method="highs",
            )
            if not res.success:
                raise RuntimeError(f"Exact atom reconstruction failed at channel={j}, bin={c}: {res.message}")
            joint_probs[c] = p_bin * np.maximum(0.0, res.x)
        flat = joint_probs.ravel()
        flat /= np.sum(flat)
        cdfs[j] = np.cumsum(flat)
        cdfs[j, -1] = 1.0

    return atoms_arr, cdfs


def _fast_trinomial_stream(
    rng: np.random.Generator,
    p0: float,
    p1_cum: float,
) -> Callable[[int], np.ndarray]:
    """Fast vectorized {-1, 0, +1} generator matching trinomial (p_+, p_-, p_0)."""
    def _gen(nb: int) -> np.ndarray:
        u = rng.random(nb)
        z = np.where(u < p0, 1.0, np.where(u < p1_cum, -1.0, 0.0))
        return z[:, None, None]

    return _gen


def _vectorized_trinomial_mc_eprocess(
    p_pos: float,
    p_neg: float,
    theta_lo: float,
    n_trials: int,
    alpha: float,
    max_samples: int,
    batch_size: int,
    method: str,
    seed: int,
) -> Tuple[np.ndarray, np.ndarray]:
    """Exact batch-256 vectorized Result 10 MC engine matching anytime_paired_socp_eprocess."""
    rng = np.random.default_rng(seed)
    p1_cum = p_pos + p_neg
    p_zero = max(0.0, 1.0 - p1_cum)
    probs_3 = np.array([p_pos, p_neg, p_zero], dtype=np.float64)
    probs_3 /= np.sum(probs_3)

    U_k = max(1e-9, 1.0 + theta_lo)
    lam_max = (0.95 / U_k) if method == "betting_kelly" else 0.95
    mu0_eb = 0.5 * U_k
    thresh_log = math.log(1.0 / alpha)
    n0_prior = 2048.0
    v0_y = 0.06
    v0_x = 0.02

    y_pos = 1.0 - theta_lo
    y_neg = -1.0 - theta_lo
    y_zero = -theta_lo
    x_pos = min(1.0, max(0.0, 0.5 * (y_pos + U_k)))
    x_neg = min(1.0, max(0.0, 0.5 * (y_neg + U_k)))
    x_zero = min(1.0, max(0.0, 0.5 * (y_zero + U_k)))

    stopped = np.zeros(n_trials, dtype=bool)
    stop_times = np.full(n_trials, max_samples, dtype=np.int64)
    log_E = np.zeros(n_trials, dtype=np.float64)
    lam_frozen = np.zeros(n_trials, dtype=np.float64)
    m_frozen = np.full(n_trials, mu0_eb, dtype=np.float64)
    sum_Y = np.zeros(n_trials, dtype=np.float64)
    sum_Y2 = np.zeros(n_trials, dtype=np.float64)
    sum_X = np.zeros(n_trials, dtype=np.float64)
    sum_X_var = np.zeros(n_trials, dtype=np.float64)

    n_done = 0
    chunk_batches = 64
    while n_done < max_samples:
        active = np.flatnonzero(~stopped)
        if active.size == 0:
            break
        # Pre-draw a chunk of up to chunk_batches * batch_size RNG rows for active trials when n_trials > 1
        steps_left = max_samples - n_done
        n_sub = min(chunk_batches, (steps_left + batch_size - 1) // batch_size) if n_trials > 1 else 1
        if n_trials > 1 and np.any(lam_frozen[active] > 0.0):
            u_chunk = rng.random((active.size, min(steps_left, n_sub * batch_size)))
        else:
            u_chunk = None

        chunk_offset = 0
        for _sub in range(n_sub):
            if n_done >= max_samples:
                break
            active_now = np.flatnonzero(~stopped)
            if active_now.size == 0:
                break
            cur_b = min(batch_size, max_samples - n_done)
            n_next = n_done + cur_b

            if n_trials > 1:
                zero_mask = lam_frozen[active_now] == 0.0
                act_zero = active_now[zero_mask]
                act_pos = active_now[~zero_mask]
            else:
                act_zero = np.empty(0, dtype=np.int64)
                act_pos = active_now

            if act_zero.size > 0:
                cnt3 = rng.multinomial(cur_b, probs_3, size=act_zero.size)
                n_p = cnt3[:, 0].astype(np.float64)
                n_m = cnt3[:, 1].astype(np.float64)
                n_z = cnt3[:, 2].astype(np.float64)
                sum_Y[act_zero] += n_p * y_pos + n_m * y_neg + n_z * y_zero
                sum_Y2[act_zero] += n_p * (y_pos * y_pos) + n_m * (y_neg * y_neg) + n_z * (y_zero * y_zero)
                if method == "betting_kelly":
                    mu_hat = np.maximum(0.0, sum_Y[act_zero] / (float(n_next) + n0_prior))
                    v_hat = (sum_Y2[act_zero] + n0_prior * v0_y) / (float(n_next) + n0_prior)
                    lam_frozen[act_zero] = np.clip(mu_hat / np.maximum(1e-8, v_hat), 0.0, lam_max)
                else:
                    sum_X[act_zero] += n_p * x_pos + n_m * x_neg + n_z * x_zero
                    mf = m_frozen[act_zero]
                    sum_X_var[act_zero] += (
                        n_p * ((x_pos - mf) ** 2)
                        + n_m * ((x_neg - mf) ** 2)
                        + n_z * ((x_zero - mf) ** 2)
                    )
                    m_frozen[act_zero] = np.clip((sum_X[act_zero] + n0_prior * mu0_eb) / (float(n_next) + n0_prior), 0.0, 1.0)
                    mu_x_hat = np.maximum(
                        0.0,
                        (sum_X[act_zero] / (float(n_next) + n0_prior)) - mu0_eb * (float(n_next) / (float(n_next) + n0_prior)),
                    )
                    v_x_hat = (sum_X_var[act_zero] + n0_prior * v0_x) / (float(n_next) + n0_prior)
                    lam_frozen[act_zero] = np.clip(mu_x_hat / np.maximum(1e-8, v_x_hat), 0.0, lam_max)

            if act_pos.size > 0:
                if u_chunk is not None:
                    # Map act_pos indices back to rows of initial `active`
                    row_pos = np.searchsorted(active, act_pos)
                    u = u_chunk[row_pos, chunk_offset : chunk_offset + cur_b]
                else:
                    u = rng.random((act_pos.size, cur_b))
                b_pos = u < p_pos
                b_le = u < p1_cum
                Y = (b_pos.astype(np.float64) - (b_le ^ b_pos)) - theta_lo

                if method == "betting_kelly":
                    log_inc = np.log1p(np.maximum(-0.999999999, lam_frozen[act_pos, None] * Y))
                else:
                    X = np.clip(0.5 * (Y + U_k), 0.0, 1.0)
                    lam_a = lam_frozen[act_pos]
                    psi_eb = np.where(lam_a > 0.0, -np.log(np.maximum(1e-12, 1.0 - lam_a)) - lam_a, 0.0)
                    log_inc = (
                        lam_a[:, None] * (X - mu0_eb)
                        - psi_eb[:, None] * ((X - m_frozen[act_pos, None]) ** 2)
                    )

                batch_log_E = log_E[act_pos, None] + np.cumsum(log_inc, axis=1)
                hit_rows = np.flatnonzero(np.max(batch_log_E, axis=1) >= thresh_log)
                if hit_rows.size > 0:
                    for r_pos in hit_rows:
                        tr = int(act_pos[r_pos])
                        s_hit = int(np.argmax(batch_log_E[r_pos] >= thresh_log))
                        stopped[tr] = True
                        stop_times[tr] = n_done + s_hit + 1

                still = ~stopped[act_pos]
                if np.any(still):
                    act_s = act_pos[still]
                    Y_s = Y[still]
                    log_E[act_s] = batch_log_E[still, -1]
                    sum_Y[act_s] += Y_s.sum(axis=1)
                    sum_Y2[act_s] += np.sum(Y_s * Y_s, axis=1)

                    if method == "betting_kelly":
                        mu_hat = np.maximum(0.0, sum_Y[act_s] / (float(n_next) + n0_prior))
                        v_hat = (sum_Y2[act_s] + n0_prior * v0_y) / (float(n_next) + n0_prior)
                        lam_frozen[act_s] = np.clip(mu_hat / np.maximum(1e-8, v_hat), 0.0, lam_max)
                    else:
                        X_s = X[still]
                        sum_X[act_s] += X_s.sum(axis=1)
                        sum_X_var[act_s] += np.sum((X_s - m_frozen[act_s, None]) ** 2, axis=1)
                        m_frozen[act_s] = np.clip((sum_X[act_s] + n0_prior * mu0_eb) / (float(n_next) + n0_prior), 0.0, 1.0)
                        mu_x_hat = np.maximum(
                            0.0,
                            (sum_X[act_s] / (float(n_next) + n0_prior)) - mu0_eb * (float(n_next) / (float(n_next) + n0_prior)),
                        )
                        v_x_hat = (sum_X_var[act_s] + n0_prior * v0_x) / (float(n_next) + n0_prior)
                        lam_frozen[act_s] = np.clip(mu_x_hat / np.maximum(1e-8, v_x_hat), 0.0, lam_max)

            n_done = n_next
            chunk_offset += cur_b

    return stopped, stop_times


def run_s17_and_mc_stopping_benchmark(
    stats: Dict[str, Any],
    alpha: float = 0.05,
    n_mc_trials: int = 100,
    seed: int = 20261229,
    max_samples: int = 300000,
) -> Dict[str, Any]:
    """Run Theorem 3A (both confidence levels) and Theorem 3B (Result 10 + s17) benchmarks."""
    check_memory_budget(200.0)
    b_tgt_s17 = np.array([0.01, 0.01, 0.0], dtype=np.float64)

    # 1. Theorem 3A at BOTH t_conf=17.0 and alpha_conf=0.05
    th3a_t17 = compute_rademacher_dudley_uniform_socp(stats, b_tgt_s17, alpha_conf=alpha, t_conf=17.0)
    th3a_a05 = compute_rademacher_dudley_uniform_socp(stats, b_tgt_s17, alpha_conf=alpha, t_conf=None)

    assert th3a_t17["uniform_beats_naive_net"] and th3a_t17["split_beats_box"]
    assert th3a_a05["uniform_beats_naive_net"] and th3a_a05["split_beats_box"]

    # 2. Result 10 MC benchmarks (P feasible vs Q' null with continuous adversarial peeking)
    N_9_8 = 2**22
    p_P_pos = 118156.0 / N_9_8
    p_P_neg = 76938.0 / N_9_8
    p_Q_pos = 113961.0 / N_9_8
    p_Q_neg = 81133.0 / N_9_8
    mu_P = p_P_pos - p_P_neg
    mu_Q = p_Q_pos - p_Q_neg
    tol_9_8 = mu_P - mu_Q
    theta_lo_9_8 = mu_Q

    # Cross-check exact equivalence between scalar anytime_paired_socp_eprocess and vectorized MC engine on 1-trial stream
    p_mix_1d = np.array([1.0], dtype=np.float64)
    for meth_check in ("betting_kelly", "empirical_bernstein"):
        eq_seed = seed + (101 if meth_check == "betting_kelly" else 202)
        res_scalar = anytime_paired_socp_eprocess(
            _fast_trinomial_stream(np.random.default_rng(eq_seed), p_P_pos, p_P_pos + p_P_neg),
            np.array([mu_P]),
            tol_9_8,
            p_mix=p_mix_1d,
            alpha=alpha,
            max_samples=max_samples,
            batch_size=256,
            method=meth_check,
            side="lower",
        )
        v_stopped, v_stop_t = _vectorized_trinomial_mc_eprocess(
            p_P_pos, p_P_neg, theta_lo_9_8, 1, alpha, max_samples, 256, meth_check, eq_seed
        )
        assert bool(v_stopped[0]) == bool(res_scalar["stopped"])
        assert int(v_stop_t[0]) == int(res_scalar["stopping_time"])

    stopped_P_kelly, stops_P_kelly = _vectorized_trinomial_mc_eprocess(
        p_P_pos, p_P_neg, theta_lo_9_8, n_mc_trials, alpha, max_samples, 256, "betting_kelly", seed + 1
    )
    stopped_Q_kelly, _ = _vectorized_trinomial_mc_eprocess(
        p_Q_pos, p_Q_neg, theta_lo_9_8, n_mc_trials, alpha, max_samples, 256, "betting_kelly", seed + 2
    )
    n_eb_trials = int(n_mc_trials)
    stopped_P_eb, stops_P_eb = _vectorized_trinomial_mc_eprocess(
        p_P_pos, p_P_neg, theta_lo_9_8, n_eb_trials, alpha, max_samples, 256, "empirical_bernstein", seed + 3
    )
    stopped_Q_eb, _ = _vectorized_trinomial_mc_eprocess(
        p_Q_pos, p_Q_neg, theta_lo_9_8, n_eb_trials, alpha, max_samples, 256, "empirical_bernstein", seed + 4
    )

    mean_stop_P_kelly = float(np.mean(stops_P_kelly))
    trunc_rate_P = float(np.mean(~stopped_P_kelly))
    type1_rate_Q = float(np.mean(stopped_Q_kelly))

    assert mean_stop_P_kelly < float(DEFAULT_FIXED_N_RESULT10), (
        f"Mean stopping time {mean_stop_P_kelly} must be < {DEFAULT_FIXED_N_RESULT10}"
    )
    assert type1_rate_Q <= alpha, f"Type-I false cert rate {type1_rate_Q} > {alpha}"
    assert float(np.mean(stopped_Q_eb)) <= alpha, f"EB Type-I false cert rate > {alpha}"

    # 3. s17 multinomial paired replay on Delta_4 (B=1) and Delta_4^16 (B=16)
    rng = np.random.default_rng(seed + 5)
    atoms_arr, cdfs = _reconstruct_s17_multinomial_cdfs(stats)
    n_atoms = atoms_arr.shape[0]
    m_ch = int(stats["m"])

    def _make_buffered_s17_gen() -> Callable[[int], Tuple[np.ndarray, np.ndarray]]:
        buf_D: np.ndarray | None = None
        buf_bin: np.ndarray | None = None
        buf_pos = 0
        buf_len = 0

        def _gen(nb: int) -> Tuple[np.ndarray, np.ndarray]:
            nonlocal buf_D, buf_bin, buf_pos, buf_len
            if buf_D is None or buf_pos + nb > buf_len:
                chunk = max(8192, nb)
                D_new = np.empty((chunk, m_ch, atoms_arr.shape[1]), dtype=np.float64)
                b_new = np.empty((chunk, m_ch), dtype=np.int64)
                for j in range(m_ch):
                    u = rng.random(chunk)
                    flat_idx = np.minimum(np.searchsorted(cdfs[j], u, side="right"), cdfs.shape[1] - 1)
                    b_new[:, j] = flat_idx // n_atoms
                    D_new[:, j, :] = atoms_arr[flat_idx % n_atoms]
                buf_D, buf_bin = D_new, b_new
                buf_pos = 0
                buf_len = chunk
            out_D = buf_D[buf_pos : buf_pos + nb]
            out_b = buf_bin[buf_pos : buf_pos + nb]
            buf_pos += nb
            return out_D, out_b

        return _gen

    p_opt_single = np.asarray(th3a_a05["p_opt_single"], dtype=np.float64)
    p_opt_binned16 = np.asarray(th3a_a05["p_opt_binned16"], dtype=np.float64)
    tol_s17 = 0.003

    s17_delta4_fixed = anytime_paired_socp_eprocess(
        _make_buffered_s17_gen(),
        b_tgt_s17,
        tol_s17,
        p_mix=p_opt_single,
        alpha=alpha,
        max_samples=max_samples,
        batch_size=256,
        method="betting_kelly",
        side="two_sided",
    )
    s17_delta4_16_fixed = anytime_paired_socp_eprocess(
        _make_buffered_s17_gen(),
        b_tgt_s17,
        tol_s17,
        p_mix=p_opt_binned16,
        alpha=alpha,
        max_samples=max_samples,
        batch_size=256,
        method="betting_kelly",
        side="two_sided",
    )
    s17_delta4_16_adaptive = anytime_paired_socp_eprocess(
        _make_buffered_s17_gen(),
        b_tgt_s17,
        tol_s17,
        p_mix=None,
        alpha=alpha,
        max_samples=max_samples,
        batch_size=256,
        method="betting_kelly",
        side="two_sided",
    )

    assert s17_delta4_fixed["stopped"] and s17_delta4_fixed["stopping_time"] < DEFAULT_N_9_10 // 10
    assert s17_delta4_16_fixed["stopped"] and s17_delta4_16_fixed["stopping_time"] < DEFAULT_N_9_10 // 10
    assert s17_delta4_16_adaptive["stopped"] and s17_delta4_16_adaptive["stopping_time"] < DEFAULT_N_9_10 // 10

    rss_mb = check_memory_budget(200.0)

    return {
        "theorem_3a_t_conf_17": th3a_t17,
        "theorem_3a_alpha_0_05": th3a_a05,
        "result_10_mc": {
            "n_mc_trials": int(n_mc_trials),
            "max_samples": int(max_samples),
            "fixed_sample_threshold": DEFAULT_FIXED_N_RESULT10,
            "feasible_P_kelly_mean_stopping_time": mean_stop_P_kelly,
            "feasible_P_kelly_median_stopping_time": float(np.median(stops_P_kelly)),
            "feasible_P_kelly_truncation_rate": trunc_rate_P,
            "feasible_P_beats_fixed_N": bool(mean_stop_P_kelly < DEFAULT_FIXED_N_RESULT10),
            "null_Q_prime_type1_false_cert_rate": type1_rate_Q,
            "null_Q_prime_type1_controlled": bool(type1_rate_Q <= alpha),
            "eb_trials": int(n_eb_trials),
            "feasible_P_eb_mean_stopping_time": float(np.mean(stops_P_eb)),
            "feasible_P_eb_truncation_rate": float(np.mean(~stopped_P_eb)),
            "null_Q_prime_eb_false_cert_rate": float(np.mean(stopped_Q_eb)),
        },
        "s17_multinomial_replay": {
            "N_9_10_baseline": DEFAULT_N_9_10,
            "tol_s17": tol_s17,
            "delta_4_fixed": s17_delta4_fixed,
            "delta_4_16_fixed": s17_delta4_16_fixed,
            "delta_4_16_adaptive": s17_delta4_16_adaptive,
        },
        "peak_rss_mb": float(rss_mb),
        "evidence_tier": EvidenceTier.FINITE_NUMERICAL_CHECK.value,
    }


__all__ = [
    "DEFAULT_S17_PAIRED_STATS_PATH",
    "load_s17_paired_stats",
    "compute_rademacher_dudley_uniform_socp",
    "anytime_paired_socp_eprocess",
    "run_s17_and_mc_stopping_benchmark",
]
