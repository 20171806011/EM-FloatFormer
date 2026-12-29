"""Track 6 — Sparse Causal Neuron-Group Localization & Farkas Forbidden-Zone Exclusion.

Implements Theorems 6A, 6B, and 6C of M01 v2.0 (`SPEC.md` §2.6 & §3.2):
  1. `certify_farkas_forbidden_group`: Linearized Gordan/Farkas dual certificates
     (with exact `fractions.Fraction` Gaussian elimination refinement when rational)
     and curvature-budgeted forbidden-zone exclusion via perspective dual minimization.
  2. `compute_subset_impossibility_bound`: Exact sharp curvature-penalized subset
     improvement cap Delta_max_sound(S), optional convex outer relaxation
     `delta_max_opt` on ||Delta theta||_2 <= R_ball, and layer/cardinality necessity
     certification.
  3. `solve_group_sparse_safe_socp`: Pure NumPy/SciPy solver for the convex Sound
     Group-Sparse Cone-Projection SOCP in reduced nullspace coordinates Q_NL
     (pseudo-Huber homotopy + active-support polishing + KKT/CRI certification).
  4. `run_track6_localization_fixtures`: Verifies all 4 deterministic fixtures
     (rational Farkas exclusion, subset necessity cap, strict CRI exact support
     recovery, and explicit polysemanticity/superposition counterexample).
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Dict, Iterable, List, Optional, Sequence, Tuple

import numpy as np
from scipy import optimize

from .common import EvidenceTier, check_memory_budget, orthonormal_nullspace_basis


def _validate_and_normalize_groups(
    groups: Sequence[Sequence[int]],
    p_tot: int,
) -> List[np.ndarray]:
    """Validate that `groups` forms a partition of {0, ..., p_tot - 1}."""
    if not isinstance(groups, (list, tuple)) or len(groups) == 0:
        raise ValueError("groups must be a non-empty sequence of index arrays/lists")
    seen = np.zeros(p_tot, dtype=bool)
    parsed: List[np.ndarray] = []
    total_count = 0
    for g_idx, grp in enumerate(groups):
        arr = np.asarray(list(grp), dtype=int).reshape(-1)
        if arr.size == 0:
            raise ValueError(f"Group {g_idx} is empty")
        if np.any(arr < 0) or np.any(arr >= p_tot):
            raise ValueError(f"Group {g_idx} contains out-of-range index for p_tot={p_tot}")
        if np.any(seen[arr]):
            raise ValueError(f"Group {g_idx} overlaps with an earlier group")
        # Check intra-group duplicates
        if np.unique(arr).size != arr.size:
            raise ValueError(f"Group {g_idx} contains duplicate indices")
        seen[arr] = True
        total_count += int(arr.size)
        parsed.append(arr)
    if total_count != p_tot or not bool(np.all(seen)):
        raise ValueError("groups must partition all indices {0, ..., p_tot - 1}")
    return parsed


def _parse_matrices(
    g_target: Any,
    J_keep: Any,
    J_NL: Any,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Parse and validate g_target (p_tot,), J_keep (m_prot, p_tot), J_NL (m_NL, p_tot)."""
    g_arr = np.asarray(g_target, dtype=float).reshape(-1)
    p_tot = int(g_arr.shape[0])
    if p_tot == 0:
        raise ValueError("g_target must be non-empty")
    if not np.all(np.isfinite(g_arr)):
        raise ValueError("g_target contains non-finite values")

    if J_keep is None:
        A_arr = np.zeros((0, p_tot), dtype=float)
    else:
        A_arr = np.asarray(J_keep, dtype=float)
        if A_arr.size == 0:
            A_arr = np.zeros((0, p_tot), dtype=float)
        elif A_arr.ndim == 1:
            if A_arr.shape[0] != p_tot:
                raise ValueError(f"1D J_keep length {A_arr.shape[0]} != p_tot={p_tot}")
            A_arr = A_arr.reshape(1, p_tot)
        elif A_arr.ndim != 2 or A_arr.shape[1] != p_tot:
            raise ValueError(f"J_keep must have {p_tot} columns, got shape {A_arr.shape}")
    if not np.all(np.isfinite(A_arr)):
        raise ValueError("J_keep contains non-finite values")

    if J_NL is None:
        N_arr = np.zeros((0, p_tot), dtype=float)
    else:
        N_arr = np.asarray(J_NL, dtype=float)
        if N_arr.size == 0:
            N_arr = np.zeros((0, p_tot), dtype=float)
        elif N_arr.ndim == 1:
            if N_arr.shape[0] != p_tot:
                raise ValueError(f"1D J_NL length {N_arr.shape[0]} != p_tot={p_tot}")
            N_arr = N_arr.reshape(1, p_tot)
        elif N_arr.ndim != 2 or N_arr.shape[1] != p_tot:
            raise ValueError(f"J_NL must have {p_tot} columns, got shape {N_arr.shape}")
    if not np.all(np.isfinite(N_arr)):
        raise ValueError("J_NL contains non-finite values")

    return g_arr, A_arr, N_arr


def _extract_subset_system(
    g_arr: np.ndarray,
    A_arr: np.ndarray,
    N_arr: np.ndarray,
    parsed_groups: List[np.ndarray],
    candidate_subset: Iterable[int],
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Restrict (g_target, J_keep, J_NL) to E_S and compute orthonormal basis Q_S of V_S."""
    G_grp = len(parsed_groups)
    subset_ids = sorted({int(j) for j in candidate_subset})
    for j in subset_ids:
        if j < 0 or j >= G_grp:
            raise ValueError(f"Group index {j} out of bounds [0, {G_grp - 1}]")

    if len(subset_ids) == 0:
        idx_S = np.zeros(0, dtype=int)
    else:
        idx_S = np.concatenate([parsed_groups[j] for j in subset_ids])

    d_S = int(idx_S.size)
    g_S = g_arr[idx_S]
    A_S = A_arr[:, idx_S]
    N_S = N_arr[:, idx_S]

    if d_S == 0:
        Q_S = np.zeros((0, 0), dtype=float)
    elif N_S.shape[0] == 0:
        Q_S = np.eye(d_S, dtype=float)
    else:
        Q_S = orthonormal_nullspace_basis(N_S, d_S)
    return idx_S, g_S, A_S, N_S, Q_S


def _to_exact_fraction(val: float, max_denom: int = 10**6) -> Optional[Fraction]:
    """Convert float to exact small-denominator Fraction if round-trip error <= 1e-13."""
    f = float(val)
    if not np.isfinite(f):
        return None
    frac = Fraction(f).limit_denominator(max_denom)
    if abs(float(frac) - f) <= 1e-13 * max(1.0, abs(f)):
        return frac
    return None


def _rref_solve_fraction(
    A_mat: List[List[Fraction]],
    b_vec: List[Fraction],
) -> Optional[List[Fraction]]:
    """Solve A x = b over Q exactly via RREF (setting free variables to 0)."""
    m = len(A_mat)
    if m == 0:
        return []
    n = len(A_mat[0])
    if n == 0:
        if all(v == 0 for v in b_vec):
            return []
        return None

    aug = [row[:] + [b_vec[i]] for i, row in enumerate(A_mat)]
    pivot_cols: List[int] = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = -1
        for i in range(r, m):
            if aug[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            aug[r], aug[piv] = aug[piv], aug[r]
        piv_val = aug[r][c]
        aug[r] = [v / piv_val for v in aug[r]]
        for i in range(m):
            if i != r and aug[i][c] != 0:
                factor = aug[i][c]
                aug[i] = [aug[i][k] - factor * aug[r][k] for k in range(n + 1)]
        pivot_cols.append(c)
        r += 1

    # Check consistency for rows below r
    for i in range(r, m):
        if aug[i][n] != 0:
            return None

    sol = [Fraction(0)] * n
    for row_idx, col_idx in enumerate(pivot_cols):
        sol[col_idx] = aug[row_idx][n]
    return sol


def _try_exact_rational_farkas(
    g_S: np.ndarray,
    A_S: np.ndarray,
    N_S: np.ndarray,
    lam_init: np.ndarray,
) -> Optional[Tuple[np.ndarray, np.ndarray, float]]:
    """Attempt exact Q-rational Farkas verification: g_S + A_S^T lam + N_S^T nu = 0, lam >= 0."""
    d_S = int(g_S.shape[0])
    m_prot = int(A_S.shape[0])
    m_NL = int(N_S.shape[0])
    if d_S > 64 or m_prot + m_NL > 96:
        return None

    g_frac: List[Fraction] = []
    for v in g_S:
        fr = _to_exact_fraction(v)
        if fr is None:
            return None
        g_frac.append(fr)

    A_T_frac: List[List[Fraction]] = []
    for i in range(d_S):
        row_f: List[Fraction] = []
        for j in range(m_prot):
            fr = _to_exact_fraction(A_S[j, i])
            if fr is None:
                return None
            row_f.append(fr)
        A_T_frac.append(row_f)

    N_T_frac: List[List[Fraction]] = []
    for i in range(d_S):
        row_f = []
        for j in range(m_NL):
            fr = _to_exact_fraction(N_S[j, i])
            if fr is None:
                return None
            row_f.append(fr)
        N_T_frac.append(row_f)

    rhs = [-v for v in g_frac]
    active = [j for j in range(m_prot) if lam_init[j] > 1e-11]

    for _ in range(max(1, len(active) + 1)):
        k = len(active)
        mat: List[List[Fraction]] = []
        for i in range(d_S):
            row = [A_T_frac[i][j] for j in active] + N_T_frac[i]
            mat.append(row)
        sol = _rref_solve_fraction(mat, rhs)
        if sol is None:
            # If dropping columns made it inconsistent, cannot verify via this active set
            return None
        lam_part = sol[:k]
        nu_part = sol[k:]
        neg_indices = [idx for idx, val in enumerate(lam_part) if val < 0]
        if not neg_indices:
            lam_full = [Fraction(0)] * m_prot
            for pos, j in enumerate(active):
                lam_full[j] = lam_part[pos]
            # Exact rational residual check
            res_exact = [
                g_frac[i]
                + sum(A_T_frac[i][j] * lam_full[j] for j in range(m_prot))
                + sum(N_T_frac[i][j] * nu_part[j] for j in range(m_NL))
                for i in range(d_S)
            ]
            if all(v == 0 for v in res_exact):
                lam_out = np.array([float(v) for v in lam_full], dtype=float)
                nu_out = np.array([float(v) for v in nu_part], dtype=float)
                res_float = (
                    g_S
                    + (A_S.T @ lam_out if m_prot > 0 else 0.0)
                    + (N_S.T @ nu_out if m_NL > 0 else 0.0)
                )
                res_norm = float(np.linalg.norm(res_float))
                if res_norm <= 1e-14:
                    res_norm = 0.0
                return lam_out, nu_out, res_norm
            return None
        # Drop negative active columns and retry RREF
        active = [active[pos] for pos in range(k) if lam_part[pos] > 0]
    return None


def _solve_linear_farkas_lp(
    g_S: np.ndarray,
    A_S: np.ndarray,
    N_S: np.ndarray,
    Q_S: np.ndarray,
) -> Tuple[bool, np.ndarray, np.ndarray, float, bool]:
    """Solve Q_S^T g_S + (A_S Q_S)^T lam = 0, lam >= 0 via HiGHS LP + rational RREF."""
    d_S = int(g_S.shape[0])
    m_prot = int(A_S.shape[0])
    m_NL = int(N_S.shape[0])
    r_S = int(Q_S.shape[1])

    if d_S == 0 or r_S == 0:
        lam = np.zeros(m_prot, dtype=float)
        # Solve N_S^T nu = -g_S when V_S = {0}
        if d_S > 0 and m_NL > 0:
            nu, _, _, _ = np.linalg.lstsq(N_S.T, -g_S, rcond=None)
        else:
            nu = np.zeros(m_NL, dtype=float)
        rat = _try_exact_rational_farkas(g_S, A_S, N_S, lam)
        if rat is not None:
            lam, nu, res_norm = rat
            return True, lam, nu, res_norm, True
        res = g_S + (N_S.T @ nu if m_NL > 0 else 0.0)
        return True, lam, nu, float(np.linalg.norm(res)), False

    b0 = Q_S.T @ g_S  # (r_S,)
    if m_prot == 0:
        norm_b0 = float(np.linalg.norm(b0))
        lam = np.zeros(0, dtype=float)
        if m_NL > 0:
            nu, _, _, _ = np.linalg.lstsq(N_S.T, -g_S, rcond=None)
        else:
            nu = np.zeros(0, dtype=float)
        if norm_b0 <= 1e-11:
            rat = _try_exact_rational_farkas(g_S, A_S, N_S, lam)
            if rat is not None:
                lam, nu, res_norm = rat
                return True, lam, nu, res_norm, True
            res = g_S + (N_S.T @ nu if m_NL > 0 else 0.0)
            return True, lam, nu, float(np.linalg.norm(res)), False
        res = g_S + (N_S.T @ nu if m_NL > 0 else 0.0)
        return False, lam, nu, float(np.linalg.norm(res)), False

    M_eq = (A_S @ Q_S).T  # (r_S, m_prot)
    c_obj = np.ones(m_prot, dtype=float)
    lp_res = optimize.linprog(
        c=c_obj,
        A_eq=M_eq,
        b_eq=-b0,
        bounds=[(0.0, None)] * m_prot,
        method="highs",
        options={"primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9},
    )

    if lp_res.success and lp_res.x is not None:
        lam_lp = np.maximum(0.0, np.asarray(lp_res.x, dtype=float))
        res_sub = b0 + M_eq @ lam_lp
        if float(np.linalg.norm(res_sub)) <= 1e-8 * max(1.0, float(np.linalg.norm(b0))):
            rat = _try_exact_rational_farkas(g_S, A_S, N_S, lam_lp)
            if rat is not None:
                lam_rat, nu_rat, res_rat = rat
                return True, lam_rat, nu_rat, res_rat, True
            if m_NL > 0:
                nu_ls, _, _, _ = np.linalg.lstsq(N_S.T, -(g_S + A_S.T @ lam_lp), rcond=None)
            else:
                nu_ls = np.zeros(0, dtype=float)
            full_res = g_S + A_S.T @ lam_lp + (N_S.T @ nu_ls if m_NL > 0 else 0.0)
            return True, lam_lp, nu_ls, float(np.linalg.norm(full_res)), False

    # Not linearly forbidden: compute closest non-negative dual certificate via NNLS
    lam_nnls, _ = optimize.nnls(M_eq, -b0)
    if m_NL > 0:
        nu_ls, _, _, _ = np.linalg.lstsq(N_S.T, -(g_S + A_S.T @ lam_nnls), rcond=None)
    else:
        nu_ls = np.zeros(0, dtype=float)
    full_res = g_S + A_S.T @ lam_nnls + (N_S.T @ nu_ls if m_NL > 0 else 0.0)
    return False, lam_nnls, nu_ls, float(np.linalg.norm(full_res)), False


def _minimize_curvature_dual(
    g_S: np.ndarray,
    A_S: np.ndarray,
    Q_S: np.ndarray,
    L_eff: float,
    tau_reg: float,
    lam_lin: Optional[np.ndarray] = None,
) -> Tuple[float, np.ndarray]:
    """Minimize convex perspective dual phi(lam) = ||Q_S^T(g_S+A_S^T lam)||^2 / (2 L_eff (1+1^T lam)) + tau_reg (1^T lam)."""
    m_prot = int(A_S.shape[0])
    r_S = int(Q_S.shape[1])

    if r_S == 0:
        return 0.0, np.zeros(m_prot, dtype=float)

    b0 = Q_S.T @ g_S
    if m_prot == 0:
        cap = float(np.dot(b0, b0) / (2.0 * L_eff))
        return cap, np.zeros(0, dtype=float)

    M = A_S @ Q_S  # (m_prot, r_S)

    def val_and_grad(lam: np.ndarray) -> Tuple[float, np.ndarray]:
        v = b0 + M.T @ lam
        v_norm2 = float(np.dot(v, v))
        s = 1.0 + float(np.sum(lam))
        denom = 2.0 * L_eff * s
        phi = v_norm2 / denom + tau_reg * float(np.sum(lam))
        grad = (M @ v) / (L_eff * s) - (v_norm2 / (2.0 * L_eff * s * s)) + tau_reg
        return float(phi), grad

    starts = [np.zeros(m_prot, dtype=float)]
    if lam_lin is not None and lam_lin.size == m_prot:
        starts.append(np.maximum(0.0, lam_lin.copy()))
        starts.append(0.5 * np.maximum(0.0, lam_lin.copy()))

    best_val = float("inf")
    best_lam = starts[0].copy()
    bounds = [(0.0, None)] * m_prot

    for x0 in starts:
        v0, _ = val_and_grad(x0)
        if v0 < best_val:
            best_val = v0
            best_lam = x0.copy()
        res = optimize.minimize(
            val_and_grad,
            x0,
            method="L-BFGS-B",
            jac=True,
            bounds=bounds,
            options={"ftol": 1e-15, "gtol": 1e-12, "maxiter": 2500, "maxcor": 20},
        )
        x_sol = np.maximum(0.0, np.asarray(res.x, dtype=float))
        val_sol, _ = val_and_grad(x_sol)
        if val_sol < best_val:
            best_val = val_sol
            best_lam = x_sol

    return float(max(0.0, best_val)), best_lam


def certify_farkas_forbidden_group(
    g_target: Any,
    J_keep: Any,
    groups: Sequence[Sequence[int]],
    candidate_subset: Iterable[int],
    J_NL: Any = None,
    L_eff: float = 0.0,
    tau_reg: float = 0.0,
    delta_req: float = 0.0,
) -> Dict[str, Any]:
    """Compute linearized Gordan/Farkas and curvature-budgeted exclusion certificates."""
    check_memory_budget()
    if L_eff < 0.0:
        raise ValueError(f"L_eff must be non-negative, got {L_eff}")
    if tau_reg < 0.0:
        raise ValueError(f"tau_reg must be non-negative, got {tau_reg}")
    if delta_req < 0.0:
        raise ValueError(f"delta_req must be non-negative, got {delta_req}")

    g_arr, A_arr, N_arr = _parse_matrices(g_target, J_keep, J_NL)
    parsed_groups = _validate_and_normalize_groups(groups, int(g_arr.shape[0]))
    _, g_S, A_S, N_S, Q_S = _extract_subset_system(
        g_arr, A_arr, N_arr, parsed_groups, candidate_subset
    )

    is_forbidden_linear, dual_lambda, dual_nu, dual_residual_norm, exact_rational_verified = (
        _solve_linear_farkas_lp(g_S, A_S, N_S, Q_S)
    )

    curvature_cap: Optional[float]
    if L_eff > 0.0:
        curvature_cap, lam_curv = _minimize_curvature_dual(
            g_S,
            A_S,
            Q_S,
            float(L_eff),
            float(tau_reg),
            lam_lin=dual_lambda if is_forbidden_linear else None,
        )
        # If linear Farkas was false, return curvature dual multiplier when delta_req > 0
        if not is_forbidden_linear and delta_req > 0.0:
            dual_lambda = lam_curv
        is_forbidden_curvature = bool(
            delta_req > 0.0 and curvature_cap < float(delta_req) - 1e-12
        )
    else:
        if is_forbidden_linear:
            curvature_cap = float(tau_reg) * float(np.sum(dual_lambda))
            is_forbidden_curvature = bool(
                delta_req > 0.0 and curvature_cap < float(delta_req) - 1e-12
            )
        else:
            curvature_cap = None
            is_forbidden_curvature = False

    return {
        "is_forbidden_linear": bool(is_forbidden_linear),
        "is_forbidden_curvature": bool(is_forbidden_curvature),
        "dual_lambda": dual_lambda,
        "dual_nu": dual_nu,
        "dual_residual_norm": float(dual_residual_norm),
        "exact_rational_verified": bool(exact_rational_verified),
        "curvature_cap": curvature_cap,
        "evidence_tier": EvidenceTier.PROVED_EXACT.value,
    }


def _solve_ball_lp_socp_max(
    b0: np.ndarray,
    M: np.ndarray,
    tau_eff: float,
    R_ball: float,
    c_offset: float = 0.0,
) -> Tuple[Optional[float], np.ndarray]:
    """Solve max_{z in R^{r_S}} { b0^T z + c_offset : M z >= -tau_eff 1, ||z||_2 <= R_ball }."""
    r_S = int(b0.shape[0])
    m_prot = int(M.shape[0])
    if R_ball < 0.0:
        raise ValueError(f"R_ball must be non-negative, got {R_ball}")
    if tau_eff < -1e-12:
        return None, np.zeros(m_prot, dtype=float)
    tau_eff_pos = max(0.0, float(tau_eff))

    if r_S == 0 or R_ball == 0.0:
        return float(c_offset), np.zeros(m_prot, dtype=float)

    if m_prot == 0:
        return float(R_ball * np.linalg.norm(b0) + c_offset), np.zeros(0, dtype=float)

    # Initial feasible point z = 0
    z0 = np.zeros(r_S, dtype=float)
    b0_norm = float(np.linalg.norm(b0))
    if b0_norm > 0.0:
        # Largest step along b0 within ball and linear constraints
        t_max = R_ball / b0_norm
        dir_b = M @ b0
        for i in range(m_prot):
            if dir_b[i] < -1e-14:
                t_max = min(t_max, -tau_eff_pos / dir_b[i])
        if t_max > 0.0:
            z0 = max(0.0, t_max * 0.99) * b0

    def obj_fn(z: np.ndarray) -> Tuple[float, np.ndarray]:
        return float(-np.dot(b0, z)), -b0

    constraints: List[Dict[str, Any]] = [
        {
            "type": "ineq",
            "fun": lambda z: R_ball * R_ball - float(np.dot(z, z)),
            "jac": lambda z: -2.0 * z,
        },
        {
            "type": "ineq",
            "fun": lambda z: M @ z + tau_eff_pos,
            "jac": lambda z: M,
        },
    ]

    res = optimize.minimize(
        obj_fn,
        z0,
        method="SLSQP",
        jac=True,
        constraints=constraints,
        options={"ftol": 1e-14, "maxiter": 1000},
    )
    z_sol = np.asarray(res.x, dtype=float)
    norm_z = float(np.linalg.norm(z_sol))
    if norm_z > R_ball:
        z_sol = z_sol * (R_ball / norm_z)
    # Check feasibility; pull back slightly toward 0 if linear constraints slightly violated
    if m_prot > 0:
        margins = M @ z_sol + tau_eff_pos
        min_m = float(np.min(margins))
        if min_m < -1e-10:
            # Find alpha in [0, 1] such that alpha * (M z_sol) >= -tau_eff_pos
            vals = M @ z_sol
            alpha = 1.0
            for v in vals:
                if v < -tau_eff_pos:
                    alpha = min(alpha, tau_eff_pos / (-v))
            z_sol = max(0.0, alpha * (1.0 - 1e-12)) * z_sol
    primal_val = float(np.dot(b0, z_sol) + c_offset)

    # Certified dual minimization: min_{lam >= 0} { c_offset + R_ball * ||b0 + M^T lam||_2 + tau_eff * 1^T lam }
    eps_smooth = 1e-16

    def dual_fn(lam: np.ndarray) -> Tuple[float, np.ndarray]:
        v = b0 + M.T @ lam
        nv = float(np.sqrt(np.dot(v, v) + eps_smooth))
        val = c_offset + R_ball * nv + tau_eff_pos * float(np.sum(lam))
        grad = R_ball * ((M @ v) / nv) + tau_eff_pos
        return float(val), grad

    dual_res = optimize.minimize(
        dual_fn,
        np.zeros(m_prot, dtype=float),
        method="L-BFGS-B",
        jac=True,
        bounds=[(0.0, None)] * m_prot,
        options={"ftol": 1e-15, "gtol": 1e-12, "maxiter": 1500},
    )
    lam_opt = np.maximum(0.0, np.asarray(dual_res.x, dtype=float))
    # Exact unsmoothed dual upper bound
    dual_val = float(c_offset + R_ball * np.linalg.norm(b0 + M.T @ lam_opt) + tau_eff_pos * np.sum(lam_opt))
    # Use the tight certified dual bound if close to primal, else primal/dual reconcile
    best_bound = min(dual_val, max(primal_val, dual_val)) if primal_val <= dual_val + 1e-7 else primal_val
    return float(best_bound), lam_opt


def compute_subset_impossibility_bound(
    g_target: Any,
    J_keep: Any,
    groups: Sequence[Sequence[int]],
    candidate_subset: Iterable[int],
    L_eff: float,
    tau_reg: float,
    delta_req: float,
    J_NL: Any = None,
    R_ball: Optional[float] = None,
) -> Dict[str, Any]:
    """Compute sharp Delta_max_sound(S), optional delta_max_opt, and necessity certificate."""
    check_memory_budget()
    if L_eff < 0.0:
        raise ValueError(f"L_eff must be non-negative, got {L_eff}")
    if tau_reg < 0.0:
        raise ValueError(f"tau_reg must be non-negative, got {tau_reg}")
    if delta_req < 0.0:
        raise ValueError(f"delta_req must be non-negative, got {delta_req}")
    if R_ball is not None and R_ball < 0.0:
        raise ValueError(f"R_ball must be non-negative, got {R_ball}")

    g_arr, A_arr, N_arr = _parse_matrices(g_target, J_keep, J_NL)
    parsed_groups = _validate_and_normalize_groups(groups, int(g_arr.shape[0]))
    _, g_S, A_S, N_S, Q_S = _extract_subset_system(
        g_arr, A_arr, N_arr, parsed_groups, candidate_subset
    )

    m_prot = int(A_S.shape[0])
    r_S = int(Q_S.shape[1])
    b0 = Q_S.T @ g_S if r_S > 0 else np.zeros(0, dtype=float)
    M = A_S @ Q_S if (r_S > 0 and m_prot > 0) else np.zeros((m_prot, r_S), dtype=float)

    delta_max_sound: Optional[float]
    dual_lambda_opt: np.ndarray

    if L_eff > 0.0:
        is_forb_lin, lam_lin, _, _, _ = _solve_linear_farkas_lp(g_S, A_S, N_S, Q_S)
        delta_max_sound, dual_lambda_opt = _minimize_curvature_dual(
            g_S,
            A_S,
            Q_S,
            float(L_eff),
            float(tau_reg),
            lam_lin=lam_lin if is_forb_lin else None,
        )
    else:
        if R_ball is not None:
            delta_max_sound, dual_lambda_opt = _solve_ball_lp_socp_max(
                b0, M, float(tau_reg), float(R_ball), c_offset=0.0
            )
        else:
            is_forb_lin, lam_lin, _, _, _ = _solve_linear_farkas_lp(g_S, A_S, N_S, Q_S)
            if is_forb_lin:
                delta_max_sound = float(tau_reg) * float(np.sum(lam_lin))
                dual_lambda_opt = lam_lin
            else:
                delta_max_sound = None
                dual_lambda_opt = lam_lin

    delta_max_opt: Optional[float] = None
    if R_ball is not None:
        c_opt = 0.5 * float(L_eff) * (float(R_ball) ** 2)
        tau_opt = float(tau_reg) + c_opt
        delta_max_opt, _ = _solve_ball_lp_socp_max(
            b0, M, tau_opt, float(R_ball), c_offset=c_opt
        )

    if delta_max_sound is None:
        subset_impossible = False
        margin_shortfall = 0.0
    else:
        subset_impossible = bool(delta_max_sound < float(delta_req) - 1e-12)
        margin_shortfall = max(0.0, float(delta_req) - float(delta_max_sound))

    return {
        "delta_max_sound": delta_max_sound,
        "delta_max_opt": delta_max_opt,
        "dual_lambda_opt": dual_lambda_opt,
        "subset_impossible": bool(subset_impossible),
        "necessity_certified": bool(subset_impossible),
        "margin_shortfall": float(margin_shortfall),
        "evidence_tier": EvidenceTier.PROVED_EXACT.value,
    }


def evaluate_cri_certificate(
    g_target: Any,
    J_keep: Any,
    groups: Sequence[Sequence[int]],
    delta_theta: Any,
    support: Iterable[int],
    L_eff: float,
    tau_reg: float,
    weights: Optional[Sequence[float]] = None,
    J_NL: Any = None,
    act_tol: float = 1e-6,
) -> Dict[str, Any]:
    """Compute optimal KKT/CRI dual certificate ratio on a candidate feasible point & support."""
    g_arr, A_arr, N_arr = _parse_matrices(g_target, J_keep, J_NL)
    p_tot = int(g_arr.shape[0])
    parsed_groups = _validate_and_normalize_groups(groups, p_tot)
    G_grp = len(parsed_groups)

    if weights is None:
        w_arr = np.ones(G_grp, dtype=float)
    else:
        w_arr = np.asarray(weights, dtype=float).reshape(-1)
        if w_arr.shape[0] != G_grp:
            raise ValueError(f"weights length {w_arr.shape[0]} != G_grp={G_grp}")
        if np.any(w_arr <= 0.0):
            raise ValueError("All group weights must be strictly positive")

    dtheta = np.asarray(delta_theta, dtype=float).reshape(p_tot)
    sup_list = sorted({int(j) for j in support})
    off_list = [j for j in range(G_grp) if j not in set(sup_list)]

    if len(sup_list) == 0:
        return {
            "kkt_aligned": True,
            "alignment_residual": 0.0,
            "alpha_star": 1.0,
            "lambda_star": np.zeros(A_arr.shape[0], dtype=float),
            "nu_star": np.zeros(N_arr.shape[0], dtype=float),
            "cri_ratio": 0.0,
            "cri_satisfied": True,
        }

    norm2 = float(np.dot(dtheta, dtheta))
    g_tilde = g_arr - float(L_eff) * dtheta

    m_prot = int(A_arr.shape[0])
    m_NL = int(N_arr.shape[0])
    if m_prot > 0:
        keep_margins = (A_arr @ dtheta) - 0.5 * float(L_eff) * norm2 + float(tau_reg)
        J_keep_tilde = A_arr - float(L_eff) * dtheta[None, :]
        active_prot = [i for i in range(m_prot) if keep_margins[i] <= act_tol]
    else:
        J_keep_tilde = np.zeros((0, p_tot), dtype=float)
        active_prot = []

    # Build on-support unit subgradient vector s_on and linear alignment system E_on x = s_on
    on_idx = np.concatenate([parsed_groups[j] for j in sup_list])
    s_on_parts = []
    for j in sup_list:
        gj = dtheta[parsed_groups[j]]
        nj = float(np.linalg.norm(gj))
        if nj <= 1e-12:
            raise ValueError(f"Support group {j} has near-zero norm {nj:.3e}")
        s_on_parts.append(w_arr[j] * (gj / nj))
    s_on = np.concatenate(s_on_parts)

    # Multiplier vector x = [alpha, lam_active..., nu...]
    n_act = len(active_prot)
    n_vars = 1 + n_act + m_NL
    cols = [g_tilde[on_idx]]
    for i in active_prot:
        cols.append(J_keep_tilde[i, on_idx])
    for i in range(m_NL):
        cols.append(N_arr[i, on_idx])
    E_on = np.column_stack(cols)  # (len(on_idx), n_vars)

    # Full-space dual map M_full x = q^*
    full_cols = [g_tilde]
    for i in active_prot:
        full_cols.append(J_keep_tilde[i, :])
    for i in range(m_NL):
        full_cols.append(N_arr[i, :])
    M_full = np.column_stack(full_cols)  # (p_tot, n_vars)

    # Stage A: check KKT alignment feasibility (minimize ||E_on x - s_on||^2 s.t. alpha >= 0, lam >= 0)
    bounds_x: List[Tuple[Optional[float], Optional[float]]] = (
        [(1e-10, None)] + [(0.0, None)] * n_act + [(None, None)] * m_NL
    )
    x_ls, _, _, _ = np.linalg.lstsq(E_on, s_on, rcond=None)
    x_init = x_ls.copy()
    x_init[0] = max(1e-6, float(x_init[0]))
    if n_act > 0:
        x_init[1 : 1 + n_act] = np.maximum(0.0, x_init[1 : 1 + n_act])

    def align_obj(x: np.ndarray) -> Tuple[float, np.ndarray]:
        r = E_on @ x - s_on
        return 0.5 * float(np.dot(r, r)), E_on.T @ r

    res_align = optimize.minimize(
        align_obj,
        x_init,
        method="L-BFGS-B",
        jac=True,
        bounds=bounds_x,
        options={"ftol": 1e-15, "gtol": 1e-13, "maxiter": 2000},
    )
    x_feas = np.asarray(res_align.x, dtype=float)
    align_res_norm = float(np.linalg.norm(E_on @ x_feas - s_on))
    kkt_aligned = bool(align_res_norm <= 1e-5 * max(1.0, float(np.linalg.norm(s_on))))

    if len(off_list) == 0:
        lam_full = np.zeros(m_prot, dtype=float)
        for pos, i in enumerate(active_prot):
            lam_full[i] = max(0.0, float(x_feas[1 + pos]))
        nu_star = x_feas[1 + n_act :] if m_NL > 0 else np.zeros(0, dtype=float)
        return {
            "kkt_aligned": kkt_aligned,
            "alignment_residual": align_res_norm,
            "alpha_star": float(x_feas[0]),
            "lambda_star": lam_full,
            "nu_star": nu_star,
            "cri_ratio": 0.0,
            "cri_satisfied": bool(kkt_aligned and x_feas[0] > 1e-9),
        }

    # Stage B: minimize max_{j in off_list} ||q_j(x)||_2 / w_j over x = x_feas + Z_null @ xi
    # Eliminating E_on x = s_on via its orthonormal nullspace Z_null avoids rank-deficient eq Jacobians.
    if kkt_aligned:
        Z_null = orthonormal_nullspace_basis(E_on, n_vars)
        r_null = int(Z_null.shape[1])
        if r_null > 0:
            q_init = M_full @ x_feas
            t_init = max(
                float(np.linalg.norm(q_init[parsed_groups[j]]) / w_arr[j]) for j in off_list
            )
            y0 = np.concatenate([np.zeros(r_null, dtype=float), [t_init + 1e-4]])
            eps_s = 1e-18
            M_null = M_full @ Z_null  # (p_tot, r_null)

            def obj_min_t(y: np.ndarray) -> Tuple[float, np.ndarray]:
                grad = np.zeros(r_null + 1, dtype=float)
                grad[-1] = 1.0
                return float(y[-1]), grad

            cons: List[Dict[str, Any]] = []
            # Linear non-negativity on alpha >= 1e-10 and lam_active >= 0
            n_nonneg = 1 + n_act
            Z_nonneg = Z_null[:n_nonneg, :]
            lb_nonneg = np.array([1e-10] + [0.0] * n_act, dtype=float)
            x_nonneg0 = x_feas[:n_nonneg]
            cons.append(
                {
                    "type": "ineq",
                    "fun": lambda y, Z=Z_nonneg, x0=x_nonneg0, lb=lb_nonneg: (
                        x0 + Z @ y[:r_null] - lb
                    ),
                    "jac": lambda y, Z=Z_nonneg: np.hstack([Z, np.zeros((Z.shape[0], 1))]),
                }
            )
            for j in off_list:
                idx_j = parsed_groups[j]
                q0_j = q_init[idx_j]
                Mn_j = M_null[idx_j, :]
                wj = float(w_arr[j])

                def c_fun(
                    y: np.ndarray,
                    q0: np.ndarray = q0_j,
                    Mn: np.ndarray = Mn_j,
                    w: float = wj,
                ) -> float:
                    qj = q0 + Mn @ y[:r_null]
                    return float(y[-1] - np.sqrt(np.dot(qj, qj) + eps_s) / w)

                def c_jac(
                    y: np.ndarray,
                    q0: np.ndarray = q0_j,
                    Mn: np.ndarray = Mn_j,
                    w: float = wj,
                ) -> np.ndarray:
                    qj = q0 + Mn @ y[:r_null]
                    nq = float(np.sqrt(np.dot(qj, qj) + eps_s))
                    g_xi = -(Mn.T @ qj) / (w * nq)
                    return np.concatenate([g_xi, [1.0]])

                cons.append({"type": "ineq", "fun": c_fun, "jac": c_jac})

            bounds_y = [(None, None)] * r_null + [(0.0, None)]
            res_cri = optimize.minimize(
                obj_min_t,
                y0,
                method="SLSQP",
                jac=True,
                bounds=bounds_y,
                constraints=cons,
                options={"ftol": 1e-14, "maxiter": 1000},
            )
            xi_opt = np.asarray(res_cri.x[:r_null], dtype=float)
            x_opt = x_feas + Z_null @ xi_opt
            if (
                float(np.linalg.norm(E_on @ x_opt - s_on))
                <= 1e-5 * max(1.0, float(np.linalg.norm(s_on)))
                and x_opt[0] >= 1e-11
                and (n_act == 0 or float(np.min(x_opt[1 : 1 + n_act])) >= -1e-9)
            ):
                x_best = x_opt
            else:
                x_best = x_feas
        else:
            x_best = x_feas
    else:
        x_best = x_feas

    x_best[0] = max(0.0, float(x_best[0]))
    if n_act > 0:
        x_best[1 : 1 + n_act] = np.maximum(0.0, x_best[1 : 1 + n_act])

    q_best = M_full @ x_best
    cri_ratio = max(float(np.linalg.norm(q_best[parsed_groups[j]]) / w_arr[j]) for j in off_list)
    align_res_best = float(np.linalg.norm(E_on @ x_best - s_on))
    kkt_aligned_best = bool(align_res_best <= 1e-5 * max(1.0, float(np.linalg.norm(s_on))))

    lam_full = np.zeros(m_prot, dtype=float)
    for pos, i in enumerate(active_prot):
        lam_full[i] = max(0.0, float(x_best[1 + pos]))
    nu_star = x_best[1 + n_act :] if m_NL > 0 else np.zeros(0, dtype=float)

    # Check Theorem 6C on-support uniqueness when L_eff == 0
    on_support_unique = True
    if float(L_eff) == 0.0 and len(sup_list) >= 2:
        # Check if non-zero c in R^{|S^*|} exists with h = sum c_j dtheta_j in N_NL,
        # g_target^T h == 0, sum w_j c_j ||dtheta_j|| == 0, J_act h >= 0.
        k_sup = len(sup_list)
        B_cols = []
        cost_row = []
        for j in sup_list:
            gj = np.zeros(p_tot, dtype=float)
            gj[parsed_groups[j]] = dtheta[parsed_groups[j]]
            B_cols.append(gj)
            cost_row.append(float(w_arr[j] * np.linalg.norm(gj)))
        B_mat = np.column_stack(B_cols)  # (p_tot, k_sup)
        eq_rows = [g_arr @ B_mat, np.asarray(cost_row, dtype=float)]
        if m_NL > 0:
            eq_rows.append(N_arr @ B_mat)
        M_eq_ray = np.vstack(eq_rows)
        # Orthonormal basis for ker(M_eq_ray)
        Z_ray = orthonormal_nullspace_basis(M_eq_ray, k_sup)
        if Z_ray.shape[1] > 0:
            if len(active_prot) == 0:
                on_support_unique = False
            else:
                J_act_B = J_keep_tilde[active_prot, :] @ B_mat @ Z_ray
                r_ray = int(Z_ray.shape[1])
                for k_idx in range(r_ray):
                    for sgn in (1.0, -1.0):
                        a_eq_k = np.zeros((1, r_ray), dtype=float)
                        a_eq_k[0, k_idx] = 1.0
                        res_ray = optimize.linprog(
                            c=np.zeros(r_ray, dtype=float),
                            A_ub=-J_act_B,
                            b_ub=np.zeros(len(active_prot), dtype=float),
                            A_eq=a_eq_k,
                            b_eq=np.array([sgn]),
                            bounds=[(-10.0, 10.0)] * r_ray,
                            method="highs",
                        )
                        if res_ray.success:
                            on_support_unique = False
                            break
                    if not on_support_unique:
                        break

    cri_satisfied = bool(
        kkt_aligned_best
        and float(x_best[0]) > 1e-9
        and cri_ratio < 1.0 - 1e-7
        and on_support_unique
    )

    return {
        "kkt_aligned": kkt_aligned_best,
        "alignment_residual": align_res_best,
        "alpha_star": float(x_best[0]),
        "lambda_star": lam_full,
        "nu_star": nu_star,
        "cri_ratio": float(cri_ratio),
        "cri_satisfied": cri_satisfied,
    }


def _find_feasible_nullspace_seed(
    g_NL: np.ndarray,
    A_NL: np.ndarray,
    L_eff: float,
    tau_reg: float,
    delta_req: float,
) -> Tuple[bool, np.ndarray]:
    """Find a feasible initial point z in R^{r_NL} (minimal L2 norm if feasible)."""
    r_NL = int(g_NL.shape[0])
    m_prot = int(A_NL.shape[0])
    if r_NL == 0:
        feasible = (float(delta_req) <= 1e-12) and (float(tau_reg) >= -1e-12)
        return feasible, np.zeros(0, dtype=float)

    if L_eff == 0.0:
        # Pure LP feasibility + min L1 / min L2 warm start
        A_ub_rows = [-g_NL[None, :]]
        b_ub_vals = [-float(delta_req)]
        if m_prot > 0:
            A_ub_rows.append(-A_NL)
            b_ub_vals.append(np.full(m_prot, float(tau_reg)))
        A_ub = np.vstack(A_ub_rows)
        b_ub = np.concatenate([np.atleast_1d(v) for v in b_ub_vals])
        # Maximize slack s <= 1 via linprog on [z, s]
        A_slack = np.hstack([A_ub, np.ones((A_ub.shape[0], 1))])
        c_lp = np.zeros(r_NL + 1, dtype=float)
        c_lp[-1] = -1.0
        bounds_lp = [(None, None)] * r_NL + [(None, 1.0)]
        res_lp = optimize.linprog(c=c_lp, A_ub=A_slack, b_ub=b_ub, bounds=bounds_lp, method="highs")
        if not res_lp.success or res_lp.x is None or res_lp.x[-1] < -1e-10:
            return False, np.zeros(r_NL, dtype=float)
        z_lp = np.asarray(res_lp.x[:r_NL], dtype=float)
        # Find minimum L2 norm feasible point for clean initialization
        cons_lin: List[Dict[str, Any]] = [
            {
                "type": "ineq",
                "fun": lambda z: float(np.dot(g_NL, z)) - float(delta_req),
                "jac": lambda z: g_NL,
            }
        ]
        if m_prot > 0:
            cons_lin.append(
                {
                    "type": "ineq",
                    "fun": lambda z: A_NL @ z + float(tau_reg),
                    "jac": lambda z: A_NL,
                }
            )
        res_l2 = optimize.minimize(
            lambda z: (0.5 * float(np.dot(z, z)), z),
            z_lp,
            method="SLSQP",
            jac=True,
            constraints=cons_lin,
            options={"ftol": 1e-13, "maxiter": 800},
        )
        z_best = np.asarray(res_l2.x, dtype=float)
        if np.dot(g_NL, z_best) >= delta_req - 1e-9 and (
            m_prot == 0 or np.min(A_NL @ z_best + tau_reg) >= -1e-9
        ):
            return True, z_best
        return True, z_lp

    # L_eff > 0: First maximize minimum constraint margin t over (z, t)
    y0 = np.zeros(r_NL + 1, dtype=float)
    y0[-1] = min(-float(delta_req), float(tau_reg))

    def max_margin_obj(y: np.ndarray) -> Tuple[float, np.ndarray]:
        grad = np.zeros(r_NL + 1, dtype=float)
        grad[-1] = -1.0
        return float(-y[-1]), grad

    cons_slack: List[Dict[str, Any]] = [
        {
            "type": "ineq",
            "fun": lambda y: float(np.dot(g_NL, y[:r_NL]))
            - 0.5 * float(L_eff) * float(np.dot(y[:r_NL], y[:r_NL]))
            - float(delta_req)
            - float(y[-1]),
            "jac": lambda y: np.concatenate([g_NL - float(L_eff) * y[:r_NL], [-1.0]]),
        }
    ]
    if m_prot > 0:
        cons_slack.append(
            {
                "type": "ineq",
                "fun": lambda y: (A_NL @ y[:r_NL])
                - 0.5 * float(L_eff) * float(np.dot(y[:r_NL], y[:r_NL]))
                + float(tau_reg)
                - float(y[-1]),
                "jac": lambda y: np.hstack(
                    [A_NL - float(L_eff) * y[:r_NL][None, :], -np.ones((m_prot, 1))]
                ),
            }
        )

    res_slack = optimize.minimize(
        max_margin_obj,
        y0,
        method="SLSQP",
        jac=True,
        constraints=cons_slack,
        options={"ftol": 1e-13, "maxiter": 1000},
    )
    z_cand = np.asarray(res_slack.x[:r_NL], dtype=float)
    min_marg = float(np.dot(g_NL, z_cand) - 0.5 * L_eff * np.dot(z_cand, z_cand) - delta_req)
    if m_prot > 0:
        min_marg = min(
            min_marg,
            float(np.min((A_NL @ z_cand) - 0.5 * L_eff * np.dot(z_cand, z_cand) + tau_reg)),
        )
    if min_marg < -1e-9:
        return False, np.zeros(r_NL, dtype=float)

    # Also compute minimum L2-norm feasible point as warm start
    cons_l2: List[Dict[str, Any]] = [
        {
            "type": "ineq",
            "fun": lambda z: float(np.dot(g_NL, z))
            - 0.5 * float(L_eff) * float(np.dot(z, z))
            - float(delta_req),
            "jac": lambda z: g_NL - float(L_eff) * z,
        }
    ]
    if m_prot > 0:
        cons_l2.append(
            {
                "type": "ineq",
                "fun": lambda z: (A_NL @ z)
                - 0.5 * float(L_eff) * float(np.dot(z, z))
                + float(tau_reg),
                "jac": lambda z: A_NL - float(L_eff) * z[None, :],
            }
        )
    res_l2 = optimize.minimize(
        lambda z: (0.5 * float(np.dot(z, z)), z),
        z_cand,
        method="SLSQP",
        jac=True,
        constraints=cons_l2,
        options={"ftol": 1e-13, "maxiter": 800},
    )
    z_l2 = np.asarray(res_l2.x, dtype=float)
    m_l2 = float(np.dot(g_NL, z_l2) - 0.5 * L_eff * np.dot(z_l2, z_l2) - delta_req)
    if m_prot > 0:
        m_l2 = min(m_l2, float(np.min((A_NL @ z_l2) - 0.5 * L_eff * np.dot(z_l2, z_l2) + tau_reg)))
    if m_l2 >= -1e-9:
        return True, z_l2
    return True, z_cand


def _solve_smooth_group_socp_in_basis(
    g_target: np.ndarray,
    J_keep: np.ndarray,
    Q_sub: np.ndarray,
    idx_sub: np.ndarray,
    local_groups: List[Tuple[int, np.ndarray]],
    weights: np.ndarray,
    L_eff: float,
    tau_reg: float,
    delta_req: float,
    z_init: np.ndarray,
    eps_schedule: Sequence[float],
) -> Tuple[bool, np.ndarray, np.ndarray]:
    """Run pseudo-Huber homotopy on z in R^{r_sub} mapping to dtheta[idx_sub] = Q_sub z."""
    r_sub = int(Q_sub.shape[1])
    m_prot = int(J_keep.shape[0])
    d_sub = int(idx_sub.size)
    if r_sub == 0:
        ok = (float(delta_req) <= 1e-12) and (float(tau_reg) >= -1e-12)
        return ok, np.zeros(0, dtype=float), np.zeros(d_sub, dtype=float)

    g_sub = Q_sub.T @ g_target[idx_sub]
    A_sub = J_keep[:, idx_sub] @ Q_sub if m_prot > 0 else np.zeros((0, r_sub), dtype=float)

    cons: List[Dict[str, Any]] = [
        {
            "type": "ineq",
            "fun": lambda z: float(np.dot(g_sub, z))
            - 0.5 * float(L_eff) * float(np.dot(z, z))
            - float(delta_req),
            "jac": lambda z: g_sub - float(L_eff) * z,
        }
    ]
    if m_prot > 0:
        cons.append(
            {
                "type": "ineq",
                "fun": lambda z: (A_sub @ z)
                - 0.5 * float(L_eff) * float(np.dot(z, z))
                + float(tau_reg),
                "jac": lambda z: A_sub - float(L_eff) * z[None, :],
            }
        )

    def make_obj(eps: float):
        eps2 = eps * eps

        def obj(z: np.ndarray) -> Tuple[float, np.ndarray]:
            x = Q_sub @ z
            val = 0.0
            grad_x = np.zeros(d_sub, dtype=float)
            for g_id, loc_idx in local_groups:
                xg = x[loc_idx]
                s = float(np.sqrt(np.dot(xg, xg) + eps2))
                wj = float(weights[g_id])
                val += wj * (s - eps)
                grad_x[loc_idx] = wj * (xg / s)
            return float(val), Q_sub.T @ grad_x

        return obj

    z_curr = z_init.copy()
    for eps in eps_schedule:
        res = optimize.minimize(
            make_obj(float(eps)),
            z_curr,
            method="SLSQP",
            jac=True,
            constraints=cons,
            options={"ftol": 1e-14, "maxiter": 1500},
        )
        z_cand = np.asarray(res.x, dtype=float)
        # Accept candidate if feasible within tolerance
        tg = float(np.dot(g_sub, z_cand) - 0.5 * L_eff * np.dot(z_cand, z_cand))
        km = (
            float(np.min((A_sub @ z_cand) - 0.5 * L_eff * np.dot(z_cand, z_cand) + tau_reg))
            if m_prot > 0
            else 0.0
        )
        if tg >= delta_req - 1e-8 and km >= -1e-8:
            z_curr = z_cand

    # Final trust-constr polishing for exactness if needed
    def exact_feas(z: np.ndarray) -> bool:
        tg = float(np.dot(g_sub, z) - 0.5 * L_eff * np.dot(z, z))
        km = (
            float(np.min((A_sub @ z) - 0.5 * L_eff * np.dot(z, z) + tau_reg))
            if m_prot > 0
            else 0.0
        )
        return tg >= delta_req - 1e-8 and km >= -1e-8

    if not exact_feas(z_curr):
        # Try NonlinearConstraint with trust-constr
        nl_cons: List[optimize.NonlinearConstraint] = [
            optimize.NonlinearConstraint(
                lambda z: float(np.dot(g_sub, z)) - 0.5 * float(L_eff) * float(np.dot(z, z)),
                lb=float(delta_req),
                ub=np.inf,
                jac=lambda z: (g_sub - float(L_eff) * z).reshape(1, -1),
            )
        ]
        if m_prot > 0:
            nl_cons.append(
                optimize.NonlinearConstraint(
                    lambda z: (A_sub @ z) - 0.5 * float(L_eff) * float(np.dot(z, z)),
                    lb=np.full(m_prot, -float(tau_reg)),
                    ub=np.full(m_prot, np.inf),
                    jac=lambda z: A_sub - float(L_eff) * z[None, :],
                )
            )
        res_tc = optimize.minimize(
            make_obj(float(eps_schedule[-1])),
            z_init,
            method="trust-constr",
            jac=True,
            constraints=nl_cons,
            options={"gtol": 1e-11, "xtol": 1e-12, "maxiter": 1000},
        )
        z_tc = np.asarray(res_tc.x, dtype=float)
        if exact_feas(z_tc):
            z_curr = z_tc

    return exact_feas(z_curr), z_curr, Q_sub @ z_curr


def solve_group_sparse_safe_socp(
    g_target: Any,
    J_keep: Any,
    groups: Sequence[Sequence[int]],
    L_eff: float,
    tau_reg: float,
    delta_req: float,
    weights: Optional[Sequence[float]] = None,
    J_NL: Any = None,
) -> Dict[str, Any]:
    """Solve convex Sound Group-Sparse Cone-Projection SOCP and verify CRI certificate."""
    check_memory_budget()
    if L_eff < 0.0:
        raise ValueError(f"L_eff must be non-negative, got {L_eff}")
    if tau_reg < 0.0:
        raise ValueError(f"tau_reg must be non-negative, got {tau_reg}")
    if delta_req < 0.0:
        raise ValueError(f"delta_req must be non-negative, got {delta_req}")

    g_arr, A_arr, N_arr = _parse_matrices(g_target, J_keep, J_NL)
    p_tot = int(g_arr.shape[0])
    m_prot = int(A_arr.shape[0])
    m_NL = int(N_arr.shape[0])
    parsed_groups = _validate_and_normalize_groups(groups, p_tot)
    G_grp = len(parsed_groups)

    if weights is None:
        w_arr = np.ones(G_grp, dtype=float)
    else:
        w_arr = np.asarray(weights, dtype=float).reshape(-1)
        if w_arr.shape[0] != G_grp:
            raise ValueError(f"weights length {w_arr.shape[0]} != G_grp={G_grp}")
        if np.any(w_arr <= 0.0):
            raise ValueError("All group weights must be strictly positive")

    # Full-space nullspace basis Q_NL
    Q_NL = orthonormal_nullspace_basis(N_arr if m_NL > 0 else None, p_tot)
    r_NL = int(Q_NL.shape[1])

    # Check trivial zero solution
    if float(delta_req) <= 0.0 and float(tau_reg) >= 0.0:
        dtheta0 = np.zeros(p_tot, dtype=float)
        return {
            "feasible": True,
            "delta_theta": dtheta0,
            "group_norms": np.zeros(G_grp, dtype=float),
            "recovered_support": [],
            "weighted_group_norm": 0.0,
            "target_gain_achieved": 0.0,
            "min_keep_margin": float(tau_reg) if m_prot > 0 else None,
            "nl_drift_norm": 0.0,
            "cri_ratio": 0.0,
            "cri_satisfied": True,
            "evidence_tier": EvidenceTier.PROVED_EXACT.value,
        }

    g_NL = Q_NL.T @ g_arr if r_NL > 0 else np.zeros(0, dtype=float)
    A_NL = A_arr @ Q_NL if (r_NL > 0 and m_prot > 0) else np.zeros((m_prot, r_NL), dtype=float)

    feasible, z_seed = _find_feasible_nullspace_seed(
        g_NL, A_NL, float(L_eff), float(tau_reg), float(delta_req)
    )
    if not feasible:
        return {
            "feasible": False,
            "delta_theta": np.zeros(p_tot, dtype=float),
            "group_norms": np.zeros(G_grp, dtype=float),
            "recovered_support": [],
            "weighted_group_norm": float("nan") if False else 0.0,
            "target_gain_achieved": 0.0,
            "min_keep_margin": None,
            "nl_drift_norm": 0.0,
            "cri_ratio": None,
            "cri_satisfied": False,
            "evidence_tier": EvidenceTier.PROVED_EXACT.value,
        }

    all_idx = np.arange(p_tot, dtype=int)
    local_groups_all = [(j, parsed_groups[j]) for j in range(G_grp)]
    ok_s1, _, dtheta_s1 = _solve_smooth_group_socp_in_basis(
        g_arr,
        A_arr,
        Q_NL,
        all_idx,
        local_groups_all,
        w_arr,
        float(L_eff),
        float(tau_reg),
        float(delta_req),
        z_seed,
        eps_schedule=(1e-2, 1e-4, 1e-6, 1e-8, 1e-10, 1e-11),
    )

    def _eval_obj(dt: np.ndarray) -> float:
        return float(sum(w_arr[j] * np.linalg.norm(dt[parsed_groups[j]]) for j in range(G_grp)))

    dtheta_best = dtheta_s1.copy()
    obj_best = _eval_obj(dtheta_best) if ok_s1 else float("inf")

    # Stage 2: Active-support polishing to guarantee exact zeroing of inactive groups (< 1e-7)
    raw_norms = np.array([float(np.linalg.norm(dtheta_s1[parsed_groups[j]])) for j in range(G_grp)])
    max_norm = float(np.max(raw_norms)) if raw_norms.size > 0 else 0.0

    for rel_thresh in (1e-5, 1e-7):
        cand_sup = [j for j in range(G_grp) if raw_norms[j] > rel_thresh * max(1.0, max_norm)]
        if len(cand_sup) == 0 or len(cand_sup) == G_grp:
            continue
        idx_S, _, _, N_S, Q_S = _extract_subset_system(
            g_arr, A_arr, N_arr, parsed_groups, cand_sup
        )
        if Q_S.shape[1] == 0:
            continue
        # Map Stage 1 solution onto Q_S
        z_sub_init = Q_S.T @ dtheta_s1[idx_S]
        # Build local index mapping inside idx_S
        local_groups_sub: List[Tuple[int, np.ndarray]] = []
        offset = 0
        for j in cand_sup:
            sz = int(parsed_groups[j].size)
            local_groups_sub.append((j, np.arange(offset, offset + sz, dtype=int)))
            offset += sz
        g_sub = Q_S.T @ g_arr[idx_S]
        A_sub = A_arr[:, idx_S] @ Q_S if m_prot > 0 else np.zeros((0, Q_S.shape[1]), dtype=float)
        feas_sub, z_sub_seed = _find_feasible_nullspace_seed(
            g_sub, A_sub, float(L_eff), float(tau_reg), float(delta_req)
        )
        if not feas_sub:
            continue
        # Prefer projection of Stage 1 if feasible in subspace
        tg_proj = float(np.dot(g_sub, z_sub_init) - 0.5 * L_eff * np.dot(z_sub_init, z_sub_init))
        km_proj = (
            float(np.min((A_sub @ z_sub_init) - 0.5 * L_eff * np.dot(z_sub_init, z_sub_init) + tau_reg))
            if m_prot > 0
            else 0.0
        )
        if tg_proj >= delta_req - 1e-8 and km_proj >= -1e-8:
            z_sub_start = z_sub_init
        else:
            z_sub_start = z_sub_seed

        ok_sub, _, dtheta_sub_vec = _solve_smooth_group_socp_in_basis(
            g_arr,
            A_arr,
            Q_S,
            idx_S,
            local_groups_sub,
            w_arr,
            float(L_eff),
            float(tau_reg),
            float(delta_req),
            z_sub_start,
            eps_schedule=(1e-8, 1e-11, 1e-13),
        )
        if ok_sub:
            dtheta_cand = np.zeros(p_tot, dtype=float)
            dtheta_cand[idx_S] = dtheta_sub_vec
            # Verify full-space constraints
            norm2_c = float(np.dot(dtheta_cand, dtheta_cand))
            tg_c = float(np.dot(g_arr, dtheta_cand) - 0.5 * L_eff * norm2_c)
            km_c = (
                float(np.min((A_arr @ dtheta_cand) - 0.5 * L_eff * norm2_c + tau_reg))
                if m_prot > 0
                else 0.0
            )
            nl_c = float(np.linalg.norm(N_arr @ dtheta_cand)) if m_NL > 0 else 0.0
            if tg_c >= delta_req - 1e-8 and km_c >= -1e-8 and nl_c <= 1e-10:
                obj_c = _eval_obj(dtheta_cand)
                if obj_c <= obj_best + 1e-7:
                    dtheta_best = dtheta_cand
                    obj_best = obj_c
                    break

    # Clean strictly tiny numerical noise on inactive groups if safe
    group_norms = np.array([float(np.linalg.norm(dtheta_best[parsed_groups[j]])) for j in range(G_grp)])
    support_tol = 1e-7 * max(1.0, float(np.max(group_norms)) if group_norms.size > 0 else 1.0)
    recovered_support = [j for j in range(G_grp) if group_norms[j] > support_tol]
    if 0 < len(recovered_support) < G_grp:
        # Cleanly zero out sub-threshold entries and verify feasibility preserved
        dtheta_clean = dtheta_best.copy()
        for j in range(G_grp):
            if j not in recovered_support:
                dtheta_clean[parsed_groups[j]] = 0.0
        n2 = float(np.dot(dtheta_clean, dtheta_clean))
        tg = float(np.dot(g_arr, dtheta_clean) - 0.5 * L_eff * n2)
        km = float(np.min((A_arr @ dtheta_clean) - 0.5 * L_eff * n2 + tau_reg)) if m_prot > 0 else 0.0
        nl = float(np.linalg.norm(N_arr @ dtheta_clean)) if m_NL > 0 else 0.0
        if tg >= delta_req - 1e-8 and km >= -1e-8 and nl <= 1e-11:
            dtheta_best = dtheta_clean
            group_norms = np.array(
                [float(np.linalg.norm(dtheta_best[parsed_groups[j]])) for j in range(G_grp)]
            )

    norm2_final = float(np.dot(dtheta_best, dtheta_best))
    target_gain_achieved = float(np.dot(g_arr, dtheta_best) - 0.5 * float(L_eff) * norm2_final)
    min_keep_margin: Optional[float]
    if m_prot > 0:
        min_keep_margin = float(
            np.min((A_arr @ dtheta_best) - 0.5 * float(L_eff) * norm2_final + float(tau_reg))
        )
    else:
        min_keep_margin = None
    nl_drift_norm = float(np.linalg.norm(N_arr @ dtheta_best)) if m_NL > 0 else 0.0
    weighted_group_norm = float(np.sum(w_arr * group_norms))

    cri_info = evaluate_cri_certificate(
        g_arr,
        A_arr,
        parsed_groups,
        dtheta_best,
        recovered_support,
        float(L_eff),
        float(tau_reg),
        weights=w_arr,
        J_NL=N_arr,
    )

    tier = (
        EvidenceTier.PROVED_EXACT.value
        if cri_info["cri_satisfied"]
        else EvidenceTier.CERTIFIED_INNER.value
    )

    return {
        "feasible": True,
        "delta_theta": dtheta_best,
        "group_norms": group_norms,
        "recovered_support": recovered_support,
        "weighted_group_norm": weighted_group_norm,
        "target_gain_achieved": target_gain_achieved,
        "min_keep_margin": min_keep_margin,
        "nl_drift_norm": nl_drift_norm,
        "cri_ratio": cri_info["cri_ratio"],
        "cri_satisfied": bool(cri_info["cri_satisfied"]),
        "evidence_tier": tier,
    }


def run_track6_localization_fixtures() -> Dict[str, Any]:
    """Construct and verify all 4 deterministic Track 6 localization & exclusion fixtures."""
    check_memory_budget()

    # ------------------------------------------------------------------
    # Fixture (a): Rational Farkas / Gordan forbidden-group exclusion
    # ------------------------------------------------------------------
    groups_ab = [[0, 1], [2, 3], [4, 5]]
    g_a = np.array([2.0, 5.0, 1.0, -1.0, 4.0, 0.0], dtype=float)
    J_keep_a = np.array(
        [
            [-1.0, 0.0, -1.0, 0.0, 1.0, 0.0],
            [-1.0, 0.0, 0.0, 1.0, 1.0, 0.0],
        ],
        dtype=float,
    )
    J_NL_a = np.array([[0.0, 1.0, 0.0, 0.0, 0.0, 0.0]], dtype=float)

    fix_a_sub = certify_farkas_forbidden_group(
        g_target=g_a,
        J_keep=J_keep_a,
        groups=groups_ab,
        candidate_subset=[0, 1],
        J_NL=J_NL_a,
        L_eff=0.0,
        tau_reg=0.0,
        delta_req=0.0,
    )
    fix_a_full = certify_farkas_forbidden_group(
        g_target=g_a,
        J_keep=J_keep_a,
        groups=groups_ab,
        candidate_subset=[0, 1, 2],
        J_NL=J_NL_a,
        L_eff=0.0,
        tau_reg=0.0,
        delta_req=0.0,
    )
    assert fix_a_sub["is_forbidden_linear"] is True
    assert fix_a_sub["exact_rational_verified"] is True
    assert fix_a_sub["dual_residual_norm"] == 0.0
    assert fix_a_full["is_forbidden_linear"] is False

    # ------------------------------------------------------------------
    # Fixture (b): Sharp subset cap Delta_max_sound(S) < delta_req (layer necessity)
    # ------------------------------------------------------------------
    g_b = np.array([2.0, 0.0, 1.0, -1.0, 3.0, 0.0], dtype=float)
    J_keep_b = np.array(
        [
            [-1.0, 0.0, -1.0, 0.0, 2.0, 0.0],
            [-1.0, 0.0, 0.0, 1.0, 2.0, 0.0],
        ],
        dtype=float,
    )
    J_NL_b = np.array([[0.0, 1.0, 0.0, 0.0, 0.0, 0.0]], dtype=float)
    L_eff_b = 1.0
    tau_reg_b = 0.25
    delta_req_b = 1.2
    R_ball_b = 2.0

    fix_b_sub = compute_subset_impossibility_bound(
        g_target=g_b,
        J_keep=J_keep_b,
        groups=groups_ab,
        candidate_subset=[0, 1],
        L_eff=L_eff_b,
        tau_reg=tau_reg_b,
        delta_req=delta_req_b,
        J_NL=J_NL_b,
        R_ball=R_ball_b,
    )
    fix_b_curv = certify_farkas_forbidden_group(
        g_target=g_b,
        J_keep=J_keep_b,
        groups=groups_ab,
        candidate_subset=[0, 1],
        J_NL=J_NL_b,
        L_eff=L_eff_b,
        tau_reg=tau_reg_b,
        delta_req=delta_req_b,
    )
    fix_b_full = compute_subset_impossibility_bound(
        g_target=g_b,
        J_keep=J_keep_b,
        groups=groups_ab,
        candidate_subset=[0, 1, 2],
        L_eff=L_eff_b,
        tau_reg=tau_reg_b,
        delta_req=delta_req_b,
        J_NL=J_NL_b,
        R_ball=R_ball_b,
    )
    assert fix_b_sub["subset_impossible"] is True
    assert fix_b_sub["necessity_certified"] is True
    assert fix_b_sub["delta_max_sound"] < delta_req_b
    assert fix_b_sub["delta_max_opt"] > fix_b_sub["delta_max_sound"]
    assert fix_b_curv["is_forbidden_curvature"] is True
    assert fix_b_full["subset_impossible"] is False
    assert fix_b_full["delta_max_sound"] >= delta_req_b

    # ------------------------------------------------------------------
    # Fixture (c): Exact minimal support S* recovery under strict CRI
    # ------------------------------------------------------------------
    groups_c = [[0, 1], [2, 3], [4, 5], [6, 7]]
    g_c = np.array([1.0, 0.0, 0.1, 0.2, 1.5, 0.0, 0.2, 0.5], dtype=float)
    J_keep_c = np.array([[1.0, 0.0, 0.1, -0.1, -0.6, 0.0, 0.0, 0.0]], dtype=float)
    J_NL_c = np.array(
        [
            [0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
            [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0],
        ],
        dtype=float,
    )
    true_support_c = [0, 2]
    fix_c = solve_group_sparse_safe_socp(
        g_target=g_c,
        J_keep=J_keep_c,
        groups=groups_c,
        L_eff=0.5,
        tau_reg=0.1,
        delta_req=2.0,
        weights=[1.0, 1.0, 1.0, 1.0],
        J_NL=J_NL_c,
    )
    assert fix_c["feasible"] is True
    assert fix_c["recovered_support"] == true_support_c
    assert fix_c["cri_satisfied"] is True
    assert fix_c["cri_ratio"] < 1.0
    assert fix_c["nl_drift_norm"] < 1e-12

    # ------------------------------------------------------------------
    # Fixture (d): Honest superposition / polysemanticity counterexample
    # ------------------------------------------------------------------
    groups_d = [[0, 1], [2, 3], [4, 5]]
    g_d = np.array([1.25, 0.0, 0.8, 0.0, 0.8, 0.0], dtype=float)
    J_keep_d = np.array([[1.0, 0.0, 1.0, 0.0, 1.0, 0.0]], dtype=float)
    J_NL_d = np.array(
        [
            [0.0, 1.0, 0.0, 0.0, 0.0, 0.0],
            [0.0, 0.0, 0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 0.0, 0.0, 0.0, 1.0],
        ],
        dtype=float,
    )
    true_minimal_support_d = [0]
    true_minimal_dtheta_d = np.array([2.0, 0.0, 0.0, 0.0, 0.0, 0.0], dtype=float)
    cri_on_true_d = evaluate_cri_certificate(
        g_target=g_d,
        J_keep=J_keep_d,
        groups=groups_d,
        delta_theta=true_minimal_dtheta_d,
        support=true_minimal_support_d,
        L_eff=0.5,
        tau_reg=0.1,
        weights=[1.0, 1.0, 1.0],
        J_NL=J_NL_d,
    )
    fix_d_socp = solve_group_sparse_safe_socp(
        g_target=g_d,
        J_keep=J_keep_d,
        groups=groups_d,
        L_eff=0.5,
        tau_reg=0.1,
        delta_req=1.5,
        weights=[1.0, 1.0, 1.0],
        J_NL=J_NL_d,
    )
    assert cri_on_true_d["cri_ratio"] > 1.0
    assert cri_on_true_d["cri_satisfied"] is False
    assert fix_d_socp["feasible"] is True
    assert fix_d_socp["recovered_support"] != true_minimal_support_d
    assert len(fix_d_socp["recovered_support"]) > len(true_minimal_support_d)

    rss_mb = check_memory_budget()
    return {
        "fixture_a_rational_farkas": {
            "forbidden_subset": fix_a_sub,
            "expanded_subset_is_forbidden_linear": fix_a_full["is_forbidden_linear"],
        },
        "fixture_b_subset_necessity_cap": {
            "subset_bound": fix_b_sub,
            "curvature_exclusion": fix_b_curv,
            "expanded_bound": fix_b_full,
        },
        "fixture_c_cri_exact_recovery": {
            "true_minimal_support": true_support_c,
            "socp_result": fix_c,
        },
        "fixture_d_superposition_counterexample": {
            "true_minimal_support": true_minimal_support_d,
            "true_minimal_weighted_norm": 2.0,
            "cri_on_true_support": cri_on_true_d,
            "socp_result": fix_d_socp,
        },
        "rss_mb": rss_mb,
        "all_passed": True,
    }
