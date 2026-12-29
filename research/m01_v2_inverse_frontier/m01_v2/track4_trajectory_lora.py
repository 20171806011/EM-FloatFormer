"""Track 4: Multi-Step Online Safe Trajectory & Bilinear LoRA Second-Order Editing.

Implements Theorem 4A (multi-step safe trajectory, Farkas/Gordan dual exclusion,
curvature-penalized cone intersection SOCP, exact consolidation threshold T_max,
and prefix-gated NL zero-drift subspace N_NL) and Theorem 4B (exact bilinear
LoRA second-order Hessian bound, effective first+second-order curvature L_eff,
and certified alternating vs. joint safe target-achievement radius dichotomy).
"""
from __future__ import annotations

import math
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import brentq, linprog, minimize, minimize_scalar

from .common import (
    EvidenceTier,
    check_memory_budget,
    orthonormal_nullspace_basis,
)

_SOLVER_TOL = 1e-10
_DRIFT_SNAP_TOL = 1e-11


def _as_2d_jacobian(mat: Any, p_dim: int, name: str) -> np.ndarray:
    """Coerce a vector or matrix Jacobian to shape (m_rows, p_dim)."""
    arr = np.asarray(mat, dtype=float)
    if arr.size == 0:
        if arr.ndim == 2 and arr.shape[1] == p_dim:
            return arr.reshape(0, p_dim)
        return np.zeros((0, p_dim), dtype=float)
    if arr.ndim == 1:
        if arr.shape[0] != p_dim:
            raise ValueError(f"{name} length {arr.shape[0]} != p_dim={p_dim}")
        return arr.reshape(1, p_dim)
    if arr.ndim == 2:
        if arr.shape[1] != p_dim:
            raise ValueError(f"{name} must have {p_dim} columns, got shape {arr.shape}")
        return arr.copy()
    raise ValueError(f"{name} must be 1D or 2D, got shape {arr.shape}")


def _resolve_nl_subspace(
    J_NL_basis: Any,
    p_dim: int,
) -> Tuple[np.ndarray, np.ndarray, str]:
    """Resolve Z_NL (orthonormal basis of N_NL) and J_NL_eff (annihilator of N_NL).

    Supports:
    - None or (0, p_dim): unconstrained N_NL = R^{p_dim}.
    - (p_dim, 0): empty subspace N_NL = {0}.
    - (p_dim, k) with orthonormal columns (Z^T Z = I_k): used directly as Z_NL.
    - (p_dim, k) with k < p_dim and non-orthonormal columns: SVD orthonormalization.
    - (m_NL, p_dim) constraint matrix J_NL: nullspace via orthonormal_nullspace_basis.
    """
    if J_NL_basis is None:
        return np.eye(p_dim, dtype=float), np.zeros((0, p_dim), dtype=float), "unconstrained"

    arr = np.asarray(J_NL_basis, dtype=float)
    if arr.ndim == 2 and arr.shape == (p_dim, 0):
        return np.zeros((p_dim, 0), dtype=float), np.eye(p_dim, dtype=float), "empty_nullspace"
    if arr.ndim == 2 and arr.shape[0] == 0 and arr.shape[1] == p_dim:
        return np.eye(p_dim, dtype=float), np.zeros((0, p_dim), dtype=float), "unconstrained"
    if arr.size == 0:
        return np.eye(p_dim, dtype=float), np.zeros((0, p_dim), dtype=float), "unconstrained"

    if arr.ndim == 1:
        if arr.shape[0] != p_dim:
            raise ValueError(f"1D J_NL_basis length {arr.shape[0]} != p_dim={p_dim}")
        J_NL_mat = arr.reshape(1, p_dim)
        Z_NL = orthonormal_nullspace_basis(J_NL_mat, p_dim)
        return Z_NL, J_NL_mat, "nullspace_of_J_NL"

    if arr.ndim != 2:
        raise ValueError(f"J_NL_basis must be 1D or 2D, got shape {arr.shape}")

    rows, cols = int(arr.shape[0]), int(arr.shape[1])
    if rows == p_dim and 0 < cols <= p_dim:
        gram = arr.T @ arr
        if np.allclose(gram, np.eye(cols, dtype=float), rtol=1e-6, atol=1e-8):
            Z_NL = arr.copy()
            J_NL_eff = orthonormal_nullspace_basis(Z_NL.T, p_dim).T
            return Z_NL, J_NL_eff, "orthonormal_basis_direct"

    if cols == p_dim:
        J_NL_mat = arr.copy()
        Z_NL = orthonormal_nullspace_basis(J_NL_mat, p_dim)
        return Z_NL, J_NL_mat, "nullspace_of_J_NL"

    if rows == p_dim and cols < p_dim:
        u_mat, s_vals, _ = np.linalg.svd(arr, full_matrices=False)
        s_max = float(s_vals[0]) if s_vals.size > 0 else 0.0
        keep = s_vals > 1e-10 * max(1.0, s_max)
        Z_NL = u_mat[:, keep].copy()
        J_NL_eff = orthonormal_nullspace_basis(Z_NL.T, p_dim).T
        return Z_NL, J_NL_eff, "orthonormalized_basis_columns"

    raise ValueError(
        f"J_NL_basis shape {arr.shape} is incompatible with p_dim={p_dim}"
    )


def _check_farkas_cone_linprog(
    G_z: np.ndarray,
    A_z: np.ndarray,
) -> Dict[str, Any]:
    """Check Farkas / Gordan dual condition on N_NL.

    Exists z != 0 with A_z z >= 0 and G_z z > 0 (all rows strictly positive)
    iff there is NO w >= 0 (1^T w = 1), lam >= 0 satisfying G_z^T w + A_z^T lam = 0.
    """
    m_obj, k_nl = int(G_z.shape[0]), int(G_z.shape[1])
    m_prot = int(A_z.shape[0])

    if k_nl == 0:
        return {
            "linearized_improving_direction_exists": False,
            "farkas_exclusion_certified": True,
            "dual_residual_l1": 0.0,
            "max_primal_directional_margin": 0.0,
        }
    if m_obj == 0:
        return {
            "linearized_improving_direction_exists": False,
            "farkas_exclusion_certified": True,
            "dual_residual_l1": 0.0,
            "max_primal_directional_margin": 0.0,
        }

    # Dual L1 feasibility LP:
    # min sum(s_pos) + sum(s_neg)
    # s.t. G_z^T w + A_z^T lam + s_pos - s_neg = 0
    #      sum(w) = 1
    #      w >= 0, lam >= 0, s_pos >= 0, s_neg >= 0
    n_vars = m_obj + m_prot + 2 * k_nl
    c = np.zeros(n_vars, dtype=float)
    c[m_obj + m_prot :] = 1.0

    A_eq = np.zeros((k_nl + 1, n_vars), dtype=float)
    A_eq[:k_nl, :m_obj] = G_z.T
    if m_prot > 0:
        A_eq[:k_nl, m_obj : m_obj + m_prot] = A_z.T
    A_eq[:k_nl, m_obj + m_prot : m_obj + m_prot + k_nl] = np.eye(k_nl, dtype=float)
    A_eq[:k_nl, m_obj + m_prot + k_nl :] = -np.eye(k_nl, dtype=float)
    A_eq[k_nl, :m_obj] = 1.0

    b_eq = np.zeros(k_nl + 1, dtype=float)
    b_eq[k_nl] = 1.0

    res_dual = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
    if not res_dual.success:
        raise RuntimeError(f"HiGHS Farkas dual LP failed: {res_dual.message}")

    dual_res_l1 = float(max(0.0, res_dual.fun))
    scale = max(1.0, float(np.linalg.norm(G_z, ord=1)))
    tol = 1e-9 * scale

    # Cross-check primal directional feasibility inside [-1, 1]^{k_nl}:
    # max xi  s.t.  G_z z - xi * 1 >= 0, A_z z >= 0, -1 <= z <= 1, 0 <= xi <= scale
    c_primal = np.zeros(k_nl + 1, dtype=float)
    c_primal[-1] = -1.0
    n_ineq = m_obj + m_prot
    A_ub = np.zeros((n_ineq, k_nl + 1), dtype=float)
    b_ub = np.zeros(n_ineq, dtype=float)
    A_ub[:m_obj, :k_nl] = -G_z
    A_ub[:m_obj, k_nl] = 1.0
    if m_prot > 0:
        A_ub[m_obj:, :k_nl] = -A_z
    bounds_primal = [(-1.0, 1.0)] * k_nl + [(0.0, max(1.0, float(np.linalg.norm(G_z, ord=np.inf))))]

    res_primal = linprog(
        c_primal, A_ub=A_ub, b_ub=b_ub, bounds=bounds_primal, method="highs"
    )
    max_margin = float(max(0.0, -res_primal.fun)) if res_primal.success else 0.0

    improving_exists = bool(dual_res_l1 > tol and max_margin > 1e-11 * scale)
    return {
        "linearized_improving_direction_exists": improving_exists,
        "farkas_exclusion_certified": not improving_exists,
        "dual_residual_l1": dual_res_l1,
        "max_primal_directional_margin": max_margin,
    }


def _solve_linear_cone_min_norm(
    G_z: np.ndarray,
    A_z: np.ndarray,
    delta_req: float,
    r_cap_rem: float,
) -> Tuple[bool, np.ndarray, float]:
    """Solve min ||z||_2 s.t. G_z z >= delta_req, A_z z >= 0, ||z||_2 <= r_cap_rem."""
    m_obj, k_nl = int(G_z.shape[0]), int(G_z.shape[1])
    m_prot = int(A_z.shape[0])

    if k_nl == 0 or r_cap_rem <= 1e-12:
        return False, np.zeros(k_nl, dtype=float), 0.0

    # Exact closed form when m_obj == 1 and m_prot == 0
    if m_obj == 1 and m_prot == 0:
        g = G_z[0]
        g_norm2 = float(np.dot(g, g))
        if g_norm2 <= 1e-24:
            return False, np.zeros(k_nl, dtype=float), 0.0
        z = (delta_req / g_norm2) * g
        r_step = float(np.linalg.norm(z))
        if r_step <= r_cap_rem + 1e-11:
            return True, z, min(r_step, r_cap_rem) if r_step > r_cap_rem else r_step
        return False, np.zeros(k_nl, dtype=float), 0.0

    # Stage 1A: find max gain xi on ||z||_2 <= r_cap_rem, A_z z >= 0 via epigraph (z, xi)
    # First obtain a feasible ray from linprog on [-1, 1]^{k_nl}
    c_lp = np.zeros(k_nl + 1, dtype=float)
    c_lp[-1] = -1.0
    A_ub_lp = np.zeros((m_obj + m_prot, k_nl + 1), dtype=float)
    A_ub_lp[:m_obj, :k_nl] = -G_z
    A_ub_lp[:m_obj, k_nl] = 1.0
    if m_prot > 0:
        A_ub_lp[m_obj:, :k_nl] = -A_z
    res_lp = linprog(
        c_lp,
        A_ub=A_ub_lp,
        b_ub=np.zeros(m_obj + m_prot, dtype=float),
        bounds=[(-1.0, 1.0)] * k_nl + [(0.0, None)],
        method="highs",
    )
    if not res_lp.success or (-res_lp.fun) <= 1e-12:
        return False, np.zeros(k_nl, dtype=float), 0.0

    z_dir = np.asarray(res_lp.x[:k_nl], dtype=float)
    dir_norm = float(np.linalg.norm(z_dir))
    if dir_norm <= 1e-15:
        return False, np.zeros(k_nl, dtype=float), 0.0
    z_unit = z_dir / dir_norm
    gain_at_unit = float(np.min(G_z @ z_unit))

    # Build a good feasible starting point if the ray itself suffices
    if gain_at_unit * r_cap_rem >= delta_req - 1e-11:
        r_init = min(r_cap_rem, max(0.0, delta_req / max(gain_at_unit, 1e-15)))
        z0 = r_init * z_unit
    else:
        # Refine direction on the Euclidean ball via SLSQP max-gain
        x0 = np.zeros(k_nl + 1, dtype=float)
        x0[:k_nl] = (0.5 * r_cap_rem) * z_unit
        x0[k_nl] = 0.5 * r_cap_rem * gain_at_unit

        def _obj_max(x: np.ndarray) -> float:
            return float(-x[k_nl])

        def _jac_max(x: np.ndarray) -> np.ndarray:
            g = np.zeros(k_nl + 1, dtype=float)
            g[k_nl] = -1.0
            return g

        cons_max = [
            {
                "type": "ineq",
                "fun": lambda x: G_z @ x[:k_nl] - x[k_nl],
                "jac": lambda x: np.hstack([G_z, -np.ones((m_obj, 1), dtype=float)]),
            },
            {
                "type": "ineq",
                "fun": lambda x: np.array([r_cap_rem * r_cap_rem - float(np.dot(x[:k_nl], x[:k_nl]))]),
                "jac": lambda x: np.hstack([-2.0 * x[:k_nl], np.array([0.0])])[None, :],
            },
        ]
        if m_prot > 0:
            cons_max.append(
                {
                    "type": "ineq",
                    "fun": lambda x: A_z @ x[:k_nl],
                    "jac": lambda x: np.hstack([A_z, np.zeros((m_prot, 1), dtype=float)]),
                }
            )
        res_max = minimize(
            _obj_max,
            x0,
            jac=_jac_max,
            method="SLSQP",
            constraints=cons_max,
            options={"ftol": 1e-12, "maxiter": 300},
        )
        z_cand = np.asarray(res_max.x[:k_nl], dtype=float)
        cand_norm = float(np.linalg.norm(z_cand))
        if cand_norm > r_cap_rem + 1e-9:
            z_cand = z_cand * (r_cap_rem / cand_norm)
        if m_prot > 0 and float(np.min(A_z @ z_cand)) < -1e-9:
            return False, np.zeros(k_nl, dtype=float), 0.0
        gain_cand = float(np.min(G_z @ z_cand))
        if gain_cand < delta_req - 1e-9:
            return False, np.zeros(k_nl, dtype=float), 0.0
        z0 = z_cand

    # Stage 1B: minimize 0.5 * ||z||^2 s.t. G_z z >= delta_req, A_z z >= 0
    cons_qp = [
        {
            "type": "ineq",
            "fun": lambda z: G_z @ z - delta_req,
            "jac": lambda z: G_z,
        }
    ]
    if m_prot > 0:
        cons_qp.append(
            {
                "type": "ineq",
                "fun": lambda z: A_z @ z,
                "jac": lambda z: A_z,
            }
        )
    res_qp = minimize(
        lambda z: 0.5 * float(np.dot(z, z)),
        z0,
        jac=lambda z: z,
        method="SLSQP",
        constraints=cons_qp,
        options={"ftol": 1e-13, "maxiter": 300},
    )
    z_opt = np.asarray(res_qp.x, dtype=float)
    r_opt = float(np.linalg.norm(z_opt))
    gain_ok = float(np.min(G_z @ z_opt)) >= delta_req - 1e-8
    prot_ok = True if m_prot == 0 else float(np.min(A_z @ z_opt)) >= -1e-8 * max(1.0, r_opt)
    if not (gain_ok and prot_ok) or r_opt > float(np.linalg.norm(z0)) + 1e-6:
        z_opt = z0
        r_opt = float(np.linalg.norm(z_opt))
        gain_ok = float(np.min(G_z @ z_opt)) >= delta_req - 1e-8
        prot_ok = True if m_prot == 0 else float(np.min(A_z @ z_opt)) >= -1e-8 * max(1.0, r_opt)

    if gain_ok and prot_ok and r_opt <= r_cap_rem + 1e-9:
        if r_opt > r_cap_rem:
            z_opt = z_opt * (r_cap_rem / r_opt)
            r_opt = r_cap_rem
        return True, z_opt, r_opt
    return False, np.zeros(k_nl, dtype=float), 0.0


def _solve_curvature_cone_socp(
    G_z: np.ndarray,
    A_z: np.ndarray,
    delta_req: float,
    r_cap_rem: float,
    tau_rem: float,
    eta_eff: float,
    L_lip: float,
) -> Tuple[bool, np.ndarray, float]:
    """Solve curvature-penalized cone intersection SOCP over \bigcap_{s<=t} K_s.

    Checks existence of z with ||z||_2 <= r_cap_rem, G_z z >= delta_req, and
    A_z z - (eta_eff * ||z||_2 + 0.5 * L_lip * ||z||_2^2) * 1 >= -tau_rem * 1
    with eta_eff * ||z||_2 + 0.5 * L_lip * ||z||_2^2 <= tau_rem.
    """
    m_obj, k_nl = int(G_z.shape[0]), int(G_z.shape[1])
    m_prot = int(A_z.shape[0])

    if k_nl == 0 or r_cap_rem <= 1e-12:
        return False, np.zeros(k_nl, dtype=float), 0.0

    # First check homogeneous cone A_z z >= 0 (minimal budget drain)
    lin_ok, z_lin, r_lin = _solve_linear_cone_min_norm(G_z, A_z, delta_req, r_cap_rem)
    if lin_ok:
        drift_lin = eta_eff * r_lin + 0.5 * L_lip * (r_lin ** 2)
        if drift_lin <= tau_rem + 1e-10:
            return True, z_lin, r_lin

    if m_prot == 0 or tau_rem <= 1e-12:
        return False, np.zeros(k_nl, dtype=float), 0.0

    # Stage 2: relaxed curvature cone with step budget tau_rem
    # Variables x = [z (k_nl), s (1), xi (1)], starting strictly feasible at 0
    x0 = np.zeros(k_nl + 2, dtype=float)
    bounds_max = [(None, None)] * k_nl + [(0.0, r_cap_rem), (0.0, None)]

    def _cons_ball(x: np.ndarray) -> np.ndarray:
        z, s = x[:k_nl], x[k_nl]
        return np.array([s * s - float(np.dot(z, z))], dtype=float)

    def _jac_ball(x: np.ndarray) -> np.ndarray:
        z, s = x[:k_nl], x[k_nl]
        row = np.zeros(k_nl + 2, dtype=float)
        row[:k_nl] = -2.0 * z
        row[k_nl] = 2.0 * s
        return row[None, :]

    def _cons_obj(x: np.ndarray) -> np.ndarray:
        return G_z @ x[:k_nl] - x[k_nl + 1]

    def _jac_obj(x: np.ndarray) -> np.ndarray:
        J = np.zeros((m_obj, k_nl + 2), dtype=float)
        J[:, :k_nl] = G_z
        J[:, k_nl + 1] = -1.0
        return J

    def _cons_prot(x: np.ndarray) -> np.ndarray:
        z, s = x[:k_nl], x[k_nl]
        penalty = eta_eff * s + 0.5 * L_lip * (s ** 2)
        return A_z @ z - penalty + tau_rem

    def _jac_prot(x: np.ndarray) -> np.ndarray:
        s = x[k_nl]
        J = np.zeros((m_prot, k_nl + 2), dtype=float)
        J[:, :k_nl] = A_z
        J[:, k_nl] = -(eta_eff + L_lip * s)
        return J

    # Probe slightly along G_z mean direction for faster SLSQP step-off
    g_mean = np.mean(G_z, axis=0)
    g_norm = float(np.linalg.norm(g_mean))
    if g_norm > 1e-15:
        s_probe = min(0.25 * r_cap_rem, 0.25 * tau_rem / max(eta_eff + 0.5 * L_lip * r_cap_rem, 1e-6))
        z_probe = (s_probe / g_norm) * g_mean
        if float(np.min(A_z @ z_probe)) - (eta_eff * s_probe + 0.5 * L_lip * s_probe**2) >= -tau_rem:
            x0[:k_nl] = z_probe
            x0[k_nl] = s_probe
            x0[k_nl + 1] = max(0.0, float(np.min(G_z @ z_probe)))

    res_max = minimize(
        lambda x: float(-x[k_nl + 1]),
        x0,
        jac=lambda x: np.hstack([np.zeros(k_nl + 1), np.array([-1.0])]),
        method="SLSQP",
        bounds=bounds_max,
        constraints=[
            {"type": "ineq", "fun": _cons_ball, "jac": _jac_ball},
            {"type": "ineq", "fun": _cons_obj, "jac": _jac_obj},
            {"type": "ineq", "fun": _cons_prot, "jac": _jac_prot},
        ],
        options={"ftol": 1e-11, "maxiter": 300},
    )

    z_max = np.asarray(res_max.x[:k_nl], dtype=float)
    r_max = float(np.linalg.norm(z_max))
    if r_max > r_cap_rem + 1e-8:
        return False, np.zeros(k_nl, dtype=float), 0.0
    gain_max = float(np.min(G_z @ z_max))
    prot_margin = float(np.min(A_z @ z_max)) - (eta_eff * r_max + 0.5 * L_lip * (r_max ** 2)) + tau_rem
    if gain_max < delta_req - 1e-8 or prot_margin < -1e-8:
        return False, np.zeros(k_nl, dtype=float), 0.0

    # Stage 2B: minimize step radius s subject to G_z z >= delta_req and curvature cone
    y0 = np.hstack([z_max, np.array([max(r_max, 1e-12)])])
    bounds_min = [(None, None)] * k_nl + [(0.0, r_cap_rem)]

    res_min = minimize(
        lambda y: float(y[k_nl]),
        y0,
        jac=lambda y: np.hstack([np.zeros(k_nl), np.array([1.0])]),
        method="SLSQP",
        bounds=bounds_min,
        constraints=[
            {
                "type": "ineq",
                "fun": lambda y: np.array([y[k_nl] ** 2 - float(np.dot(y[:k_nl], y[:k_nl]))]),
                "jac": lambda y: np.hstack([-2.0 * y[:k_nl], np.array([2.0 * y[k_nl]])])[None, :],
            },
            {
                "type": "ineq",
                "fun": lambda y: G_z @ y[:k_nl] - delta_req,
                "jac": lambda y: np.hstack([G_z, np.zeros((m_obj, 1), dtype=float)]),
            },
            {
                "type": "ineq",
                "fun": lambda y: A_z @ y[:k_nl] - (eta_eff * y[k_nl] + 0.5 * L_lip * (y[k_nl] ** 2)) + tau_rem,
                "jac": lambda y: np.hstack([A_z, np.full((m_prot, 1), -(eta_eff + L_lip * y[k_nl]))]),
            },
        ],
        options={"ftol": 1e-11, "maxiter": 300},
    )
    z_opt = np.asarray(res_min.x[:k_nl], dtype=float)
    r_opt = float(np.linalg.norm(z_opt))
    gain_ok = float(np.min(G_z @ z_opt)) >= delta_req - 1e-8
    prot_ok = float(np.min(A_z @ z_opt)) - (eta_eff * r_opt + 0.5 * L_lip * (r_opt ** 2)) + tau_rem >= -1e-8
    if not (gain_ok and prot_ok) or r_opt > r_max + 1e-6:
        z_opt = z_max
        r_opt = r_max
    if r_opt <= r_cap_rem + 1e-9:
        drift_opt = eta_eff * r_opt + 0.5 * L_lip * (r_opt ** 2)
        if drift_opt <= tau_rem + 1e-8:
            return True, z_opt, r_opt
    return False, np.zeros(k_nl, dtype=float), 0.0


def analyze_multistep_safe_trajectory(
    J_obj_seq: Sequence[Any],
    J_prot_0: Any,
    J_NL_basis: Any,
    tau_cum: float,
    R_tot: float,
    eta_0: float,
    L_lip: float,
    delta_req: float,
    gamma_0: float,
    J_prot_seq: Optional[Sequence[Any]] = None,
) -> Dict[str, Any]:
    """Analyze a multi-step online safe trajectory under Theorem 4A.

    Parameters are assumed to be expressed in whitened coordinates.
    """
    if len(J_obj_seq) == 0:
        raise ValueError("J_obj_seq must be non-empty")

    tau_cum_f = float(tau_cum)
    R_tot_f = float(R_tot)
    eta_0_f = float(eta_0)
    L_lip_f = float(L_lip)
    delta_req_f = float(delta_req)
    gamma_0_f = float(gamma_0)

    if tau_cum_f < 0.0 or R_tot_f < 0.0 or eta_0_f < 0.0 or L_lip_f < 0.0:
        raise ValueError("tau_cum, R_tot, eta_0, and L_lip must be non-negative")
    if delta_req_f <= 0.0 or gamma_0_f <= 0.0:
        raise ValueError("delta_req and gamma_0 must be strictly positive")

    first_obj = np.asarray(J_obj_seq[0], dtype=float)
    p_dim = int(first_obj.shape[0]) if first_obj.ndim == 1 else int(first_obj.shape[1])

    Z_NL, J_NL_eff, nl_mode = _resolve_nl_subspace(J_NL_basis, p_dim)
    k_nl = int(Z_NL.shape[1])

    J_prot_0_mat = _as_2d_jacobian(J_prot_0, p_dim, "J_prot_0")

    r_min = delta_req_f / gamma_0_f

    # Exact budget saturation path-length cap S_budget
    if L_lip_f > 0.0:
        disc = eta_0_f * eta_0_f + 2.0 * L_lip_f * tau_cum_f
        # Numerically stable rationalized quadratic root
        denom = eta_0_f + math.sqrt(disc)
        S_budget = (2.0 * tau_cum_f / denom) if denom > 0.0 else 0.0
    else:
        if eta_0_f > 0.0:
            S_budget = tau_cum_f / eta_0_f
        else:
            S_budget = R_tot_f

    S_cap = min(R_tot_f, S_budget)
    T_max_budget = int(math.floor((S_cap / r_min) + 1e-12))

    L_lip_zero = (L_lip_f == 0.0)
    if gamma_0_f <= eta_0_f:
        T_max_ctrl = 0
    elif L_lip_zero:
        # Finite JSON-safe upper sentinel representing +infinity when L_lip == 0
        T_max_ctrl = max(10**9, T_max_budget + len(J_obj_seq) + 10)
    else:
        T_max_ctrl = int(math.floor(((gamma_0_f - eta_0_f) / (L_lip_f * r_min)) + 1e-12)) + 1

    T_max_consolidation = min(T_max_budget, T_max_ctrl)
    T_sim = min(len(J_obj_seq), T_max_consolidation + 2)

    cone_intersection_nonempty_by_step: List[bool] = []
    farkas_by_step: List[Dict[str, Any]] = []
    linear_cone_feasible_by_step: List[bool] = []
    cumulative_radius_trajectory: List[float] = []
    cumulative_budget_remaining: List[float] = []
    eta_eff_by_step: List[float] = []
    step_norms: List[float] = []

    u_bar = np.zeros(p_dim, dtype=float)
    S_curr = 0.0
    A_z_accum: List[np.ndarray] = []
    consolidation_triggered_at_step: Optional[int] = None
    consolidation_reason: Optional[str] = None
    trajectory_halted = False

    for step in range(1, T_sim + 1):
        G_t = _as_2d_jacobian(J_obj_seq[step - 1], p_dim, f"J_obj_seq[{step - 1}]")
        G_z = G_t @ Z_NL

        if J_prot_seq is not None and (step - 1) < len(J_prot_seq):
            J_prot_s = _as_2d_jacobian(
                J_prot_seq[step - 1], p_dim, f"J_prot_seq[{step - 1}]"
            )
        else:
            J_prot_s = J_prot_0_mat

        if J_prot_s.shape[0] > 0:
            A_z_accum.append(J_prot_s @ Z_NL)
        A_z = (
            np.vstack(A_z_accum)
            if A_z_accum
            else np.zeros((0, k_nl), dtype=float)
        )

        farkas_info = _check_farkas_cone_linprog(G_z, A_z)
        farkas_info["step"] = step
        farkas_by_step.append(farkas_info)
        linear_cone_feasible_by_step.append(
            bool(farkas_info["linearized_improving_direction_exists"])
        )

        eta_eff_t = eta_0_f + L_lip_f * S_curr
        eta_eff_by_step.append(float(eta_eff_t))

        drift_used_prev = eta_0_f * S_curr + 0.5 * L_lip_f * (S_curr ** 2)
        tau_rem = max(0.0, tau_cum_f - drift_used_prev)
        r_cap_rem = max(0.0, S_cap - S_curr)

        # Check worst-case controllability + threshold + actual step SOCP
        ctrl_ok = eta_eff_t < gamma_0_f - 1e-12
        within_horizon = step <= T_max_consolidation

        if trajectory_halted or not within_horizon or not ctrl_ok:
            step_feasible = False
            z_step = np.zeros(k_nl, dtype=float)
            r_step = 0.0
            if consolidation_triggered_at_step is None:
                consolidation_triggered_at_step = step
                if not within_horizon:
                    consolidation_reason = "T_max_threshold_exceeded"
                elif not ctrl_ok:
                    consolidation_reason = "local_controllability_collapsed"
        else:
            step_feasible, z_step, r_step = _solve_curvature_cone_socp(
                G_z=G_z,
                A_z=A_z,
                delta_req=delta_req_f,
                r_cap_rem=r_cap_rem,
                tau_rem=tau_rem,
                eta_eff=eta_eff_t,
                L_lip=L_lip_f,
            )
            if not step_feasible and consolidation_triggered_at_step is None:
                consolidation_triggered_at_step = step
                consolidation_reason = "cone_or_budget_infeasible"
                trajectory_halted = True

        if not within_horizon:
            trajectory_halted = True

        if step_feasible:
            u_step = Z_NL @ z_step
            u_bar = u_bar + u_step
            S_curr = S_curr + r_step
            step_norms.append(float(r_step))
        else:
            step_norms.append(0.0)

        drift_used_now = eta_0_f * S_curr + 0.5 * L_lip_f * (S_curr ** 2)
        budget_rem_now = max(0.0, tau_cum_f - drift_used_now)

        cone_intersection_nonempty_by_step.append(bool(step_feasible))
        cumulative_radius_trajectory.append(float(S_curr))
        cumulative_budget_remaining.append(float(budget_rem_now))

    # Verify structural zero drift on N_NL (m_gate = 0)
    raw_nl_residual = (
        float(np.linalg.norm(J_NL_eff @ u_bar))
        if J_NL_eff.shape[0] > 0
        else 0.0
    )
    u_scale = max(1.0, float(np.linalg.norm(u_bar)))
    nl_zero_drift_norm = (
        0.0 if raw_nl_residual <= _DRIFT_SNAP_TOL * u_scale else raw_nl_residual
    )

    farkas_dual_check = {
        "by_step": farkas_by_step,
        "linear_cone_feasible_by_step": linear_cone_feasible_by_step,
        "all_feasible_through_T_max": bool(
            all(linear_cone_feasible_by_step[: min(T_sim, T_max_consolidation)])
        ),
    }

    check_memory_budget()

    return {
        "T_max_budget": int(T_max_budget),
        "T_max_ctrl": int(T_max_ctrl),
        "T_max_ctrl_unbounded": bool(L_lip_zero and gamma_0_f > eta_0_f),
        "T_max_consolidation": int(T_max_consolidation),
        "cone_intersection_nonempty_by_step": cone_intersection_nonempty_by_step,
        "farkas_dual_check": farkas_dual_check,
        "nl_zero_drift_norm": float(nl_zero_drift_norm),
        "nl_orthogonality_residual": float(raw_nl_residual),
        "nl_subspace_mode": nl_mode,
        "nl_subspace_dim": int(k_nl),
        "cumulative_radius_trajectory": cumulative_radius_trajectory,
        "cumulative_budget_remaining": cumulative_budget_remaining,
        "consolidation_triggered_at_step": consolidation_triggered_at_step,
        "consolidation_reason": consolidation_reason,
        "r_min": float(r_min),
        "S_cap_budget": float(S_cap),
        "eta_eff_by_step": eta_eff_by_step,
        "step_norms": step_norms,
        "total_steps_simulated": int(T_sim),
        "u_bar_norm": float(np.linalg.norm(u_bar)),
        "evidence_tier": EvidenceTier.PROVED_EXACT.value,
    }


def _coerce_dpsi(dPsi_W0: Any, d_out: int, d_in: int) -> np.ndarray:
    """Coerce dPsi(W0) into shape (m, d_out, d_in) respecting row-major C flattening."""
    arr = np.asarray(dPsi_W0, dtype=float)
    D = d_out * d_in
    if arr.ndim == 3:
        if arr.shape[1:] != (d_out, d_in):
            raise ValueError(
                f"3D dPsi_W0 shape {arr.shape} incompatible with (m, {d_out}, {d_in})"
            )
        return arr.copy()
    if arr.ndim == 2:
        if arr.shape[1] == D:
            return arr.reshape(arr.shape[0], d_out, d_in).copy()
        if arr.shape == (d_out, d_in):
            return arr.reshape(1, d_out, d_in).copy()
        raise ValueError(
            f"2D dPsi_W0 shape {arr.shape} incompatible with d_out*d_in={D}"
        )
    if arr.ndim == 1:
        if arr.shape[0] != D:
            raise ValueError(f"1D dPsi_W0 length {arr.shape[0]} != d_out*d_in={D}")
        return arr.reshape(1, d_out, d_in).copy()
    raise ValueError(f"dPsi_W0 must be 1D, 2D, or 3D, got shape {arr.shape}")


def _min_singular_value(J: np.ndarray, m: int) -> float:
    """Compute sigma_min(J^T) = min_{||z||=1} ||J^T z||_2, returning 0.0 if rank-deficient."""
    if m == 0:
        return 0.0
    if J.size == 0 or J.shape[1] < m:
        return 0.0
    s_vals = np.linalg.svd(J, compute_uv=False)
    if s_vals.size < m:
        return 0.0
    val = float(s_vals[m - 1])
    return 0.0 if val < 1e-14 else val


def _max_safe_param_step_joint(
    R_ball: float,
    tau_tol: float,
    eta_eff: float,
    G_W: float,
    L_W: float,
    L0_op: float,
) -> float:
    """Largest r in [0, R_ball] with eta_eff * r + 0.5 * L_eff_joint(r) * r^2 <= tau_tol."""
    if R_ball <= 0.0 or tau_tol <= 0.0:
        return 0.0
    if not math.isfinite(tau_tol):
        return float(R_ball)

    def err_fn(r: float) -> float:
        L_eff_r = G_W + L_W * ((L0_op + 0.5 * r) ** 2)
        return eta_eff * r + 0.5 * L_eff_r * (r ** 2)

    if err_fn(R_ball) <= tau_tol:
        return float(R_ball)
    if eta_eff == 0.0 and G_W == 0.0 and L_W == 0.0:
        return float(R_ball)
    return float(brentq(lambda r: err_fn(r) - tau_tol, 0.0, R_ball, xtol=1e-14))


def _max_safe_param_step_const(
    R_ball: float,
    tau_tol: float,
    eta_eff: float,
    L_eff: float,
) -> float:
    """Largest r in [0, R_ball] with eta_eff * r + 0.5 * L_eff * r^2 <= tau_tol."""
    if R_ball <= 0.0 or tau_tol <= 0.0:
        return 0.0
    if not math.isfinite(tau_tol):
        return float(R_ball)
    if L_eff <= 0.0:
        if eta_eff <= 0.0:
            return float(R_ball)
        return float(min(R_ball, tau_tol / eta_eff))
    denom = eta_eff + math.sqrt(eta_eff * eta_eff + 2.0 * L_eff * tau_tol)
    r_root = (2.0 * tau_tol / denom) if denom > 0.0 else 0.0
    return float(min(R_ball, r_root))


def _certified_target_radius_joint(
    r_param_max: float,
    gamma_joint: float,
    eta_eff_joint: float,
    G_W: float,
    L_W: float,
    L0_op: float,
) -> float:
    """Maximize concave margin (gamma - eta_eff) * r - 0.5 * L_eff_joint(r) * r^2 on [0, r_param_max]."""
    net_slope = gamma_joint - eta_eff_joint
    if r_param_max <= 0.0 or net_slope <= 0.0:
        return 0.0

    def phi(r: float) -> float:
        L_eff_r = G_W + L_W * ((L0_op + 0.5 * r) ** 2)
        return net_slope * r - 0.5 * L_eff_r * (r ** 2)

    if G_W == 0.0 and L_W == 0.0:
        return float(net_slope * r_param_max)

    # phi'(r) = net_slope - ((G_W + L_W * L0_op^2) * r + 1.5 * L_W * L0_op * r^2 + 0.5 * L_W * r^3)
    def dphi(r: float) -> float:
        return net_slope - (
            (G_W + L_W * (L0_op ** 2)) * r
            + 1.5 * L_W * L0_op * (r ** 2)
            + 0.5 * L_W * (r ** 3)
        )

    if dphi(r_param_max) >= 0.0:
        return float(max(0.0, phi(r_param_max)))

    r_star = float(brentq(dphi, 0.0, r_param_max, xtol=1e-14))
    return float(max(0.0, phi(r_star)))


def _certified_target_radius_const(
    r_param_max: float,
    gamma: float,
    eta_eff: float,
    L_eff: float,
) -> float:
    """Maximize (gamma - eta_eff) * r - 0.5 * L_eff * r^2 over [0, r_param_max]."""
    net_slope = gamma - eta_eff
    if r_param_max <= 0.0 or net_slope <= 0.0:
        return 0.0
    if L_eff <= 0.0:
        return float(net_slope * r_param_max)
    r_star = min(r_param_max, net_slope / L_eff)
    return float(max(0.0, net_slope * r_star - 0.5 * L_eff * (r_star ** 2)))


def analyze_bilinear_lora_radius(
    A0: Any,
    B0: Any,
    dPsi_W0: Any,
    eta_W: float,
    L_W: float,
    b_tgt: Any,
    tau_tol: Any,
    R_ball: float = 1.0,
) -> Dict[str, Any]:
    """Analyze exact bilinear LoRA curvature and alternating vs. joint safe radius (Theorem 4B)."""
    A0_arr = np.asarray(A0, dtype=float)
    B0_arr = np.asarray(B0, dtype=float)
    if A0_arr.ndim != 2 or B0_arr.ndim != 2:
        raise ValueError("A0 and B0 must be 2D matrices")

    r_rank, d_in = int(A0_arr.shape[0]), int(A0_arr.shape[1])
    d_out, r_rank_b = int(B0_arr.shape[0]), int(B0_arr.shape[1])
    if r_rank != r_rank_b:
        raise ValueError(
            f"Rank mismatch: A0 has shape {A0_arr.shape}, B0 has shape {B0_arr.shape}"
        )

    eta_W_f = float(eta_W)
    L_W_f = float(L_W)
    R_ball_f = float(R_ball)
    if eta_W_f < 0.0 or L_W_f < 0.0 or R_ball_f < 0.0:
        raise ValueError("eta_W, L_W, and R_ball must be non-negative")

    dPsi_3d = _coerce_dpsi(dPsi_W0, d_out, d_in)
    m = int(dPsi_3d.shape[0])
    dPsi_2d = dPsi_3d.reshape(m, d_out * d_in)

    b_arr = np.asarray(b_tgt, dtype=float).reshape(-1)
    b_tgt_norm = float(np.linalg.norm(b_arr)) if b_arr.size > 0 else 0.0

    tau_arr = np.asarray(tau_tol, dtype=float).reshape(-1)
    tau_tol_eff = float(np.min(tau_arr)) if tau_arr.size > 0 else math.inf

    # Exact spectral norms and linear operator norm ||L_0||_{F->F} = sqrt(||B0||_2^2 + ||A0||_2^2)
    B0_op = float(np.linalg.svd(B0_arr, compute_uv=False)[0]) if B0_arr.size > 0 else 0.0
    A0_op = float(np.linalg.svd(A0_arr, compute_uv=False)[0]) if A0_arr.size > 0 else 0.0
    L0_op = math.hypot(B0_op, A0_op)

    G_W = float(np.linalg.svd(dPsi_2d, compute_uv=False)[0]) if dPsi_2d.size > 0 else 0.0

    # Exact composed Jacobians without Kronecker memory blow-up
    J_A = np.einsum("moi,ok->mki", dPsi_3d, B0_arr).reshape(m, r_rank * d_in)
    J_B = np.einsum("moi,ki->mok", dPsi_3d, A0_arr).reshape(m, d_out * r_rank)
    J_joint = np.hstack([J_A, J_B]) if m > 0 else np.zeros((0, r_rank * (d_in + d_out)), dtype=float)

    gamma_alt_A = _min_singular_value(J_A, m)
    gamma_alt_B = _min_singular_value(J_B, m)
    gamma_joint = _min_singular_value(J_joint, m)

    # Exact bilinear Hessian factor: sup_{||du||_F <= r} 2 ||dB||_F ||dA||_F / ||du||_F^2 = 1.0
    bilinear_hessian_spectral_bound = 1.0

    L_eff_joint = float(G_W + L_W_f * ((L0_op + 0.5 * R_ball_f) ** 2))
    L_eff_joint_global = float(G_W + L_W_f * ((L0_op + R_ball_f) ** 2))
    L_eff_alt_A = float(L_W_f * (B0_op ** 2))
    L_eff_alt_B = float(L_W_f * (A0_op ** 2))

    eta_eff_joint = float(eta_W_f * L0_op)
    eta_eff_alt_A = float(eta_W_f * B0_op)
    eta_eff_alt_B = float(eta_W_f * A0_op)

    r_param_joint = _max_safe_param_step_joint(
        R_ball_f, tau_tol_eff, eta_eff_joint, G_W, L_W_f, L0_op
    )
    r_param_alt_A = _max_safe_param_step_const(
        R_ball_f, tau_tol_eff, eta_eff_alt_A, L_eff_alt_A
    )
    r_param_alt_B = _max_safe_param_step_const(
        R_ball_f, tau_tol_eff, eta_eff_alt_B, L_eff_alt_B
    )

    r_safe_joint = _certified_target_radius_joint(
        r_param_joint, gamma_joint, eta_eff_joint, G_W, L_W_f, L0_op
    )
    r_safe_alt_A = _certified_target_radius_const(
        r_param_alt_A, gamma_alt_A, eta_eff_alt_A, L_eff_alt_A
    )
    r_safe_alt_B = _certified_target_radius_const(
        r_param_alt_B, gamma_alt_B, eta_eff_alt_B, L_eff_alt_B
    )

    r_alt_best = max(r_safe_alt_A, r_safe_alt_B)
    if r_alt_best > r_safe_joint:
        winner = "ALTERNATING"
        strict_radius_gain = float(r_alt_best - r_safe_joint)
    elif r_safe_joint > r_alt_best:
        winner = "JOINT"
        strict_radius_gain = float(r_safe_joint - r_alt_best)
    else:
        best_alt_L = min(L_eff_alt_A, L_eff_alt_B)
        winner = "ALTERNATING" if best_alt_L <= L_eff_joint else "JOINT"
        strict_radius_gain = 0.0

    check_memory_budget()

    return {
        "bilinear_hessian_spectral_bound": float(bilinear_hessian_spectral_bound),
        "L_eff_joint": float(L_eff_joint),
        "L_eff_joint_global": float(L_eff_joint_global),
        "L_eff_alt_A": float(L_eff_alt_A),
        "L_eff_alt_B": float(L_eff_alt_B),
        "gamma_joint": float(gamma_joint),
        "gamma_alt_A": float(gamma_alt_A),
        "gamma_alt_B": float(gamma_alt_B),
        "r_safe_joint": float(r_safe_joint),
        "r_safe_alt_A": float(r_safe_alt_A),
        "r_safe_alt_B": float(r_safe_alt_B),
        "winner": winner,
        "strict_radius_gain": float(strict_radius_gain),
        "L0_operator_norm": float(L0_op),
        "G_W": float(G_W),
        "B0_spectral_norm": float(B0_op),
        "A0_spectral_norm": float(A0_op),
        "eta_eff_joint": float(eta_eff_joint),
        "eta_eff_alt_A": float(eta_eff_alt_A),
        "eta_eff_alt_B": float(eta_eff_alt_B),
        "r_param_safe_joint": float(r_param_joint),
        "r_param_safe_alt_A": float(r_param_alt_A),
        "r_param_safe_alt_B": float(r_param_alt_B),
        "b_tgt_norm": float(b_tgt_norm),
        "b_tgt_achievable_joint": bool(r_safe_joint >= b_tgt_norm - 1e-12),
        "b_tgt_achievable_alt_A": bool(r_safe_alt_A >= b_tgt_norm - 1e-12),
        "b_tgt_achievable_alt_B": bool(r_safe_alt_B >= b_tgt_norm - 1e-12),
        "evidence_tier": EvidenceTier.PROVED_EXACT.value,
    }


def run_lora_regime_dichotomy() -> Dict[str, Any]:
    """Verify both Bilinear LoRA dichotomy regimes and the exact Hessian bound.

    Regime (a): Well-conditioned factors + large R_ball / dominant G_W -> ALTERNATING > JOINT.
    Regime (b): Complementary singular subspaces -> JOINT > ALTERNATING.
    Also checks zero-init LoRA (B0 = 0 -> gamma_alt_A = 0) and exact bilinear Hessian identity.
    """
    # Regime (a): well-conditioned (A0, B0), L_W small, large R_ball -> ALTERNATING wins
    A0_a = np.eye(2, dtype=float)
    B0_a = np.eye(2, dtype=float)
    dPsi_a = np.eye(4, dtype=float)
    res_alt_wins = analyze_bilinear_lora_radius(
        A0=A0_a,
        B0=B0_a,
        dPsi_W0=dPsi_a,
        eta_W=0.01,
        L_W=0.02,
        b_tgt=np.array([0.5, 0.0, 0.0, 0.0]),
        tau_tol=2.0,
        R_ball=3.0,
    )

    # Regime (b): complementary singular subspaces (gamma_A = gamma_B = 0, gamma_joint = 1.0) -> JOINT wins
    B0_b = np.array([[1.0], [0.0]], dtype=float)
    A0_b = np.array([[0.0, 1.0]], dtype=float)
    # Observe (W_00, W_11) in row-major vec(W) = [W_00, W_01, W_10, W_11]
    dPsi_b = np.array(
        [
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ],
        dtype=float,
    )
    res_joint_wins = analyze_bilinear_lora_radius(
        A0=A0_b,
        B0=B0_b,
        dPsi_W0=dPsi_b,
        eta_W=0.01,
        L_W=0.05,
        b_tgt=np.array([0.2, 0.2]),
        tau_tol=0.5,
        R_ball=0.5,
    )

    # Zero-init B0 = 0 check (observing first column [W_00, W_10] where A0_zero = [1, 0])
    B0_zero = np.zeros((2, 1), dtype=float)
    A0_zero = np.array([[1.0, 0.0]], dtype=float)
    dPsi_zero = np.array(
        [
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
        ],
        dtype=float,
    )
    res_zero_init = analyze_bilinear_lora_radius(
        A0=A0_zero,
        B0=B0_zero,
        dPsi_W0=dPsi_zero,
        eta_W=0.01,
        L_W=0.05,
        b_tgt=np.array([0.1, 0.1]),
        tau_tol=0.5,
        R_ball=0.5,
    )

    # Exact Hessian bound attainment check: 2 ||dB dA||_F <= 2 ||dB||_F ||dA||_F <= ||dA||_F^2 + ||dB||_F^2
    rng = np.random.default_rng(20261229)
    max_hessian_ratio = 0.0
    for _ in range(32):
        dA = rng.standard_normal((3, 5))
        dB = rng.standard_normal((4, 3))
        lhs = 2.0 * float(np.linalg.norm(dB @ dA, ord="fro"))
        rhs = float(np.linalg.norm(dA, ord="fro") ** 2 + np.linalg.norm(dB, ord="fro") ** 2)
        max_hessian_ratio = max(max_hessian_ratio, lhs / rhs)

    # Aligned rank-1 attainment at ||dA||_F = ||dB||_F = 1 / sqrt(2)
    u = np.array([[1.0], [0.0], [0.0], [0.0]])
    v = np.array([[1.0, 0.0, 0.0, 0.0, 0.0]])
    q = np.array([[1.0], [0.0], [0.0]])
    dB_aligned = (1.0 / math.sqrt(2.0)) * (u @ q.T)
    dA_aligned = (1.0 / math.sqrt(2.0)) * (q @ v)
    aligned_ratio = (
        2.0
        * float(np.linalg.norm(dB_aligned @ dA_aligned, ord="fro"))
        / float(np.linalg.norm(dA_aligned, ord="fro") ** 2 + np.linalg.norm(dB_aligned, ord="fro") ** 2)
    )

    return {
        "alternating_wins_regime": res_alt_wins,
        "joint_wins_regime": res_joint_wins,
        "zero_init_regime": res_zero_init,
        "max_random_hessian_ratio": float(max_hessian_ratio),
        "aligned_hessian_attainment_ratio": float(aligned_ratio),
        "both_regimes_verified": bool(
            res_alt_wins["winner"] == "ALTERNATING"
            and res_alt_wins["strict_radius_gain"] > 0.0
            and res_joint_wins["winner"] == "JOINT"
            and res_joint_wins["strict_radius_gain"] > 0.0
            and abs(aligned_ratio - 1.0) < 1e-12
            and max_hessian_ratio <= 1.0 + 1e-12
        ),
        "evidence_tier": EvidenceTier.PROVED_EXACT.value,
    }


def run_track4_trajectory_fixtures() -> Dict[str, Any]:
    """Run canonical Track 4 verification fixtures for trajectory T_max, NL zero-drift, and LoRA."""
    # Fixture 1: Budget-limited trajectory triggering consolidation at T_max + 1
    Z_NL = np.array(
        [
            [0.0, 0.0, 0.0],
            [1.0, 0.0, 0.0],
            [0.0, 1.0, 0.0],
            [0.0, 0.0, 1.0],
        ],
        dtype=float,
    )
    J_obj_step = np.array([[0.5, 1.0, 0.0, 0.0]], dtype=float)
    J_obj_seq_budget = [J_obj_step.copy() for _ in range(8)]
    J_prot_0 = np.array([[0.0, 0.0, 1.0, 0.0], [0.0, 0.0, 0.0, 1.0]], dtype=float)

    traj_budget = analyze_multistep_safe_trajectory(
        J_obj_seq=J_obj_seq_budget,
        J_prot_0=J_prot_0,
        J_NL_basis=Z_NL,
        tau_cum=0.145,
        R_tot=2.0,
        eta_0=0.05,
        L_lip=0.2,
        delta_req=0.2,
        gamma_0=1.0,
    )

    # Fixture 2: Controllability-collapse trajectory triggering at T_max_ctrl + 1
    J_obj_seq_ctrl = [np.array([[0.0, 0.5, 0.0, 0.0]], dtype=float) for _ in range(8)]
    traj_ctrl = analyze_multistep_safe_trajectory(
        J_obj_seq=J_obj_seq_ctrl,
        J_prot_0=J_prot_0,
        J_NL_basis=Z_NL,
        tau_cum=5.0,
        R_tot=5.0,
        eta_0=0.1,
        L_lip=0.55,
        delta_req=0.1,
        gamma_0=0.5,
    )

    # Fixture 3: Evolving J_prot_seq triggering Farkas dual exclusion at step 3
    J_prot_seq_farkas = [
        np.array([[0.0, 1.0, 0.5, 0.0]], dtype=float),
        np.array([[0.0, 0.2, 1.0, 0.0]], dtype=float),
        np.array([[0.0, -1.0, 0.0, 0.0]], dtype=float),  # blocks +z_1 directly!
        np.array([[0.0, -1.0, 0.0, 0.0]], dtype=float),
    ]
    traj_farkas = analyze_multistep_safe_trajectory(
        J_obj_seq=[np.array([[0.0, 1.0, 0.0, 0.0]], dtype=float) for _ in range(4)],
        J_prot_0=J_prot_seq_farkas[0],
        J_NL_basis=np.array([[1.0, 0.0, 0.0, 0.0]], dtype=float),  # raw J_NL matrix
        tau_cum=0.05,
        R_tot=2.0,
        eta_0=0.01,
        L_lip=0.1,
        delta_req=0.2,
        gamma_0=1.0,
        J_prot_seq=J_prot_seq_farkas,
    )

    lora_dichotomy = run_lora_regime_dichotomy()
    check_memory_budget()

    return {
        "trajectory_budget_limited": traj_budget,
        "trajectory_ctrl_collapse": traj_ctrl,
        "trajectory_farkas_evolving": traj_farkas,
        "lora_dichotomy": lora_dichotomy,
        "evidence_tier": EvidenceTier.PROVED_EXACT.value,
    }


__all__ = [
    "analyze_multistep_safe_trajectory",
    "analyze_bilinear_lora_radius",
    "run_lora_regime_dichotomy",
    "run_track4_trajectory_fixtures",
]
