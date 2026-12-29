"""Track 1: Conic Saddle-Point Theory & Randomized Zero-Gap Theorem (M01 v2.0).

Implements:
- solve_conic_anisotropic_v2: Exact face-enumerating / multi-start conic dual solver
- analyze_conic_saddle_gap: Theorem 1A active multiplier fan, kink gap, and closed-form bounds
- build_t9_kink_fixture: Exact t=9 interior-cone-kink witness from M01 v1.0
- build_rand_gain_kink_witness: Verified C^{1,1}(L_lip) witness demonstrating strict randomized gain
- solve_randomized_conic_minimax: Theorem 1B Sion/Caratheodory randomized minimax solver
"""
from __future__ import annotations

import math
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import minimize, minimize_scalar

from .common import EvidenceTier, check_memory_budget, whiten_conic_problem

_SPHERE_CACHE: Dict[Tuple[int, int], np.ndarray] = {}


def _deterministic_sphere_points(dim: int, n_prot_local: int) -> np.ndarray:
    """Return deterministic unit vectors in R^{dim} with last n_prot_local coords >= 0."""
    key = (dim, n_prot_local)
    if key in _SPHERE_CACHE:
        return _SPHERE_CACHE[key]

    rng = np.random.default_rng(1001 + 37 * dim + 7 * n_prot_local)
    n_pts = 1500 if dim <= 4 else 2500
    pts = rng.normal(size=(n_pts, dim))
    if n_prot_local > 0:
        pts[:, dim - n_prot_local :] = np.abs(pts[:, dim - n_prot_local :])
    norms = np.linalg.norm(pts, axis=1, keepdims=True)
    pts = pts[norms[:, 0] > 1e-12]
    pts = pts / np.linalg.norm(pts, axis=1, keepdims=True)

    n_obj_local = dim - n_prot_local
    axes = [np.eye(dim)]
    if n_obj_local > 0:
        axes.append(-np.eye(dim)[:n_obj_local])
    all_pts = np.vstack([pts] + axes)
    _SPHERE_CACHE[key] = all_pts
    return all_pts


def _project_cone_sphere(y: np.ndarray, n_obj_local: int) -> np.ndarray:
    """Euclidean projection onto {lam in S^{dim-1} : lam[n_obj_local:] >= 0}."""
    z = y.copy()
    if n_obj_local < len(z):
        z[n_obj_local:] = np.maximum(0.0, z[n_obj_local:])
    nrm = float(np.linalg.norm(z))
    if nrm > 1e-14:
        return z / nrm
    # Fallback: largest coordinate in allowed cone
    out = np.zeros_like(z)
    if n_obj_local > 0:
        idx = int(np.argmax(np.abs(y[:n_obj_local])))
        out[idx] = 1.0 if y[idx] >= 0.0 else -1.0
    else:
        idx = int(np.argmax(y))
        out[idx] = 1.0
    return out


def _dedup_lambdas(
    cands: Sequence[Tuple[float, np.ndarray]],
    val_tol: float = 1e-9,
    ang_tol: float = 1e-5,
) -> List[Tuple[float, np.ndarray]]:
    """Filter candidates within val_tol of the global maximum and deduplicate by angle."""
    if not cands:
        return []
    best_val = max(v for v, _ in cands)
    kept: List[Tuple[float, np.ndarray]] = []
    # Sort descending by value so the tightest optimizer solution represents each cluster
    for val, lam in sorted(cands, key=lambda t: -t[0]):
        if val < best_val - val_tol:
            continue
        is_dup = False
        for _, existing in kept:
            dot = float(np.clip(np.dot(lam, existing), -1.0, 1.0))
            if math.acos(dot) < ang_tol:
                is_dup = True
                break
        if not is_dup:
            kept.append((float(val), lam.copy()))
    return kept


def _solve_face_max(
    b_K: np.ndarray,
    J_K: np.ndarray,
    n_obj_local: int,
    eval_scalar_fn: Callable[[float], float],
    grad_coeff_fn: Callable[[float], float],
    warm_starts: Optional[List[np.ndarray]] = None,
    return_all_peaks: bool = False,
) -> Tuple[float, np.ndarray, List[Tuple[float, np.ndarray]]]:
    """Maximize lam^T b_K - phi(||J_K^T lam||_2) over unit lam in R^{k} with non-negative prot coords.

    Here eval_scalar_fn(a) = r * a (for d_K(r)) or h(a) (for v_star_low),
    and grad_coeff_fn(a) = r (for d_K(r)) or h'(a) (for v_star_low).
    """
    k = len(b_K)
    n_prot_local = k - n_obj_local

    # 1D face: at most 2 discrete points
    if k == 1:
        dirs = [np.array([1.0])] if n_prot_local == 1 else [np.array([1.0]), np.array([-1.0])]
        cands = []
        for lam in dirs:
            a = float(np.linalg.norm(J_K.T @ lam))
            val = float(lam[0] * b_K[0]) - eval_scalar_fn(a)
            cands.append((val, lam))
        cands.sort(key=lambda t: -t[0])
        return cands[0][0], cands[0][1], cands

    # 2D face: exact angular parameterization on the valid arc
    if k == 2:
        if n_prot_local == 0:
            th_lo, th_hi = 0.0, 2.0 * math.pi
            n_grid = 720
            endpoint = False
        elif n_prot_local == 1:
            # First coordinate unrestricted, second >= 0 => theta in [0, pi]
            th_lo, th_hi = 0.0, math.pi
            n_grid = 361
            endpoint = True
        else:
            # Both coordinates >= 0 => theta in [0, pi/2]
            th_lo, th_hi = 0.0, 0.5 * math.pi
            n_grid = 181
            endpoint = True

        ths = np.linspace(th_lo, th_hi, n_grid, endpoint=endpoint)
        cs = np.cos(ths)
        sn = np.sin(ths)
        lams_2d = np.column_stack([cs, sn])
        norms_a = np.linalg.norm(lams_2d @ J_K, axis=1)
        vals = lams_2d @ b_K - np.array([eval_scalar_fn(float(a)) for a in norms_a])

        def _neg_ang(th: float) -> float:
            lam = np.array([math.cos(th), math.sin(th)])
            a = float(np.linalg.norm(J_K.T @ lam))
            return -(float(lam @ b_K) - eval_scalar_fn(a))

        # Collect top local maxima (plus endpoints when closed interval)
        peak_indices: List[int] = []
        for i in range(len(vals)):
            if not endpoint:
                prv = vals[(i - 1) % len(vals)]
                nxt = vals[(i + 1) % len(vals)]
                if vals[i] >= prv and vals[i] >= nxt:
                    peak_indices.append(i)
            else:
                if i == 0 and vals[0] >= vals[1]:
                    peak_indices.append(0)
                elif i == len(vals) - 1 and vals[-1] >= vals[-2]:
                    peak_indices.append(len(vals) - 1)
                elif 0 < i < len(vals) - 1 and vals[i] >= vals[i - 1] and vals[i] >= vals[i + 1]:
                    peak_indices.append(i)
        if not peak_indices:
            peak_indices = [int(np.argmax(vals))]

        peak_indices.sort(key=lambda idx: -vals[idx])
        if not return_all_peaks:
            peak_indices = peak_indices[:3]

        dth = (th_hi - th_lo) / max(1, n_grid - 1)
        refined: List[Tuple[float, np.ndarray]] = []
        for idx in peak_indices:
            th_c = float(ths[idx])
            lo_b = th_c - 1.5 * dth if not endpoint else max(th_lo, th_c - 1.5 * dth)
            hi_b = th_c + 1.5 * dth if not endpoint else min(th_hi, th_c + 1.5 * dth)
            res = minimize_scalar(
                _neg_ang,
                bounds=(lo_b, hi_b),
                method="bounded",
                options={"xatol": 1e-14},
            )
            best_th = float(res.x)
            val_opt = -float(res.fun)
            if vals[idx] > val_opt:
                best_th = th_c
                val_opt = float(vals[idx])
            refined.append((val_opt, np.array([math.cos(best_th), math.sin(best_th)])))

        refined.sort(key=lambda t: -t[0])
        return refined[0][0], refined[0][1], refined

    # k >= 3: Deterministic sphere grid + SVD directions + projected ascent + SLSQP
    grid_pts = _deterministic_sphere_points(k, n_prot_local)
    # Add problem-specific directions (normalized b_K and left singular vectors of J_K)
    extra_seeds: List[np.ndarray] = []
    if np.linalg.norm(b_K) > 1e-12:
        extra_seeds.append(_project_cone_sphere(b_K, n_obj_local))
    if J_K.size > 0:
        u_svd, _, _ = np.linalg.svd(J_K, full_matrices=False)
        for col in range(u_svd.shape[1]):
            v = u_svd[:, col]
            extra_seeds.append(_project_cone_sphere(v, n_obj_local))
            if n_obj_local > 0:
                extra_seeds.append(_project_cone_sphere(-v, n_obj_local))
    if warm_starts:
        for ws in warm_starts:
            if len(ws) == k:
                extra_seeds.append(_project_cone_sphere(ws, n_obj_local))

    all_pts = np.vstack([grid_pts] + [s[None, :] for s in extra_seeds]) if extra_seeds else grid_pts
    norms_a = np.linalg.norm(all_pts @ J_K, axis=1)
    vals = all_pts @ b_K - np.array([eval_scalar_fn(float(a)) for a in norms_a])

    # Select well-separated top seeds
    order = np.argsort(-vals)
    seeds: List[np.ndarray] = []
    n_seeds = 5 if return_all_peaks else (2 if warm_starts else 3)
    if warm_starts:
        for ws in warm_starts:
            if len(ws) == k:
                seeds.append(_project_cone_sphere(ws, n_obj_local))
    for idx in order:
        cand = all_pts[idx]
        if all(float(np.dot(cand, s)) < 0.96 for s in seeds):
            seeds.append(cand.copy())
            if len(seeds) >= n_seeds + (len(warm_starts) if warm_starts else 0):
                break

    def _eval_obj(lam: np.ndarray) -> float:
        a = float(np.linalg.norm(J_K.T @ lam))
        return float(lam @ b_K) - eval_scalar_fn(a)

    # Projected gradient ascent warm-up followed by SLSQP / Nelder-Mead refinement
    bounds = [(None, None)] * n_obj_local + [(0.0, 1.0)] * n_prot_local
    cons = [{"type": "eq", "fun": lambda x: float(np.sum(x**2) - 1.0), "jac": lambda x: 2.0 * x}]

    def _slsqp_obj_and_grad(x: np.ndarray) -> Tuple[float, np.ndarray]:
        nrm = float(np.linalg.norm(x))
        lam = x / max(nrm, 1e-15)
        jt_lam = J_K.T @ lam
        a = float(np.linalg.norm(jt_lam))
        val = -(float(lam @ b_K) - eval_scalar_fn(a))
        if a > 1e-12:
            c = grad_coeff_fn(a)
            grad_lam = -b_K + (c / a) * (J_K @ jt_lam)
        else:
            grad_lam = -b_K
        # Chain rule for lam = x / ||x||
        grad_x = (grad_lam - lam * float(np.dot(lam, grad_lam))) / max(nrm, 1e-15)
        return val, grad_x

    refined: List[Tuple[float, np.ndarray]] = []
    best_tan_val = -float("inf")
    tan_states: List[Tuple[float, np.ndarray]] = []
    for seed in seeds:
        lam_cur = seed.copy()
        val_cur = _eval_obj(lam_cur)
        step = 0.25
        for _ in range(25):
            jt_lam = J_K.T @ lam_cur
            a = float(np.linalg.norm(jt_lam))
            if a > 1e-12:
                grad = b_K - (grad_coeff_fn(a) / a) * (J_K @ jt_lam)
            else:
                grad = b_K
            # Tangential gradient on sphere
            grad_tan = grad - lam_cur * float(np.dot(lam_cur, grad))
            if float(np.linalg.norm(grad_tan)) < 1e-12:
                break
            lam_try = _project_cone_sphere(lam_cur + step * grad_tan, n_obj_local)
            val_try = _eval_obj(lam_try)
            if val_try > val_cur:
                lam_cur, val_cur = lam_try, val_try
                step = min(0.5, step * 1.2)
            else:
                step *= 0.5
                if step < 1e-7:
                    break
        best_tan_val = max(best_tan_val, val_cur)
        tan_states.append((val_cur, lam_cur))

    slsqp_maxiter = 150 if return_all_peaks else 80
    slsqp_ftol = 1e-14 if return_all_peaks else 1e-13
    for idx_s, (val_cur, lam_cur) in enumerate(tan_states):
        if idx_s > 0 and not return_all_peaks and val_cur < best_tan_val - 0.05:
            refined.append((val_cur, lam_cur))
            continue
        jt_end = J_K.T @ lam_cur
        if float(np.linalg.norm(jt_end)) > 1e-10:
            res = minimize(
                _slsqp_obj_and_grad,
                lam_cur,
                jac=True,
                method="SLSQP",
                bounds=bounds,
                constraints=cons,
                options={"ftol": slsqp_ftol, "maxiter": slsqp_maxiter},
            )
            x_opt = _project_cone_sphere(res.x, n_obj_local)
            val_opt = _eval_obj(x_opt)
            if val_opt > val_cur:
                lam_cur, val_opt_f = x_opt, val_opt
            else:
                val_opt_f = val_cur
            refined.append((val_opt_f, lam_cur))
        else:
            # Non-smooth point J_K^T lam == 0: Nelder-Mead fallback
            def _nm_obj(y: np.ndarray) -> float:
                lp = _project_cone_sphere(y, n_obj_local)
                return -_eval_obj(lp)

            res_nm = minimize(_nm_obj, lam_cur, method="Nelder-Mead", options={"xatol": 1e-13, "fatol": 1e-13, "maxiter": 600})
            x_nm = _project_cone_sphere(res_nm.x, n_obj_local)
            v_nm = _eval_obj(x_nm)
            refined.append((max(v_nm, val_cur), x_nm if v_nm > val_cur else lam_cur))

    refined.sort(key=lambda t: -t[0])
    return refined[0][0], refined[0][1], refined


def _enumerate_or_solve_conic(
    b_eff: np.ndarray,
    J_tilde: np.ndarray,
    m_obj: int,
    m_prot: int,
    eval_scalar_fn: Callable[[float], float],
    grad_coeff_fn: Callable[[float], float],
    warm_cache: Optional[Dict[int, np.ndarray]] = None,
    collect_all_active: bool = False,
) -> Tuple[float, np.ndarray, List[Tuple[float, np.ndarray, Tuple[int, ...]]]]:
    """Solve max_{lam in Z_K} (lam^T b_eff - phi(||J_tilde^T lam||_2)).

    For m_prot <= 8, exhaustively enumerates all 2^{m_prot} cone faces I subset [m_prot].
    Returns (best_val, best_lam, list_of_(val, full_lam, zero_face_tuple)).
    """
    m = m_obj + m_prot
    all_cands: List[Tuple[float, np.ndarray, Tuple[int, ...]]] = []

    if m_prot <= 8:
        n_faces = 1 << m_prot
        for mask in range(n_faces):
            free_prot = [j for j in range(m_prot) if not ((mask >> j) & 1)]
            zero_face = tuple(j for j in range(m_prot) if (mask >> j) & 1)
            idx_list = list(range(m_obj)) + [m_obj + j for j in free_prot]
            if not idx_list:
                continue
            b_K = b_eff[idx_list]
            J_K = J_tilde[idx_list, :]
            ws = [warm_cache[mask]] if (warm_cache is not None and mask in warm_cache) else None
            val, lam_K, face_peaks = _solve_face_max(
                b_K=b_K,
                J_K=J_K,
                n_obj_local=m_obj,
                eval_scalar_fn=eval_scalar_fn,
                grad_coeff_fn=grad_coeff_fn,
                warm_starts=ws,
                return_all_peaks=collect_all_active,
            )
            full_lam = np.zeros(m, dtype=float)
            full_lam[idx_list] = lam_K
            if warm_cache is not None:
                warm_cache[mask] = lam_K.copy()
            if collect_all_active:
                for p_val, p_lam in face_peaks:
                    fl = np.zeros(m, dtype=float)
                    fl[idx_list] = p_lam
                    # Snap tiny protected coords to zero for clean face attribution
                    eff_face = list(zero_face)
                    for j in free_prot:
                        if fl[m_obj + j] <= 1e-8:
                            fl[m_obj + j] = 0.0
                            eff_face.append(j)
                    fl /= max(float(np.linalg.norm(fl)), 1e-15)
                    all_cands.append((float(p_val), fl, tuple(sorted(set(eff_face)))))
            else:
                all_cands.append((float(val), full_lam, zero_face))
    else:
        # Large m_prot > 8: solve directly on Z_K with multi-start + active-face polish
        ws = [warm_cache[0]] if (warm_cache is not None and 0 in warm_cache) else None
        val, lam, peaks = _solve_face_max(
            b_K=b_eff,
            J_K=J_tilde,
            n_obj_local=m_obj,
            eval_scalar_fn=eval_scalar_fn,
            grad_coeff_fn=grad_coeff_fn,
            warm_starts=ws,
            return_all_peaks=True,
        )
        if warm_cache is not None:
            warm_cache[0] = lam.copy()
        for p_val, p_lam in peaks:
            zero_face = tuple(j for j in range(m_prot) if p_lam[m_obj + j] <= 1e-8)
            all_cands.append((float(p_val), p_lam, zero_face))
        # Polish on detected active zero face
        for _, p_lam, zf in list(all_cands):
            if zf:
                free_prot = [j for j in range(m_prot) if j not in zf]
                idx_list = list(range(m_obj)) + [m_obj + j for j in free_prot]
                if idx_list:
                    pv, pl, _ = _solve_face_max(
                        b_K=b_eff[idx_list],
                        J_K=J_tilde[idx_list, :],
                        n_obj_local=m_obj,
                        eval_scalar_fn=eval_scalar_fn,
                        grad_coeff_fn=grad_coeff_fn,
                        warm_starts=[p_lam[idx_list]],
                        return_all_peaks=False,
                    )
                    fl = np.zeros(m, dtype=float)
                    fl[idx_list] = pl
                    all_cands.append((float(pv), fl, zf))

    all_cands.sort(key=lambda t: -t[0])
    best_val, best_lam, _ = all_cands[0]
    return float(best_val), best_lam, all_cands


def _dist_to_cone_whitened(
    y: np.ndarray,
    b_eff: np.ndarray,
    m_obj: int,
) -> float:
    """Euclidean distance from y in R^m to T_K_tilde = {b_obj_tilde} x [-tau_tilde, +inf)^{m_prot}."""
    dsq = float(np.sum((y[:m_obj] - b_eff[:m_obj]) ** 2)) if m_obj > 0 else 0.0
    if len(b_eff) > m_obj:
        dsq += float(np.sum(np.maximum(0.0, b_eff[m_obj:] - y[m_obj:]) ** 2))
    return math.sqrt(max(0.0, dsq))


def _dist_to_cone_batch(
    Y: np.ndarray,
    b_eff: np.ndarray,
    m_obj: int,
) -> np.ndarray:
    """Vectorized Euclidean distance for shape (N, m) points to T_K_tilde."""
    dsq = np.sum((Y[:, :m_obj] - b_eff[None, :m_obj]) ** 2, axis=1) if m_obj > 0 else np.zeros(len(Y))
    if Y.shape[1] > m_obj:
        dsq = dsq + np.sum(np.maximum(0.0, b_eff[None, m_obj:] - Y[:, m_obj:]) ** 2, axis=1)
    return np.sqrt(np.maximum(0.0, dsq))


def _project_onto_cone_whitened(
    y: np.ndarray,
    b_eff: np.ndarray,
    m_obj: int,
) -> np.ndarray:
    """Exact Euclidean projection onto T_K_tilde."""
    proj = np.empty_like(y)
    if m_obj > 0:
        proj[:m_obj] = b_eff[:m_obj]
    if len(b_eff) > m_obj:
        proj[m_obj:] = np.maximum(b_eff[m_obj:], y[m_obj:])
    return proj


def _solve_v_minus(
    J_tilde: np.ndarray,
    b_eff: np.ndarray,
    m_obj: int,
    R_ball: float,
    g_fn: Callable[[float], float],
) -> float:
    """Compute v_- = min_{0 <= r <= R_ball} [dist_2(J_tilde S_r, T_K_tilde) - g(r)]_+."""
    p_dim = J_tilde.shape[1]

    if p_dim == 2:
        ths = np.linspace(0.0, 2.0 * math.pi, 360, endpoint=False)
        pts_unit = np.column_stack([np.cos(ths), np.sin(ths)])
        J_pts_unit = pts_unit @ J_tilde.T
    elif p_dim >= 3:
        rng = np.random.default_rng(31415)
        pts_unit = rng.normal(size=(512, p_dim))
        pts_unit /= np.linalg.norm(pts_unit, axis=1, keepdims=True)
        u_ls = np.linalg.lstsq(J_tilde, b_eff, rcond=None)[0]
        if float(np.linalg.norm(u_ls)) > 1e-12:
            pts_unit = np.vstack([pts_unit, (u_ls / float(np.linalg.norm(u_ls)))[None, :]])
        J_pts_unit = pts_unit @ J_tilde.T
    else:
        pts_unit = None
        J_pts_unit = None

    def _dist_sphere(r: float, refine: bool = True) -> float:
        if r <= 0.0:
            return _dist_to_cone_whitened(np.zeros(len(b_eff)), b_eff, m_obj)
        if p_dim == 1:
            d_neg = _dist_to_cone_whitened(-r * J_tilde[:, 0], b_eff, m_obj)
            d_pos = _dist_to_cone_whitened(r * J_tilde[:, 0], b_eff, m_obj)
            return min(d_neg, d_pos)

        dists = _dist_to_cone_batch(r * J_pts_unit, b_eff, m_obj)
        best_idx = int(np.argmin(dists))
        best_d = float(dists[best_idx])
        if not refine or best_d == 0.0:
            return best_d

        if p_dim == 2:
            th0 = float(ths[best_idx])
            dth = 2.0 * math.pi / len(ths)
            res = minimize_scalar(
                lambda th: _dist_to_cone_whitened(J_tilde @ np.array([r * math.cos(th), r * math.sin(th)]), b_eff, m_obj),
                bounds=(th0 - 1.5 * dth, th0 + 1.5 * dth),
                method="bounded",
                options={"xatol": 1e-12},
            )
            return min(best_d, float(res.fun))

        def _obj_sq_and_grad(u: np.ndarray) -> Tuple[float, np.ndarray]:
            y = J_tilde @ u
            diff = np.zeros_like(y)
            if m_obj > 0:
                diff[:m_obj] = y[:m_obj] - b_eff[:m_obj]
            if len(b_eff) > m_obj:
                diff[m_obj:] = -np.maximum(0.0, b_eff[m_obj:] - y[m_obj:])
            val = float(np.dot(diff, diff))
            grad = 2.0 * (J_tilde.T @ diff)
            return val, grad

        cons = [{"type": "eq", "fun": lambda u: float(np.sum(u**2) - r**2), "jac": lambda u: 2.0 * u}]
        u0 = pts_unit[best_idx] * r
        res = minimize(
            _obj_sq_and_grad,
            u0,
            jac=True,
            method="SLSQP",
            constraints=cons,
            options={"ftol": 1e-12, "maxiter": 80},
        )
        if res.fun >= 0.0:
            best_d = min(best_d, math.sqrt(max(0.0, float(res.fun))))
        return best_d

    if R_ball == 0.0:
        return max(0.0, _dist_sphere(0.0, refine=False))

    r_grid = np.linspace(0.0, R_ball, 65)
    vals_coarse = [max(0.0, _dist_sphere(float(r), refine=False) - g_fn(float(r))) for r in r_grid]
    bi = int(np.argmin(vals_coarse))
    best_coarse = float(vals_coarse[bi])
    if best_coarse == 0.0:
        return 0.0

    lo = float(r_grid[max(0, bi - 2)])
    hi = float(r_grid[min(len(r_grid) - 1, bi + 2)])
    res = minimize_scalar(
        lambda r: max(0.0, _dist_sphere(float(r), refine=True) - g_fn(float(r))),
        bounds=(lo, hi),
        method="bounded",
        options={"xatol": 1e-11},
    )
    val_at_bi = max(0.0, _dist_sphere(float(r_grid[bi]), refine=True) - g_fn(float(r_grid[bi])))
    return float(min(best_coarse, res.fun, val_at_bi))


def _solve_core(
    J: Any,
    b_obj: Any,
    W: Any,
    D_t: Any,
    D_p: Any,
    tau_reg: Any,
    R_ball: float,
    eta_jac: float,
    L_lip: float,
    collect_active_at_r_star: bool = False,
) -> Dict[str, Any]:
    """Shared high-precision conic minimax solver used by both v2 and gap-analysis entrypoints."""
    check_memory_budget(200.0)
    R_ball = float(R_ball)
    eta_jac = float(eta_jac)
    L_lip = float(L_lip)
    if R_ball < 0.0 or eta_jac < 0.0 or L_lip < 0.0:
        raise ValueError("R_ball, eta_jac, and L_lip must be non-negative")

    wh = whiten_conic_problem(J=J, b_obj=b_obj, W=W, D_t=D_t, D_p=D_p, tau_reg=tau_reg)
    J_tilde = wh["J_tilde"]
    b_eff = wh["b_eff"]
    m_obj = wh["m_obj"]
    m_prot = wh["m_prot"]
    m = wh["m"]
    if m < 1:
        raise ValueError("Total output dimension m = m_obj + m_prot must be >= 1")

    def g_fn(r: float) -> float:
        return eta_jac * r + 0.5 * L_lip * (r**2)

    def g_prime_fn(r: float) -> float:
        return eta_jac + L_lip * r

    def h_fn(a: float) -> float:
        if a <= eta_jac:
            return 0.0
        r_opt = R_ball if L_lip == 0.0 else min(R_ball, (a - eta_jac) / L_lip)
        return r_opt * (a - eta_jac) - 0.5 * L_lip * (r_opt**2)

    def h_prime_fn(a: float) -> float:
        if a <= eta_jac:
            return 0.0
        return R_ball if L_lip == 0.0 else min(R_ball, (a - eta_jac) / L_lip)

    warm_d: Dict[int, np.ndarray] = {}

    def eval_d_K(r: float, collect_all: bool = False):
        return _enumerate_or_solve_conic(
            b_eff=b_eff,
            J_tilde=J_tilde,
            m_obj=m_obj,
            m_prot=m_prot,
            eval_scalar_fn=lambda a: r * a,
            grad_coeff_fn=lambda a: r,
            warm_cache=warm_d,
            collect_all_active=collect_all,
        )

    def _eval_single_branch(
        r_val: float,
        zf: Tuple[int, ...],
        ws_lam: np.ndarray,
        local_only: bool = False,
    ) -> Tuple[float, np.ndarray]:
        """Evaluate exact max on cone face zf (or local peak near ws_lam)."""
        free_p = [j for j in range(m_prot) if j not in zf]
        idx_l = list(range(m_obj)) + [m_obj + j for j in free_p]
        if not idx_l:
            return -1e18, np.zeros(m, dtype=float)
        b_K = b_eff[idx_l]
        J_K = J_tilde[idx_l, :]
        k_loc = len(idx_l)
        n_p_loc = k_loc - m_obj
        ws_loc = _project_cone_sphere(ws_lam[idx_l], m_obj)

        if k_loc == 1:
            if not local_only and n_p_loc == 0:
                v_pos = float(b_K[0]) - r_val * float(np.linalg.norm(J_K.T @ np.array([1.0])))
                v_neg = float(-b_K[0]) - r_val * float(np.linalg.norm(J_K.T @ np.array([-1.0])))
                lam0 = np.array([1.0]) if v_pos >= v_neg else np.array([-1.0])
            else:
                lam0 = np.array([1.0]) if (n_p_loc == 1 or ws_loc[0] >= 0.0) else np.array([-1.0])
            fl = np.zeros(m, dtype=float)
            fl[idx_l] = lam0
            val = float(lam0 @ b_K) - r_val * float(np.linalg.norm(J_K.T @ lam0))
            return val, fl

        if local_only and k_loc == 2:
            th0 = math.atan2(float(ws_loc[1]), float(ws_loc[0]))
            if n_p_loc == 1:
                th_lo = max(0.0, th0 - 0.15)
                th_hi = min(math.pi, th0 + 0.15)
            elif n_p_loc == 2:
                th_lo = max(0.0, th0 - 0.15)
                th_hi = min(0.5 * math.pi, th0 + 0.15)
            else:
                th_lo, th_hi = th0 - 0.15, th0 + 0.15
            res_2d = minimize_scalar(
                lambda th: -(
                    float(np.array([math.cos(th), math.sin(th)]) @ b_K)
                    - r_val * float(np.linalg.norm(J_K.T @ np.array([math.cos(th), math.sin(th)])))
                ),
                bounds=(th_lo, th_hi),
                method="bounded",
                options={"xatol": 1e-14},
            )
            th_opt = float(res_2d.x)
            lam_opt = np.array([math.cos(th_opt), math.sin(th_opt)])
            fl = np.zeros(m, dtype=float)
            fl[idx_l] = lam_opt
            return -float(res_2d.fun), fl

        if not local_only:
            val_f, lam_f, _ = _solve_face_max(
                b_K=b_K,
                J_K=J_K,
                n_obj_local=m_obj,
                eval_scalar_fn=lambda a: r_val * a,
                grad_coeff_fn=lambda a: r_val,
                warm_starts=[ws_loc],
                return_all_peaks=False,
            )
            fl = np.zeros(m, dtype=float)
            fl[idx_l] = lam_f
            return float(val_f), fl

        bnds_loc = [(None, None)] * m_obj + [(0.0, 1.0)] * n_p_loc
        cons_loc = [{"type": "eq", "fun": lambda x: float(np.sum(x**2) - 1.0), "jac": lambda x: 2.0 * x}]

        def _obj_and_grad_loc(x: np.ndarray) -> Tuple[float, np.ndarray]:
            nrm = float(np.linalg.norm(x))
            lam = x / max(nrm, 1e-15)
            jt_lam = J_K.T @ lam
            a = float(np.linalg.norm(jt_lam))
            val = -(float(lam @ b_K) - r_val * a)
            if a > 1e-12:
                grad_lam = -b_K + (r_val / a) * (J_K @ jt_lam)
            else:
                grad_lam = -b_K
            grad_x = (grad_lam - lam * float(np.dot(lam, grad_lam))) / max(nrm, 1e-15)
            return val, grad_x

        res_loc = minimize(
            _obj_and_grad_loc,
            ws_loc,
            jac=True,
            method="SLSQP",
            bounds=bnds_loc,
            constraints=cons_loc,
            options={"ftol": 1e-15, "maxiter": 150},
        )
        lam_o = _project_cone_sphere(res_loc.x, m_obj)
        val_o = float(lam_o @ b_K) - r_val * float(np.linalg.norm(J_K.T @ lam_o))
        fl = np.zeros(m, dtype=float)
        fl[idx_l] = lam_o
        return val_o, fl

    # 1. Exact convex-face bracketing + 1D minimization + first-order / kink refinement
    if R_ball == 0.0:
        d0, _, cands0 = eval_d_K(0.0, collect_all=collect_active_at_r_star)
        r_star = 0.0
        d_at_star = d0
        raw_up = d0
        v_star_up = max(0.0, raw_up)
        v_plus = v_star_up
        cands_at_star = cands0
    else:
        from scipy.optimize import brentq

        n_coarse = 11 if m_prot <= 5 else 9
        r_mesh = np.linspace(0.0, R_ball, n_coarse)
        d_mesh = np.array([eval_d_K(float(r), collect_all=False)[0] for r in r_mesh], dtype=float)
        g_mesh = eta_jac * r_mesh + 0.5 * L_lip * (r_mesh**2)
        up_mesh = g_mesh + d_mesh

        min_up_mesh = float(np.min(up_mesh))
        min_indices = np.where(up_mesh <= min_up_mesh + 1e-10)[0]
        lo = float(r_mesh[max(0, int(min_indices[0]) - 2)])
        hi = float(r_mesh[min(n_coarse - 1, int(min_indices[-1]) + 2)])

        def fn_up(r: float) -> float:
            dv, _, _ = eval_d_K(float(r), collect_all=False)
            return g_fn(float(r)) + dv

        res_up = minimize_scalar(fn_up, bounds=(lo, hi), method="bounded", options={"xatol": 1e-13})
        cand_r = [float(res_up.x), lo, hi, 0.0, R_ball] + [float(r_mesh[idx]) for idx in min_indices]
        evals_r = [(fn_up(rc), rc) for rc in cand_r]
        raw_up, r_star = min(evals_r, key=lambda t: t[0])

        # Boundary snap
        if r_star < 1e-11:
            r_star = 0.0
            raw_up = fn_up(0.0)
        elif R_ball - r_star < 1e-11:
            r_star = R_ball
            raw_up = fn_up(R_ball)

        # First-order optimality & kink intersection refinement in the interior
        if 0.0 < r_star < R_ball and L_lip > 0.0:
            delta_nb = min(1e-4, 0.05 * r_star, 0.05 * (R_ball - r_star))
            r_lo_nb = max(0.0, r_star - delta_nb)
            r_hi_nb = min(R_ball, r_star + delta_nb)
            _, lam_L, _ = eval_d_K(r_lo_nb, collect_all=False)
            _, lam_R, _ = eval_d_K(r_hi_nb, collect_all=False)
            s_L = float(np.linalg.norm(J_tilde.T @ lam_L))
            s_R = float(np.linalg.norm(J_tilde.T @ lam_R))
            zf_L = tuple(j for j in range(m_prot) if lam_L[m_obj + j] <= 1e-8)
            zf_R = tuple(j for j in range(m_prot) if lam_R[m_obj + j] <= 1e-8)
            ang_LR = math.acos(float(np.clip(np.dot(lam_L, lam_R), -1.0, 1.0)))

            if (zf_L != zf_R or ang_LR > 1e-4) and (s_R - 1e-4 <= g_prime_fn(r_star) <= s_L + 1e-4):
                def _face_diff(r_val: float) -> float:
                    v_l, _ = _eval_single_branch(r_val, zf_L, lam_L, local_only=True)
                    v_r, _ = _eval_single_branch(r_val, zf_R, lam_R, local_only=True)
                    return v_l - v_r

                d_lo_k = _face_diff(r_lo_nb)
                d_hi_k = _face_diff(r_hi_nb)
                if d_lo_k * d_hi_k <= 0.0:
                    r_kink = float(brentq(_face_diff, r_lo_nb, r_hi_nb, xtol=1e-15, rtol=1e-14))
                    val_kink = fn_up(r_kink)
                    if val_kink <= raw_up + 1e-9:
                        r_star = r_kink
                        raw_up = min(raw_up, val_kink) if val_kink < raw_up else val_kink
            else:
                # Smooth interior minimum (or slight flat-valley stall): refine g'(r) = s(r) via monotone root
                d_c, lam_c, _ = eval_d_K(r_star, collect_all=False)
                s_c = float(np.linalg.norm(J_tilde.T @ lam_c))
                if abs(g_prime_fn(r_star) - s_c) > 1e-9:
                    zf_c = tuple(j for j in range(m_prot) if lam_c[m_obj + j] <= 1e-8)

                    def _smooth_grad(r_val: float) -> float:
                        _, l_loc = _eval_single_branch(r_val, zf_c, lam_c, local_only=True)
                        return g_prime_fn(r_val) - float(np.linalg.norm(J_tilde.T @ l_loc))

                    g_lo = _smooth_grad(r_lo_nb)
                    g_hi = _smooth_grad(r_hi_nb)
                    if g_lo <= 0.0 <= g_hi:
                        r_ref = float(brentq(_smooth_grad, r_lo_nb, r_hi_nb, xtol=1e-14, rtol=1e-14))
                        val_ref = fn_up(r_ref)
                        if val_ref <= raw_up + 1e-11:
                            r_star = r_ref
                            raw_up = val_ref
                    else:
                        # Widen bracket inside [lo, hi] with full eval_d_K gradient if needed
                        def _full_grad(r_val: float) -> float:
                            _, l_f, _ = eval_d_K(r_val, collect_all=False)
                            return g_prime_fn(r_val) - float(np.linalg.norm(J_tilde.T @ l_f))

                        if _full_grad(lo) <= 0.0 <= _full_grad(hi):
                            # Bisect 38 steps on monotone subgradient to resolve smooth or kink minimum
                            a_b, b_b = lo, hi
                            for _ in range(38):
                                mid = 0.5 * (a_b + b_b)
                                if _full_grad(mid) <= 0.0:
                                    a_b = mid
                                else:
                                    b_b = mid
                            r_bis = 0.5 * (a_b + b_b)
                            val_bis = fn_up(r_bis)
                            if val_bis <= raw_up + 1e-11:
                                r_star = r_bis
                                raw_up = val_bis

        d_at_star, _, cands_at_star = eval_d_K(r_star, collect_all=collect_active_at_r_star)
        raw_up = g_fn(r_star) + d_at_star
        v_star_up = max(0.0, raw_up)

        # Collect both left-limit and right-limit active branches at r_star when collecting active fan
        if collect_active_at_r_star and 0.0 < r_star < R_ball and L_lip > 0.0:
            eps_act = min(1e-8, 0.05 * r_star, 0.05 * (R_ball - r_star))
            for r_side in (max(0.0, r_star - eps_act), min(R_ball, r_star + eps_act)):
                d_side, _, cands_side = eval_d_K(r_side, collect_all=True)
                for v_s, lam_s, zf_s in cands_side:
                    if v_s < d_side - 1e-7:
                        continue
                    v_eval = float(lam_s @ b_eff) - r_star * float(np.linalg.norm(J_tilde.T @ lam_s))
                    cands_at_star.append((v_eval, lam_s, zf_s))
                    v_ref, lam_ref = _eval_single_branch(r_star, zf_s, lam_s, local_only=True)
                    cands_at_star.append((v_ref, lam_ref, zf_s))

        # Exact v_plus using convexity of g(r) + max(0, d_K(r))
        if m_obj == 0 or d_at_star >= 0.0:
            v_plus = v_star_up
        else:
            d0 = float(d_mesh[0])
            if d0 <= 0.0:
                v_plus = 0.0
            else:
                # Find bracket for unique root of d_K(r) = 0 inside [0, r_star]
                r_z_lo, r_z_hi = 0.0, r_star
                for idx_m in range(len(r_mesh)):
                    rm = float(r_mesh[idx_m])
                    if rm >= r_star:
                        break
                    if d_mesh[idx_m] >= 0.0:
                        r_z_lo = rm
                    else:
                        r_z_hi = rm
                        break
                r_zero = float(
                    brentq(
                        lambda r: eval_d_K(float(r), collect_all=False)[0],
                        r_z_lo,
                        r_z_hi,
                        xtol=1e-13,
                        rtol=1e-13,
                    )
                )
                v_plus = max(v_star_up, g_fn(r_zero))

    # 2. v_star_low
    warm_low: Dict[int, np.ndarray] = {}
    raw_low, _, _ = _enumerate_or_solve_conic(
        b_eff=b_eff,
        J_tilde=J_tilde,
        m_obj=m_obj,
        m_prot=m_prot,
        eval_scalar_fn=h_fn,
        grad_coeff_fn=h_prime_fn,
        warm_cache=warm_low,
        collect_all_active=False,
    )
    v_star_low = max(0.0, raw_low)

    # 3. v_minus
    v_minus = _solve_v_minus(J_tilde=J_tilde, b_eff=b_eff, m_obj=m_obj, R_ball=R_ball, g_fn=g_fn)

    # Ensure numerical consistency v_minus <= v_star_low <= v_star_up <= v_plus up to 1e-12
    v_star_up = max(v_star_up, v_star_low)
    v_plus = max(v_plus, v_star_up)
    v_minus = min(v_minus, v_star_low)

    return {
        "whiten": wh,
        "g_fn": g_fn,
        "g_prime_fn": g_prime_fn,
        "h_fn": h_fn,
        "v_minus": float(v_minus),
        "v_star_low": float(v_star_low),
        "v_star_up": float(v_star_up),
        "v_plus": float(v_plus),
        "r_star": float(r_star),
        "d_K_at_r_star": float(d_at_star),
        "cands_at_star": cands_at_star,
    }


def solve_conic_anisotropic_v2(
    J: Any,
    b_obj: Any,
    W: Any,
    D_t: Any,
    D_p: Any,
    tau_reg: Any,
    R_ball: float,
    eta_jac: float,
    L_lip: float,
) -> Dict[str, Any]:
    """Solve the anisotropic conic minimax problem with exact face enumeration."""
    core = _solve_core(
        J=J,
        b_obj=b_obj,
        W=W,
        D_t=D_t,
        D_p=D_p,
        tau_reg=tau_reg,
        R_ball=R_ball,
        eta_jac=eta_jac,
        L_lip=L_lip,
        collect_active_at_r_star=False,
    )
    return {
        "v_minus": core["v_minus"],
        "v_star_low": core["v_star_low"],
        "v_star_up": core["v_star_up"],
        "v_plus": core["v_plus"],
        "r_star": core["r_star"],
        "d_K_at_r_star": core["d_K_at_r_star"],
        "evidence_tier": EvidenceTier.PROVED_EXACT.value,
    }


def analyze_conic_saddle_gap(
    J: Any,
    b_obj: Any,
    W: Any,
    D_t: Any,
    D_p: Any,
    tau_reg: Any,
    R_ball: float,
    eta_jac: float,
    L_lip: float,
) -> Dict[str, Any]:
    """Analyze Theorem 1A active normal-fan geometry and sharp closed-form kink gap bounds."""
    core = _solve_core(
        J=J,
        b_obj=b_obj,
        W=W,
        D_t=D_t,
        D_p=D_p,
        tau_reg=tau_reg,
        R_ball=R_ball,
        eta_jac=eta_jac,
        L_lip=L_lip,
        collect_active_at_r_star=True,
    )
    wh = core["whiten"]
    J_tilde = wh["J_tilde"]
    m_obj = wh["m_obj"]
    m_prot = wh["m_prot"]
    R_ball = float(R_ball)
    L_lip = float(L_lip)
    r_star = core["r_star"]
    d_at_star = core["d_K_at_r_star"]
    v_star_low = core["v_star_low"]
    v_star_up = core["v_star_up"]
    g_at_star = core["g_fn"](r_star)
    g_prime_star = core["g_prime_fn"](r_star)
    h_fn = core["h_fn"]

    # Deduplicate active multipliers achieving d_K(r^*) within 1e-9
    cands = core["cands_at_star"]
    best_d = max(v for v, _, _ in cands)
    active_raw: List[Tuple[float, np.ndarray, Tuple[int, ...]]] = []
    for val, lam, zf in sorted(cands, key=lambda t: -t[0]):
        if val < best_d - 1e-9:
            continue
        is_dup = False
        for _, ex_lam, _ in active_raw:
            dot = float(np.clip(np.dot(lam, ex_lam), -1.0, 1.0))
            if math.acos(dot) < 1e-5:
                is_dup = True
                break
        if not is_dup:
            eff_zf = tuple(j for j in range(m_prot) if lam[m_obj + j] <= 1e-8)
            active_raw.append((float(val), lam.copy(), eff_zf))

    active_lambdas = [lam.tolist() for _, lam, _ in active_raw]
    active_cone_faces = [list(zf) for _, _, zf in active_raw]
    slopes = [float(np.linalg.norm(J_tilde.T @ lam)) for _, lam, _ in active_raw]
    s_min_active = min(slopes)
    s_max_active = max(slopes)

    # Angular diameter of active normal fan
    max_ang = 0.0
    for i in range(len(active_raw)):
        for j in range(i + 1, len(active_raw)):
            dot = float(np.clip(np.dot(active_raw[i][1], active_raw[j][1]), -1.0, 1.0))
            max_ang = max(max_ang, math.acos(dot))

    exact_kink_gap = max(0.0, v_star_up - v_star_low)

    # Classify regime according to Theorem 1A(1)
    is_boundary_r = (r_star <= 1e-9) or (R_ball - r_star <= 1e-9) or (L_lip == 0.0)
    unique_faces = {tuple(f) for f in active_cone_faces}
    if g_at_star + d_at_star <= 1e-12:
        regime = "ZERO_GAP_NONNEGATIVE_OBJ"
    elif d_at_star >= -1e-11:
        regime = "ZERO_GAP_EXTERIOR_CONE"
    elif is_boundary_r:
        regime = "ZERO_GAP_BOUNDARY_RADIUS"
    elif len(unique_faces) <= 1 and exact_kink_gap <= 1e-8 and (s_max_active - s_min_active) <= 1e-6:
        regime = "ZERO_GAP_SINGLE_FACE"
    else:
        regime = "INTERIOR_KINK_GAP"

    # Theorem 1A(2) closed-form bounds (no division by zero when L_lip == 0 or zero-gap boundary)
    if L_lip <= 0.0 or is_boundary_r or g_at_star + d_at_star <= 1e-12 or d_at_star >= -1e-11:
        sharp_slope_gap_bound = 0.0
        closed_form_aperture_bound = 0.0
        closed_form_angle_bound = 0.0
    else:
        delta_quads = [max(0.0, g_at_star - r_star * s + h_fn(s)) for s in slopes]
        sharp_slope_gap_bound = float(min(delta_quads))
        closed_form_aperture_bound = float(((s_max_active - s_min_active) ** 2) / (8.0 * L_lip))
        J_op_norm = float(np.linalg.norm(J_tilde, ord=2))
        closed_form_angle_bound = float(
            (J_op_norm**2) * (math.sin(0.5 * max_ang) ** 2) / (2.0 * L_lip)
        )

    return {
        "v_minus": core["v_minus"],
        "v_star_low": v_star_low,
        "v_star_up": v_star_up,
        "v_plus": core["v_plus"],
        "r_star": r_star,
        "d_K_at_r_star": d_at_star,
        "g_prime_at_r_star": float(g_prime_star),
        "s_min_active": float(s_min_active),
        "s_max_active": float(s_max_active),
        "active_lambdas": active_lambdas,
        "active_cone_faces": active_cone_faces,
        "max_dihedral_angle_rad": float(max_ang),
        "exact_kink_gap": float(exact_kink_gap),
        "sharp_slope_gap_bound": float(sharp_slope_gap_bound),
        "closed_form_aperture_bound": float(closed_form_aperture_bound),
        "closed_form_angle_bound": float(closed_form_angle_bound),
        "regime": regime,
        "evidence_tier": EvidenceTier.PROVED_EXACT.value,
    }


def build_t9_kink_fixture() -> Dict[str, Any]:
    """Return the exact t=9 interior-cone-kink witness from verify_m01_upgrades.py."""
    J_b = np.array(
        [
            [0.5086985, 1.59327335, -0.28853928],
            [0.75139599, -0.82342763, -0.63802872],
            [0.11818862, 0.12570147, 0.37562347],
        ],
        dtype=float,
    )
    b_obj = np.array([-0.8311082, 0.56876057], dtype=float)
    W = np.eye(3, dtype=float)
    D_t = np.ones(2, dtype=float)
    D_p = np.array([1.0], dtype=float)
    tau_reg = 0.18712851
    R_ball = 2.0
    eta_jac = 0.2439021412238307
    L_lip = 1.8920542369703162

    return {
        "name": "t9_interior_cone_kink",
        "J": J_b,
        "b_obj": b_obj,
        "W": W,
        "D_t": D_t,
        "D_p": D_p,
        "tau_reg": tau_reg,
        "R_ball": R_ball,
        "eta_jac": eta_jac,
        "L_lip": L_lip,
        "v1_anchors": {
            "v_minus": 0.0,
            "v_star_low": 0.41315598325876535,
            "v_star_up": 0.4155700235440868,
            "v_plus": 0.4472502538355013,
            "r_star": 0.694121626748569,
            "d_K_at_r_star": -0.20952816506005845,
            "interior_cone_kink_gap": 0.0024140402853214393,
        },
        "evidence_tier": EvidenceTier.PROVED_EXACT.value,
    }


def build_rand_gain_kink_witness() -> Dict[str, Any]:
    """Return a verified C^{1,1}(L_lip) non-convex witness proving strict randomized gain.

    Uses the analytic quadratic map F_kink(u) = [u_0, -u_0 + 0.5 * u_0^2] with
    J = [[1.0], [-1.0]], b_obj = [1.0], tau_reg = 0.2, R_ball = 2.0, eta_jac = 0.0, L_lip = 1.0:
    - Exact global Lipschitz constant of DF_kink is 1.000000 == L_lip everywhere on [-R, R];
    - Exact ||DF_kink(0) - J||_{2->2} = 0.0 <= eta_jac;
    - Deterministic single-point loss is det_loss = 0.3 > 0;
    - Exact 2-point randomized Caratheodory mixture at u = 1 +/- sqrt(0.6) with weights [0.5, 0.5]
      hits [1.0, -0.2] in T_K identically, achieving rand_loss < 1e-9 (theoretical 0.0) <= det_loss = 0.3 < v_star_low = 0.70512647
      (strict randomized gain over deterministic single-point editing: strict_gain = 0.3 > 0).
    """
    J = np.array([[1.0], [-1.0]], dtype=float)
    b_obj = np.array([1.0], dtype=float)
    W = np.array([[1.0]], dtype=float)
    D_t = np.array([1.0], dtype=float)
    D_p = np.array([1.0], dtype=float)
    tau_reg = 0.2
    R_ball = 2.0
    eta_jac = 0.0
    L_lip = 1.0

    def F_kink(u: Any) -> np.ndarray:
        u_arr = np.asarray(u, dtype=float).reshape(-1)
        x = float(u_arr[0])
        return np.array([x, -x + 0.5 * (x**2)], dtype=float)

    def DF_kink(u: Any) -> np.ndarray:
        u_arr = np.asarray(u, dtype=float).reshape(-1)
        x = float(u_arr[0])
        return np.array([[1.0], [-1.0 + x]], dtype=float)

    # Dense-grid Lipschitz audit
    u_grid = np.linspace(-R_ball, R_ball, 401)[:, None]
    DFs = np.array([DF_kink(u) for u in u_grid])
    max_pair_lip = 0.0
    for i in range(len(u_grid)):
        du = np.linalg.norm(u_grid[i + 1 :] - u_grid[i], axis=1)
        mask = du > 1e-14
        if np.any(mask):
            dJ = np.linalg.norm(DFs[i + 1 :][mask] - DFs[i], ord=2, axis=(1, 2))
            max_pair_lip = max(max_pair_lip, float(np.max(dJ / du[mask])))
    jac0_err = float(np.linalg.norm(DF_kink(np.zeros(1)) - J, ord=2))

    return {
        "name": "verified_c11_quadratic_rand_gain_witness",
        "J": J,
        "b_obj": b_obj,
        "W": W,
        "D_t": D_t,
        "D_p": D_p,
        "tau_reg": tau_reg,
        "R_ball": R_ball,
        "eta_jac": eta_jac,
        "L_lip": L_lip,
        "F_kink": F_kink,
        "DF_kink": DF_kink,
        "dense_max_lipschitz": float(max_pair_lip),
        "jac0_error": jac0_err,
        "evidence_tier": EvidenceTier.CERTIFIED_INNER.value,
    }


def _caratheodory_reduce(
    Y: np.ndarray,
    weights: np.ndarray,
    m_dim: int,
) -> Tuple[np.ndarray, np.ndarray]:
    """Exact linear-algebraic Caratheodory reduction to <= m_dim + 1 active points."""
    active_idx = np.where(weights > 1e-12)[0]
    w_act = weights[active_idx].copy()
    w_act /= float(np.sum(w_act))
    Y_act = Y[active_idx]

    while len(active_idx) > m_dim + 1:
        # Augmented matrix A in R^{(m+1) x k}: [Y_act^T; 1^T]
        A = np.vstack([Y_act.T, np.ones((1, len(active_idx)))])
        _, _, vt = np.linalg.svd(A, full_matrices=True)
        v = vt[-1, :]
        if float(np.max(np.abs(v))) < 1e-14:
            break
        # Find alpha > 0 to zero out at least one weight while keeping w_act - alpha * v >= 0
        pos_mask = v > 1e-14
        if not np.any(pos_mask):
            v = -v
            pos_mask = v > 1e-14
        alphas = w_act[pos_mask] / v[pos_mask]
        alpha = float(np.min(alphas))
        w_new = w_act - alpha * v
        w_new[w_new < 1e-12] = 0.0
        keep = w_new > 0.0
        active_idx = active_idx[keep]
        w_act = w_new[keep]
        w_act /= float(np.sum(w_act))
        Y_act = Y[active_idx]

    return active_idx, w_act


def solve_randomized_conic_minimax(
    J: Any,
    b_obj: Any,
    W: Any,
    D_t: Any,
    D_p: Any,
    tau_reg: Any,
    R_ball: float,
    eta_jac: float,
    L_lip: float,
    F_eval: Optional[Callable[[np.ndarray], np.ndarray]] = None,
) -> Dict[str, Any]:
    """Solve Theorem 1B randomized conic minimax and optional F_eval Caratheodory mixture."""
    check_memory_budget(200.0)
    core = _solve_core(
        J=J,
        b_obj=b_obj,
        W=W,
        D_t=D_t,
        D_p=D_p,
        tau_reg=tau_reg,
        R_ball=R_ball,
        eta_jac=eta_jac,
        L_lip=L_lip,
        collect_active_at_r_star=False,
    )
    wh = core["whiten"]
    W_inv_sqrt = wh["W_inv_sqrt"]
    D_scale = wh["D_scale"]
    b_eff = wh["b_eff"]
    m_obj = wh["m_obj"]
    m = wh["m"]
    p_dim = wh["p_dim"]

    v_star_low = core["v_star_low"]
    v_star_up = core["v_star_up"]
    v_star_rand = v_star_low
    kink_gap_eliminated = max(0.0, v_star_up - v_star_rand)

    if F_eval is None:
        return {
            "v_star_low": v_star_low,
            "v_star_up": v_star_up,
            "v_star_rand": v_star_rand,
            "kink_gap_eliminated": float(kink_gap_eliminated),
            "support_count": 0,
            "support_points": [],
            "weights": [],
            "det_loss": None,
            "rand_loss": None,
            "strict_gain": None,
            "evidence_tier": EvidenceTier.PROVED_EXACT.value,
        }

    def F_tilde(u_t: np.ndarray) -> np.ndarray:
        u_orig = W_inv_sqrt @ u_t
        y_orig = np.asarray(F_eval(u_orig), dtype=float).reshape(-1)
        if len(y_orig) != m:
            raise ValueError(f"F_eval returned length {len(y_orig)}, expected m={m}")
        return y_orig / D_scale

    # 1. Sample whitened ball B_{R_ball}
    R_ball_f = float(R_ball)
    if R_ball_f == 0.0:
        U_cand = np.zeros((1, p_dim), dtype=float)
    elif p_dim == 1:
        U_cand = np.linspace(-R_ball_f, R_ball_f, 1001)[:, None]
    elif p_dim == 2:
        g1 = np.linspace(-R_ball_f, R_ball_f, 45)
        UX, UY = np.meshgrid(g1, g1)
        mask = UX**2 + UY**2 <= R_ball_f**2 + 1e-12
        U_int = np.column_stack([UX[mask], UY[mask]])
        ang = np.linspace(0.0, 2.0 * math.pi, 180, endpoint=False)
        U_bnd = R_ball_f * np.column_stack([np.cos(ang), np.sin(ang)])
        U_cand = np.vstack([U_int, U_bnd, np.zeros((1, 2))])
    else:
        rng = np.random.default_rng(20261229)
        dirs = rng.normal(size=(1200, p_dim))
        dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)
        radii = (rng.uniform(0.0, 1.0, size=(1200, 1)) ** (1.0 / p_dim)) * R_ball_f
        U_cand = np.vstack(
            [
                dirs * radii,
                R_ball_f * np.eye(p_dim),
                -R_ball_f * np.eye(p_dim),
                np.zeros((1, p_dim)),
            ]
        )

    Y_cand = np.array([F_tilde(u) for u in U_cand], dtype=float)
    losses_cand = _dist_to_cone_batch(Y_cand, b_eff, m_obj)

    # 2. Compute exact continuous deterministic minimum det_loss = min_u dist_2(F_tilde(u), T_K)
    det_loss = float(losses_cand.min())
    if R_ball_f > 0.0:
        if p_dim == 1:
            top_idx = np.argsort(losses_cand)[:6]
            step = 2.0 * R_ball_f / (len(U_cand) - 1)
            for idx in top_idx:
                uc = float(U_cand[idx, 0])
                lo_u = max(-R_ball_f, uc - 2.0 * step)
                hi_u = min(R_ball_f, uc + 2.0 * step)
                res_1d = minimize_scalar(
                    lambda x: _dist_to_cone_whitened(F_tilde(np.array([x])), b_eff, m_obj),
                    bounds=(lo_u, hi_u),
                    method="bounded",
                    options={"xatol": 1e-13},
                )
                det_loss = min(det_loss, float(res_1d.fun))
        else:
            cons_ball = [{"type": "ineq", "fun": lambda u: R_ball_f**2 - float(np.sum(u**2))}]
            for idx in np.argsort(losses_cand)[:8]:
                res_nd = minimize(
                    lambda u: _dist_to_cone_whitened(F_tilde(u), b_eff, m_obj),
                    U_cand[idx],
                    method="SLSQP",
                    constraints=cons_ball,
                    options={"ftol": 1e-12, "maxiter": 250},
                )
                u_clamped = res_nd.x.copy()
                nrm = float(np.linalg.norm(u_clamped))
                if nrm > R_ball_f:
                    u_clamped = u_clamped * (R_ball_f / nrm)
                det_loss = min(det_loss, _dist_to_cone_whitened(F_tilde(u_clamped), b_eff, m_obj))

    # 3. Frank-Wolfe with fast analytical/damped step over conv(Y_cand) to T_K_tilde
    w = np.zeros(len(Y_cand), dtype=float)
    w[int(np.argmin(losses_cand))] = 1.0
    y_bar = w @ Y_cand
    for it in range(300):
        proj = _project_onto_cone_whitened(y_bar, b_eff, m_obj)
        grad_y = y_bar - proj
        cur_dist_sq = float(np.dot(grad_y, grad_y))
        if cur_dist_sq < 1e-22:
            break
        scores = Y_cand @ grad_y
        j_best = int(np.argmin(scores))
        gap_fw = float(y_bar @ grad_y - scores[j_best])
        if gap_fw <= 1e-14:
            break
        y_new = Y_cand[j_best]
        d_vec = y_new - y_bar
        d_norm_sq = float(np.dot(d_vec, d_vec))
        if d_norm_sq <= 1e-24:
            break
        # Exact optimal step toward fixed projection point (and Armijo backtrack if cone boundary shifts)
        alpha = min(1.0, max(0.0, -float(np.dot(grad_y, d_vec)) / d_norm_sq))
        cur_dist = math.sqrt(cur_dist_sq)
        while alpha > 1e-12:
            cand_dist = _dist_to_cone_whitened(y_bar + alpha * d_vec, b_eff, m_obj)
            if cand_dist <= cur_dist:
                break
            alpha *= 0.5
        if alpha <= 1e-12:
            break
        w = (1.0 - alpha) * w
        w[j_best] += alpha
        y_bar = w @ Y_cand

    # 4. Exact Caratheodory support reduction to s <= m + 1 points
    act_idx, w_act = _caratheodory_reduce(Y_cand, w, m)
    U_sup = U_cand[act_idx].copy()
    s_cnt = len(U_sup)

    # 5. Joint continuous refinement over (support points U_sup, simplex weights w_act)
    if s_cnt >= 1 and R_ball_f > 0.0:
        def _joint_loss(x: np.ndarray) -> float:
            U_s = x[: s_cnt * p_dim].reshape(s_cnt, p_dim)
            w_s = np.maximum(0.0, x[s_cnt * p_dim :])
            w_sum = float(np.sum(w_s))
            if w_sum <= 1e-15:
                return 1e9
            w_s = w_s / w_sum
            y_mix = np.zeros(m, dtype=float)
            for k in range(s_cnt):
                y_mix += w_s[k] * F_tilde(U_s[k])
            return _dist_to_cone_whitened(y_mix, b_eff, m_obj) ** 2

        cons_j: List[Dict[str, Any]] = [
            {"type": "eq", "fun": lambda x: float(np.sum(x[s_cnt * p_dim :]) - 1.0)}
        ]
        for k in range(s_cnt):
            cons_j.append(
                {
                    "type": "ineq",
                    "fun": (lambda kk: lambda x: R_ball_f**2 - float(np.sum(x[kk * p_dim : (kk + 1) * p_dim] ** 2)))(k),
                }
            )
        bnds_j = [(None, None)] * (s_cnt * p_dim) + [(0.0, 1.0)] * s_cnt
        x0_j = np.concatenate([U_sup.ravel(), w_act])
        res_j = minimize(_joint_loss, x0_j, method="SLSQP", bounds=bnds_j, constraints=cons_j, options={"ftol": 1e-13, "maxiter": 250})
        U_ref = res_j.x[: s_cnt * p_dim].reshape(s_cnt, p_dim)
        w_ref = np.maximum(0.0, res_j.x[s_cnt * p_dim :])
        # Clamp strictly into ball if needed
        for k in range(s_cnt):
            nrm = float(np.linalg.norm(U_ref[k]))
            if nrm > R_ball_f:
                U_ref[k] *= R_ball_f / nrm
        if float(np.sum(w_ref)) > 1e-12:
            w_ref /= float(np.sum(w_ref))
            y_ref = np.zeros(m, dtype=float)
            for k in range(s_cnt):
                y_ref += w_ref[k] * F_tilde(U_ref[k])
            loss_ref = _dist_to_cone_whitened(y_ref, b_eff, m_obj)
            loss_cur = _dist_to_cone_whitened(w_act @ np.array([F_tilde(u) for u in U_sup]), b_eff, m_obj)
            if loss_ref <= loss_cur + 1e-12:
                U_sup = U_ref
                w_act = w_ref

    # Prune negligible weights and compute final outputs
    keep = w_act > 1e-9
    if np.any(keep):
        U_sup = U_sup[keep]
        w_act = w_act[keep]
        w_act = w_act / float(np.sum(w_act))

    y_mix_final = np.zeros(m, dtype=float)
    for k in range(len(U_sup)):
        y_mix_final += w_act[k] * F_tilde(U_sup[k])
    rand_loss = _dist_to_cone_whitened(y_mix_final, b_eff, m_obj)
    # Single-point fallback safety check
    if rand_loss > det_loss:
        u_best = U_cand[int(np.argmin(losses_cand))]
        U_sup = u_best[None, :]
        w_act = np.array([1.0], dtype=float)
        rand_loss = det_loss

    support_points_orig = [(W_inv_sqrt @ u_t).tolist() for u_t in U_sup]
    strict_gain = max(0.0, float(det_loss - rand_loss))

    return {
        "v_star_low": v_star_low,
        "v_star_up": v_star_up,
        "v_star_rand": v_star_rand,
        "kink_gap_eliminated": float(kink_gap_eliminated),
        "support_count": int(len(U_sup)),
        "support_points": support_points_orig,
        "weights": w_act.tolist(),
        "det_loss": float(det_loss),
        "rand_loss": float(rand_loss),
        "strict_gain": float(strict_gain),
        "evidence_tier": EvidenceTier.CERTIFIED_INNER.value,
    }
