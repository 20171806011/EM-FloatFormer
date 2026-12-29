"""Track 2: Joint Vector-Valued C^{1,1} Matrix-PEP Interpolation & Pure-NumPy SDP Dual Certification.

Implements SPEC.md §2.2 and §3.2 (`track2_matrix_pep.py`):
- `solve_scalar_outer_pep_envelope`: Direction-wise scalar C^{1,1}(L_lip) PEP outer envelope.
- `solve_joint_matrix_pep`: Pure linear SDP formulation via anchor Schur LMIs,
  Kirszbraun operator-norm smoothness LMIs, and coupled vector Baillon-Haddad S-lemma LMIs,
  solved via a pure-NumPy/SciPy Batched-Cholesky Log-Barrier Interior-Point Solver
  (with Ruiz-equilibrated Batched-Eigh ADMM fallback for Slater-degenerate boundaries)
  and an exact PSD-projected dual certificate evaluator (`dual_cert_bound`).
- `compare_matrix_vs_scalar_pep`: Benchmarks m in {2, 3, 4} (N >= 3), verifies C^{1,1}
  vector map soundness, m=1 / M=2 exact tightness (`PROVED_EXACT`), and the explicit
  p_dim=1, m=2 pairwise non-tightness counterexample (`CERTIFIED_OUTER`).
"""
from __future__ import annotations

import math
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.linalg import cho_factor, cho_solve
from scipy.optimize import minimize
from scipy.spatial import ConvexHull

try:
    from .common import EvidenceTier, check_memory_budget, json_sanitize
except ImportError:  # pragma: no cover - direct script fallback
    from m01_v2.common import EvidenceTier, check_memory_budget, json_sanitize


# ---------------------------------------------------------------------------
# Input Normalization & Vectorized Batched Symmetric Mapping Helpers
# ---------------------------------------------------------------------------
def _normalize_inputs(
    u_obs: Any,
    F_hat: Any,
    eps_obs: Any,
    J_hat: Any,
    eta_obs: Any,
    L_lip: float,
    u_query: Any,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, float, np.ndarray]:
    """Normalize input arrays to canonical shapes:
    u_obs: (N, p_dim), F_hat: (N, m), eps_obs: (N,), J_hat: (N, m, p_dim),
    eta_obs: (N,), u_query: (p_dim,).
    """
    u_obs_arr = np.asarray(u_obs, dtype=float)
    if u_obs_arr.ndim == 1:
        u_obs_arr = u_obs_arr[:, None]
    elif u_obs_arr.ndim != 2:
        raise ValueError(f"u_obs must be 1D or 2D, got shape {u_obs_arr.shape}")
    N, p_dim = int(u_obs_arr.shape[0]), int(u_obs_arr.shape[1])
    if N < 1 or p_dim < 1:
        raise ValueError(f"Need N >= 1 and p_dim >= 1, got N={N}, p_dim={p_dim}")

    u_q_arr = np.asarray(u_query, dtype=float).reshape(-1)
    if u_q_arr.shape[0] != p_dim:
        raise ValueError(f"u_query length {u_q_arr.shape[0]} != p_dim={p_dim}")

    F_arr = np.asarray(F_hat, dtype=float)
    if F_arr.ndim == 1:
        if F_arr.shape[0] != N:
            raise ValueError(f"1D F_hat length {F_arr.shape[0]} != N={N}")
        F_arr = F_arr[:, None]
    elif F_arr.ndim != 2 or F_arr.shape[0] != N:
        raise ValueError(f"F_hat must have shape ({N}, m), got {F_arr.shape}")
    m = int(F_arr.shape[1])
    if m < 1:
        raise ValueError(f"Need m >= 1, got m={m}")

    J_arr = np.asarray(J_hat, dtype=float)
    if J_arr.ndim == 1:
        if m == 1 and p_dim == 1 and J_arr.shape[0] == N:
            J_arr = J_arr.reshape(N, 1, 1)
        else:
            raise ValueError(f"1D J_hat incompatible with (N={N}, m={m}, p_dim={p_dim})")
    elif J_arr.ndim == 2:
        if m == 1 and J_arr.shape == (N, p_dim):
            J_arr = J_arr.reshape(N, 1, p_dim)
        elif p_dim == 1 and J_arr.shape == (N, m):
            J_arr = J_arr.reshape(N, m, 1)
        else:
            raise ValueError(f"2D J_hat shape {J_arr.shape} incompatible with (N={N}, m={m}, p_dim={p_dim})")
    elif J_arr.ndim != 3 or J_arr.shape != (N, m, p_dim):
        raise ValueError(f"J_hat must have shape ({N}, {m}, {p_dim}), got {J_arr.shape}")

    eps_arr = np.asarray(eps_obs, dtype=float)
    if eps_arr.ndim == 0:
        eps_arr = np.full(N, float(eps_arr), dtype=float)
    else:
        eps_arr = eps_arr.reshape(-1)
    if eps_arr.shape[0] != N or np.any(eps_arr < 0.0):
        raise ValueError("eps_obs must be non-negative of length N")

    eta_arr = np.asarray(eta_obs, dtype=float)
    if eta_arr.ndim == 0:
        eta_arr = np.full(N, float(eta_arr), dtype=float)
    else:
        eta_arr = eta_arr.reshape(-1)
    if eta_arr.shape[0] != N or np.any(eta_arr < 0.0):
        raise ValueError("eta_obs must be non-negative of length N")

    L_val = float(L_lip)
    if not math.isfinite(L_val) or L_val < 0.0:
        raise ValueError(f"L_lip must be finite and >= 0, got {L_val}")

    return u_obs_arr, F_arr, eps_arr, J_arr, eta_arr, L_val, u_q_arr


class _SymIndexer:
    """Precomputed isometric svec/smat mapping for symmetric matrices of size d, supporting batches."""

    __slots__ = ("d", "sdim", "tri_r", "tri_c", "scale", "inv_scale")

    def __init__(self, d: int) -> None:
        self.d = d
        self.sdim = d * (d + 1) // 2
        r, c = np.triu_indices(d)
        self.tri_r = r
        self.tri_c = c
        sc = np.where(r == c, 1.0, math.sqrt(2.0))
        self.scale = sc
        self.inv_scale = 1.0 / sc

    def svec(self, mat: np.ndarray) -> np.ndarray:
        return mat[..., self.tri_r, self.tri_c] * self.scale

    def smat(self, vec: np.ndarray) -> np.ndarray:
        batch_shape = vec.shape[:-1]
        out = np.zeros(batch_shape + (self.d, self.d), dtype=float)
        vals = vec * self.inv_scale
        out[..., self.tri_r, self.tri_c] = vals
        out[..., self.tri_c, self.tri_r] = vals
        return out


_SYM_CACHE: Dict[int, _SymIndexer] = {}


def _get_sym(d: int) -> _SymIndexer:
    if d not in _SYM_CACHE:
        _SYM_CACHE[d] = _SymIndexer(d)
    return _SYM_CACHE[d]


def _default_unit_directions(m: int, n_sphere: int | None = None) -> np.ndarray:
    """Generate compact deterministic unit directions on S^{m-1} forming a symmetric covering polytope."""
    if m == 1:
        return np.array([[1.0], [-1.0]], dtype=float)

    dirs: List[np.ndarray] = []
    eye_m = np.eye(m, dtype=float)
    for c in range(m):
        dirs.append(eye_m[c])
        dirs.append(-eye_m[c])

    if m == 2:
        k_ang = 12 if n_sphere is None else max(8, int(n_sphere))
        ang = np.linspace(0.0, 2.0 * math.pi, k_ang, endpoint=False)
        ring = np.column_stack([np.cos(ang), np.sin(ang)])
        return _dedup_directions(np.vstack([np.vstack(dirs), ring]), tol=1e-6)

    if m in (3, 4):
        for mask in range(1 << m):
            sgn = np.array([1.0 if ((mask >> j) & 1) else -1.0 for j in range(m)], dtype=float)
            dirs.append(sgn / math.sqrt(float(m)))
    else:
        for i in range(m):
            for j in range(i + 1, m):
                for si in (-1.0, 1.0):
                    for sj in (-1.0, 1.0):
                        v = np.zeros(m, dtype=float)
                        v[i] = si / math.sqrt(2.0)
                        v[j] = sj / math.sqrt(2.0)
                        dirs.append(v)

    if n_sphere is not None and n_sphere > 0:
        rng = np.random.default_rng(20261229 + 17 * m)
        pts = rng.normal(size=(int(n_sphere), m))
        pts /= np.maximum(np.linalg.norm(pts, axis=1, keepdims=True), 1e-12)
        dirs.extend(list(pts))

    return _dedup_directions(np.vstack(dirs), tol=1e-5)


def _dedup_directions(dirs: np.ndarray, tol: float = 1e-6) -> np.ndarray:
    kept: List[np.ndarray] = []
    for d in dirs:
        nrm = float(np.linalg.norm(d))
        if nrm < 1e-12:
            continue
        u = d / nrm
        if not kept:
            kept.append(u)
            continue
        mat = np.vstack(kept)
        if float(np.max(mat @ u)) < 1.0 - 0.5 * (tol**2):
            kept.append(u)
    return np.vstack(kept)


# ---------------------------------------------------------------------------
# Pure-NumPy Linear Matrix-PEP Problem Assembly + Analytical Box Bounds
# ---------------------------------------------------------------------------
class _MatrixPEPModel:
    """Assembles the pure linear Matrix-PEP SDP and analytical variable bounds."""

    def __init__(
        self,
        u_obs: np.ndarray,
        F_hat: np.ndarray,
        eps_obs: np.ndarray,
        J_hat: np.ndarray,
        eta_obs: np.ndarray,
        L_lip: float,
        u_query: np.ndarray,
    ) -> None:
        self.u_obs = u_obs
        self.F_hat = F_hat
        self.eps_obs = eps_obs
        self.J_hat = J_hat
        self.eta_obs = eta_obs
        self.L_lip = float(L_lip)
        self.u_query = u_query

        self.N, self.p_dim = u_obs.shape
        self.m = F_hat.shape[1]
        self.M = self.N + 1
        self.u_all = np.vstack([u_obs, u_query[None, :]])

        self.f_var_start: List[int] = []
        self.j_var_start: List[int] = []
        self.mu_var_idx: Dict[Tuple[int, int, int], int] = {}

        lb_list: List[float] = []
        ub_list: List[float] = []
        offset = 0

        for a in range(self.M):
            if a < self.N and eps_obs[a] == 0.0:
                self.f_var_start.append(-1)
            else:
                self.f_var_start.append(offset)
                if a < self.N:
                    lo = F_hat[a] - eps_obs[a]
                    hi = F_hat[a] + eps_obs[a]
                else:
                    lo = np.full(self.m, -np.inf, dtype=float)
                    hi = np.full(self.m, np.inf, dtype=float)
                    for i in range(self.N):
                        dq = u_query - u_obs[i]
                        ndq = float(np.linalg.norm(dq))
                        center = F_hat[i] + J_hat[i] @ dq
                        rad = eps_obs[i] + eta_obs[i] * ndq + 0.5 * self.L_lip * (ndq**2)
                        lo = np.maximum(lo, center - rad)
                        hi = np.minimum(hi, center + rad)
                    pad = 1e-7 * np.maximum(1.0, hi - lo)
                    lo = lo - pad
                    hi = hi + pad
                lb_list.extend(lo.tolist())
                ub_list.extend(hi.tolist())
                offset += self.m

        for a in range(self.M):
            if a < self.N and eta_obs[a] == 0.0:
                self.j_var_start.append(-1)
            else:
                self.j_var_start.append(offset)
                if a < self.N:
                    lo_j = J_hat[a] - eta_obs[a]
                    hi_j = J_hat[a] + eta_obs[a]
                else:
                    lo_j = np.full((self.m, self.p_dim), -np.inf, dtype=float)
                    hi_j = np.full((self.m, self.p_dim), np.inf, dtype=float)
                    for i in range(self.N):
                        ndq = float(np.linalg.norm(u_query - u_obs[i]))
                        rad_j = eta_obs[i] + self.L_lip * ndq
                        lo_j = np.maximum(lo_j, J_hat[i] - rad_j)
                        hi_j = np.minimum(hi_j, J_hat[i] + rad_j)
                    pad_j = 1e-7 * np.maximum(1.0, hi_j - lo_j)
                    lo_j = lo_j - pad_j
                    hi_j = hi_j + pad_j
                lb_list.extend(lo_j.reshape(-1).tolist())
                ub_list.extend(hi_j.reshape(-1).tolist())
                offset += self.m * self.p_dim

        if self.L_lip > 0.0:
            for a in range(self.M):
                for b in range(a + 1, self.M):
                    d_ab = self.u_all[a] - self.u_all[b]
                    nd_ab = float(np.linalg.norm(d_ab))
                    if nd_ab < 1e-14:
                        continue
                    delta_ab = 0.25 * self.L_lip * (nd_ab**2)
                    for sigma in (-1, 1):
                        self.mu_var_idx[(a, b, sigma)] = offset
                        lb_list.append(0.0)
                        ub_list.append(delta_ab)
                        offset += 1

        self.n_vars = offset
        self.lb = np.asarray(lb_list, dtype=float)
        self.ub = np.asarray(ub_list, dtype=float)

        self.blocks: List[Tuple[str, int, np.ndarray, Dict[int, np.ndarray]]] = []
        self._build_lmi_blocks()
        self.blocks.sort(key=lambda blk: blk[1])

        self.block_dims = [blk[1] for blk in self.blocks]
        self.block_syms = [_get_sym(d) for d in self.block_dims]
        self.sdims = [sym.sdim for sym in self.block_syms]
        self.total_sdim = int(sum(self.sdims))
        self.block_slices: List[slice] = []
        pos = 0
        for sd in self.sdims:
            self.block_slices.append(slice(pos, pos + sd))
            pos += sd

        self.dim_groups: List[Tuple[int, _SymIndexer, int, slice, List[int]]] = []
        g_start = 0
        idx_b = 0
        while idx_b < len(self.blocks):
            d_cur = self.block_dims[idx_b]
            sym_cur = self.block_syms[idx_b]
            j_end = idx_b
            while j_end < len(self.blocks) and self.block_dims[j_end] == d_cur:
                j_end += 1
            count = j_end - idx_b
            g_end = g_start + count * sym_cur.sdim
            self.dim_groups.append((d_cur, sym_cur, count, slice(g_start, g_end), list(range(idx_b, j_end))))
            g_start = g_end
            idx_b = j_end

        self.A = np.zeros((self.total_sdim, self.n_vars), dtype=float)
        self.b_conic = np.zeros(self.total_sdim, dtype=float)
        for idx_blk, (_, _, C_mat, var_mats) in enumerate(self.blocks):
            sl = self.block_slices[idx_blk]
            sym = self.block_syms[idx_blk]
            self.b_conic[sl] = sym.svec(C_mat)
            for v_idx, V_mat in var_mats.items():
                self.A[sl, v_idx] = sym.svec(V_mat)

        # Identify constant blocks (zero rows in A) so solvers only iterate over active blocks
        self.active_mask = np.any(np.abs(self.A) > 0.0, axis=1)
        self.active_groups: List[Tuple[int, _SymIndexer, int, np.ndarray, np.ndarray]] = []
        for d_cur, sym, cnt, gsl, _ in self.dim_groups:
            sub_A = self.A[gsl, :].reshape(cnt, sym.sdim, self.n_vars)
            nz_blks = np.where(np.any(np.abs(sub_A) > 0.0, axis=(1, 2)))[0]
            if len(nz_blks) > 0:
                blk_indices = gsl.start + nz_blks[:, None] * sym.sdim + np.arange(sym.sdim)[None, :]
                self.active_groups.append((d_cur, sym, len(nz_blks), blk_indices.reshape(-1), nz_blks))

    def _add_mat_entry(
        self,
        var_mats: Dict[int, np.ndarray],
        v_idx: int,
        dim: int,
        r: int,
        c: int,
        val: float,
    ) -> None:
        if abs(val) == 0.0:
            return
        mat = var_mats.get(v_idx)
        if mat is None:
            mat = np.zeros((dim, dim), dtype=float)
            var_mats[v_idx] = mat
        mat[r, c] += val
        if r != c:
            mat[c, r] += val

    def _build_lmi_blocks(self) -> None:
        m = self.m
        p = self.p_dim
        N = self.N
        M = self.M

        for i in range(N):
            eps_i = float(self.eps_obs[i])
            if eps_i == 0.0:
                continue
            dim = m + 1
            C_mat = np.zeros((dim, dim), dtype=float)
            C_mat[np.arange(dim), np.arange(dim)] = eps_i
            C_mat[:m, m] = -self.F_hat[i]
            C_mat[m, :m] = -self.F_hat[i]
            var_mats: Dict[int, np.ndarray] = {}
            f_off = self.f_var_start[i]
            for c in range(m):
                self._add_mat_entry(var_mats, f_off + c, dim, c, m, 1.0)
            self.blocks.append((f"anchor_val_{i}", dim, C_mat, var_mats))

        for i in range(N):
            eta_i = float(self.eta_obs[i])
            if eta_i == 0.0:
                continue
            dim = m + p
            C_mat = np.zeros((dim, dim), dtype=float)
            C_mat[np.arange(dim), np.arange(dim)] = eta_i
            C_mat[:m, m:] = -self.J_hat[i]
            C_mat[m:, :m] = -self.J_hat[i].T
            var_mats = {}
            j_off = self.j_var_start[i]
            for c in range(m):
                for d in range(p):
                    self._add_mat_entry(var_mats, j_off + c * p + d, dim, c, m + d, 1.0)
            self.blocks.append((f"anchor_jac_{i}", dim, C_mat, var_mats))

        for a in range(M):
            for b in range(a + 1, M):
                d_ab = self.u_all[a] - self.u_all[b]
                nd_ab = float(np.linalg.norm(d_ab))
                ell = self.L_lip * nd_ab
                dim = m + p
                C_mat = np.zeros((dim, dim), dtype=float)
                C_mat[np.arange(dim), np.arange(dim)] = ell
                var_mats = {}

                for sign, node in ((1.0, a), (-1.0, b)):
                    j_off = self.j_var_start[node]
                    if j_off < 0:
                        J_fix = self.J_hat[node]
                        C_mat[:m, m:] += sign * J_fix
                        C_mat[m:, :m] += sign * J_fix.T
                    else:
                        for c in range(m):
                            for d in range(p):
                                self._add_mat_entry(var_mats, j_off + c * p + d, dim, c, m + d, sign)
                self.blocks.append((f"kirszbraun_{a}_{b}", dim, C_mat, var_mats))

        if self.L_lip > 0.0:
            inv_2sqrtL = 0.5 / math.sqrt(self.L_lip)
            for a in range(M):
                for b in range(a + 1, M):
                    d_ab = self.u_all[a] - self.u_all[b]
                    nd_ab = float(np.linalg.norm(d_ab))
                    if nd_ab < 1e-14:
                        continue
                    delta_ab = 0.25 * self.L_lip * (nd_ab**2)
                    for sigma in (-1, 1):
                        dim = m + 1 + p
                        C_mat = np.zeros((dim, dim), dtype=float)
                        C_mat[np.arange(m), np.arange(m)] = delta_ab
                        C_mat[m + 1 + np.arange(p), m + 1 + np.arange(p)] = 1.0
                        var_mats = {}

                        mu_idx = self.mu_var_idx[(a, b, sigma)]
                        for c in range(m):
                            self._add_mat_entry(var_mats, mu_idx, dim, c, c, -1.0)
                        self._add_mat_entry(var_mats, mu_idx, dim, m, m, 1.0)

                        s_half = -0.5 * float(sigma)
                        for s_node, node in ((1.0, a), (-1.0, b)):
                            f_off = self.f_var_start[node]
                            coeff_f = s_half * s_node
                            if f_off < 0:
                                F_fix = self.F_hat[node]
                                C_mat[:m, m] += coeff_f * F_fix
                                C_mat[m, :m] += coeff_f * F_fix
                            else:
                                for c in range(m):
                                    self._add_mat_entry(var_mats, f_off + c, dim, c, m, coeff_f)

                        q_sig = 0.25 * float(sigma)
                        for s_diff, node in ((1.0, a), (-1.0, b)):
                            j_off = self.j_var_start[node]
                            coeff_jdiff = s_diff * inv_2sqrtL
                            if j_off < 0:
                                J_fix = self.J_hat[node]
                                j_d = J_fix @ d_ab
                                C_mat[:m, m] += q_sig * j_d
                                C_mat[m, :m] += q_sig * j_d
                                C_mat[:m, m + 1 :] += coeff_jdiff * J_fix
                                C_mat[m + 1 :, :m] += coeff_jdiff * J_fix.T
                            else:
                                for c in range(m):
                                    for d in range(p):
                                        v_idx = j_off + c * p + d
                                        self._add_mat_entry(
                                            var_mats, v_idx, dim, c, m, q_sig * float(d_ab[d])
                                        )
                                        self._add_mat_entry(
                                            var_mats, v_idx, dim, c, m + 1 + d, coeff_jdiff
                                        )

                        self.blocks.append((f"slemma_{a}_{b}_{sigma:+d}", dim, C_mat, var_mats))

    def unpack_nodes(self, x: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        """Extract F_nodes (M, m) and J_nodes (M, m, p_dim) from variable vector x."""
        F_nodes = np.empty((self.M, self.m), dtype=float)
        J_nodes = np.empty((self.M, self.m, self.p_dim), dtype=float)
        for a in range(self.M):
            f_off = self.f_var_start[a]
            if f_off < 0:
                F_nodes[a] = self.F_hat[a]
            else:
                F_nodes[a] = x[f_off : f_off + self.m]
            j_off = self.j_var_start[a]
            if j_off < 0:
                J_nodes[a] = self.J_hat[a]
            else:
                J_nodes[a] = x[j_off : j_off + self.m * self.p_dim].reshape(self.m, self.p_dim)
        return F_nodes, J_nodes

    def evaluate_lmi_and_anchor_violations(self, x: np.ndarray) -> Tuple[float, float, float]:
        """Return (max_lmi_violation, max_anchor_violation, min_eig_all)."""
        z_vec = self.A @ x + self.b_conic
        min_eig_all = float("inf")
        for _, sym, cnt, gsl, _ in self.dim_groups:
            mats = sym.smat(z_vec[gsl].reshape(cnt, sym.sdim))
            eigs = np.linalg.eigvalsh(mats)
            min_eig_all = min(min_eig_all, float(np.min(eigs)))
        if not math.isfinite(min_eig_all):
            min_eig_all = 0.0
        max_lmi_viol = max(0.0, -min_eig_all)

        F_nodes, J_nodes = self.unpack_nodes(x)
        max_anc_viol = 0.0
        for i in range(self.N):
            f_err = float(np.linalg.norm(F_nodes[i] - self.F_hat[i])) - float(self.eps_obs[i])
            j_err = float(np.linalg.norm(J_nodes[i] - self.J_hat[i], ord=2)) - float(self.eta_obs[i])
            max_anc_viol = max(max_anc_viol, f_err, j_err)
        return max_lmi_viol, max_anc_viol, min_eig_all

    def evaluate_certified_dual_bound(
        self,
        c: np.ndarray,
        y_svec: np.ndarray,
        minimize_mode: bool,
    ) -> float:
        """Compute exact certified outer dual bound from PSD-projected dual multipliers Y_k >= 0."""
        y_psd_vec = np.empty(self.total_sdim, dtype=float)
        for _, sym, cnt, gsl, _ in self.dim_groups:
            mats = sym.smat(y_svec[gsl].reshape(cnt, sym.sdim))
            mats = 0.5 * (mats + np.swapaxes(mats, -1, -2))
            vals, vecs = np.linalg.eigh(mats)
            pos = np.maximum(vals, 0.0)
            y_psd = (vecs * pos[:, None, :]) @ np.swapaxes(vecs, -1, -2)
            y_psd = 0.5 * (y_psd + np.swapaxes(y_psd, -1, -2))
            y_psd_vec[gsl] = sym.svec(y_psd).reshape(-1)

        const_term = float(np.dot(self.b_conic, y_psd_vec))
        adj = self.A.T @ y_psd_vec
        if minimize_mode:
            delta = c - adj
            box_res = float(np.sum(np.minimum(delta * self.lb, delta * self.ub)))
            return -const_term + box_res
        else:
            delta = c + adj
            box_res = float(np.sum(np.maximum(delta * self.lb, delta * self.ub)))
            return const_term + box_res

    def initial_guess(self) -> np.ndarray:
        x = np.zeros(self.n_vars, dtype=float)
        for i in range(self.N):
            if self.f_var_start[i] >= 0:
                x[self.f_var_start[i] : self.f_var_start[i] + self.m] = self.F_hat[i]
            if self.j_var_start[i] >= 0:
                x[self.j_var_start[i] : self.j_var_start[i] + self.m * self.p_dim] = self.J_hat[i].reshape(-1)
        near = int(np.argmin(np.linalg.norm(self.u_obs - self.u_query[None, :], axis=1)))
        dq = self.u_query - self.u_obs[near]
        x[self.f_var_start[self.N] : self.f_var_start[self.N] + self.m] = self.F_hat[near] + self.J_hat[near] @ dq
        x[self.j_var_start[self.N] : self.j_var_start[self.N] + self.m * self.p_dim] = self.J_hat[near].reshape(-1)
        for (_, _, _), idx in self.mu_var_idx.items():
            x[idx] = 0.5 * self.ub[idx]
        return x

    def direction_objective(self, z_dir: np.ndarray) -> Tuple[float, np.ndarray]:
        c_orig = np.zeros(self.n_vars, dtype=float)
        fq_off = self.f_var_start[self.N]
        c_orig[fq_off : fq_off + self.m] = z_dir
        return 0.0, c_orig


class _L0AffinePEPModel:
    """Exact pure-linear SDP model for L_lip == 0.0 (global affine F(u) = F_c + J(u - u_ref))
    with exact SVD equality elimination for eps_obs == 0 / eta_obs == 0 and finite analytical bounds.
    """

    def __init__(
        self,
        u_obs: np.ndarray,
        F_hat: np.ndarray,
        eps_obs: np.ndarray,
        J_hat: np.ndarray,
        eta_obs: np.ndarray,
        u_query: np.ndarray,
    ) -> None:
        self.u_obs = u_obs
        self.F_hat = F_hat
        self.eps_obs = eps_obs
        self.J_hat = J_hat
        self.eta_obs = eta_obs
        self.L_lip = 0.0
        self.u_query = u_query

        self.N, self.p_dim = u_obs.shape
        self.m = F_hat.shape[1]
        self.M = self.N + 1
        self.u_all = np.vstack([u_obs, u_query[None, :]])

        zero_eps_idx = np.where(eps_obs == 0.0)[0]
        ref_idx = int(zero_eps_idx[0]) if len(zero_eps_idx) > 0 else 0
        self.u_ref = u_obs[ref_idx].copy()

        # Raw affine parameters v_raw = [F_c (m), vec(J) (m * p_dim)]
        n_raw = self.m + self.m * self.p_dim
        eq_rows: List[np.ndarray] = []
        eq_rhs: List[float] = []

        for i in range(self.N):
            if eps_obs[i] == 0.0:
                du = u_obs[i] - self.u_ref
                for r in range(self.m):
                    row = np.zeros(n_raw, dtype=float)
                    row[r] = 1.0
                    row[self.m + r * self.p_dim : self.m + (r + 1) * self.p_dim] = du
                    eq_rows.append(row)
                    eq_rhs.append(float(F_hat[i, r]))
            if eta_obs[i] == 0.0:
                for r in range(self.m):
                    for c in range(self.p_dim):
                        row = np.zeros(n_raw, dtype=float)
                        row[self.m + r * self.p_dim + c] = 1.0
                        eq_rows.append(row)
                        eq_rhs.append(float(J_hat[i, r, c]))

        if eq_rows:
            E = np.vstack(eq_rows)
            d_eq = np.asarray(eq_rhs, dtype=float)
            U, s, Vt = np.linalg.svd(E, full_matrices=True)
            s_max = float(s[0]) if len(s) > 0 else 0.0
            tol_svd = max(1e-12, 1e-11 * s_max * max(E.shape))
            rank = int(np.sum(s > tol_svd))
            if rank > 0:
                self.v_part = Vt[:rank].T @ ((U[:, :rank].T @ d_eq) / s[:rank])
            else:
                self.v_part = np.zeros(n_raw, dtype=float)
            self.N_E = Vt[rank:].T.copy()
            self.eq_residual = float(np.linalg.norm(E @ self.v_part - d_eq, ord=np.inf))
        else:
            self.v_part = np.zeros(n_raw, dtype=float)
            self.N_E = np.eye(n_raw, dtype=float)
            self.eq_residual = 0.0

        self.n_vars = int(self.N_E.shape[1])

        # Tight, strictly valid finite analytical box bounds on v_raw = [F_c, vec(J)]
        lo_J = np.max(J_hat - eta_obs[:, None, None], axis=0)
        hi_J = np.min(J_hat + eta_obs[:, None, None], axis=0)
        self.box_inconsistent = bool(np.any(lo_J > hi_J + 1e-12))
        if np.any(lo_J > hi_J):
            lo_J, hi_J = np.minimum(lo_J, hi_J), np.maximum(lo_J, hi_J)

        if len(zero_eps_idx) > 0:
            lo_Fc = F_hat[ref_idx].copy()
            hi_Fc = F_hat[ref_idx].copy()
        else:
            lo_Fc = F_hat[0] - eps_obs[0]
            hi_Fc = F_hat[0] + eps_obs[0]
            for i in range(1, self.N):
                d_i = u_obs[i] - self.u_ref
                pos_d = np.maximum(d_i, 0.0)
                neg_d = np.minimum(d_i, 0.0)
                jd_lo = lo_J @ pos_d + hi_J @ neg_d
                jd_hi = hi_J @ pos_d + lo_J @ neg_d
                lo_Fc = np.maximum(lo_Fc, F_hat[i] - eps_obs[i] - jd_hi)
                hi_Fc = np.minimum(hi_Fc, F_hat[i] + eps_obs[i] - jd_lo)
            if np.any(lo_Fc > hi_Fc + 1e-12):
                self.box_inconsistent = True
            if np.any(lo_Fc > hi_Fc):
                lo_Fc, hi_Fc = np.minimum(lo_Fc, hi_Fc), np.maximum(lo_Fc, hi_Fc)

        lo_raw = np.concatenate([lo_Fc, lo_J.reshape(-1)])
        hi_raw = np.concatenate([hi_Fc, hi_J.reshape(-1)])
        pad_raw = 1e-7 * np.maximum(1.0, hi_raw - lo_raw)
        lo_raw = lo_raw - pad_raw
        hi_raw = hi_raw + pad_raw

        if self.n_vars > 0:
            NE_T = self.N_E.T
            pos_N = np.maximum(NE_T, 0.0)
            neg_N = np.minimum(NE_T, 0.0)
            shift = NE_T @ self.v_part
            lb_x = pos_N @ lo_raw + neg_N @ hi_raw - shift
            ub_x = pos_N @ hi_raw + neg_N @ lo_raw - shift
            pad_x = 1e-10 * np.maximum(1.0, ub_x - lb_x)
            self.lb = lb_x - pad_x
            self.ub = ub_x + pad_x
        else:
            self.lb = np.zeros(0, dtype=float)
            self.ub = np.zeros(0, dtype=float)

        # Affine parameterization of nodal F_a(x) and J(x)
        self.Fc_const = self.v_part[: self.m]
        self.Fc_lin = self.N_E[: self.m, :]  # (m, n_vars)
        self.J_const = self.v_part[self.m :].reshape(self.m, self.p_dim)
        self.J_lin = self.N_E[self.m :, :].reshape(self.m, self.p_dim, self.n_vars)

        d_all = self.u_all - self.u_ref[None, :]  # (M, p_dim)
        self.F_all_const = self.Fc_const[None, :] + d_all @ self.J_const.T  # (M, m)
        self.F_all_lin = self.Fc_lin[None, :, :] + np.einsum("ap,mpk->amk", d_all, self.J_lin)  # (M, m, n_vars)
        self.fq_const = self.F_all_const[self.N]
        self.fq_lin = self.F_all_lin[self.N]

        self.blocks: List[Tuple[str, int, np.ndarray, Dict[int, np.ndarray]]] = []
        self._build_lmi_blocks()
        self.blocks.sort(key=lambda blk: blk[1])

        self.block_dims = [blk[1] for blk in self.blocks]
        self.block_syms = [_get_sym(d) for d in self.block_dims]
        self.sdims = [sym.sdim for sym in self.block_syms]
        self.total_sdim = int(sum(self.sdims))
        self.block_slices: List[slice] = []
        pos = 0
        for sd in self.sdims:
            self.block_slices.append(slice(pos, pos + sd))
            pos += sd

        self.dim_groups: List[Tuple[int, _SymIndexer, int, slice, List[int]]] = []
        g_start = 0
        idx_b = 0
        while idx_b < len(self.blocks):
            d_cur = self.block_dims[idx_b]
            sym_cur = self.block_syms[idx_b]
            j_end = idx_b
            while j_end < len(self.blocks) and self.block_dims[j_end] == d_cur:
                j_end += 1
            count = j_end - idx_b
            g_end = g_start + count * sym_cur.sdim
            self.dim_groups.append((d_cur, sym_cur, count, slice(g_start, g_end), list(range(idx_b, j_end))))
            g_start = g_end
            idx_b = j_end

        self.A = np.zeros((self.total_sdim, self.n_vars), dtype=float)
        self.b_conic = np.zeros(self.total_sdim, dtype=float)
        for idx_blk, (_, _, C_mat, var_mats) in enumerate(self.blocks):
            sl = self.block_slices[idx_blk]
            sym = self.block_syms[idx_blk]
            self.b_conic[sl] = sym.svec(C_mat)
            for v_idx, V_mat in var_mats.items():
                self.A[sl, v_idx] = sym.svec(V_mat)

        self.active_mask = np.any(np.abs(self.A) > 0.0, axis=1) if self.n_vars > 0 else np.zeros(self.total_sdim, dtype=bool)
        self.active_groups: List[Tuple[int, _SymIndexer, int, np.ndarray, np.ndarray]] = []
        if self.n_vars > 0:
            for d_cur, sym, cnt, gsl, _ in self.dim_groups:
                sub_A = self.A[gsl, :].reshape(cnt, sym.sdim, self.n_vars)
                nz_blks = np.where(np.any(np.abs(sub_A) > 0.0, axis=(1, 2)))[0]
                if len(nz_blks) > 0:
                    blk_indices = gsl.start + nz_blks[:, None] * sym.sdim + np.arange(sym.sdim)[None, :]
                    self.active_groups.append((d_cur, sym, len(nz_blks), blk_indices.reshape(-1), nz_blks))

    def _add_mat_entry(
        self,
        var_mats: Dict[int, np.ndarray],
        v_idx: int,
        dim: int,
        r: int,
        c: int,
        val: float,
    ) -> None:
        if abs(val) == 0.0:
            return
        mat = var_mats.get(v_idx)
        if mat is None:
            mat = np.zeros((dim, dim), dtype=float)
            var_mats[v_idx] = mat
        mat[r, c] += val
        if r != c:
            mat[c, r] += val

    def _build_lmi_blocks(self) -> None:
        m = self.m
        p = self.p_dim
        N = self.N

        for i in range(N):
            eps_i = float(self.eps_obs[i])
            if eps_i == 0.0:
                continue
            dim = m + 1
            C_mat = np.zeros((dim, dim), dtype=float)
            C_mat[np.arange(dim), np.arange(dim)] = eps_i
            diff_f = self.F_all_const[i] - self.F_hat[i]
            C_mat[:m, m] = diff_f
            C_mat[m, :m] = diff_f
            var_mats: Dict[int, np.ndarray] = {}
            for k in range(self.n_vars):
                col = self.F_all_lin[i, :, k]
                if np.any(np.abs(col) > 0.0):
                    for r in range(m):
                        self._add_mat_entry(var_mats, k, dim, r, m, float(col[r]))
            self.blocks.append((f"l0_anchor_val_{i}", dim, C_mat, var_mats))

        for i in range(N):
            eta_i = float(self.eta_obs[i])
            if eta_i == 0.0:
                continue
            dim = m + p
            C_mat = np.zeros((dim, dim), dtype=float)
            C_mat[np.arange(dim), np.arange(dim)] = eta_i
            diff_j = self.J_const - self.J_hat[i]
            C_mat[:m, m:] = diff_j
            C_mat[m:, :m] = diff_j.T
            var_mats = {}
            for k in range(self.n_vars):
                mat_k = self.J_lin[:, :, k]
                if np.any(np.abs(mat_k) > 0.0):
                    for r in range(m):
                        for c in range(p):
                            self._add_mat_entry(var_mats, k, dim, r, m + c, float(mat_k[r, c]))
            self.blocks.append((f"l0_anchor_jac_{i}", dim, C_mat, var_mats))

    def initial_guess(self) -> np.ndarray:
        if self.n_vars == 0:
            return np.zeros(0, dtype=float)
        J_avg = np.mean(self.J_hat, axis=0)
        zero_eps = np.where(self.eps_obs == 0.0)[0]
        if len(zero_eps) > 0:
            Fc_est = self.F_hat[int(zero_eps[0])]
        else:
            Fc_est = np.mean(
                self.F_hat - np.einsum("mp,np->nm", J_avg, self.u_obs - self.u_ref[None, :]),
                axis=0,
            )
        v_target = np.concatenate([Fc_est, J_avg.reshape(-1)])
        x0 = self.N_E.T @ (v_target - self.v_part)
        return np.clip(x0, self.lb, self.ub)

    def direction_objective(self, z_dir: np.ndarray) -> Tuple[float, np.ndarray]:
        const_z = float(z_dir @ self.fq_const)
        c_orig = self.fq_lin.T @ z_dir if self.n_vars > 0 else np.zeros(0, dtype=float)
        return const_z, c_orig

    def unpack_nodes(self, x: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        if self.n_vars == 0:
            F_nodes = self.F_all_const.copy()
            J0 = self.J_const
        else:
            F_nodes = self.F_all_const + np.einsum("amk,k->am", self.F_all_lin, x)
            J0 = self.J_const + np.einsum("mpk,k->mp", self.J_lin, x)
        J_nodes = np.broadcast_to(J0, (self.M, self.m, self.p_dim)).copy()
        return F_nodes, J_nodes

    def evaluate_lmi_and_anchor_violations(self, x: np.ndarray) -> Tuple[float, float, float]:
        z_vec = self.A @ x + self.b_conic if self.n_vars > 0 else self.b_conic
        min_eig_all = float("inf")
        for _, sym, cnt, gsl, _ in self.dim_groups:
            mats = sym.smat(z_vec[gsl].reshape(cnt, sym.sdim))
            eigs = np.linalg.eigvalsh(mats)
            min_eig_all = min(min_eig_all, float(np.min(eigs)))
        if not math.isfinite(min_eig_all):
            min_eig_all = 0.0
        max_lmi_viol = max(0.0, -min_eig_all)
        if self.eq_residual > 1e-10:
            max_lmi_viol = max(max_lmi_viol, self.eq_residual)
            min_eig_all = min(min_eig_all, -self.eq_residual)

        F_nodes, J_nodes = self.unpack_nodes(x)
        max_anc_viol = 0.0
        for i in range(self.N):
            f_err = float(np.linalg.norm(F_nodes[i] - self.F_hat[i])) - float(self.eps_obs[i])
            j_err = float(np.linalg.norm(J_nodes[i] - self.J_hat[i], ord=2)) - float(self.eta_obs[i])
            max_anc_viol = max(max_anc_viol, f_err, j_err)
        return max_lmi_viol, max_anc_viol, min_eig_all

    def evaluate_certified_dual_bound(
        self,
        c: np.ndarray,
        y_svec: np.ndarray,
        minimize_mode: bool,
    ) -> float:
        if self.n_vars == 0:
            return 0.0
        y_psd_vec = np.empty(self.total_sdim, dtype=float)
        for _, sym, cnt, gsl, _ in self.dim_groups:
            mats = sym.smat(y_svec[gsl].reshape(cnt, sym.sdim))
            mats = 0.5 * (mats + np.swapaxes(mats, -1, -2))
            vals, vecs = np.linalg.eigh(mats)
            pos = np.maximum(vals, 0.0)
            y_psd = (vecs * pos[:, None, :]) @ np.swapaxes(vecs, -1, -2)
            y_psd = 0.5 * (y_psd + np.swapaxes(y_psd, -1, -2))
            y_psd_vec[gsl] = sym.svec(y_psd).reshape(-1)

        const_term = float(np.dot(self.b_conic, y_psd_vec))
        adj = self.A.T @ y_psd_vec
        if minimize_mode:
            delta = c - adj
            box_res = float(np.sum(np.minimum(delta * self.lb, delta * self.ub)))
            return -const_term + box_res
        else:
            delta = c + adj
            box_res = float(np.sum(np.maximum(delta * self.lb, delta * self.ub)))
            return const_term + box_res


# ---------------------------------------------------------------------------
# Primary Solver: Batched-Cholesky Log-Barrier IPM (+ ADMM Slater Fallback)
# ---------------------------------------------------------------------------
class _IPMSolverCache:
    """Reusable Batched-Cholesky Log-Barrier Interior-Point SDP Solver with sparse-block Hessians."""

    def __init__(self, model: _MatrixPEPModel) -> None:
        self.model = model
        self.n = model.n_vars
        self.group_data: List[
            Tuple[int, _SymIndexer, int, np.ndarray, List[Tuple[np.ndarray, np.ndarray, Tuple[np.ndarray, np.ndarray]]], np.ndarray, np.ndarray]
        ] = []
        self.sum_d = 0
        for d_cur, sym, cnt, idx_flat, _ in model.active_groups:
            A_sub = model.A[idx_flat, :].reshape(cnt, sym.sdim, self.n).transpose(0, 2, 1)  # (cnt, n, sdim)
            A_mats_all = sym.smat(A_sub)  # (cnt, n, d_cur, d_cur)
            blk_items = []
            for k in range(cnt):
                nz = np.where(np.any(np.abs(A_sub[k]) > 0.0, axis=1))[0]
                A_k_nz = A_mats_all[k, nz].copy()
                blk_items.append((nz, A_k_nz, np.ix_(nz, nz)))
            A_g_T = model.A[idx_flat, :].T.copy()
            eye_b = np.broadcast_to(np.eye(d_cur, dtype=float), (cnt, d_cur, d_cur)).copy()
            self.group_data.append((d_cur, sym, cnt, idx_flat, blk_items, A_g_T, eye_b))
            self.sum_d += cnt * d_cur

        self.x_interior, self.slater_ok = self._find_strict_interior()

    def _phi_chol(self, x: np.ndarray, c_orig: np.ndarray, t: float, s: float = 0.0) -> float:
        m = self.model
        z = m.A @ x + m.b_conic
        logdet = 0.0
        try:
            for d_cur, sym, cnt, gsl, _, _, eye_b in self.group_data:
                Zm = sym.smat(z[gsl].reshape(cnt, sym.sdim))
                if s != 0.0:
                    Zm = Zm + s * eye_b
                L = np.linalg.cholesky(Zm)
                diags = np.diagonal(L, axis1=-2, axis2=-1)
                if np.any(diags <= 1e-13):
                    return float("inf")
                logdet += 2.0 * float(np.sum(np.log(diags)))
        except np.linalg.LinAlgError:
            return float("inf")
        return float(t * (c_orig @ x) - logdet)

    def _min_eig(self, x: np.ndarray) -> float:
        m = self.model
        z = m.A @ x + m.b_conic
        me = float("inf")
        for _, sym, cnt, gsl, _, _, _ in self.group_data:
            Zm = sym.smat(z[gsl].reshape(cnt, sym.sdim))
            me = min(me, float(np.min(np.linalg.eigvalsh(Zm))))
        return me

    def _find_strict_interior(self) -> Tuple[np.ndarray, bool]:
        m = self.model
        x = m.initial_guess()

        me = self._min_eig(x)
        if me > 1e-5:
            return x, True

        s = max(0.15, -me + 0.15)
        t_p1 = 10.0
        zero_c = np.zeros(self.n, dtype=float)
        for _ in range(45):
            z = m.A @ x + m.b_conic
            g_x = np.zeros(self.n, dtype=float)
            H_xx = 1e-12 * np.eye(self.n, dtype=float)
            g_s = t_p1
            h_ss = 1e-12
            h_xs = np.zeros(self.n, dtype=float)
            cur_phi = t_p1 * s

            for d_cur, sym, cnt, gsl, blk_items, A_g_T, eye_b in self.group_data:
                Zm = sym.smat(z[gsl].reshape(cnt, sym.sdim)) + s * eye_b
                L = np.linalg.cholesky(Zm)
                diags = np.diagonal(L, axis1=-2, axis2=-1)
                cur_phi -= 2.0 * float(np.sum(np.log(diags)))
                Linv = np.linalg.solve(L, eye_b)
                Linv_T = np.swapaxes(Linv, -1, -2)
                W = Linv_T @ Linv
                W = 0.5 * (W + np.swapaxes(W, -1, -2))
                w_svec = sym.svec(W).reshape(-1)
                g_x -= A_g_T @ w_svec
                g_s -= float(np.sum(np.diagonal(W, axis1=-2, axis2=-1)))
                W2 = W @ W
                h_ss += float(np.sum(np.diagonal(W2, axis1=-2, axis2=-1)))
                h_xs += A_g_T @ sym.svec(0.5 * (W2 + np.swapaxes(W2, -1, -2))).reshape(-1)
                for k, (nz, A_k_nz, ix_k) in enumerate(blk_items):
                    B = Linv[k] @ A_k_nz @ Linv_T[k]
                    Bf = B.reshape(len(nz), d_cur * d_cur)
                    H_xx[ix_k] += Bf @ Bf.T

            H_full = np.zeros((self.n + 1, self.n + 1), dtype=float)
            H_full[: self.n, : self.n] = 0.5 * (H_xx + H_xx.T)
            H_full[: self.n, -1] = h_xs
            H_full[-1, : self.n] = h_xs
            H_full[-1, -1] = h_ss
            g_full = np.r_[g_x, g_s]
            try:
                step = -cho_solve(cho_factor(H_full, lower=True, check_finite=False), g_full, check_finite=False)
            except np.linalg.LinAlgError:
                diag_max = max(1.0, float(np.max(np.diag(H_full))))
                H_full[np.arange(self.n + 1), np.arange(self.n + 1)] += 1e-10 * diag_max
                step = -cho_solve(cho_factor(H_full, lower=True, check_finite=False), g_full, check_finite=False)
            slope = float(g_full @ step)

            alpha = 1.0
            accepted = False
            while alpha > 1e-10:
                xn = x + alpha * step[: self.n]
                sn = s + alpha * step[-1]
                p_n = self._phi_chol(xn, zero_c, 0.0, s=sn)
                if math.isfinite(p_n) and (t_p1 * sn + p_n) <= cur_phi + 1e-4 * alpha * slope:
                    x, s = xn, sn
                    accepted = True
                    break
                alpha *= 0.5

            if self._min_eig(x) > 1e-4:
                return x, True
            if not accepted or (-slope) < 1e-4:
                t_p1 *= 4.0

        me_end = self._min_eig(x)
        return x, (me_end > 1e-7)

    def solve_min(
        self,
        c_orig: np.ndarray,
        t_max: float = 1e8,
        final_tol: float = 1e-6,
        t_start: float = 10.0,
        t_mult: float = 10.0,
    ) -> Dict[str, Any]:
        """Solve min c_orig^T x s.t. Z_k(x) >= 0 via sparse-block Newton path-following."""
        m = self.model
        c_norm = max(1.0, float(np.linalg.norm(c_orig)))
        c_scaled = c_orig / c_norm

        x = self.x_interior.copy()
        t = float(t_start)
        total_newton = 0
        y_svec_best = np.zeros(m.total_sdim, dtype=float)
        converged = False

        while True:
            is_final = t >= t_max
            tol_dec = final_tol if is_final else 0.05
            max_in = 16 if is_final else 8

            for _ in range(max_in):
                total_newton += 1
                z = m.A @ x + m.b_conic
                g_x = t * c_scaled.copy()
                H_xx = 1e-13 * np.eye(self.n, dtype=float)
                y_svec = np.zeros(m.total_sdim, dtype=float)
                cur_phi = t * float(c_scaled @ x)

                for d_cur, sym, cnt, gsl, blk_items, A_g_T, eye_b in self.group_data:
                    Zm = sym.smat(z[gsl].reshape(cnt, sym.sdim))
                    L = np.linalg.cholesky(Zm)
                    diags = np.diagonal(L, axis1=-2, axis2=-1)
                    cur_phi -= 2.0 * float(np.sum(np.log(diags)))
                    Linv = np.linalg.solve(L, eye_b)
                    Linv_T = np.swapaxes(Linv, -1, -2)
                    W = Linv_T @ Linv
                    W = 0.5 * (W + np.swapaxes(W, -1, -2))
                    w_svec = sym.svec(W).reshape(-1)
                    g_x -= A_g_T @ w_svec
                    y_svec[gsl] = (w_svec / t) * c_norm

                    for k, (nz, A_k_nz, ix_k) in enumerate(blk_items):
                        B = Linv[k] @ A_k_nz @ Linv_T[k]
                        Bf = B.reshape(len(nz), d_cur * d_cur)
                        H_xx[ix_k] += Bf @ Bf.T

                H_xx = 0.5 * (H_xx + H_xx.T)
                y_svec_best = y_svec
                g_norm = float(np.linalg.norm(g_x))
                try:
                    dx = -cho_solve(cho_factor(H_xx, lower=True, check_finite=False), g_x, check_finite=False)
                except np.linalg.LinAlgError:
                    diag_max = max(1.0, float(np.max(np.diag(H_xx))))
                    H_reg = H_xx + (1e-11 * diag_max) * np.eye(self.n, dtype=float)
                    try:
                        dx = -cho_solve(cho_factor(H_reg, lower=True, check_finite=False), g_x, check_finite=False)
                    except np.linalg.LinAlgError:
                        converged = True
                        break

                slope = float(g_x @ dx)
                dec2 = -slope
                if dec2 <= tol_dec and (not is_final or g_norm / t <= 1e-8):
                    if is_final:
                        converged = True
                    break

                ulp_slack = 1e-13 * max(1.0, abs(cur_phi))
                alpha = 1.0
                accepted = False
                while alpha > 1e-10:
                    xn = x + alpha * dx
                    p_n = self._phi_chol(xn, c_scaled, t)
                    if math.isfinite(p_n) and p_n <= cur_phi + 1e-4 * alpha * slope + ulp_slack:
                        x = xn
                        accepted = True
                        break
                    alpha *= 0.5

                if not accepted:
                    if is_final:
                        converged = True
                    break

            if is_final:
                break
            t *= t_mult

        return {
            "x": x,
            "y_svec": y_svec_best,
            "iters": total_newton,
            "converged": converged,
        }


# ---------------------------------------------------------------------------
# Fallback Solver: Ruiz-Equilibrated Over-Relaxed Batched-Eigh ADMM
# ---------------------------------------------------------------------------
class _ADMMSolverCache:
    """Fallback ADMM solver for Slater-degenerate boundary problems."""

    def __init__(self, model: _MatrixPEPModel, rho_z: float = 1.0, rho_x_ratio: float = 0.05) -> None:
        self.model = model
        self.n = model.n_vars
        self.D_sdim = model.total_sdim

        d_x = np.ones(self.n, dtype=float)
        s_blk = np.ones(len(model.blocks), dtype=float)
        A_cur = model.A.copy()

        for _ in range(5):
            for idx_blk, sl in enumerate(model.block_slices):
                blk_norm = float(np.linalg.norm(A_cur[sl, :], ord="fro"))
                if blk_norm < 1e-12:
                    continue
                denom = max(1e-6, blk_norm / math.sqrt(float(max(1, sl.stop - sl.start))))
                fac = min(max(1.0 / math.sqrt(denom), 1e-3), 1e3)
                A_cur[sl, :] *= fac
                s_blk[idx_blk] *= fac

            col_norms = np.linalg.norm(A_cur, axis=0)
            col_fac = np.where(col_norms > 1e-8, 1.0 / np.sqrt(col_norms), 1.0)
            col_fac = np.clip(col_fac, 1e-3, 1e3)
            A_cur *= col_fac[None, :]
            d_x *= col_fac

        self.d_x = d_x
        self.inv_d_x = 1.0 / d_x
        self.s_vec = np.empty(self.D_sdim, dtype=float)
        for idx_blk, sl in enumerate(model.block_slices):
            self.s_vec[sl] = s_blk[idx_blk]

        self.A_bar = A_cur
        self.A_bar_T = A_cur.T.copy()
        self.b_bar = model.b_conic * self.s_vec
        self.lb_bar = model.lb * self.inv_d_x
        self.ub_bar = model.ub * self.inv_d_x
        self.At_A = self.A_bar_T @ self.A_bar

        self.rho_z = float(rho_z)
        self.rho_x_ratio = float(rho_x_ratio)
        self._factorize(self.rho_z)

    def _factorize(self, rho_z: float) -> None:
        self.rho_z = float(rho_z)
        self.rho_x = self.rho_z * self.rho_x_ratio
        H = self.rho_z * self.At_A + (self.rho_x + 1e-12) * np.eye(self.n, dtype=float)
        self._cho = cho_factor(H, lower=True, check_finite=False)

    def solve_min(self, c_orig: np.ndarray, max_iters: int = 1800, tol: float = 1e-8) -> Dict[str, Any]:
        m = self.model
        c_bar = c_orig * self.d_x
        c_norm = max(1.0, float(np.linalg.norm(c_bar)))
        c_bar_scaled = c_bar / c_norm

        x_tilde = 0.5 * (self.lb_bar + self.ub_bar)
        Z = np.maximum(0.0, self.A_bar @ x_tilde + self.b_bar)
        u_x = np.zeros(self.n, dtype=float)
        U_z = np.zeros(self.D_sdim, dtype=float)
        Y_bar = np.zeros(self.D_sdim, dtype=float)

        alpha = 1.6
        dim_groups = m.dim_groups
        converged = False
        iters_done = 0

        for it in range(1, max_iters + 1):
            iters_done = it
            rhs = (
                self.rho_x * (x_tilde - u_x)
                - self.rho_z * (self.A_bar_T @ (self.b_bar - Z + U_z))
                - c_bar_scaled
            )
            x = cho_solve(self._cho, rhs, check_finite=False)
            Ax_b = self.A_bar @ x + self.b_bar
            x_hat = alpha * x + (1.0 - alpha) * x_tilde
            z_hat = alpha * Ax_b + (1.0 - alpha) * Z

            x_tilde_prev = x_tilde
            x_tilde = np.clip(x_hat + u_x, self.lb_bar, self.ub_bar)

            Z_prev = Z
            Z = np.empty_like(Z_prev)
            z_in = z_hat + U_z
            for _, sym, cnt, gsl, _ in dim_groups:
                M_batch = sym.smat(z_in[gsl].reshape(cnt, sym.sdim))
                vals, vecs = np.linalg.eigh(M_batch)
                pos = np.maximum(vals, 0.0)
                neg = np.maximum(-vals, 0.0)
                Z_batch = (vecs * pos[:, None, :]) @ np.swapaxes(vecs, -1, -2)
                Y_batch = (vecs * neg[:, None, :]) @ np.swapaxes(vecs, -1, -2)
                Z[gsl] = sym.svec(0.5 * (Z_batch + np.swapaxes(Z_batch, -1, -2))).reshape(-1)
                Y_bar[gsl] = self.rho_z * sym.svec(0.5 * (Y_batch + np.swapaxes(Y_batch, -1, -2))).reshape(-1)

            u_x = u_x + x_hat - x_tilde
            U_z = U_z + z_hat - Z

            if it % 25 == 0 or it == max_iters:
                primal_res = max(float(np.max(np.abs(x - x_tilde))), float(np.max(np.abs(Ax_b - Z))))
                dual_res = max(
                    float(np.max(np.abs(self.rho_x * (x_tilde - x_tilde_prev)))),
                    float(np.max(np.abs(self.rho_z * (self.A_bar_T @ (Z - Z_prev))))),
                )
                if primal_res < tol and dual_res < tol:
                    converged = True
                    break
                if it <= 600 and it % 100 == 0:
                    if primal_res > 8.0 * max(dual_res, 1e-13) and self.rho_z < 1e4:
                        self._factorize(self.rho_z * 2.0)
                        u_x *= 0.5
                        U_z *= 0.5
                    elif dual_res > 8.0 * max(primal_res, 1e-13) and self.rho_z > 1e-3:
                        self._factorize(self.rho_z * 0.5)
                        u_x *= 2.0
                        U_z *= 2.0

        x_sol = np.clip(x_tilde * self.d_x, m.lb, m.ub)
        y_orig_svec = Y_bar * (self.s_vec * c_norm)
        y_orig_svec[~m.active_mask] = 0.0
        return {
            "x": x_sol,
            "y_svec": y_orig_svec,
            "iters": iters_done,
            "converged": converged,
        }


def _build_solver_cache(model: Any):
    ipm = _IPMSolverCache(model)
    if ipm.slater_ok:
        return ipm
    return _ADMMSolverCache(model)


# ---------------------------------------------------------------------------
# Shared Direction-Objective Solver Helper & L_lip == 0 Affine Solver Helper
# ---------------------------------------------------------------------------
def _solve_direction_sdp(
    model: Any,
    solver: Any,
    z_dir: np.ndarray,
    minimize_mode: bool,
    t_max: float = 1e8,
    final_tol: float = 1e-7,
    t_start: float = 10.0,
    t_mult: float = 10.0,
) -> Dict[str, Any]:
    """Solve single-direction support max/min on a linear PEP model and evaluate certified dual bound."""
    is_ipm = isinstance(solver, _IPMSolverCache)
    const_z, c_orig = model.direction_objective(z_dir)
    c_norm = float(np.linalg.norm(c_orig))
    if c_norm <= 1e-14:
        if is_ipm:
            x_sol = solver.x_interior.copy()
            iters = 0
            converged = True
            y_svec = np.zeros(model.total_sdim, dtype=float)
        else:
            sol = solver.solve_min(np.zeros(model.n_vars, dtype=float), max_iters=2200, tol=1e-8)
            x_sol = sol["x"]
            iters = int(sol["iters"])
            converged = bool(sol["converged"])
            y_svec = sol["y_svec"]
    else:
        c_solve = c_orig if minimize_mode else -c_orig
        if is_ipm:
            sol = solver.solve_min(c_solve, t_max=t_max, final_tol=final_tol, t_start=t_start, t_mult=t_mult)
        else:
            sol = solver.solve_min(c_solve, max_iters=2200, tol=1e-8)
        x_sol = sol["x"]
        iters = int(sol["iters"])
        converged = bool(sol["converged"])
        y_svec = sol["y_svec"]

    F_nodes, J_nodes = model.unpack_nodes(x_sol)
    primal_val = float(z_dir @ F_nodes[model.N])
    if c_norm <= 1e-14 and is_ipm:
        dual_val = primal_val
    else:
        dual_val = const_z + model.evaluate_certified_dual_bound(c_orig, y_svec, minimize_mode=minimize_mode)

    return {
        "x": x_sol,
        "F_nodes": F_nodes,
        "J_nodes": J_nodes,
        "primal_val": primal_val,
        "dual_val": float(dual_val),
        "iters": iters,
        "converged": converged,
    }


def _solve_l0_affine(
    u_obs: np.ndarray,
    F_hat: np.ndarray,
    eps_obs: np.ndarray,
    J_hat: np.ndarray,
    eta_obs: np.ndarray,
    u_query: np.ndarray,
    direction: np.ndarray,
    minimize_mode: bool,
    _t_max: float = 1e8,
) -> Dict[str, Any]:
    """Exact pure-linear SDP solver for L_lip == 0 (F(u) = F_c + J(u - u_ref) is globally affine)."""
    model = _L0AffinePEPModel(u_obs, F_hat, eps_obs, J_hat, eta_obs, u_query)
    N, p_dim, m, M = model.N, model.p_dim, model.m, model.M
    z = np.asarray(direction, dtype=float).reshape(-1)
    mode_str = "support_min" if minimize_mode else "support_max"

    if model.n_vars == 0:
        x_empty = np.zeros(0, dtype=float)
        F_nodes, J_nodes = model.unpack_nodes(x_empty)
        val = float(z @ F_nodes[N])
        max_lmi_viol, max_anc_viol, min_eig_all = model.evaluate_lmi_and_anchor_violations(x_empty)
        feasible_zero = (
            (max_lmi_viol <= 1e-7)
            and (max_anc_viol <= 1e-7)
            and (model.eq_residual <= 1e-7)
            and (not model.box_inconsistent)
        )
        rank1 = (M == 2)
        tier = (
            EvidenceTier.PROVED_EXACT.value
            if ((m == 1 and p_dim == 1) or (M == 2 and (m == 1 or rank1)))
            else EvidenceTier.CERTIFIED_OUTER.value
        )
        return {
            "primal_bound": val,
            "dual_cert_bound": val,
            "duality_gap": 0.0,
            "max_lmi_violation": float(max_lmi_viol),
            "max_anchor_violation": float(max_anc_viol),
            "F_nodes": F_nodes,
            "J_nodes": J_nodes,
            "evidence_tier": tier,
            "mode": mode_str,
            "m": m,
            "p_dim": p_dim,
            "N": N,
            "M": M,
            "admm_iters": 0,
            "converged": bool(feasible_zero),
            "rank_1_witness": bool(rank1),
            "min_eig_all": float(min_eig_all),
        }

    solver = _build_solver_cache(model)
    res_d = _solve_direction_sdp(model, solver, z, minimize_mode=minimize_mode, t_max=min(_t_max, 1e7), final_tol=1e-7)
    x_sol = res_d["x"]
    F_nodes, J_nodes = res_d["F_nodes"], res_d["J_nodes"]
    primal_val = res_d["primal_val"]
    dual_val = res_d["dual_val"]
    duality_gap = abs(dual_val - primal_val)
    max_lmi_viol, max_anc_viol, min_eig_all = model.evaluate_lmi_and_anchor_violations(x_sol)

    rank1 = (M == 2)
    tier = (
        EvidenceTier.PROVED_EXACT.value
        if ((m == 1 and p_dim == 1) or (M == 2 and (m == 1 or rank1)))
        else EvidenceTier.CERTIFIED_OUTER.value
    )
    return {
        "primal_bound": primal_val,
        "dual_cert_bound": float(dual_val),
        "duality_gap": float(duality_gap),
        "max_lmi_violation": float(max_lmi_viol),
        "max_anchor_violation": float(max_anc_viol),
        "F_nodes": F_nodes,
        "J_nodes": J_nodes,
        "evidence_tier": tier,
        "mode": mode_str,
        "m": m,
        "p_dim": p_dim,
        "N": N,
        "M": M,
        "admm_iters": int(res_d["iters"]),
        "converged": bool(res_d["converged"]),
        "rank_1_witness": bool(rank1),
        "min_eig_all": float(min_eig_all),
    }


# ---------------------------------------------------------------------------
# Polar Polytope Exact Outer L2 Norm Bound (For worst_l2_err Mode)
# ---------------------------------------------------------------------------
def _polar_polytope_max_l2_from_target(
    dirs: np.ndarray,
    upper_bounds: np.ndarray,
    b_tgt: np.ndarray,
    feasible_points: Optional[np.ndarray] = None,
    return_worst_vertex: bool = False,
) -> Any:
    """Compute a mathematically certified outer upper bound on max_{y} ||y - b_tgt||_2
    from certified supporting hyperplanes {y : d_p^T y <= U_p}.
    """
    m = b_tgt.shape[0]
    if m == 1:
        pos_mask = dirs[:, 0] > 0.5
        neg_mask = dirs[:, 0] < -0.5
        hi = float(np.min(upper_bounds[pos_mask] / dirs[pos_mask, 0]))
        lo = float(np.max(-upper_bounds[neg_mask] / (-dirs[neg_mask, 0])))
        val = max(abs(hi - float(b_tgt[0])), abs(lo - float(b_tgt[0])))
        if return_worst_vertex:
            v = np.array([hi if abs(hi - b_tgt[0]) >= abs(lo - b_tgt[0]) else lo], dtype=float)
            return val, v
        return val

    if feasible_points is not None and len(feasible_points) > 0:
        y_ref = np.mean(feasible_points, axis=0)
    else:
        y_ref = b_tgt.copy()

    margins = upper_bounds - dirs @ y_ref
    if float(np.min(margins)) <= 1e-10:
        def _neg_margin(yc: np.ndarray) -> float:
            return -float(np.min(upper_bounds - dirs @ yc))

        res_c = minimize(_neg_margin, y_ref, method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-10, "maxiter": 400})
        if -float(res_c.fun) > float(np.min(margins)):
            y_ref = res_c.x
            margins = upper_bounds - dirs @ y_ref

    if m <= 4 and float(np.min(margins)) > 1e-11:
        W_polar = dirs / margins[:, None]
        try:
            hull = ConvexHull(W_polar)
            eqs = hull.equations
            b_vals = eqs[:, -1]
            if np.all(b_vals < -1e-12):
                vertices = y_ref[None, :] + eqs[:, :-1] / (-b_vals[:, None])
                dists = np.linalg.norm(vertices - b_tgt[None, :], axis=1)
                idx_max = int(np.argmax(dists))
                if return_worst_vertex:
                    return float(dists[idx_max]), vertices[idx_max].copy()
                return float(dists[idx_max])
        except Exception:
            pass

    box_sq = 0.0
    v_box = b_tgt.copy()
    for c in range(m):
        pos_idx = np.where(dirs[:, c] > 1.0 - 1e-9)[0]
        neg_idx = np.where(dirs[:, c] < -1.0 + 1e-9)[0]
        if len(pos_idx) > 0 and len(neg_idx) > 0:
            hi_c = float(np.min(upper_bounds[pos_idx] / dirs[pos_idx, c]))
            lo_c = float(np.max(-upper_bounds[neg_idx] / (-dirs[neg_idx, c])))
            if abs(hi_c - float(b_tgt[c])) >= abs(lo_c - float(b_tgt[c])):
                box_sq += (hi_c - float(b_tgt[c])) ** 2
                v_box[c] = hi_c
            else:
                box_sq += (lo_c - float(b_tgt[c])) ** 2
                v_box[c] = lo_c
        else:
            r_m = float(np.max(np.abs(upper_bounds - dirs @ b_tgt)))
            box_sq += r_m**2
            v_box[c] = b_tgt[c] + r_m
    if return_worst_vertex:
        return math.sqrt(box_sq), v_box
    return math.sqrt(box_sq)


def _solve_scalar_pep_qcqp_fast(
    u_obs: np.ndarray,
    f_hat: np.ndarray,
    eps_obs: np.ndarray,
    g_hat: np.ndarray,
    eta_obs: np.ndarray,
    L_lip: float,
    u_query: np.ndarray,
    maximize: bool,
) -> float:
    """Fast analytic-gradient SLSQP solver for scalar C^{1,1}(L_lip) PEP over u in R^{p_dim}."""
    N, p_dim = u_obs.shape
    M = N + 1
    u_all = np.vstack([u_obs, u_query[None, :]])
    dim = M * (1 + p_dim)
    # x = [f_0..f_N (M), g_0..g_N (M*p_dim)]
    pairs: List[Tuple[int, int, np.ndarray, float]] = []
    for a in range(M):
        for b in range(a + 1, M):
            du = u_all[a] - u_all[b]
            ndu = float(np.linalg.norm(du))
            if ndu >= 1e-14:
                pairs.append((a, b, du, 0.25 * L_lip * (ndu**2)))

    n_eta_cons = int(np.sum(eta_obs > 0.0)) if p_dim > 1 else 0
    n_cons = 2 * len(pairs) + n_eta_cons

    def _cons(x: np.ndarray) -> np.ndarray:
        out = np.empty(n_cons, dtype=float)
        f_v = x[:M]
        g_v = x[M:].reshape(M, p_dim)
        inv_4L = (0.25 / L_lip) if L_lip > 0.0 else 0.0
        for k, (a, b, du, rad) in enumerate(pairs):
            dg = g_v[a] - g_v[b]
            quad = inv_4L * float(np.dot(dg, dg))
            mid = 0.5 * float(np.dot(g_v[a] + g_v[b], du))
            out[2 * k] = rad - (f_v[a] - f_v[b] - mid) - quad
            out[2 * k + 1] = rad - (f_v[b] - f_v[a] + mid) - quad
        pos = 2 * len(pairs)
        if p_dim > 1:
            for i in range(N):
                if eta_obs[i] > 0.0:
                    diff_g = g_v[i] - g_hat[i]
                    out[pos] = float(eta_obs[i] ** 2 - np.dot(diff_g, diff_g))
                    pos += 1
        return out

    def _jac(x: np.ndarray) -> np.ndarray:
        J = np.zeros((n_cons, dim), dtype=float)
        g_v = x[M:].reshape(M, p_dim)
        inv_2L = (0.5 / L_lip) if L_lip > 0.0 else 0.0
        for k, (a, b, du, _) in enumerate(pairs):
            dq = inv_2L * (g_v[a] - g_v[b])
            ga_s = M + a * p_dim
            gb_s = M + b * p_dim
            J[2 * k, a] = -1.0
            J[2 * k, b] = 1.0
            J[2 * k, ga_s : ga_s + p_dim] = 0.5 * du - dq
            J[2 * k, gb_s : gb_s + p_dim] = 0.5 * du + dq

            J[2 * k + 1, a] = 1.0
            J[2 * k + 1, b] = -1.0
            J[2 * k + 1, ga_s : ga_s + p_dim] = -0.5 * du - dq
            J[2 * k + 1, gb_s : gb_s + p_dim] = -0.5 * du + dq
        pos = 2 * len(pairs)
        if p_dim > 1:
            for i in range(N):
                if eta_obs[i] > 0.0:
                    gi_s = M + i * p_dim
                    J[pos, gi_s : gi_s + p_dim] = -2.0 * (g_v[i] - g_hat[i])
                    pos += 1
        return J

    bounds: List[Tuple[Optional[float], Optional[float]]] = []
    for i in range(N):
        bounds.append((float(f_hat[i] - eps_obs[i]), float(f_hat[i] + eps_obs[i])))
    bounds.append((None, None))
    for i in range(N):
        for d in range(p_dim):
            bounds.append((float(g_hat[i, d] - eta_obs[i]), float(g_hat[i, d] + eta_obs[i])))
    for _ in range(p_dim):
        bounds.append((None, None))

    x0 = np.zeros(dim, dtype=float)
    x0[:N] = f_hat
    near = int(np.argmin(np.linalg.norm(u_obs - u_query[None, :], axis=1)))
    x0[N] = float(f_hat[near] + np.dot(g_hat[near], u_query - u_obs[near]))
    x0[M : M + N * p_dim] = g_hat.reshape(-1)
    x0[M + N * p_dim :] = g_hat[near]

    grad_obj = np.zeros(dim, dtype=float)
    grad_obj[N] = -1.0 if maximize else 1.0
    cons = [{"type": "ineq", "fun": _cons, "jac": _jac}] if n_cons > 0 else []
    res = minimize(
        lambda x: float(grad_obj @ x),
        x0,
        jac=lambda x: grad_obj,
        method="SLSQP",
        bounds=bounds,
        constraints=cons,
        options={"ftol": 1e-11, "maxiter": 400},
    )
    if res.success and (n_cons == 0 or float(np.min(_cons(res.x))) >= -1e-7):
        return float(res.x[N])
    # Fallback to exact m=1 IPM if SLSQP struggles
    res_ipm = solve_joint_matrix_pep(
        u_obs=u_obs,
        F_hat=f_hat[:, None],
        eps_obs=eps_obs,
        J_hat=g_hat[:, None, :],
        eta_obs=eta_obs,
        L_lip=L_lip,
        u_query=u_query,
        direction=np.array([1.0]),
        mode="support_max" if maximize else "support_min",
        _t_max=1e6,
    )
    return float(res_ipm["dual_cert_bound"])


# ---------------------------------------------------------------------------
# Public API 1: Scalar Outer PEP Envelope
# ---------------------------------------------------------------------------
def solve_scalar_outer_pep_envelope(
    u_obs: Any,
    F_hat: Any,
    eps_obs: Any,
    J_hat: Any,
    eta_obs: Any,
    L_lip: float,
    u_query: Any,
    directions: Optional[Sequence[Sequence[float]]] = None,
    b_tgt: Optional[Sequence[float]] = None,
) -> Dict[str, Any]:
    """Solve direction-wise scalar C^{1,1}(L_lip) PEP outer envelope for F: R^{p_dim} -> R^m.

    For each direction z in S^{m-1}, solves the scalar C^{1,1} PEP over
    (z^T F_a, J_a^T z)_{a=1}^M via analytic-gradient convex QCQP (with IPM fallback).
    """
    u_obs_arr, F_arr, eps_arr, J_arr, eta_arr, L_val, u_q_arr = _normalize_inputs(
        u_obs, F_hat, eps_obs, J_hat, eta_obs, L_lip, u_query
    )
    N, p_dim = u_obs_arr.shape
    m = F_arr.shape[1]
    b_arr = np.zeros(m, dtype=float) if b_tgt is None else np.asarray(b_tgt, dtype=float).reshape(-1)
    if b_arr.shape[0] != m:
        raise ValueError(f"b_tgt length {b_arr.shape[0]} != m={m}")

    def _solve_scalar_dir(z_vec: np.ndarray, maximize: bool) -> Tuple[float, float]:
        zn = float(np.linalg.norm(z_vec))
        if zn < 1e-15:
            return 0.0, 0.0
        u_dir = z_vec / zn
        f_proj = F_arr @ u_dir
        j_proj = np.einsum("nmp,m->np", J_arr, u_dir)
        val = _solve_scalar_pep_qcqp_fast(
            u_obs_arr, f_proj, eps_arr, j_proj, eta_arr, L_val, u_q_arr, maximize=maximize
        )
        # Small outer certification slack (1e-8) for finite-precision QCQP safety
        cert = val + (1e-8 if maximize else -1e-8)
        return zn * val, zn * cert

    coord_lower = np.empty(m, dtype=float)
    coord_upper = np.empty(m, dtype=float)
    coord_lower_cert = np.empty(m, dtype=float)
    coord_upper_cert = np.empty(m, dtype=float)

    for c in range(m):
        e_c = np.zeros(m, dtype=float)
        e_c[c] = 1.0
        p_hi, d_hi = _solve_scalar_dir(e_c, maximize=True)
        p_lo, d_lo = _solve_scalar_dir(e_c, maximize=False)
        coord_upper[c] = p_hi
        coord_upper_cert[c] = d_hi
        coord_lower[c] = p_lo
        coord_lower_cert[c] = d_lo

    joint_box_radius = float(
        math.sqrt(
            sum(
                max(abs(coord_lower_cert[c] - b_arr[c]), abs(coord_upper_cert[c] - b_arr[c])) ** 2
                for c in range(m)
            )
        )
    )

    if directions is None:
        dir_list: List[np.ndarray] = []
        eye_m = np.eye(m, dtype=float)
        for c in range(m):
            dir_list.append(eye_m[c])
            dir_list.append(-eye_m[c])
        if m == 2:
            # 4 extra +/-45-deg corners for tight 2D outer octagon comparison
            for sx in (-1.0, 1.0):
                for sy in (-1.0, 1.0):
                    dir_list.append(np.array([sx, sy]) / math.sqrt(2.0))
        elif m in (3, 4):
            for mask in range(1 << m):
                sgn = np.array([1.0 if ((mask >> j) & 1) else -1.0 for j in range(m)], dtype=float)
                dir_list.append(sgn / math.sqrt(float(m)))
        dir_arr = np.vstack(dir_list)
    else:
        dir_arr = np.asarray(directions, dtype=float)
        if dir_arr.ndim == 1:
            dir_arr = dir_arr[None, :]

    axis_cache: Dict[Tuple[float, ...], Tuple[float, float]] = {}
    for c in range(m):
        k_pos = tuple(np.round(np.eye(m)[c], 12).tolist())
        k_neg = tuple(np.round(-np.eye(m)[c], 12).tolist())
        axis_cache[k_pos] = (float(coord_upper[c]), float(coord_upper_cert[c]))
        axis_cache[k_neg] = (float(-coord_lower[c]), float(-coord_lower_cert[c]))

    dir_primal_hi: List[float] = []
    dir_cert_hi: List[float] = []
    for d in dir_arr:
        key = tuple(np.round(d, 12).tolist())
        if key in axis_cache:
            p_hi, d_hi = axis_cache[key]
        else:
            p_hi, d_hi = _solve_scalar_dir(d, maximize=True)
        dir_primal_hi.append(p_hi)
        dir_cert_hi.append(d_hi)

    dir_cert_arr = np.asarray(dir_cert_hi, dtype=float)
    norms_dir = np.linalg.norm(dir_arr, axis=1)
    unit_mask = norms_dir > 1e-12
    if np.any(unit_mask) and len(dir_arr) >= 2 * m:
        u_dirs = dir_arr[unit_mask] / norms_dir[unit_mask][:, None]
        u_bounds = dir_cert_arr[unit_mask] / norms_dir[unit_mask]
        outer_l2_bound = _polar_polytope_max_l2_from_target(u_dirs, u_bounds, b_arr, feasible_points=None)
    else:
        outer_l2_bound = joint_box_radius

    return {
        "coord_lower": coord_lower,
        "coord_upper": coord_upper,
        "coord_lower_cert": coord_lower_cert,
        "coord_upper_cert": coord_upper_cert,
        "coord_intervals": [[float(coord_lower_cert[c]), float(coord_upper_cert[c])] for c in range(m)],
        "joint_box_radius": joint_box_radius,
        "outer_l2_bound": float(min(outer_l2_bound, joint_box_radius)) if m > 1 else joint_box_radius,
        "directions": dir_arr,
        "directional_primal_upper": np.asarray(dir_primal_hi, dtype=float),
        "directional_cert_upper": dir_cert_arr,
        "m": m,
        "p_dim": p_dim,
        "N": N,
        "evidence_tier": EvidenceTier.PROVED_EXACT.value if (m == 1 and p_dim == 1) else EvidenceTier.CERTIFIED_OUTER.value,
    }


# ---------------------------------------------------------------------------
# Rank-1 Tightness & Evidence Tier Classifier
# ---------------------------------------------------------------------------
def _check_rank1_witness_m2(
    model: _MatrixPEPModel,
    F_nodes: np.ndarray,
    J_nodes: np.ndarray,
    tol: float = 1e-5,
) -> bool:
    """Check if M == 2 (N == 1) solution exhibits exact rank-1 coupled C^{1,1} structure."""
    if model.M != 2:
        return False
    if model.m == 1:
        return True
    dJ = J_nodes[1] - J_nodes[0]
    svals = np.linalg.svd(dJ, compute_uv=False)
    if len(svals) >= 2 and svals[0] > 1e-10 and svals[1] > tol * max(1.0, svals[0]):
        return False
    d = model.u_all[1] - model.u_all[0]
    r = F_nodes[1] - F_nodes[0] - 0.5 * (J_nodes[1] + J_nodes[0]) @ d
    nr = float(np.linalg.norm(r))
    if nr <= 1e-9 or svals[0] <= 1e-9:
        return True
    U, _, _ = np.linalg.svd(dJ, full_matrices=False)
    v0 = U[:, 0]
    proj = abs(float(v0 @ r))
    return abs(nr - proj) <= tol * max(1.0, nr)


# ---------------------------------------------------------------------------
# Public API 2: Joint Vector-Valued Matrix-PEP Linear SDP Solver
# ---------------------------------------------------------------------------
def solve_joint_matrix_pep(
    u_obs: Any,
    F_hat: Any,
    eps_obs: Any,
    J_hat: Any,
    eta_obs: Any,
    L_lip: float,
    u_query: Any,
    direction: Optional[Sequence[float]] = None,
    b_tgt: Optional[Sequence[float]] = None,
    mode: str = "support_max",
    directions: Optional[Sequence[Sequence[float]]] = None,
    _t_max: float = 1e8,
) -> Dict[str, Any]:
    """Formulate and solve the pure linear Matrix-PEP SDP via pure-NumPy IPM/ADMM + dual certification.

    Modes:
      - "support_max": maximize direction^T F_q
      - "support_min": minimize direction^T F_q
      - "worst_l2_err": worst-case ||F_q - b_tgt||_2 across unit sphere directions
      - "joint_box_radius": coordinate-wise certified box radius wrt b_tgt
    """
    valid_modes = {"support_max", "support_min", "worst_l2_err", "joint_box_radius"}
    if mode not in valid_modes:
        raise ValueError(f"Unsupported mode {mode!r}; expected one of {sorted(valid_modes)}")

    u_obs_arr, F_arr, eps_arr, J_arr, eta_arr, L_val, u_q_arr = _normalize_inputs(
        u_obs, F_hat, eps_obs, J_hat, eta_obs, L_lip, u_query
    )
    N, p_dim = u_obs_arr.shape
    m = F_arr.shape[1]
    M = N + 1

    if direction is None:
        z_dir = np.zeros(m, dtype=float)
        z_dir[0] = 1.0
    else:
        z_dir = np.asarray(direction, dtype=float).reshape(-1)
        if z_dir.shape[0] != m:
            raise ValueError(f"direction length {z_dir.shape[0]} != m={m}")

    b_arr = np.zeros(m, dtype=float) if b_tgt is None else np.asarray(b_tgt, dtype=float).reshape(-1)
    if b_arr.shape[0] != m:
        raise ValueError(f"b_tgt length {b_arr.shape[0]} != m={m}")

    if L_val == 0.0:
        model: Any = _L0AffinePEPModel(u_obs_arr, F_arr, eps_arr, J_arr, eta_arr, u_q_arr)
        if model.n_vars == 0:
            x_empty = np.zeros(0, dtype=float)
            F_nodes, J_nodes = model.unpack_nodes(x_empty)
            max_lmi_viol, max_anc_viol, min_eig_all = model.evaluate_lmi_and_anchor_violations(x_empty)
            conv_zero = (
                (max_lmi_viol <= 1e-7)
                and (max_anc_viol <= 1e-7)
                and (model.eq_residual <= 1e-7)
                and (not model.box_inconsistent)
            )
            if mode in ("support_max", "support_min"):
                val = float(z_dir @ F_nodes[N])
                rank1 = M == 2
                tier = (
                    EvidenceTier.PROVED_EXACT.value
                    if ((m == 1 and p_dim == 1) or (M == 2 and (m == 1 or rank1)))
                    else EvidenceTier.CERTIFIED_OUTER.value
                )
                return {
                    "primal_bound": val,
                    "dual_cert_bound": val,
                    "duality_gap": 0.0,
                    "max_lmi_violation": float(max_lmi_viol),
                    "max_anchor_violation": float(max_anc_viol),
                    "F_nodes": F_nodes,
                    "J_nodes": J_nodes,
                    "evidence_tier": tier,
                    "mode": mode,
                    "m": m,
                    "p_dim": p_dim,
                    "N": N,
                    "M": M,
                    "admm_iters": 0,
                    "converged": bool(conv_zero),
                    "rank_1_witness": bool(rank1),
                    "min_eig_all": float(min_eig_all),
                }
            if mode == "joint_box_radius":
                fq = F_nodes[N].copy()
                box_r = float(np.linalg.norm(fq - b_arr))
                tier = EvidenceTier.PROVED_EXACT.value if (m == 1 and p_dim == 1) else EvidenceTier.CERTIFIED_OUTER.value
                return {
                    "primal_bound": box_r,
                    "dual_cert_bound": box_r,
                    "duality_gap": 0.0,
                    "max_lmi_violation": float(max_lmi_viol),
                    "max_anchor_violation": float(max_anc_viol),
                    "F_nodes": F_nodes,
                    "J_nodes": J_nodes,
                    "evidence_tier": tier,
                    "mode": mode,
                    "coord_lower": fq.copy(),
                    "coord_upper": fq.copy(),
                    "m": m,
                    "p_dim": p_dim,
                    "N": N,
                    "M": M,
                    "admm_iters": 0,
                    "converged": bool(conv_zero),
                    "rank_1_witness": False,
                    "min_eig_all": float(min_eig_all),
                }
            err_l2 = float(np.linalg.norm(F_nodes[N] - b_arr))
            tier = EvidenceTier.PROVED_EXACT.value if (m == 1 and p_dim == 1) else EvidenceTier.CERTIFIED_OUTER.value
            return {
                "primal_bound": err_l2,
                "dual_cert_bound": err_l2,
                "duality_gap": 0.0,
                "max_lmi_violation": float(max_lmi_viol),
                "max_anchor_violation": float(max_anc_viol),
                "F_nodes": F_nodes,
                "J_nodes": J_nodes,
                "evidence_tier": tier,
                "mode": mode,
                "m": m,
                "p_dim": p_dim,
                "N": N,
                "M": M,
                "admm_iters": 0,
                "converged": bool(conv_zero),
                "rank_1_witness": False,
                "min_eig_all": float(min_eig_all),
                "schur_lmi_min_eig": 0.0,
            }
    else:
        model = _MatrixPEPModel(u_obs_arr, F_arr, eps_arr, J_arr, eta_arr, L_val, u_q_arr)

    solver = _build_solver_cache(model)
    t_max_eff = min(_t_max, 1e7) if L_val == 0.0 else _t_max

    if mode in ("support_max", "support_min"):
        minimize_mode = mode == "support_min"
        res_d = _solve_direction_sdp(model, solver, z_dir, minimize_mode=minimize_mode, t_max=t_max_eff, final_tol=1e-7)
        x_sol = res_d["x"]
        F_nodes, J_nodes = res_d["F_nodes"], res_d["J_nodes"]
        primal_val = res_d["primal_val"]
        dual_val = res_d["dual_val"]
        duality_gap = abs(dual_val - primal_val)
        max_lmi_viol, max_anc_viol, min_eig_all = model.evaluate_lmi_and_anchor_violations(x_sol)

        rank1 = (M == 2) if L_val == 0.0 else _check_rank1_witness_m2(model, F_nodes, J_nodes)
        if (m == 1 and p_dim == 1) or (M == 2 and (m == 1 or rank1)):
            tier = EvidenceTier.PROVED_EXACT.value
        else:
            tier = EvidenceTier.CERTIFIED_OUTER.value

        return {
            "primal_bound": primal_val,
            "dual_cert_bound": float(dual_val),
            "duality_gap": float(duality_gap),
            "max_lmi_violation": float(max_lmi_viol),
            "max_anchor_violation": float(max_anc_viol),
            "F_nodes": F_nodes,
            "J_nodes": J_nodes,
            "evidence_tier": tier,
            "mode": mode,
            "m": m,
            "p_dim": p_dim,
            "N": N,
            "M": M,
            "admm_iters": int(res_d["iters"]),
            "converged": bool(res_d["converged"]),
            "rank_1_witness": bool(rank1),
            "min_eig_all": float(min_eig_all),
        }

    if mode == "joint_box_radius":
        coord_lo_p = np.empty(m, dtype=float)
        coord_hi_p = np.empty(m, dtype=float)
        coord_lo_d = np.empty(m, dtype=float)
        coord_hi_d = np.empty(m, dtype=float)
        worst_x = None
        worst_dev = -1.0
        worst_lmi = 0.0
        worst_anc = 0.0
        min_eig_worst = float("inf")
        total_iters = 0
        all_conv = True

        for c in range(m):
            ec = np.zeros(m, dtype=float)
            ec[c] = 1.0

            res_hi = _solve_direction_sdp(model, solver, ec, minimize_mode=False, t_max=t_max_eff, final_tol=1e-7)
            total_iters += int(res_hi["iters"])
            all_conv = all_conv and bool(res_hi["converged"])
            coord_hi_p[c] = res_hi["primal_val"]
            coord_hi_d[c] = res_hi["dual_val"]
            lmi_v, anc_v, eig_v = model.evaluate_lmi_and_anchor_violations(res_hi["x"])
            worst_lmi = max(worst_lmi, lmi_v)
            worst_anc = max(worst_anc, anc_v)
            min_eig_worst = min(min_eig_worst, eig_v)
            if abs(coord_hi_p[c] - b_arr[c]) > worst_dev:
                worst_dev = abs(coord_hi_p[c] - b_arr[c])
                worst_x = res_hi["x"]

            res_lo = _solve_direction_sdp(model, solver, ec, minimize_mode=True, t_max=t_max_eff, final_tol=1e-7)
            total_iters += int(res_lo["iters"])
            all_conv = all_conv and bool(res_lo["converged"])
            coord_lo_p[c] = res_lo["primal_val"]
            coord_lo_d[c] = res_lo["dual_val"]
            lmi_v, anc_v, eig_v = model.evaluate_lmi_and_anchor_violations(res_lo["x"])
            worst_lmi = max(worst_lmi, lmi_v)
            worst_anc = max(worst_anc, anc_v)
            min_eig_worst = min(min_eig_worst, eig_v)
            if abs(coord_lo_p[c] - b_arr[c]) > worst_dev:
                worst_dev = abs(coord_lo_p[c] - b_arr[c])
                worst_x = res_lo["x"]

        primal_box = float(
            math.sqrt(sum(max(abs(coord_lo_p[c] - b_arr[c]), abs(coord_hi_p[c] - b_arr[c])) ** 2 for c in range(m)))
        )
        dual_box = float(
            math.sqrt(sum(max(abs(coord_lo_d[c] - b_arr[c]), abs(coord_hi_d[c] - b_arr[c])) ** 2 for c in range(m)))
        )
        F_nodes, J_nodes = model.unpack_nodes(worst_x)
        tier = EvidenceTier.PROVED_EXACT.value if (m == 1 and p_dim == 1) else EvidenceTier.CERTIFIED_OUTER.value
        return {
            "primal_bound": primal_box,
            "dual_cert_bound": dual_box,
            "duality_gap": float(abs(dual_box - primal_box)),
            "max_lmi_violation": float(worst_lmi),
            "max_anchor_violation": float(worst_anc),
            "F_nodes": F_nodes,
            "J_nodes": J_nodes,
            "evidence_tier": tier,
            "mode": mode,
            "coord_lower": coord_lo_d,
            "coord_upper": coord_hi_d,
            "m": m,
            "p_dim": p_dim,
            "N": N,
            "M": M,
            "admm_iters": total_iters,
            "converged": all_conv,
            "rank_1_witness": False,
            "min_eig_all": float(min_eig_worst),
        }

    # Mode == "worst_l2_err"
    dir_arr = _default_unit_directions(m) if directions is None else np.asarray(directions, dtype=float)
    if dir_arr.ndim == 1:
        dir_arr = dir_arr[None, :]
    dir_norms = np.linalg.norm(dir_arr, axis=1, keepdims=True)
    dir_arr = dir_arr / np.maximum(dir_norms, 1e-12)

    n_dirs = dir_arr.shape[0]
    dual_uppers = np.empty(n_dirs, dtype=float)
    feasible_pts: List[np.ndarray] = []

    best_l2_primal = -1.0
    best_x: Optional[np.ndarray] = None
    worst_lmi = 0.0
    worst_anc = 0.0
    min_eig_worst = float("inf")
    total_iters = 0
    all_conv = True

    for idx_d in range(n_dirs):
        d_vec = dir_arr[idx_d]
        res_d = _solve_direction_sdp(
            model, solver, d_vec, minimize_mode=False, t_max=5e4, final_tol=1e-5, t_start=15.0, t_mult=12.0
        )
        total_iters += int(res_d["iters"])
        all_conv = all_conv and bool(res_d["converged"])

        fq = res_d["F_nodes"][N]
        feasible_pts.append(fq)
        err_l2 = float(np.linalg.norm(fq - b_arr))
        if err_l2 > best_l2_primal:
            best_l2_primal = err_l2
            best_x = res_d["x"].copy()

        dual_uppers[idx_d] = res_d["dual_val"]
        lmi_v, anc_v, eig_v = model.evaluate_lmi_and_anchor_violations(res_d["x"])
        worst_lmi = max(worst_lmi, lmi_v)
        worst_anc = max(worst_anc, anc_v)
        min_eig_worst = min(min_eig_worst, eig_v)

    all_dirs_list = list(dir_arr)
    all_duals_list = list(dual_uppers)

    # 1) Projected primal ascent refinement
    for _ in range(2):
        Fn_best, _ = model.unpack_nodes(best_x)
        diff = Fn_best[N] - b_arr
        nd = float(np.linalg.norm(diff))
        if nd < 1e-12:
            break
        z_ref = diff / nd
        res_r = _solve_direction_sdp(model, solver, z_ref, minimize_mode=False, t_max=1e6, final_tol=1e-6)
        total_iters += int(res_r["iters"])
        err_r = float(np.linalg.norm(res_r["F_nodes"][N] - b_arr))
        all_dirs_list.append(z_ref)
        all_duals_list.append(res_r["dual_val"])
        lmi_v, anc_v, eig_v = model.evaluate_lmi_and_anchor_violations(res_r["x"])
        worst_lmi = max(worst_lmi, lmi_v)
        worst_anc = max(worst_anc, anc_v)
        min_eig_worst = min(min_eig_worst, eig_v)
        if err_r > best_l2_primal + 1e-8:
            best_l2_primal = err_r
            best_x = res_r["x"].copy()
            feasible_pts.append(res_r["F_nodes"][N])
        else:
            break

    # 2) Adaptive Polar Polytope Cut: slice protruding outer polytope corners (up to 3 cuts)
    pts_stack = np.vstack(feasible_pts)
    n_cuts = 3 if (directions is None and m >= 3) else 0
    for _ in range(n_cuts):
        cur_dirs = np.vstack(all_dirs_list)
        cur_duals = np.asarray(all_duals_list, dtype=float)
        cur_rad, worst_v = _polar_polytope_max_l2_from_target(
            cur_dirs, cur_duals, b_arr, feasible_points=pts_stack, return_worst_vertex=True
        )
        if cur_rad <= best_l2_primal * 1.05:
            break
        diff_v = worst_v - b_arr
        nv = float(np.linalg.norm(diff_v))
        if nv < 1e-12:
            break
        z_cut = diff_v / nv
        if float(np.max(cur_dirs @ z_cut)) > 1.0 - 1e-4:
            break
        res_c = _solve_direction_sdp(
            model, solver, z_cut, minimize_mode=False, t_max=5e4, final_tol=1e-5, t_start=15.0, t_mult=12.0
        )
        total_iters += int(res_c["iters"])
        err_c = float(np.linalg.norm(res_c["F_nodes"][N] - b_arr))
        all_dirs_list.append(z_cut)
        all_duals_list.append(res_c["dual_val"])
        feasible_pts.append(res_c["F_nodes"][N])
        pts_stack = np.vstack(feasible_pts)
        lmi_v, anc_v, eig_v = model.evaluate_lmi_and_anchor_violations(res_c["x"])
        worst_lmi = max(worst_lmi, lmi_v)
        worst_anc = max(worst_anc, anc_v)
        min_eig_worst = min(min_eig_worst, eig_v)
        if err_c > best_l2_primal:
            best_l2_primal = err_c
            best_x = res_c["x"].copy()

    all_dirs = np.vstack(all_dirs_list)
    all_duals = np.asarray(all_duals_list, dtype=float)

    dual_outer_l2 = _polar_polytope_max_l2_from_target(
        all_dirs, all_duals, b_arr, feasible_points=pts_stack
    )
    dual_outer_l2 = max(dual_outer_l2, best_l2_primal)
    F_nodes, J_nodes = model.unpack_nodes(best_x)

    schur_lmi = np.zeros((m + 1, m + 1), dtype=float)
    schur_lmi[:m, :m] = best_l2_primal * np.eye(m)
    schur_lmi[m, m] = best_l2_primal
    schur_lmi[:m, m] = F_nodes[N] - b_arr
    schur_lmi[m, :m] = F_nodes[N] - b_arr
    schur_min_eig = float(np.min(np.linalg.eigvalsh(schur_lmi)))
    worst_lmi = max(worst_lmi, max(0.0, -schur_min_eig))
    min_eig_worst = min(min_eig_worst, schur_min_eig)

    tier = EvidenceTier.PROVED_EXACT.value if (m == 1 and p_dim == 1) else EvidenceTier.CERTIFIED_OUTER.value
    return {
        "primal_bound": float(best_l2_primal),
        "dual_cert_bound": float(dual_outer_l2),
        "duality_gap": float(max(0.0, dual_outer_l2 - best_l2_primal)),
        "max_lmi_violation": float(worst_lmi),
        "max_anchor_violation": float(worst_anc),
        "F_nodes": F_nodes,
        "J_nodes": J_nodes,
        "evidence_tier": tier,
        "mode": mode,
        "m": m,
        "p_dim": p_dim,
        "N": N,
        "M": M,
        "admm_iters": total_iters,
        "converged": all_conv,
        "rank_1_witness": False,
        "min_eig_all": float(min_eig_worst),
        "schur_lmi_min_eig": schur_min_eig,
    }


# ---------------------------------------------------------------------------
# Smooth C^{1,1}(L_lip) Vector Map Soundness & Exactness Helpers
# ---------------------------------------------------------------------------
def _verify_c11_lipschitz_empirically(
    J_fn: Callable[[np.ndarray], np.ndarray],
    pts: np.ndarray,
    L_lip: float,
    tol: float = 1e-8,
) -> float:
    """Verify max ||J(u) - J(v)||_2 / ||u - v||_2 across all pairs of pts <= L_lip + tol."""
    max_ratio = 0.0
    Js = [J_fn(p) for p in pts]
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            du = float(np.linalg.norm(pts[i] - pts[j]))
            if du > 1e-12:
                ratio = float(np.linalg.norm(Js[i] - Js[j], ord=2)) / du
                max_ratio = max(max_ratio, ratio)
    assert max_ratio <= L_lip + tol, f"Sampled map violated C^{{1,1}}({L_lip}): ratio={max_ratio}"
    return max_ratio


def _construct_1d_c11_spline(xs: np.ndarray, fs: np.ndarray, gs: np.ndarray, L_lip: float):
    """Exact 1D piecewise-quadratic C^{1,1}(L_lip) witness spline (v1.0 Upgrade 2)."""
    order = np.argsort(xs)
    xs, fs, gs = xs[order], fs[order], gs[order]
    segs = []
    for k in range(len(xs) - 1):
        d = float(xs[k + 1] - xs[k])
        if d <= 1e-14:
            continue
        df = float(fs[k + 1] - fs[k])
        g0, g1 = float(gs[k]), float(gs[k + 1])
        dg = g1 - g0
        exc = df - 0.5 * (g0 + g1) * d
        if abs(exc) < 1e-12:
            segs.append((xs[k], xs[k + 1], fs[k], g0, dg / d, xs[k + 1], dg / d))
            continue
        sgn = 1.0 if exc > 0.0 else -1.0
        half_A = 2.0 * abs(exc) / (d**2)
        L_eff = half_A + math.sqrt(half_A**2 + (dg / d) ** 2)
        L_eff = min(L_lip, max(abs(dg) / d, L_eff))
        alpha = min(1.0, max(0.0, 0.5 * (1.0 + sgn * dg / (L_eff * d))))
        t_sw = xs[k] + alpha * d
        segs.append((xs[k], xs[k + 1], fs[k], g0, sgn * L_eff, t_sw, -sgn * L_eff))

    def eval_fg(xq: float) -> Tuple[float, float]:
        for x0, x1, f0, g0, s1, t_sw, s2 in segs:
            if x0 - 1e-12 <= xq <= x1 + 1e-12:
                x_cl = min(x1, max(x0, xq))
                if x_cl <= t_sw:
                    dx = x_cl - x0
                    return f0 + g0 * dx + 0.5 * s1 * dx**2, g0 + s1 * dx
                dx1 = t_sw - x0
                f_sw = f0 + g0 * dx1 + 0.5 * s1 * dx1**2
                g_sw = g0 + s1 * dx1
                dx2 = x_cl - t_sw
                return f_sw + g_sw * dx2 + 0.5 * s2 * dx2**2, g_sw + s2 * dx2
        raise ValueError(f"xq={xq} outside spline domain")

    return eval_fg


def _verify_p1_m2_counterexample() -> Dict[str, Any]:
    """Verify SPEC.md §2.2 L135 explicit 1D vector counterexample (p_dim=1, m=2, M=2, L=1):
    Pairwise Matrix-PEP LMIs are strictly feasible (min_eig >= 0), yet NO C^{1,1}(1) curve
    F: [0, 1] -> R^2 can interpolate (F_0, J_0) -> (F_1, J_1).
    """
    L_lip = 1.0
    d = 1.0
    F0 = np.array([0.0, 0.0])
    J0 = np.array([[0.0], [0.0]])
    F1 = np.array([0.25, 0.3])
    J1 = np.array([[0.0], [0.6]])

    r = F1 - F0 - 0.5 * (J1 + J0).reshape(-1) * d
    dJ = J1 - J0
    delta = 0.25 * L_lip * (d**2)

    angles = np.linspace(0.0, 2.0 * math.pi, 3600, endpoint=False)
    z_grid = np.column_stack([np.cos(angles), np.sin(angles)])
    slemma_vals = np.abs(z_grid @ r) + (0.25 / L_lip) * ((z_grid @ dJ[:, 0]) ** 2)
    max_slemma_lhs = float(np.max(slemma_vals))
    assert max_slemma_lhs <= delta + 1e-12

    kir_mat = np.block([[L_lip * d * np.eye(2), dJ], [dJ.T, np.array([[L_lip * d]])]])
    kir_min_eig = float(np.min(np.linalg.eigvalsh(kir_mat)))

    best_slemma_eig = -1.0
    best_mu = 0.0
    for cand_mu in np.linspace(0.0, delta, 501):
        e_min = float("inf")
        for sgn in (-1.0, 1.0):
            blk = np.zeros((4, 4), dtype=float)
            blk[:2, :2] = (delta - cand_mu) * np.eye(2)
            blk[2, 2] = cand_mu
            blk[3, 3] = 1.0
            blk[:2, 2] = -0.5 * sgn * r
            blk[2, :2] = -0.5 * sgn * r
            blk[:2, 3] = (0.5 / math.sqrt(L_lip)) * dJ[:, 0]
            blk[3, :2] = (0.5 / math.sqrt(L_lip)) * dJ[:, 0]
            e_min = min(e_min, float(np.min(np.linalg.eigvalsh(blk))))
        if e_min > best_slemma_eig:
            best_slemma_eig = e_min
            best_mu = float(cand_mu)

    res_mid = solve_joint_matrix_pep(
        u_obs=np.array([[0.0], [1.0]]),
        F_hat=np.vstack([F0, F1]),
        eps_obs=np.array([0.0, 0.0]),
        J_hat=np.stack([J0, J1], axis=0),
        eta_obs=np.array([0.0, 0.0]),
        L_lip=L_lip,
        u_query=np.array([0.5]),
        direction=np.array([0.0, 1.0]),
        mode="support_max",
    )
    assert kir_min_eig >= -1e-12
    assert best_slemma_eig >= -1e-6
    assert res_mid["evidence_tier"] == EvidenceTier.CERTIFIED_OUTER.value

    return {
        "r_vec": r.tolist(),
        "delta_J_vec": dJ[:, 0].tolist(),
        "max_slemma_lhs": max_slemma_lhs,
        "delta_rhs": delta,
        "kirszbraun_min_eig": kir_min_eig,
        "slemma_lmi_min_eig": best_slemma_eig,
        "slemma_mu": best_mu,
        "midpoint_query_tier": res_mid["evidence_tier"],
        "pairwise_lmi_feasible_yet_c11_impossible": True,
        "evidence_tier": EvidenceTier.CERTIFIED_OUTER.value,
    }


# ---------------------------------------------------------------------------
# Public API 3: Comparative Benchmark, Soundness, and Exact Tightness Audit
# ---------------------------------------------------------------------------
def compare_matrix_vs_scalar_pep(
    dims: Sequence[int] = (2, 3, 4),
    N: int = 3,
    seed: int = 20261229,
) -> Dict[str, Any]:
    """Compare Joint Matrix-PEP vs. direction-wise Scalar PEP across dimensions m in dims."""
    if N < 3:
        raise ValueError(f"Benchmark requires N >= 3 anchors, got N={N}")

    t_start = time.perf_counter()
    rng = np.random.default_rng(seed)
    per_dim: Dict[str, Any] = {}

    for m in dims:
        p_dim = 2
        L_lip = 1.6

        if N == 3:
            u_obs = np.array([[-0.65, -0.30], [0.70, -0.25], [0.05, 0.72]], dtype=float)
            u_query = np.array([0.12, 0.14], dtype=float)
        else:
            angs = np.linspace(0.0, 2.0 * math.pi, N, endpoint=False)
            u_obs = 0.75 * np.column_stack([np.cos(angs), np.sin(angs)])
            u_query = np.array([0.10, 0.08], dtype=float)

        W_mat = rng.normal(size=(m, p_dim))
        W_mat = 0.45 * W_mat / max(1e-8, float(np.linalg.norm(W_mat, ord=2)))

        c_dir = rng.normal(size=(m,))
        c_dir = c_dir / max(1e-8, float(np.linalg.norm(c_dir)))
        freq = np.array([1.1, -0.85], dtype=float)
        phase = 0.3
        c_vec = (0.55 * L_lip / float(np.sum(freq**2))) * c_dir

        def _make_base_fns(W_loc: np.ndarray, c_loc: np.ndarray, freq_loc: np.ndarray, ph_loc: float):
            def f_fn(u: np.ndarray) -> np.ndarray:
                return W_loc @ u + c_loc * math.sin(float(freq_loc @ u) + ph_loc)

            def j_fn(u: np.ndarray) -> np.ndarray:
                return W_loc + math.cos(float(freq_loc @ u) + ph_loc) * np.outer(c_loc, freq_loc)

            return f_fn, j_fn

        f0_fn, j0_fn = _make_base_fns(W_mat, c_vec, freq, phase)
        F_true_obs = np.vstack([f0_fn(u_obs[i]) for i in range(N)])
        J_true_obs = np.stack([j0_fn(u_obs[i]) for i in range(N)], axis=0)

        eps_obs = np.full(N, 0.08, dtype=float)
        eta_obs = np.full(N, 0.14, dtype=float)

        f_noise = rng.normal(size=(N, m))
        f_noise = f_noise / np.maximum(1e-8, np.linalg.norm(f_noise, axis=1, keepdims=True)) * (0.45 * eps_obs[:, None])
        j_noise = rng.normal(size=(N, m, p_dim))
        for i in range(N):
            jn = float(np.linalg.norm(j_noise[i], ord=2))
            if jn > 1e-8:
                j_noise[i] *= (0.45 * eta_obs[i]) / jn

        F_hat = F_true_obs + f_noise
        J_hat = J_true_obs + j_noise
        b_tgt = f0_fn(u_query)

        res_mpep = solve_joint_matrix_pep(
            u_obs=u_obs,
            F_hat=F_hat,
            eps_obs=eps_obs,
            J_hat=J_hat,
            eta_obs=eta_obs,
            L_lip=L_lip,
            u_query=u_query,
            b_tgt=b_tgt,
            mode="worst_l2_err",
        )
        res_scalar = solve_scalar_outer_pep_envelope(
            u_obs=u_obs,
            F_hat=F_hat,
            eps_obs=eps_obs,
            J_hat=J_hat,
            eta_obs=eta_obs,
            L_lip=L_lip,
            u_query=u_query,
            b_tgt=b_tgt,
        )

        scalar_outer_bound = float(res_scalar["joint_box_radius"])
        scalar_poly_bound = float(res_scalar["outer_l2_bound"])
        matrix_pep_bound = float(res_mpep["dual_cert_bound"])

        gap_reduction = scalar_outer_bound - matrix_pep_bound
        gap_reduction_pct = 100.0 * gap_reduction / max(1e-12, scalar_outer_bound)
        poly_gap_red_pct = 100.0 * (scalar_poly_bound - matrix_pep_bound) / max(1e-12, scalar_poly_bound)

        assert res_mpep["max_lmi_violation"] < 1e-7, f"LMI violation {res_mpep['max_lmi_violation']} >= 1e-7"
        assert res_mpep["max_anchor_violation"] < 1e-7
        assert matrix_pep_bound < scalar_outer_bound, (
            f"m={m}: matrix_pep_bound={matrix_pep_bound} >= scalar_outer_bound={scalar_outer_bound}"
        )
        assert matrix_pep_bound < scalar_poly_bound, (
            f"m={m}: matrix_pep_bound={matrix_pep_bound} >= scalar_poly_bound={scalar_poly_bound}"
        )
        assert res_mpep["evidence_tier"] == EvidenceTier.CERTIFIED_OUTER.value

        u_bar = np.mean(u_obs, axis=0)
        sampled_l2_errs: List[float] = []
        pts_check = np.vstack([u_obs, u_query[None, :], 0.5 * (u_obs + u_query[None, :])])

        for s_idx in range(24):
            df0 = rng.normal(size=(m,))
            df0 = df0 / max(1e-8, float(np.linalg.norm(df0))) * (0.25 * float(np.min(eps_obs)))
            dj0 = rng.normal(size=(m, p_dim))
            dj0 = dj0 / max(1e-8, float(np.linalg.norm(dj0, ord=2))) * (0.25 * float(np.min(eta_obs)))
            w_p = rng.normal(size=(p_dim,))
            w_p = w_p / max(1e-8, float(np.linalg.norm(w_p))) * 1.2
            ph_p = float(rng.uniform(0.0, 2.0 * math.pi))
            c_p = rng.normal(size=(m,))
            c_p = c_p / max(1e-8, float(np.linalg.norm(c_p)))
            amp_p = min(0.015, (0.30 * L_lip) / (float(np.linalg.norm(w_p)) ** 2))
            c_p *= amp_p

            def _f_sample(u: np.ndarray, df0=df0, dj0=dj0, w_p=w_p, ph_p=ph_p, c_p=c_p) -> np.ndarray:
                return f0_fn(u) + df0 + dj0 @ (u - u_bar) + c_p * math.sin(float(w_p @ u) + ph_p)

            def _j_sample(u: np.ndarray, dj0=dj0, w_p=w_p, ph_p=ph_p, c_p=c_p) -> np.ndarray:
                return j0_fn(u) + dj0 + math.cos(float(w_p @ u) + ph_p) * np.outer(c_p, w_p)

            compat = True
            for i in range(N):
                if float(np.linalg.norm(_f_sample(u_obs[i]) - F_hat[i])) > eps_obs[i] + 1e-12:
                    compat = False
                    break
                if float(np.linalg.norm(_j_sample(u_obs[i]) - J_hat[i], ord=2)) > eta_obs[i] + 1e-12:
                    compat = False
                    break
            if not compat:
                continue

            _verify_c11_lipschitz_empirically(_j_sample, pts_check, L_lip)
            fq_s = _f_sample(u_query)
            err_s = float(np.linalg.norm(fq_s - b_tgt))
            assert err_s <= matrix_pep_bound + 1e-7, (
                f"Soundness failure at m={m}, sample={s_idx}: err={err_s} > bound={matrix_pep_bound}"
            )
            for c in range(m):
                assert res_scalar["coord_lower_cert"][c] - 1e-7 <= fq_s[c] <= res_scalar["coord_upper_cert"][c] + 1e-7
            sampled_l2_errs.append(err_s)

        assert len(sampled_l2_errs) >= 12

        per_dim[f"m_{m}"] = {
            "m": int(m),
            "p_dim": int(p_dim),
            "N": int(N),
            "L_lip": float(L_lip),
            "scalar_outer_bound": scalar_outer_bound,
            "scalar_polytope_bound": scalar_poly_bound,
            "matrix_pep_bound": matrix_pep_bound,
            "matrix_pep_primal": float(res_mpep["primal_bound"]),
            "duality_gap": float(res_mpep["duality_gap"]),
            "gap_reduction": float(gap_reduction),
            "gap_reduction_pct": float(gap_reduction_pct),
            "polytope_gap_reduction_pct": float(poly_gap_red_pct),
            "max_lmi_violation": float(res_mpep["max_lmi_violation"]),
            "max_anchor_violation": float(res_mpep["max_anchor_violation"]),
            "soundness_verified": True,
            "soundness_samples_checked": len(sampled_l2_errs),
            "max_sampled_l2_err": float(max(sampled_l2_errs)),
            "evidence_tier": res_mpep["evidence_tier"],
        }

    # Exact tightness checks
    u_1d = np.array([-0.8, 0.0, 0.9])
    L_1d = 2.0
    f_1d = np.array([0.6 * math.sin(1.5 * u) + 0.25 * u for u in u_1d]) + np.array([0.025, 0.0, -0.03])
    g_1d = np.array([0.9 * math.cos(1.5 * u) + 0.25 for u in u_1d]) + np.array([-0.05, 0.03, 0.04])
    eps_1d = np.array([0.04, 0.0, 0.05])
    eta_1d = np.array([0.08, 0.05, 0.09])
    uq_1d = 0.35

    res_1d_max = solve_joint_matrix_pep(u_1d, f_1d, eps_1d, g_1d, eta_1d, L_1d, [uq_1d], direction=[1.0], mode="support_max")
    res_1d_min = solve_joint_matrix_pep(u_1d, f_1d, eps_1d, g_1d, eta_1d, L_1d, [uq_1d], direction=[1.0], mode="support_min")
    assert res_1d_max["evidence_tier"] == EvidenceTier.PROVED_EXACT.value
    assert res_1d_min["evidence_tier"] == EvidenceTier.PROVED_EXACT.value

    xs_ext = np.append(u_1d, uq_1d)
    spline_hi = _construct_1d_c11_spline(xs_ext, res_1d_max["F_nodes"][:, 0], res_1d_max["J_nodes"][:, 0, 0], L_1d)
    x_dense = np.linspace(float(xs_ext.min()), float(xs_ext.max()), 301)
    fg_dense = np.array([spline_hi(float(x)) for x in x_dense])
    spline_lip = float(np.max(np.abs(np.diff(fg_dense[:, 1])) / np.diff(x_dense)))
    assert spline_lip <= L_1d + 1e-6
    fu_w, _ = spline_hi(uq_1d)
    gap_m1_p1 = max(
        abs(res_1d_max["dual_cert_bound"] - fu_w),
        abs(res_1d_max["duality_gap"]),
        abs(res_1d_min["duality_gap"]),
    )

    u0_m2 = np.array([[0.0, 0.0]])
    uq_m2 = np.array([0.8, -0.6])
    L_m2 = 1.5
    eps_m2 = np.array([0.05])
    eta_m2 = np.array([0.10])

    F0_s = np.array([[0.2]])
    J0_s = np.array([[[0.5, -0.3]]])
    res_M2_m1 = solve_joint_matrix_pep(u0_m2, F0_s, eps_m2, J0_s, eta_m2, L_m2, uq_m2, direction=[1.0], mode="support_max")
    d_m2 = uq_m2 - u0_m2[0]
    nd_m2 = float(np.linalg.norm(d_m2))
    exact_M2_m1 = float(F0_s[0, 0] + eps_m2[0] + J0_s[0, 0] @ d_m2 + eta_m2[0] * nd_m2 + 0.5 * L_m2 * (nd_m2**2))
    gap_M2_m1 = max(abs(res_M2_m1["dual_cert_bound"] - exact_M2_m1), abs(res_M2_m1["duality_gap"]))
    assert res_M2_m1["evidence_tier"] == EvidenceTier.PROVED_EXACT.value

    F0_r1 = np.array([[0.1, -0.2]])
    J0_r1 = np.array([[[0.4, 0.2], [-0.3, 0.5]]])
    z_r1 = np.array([0.6, 0.8])
    res_M2_r1 = solve_joint_matrix_pep(u0_m2, F0_r1, eps_m2, J0_r1, eta_m2, L_m2, uq_m2, direction=z_r1, mode="support_max")
    exact_M2_r1 = float(z_r1 @ F0_r1[0] + eps_m2[0] + z_r1 @ (J0_r1[0] @ d_m2) + eta_m2[0] * nd_m2 + 0.5 * L_m2 * (nd_m2**2))
    f_r1_wit = F0_r1[0] + eps_m2[0] * z_r1 + (J0_r1[0] + eta_m2[0] * np.outer(z_r1, d_m2 / nd_m2)) @ d_m2 + 0.5 * L_m2 * (nd_m2**2) * z_r1
    assert abs(float(z_r1 @ f_r1_wit) - exact_M2_r1) < 1e-12
    gap_M2_r1 = max(abs(res_M2_r1["dual_cert_bound"] - exact_M2_r1), abs(res_M2_r1["duality_gap"]))
    assert res_M2_r1["evidence_tier"] == EvidenceTier.PROVED_EXACT.value

    tightness_gap = float(max(gap_m1_p1, gap_M2_m1, gap_M2_r1))
    assert tightness_gap < 1e-6, f"Exact tightness gap {tightness_gap} >= 1e-6"

    counterexample = _verify_p1_m2_counterexample()
    rss_mb = check_memory_budget(200.0)
    elapsed_s = time.perf_counter() - t_start

    return {
        "dims_tested": [int(d) for d in dims],
        "N": int(N),
        "seed": int(seed),
        "per_dim": per_dim,
        "tightness_m1_or_M2_gap": tightness_gap,
        "tightness_details": {
            "m1_p1_N3_gap": float(gap_m1_p1),
            "m1_p1_N3_tier": res_1d_max["evidence_tier"],
            "m1_p1_spline_max_second_deriv": spline_lip,
            "M2_m1_p2_gap": float(gap_M2_m1),
            "M2_m1_p2_tier": res_M2_m1["evidence_tier"],
            "M2_rank1_m2_p2_gap": float(gap_M2_r1),
            "M2_rank1_m2_p2_tier": res_M2_r1["evidence_tier"],
        },
        "p1_m2_counterexample": counterexample,
        "peak_rss_mb": float(rss_mb),
        "elapsed_seconds": float(elapsed_s),
        "evidence_tier": EvidenceTier.CERTIFIED_OUTER.value,
    }


if __name__ == "__main__":
    summary = compare_matrix_vs_scalar_pep()
    import json

    print(json.dumps(json_sanitize(summary), indent=2))
