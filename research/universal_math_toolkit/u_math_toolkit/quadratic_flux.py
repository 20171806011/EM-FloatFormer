"""Pillar 1: Non-Commutative Quadratic Flux & Counterfactual Trajectory Attribution.

Implements the exact operator identities formally verified in `QuadraticFlux.lean`:
- Transported metric dissipation `W_{a:b}(M) = M - P_{a:b} M P_{a:b}^T`
- Uniform window exponential stability certification without normality/commutativity
- Zero-truncation-error finite-difference trajectory attribution (with exact gate/key/write split)
- Second-moment multiplicative + additive quantization site optimizer
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np


@dataclass(frozen=True)
class FluxStabilityReport:
    """Result of finite-window transported quadratic-flux stability audit."""

    window_len: int
    num_windows: int
    min_dissipation_eig: float
    is_uniformly_contractive: bool
    certified_step_decay_rate: float
    telescoping_max_error: float
    least_dissipated_direction: np.ndarray


@dataclass(frozen=True)
class TrajectoryAttributionReport:
    """Exact conservation ledger for `S_bar(T) - S(T)` across a non-commutative recursion."""

    total_state_diff: np.ndarray
    initial_state_contrib: np.ndarray
    per_step_transition_contrib: np.ndarray
    per_step_write_contrib: np.ndarray
    per_step_alpha_contrib: Optional[np.ndarray]
    per_step_beta_contrib: Optional[np.ndarray]
    per_step_key_rot_contrib: Optional[np.ndarray]
    conservation_residual_fro: float
    subspace_accelerated_erasure_max_eig: Optional[float]


def build_gated_householder(
    alpha: float,
    beta: float,
    k: np.ndarray,
    metric: Optional[np.ndarray] = None,
) -> np.ndarray:
    """Construct `A = alpha * (I - beta * k (k^T M^{-1}) / (k^T M^{-1} k))` for right-action row states.

    Under row-state inner product `<x, y>_{M^{-1}}` (Gramian metric `M` in `W = M - A M A^T`),
    this generalized reflection satisfies `M - A M A^T = (1 - alpha^2) M + alpha^2 beta (2 - beta) ... >= 0`
    for all `alpha^2 <= 1` and `0 <= beta <= 2`. When `metric is None`, reduces to `alpha * (I - beta * u u^T)`.
    """
    k_vec = np.asarray(k, dtype=np.float64).reshape(-1)
    d = k_vec.shape[0]
    if metric is None:
        norm_k = np.linalg.norm(k_vec)
        if norm_k <= 0.0:
            raise ValueError("Key vector k must be non-zero.")
        u = k_vec / norm_k
        return float(alpha) * (np.eye(d, dtype=np.float64) - float(beta) * np.outer(u, u))

    M_sym = 0.5 * (np.asarray(metric, dtype=np.float64) + np.asarray(metric, dtype=np.float64).T)
    Minv_k = np.linalg.solve(M_sym, k_vec)
    denom = float(k_vec @ Minv_k)
    if denom <= 0.0:
        raise ValueError("Key vector must have positive norm under M^{-1}.")
    # For right action S -> S A, we want A M A^T <= M.
    # Let A = alpha * (I - beta * (Minv_k @ k_vec.T) / denom).
    # Wait: (Minv_k @ k^T) @ M = Minv_k @ (k^T M)? Let's verify exact M-self-adjointness:
    # Take P_proj = (k_vec[:, None] @ Minv_k[None, :]) / denom:
    # P_proj^2 = k (Minv_k^T k) Minv_k^T / denom^2 = P_proj!
    # And P_proj @ M = k (Minv_k^T M) / denom = k k^T / denom, which is SYMMETRIC!
    # Hence (I - beta P_proj) M (I - beta P_proj)^T = M - beta(2 - beta) (k k^T) / denom!
    proj = np.outer(k_vec, Minv_k) / denom
    return float(alpha) * (np.eye(d, dtype=np.float64) - float(beta) * proj)


def evolve_right_recursion(
    S0: np.ndarray,
    A_seq: Sequence[np.ndarray],
    B_seq: Sequence[np.ndarray],
) -> List[np.ndarray]:
    """Run `S_{t+1} = S_t @ A_t + B_t` for `t = 0 .. T-1`, returning `[S_0, ..., S_T]`."""
    if len(A_seq) != len(B_seq):
        raise ValueError("A_seq and B_seq must have the same length.")
    states = [np.asarray(S0, dtype=np.float64).copy()]
    cur = states[0]
    for A_t, B_t in zip(A_seq, B_seq):
        cur = cur @ np.asarray(A_t, dtype=np.float64) + np.asarray(B_t, dtype=np.float64)
        states.append(cur)
    return states


def compute_transported_flux(
    A_seq: Sequence[np.ndarray],
    metric: Optional[np.ndarray] = None,
) -> Tuple[np.ndarray, List[np.ndarray], float]:
    """Compute transported quadratic-flux dissipation `W_{0:T}(M)` and step summands.

    By Theorem 1.2 (`quadratic_flux_telescope`), for right-multiplied row states:
        W_{0:T}(M) = sum_{t=0}^{T-1} P_{0:t} (M - A_t M A_t^T) P_{0:t}^T
                   = M - P_{0:T} M P_{0:T}^T.
    """
    if len(A_seq) == 0:
        raise ValueError("A_seq must be non-empty.")
    d = A_seq[0].shape[0]
    M = np.eye(d, dtype=np.float64) if metric is None else np.asarray(metric, dtype=np.float64)
    P = np.eye(d, dtype=np.float64)
    W_sum = np.zeros((d, d), dtype=np.float64)
    summands: List[np.ndarray] = []

    for A_raw in A_seq:
        A = np.asarray(A_raw, dtype=np.float64)
        local_diss = M - A @ M @ A.T
        trans_diss = P @ local_diss @ P.T
        summands.append(trans_diss)
        W_sum = W_sum + trans_diss
        P = P @ A

    W_exact = M - P @ M @ P.T
    residual = float(np.linalg.norm(W_sum - W_exact, ord="fro"))
    return W_sum, summands, residual


def certify_window_exponential_stability(
    A_seq: Sequence[np.ndarray],
    window_len: int,
    metric: Optional[np.ndarray] = None,
) -> FluxStabilityReport:
    """Test uniform exponential contraction via transported window dissipation `W_{a:a+N-1} >= delta M`."""
    T = len(A_seq)
    if window_len <= 0 or window_len > T:
        raise ValueError(f"window_len={window_len} must be in [1, {T}].")
    d = A_seq[0].shape[0]
    M = np.eye(d, dtype=np.float64) if metric is None else np.asarray(metric, dtype=np.float64)
    # Symmetrize M and compute M^{-1/2}
    M_sym = 0.5 * (M + M.T)
    eigvals_M, eigvecs_M = np.linalg.eigh(M_sym)
    if np.min(eigvals_M) <= 0.0:
        raise ValueError("Metric matrix M must be symmetric positive definite.")
    M_inv_sqrt = eigvecs_M @ np.diag(1.0 / np.sqrt(eigvals_M)) @ eigvecs_M.T

    min_eig = float("inf")
    worst_dir = np.zeros(d, dtype=np.float64)
    max_tele_err = 0.0
    num_win = T - window_len + 1

    for start in range(num_win):
        W_win, _, tele_err = compute_transported_flux(A_seq[start : start + window_len], metric=M_sym)
        max_tele_err = max(max_tele_err, tele_err)
        W_whitened = 0.5 * (M_inv_sqrt @ W_win @ M_inv_sqrt + (M_inv_sqrt @ W_win @ M_inv_sqrt).T)
        w_vals, w_vecs = np.linalg.eigh(W_whitened)
        if float(w_vals[0]) < min_eig:
            min_eig = float(w_vals[0])
            raw_dir = M_inv_sqrt @ w_vecs[:, 0]
            worst_dir = raw_dir / np.linalg.norm(raw_dir)

    is_contractive = min_eig > 1e-12
    if is_contractive:
        rem = max(0.0, 1.0 - min_eig)
        step_rate = float(rem ** (0.5 / window_len))
    else:
        step_rate = 1.0

    return FluxStabilityReport(
        window_len=window_len,
        num_windows=num_win,
        min_dissipation_eig=min_eig,
        is_uniformly_contractive=is_contractive,
        certified_step_decay_rate=step_rate,
        telescoping_max_error=max_tele_err,
        least_dissipated_direction=worst_dir,
    )


def exact_counterfactual_attribution(
    S0: np.ndarray,
    A_seq: Sequence[np.ndarray],
    B_seq: Sequence[np.ndarray],
    S0_bar: np.ndarray,
    A_bar_seq: Sequence[np.ndarray],
    B_bar_seq: Sequence[np.ndarray],
    *,
    alpha_seq: Optional[Sequence[float]] = None,
    alpha_bar_seq: Optional[Sequence[float]] = None,
    beta_seq: Optional[Sequence[float]] = None,
    beta_bar_seq: Optional[Sequence[float]] = None,
    k_seq: Optional[Sequence[np.ndarray]] = None,
    k_bar_seq: Optional[Sequence[np.ndarray]] = None,
    physical_basis: Optional[np.ndarray] = None,
) -> TrajectoryAttributionReport:
    """Exact zero-truncation attribution of `S_bar(T) - S(T)` (Theorem 1.3).

    If gate/key sequences `(alpha, beta, k)` are supplied, further decomposes each transition
    increment `dA_t = A_bar_t - A_t` identically into:
      1. `dA_alpha`: `(alpha_bar - alpha) * (I - beta_bar * K_bar)`
      2. `dA_beta`:  `-alpha * (beta_bar - beta) * K_bar`
      3. `dA_key`:   `-alpha * beta * (K_bar - K)`
    so `dA_alpha + dA_beta + dA_key == dA_t` with zero approximation error.
    """
    T = len(A_seq)
    if not (len(B_seq) == len(A_bar_seq) == len(B_bar_seq) == T):
        raise ValueError("All transition and write sequences must have identical length T.")

    states_base = evolve_right_recursion(S0, A_seq, B_seq)
    states_bar = evolve_right_recursion(S0_bar, A_bar_seq, B_bar_seq)
    d_v, d_k = states_base[0].shape

    # Precompute ordered suffixes Phi_bar[t] = A_bar_t ... A_bar_{T-1}, with Phi_bar[T] = I
    suffixes: List[np.ndarray] = [np.eye(d_k, dtype=np.float64) for _ in range(T + 1)]
    for t in range(T - 1, -1, -1):
        suffixes[t] = np.asarray(A_bar_seq[t], dtype=np.float64) @ suffixes[t + 1]

    init_contrib = (np.asarray(S0_bar, dtype=np.float64) - np.asarray(S0, dtype=np.float64)) @ suffixes[0]
    trans_contribs = np.zeros((T, d_v, d_k), dtype=np.float64)
    write_contribs = np.zeros((T, d_v, d_k), dtype=np.float64)

    has_factor_params = all(
        seq is not None
        for seq in (alpha_seq, alpha_bar_seq, beta_seq, beta_bar_seq, k_seq, k_bar_seq)
    )
    alpha_contribs = np.zeros((T, d_v, d_k), dtype=np.float64) if has_factor_params else None
    beta_contribs = np.zeros((T, d_v, d_k), dtype=np.float64) if has_factor_params else None
    key_contribs = np.zeros((T, d_v, d_k), dtype=np.float64) if has_factor_params else None

    for t in range(T):
        dA = np.asarray(A_bar_seq[t], dtype=np.float64) - np.asarray(A_seq[t], dtype=np.float64)
        dB = np.asarray(B_bar_seq[t], dtype=np.float64) - np.asarray(B_seq[t], dtype=np.float64)
        trans_contribs[t] = (states_base[t] @ dA) @ suffixes[t + 1]
        write_contribs[t] = dB @ suffixes[t + 1]

        if has_factor_params:
            a0 = float(alpha_seq[t])  # type: ignore[index]
            a1 = float(alpha_bar_seq[t])  # type: ignore[index]
            b0 = float(beta_seq[t])  # type: ignore[index]
            b1 = float(beta_bar_seq[t])  # type: ignore[index]
            u0 = np.asarray(k_seq[t], dtype=np.float64).reshape(-1)  # type: ignore[index]
            u1 = np.asarray(k_bar_seq[t], dtype=np.float64).reshape(-1)  # type: ignore[index]
            u0 = u0 / np.linalg.norm(u0)
            u1 = u1 / np.linalg.norm(u1)
            K0 = np.outer(u0, u0)
            K1 = np.outer(u1, u1)
            I_d = np.eye(d_k, dtype=np.float64)

            dA_alpha = (a1 - a0) * (I_d - b1 * K1)
            dA_beta = -a0 * (b1 - b0) * K1
            dA_key = -a0 * b0 * (K1 - K0)
            alpha_contribs[t] = (states_base[t] @ dA_alpha) @ suffixes[t + 1]  # type: ignore[index]
            beta_contribs[t] = (states_base[t] @ dA_beta) @ suffixes[t + 1]  # type: ignore[index]
            key_contribs[t] = (states_base[t] @ dA_key) @ suffixes[t + 1]  # type: ignore[index]

    total_diff = states_bar[T] - states_base[T]
    reconstructed = init_contrib + np.sum(trans_contribs, axis=0) + np.sum(write_contribs, axis=0)
    res_fro = float(np.linalg.norm(total_diff - reconstructed, ord="fro"))

    accel_eig: Optional[float] = None
    if physical_basis is not None and T > 0:
        E = np.asarray(physical_basis, dtype=np.float64)
        W_base, _, _ = compute_transported_flux(A_seq)
        W_bar, _, _ = compute_transported_flux(A_bar_seq)
        delta_W = E.T @ (W_bar - W_base) @ E
        delta_W_sym = 0.5 * (delta_W + delta_W.T)
        accel_eig = float(np.max(np.linalg.eigvalsh(delta_W_sym)))

    return TrajectoryAttributionReport(
        total_state_diff=total_diff,
        initial_state_contrib=init_contrib,
        per_step_transition_contrib=trans_contribs,
        per_step_write_contrib=write_contribs,
        per_step_alpha_contrib=alpha_contribs,
        per_step_beta_contrib=beta_contribs,
        per_step_key_rot_contrib=key_contribs,
        conservation_residual_fro=res_fro,
        subspace_accelerated_erasure_max_eig=accel_eig,
    )


def optimize_quantized_injection_site(
    H_taps: Dict[int, np.ndarray],
    R_taps: Dict[int, np.ndarray],
    F_layers_by_word: Sequence[Sequence[np.ndarray]],
    mult_var_ops: Sequence[Callable[[np.ndarray], np.ndarray]],
    add_covs: Sequence[np.ndarray],
    D_read_by_word: Sequence[np.ndarray],
    V_read: np.ndarray,
    P_prior: np.ndarray,
    target_vecs_by_word: Sequence[np.ndarray],
    word_probs: Sequence[float],
    allowed_sites: Sequence[Tuple[int, int]],
    *,
    adapter_candidates: Optional[Sequence[np.ndarray]] = None,
) -> Dict[str, object]:
    """Evaluate exact conditional second-moment variational gains across `(tap_s, inject_d)` pairs.

    Propagates both deterministic linear operators `F_j(w)` and multiplicative quantization noise
    operators `V_j(M) = E[E_j M E_j^T]` plus additive covariance `Q_j`.
    """
    probs = np.asarray(word_probs, dtype=np.float64)
    probs = probs / np.sum(probs)
    L_total = len(mult_var_ops)
    d_state = add_covs[0].shape[0]
    P = np.asarray(P_prior, dtype=np.float64)
    V = np.asarray(V_read, dtype=np.float64)

    if adapter_candidates is None:
        adapter_candidates = [np.eye(d_state, dtype=np.float64)]

    site_scores: Dict[Tuple[int, int], float] = {}
    best_pair: Optional[Tuple[int, int]] = None
    best_gain = -float("inf")

    for s_idx, d_idx in allowed_sites:
        H_s = np.asarray(H_taps[s_idx], dtype=np.float64)
        R_s = np.asarray(R_taps[s_idx], dtype=np.float64)
        cov_Z = H_s @ P @ H_s.T + R_s

        max_B_gain = -float("inf")
        for B_raw in adapter_candidates:
            B = np.asarray(B_raw, dtype=np.float64)
            exp_gain = 0.0
            for w_idx, pi_w in enumerate(probs):
                C_cur = B @ H_s @ P
                M_cur = B @ cov_Z @ B.T
                for layer_j in range(d_idx, L_total):
                    F_j = np.asarray(F_layers_by_word[w_idx][layer_j], dtype=np.float64)
                    M_cur = F_j @ M_cur @ F_j.T + mult_var_ops[layer_j](M_cur) + np.asarray(add_covs[layer_j], dtype=np.float64)
                    C_cur = F_j @ C_cur
                D_w = np.asarray(D_read_by_word[w_idx], dtype=np.float64)
                a_w = np.asarray(target_vecs_by_word[w_idx], dtype=np.float64).reshape(-1, 1)
                K_mat = D_w @ M_cur @ D_w.T + V
                c_vec = D_w @ C_cur @ a_w
                gain_w = float((c_vec.T @ np.linalg.pinv(K_mat, rcond=1e-12) @ c_vec).item())
                exp_gain += float(pi_w) * gain_w
            if exp_gain > max_B_gain:
                max_B_gain = exp_gain

        site_scores[(s_idx, d_idx)] = max_B_gain
        if max_B_gain > best_gain:
            best_gain = max_B_gain
            best_pair = (s_idx, d_idx)

    base_var = sum(
        float(pi_w) * float((np.asarray(a_w).reshape(1, -1) @ P @ np.asarray(a_w).reshape(-1, 1)).item())
        for pi_w, a_w in zip(probs, target_vecs_by_word)
    )
    return {
        "best_site": best_pair,
        "best_explained_variance": best_gain,
        "min_bayes_mse": max(0.0, base_var - best_gain),
        "all_site_gains": {f"{s}->{d}": g for (s, d), g in site_scores.items()},
    }
