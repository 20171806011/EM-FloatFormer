"""Exact FP64 reference implementations for Gauge-Rotated Complex Gated DeltaNet.

Verifies:
1. Direct value-axis block-SO(2) rotated recurrence:
       M_t = alpha_t * (I - beta_t * k_t k_t^T) * M_{t-1} * R(-dtheta_t) + beta_t * k_t v_t^T
       y_t = M_t^T q_t
2. Exact gauge transformation (Theta_t = Theta_{t-1} + dtheta_t, M_tilde_t = M_t R(Theta_t)):
       M_tilde_t = alpha_t * (I - beta_t * k_t k_t^T) * M_tilde_{t-1} + beta_t * k_t (R(-Theta_t) v_t)^T
       y_t       = R(+Theta_t) * (M_tilde_t^T q_t)
   with arbitrary non-zero initial state M_0, segmented/chunked execution, and physical-coordinate
   restoration M_t = M_tilde_t R(-Theta_t) at signal-span end.
3. Homogeneous energy dissipation invariance theorem:
       ||M_t^{hom}||_F == ||P_{s:t} M_s||_F
   proving orthogonal value rotation changes phase transport without altering homogeneous dissipation.
4. Simultaneous Q/K + V gauge transformation reference:
       M_t = A_t U_t U_{t-1}^T M_{t-1} V_{t-1} V_t^T + beta_t k_t v_t^T
       M_tilde_t = U_t^T M_t V_t
"""
from __future__ import annotations

from typing import Any, Literal

import numpy as np

PairingLayout = Literal["half_split", "adjacent"]


def apply_block_so2_np(
    x: np.ndarray,
    theta: np.ndarray,
    *,
    layout: PairingLayout = "half_split",
) -> np.ndarray:
    """Apply block-diagonal SO(2) rotation R(theta) along the last axis of `x` in FP64.

    Convention (standard 2D counter-clockwise rotation on each complex plane (u, v)):
        [u', v'] = [u cos(th) - v sin(th),  u sin(th) + v cos(th)]
    so R(a) R(b) = R(a + b) and R(theta)^T = R(-theta).

    Shapes:
      x: (..., D) with even D
      theta: broadcastable to (..., 1) or (..., D//2)
    """
    arr = np.asarray(x, dtype=np.float64)
    th = np.asarray(theta, dtype=np.float64)
    d = arr.shape[-1]
    if d % 2 != 0:
        raise ValueError(f"Last dimension must be even for SO(2) rotation, got {d}")
    half = d // 2
    if th.ndim < arr.ndim:
        th = th[..., None]
    if th.shape[-1] == 1:
        th = np.broadcast_to(th, arr.shape[:-1] + (half,))
    elif th.shape[-1] != half:
        raise ValueError(f"theta last dim must be 1 or {half}, got {th.shape[-1]}")

    c = np.cos(th)
    s = np.sin(th)
    if layout == "half_split":
        u = arr[..., :half]
        v = arr[..., half:]
        u_rot = u * c - v * s
        v_rot = u * s + v * c
        return np.concatenate([u_rot, v_rot], axis=-1)
    if layout == "adjacent":
        u = arr[..., 0::2]
        v = arr[..., 1::2]
        out = np.empty_like(arr)
        out[..., 0::2] = u * c - v * s
        out[..., 1::2] = u * s + v * c
        return out
    raise ValueError(f"Unknown layout={layout!r}")


def apply_block_so2_matrix_right_np(
    m: np.ndarray,
    theta: np.ndarray,
    *,
    layout: PairingLayout = "half_split",
) -> np.ndarray:
    """Compute M @ R(theta) where M has shape (..., d_k, d_v) and R(theta) acts on d_v.

    Identity: for any row vector r, (r @ R(theta)) = (R(theta)^T r^T)^T = R(-theta) r.
    Therefore applying R(-theta) to the last axis of M yields exact M @ R(theta)!
    """
    return apply_block_so2_np(m, -np.asarray(theta, dtype=np.float64), layout=layout)


def apply_block_so2_matrix_left_np(
    m: np.ndarray,
    theta: np.ndarray,
    *,
    layout: PairingLayout = "half_split",
) -> np.ndarray:
    """Compute R(theta) @ M where M has shape (..., d_k, d_v) and R(theta) acts on d_k."""
    m_t = np.swapaxes(np.asarray(m, dtype=np.float64), -2, -1)
    rot_t = apply_block_so2_np(m_t, theta, layout=layout)
    return np.swapaxes(rot_t, -2, -1)


def _broadcast_kv_heads_np(arr: np.ndarray, num_v_heads: int) -> np.ndarray:
    h_k = int(arr.shape[-2])
    if h_k == num_v_heads:
        return arr
    if num_v_heads % h_k != 0:
        raise ValueError(f"num_v_heads={num_v_heads} not divisible by num_k_heads={h_k}")
    return np.repeat(arr, num_v_heads // h_k, axis=-2)


def _prep_dtheta_np(dtheta_seq: np.ndarray, bsz: int, seq_len: int, h_v: int, d_v: int) -> np.ndarray:
    dt = np.asarray(dtheta_seq, dtype=np.float64)
    if dt.ndim == 3:
        dt = dt[..., None]
    if dt.shape[:3] != (bsz, seq_len, h_v) or dt.shape[-1] not in (1, d_v // 2):
        raise ValueError(f"Unexpected dtheta_seq shape {dt.shape} for {(bsz, seq_len, h_v, d_v)}")
    return dt


def direct_v_rotated_gdn_np(
    q_seq: np.ndarray,
    k_seq: np.ndarray,
    v_seq: np.ndarray,
    alpha_seq: np.ndarray,
    beta_seq: np.ndarray,
    dtheta_seq: np.ndarray,
    *,
    m_init: np.ndarray | None = None,
    layout: PairingLayout = "half_split",
    return_states: bool = False,
) -> dict[str, np.ndarray]:
    """Direct FP64 value-rotated Gated DeltaNet recurrence (physical coordinate M_t):

        M_t = alpha_t * (I - beta_t k_t k_t^T) M_{t-1} R(-dtheta_t) + beta_t k_t v_t^T
        y_t = M_t^T q_t

    Note: M_{t-1} R(-dtheta_t) means stored value phasors rotate forward by +dtheta_t:
          (M_{t-1} R(-dtheta_t))^T q = R(+dtheta_t) (M_{t-1}^T q).
    """
    q_arr = np.asarray(q_seq, dtype=np.float64)
    k_arr = np.asarray(k_seq, dtype=np.float64)
    v_arr = np.asarray(v_seq, dtype=np.float64)
    a_arr = np.asarray(alpha_seq, dtype=np.float64)
    b_arr = np.asarray(beta_seq, dtype=np.float64)

    bsz, seq_len, h_v, d_v = v_arr.shape
    d_k = k_arr.shape[-1]
    q_v = _broadcast_kv_heads_np(q_arr, h_v)
    k_v = _broadcast_kv_heads_np(k_arr, h_v)
    dt_arr = _prep_dtheta_np(dtheta_seq, bsz, seq_len, h_v, d_v)

    m_state = (
        np.zeros((bsz, h_v, d_k, d_v), dtype=np.float64)
        if m_init is None
        else np.asarray(m_init, dtype=np.float64).copy()
    )
    y_out = np.empty((bsz, seq_len, h_v, d_v), dtype=np.float64)
    states_seq = np.empty((bsz, seq_len, h_v, d_k, d_v), dtype=np.float64) if return_states else None

    for t in range(seq_len):
        kt = k_v[:, t, :, :]       # (B, H_v, d_k)
        qt = q_v[:, t, :, :]       # (B, H_v, d_k)
        vt = v_arr[:, t, :, :]     # (B, H_v, d_v)
        at = a_arr[:, t, :][..., None, None]  # (B, H_v, 1, 1)
        bt = b_arr[:, t, :][..., None]        # (B, H_v, 1)
        dth = dt_arr[:, t, :, :]              # (B, H_v, 1 or d_v/2)

        # Rotate previous physical state right by R(-dth) = R(dth)^T, then decay by alpha_t
        m_rot = apply_block_so2_matrix_right_np(m_state, -dth[:, :, None, :], layout=layout)
        m_dec = m_rot * at
        kv_mem = np.sum(m_dec * kt[..., None], axis=-2)  # (B, H_v, d_v)
        delta = (vt - kv_mem) * bt
        m_state = m_dec + kt[..., None] * delta[:, :, None, :]
        y_out[:, t, :, :] = np.sum(m_state * qt[..., None], axis=-2)
        if states_seq is not None:
            states_seq[:, t] = m_state

    out: dict[str, np.ndarray] = {"y": y_out, "m_final": m_state}
    if states_seq is not None:
        out["states"] = states_seq
    return out


def standard_gdn_core_np(
    q_seq: np.ndarray,
    k_seq: np.ndarray,
    v_seq: np.ndarray,
    alpha_seq: np.ndarray,
    beta_seq: np.ndarray,
    *,
    m_init: np.ndarray | None = None,
) -> dict[str, np.ndarray]:
    """Exact standard unrotated HuggingFace column-wise Gated DeltaNet core in FP64."""
    q_arr = np.asarray(q_seq, dtype=np.float64)
    k_arr = np.asarray(k_seq, dtype=np.float64)
    v_arr = np.asarray(v_seq, dtype=np.float64)
    a_arr = np.asarray(alpha_seq, dtype=np.float64)
    b_arr = np.asarray(beta_seq, dtype=np.float64)

    bsz, seq_len, h_v, d_v = v_arr.shape
    d_k = k_arr.shape[-1]
    q_v = _broadcast_kv_heads_np(q_arr, h_v)
    k_v = _broadcast_kv_heads_np(k_arr, h_v)

    m_state = (
        np.zeros((bsz, h_v, d_k, d_v), dtype=np.float64)
        if m_init is None
        else np.asarray(m_init, dtype=np.float64).copy()
    )
    y_out = np.empty((bsz, seq_len, h_v, d_v), dtype=np.float64)

    for t in range(seq_len):
        kt = k_v[:, t, :, :]
        qt = q_v[:, t, :, :]
        vt = v_arr[:, t, :, :]
        at = a_arr[:, t, :][..., None, None]
        bt = b_arr[:, t, :][..., None]

        m_state = m_state * at
        kv_mem = np.sum(m_state * kt[..., None], axis=-2)
        delta = (vt - kv_mem) * bt
        m_state = m_state + kt[..., None] * delta[:, :, None, :]
        y_out[:, t, :, :] = np.sum(m_state * qt[..., None], axis=-2)

    return {"y": y_out, "m_final": m_state}


def gauge_v_rotated_gdn_np(
    q_seq: np.ndarray,
    k_seq: np.ndarray,
    v_seq: np.ndarray,
    alpha_seq: np.ndarray,
    beta_seq: np.ndarray,
    dtheta_seq: np.ndarray,
    *,
    m_init_physical: np.ndarray | None = None,
    m_init_gauge: np.ndarray | None = None,
    theta_init: np.ndarray | None = None,
    layout: PairingLayout = "half_split",
    restore_physical: bool = True,
) -> dict[str, np.ndarray]:
    """Exact gauge-transformed execution calling unmodified `standard_gdn_core_np`.

    Supports both:
      - Starting from physical state M_0 (with optional theta_init, converted to M_tilde_0 = M_0 R(theta_0))
      - Starting directly from cached gauge state (M_tilde_0, theta_0)
      - Optionally restoring physical state M_T = M_tilde_T R(-Theta_T) at segment end.
    """
    if m_init_physical is not None and m_init_gauge is not None:
        raise ValueError("Specify at most one of m_init_physical or m_init_gauge")

    v_arr = np.asarray(v_seq, dtype=np.float64)
    bsz, seq_len, h_v, d_v = v_arr.shape
    d_k = np.asarray(k_seq).shape[-1]
    dt_arr = _prep_dtheta_np(dtheta_seq, bsz, seq_len, h_v, d_v)

    th0 = (
        np.zeros((bsz, h_v, dt_arr.shape[-1]), dtype=np.float64)
        if theta_init is None
        else np.asarray(theta_init, dtype=np.float64).reshape(bsz, h_v, dt_arr.shape[-1])
    )
    theta_cum = th0[:, None, :, :] + np.cumsum(dt_arr, axis=1)  # (B, T, H_v, 1 or d_v/2)
    theta_final = theta_cum[:, -1, :, :] if seq_len > 0 else th0

    if m_init_gauge is not None:
        m_tilde_0 = np.asarray(m_init_gauge, dtype=np.float64).copy()
    elif m_init_physical is not None:
        m_tilde_0 = apply_block_so2_matrix_right_np(
            np.asarray(m_init_physical, dtype=np.float64),
            th0[:, :, None, :],
            layout=layout,
        )
    else:
        m_tilde_0 = np.zeros((bsz, h_v, d_k, d_v), dtype=np.float64)

    v_tilde = apply_block_so2_np(v_arr, -theta_cum, layout=layout)
    core = standard_gdn_core_np(q_seq, k_seq, v_tilde, alpha_seq, beta_seq, m_init=m_tilde_0)
    y_phys = apply_block_so2_np(core["y"], theta_cum, layout=layout)
    m_tilde_final = core["m_final"]
    m_phys_final = (
        apply_block_so2_matrix_right_np(m_tilde_final, -theta_final[:, :, None, :], layout=layout)
        if restore_physical
        else None
    )
    out: dict[str, Any] = {
        "y": y_phys,
        "m_tilde_final": m_tilde_final,
        "theta_final": theta_final,
        "theta_seq": theta_cum,
    }
    if m_phys_final is not None:
        out["m_final"] = m_phys_final
    return out


def verify_homogeneous_dissipation_invariance_np(
    k_seq: np.ndarray,
    alpha_seq: np.ndarray,
    beta_seq: np.ndarray,
    dtheta_seq: np.ndarray,
    m_init: np.ndarray,
    *,
    layout: PairingLayout = "half_split",
) -> dict[str, float]:
    """Verify ||M_t^{hom}||_F == ||P_{s:t} M_s||_F (Astra Correction #1).

    Sets v_seq = 0 (pure homogeneous propagation) and compares Frobenius norms of
    unrotated vs arbitrarily rotated GDN states at every step.
    """
    bsz, seq_len, h_k, d_k = np.asarray(k_seq).shape
    h_v = np.asarray(alpha_seq).shape[2]
    d_v = np.asarray(m_init).shape[-1]
    zeros_v = np.zeros((bsz, seq_len, h_v, d_v), dtype=np.float64)
    zeros_q = np.zeros((bsz, seq_len, h_k, d_k), dtype=np.float64)
    zeros_dt = np.zeros_like(np.asarray(dtheta_seq, dtype=np.float64))

    rot = direct_v_rotated_gdn_np(
        zeros_q, k_seq, zeros_v, alpha_seq, beta_seq, dtheta_seq,
        m_init=m_init, layout=layout, return_states=True,
    )
    unrot = direct_v_rotated_gdn_np(
        zeros_q, k_seq, zeros_v, alpha_seq, beta_seq, zeros_dt,
        m_init=m_init, layout=layout, return_states=True,
    )
    norm_rot = np.linalg.norm(rot["states"], axis=(-2, -1))
    norm_unrot = np.linalg.norm(unrot["states"], axis=(-2, -1))
    max_norm_diff = float(np.max(np.abs(norm_rot - norm_unrot)))
    max_state_diff = float(np.max(np.abs(rot["states"] - unrot["states"])))
    return {
        "max_frobenius_norm_diff": max_norm_diff,
        "max_state_entry_diff_nonzero_rotation": max_state_diff,
        "final_norm_rot_mean": float(np.mean(norm_rot[:, -1])),
        "final_norm_unrot_mean": float(np.mean(norm_unrot[:, -1])),
    }


def direct_and_gauge_qkv_rotated_gdn_np(
    q_seq: np.ndarray,
    k_seq: np.ndarray,
    v_seq: np.ndarray,
    alpha_seq: np.ndarray,
    beta_seq: np.ndarray,
    dpsi_k_seq: np.ndarray,
    dtheta_v_seq: np.ndarray,
    *,
    m_init: np.ndarray | None = None,
    layout: PairingLayout = "half_split",
) -> dict[str, float]:
    """Bonus Gate-0 verifier for Astra Section 2.7 simultaneous Q/K + V gauge equivalence:

        M_t = alpha_t (I - beta_t k_t k_t^T) R_k(dpsi_t) M_{t-1} R_v(-dtheta_t) + beta_t k_t v_t^T
        M_tilde_t = U_t^T M_t V_t  ==>  standard GDN on (U_t^T q_t, U_t^T k_t, V_t^T v_t), y_t = V_t y_tilde_t.
    """
    q_arr = np.asarray(q_seq, dtype=np.float64)
    k_arr = np.asarray(k_seq, dtype=np.float64)
    v_arr = np.asarray(v_seq, dtype=np.float64)
    a_arr = np.asarray(alpha_seq, dtype=np.float64)
    b_arr = np.asarray(beta_seq, dtype=np.float64)

    bsz, seq_len, h_v, d_v = v_arr.shape
    d_k = k_arr.shape[-1]
    q_v = _broadcast_kv_heads_np(q_arr, h_v)
    k_v = _broadcast_kv_heads_np(k_arr, h_v)
    dpsi = _prep_dtheta_np(dpsi_k_seq, bsz, seq_len, h_v, d_k)
    dth = _prep_dtheta_np(dtheta_v_seq, bsz, seq_len, h_v, d_v)

    # Direct recurrence
    m_dir = (
        np.zeros((bsz, h_v, d_k, d_v), dtype=np.float64)
        if m_init is None
        else np.asarray(m_init, dtype=np.float64).copy()
    )
    y_dir = np.empty((bsz, seq_len, h_v, d_v), dtype=np.float64)
    for t in range(seq_len):
        kt = k_v[:, t, :, :]
        qt = q_v[:, t, :, :]
        vt = v_arr[:, t, :, :]
        at = a_arr[:, t, :][..., None, None]
        bt = b_arr[:, t, :][..., None]
        m_step = apply_block_so2_matrix_left_np(m_dir, dpsi[:, t, :, None, :], layout=layout)
        m_step = apply_block_so2_matrix_right_np(m_step, -dth[:, t, :, None, :], layout=layout)
        m_dec = m_step * at
        kv_mem = np.sum(m_dec * kt[..., None], axis=-2)
        delta = (vt - kv_mem) * bt
        m_dir = m_dec + kt[..., None] * delta[:, :, None, :]
        y_dir[:, t, :, :] = np.sum(m_dir * qt[..., None], axis=-2)

    # Gauge recurrence (psi_0 = 0, theta_0 = 0 => M_tilde_0 = M_0)
    psi_cum = np.cumsum(dpsi, axis=1)
    th_cum = np.cumsum(dth, axis=1)
    q_tilde = apply_block_so2_np(q_v, -psi_cum, layout=layout)
    k_tilde = apply_block_so2_np(k_v, -psi_cum, layout=layout)
    v_tilde = apply_block_so2_np(v_arr, -th_cum, layout=layout)
    core = standard_gdn_core_np(q_tilde, k_tilde, v_tilde, a_arr, b_arr, m_init=m_init)
    y_gauge = apply_block_so2_np(core["y"], th_cum, layout=layout)
    m_gauge_phys = apply_block_so2_matrix_left_np(core["m_final"], psi_cum[:, -1, :, None, :], layout=layout)
    m_gauge_phys = apply_block_so2_matrix_right_np(m_gauge_phys, -th_cum[:, -1, :, None, :], layout=layout)

    return {
        "max_y_diff": float(np.max(np.abs(y_dir - y_gauge))),
        "max_m_final_diff": float(np.max(np.abs(m_dir - m_gauge_phys))),
    }
