"""Gated-DeltaNet mechanistic dissection, FP64 transport-key dissipation, and chunked sequence KL.

Implements:
1. Exact row-wise Gated-DeltaNet recurrence S_t = S_{t-1} A_t + B_t, A_t = alpha_t (I - beta_t k_t k_t^T),
   B_t = beta_t v_t k_t^T, y_t = S_t q_t, isomorphic via transpose S_t = M_t^T to HuggingFace
   Qwen3_5GatedDeltaNet's column-wise state M_t.
2. Exact FP64 transport-key dissipation matrix W_{a:b} = I - P_{a:b} P_{a:b}^T cross-checked
   against the telescoping sum, plus physical-subspace projection E^T (W_bar - W_base) E.
3. Exact two-pass chunked online-LSE full-vocabulary inter-model KL(P_base || P_pert).
4. Optional PyTorch PreCliffBF16Shortcut (un-gated and prefix hard-gated m_EM in {0, 1}) and
   Qwen3_5GatedDeltaNet factor extraction + counterfactual replay helpers.
"""
from __future__ import annotations

import math
import os
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

try:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F

    HAS_TORCH = True
except ImportError:
    torch = None  # type: ignore[assignment]
    nn = None  # type: ignore[assignment]
    F = None  # type: ignore[assignment]
    HAS_TORCH = False


# =============================================================================
# 1. Pure-NumPy FP64 Gated-DeltaNet Replay & Dissipation Matrix Engine
# =============================================================================

def _broadcast_kv_heads_np(arr: np.ndarray, num_v_heads: int) -> np.ndarray:
    """Broadcast (..., H_k, D) -> (..., H_v, D) using GVA repeat_interleave."""
    h_k = int(arr.shape[-2])
    if h_k == num_v_heads:
        return arr
    if num_v_heads % h_k != 0:
        raise ValueError(f"num_v_heads={num_v_heads} must be divisible by num_k_heads={h_k}")
    return np.repeat(arr, num_v_heads // h_k, axis=-2)


def replay_deltanet_np(
    k_seq: np.ndarray,
    alpha_seq: np.ndarray,
    beta_seq: np.ndarray,
    v_seq: np.ndarray,
    q_seq: np.ndarray,
    s_init: Optional[np.ndarray] = None,
    return_states: bool = False,
) -> Dict[str, np.ndarray]:
    """Row-wise Gated-DeltaNet replay in FP64.

    Shapes:
      k_seq: (B, L, H_k, d_k)
      alpha_seq: (B, L, H_v)
      beta_seq: (B, L, H_v)
      v_seq: (B, L, H_v, d_v)
      q_seq: (B, L, H_k, d_k)  (already scaled by d_k^{-1/2})
      s_init: optional (B, H_v, d_v, d_k)
    """
    k_arr = np.asarray(k_seq, dtype=np.float64)
    a_arr = np.asarray(alpha_seq, dtype=np.float64)
    b_arr = np.asarray(beta_seq, dtype=np.float64)
    v_arr = np.asarray(v_seq, dtype=np.float64)
    q_arr = np.asarray(q_seq, dtype=np.float64)

    bsz, seq_len, h_v, d_v = v_arr.shape
    d_k = k_arr.shape[-1]
    k_v = _broadcast_kv_heads_np(k_arr, h_v)
    q_v = _broadcast_kv_heads_np(q_arr, h_v)

    state = (
        np.zeros((bsz, h_v, d_v, d_k), dtype=np.float64)
        if s_init is None
        else np.asarray(s_init, dtype=np.float64).copy()
    )
    y_out = np.empty((bsz, seq_len, h_v, d_v), dtype=np.float64)
    states_seq = np.empty((bsz, seq_len, h_v, d_v, d_k), dtype=np.float64) if return_states else None

    for t in range(seq_len):
        kt = k_v[:, t, :, :]  # (B, H_v, d_k)
        qt = q_v[:, t, :, :]  # (B, H_v, d_k)
        vt = v_arr[:, t, :, :]  # (B, H_v, d_v)
        at = a_arr[:, t, :][..., None]  # (B, H_v, 1)
        bt = b_arr[:, t, :][..., None]  # (B, H_v, 1)

        proj = np.einsum("bhvk,bhk->bhv", state, kt)
        delta = bt * (vt - at * proj)
        state = at[..., None] * state + delta[..., None] * kt[:, :, None, :]
        y_out[:, t, :, :] = np.einsum("bhvk,bhk->bhv", state, qt)
        if states_seq is not None:
            states_seq[:, t] = state

    out: Dict[str, np.ndarray] = {"y": y_out, "s_final": state}
    if states_seq is not None:
        out["states"] = states_seq
    return out


def hf_column_deltanet_np(
    k_seq: np.ndarray,
    alpha_seq: np.ndarray,
    beta_seq: np.ndarray,
    v_seq: np.ndarray,
    q_seq: np.ndarray,
    m_init: Optional[np.ndarray] = None,
) -> Dict[str, np.ndarray]:
    """Exact HuggingFace `torch_recurrent_gated_delta_rule` column-wise M_t in FP64 for isomorphism checks."""
    k_arr = np.asarray(k_seq, dtype=np.float64)
    a_arr = np.asarray(alpha_seq, dtype=np.float64)
    b_arr = np.asarray(beta_seq, dtype=np.float64)
    v_arr = np.asarray(v_seq, dtype=np.float64)
    q_arr = np.asarray(q_seq, dtype=np.float64)

    bsz, seq_len, h_v, d_v = v_arr.shape
    d_k = k_arr.shape[-1]
    k_v = _broadcast_kv_heads_np(k_arr, h_v)
    q_v = _broadcast_kv_heads_np(q_arr, h_v)

    m_state = (
        np.zeros((bsz, h_v, d_k, d_v), dtype=np.float64)
        if m_init is None
        else np.asarray(m_init, dtype=np.float64).copy()
    )
    y_out = np.empty((bsz, seq_len, h_v, d_v), dtype=np.float64)
    for t in range(seq_len):
        kt = k_v[:, t, :, :]  # (B, H_v, d_k)
        qt = q_v[:, t, :, :]
        vt = v_arr[:, t, :, :]
        at = a_arr[:, t, :][..., None, None]  # (B, H_v, 1, 1)
        bt = b_arr[:, t, :][..., None]  # (B, H_v, 1)

        m_state = m_state * at
        kv_mem = np.sum(m_state * kt[..., None], axis=-2)  # (B, H_v, d_v)
        delta = (vt - kv_mem) * bt
        m_state = m_state + kt[..., None] * delta[:, :, None, :]
        y_out[:, t, :, :] = np.sum(m_state * qt[..., None], axis=-2)
    return {"y": y_out, "m_final": m_state}


def compute_dissipation_matrix_fp64(
    k_seq: np.ndarray,
    alpha_seq: np.ndarray,
    beta_seq: np.ndarray,
    a: int,
    b: int,
    tol_identity: float = 1e-10,
    tol_psd: float = 1e-11,
) -> Dict[str, Any]:
    """Compute exact FP64 window dissipation W_{a:b} = I - P_{a:b} P_{a:b}^T for one head/trajectory.

    Args:
      k_seq: (L, d_k) unit-normalized keys
      alpha_seq: (L,) decay factors in (0, 1]
      beta_seq: (L,) step sizes in (0, 1)
      a, b: inclusive token indices [a, b] with 0 <= a <= b < L
    """
    k_arr = np.asarray(k_seq, dtype=np.float64)
    a_arr = np.asarray(alpha_seq, dtype=np.float64)
    b_arr = np.asarray(beta_seq, dtype=np.float64)
    seq_len, d_k = k_arr.shape
    if not (0 <= a <= b < seq_len):
        raise ValueError(f"Invalid window [{a}, {b}] for seq_len={seq_len}")

    eye = np.eye(d_k, dtype=np.float64)
    p_prod = eye.copy()
    w_sum = np.zeros((d_k, d_k), dtype=np.float64)

    for t in range(a, b + 1):
        kt = k_arr[t]
        at = float(a_arr[t])
        bt = float(b_arr[t])
        rk = float(kt @ kt)
        kk_t = np.outer(kt, kt)

        # Single-step dissipation: I - A_t A_t^T
        # A_t = alpha_t (I - beta_t k k^T), so A_t A_t^T = alpha_t^2 (I - (2 beta_t - beta_t^2 r_k) k k^T)
        step_diss = (1.0 - at * at) * eye + (at * at) * (2.0 * bt - bt * bt * rk) * kk_t
        w_sum += p_prod @ step_diss @ p_prod.T
        a_mat = at * (eye - bt * kk_t)
        p_prod = p_prod @ a_mat

    w_gram = eye - (p_prod @ p_prod.T)
    identity_frob_err = float(np.linalg.norm(w_sum - w_gram, ord="fro"))
    if identity_frob_err > tol_identity:
        raise AssertionError(f"W_{{a:b}} telescoping vs Gram mismatch: {identity_frob_err:.3e} > {tol_identity:.3e}")

    w_sym = 0.5 * (w_gram + w_gram.T)
    min_eig = float(np.min(np.linalg.eigvalsh(w_sym)))
    if min_eig < -tol_psd:
        raise AssertionError(f"W_{{a:b}} PSD check failed: min_eig={min_eig:.3e} < -{tol_psd:.3e}")

    return {
        "W": w_sym,
        "P": p_prod,
        "identity_frob_err": identity_frob_err,
        "min_eig": min_eig,
    }


def summarize_dissipation_diff(
    w_bar: np.ndarray,
    w_base: np.ndarray,
    e_basis: Optional[np.ndarray] = None,
) -> Dict[str, Any]:
    """Summarize spectrum of Delta_W = W_bar - W_base and optional subspace E^T Delta_W E."""
    delta_w = 0.5 * ((w_bar - w_base) + (w_bar - w_base).T)
    eigs = np.linalg.eigvalsh(delta_w)
    pos_eigs = eigs[eigs > 0.0]
    neg_eigs = eigs[eigs < 0.0]

    out: Dict[str, Any] = {
        "lambda_max": float(eigs[-1]),
        "lambda_min": float(eigs[0]),
        "pos_spectral_mass": float(np.sum(pos_eigs)),
        "neg_spectral_mass": float(np.sum(neg_eigs)),
        "trace": float(np.sum(eigs)),
        "frob_norm": float(np.linalg.norm(delta_w, ord="fro")),
        "spectral_norm": float(np.max(np.abs(eigs))),
    }
    if e_basis is not None:
        e_arr = np.asarray(e_basis, dtype=np.float64)
        sub = e_arr.T @ delta_w @ e_arr
        sub = 0.5 * (sub + sub.T)
        sub_eigs = np.linalg.eigvalsh(sub)
        out["subspace_lambda_max"] = float(sub_eigs[-1])
        out["subspace_lambda_min"] = float(sub_eigs[0])
        out["subspace_trace_mean"] = float(np.mean(sub_eigs))
        out["subspace_pos_mass"] = float(np.sum(sub_eigs[sub_eigs > 0.0]))
        out["accelerated_erasure_flag"] = bool(sub_eigs[-1] > 1e-10)
    return out


def fit_physical_discriminant_basis_np(
    row_states_tr: np.ndarray,
    labels_tr: np.ndarray,
    num_classes: int = 16,
    rank: int = 15,
) -> np.ndarray:
    """Fit orthonormal row-subspace basis E in R^{d_k x r} strictly on train split.

    Args:
      row_states_tr: (N_tr, d_v, d_k) or (N_tr, d_k) row-state vectors/matrices of frozen S0.
    """
    x = np.asarray(row_states_tr, dtype=np.float64)
    y = np.asarray(labels_tr, dtype=np.int64)
    if x.ndim == 3:
        # Energy-weighted SVD across value-row projections of between-class state centroids
        global_s = np.mean(x, axis=0)  # (d_v, d_k)
        diffs = []
        for c in range(num_classes):
            mask = y == c
            if np.any(mask):
                p_c = float(np.mean(mask))
                diffs.append(math.sqrt(p_c) * (np.mean(x[mask], axis=0) - global_s))
        mat = np.concatenate(diffs, axis=0)  # (C*d_v, d_k)
    elif x.ndim == 2:
        global_v = np.mean(x, axis=0)
        diffs = []
        for c in range(num_classes):
            mask = y == c
            if np.any(mask):
                p_c = float(np.mean(mask))
                diffs.append(math.sqrt(p_c) * (np.mean(x[mask], axis=0) - global_v))
        mat = np.stack(diffs, axis=0)
    else:
        raise ValueError(f"Expected 2D or 3D row_states_tr, got {x.shape}")

    _, _, vt = np.linalg.svd(mat, full_matrices=False)
    r_use = min(rank, vt.shape[0], vt.shape[1])
    return vt[:r_use].T.copy()  # (d_k, r_use), orthonormal columns


def chunked_vocab_kl_np(
    h_base: np.ndarray,
    h_pert: np.ndarray,
    lm_head_w: np.ndarray,
    attn_mask: Optional[np.ndarray] = None,
    vocab_chunk: int = 32768,
) -> Dict[str, float]:
    """Pure-NumPy two-pass chunked online-LSE forward KL(P_base || P_pert) for CPU tests."""
    hb = np.asarray(h_base, dtype=np.float64)
    hp = np.asarray(h_pert, dtype=np.float64)
    w = np.asarray(lm_head_w, dtype=np.float64)
    bsz, seq_len, _ = hb.shape
    if attn_mask is None:
        valid = np.ones((bsz, seq_len), dtype=bool)
    else:
        valid = np.asarray(attn_mask, dtype=bool)

    hb_flat = hb[valid]  # (M, D)
    hp_flat = hp[valid]
    m_tok = hb_flat.shape[0]
    v_total = w.shape[0]
    if m_tok == 0:
        return {"mean_token_kl_nat": 0.0, "mean_seq_kl_nat": 0.0, "max_token_kl_nat": 0.0, "max_abs_logit_diff": 0.0}

    max_b = np.full(m_tok, -np.inf, dtype=np.float64)
    sum_b = np.zeros(m_tok, dtype=np.float64)
    max_p = np.full(m_tok, -np.inf, dtype=np.float64)
    sum_p = np.zeros(m_tok, dtype=np.float64)
    max_logit_diff = 0.0

    for v0 in range(0, v_total, vocab_chunk):
        v1 = min(v_total, v0 + vocab_chunk)
        wc = w[v0:v1]
        lb = hb_flat @ wc.T
        lp = hp_flat @ wc.T
        max_logit_diff = max(max_logit_diff, float(np.max(np.abs(lb - lp))))

        cb = np.max(lb, axis=-1)
        nb = np.maximum(max_b, cb)
        sum_b = sum_b * np.exp(max_b - nb) + np.sum(np.exp(lb - nb[:, None]), axis=-1)
        max_b = nb

        cp = np.max(lp, axis=-1)
        np_ = np.maximum(max_p, cp)
        sum_p = sum_p * np.exp(max_p - np_) + np.sum(np.exp(lp - np_[:, None]), axis=-1)
        max_p = np_

    lse_b = max_b + np.log(sum_b)
    lse_p = max_p + np.log(sum_p)
    kl_tok = np.zeros(m_tok, dtype=np.float64)
    for v0 in range(0, v_total, vocab_chunk):
        v1 = min(v_total, v0 + vocab_chunk)
        wc = w[v0:v1]
        log_pb = (hb_flat @ wc.T) - lse_b[:, None]
        log_pp = (hp_flat @ wc.T) - lse_p[:, None]
        pb = np.exp(log_pb)
        kl_tok += np.sum(pb * (log_pb - log_pp), axis=-1)

    kl_tok = np.maximum(kl_tok, 0.0)
    total_kl = float(np.sum(kl_tok))
    return {
        "mean_token_kl_nat": float(total_kl / m_tok),
        "mean_seq_kl_nat": float(total_kl / max(1, bsz)),
        "max_token_kl_nat": float(np.max(kl_tok)),
        "max_abs_logit_diff": float(max_logit_diff),
        "n_tokens": int(m_tok),
        "n_sequences": int(bsz),
    }


# =============================================================================
# 2. PyTorch Shortcut, Qwen3_5GatedDeltaNet Hooks, & GPU Chunked KL
# =============================================================================

if HAS_TORCH:

    def rmsnorm_torch(x: torch.Tensor, eps: float = 1e-6) -> torch.Tensor:
        xf = x.float()
        return (xf * torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + eps)).to(x.dtype)

    def l2norm_torch(x: torch.Tensor, dim: int = -1, eps: float = 1e-6) -> torch.Tensor:
        inv_norm = torch.rsqrt((x * x).sum(dim=dim, keepdim=True) + eps)
        return x * inv_norm

    class PreCliffBF16Shortcut(nn.Module):
        """W4-Theorem-2-compliant zero-init r_tap=64 BF16 shortcut with optional prefix hard-gating.

        When `em_mask` is None: un-gated Stage 8B-2 `S3` forward.
        When `em_mask` is provided (shape `(B, L)` or `(B, L, 1)` with values in `{0, 1}`):
        active solely where `em_mask == 1` (`[0:n_soft]`), and strictly `0.0` (leaving `h_inj`
        bit-identical!) on post-prefix prose and all pure-text positions.
        """

        def __init__(self, hidden_size: int = 2560, r_tap: int = 64, eps: float = 1e-6) -> None:
            super().__init__()
            self.hidden_size = int(hidden_size)
            self.r_tap = int(r_tap)
            self.eps = float(eps)

            self.w_down = nn.Linear(self.hidden_size, self.r_tap, bias=False, dtype=torch.bfloat16)
            self.w_up = nn.Linear(self.r_tap, self.hidden_size, bias=False, dtype=torch.bfloat16)
            self.alpha_gate = nn.Parameter(torch.zeros(1, dtype=torch.bfloat16))
            self.reset_parameters()

        def reset_parameters(self) -> None:
            with torch.no_grad():
                w_tmp = torch.empty((self.r_tap, self.hidden_size), dtype=torch.float32)
                nn.init.kaiming_uniform_(w_tmp, a=math.sqrt(5.0))
                self.w_down.weight.copy_(w_tmp.to(torch.bfloat16))
                self.w_up.weight.zero_()
                self.alpha_gate.zero_()

        def param_count(self) -> int:
            return int(sum(p.numel() for p in self.parameters() if p.requires_grad))

        def bf16_bytes(self) -> int:
            for name, p in self.named_parameters():
                if p.dtype != torch.bfloat16:
                    raise AssertionError(f"Shortcut param {name} must be bfloat16, got {p.dtype}")
            return int(sum(p.numel() * p.element_size() for p in self.parameters()))

        def forward(
            self,
            h_inj: torch.Tensor,
            h_early: torch.Tensor,
            em_mask: Optional[torch.Tensor] = None,
        ) -> torch.Tensor:
            if em_mask is not None:
                m_3d = em_mask.unsqueeze(-1) if em_mask.ndim == 2 else em_mask
                if not bool((m_3d != 0).any()):
                    return h_inj
            xf = h_early.float()
            h_norm = (xf * torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + self.eps)).to(torch.bfloat16)
            low_rank = F.linear(h_norm, self.w_down.weight)
            delta_bf16 = F.linear(low_rank, self.w_up.weight)
            gate = 1.0 + torch.tanh(self.alpha_gate.float())
            delta_f32 = gate * delta_bf16.float()
            if em_mask is not None:
                m_3d = em_mask.unsqueeze(-1) if em_mask.ndim == 2 else em_mask
                out_f32 = torch.where(m_3d > 0.5, h_inj.float() + delta_f32, h_inj.float())
                return out_f32.to(h_inj.dtype)
            return (h_inj.float() + delta_f32).to(h_inj.dtype)

    class BF16MasterAdamW:
        """FP32 master-weight AdamW keeping module parameters strictly BF16."""

        def __init__(self, module: nn.Module, lr: float = 2.5e-3, weight_decay: float = 1e-2) -> None:
            self.bf16_params: List[nn.Parameter] = [p for p in module.parameters() if p.requires_grad]
            self.fp32_master: List[nn.Parameter] = [
                nn.Parameter(p.detach().float().clone()) for p in self.bf16_params
            ]
            self.opt = torch.optim.AdamW(self.fp32_master, lr=lr, weight_decay=weight_decay)

        def zero_grad(self) -> None:
            for p in self.bf16_params:
                p.grad = None
            self.opt.zero_grad(set_to_none=True)

        def step(self, max_grad_norm: float = 1.0) -> None:
            for p_bf16, p_fp32 in zip(self.bf16_params, self.fp32_master):
                if p_bf16.grad is not None:
                    p_fp32.grad = p_bf16.grad.detach().float()
            torch.nn.utils.clip_grad_norm_(self.fp32_master, max_grad_norm)
            self.opt.step()
            with torch.no_grad():
                for p_bf16, p_fp32 in zip(self.bf16_params, self.fp32_master):
                    p_bf16.copy_(p_fp32.to(torch.bfloat16))

    def replay_deltanet_torch(
        k_seq: torch.Tensor,
        alpha_seq: torch.Tensor,
        beta_seq: torch.Tensor,
        v_seq: torch.Tensor,
        q_seq: torch.Tensor,
        s_init: Optional[torch.Tensor] = None,
        compute_dtype: torch.dtype = torch.float32,
        return_states: bool = False,
    ) -> Dict[str, torch.Tensor]:
        """Batched PyTorch row-wise Gated-DeltaNet replay on CPU or CUDA."""
        k_t = k_seq.to(dtype=compute_dtype)
        a_t = alpha_seq.to(dtype=compute_dtype)
        b_t = beta_seq.to(dtype=compute_dtype)
        v_t = v_seq.to(dtype=compute_dtype)
        q_t = q_seq.to(dtype=compute_dtype)

        bsz, seq_len, h_v, d_v = v_t.shape
        d_k = k_t.shape[-1]
        h_k = k_t.shape[-2]
        if h_k != h_v:
            rep = h_v // h_k
            k_t = k_t.repeat_interleave(rep, dim=2)
            q_t = q_t.repeat_interleave(rep, dim=2)

        state = (
            torch.zeros((bsz, h_v, d_v, d_k), device=v_t.device, dtype=compute_dtype)
            if s_init is None
            else s_init.to(device=v_t.device, dtype=compute_dtype).clone()
        )
        y_out = torch.empty((bsz, seq_len, h_v, d_v), device=v_t.device, dtype=compute_dtype)
        states_seq = (
            torch.empty((bsz, seq_len, h_v, d_v, d_k), device=v_t.device, dtype=compute_dtype)
            if return_states
            else None
        )

        for t in range(seq_len):
            kt = k_t[:, t]  # (B, H_v, d_k)
            qt = q_t[:, t]  # (B, H_v, d_k)
            vt = v_t[:, t]  # (B, H_v, d_v)
            at = a_t[:, t].unsqueeze(-1)  # (B, H_v, 1)
            bt = b_t[:, t].unsqueeze(-1)  # (B, H_v, 1)

            proj = torch.einsum("bhvk,bhk->bhv", state, kt)
            delta = bt * (vt - at * proj)
            state = at.unsqueeze(-1) * state + delta.unsqueeze(-1) * kt.unsqueeze(-2)
            y_out[:, t] = torch.einsum("bhvk,bhk->bhv", state, qt)
            if states_seq is not None:
                states_seq[:, t] = state

        res: Dict[str, torch.Tensor] = {"y": y_out, "s_final": state}
        if states_seq is not None:
            res["states"] = states_seq
        return res

    @torch.no_grad()
    def extract_qwen35_gdn_factors(
        gdn_mod: nn.Module,
        hidden_states: torch.Tensor,
        attention_mask: Optional[torch.Tensor] = None,
        compute_dtype: torch.dtype = torch.float32,
        return_output: bool = True,
    ) -> Dict[str, torch.Tensor]:
        """Extract exact (k_t, alpha_t, beta_t, v_t, q_t, z_t) from Qwen3_5GatedDeltaNet pre-proj input."""
        x = hidden_states
        if attention_mask is not None and attention_mask.shape[1] > 1 and attention_mask.shape[0] > 1:
            if attention_mask.ndim == 2:
                x = x * attention_mask[:, :, None].to(x.dtype)

        bsz, seq_len, _ = x.shape
        num_k_heads = int(gdn_mod.num_k_heads)
        num_v_heads = int(gdn_mod.num_v_heads)
        head_k_dim = int(gdn_mod.head_k_dim)
        head_v_dim = int(gdn_mod.head_v_dim)
        key_dim = int(gdn_mod.key_dim)
        value_dim = int(gdn_mod.value_dim)

        qkv_proj = gdn_mod.in_proj_qkv(x)
        conv_out = gdn_mod.conv1d(qkv_proj.transpose(1, 2))[:, :, :seq_len]
        mixed_qkv = F.silu(conv_out).transpose(1, 2)

        query_raw, key_raw, value_raw = torch.split(mixed_qkv, [key_dim, key_dim, value_dim], dim=-1)
        query_raw = query_raw.reshape(bsz, seq_len, num_k_heads, head_k_dim)
        key_raw = key_raw.reshape(bsz, seq_len, num_k_heads, head_k_dim)
        v_t = value_raw.reshape(bsz, seq_len, num_v_heads, head_v_dim).float()

        beta_t = torch.sigmoid(gdn_mod.in_proj_b(x).float())
        g_t = -gdn_mod.A_log.float().exp() * F.softplus(gdn_mod.in_proj_a(x).float() + gdn_mod.dt_bias.float())
        alpha_t = torch.exp(g_t)

        k_t = l2norm_torch(key_raw.float(), dim=-1, eps=1e-6)
        q_t = l2norm_torch(query_raw.float(), dim=-1, eps=1e-6) * (head_k_dim ** -0.5)
        z_t = gdn_mod.in_proj_z(x).reshape(bsz, seq_len, num_v_heads, head_v_dim)

        out: Dict[str, torch.Tensor] = {
            "k_t": k_t,
            "alpha_t": alpha_t,
            "beta_t": beta_t,
            "v_t": v_t,
            "q_t": q_t,
            "z_t": z_t,
        }
        if return_output:
            rep = replay_deltanet_torch(k_t, alpha_t, beta_t, v_t, q_t, compute_dtype=compute_dtype)
            core = rep["y"]
            z_shape_flat = (bsz * seq_len, num_v_heads, head_v_dim)
            core_normed = gdn_mod.norm(
                core.reshape(-1, head_v_dim).to(z_t.dtype),
                z_t.reshape(-1, head_v_dim),
            )
            core_normed = core_normed.reshape(bsz, seq_len, value_dim)
            out["y_core"] = core
            out["y_out"] = gdn_mod.out_proj(core_normed)
        return out

    @torch.no_grad()
    def apply_gdn_output_proj(gdn_mod: nn.Module, core_y: torch.Tensor, z_t: torch.Tensor) -> torch.Tensor:
        """Apply frozen Qwen3_5RMSNormGated + out_proj to counterfactual core_attn_out."""
        bsz, seq_len, num_v_heads, head_v_dim = core_y.shape
        z_cast = z_t.to(device=core_y.device, dtype=gdn_mod.out_proj.weight.dtype)
        normed = gdn_mod.norm(
            core_y.reshape(-1, head_v_dim).to(z_cast.dtype),
            z_cast.reshape(-1, head_v_dim),
        )
        return gdn_mod.out_proj(normed.reshape(bsz, seq_len, num_v_heads * head_v_dim))

    @torch.inference_mode()
    def compute_chunked_vocab_kl_torch(
        h_base_batches: Sequence[Tuple[torch.Tensor, torch.Tensor, torch.Tensor]],
        h_pert_batches: Sequence[Tuple[torch.Tensor, torch.Tensor, torch.Tensor]],
        lm_head_weight: torch.Tensor,
        device: torch.device,
        vocab_chunk: int = 32768,
    ) -> Dict[str, float]:
        """Exact two-pass online-LSE full-vocabulary forward KL(P_base || P_pert) + corpus NLLs."""
        v_total = int(lm_head_weight.shape[0])
        total_kl = 0.0
        max_token_kl = 0.0
        max_abs_logit_diff = 0.0
        max_abs_h_diff = 0.0
        total_nll_base = 0.0
        total_nll_pert = 0.0
        total_tokens = 0
        total_seqs = 0

        for (hb_cpu, ids_cpu, attn_cpu), (hp_cpu, _, _) in zip(h_base_batches, h_pert_batches):
            bsz, seq_len, _ = hb_cpu.shape
            if seq_len < 2:
                continue
            valid_next = attn_cpu[:, 1:].bool()
            n_tok = int(valid_next.sum().item())
            if n_tok == 0:
                continue
            total_seqs += bsz

            hb_flat = hb_cpu[:, :-1, :][valid_next].to(device=device, dtype=torch.float32)
            hp_flat = hp_cpu[:, :-1, :][valid_next].to(device=device, dtype=torch.float32)
            tgt_ids = ids_cpu[:, 1:][valid_next].to(device=device, dtype=torch.long)
            max_abs_h_diff = max(max_abs_h_diff, float((hb_flat - hp_flat).abs().max().item()))

            max_b = torch.full((n_tok,), -float("inf"), device=device, dtype=torch.float32)
            sum_b = torch.zeros((n_tok,), device=device, dtype=torch.float32)
            max_p = torch.full((n_tok,), -float("inf"), device=device, dtype=torch.float32)
            sum_p = torch.zeros((n_tok,), device=device, dtype=torch.float32)
            tgt_lb = torch.zeros((n_tok,), device=device, dtype=torch.float32)
            tgt_lp = torch.zeros((n_tok,), device=device, dtype=torch.float32)

            for v0 in range(0, v_total, vocab_chunk):
                v1 = min(v_total, v0 + vocab_chunk)
                wc = lm_head_weight[v0:v1].to(device=device, dtype=torch.float32)
                lb = hb_flat @ wc.T
                lp = hp_flat @ wc.T
                max_abs_logit_diff = max(max_abs_logit_diff, float((lb - lp).abs().max().item()))

                cb = lb.max(dim=-1).values
                nb = torch.maximum(max_b, cb)
                sum_b = sum_b * torch.exp(max_b - nb) + torch.exp(lb - nb.unsqueeze(-1)).sum(dim=-1)
                max_b = nb

                cp = lp.max(dim=-1).values
                np_ = torch.maximum(max_p, cp)
                sum_p = sum_p * torch.exp(max_p - np_) + torch.exp(lp - np_.unsqueeze(-1)).sum(dim=-1)
                max_p = np_

                in_c = (tgt_ids >= v0) & (tgt_ids < v1)
                if bool(in_c.any()):
                    rel_t = tgt_ids[in_c] - v0
                    tgt_lb[in_c] = lb[in_c, rel_t]
                    tgt_lp[in_c] = lp[in_c, rel_t]
                del wc, lb, lp

            lse_b = max_b + torch.log(sum_b)
            lse_p = max_p + torch.log(sum_p)
            total_nll_base += float((lse_b - tgt_lb).sum().item())
            total_nll_pert += float((lse_p - tgt_lp).sum().item())

            kl_tok = torch.zeros((n_tok,), device=device, dtype=torch.float32)
            for v0 in range(0, v_total, vocab_chunk):
                v1 = min(v_total, v0 + vocab_chunk)
                wc = lm_head_weight[v0:v1].to(device=device, dtype=torch.float32)
                log_pb = (hb_flat @ wc.T) - lse_b.unsqueeze(-1)
                log_pp = (hp_flat @ wc.T) - lse_p.unsqueeze(-1)
                pb = torch.exp(log_pb)
                kl_tok += (pb * (log_pb - log_pp)).sum(dim=-1)
                del wc, log_pb, log_pp, pb

            kl_tok = torch.clamp(kl_tok, min=0.0)
            total_kl += float(kl_tok.sum().item())
            max_token_kl = max(max_token_kl, float(kl_tok.max().item()))
            total_tokens += n_tok

        base_nll = total_nll_base / max(1, total_tokens)
        pert_nll = total_nll_pert / max(1, total_tokens)
        return {
            "mean_token_kl_nat": float(total_kl / max(1, total_tokens)),
            "mean_seq_kl_nat": float(total_kl / max(1, total_seqs)),
            "max_token_kl_nat": float(max_token_kl),
            "max_abs_logit_diff": float(max_abs_logit_diff),
            "max_abs_h_diff": float(max_abs_h_diff),
            "base_next_token_nll": float(base_nll),
            "pert_next_token_nll": float(pert_nll),
            "abs_nll_drift_nat": float(abs(pert_nll - base_nll)),
            "total_tokens": int(total_tokens),
            "total_sequences": int(total_seqs),
        }

    @torch.no_grad()
    def compute_dissipation_batch_fp64_torch(
        k_seq: torch.Tensor,
        alpha_seq: torch.Tensor,
        beta_seq: torch.Tensor,
        a: int,
        b: int,
    ) -> Dict[str, torch.Tensor]:
        """Batched FP64 W_{a:b} = I - P_{a:b} P_{a:b}^T across (B, H_v) on GPU/CPU.

        Supports k_seq shape `(B, L, H_k, d_k)` (GVA-broadcast to H_v).
        Returns W `(B, H_v, d_k, d_k)` and telescoping check error scalar.
        """
        k_t = k_seq.to(dtype=torch.float64)
        a_t = alpha_seq.to(dtype=torch.float64)
        b_t = beta_seq.to(dtype=torch.float64)
        bsz, seq_len, h_v = a_t.shape
        d_k = k_t.shape[-1]
        h_k = k_t.shape[-2]
        if h_k != h_v:
            k_t = k_t.repeat_interleave(h_v // h_k, dim=2)
        if not (0 <= a <= b < seq_len):
            raise ValueError(f"Invalid window [{a}, {b}] for seq_len={seq_len}")

        eye = torch.eye(d_k, device=k_t.device, dtype=torch.float64).view(1, 1, d_k, d_k)
        p_prod = eye.expand(bsz, h_v, d_k, d_k).clone()
        w_sum = torch.zeros((bsz, h_v, d_k, d_k), device=k_t.device, dtype=torch.float64)

        for t in range(a, b + 1):
            kt = k_t[:, t]  # (B, H_v, d_k)
            at = a_t[:, t].unsqueeze(-1).unsqueeze(-1)  # (B, H_v, 1, 1)
            bt = b_t[:, t].unsqueeze(-1).unsqueeze(-1)
            rk = (kt * kt).sum(dim=-1, keepdim=True).unsqueeze(-1)  # (B, H_v, 1, 1)
            kk_t = kt.unsqueeze(-1) * kt.unsqueeze(-2)  # (B, H_v, d_k, d_k)

            step_diss = (1.0 - at * at) * eye + (at * at) * (2.0 * bt - bt * bt * rk) * kk_t
            w_sum = w_sum + torch.matmul(torch.matmul(p_prod, step_diss), p_prod.transpose(-1, -2))
            a_mat = at * (eye - bt * kk_t)
            p_prod = torch.matmul(p_prod, a_mat)

        w_gram = eye - torch.matmul(p_prod, p_prod.transpose(-1, -2))
        max_frob_err = float(torch.linalg.matrix_norm(w_sum - w_gram, ord="fro").max().item())
        w_sym = 0.5 * (w_gram + w_gram.transpose(-1, -2))
        return {"W": w_sym, "P": p_prod, "max_identity_frob_err": max_frob_err}
