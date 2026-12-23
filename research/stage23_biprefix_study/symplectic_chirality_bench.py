"""Deterministic CPU micro-benchmark for Skew-Bilinear Symplectic Attention and BiPrefix-GDN.

Tagged strictly as `STAGE23_SYNTHETIC_MICROBENCH_NOT_STAGE22_CLAIM`:
- Task A: 3-block QPSK angular chirality `CURVED(+)` vs `CURVED(-)` with exact
  Wilson-loop magnitude `|W_c| = 5/27` (`W_c = (3 +- 4i)/27`) and identical
  pairwise norms/real inner products across the full Haar-`U(3)` orbit.
  Compares exact FP64 algebra (`J = [[0, -I], [I, 0]] = -J_proto` relative to
  `research.stage23_nextgen_proto`) and 1-layer learned probes (zero MLP,
  zero hidden layers):
    - `sym_dot_equivariant`: tied `W_K = W_Q` complex-linear (`W_x = W_y`),
      provably 0.0 chirality gap for every `U in U(3)`.
    - `sym_dot_tied`: tied `W_K = W_Q` general real symmetric PSD (`q^T k`).
    - `unconstrained_dot`: untied `W_Q != W_K` general real dot-product (`q^T k`),
      reported transparently because `W_Q^T W_K` can absorb a skew component.
    - `symplectic_skew`: explicit `q^T J k` with complex-linear projection.
- Task B: 2-hop indirect addressing (`u -> next(u) -> payload`) + Mod-4 sum
  under unknown sample-wise CFO gauge rotation `theta_cfo ~ U[0, 2*pi)` on a
  shuffled 3-node strict 3-cycle derangement (zero self-loops, `u1 != u2` so
  `y = (s_a + s_b) mod 4` is exact uniform `{0, 1, 2, 3}`), directly from
  continuous RF embeddings with zero 352-token text-table intermediary.
  Compares three tightly parameter-matched models at `d_model = 64` across
  3 deterministic seeds on single-thread CPU (`torch.set_num_threads(1)`):
    (1) `std_real_attn`: 2-layer causal standard real attention (`q^T k`)
    (2) `real_linear_gdn`: 2-layer causal real linear Gated DeltaNet recurrence
        (via exact parallel unitriangular solve `(I + L) u = b v`)
    (3) `biprefix_symplectic_gdn`: bidirectional signal-prefix symplectic
        attention (`q^T k + alpha * q^T J k`, strictly query-blind) + causal GDN
        + 4 learnable pause tokens.

Imports read-only helpers from `research.stage23_nextgen_proto` and uses pure
PyTorch linear algebra (`torch.linalg.qr` / `torch.linalg.solve_triangular`) to
avoid Windows dual-OpenMP conflicts with NumPy MKL.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import math
from pathlib import Path
import time
from typing import Any, Literal

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage23_nextgen_proto import (
    STAGE23_ARCH_TAG,
    build_biprefix_attention_mask,
    build_symplectic_j_matrix,
    compute_3point_wilson_loop,
)

STUDY_TAG: str = "STAGE23_SYNTHETIC_MICROBENCH_NOT_STAGE22_CLAIM"
STUDY_SCHEMA_VERSION: str = "stage23_biprefix_study_v1"

TaskAMode = Literal["sym_dot_equivariant", "sym_dot_tied", "unconstrained_dot", "symplectic_skew"]
TaskBModelName = Literal["std_real_attn", "real_linear_gdn", "biprefix_symplectic_gdn"]

TASK_B_N_NODES: int = 3
TASK_B_SIG_LEN: int = TASK_B_N_NODES + 1   # [rec_0, rec_1, rec_2, pilot]
TASK_B_TOTAL_LEN: int = TASK_B_SIG_LEN + 1 # + [query(u1, u2)]
TASK_B_INPUT_DIM: int = 11                 # 3 self + 3 next + 2 payload/pilot + 3 role flags
TASK_B_NUM_CLASSES: int = 4


def _ensure_single_thread() -> None:
    torch.set_num_threads(1)


def _assert_finite(obj: Any, path: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _assert_finite(v, f"{path}[{i}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {path}: {obj!r}")


def build_canonical_symplectic_j(
    dim: int,
    *,
    dtype: torch.dtype = torch.float32,
    device: torch.device | str | None = None,
) -> torch.Tensor:
    """Build canonical symplectic matrix `J = [[0, -I], [I, 0]]`.

    Reuses `research.stage23_nextgen_proto.build_symplectic_j_matrix`, which
    defines `J_proto = [[0, I], [-I, 0]]`, so `J = -J_proto`.

    For `q = [x_i, y_i]` and `k = [x_j, y_j]` representing `z_i = x_i + i*y_i`,
    `z_j = x_j + i*y_j`:
        q^T J k = y_i^T x_j - x_i^T y_j = -Im(z_i^* z_j) = +Im(z_j^* z_i).
    Under complex conjugation `C = diag(I, -I)`: `C^T J C = -J`.
    """
    return (-build_symplectic_j_matrix(dim, dtype=dtype, device=device)).contiguous()


def count_trainable_params(model: nn.Module) -> int:
    return int(sum(p.numel() for p in model.parameters() if p.requires_grad))


class RMSNorm(nn.Module):
    """Bias-free RMSNorm preserving exact zero-input neutrality."""

    def __init__(self, dim: int, eps: float = 1e-6) -> None:
        super().__init__()
        self.eps = float(eps)
        self.weight = nn.Parameter(torch.ones(dim))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        x_f = x.float()
        rms = torch.rsqrt(x_f.pow(2).mean(dim=-1, keepdim=True) + self.eps)
        return (x_f * rms).to(dtype=x.dtype) * self.weight


class FusedSwiGLUMLP(nn.Module):
    """Bias-free SwiGLU FFN with fused gate+up projection."""

    def __init__(self, d_model: int, hidden_dim: int) -> None:
        super().__init__()
        self.hidden_dim = int(hidden_dim)
        self.gate_up = nn.Linear(d_model, 2 * self.hidden_dim, bias=False)
        self.down = nn.Linear(self.hidden_dim, d_model, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        g, u = self.gate_up(x).split(self.hidden_dim, dim=-1)
        return self.down(F.silu(g) * u)


def sequential_delta_net_recurrence(
    q: torch.Tensor,
    k: torch.Tensor,
    v: torch.Tensor,
    alpha: torch.Tensor,
    beta: torch.Tensor,
) -> torch.Tensor:
    """Reference step-by-step Gated DeltaNet recurrence `[B, H, T, D]`."""
    bsz, n_heads, seq_len, head_dim = q.shape
    state = torch.zeros((bsz, n_heads, head_dim, head_dim), dtype=q.dtype, device=q.device)
    outs: list[torch.Tensor] = []
    for t in range(seq_len):
        state = state * alpha[:, :, t].unsqueeze(-1).unsqueeze(-1)
        kt = k[:, :, t]
        pred = torch.matmul(kt.unsqueeze(-2), state).squeeze(-2)
        delta = (v[:, :, t] - pred) * beta[:, :, t].unsqueeze(-1)
        state = state + kt.unsqueeze(-1) * delta.unsqueeze(-2)
        outs.append(torch.matmul(q[:, :, t].unsqueeze(-2), state).squeeze(-2))
    return torch.stack(outs, dim=2)


def parallel_delta_net_solve(
    q: torch.Tensor,
    k: torch.Tensor,
    v: torch.Tensor,
    alpha: torch.Tensor,
    beta: torch.Tensor,
    *,
    tril: torch.Tensor | None = None,
    strict_tril: torch.Tensor | None = None,
    eye: torch.Tensor | None = None,
) -> torch.Tensor:
    """Exact closed-form unitriangular solve equivalent to Gated DeltaNet recurrence.

    Writing `S_t = a_t S_{t-1} + k_t u_t^T` yields the strictly lower-triangular
    system `(I + L) u = beta * v`, where `L_{t,j} = beta_t * D_{t,j} * (k_t^T k_j)`
    and `D_{t,j} = prod_{r=j+1}^t a_r` for `j < t`. Matches
    `sequential_delta_net_recurrence` to FP32 machine precision (`~2e-7`) while
    avoiding Python timestep loops on CPU.
    """
    seq_len = q.shape[2]
    if tril is None:
        tril = torch.ones((seq_len, seq_len), dtype=torch.bool, device=q.device).tril()
    if strict_tril is None:
        strict_tril = tril.tril(-1)
    if eye is None:
        eye = torch.eye(seq_len, dtype=q.dtype, device=q.device)

    cs = torch.cumsum(torch.log(torch.clamp(alpha, min=1e-7)), dim=-1)
    diff = (cs.unsqueeze(-1) - cs.unsqueeze(-2)).masked_fill(~tril, -50.0)
    decay_c = torch.exp(diff) * tril
    kk = torch.matmul(k, k.transpose(-2, -1))
    l_mat = beta.unsqueeze(-1) * (decay_c * strict_tril) * kk
    u = torch.linalg.solve_triangular(
        eye + l_mat, beta.unsqueeze(-1) * v, upper=False, unitriangular=True
    )
    qk = torch.matmul(q, k.transpose(-2, -1))
    return torch.matmul(decay_c * qk, u)


# ---------------------------------------------------------------------------
# Task A: 3-block QPSK Angular Chirality (|W_c| = 5/27)
# ---------------------------------------------------------------------------

def _sample_haar_unitary_batch(n: int, dim: int, seed: int) -> torch.Tensor:
    """Sample `n` Haar-distributed unitary matrices `U in U(dim)` via `torch.linalg.qr`."""
    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(seed))
    real = torch.randn((n, dim, dim), generator=gen, dtype=torch.float64)
    imag = torch.randn((n, dim, dim), generator=gen, dtype=torch.float64)
    z = torch.complex(real, imag) / math.sqrt(2.0)
    q, r = torch.linalg.qr(z)
    diag = torch.diagonal(r, dim1=-2, dim2=-1)
    mag = diag.abs()
    phases = torch.where(mag > 1e-12, diag / torch.clamp(mag, min=1e-12), torch.ones_like(diag))
    return q * phases.unsqueeze(-2)


def complex_conjugate_task_a_embeddings(x_real: torch.Tensor) -> torch.Tensor:
    """Apply complex conjugation `C = diag(I, -I)` to real `[..., 2*m]` embeddings."""
    if x_real.shape[-1] % 2 != 0:
        raise ValueError(f"Expected even last dim, got {x_real.shape[-1]}")
    half = x_real.shape[-1] // 2
    return torch.cat([x_real[..., :half], -x_real[..., half:]], dim=-1)


def build_task_a_3blk_qpsk_batch(
    n_pairs: int,
    *,
    seed: int = 23101,
    representation: Literal["raw_blocks", "edge_pair"] = "raw_blocks",
) -> tuple[torch.Tensor, torch.Tensor, dict[str, float]]:
    """Construct exact paired `CURVED(+)` / `CURVED(-)` 3-block QPSK examples.

    Every pair shares the same Haar unitary `U in U(3)` applied to:
      - `p0 = [1, 1, 1]`
      - `p1_pos = [1, +i, 1]` (`CURVED(+)`, label 1, `W_c = (3 + 4i)/27`)
      - `p1_neg = [1, -i, 1]` (`CURVED(-)`, label 0, `W_c = (3 - 4i)/27`)
      - `p2 = [1, -1, 1]`
    guaranteeing exact `|W_c| = 5/27`, identical pairwise norms
    `|g_01| = |g_12| = sqrt(5)/3`, `|g_20| = 1/3`, and identical real Gram
    products across `CURVED(+)` and `CURVED(-)`.
    """
    p0 = torch.tensor([1.0 + 0.0j, 1.0 + 0.0j, 1.0 + 0.0j], dtype=torch.complex128)
    p1_pos = torch.tensor([1.0 + 0.0j, 0.0 + 1.0j, 1.0 + 0.0j], dtype=torch.complex128)
    p1_neg = torch.tensor([1.0 + 0.0j, 0.0 - 1.0j, 1.0 + 0.0j], dtype=torch.complex128)
    p2 = torch.tensor([1.0 + 0.0j, -1.0 + 0.0j, 1.0 + 0.0j], dtype=torch.complex128)

    triples_pos = torch.stack([p0, p1_pos, p2], dim=0)
    triples_neg = torch.stack([p0, p1_neg, p2], dim=0)

    unitaries = _sample_haar_unitary_batch(n_pairs, 3, seed=seed)
    pos_rot = torch.einsum("nij,kj->nki", unitaries, triples_pos)
    neg_rot = torch.einsum("nij,kj->nki", unitaries, triples_neg)

    wc_pos = compute_3point_wilson_loop(pos_rot[:, 0], pos_rot[:, 1], pos_rot[:, 2])
    wc_neg = compute_3point_wilson_loop(neg_rot[:, 0], neg_rot[:, 1], neg_rot[:, 2])
    target_mag = 5.0 / 27.0
    max_mag_err = float(
        max(
            (wc_pos.abs() - target_mag).abs().max().item(),
            (wc_neg.abs() - target_mag).abs().max().item(),
        )
    )
    max_re_diff = float((wc_pos.real - wc_neg.real).abs().max().item())
    max_im_sum = float((wc_pos.imag + wc_neg.imag).abs().max().item())

    if representation == "raw_blocks":
        x_pos = torch.cat([pos_rot.real, pos_rot.imag], dim=-1)
        x_neg = torch.cat([neg_rot.real, neg_rot.imag], dim=-1)
    elif representation == "edge_pair":
        g01_p = (pos_rot[:, 0].conj() * pos_rot[:, 1]).sum(dim=-1) / 3.0
        g12_p = (pos_rot[:, 1].conj() * pos_rot[:, 2]).sum(dim=-1) / 3.0
        g20_p = (pos_rot[:, 2].conj() * pos_rot[:, 0]).sum(dim=-1) / 3.0
        g01_n = (neg_rot[:, 0].conj() * neg_rot[:, 1]).sum(dim=-1) / 3.0
        g12_n = (neg_rot[:, 1].conj() * neg_rot[:, 2]).sum(dim=-1) / 3.0
        g20_n = (neg_rot[:, 2].conj() * neg_rot[:, 0]).sum(dim=-1) / 3.0

        t_gen = torch.Generator(device="cpu")
        t_gen.manual_seed(int(seed) + 77)
        theta = torch.rand((n_pairs,), generator=t_gen, dtype=torch.float64) * (2.0 * math.pi)
        cfo = torch.complex(torch.cos(theta), torch.sin(theta))
        z_pos = torch.stack([cfo * g20_p.conj(), cfo * (g01_p * g12_p)], dim=-1)
        z_neg = torch.stack([cfo * g20_n.conj(), cfo * (g01_n * g12_n)], dim=-1)
        x_pos = torch.stack([z_pos.real, z_pos.imag], dim=-1)
        x_neg = torch.stack([z_neg.real, z_neg.imag], dim=-1)
    else:
        raise ValueError(f"Unknown representation: {representation!r}")

    x_all = torch.empty((2 * n_pairs, *x_pos.shape[1:]), dtype=torch.float32)
    x_all[0::2] = x_neg.float()
    x_all[1::2] = x_pos.float()
    y_all = torch.zeros(2 * n_pairs, dtype=torch.long)
    y_all[1::2] = 1

    g_pos = torch.einsum("nik,njk->nij", x_pos, x_pos)
    g_neg = torch.einsum("nik,njk->nij", x_neg, x_neg)
    max_gram_diff = float((g_pos - g_neg).abs().max().item())

    stats = {
        "wc_pos_re_mean": float(wc_pos.real.mean().item()),
        "wc_pos_im_mean": float(wc_pos.imag.mean().item()),
        "wc_neg_re_mean": float(wc_neg.real.mean().item()),
        "wc_neg_im_mean": float(wc_neg.imag.mean().item()),
        "wc_abs_target": target_mag,
        "wc_abs_max_err": max_mag_err,
        "wc_pos_neg_re_max_diff": max_re_diff,
        "wc_pos_neg_im_sum_max_abs": max_im_sum,
        "paired_real_gram_max_diff": max_gram_diff,
    }
    return x_all, y_all, stats


class OneLayerChiralityProbe(nn.Module):
    """Single-layer attention kernel probe for Task A (zero MLP, zero hidden layers)."""

    def __init__(self, in_dim: int, mode: TaskAMode, *, d_proj: int = 8) -> None:
        super().__init__()
        if in_dim % 2 != 0 or d_proj % 2 != 0:
            raise ValueError("in_dim and d_proj must be even for complex pairing")
        self.mode: TaskAMode = mode
        self.d_proj = int(d_proj)
        self.half_in = in_dim // 2
        self.half_proj = d_proj // 2

        if mode == "sym_dot_equivariant":
            # Complex-linear tied projection (W_x = W_y, W_K = W_Q) -> exact U(m)-even.
            self.w_re = nn.Linear(self.half_in, self.half_proj, bias=False)
        elif mode == "sym_dot_tied":
            self.q_proj = nn.Linear(in_dim, d_proj, bias=False)
        elif mode == "unconstrained_dot":
            self.q_proj = nn.Linear(in_dim, d_proj, bias=False)
            self.k_proj = nn.Linear(in_dim, d_proj, bias=False)
        elif mode == "symplectic_skew":
            self.q_re = nn.Linear(self.half_in, self.half_proj, bias=False)
            self.k_re = nn.Linear(self.half_in, self.half_proj, bias=False)
            self.register_buffer("J", build_canonical_symplectic_j(d_proj), persistent=True)
            self.skew_scale = nn.Parameter(torch.tensor(1.0))
        else:
            raise ValueError(f"Unknown mode: {mode!r}")
        self.edge_head = nn.Linear(3, 1, bias=False)

    def _edge_scores(self, x: torch.Tensor) -> torch.Tensor:
        inv_sqrt = 1.0 / math.sqrt(float(self.d_proj))
        if self.mode == "sym_dot_equivariant":
            xr, xi = x[..., : self.half_in], x[..., self.half_in :]
            q = torch.cat([self.w_re(xr), self.w_re(xi)], dim=-1)
            return torch.matmul(q, q.transpose(-2, -1)) * inv_sqrt
        if self.mode == "sym_dot_tied":
            q = self.q_proj(x)
            return torch.matmul(q, q.transpose(-2, -1)) * inv_sqrt
        if self.mode == "unconstrained_dot":
            q = self.q_proj(x)
            k = self.k_proj(x)
            return torch.matmul(q, k.transpose(-2, -1)) * inv_sqrt
        xr, xi = x[..., : self.half_in], x[..., self.half_in :]
        q = torch.cat([self.q_re(xr), self.q_re(xi)], dim=-1)
        k = torch.cat([self.k_re(xr), self.k_re(xi)], dim=-1)
        j_mat = self.J.to(dtype=q.dtype, device=q.device)
        return self.skew_scale * torch.matmul(torch.matmul(q, j_mat), k.transpose(-2, -1)) * inv_sqrt

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        scores = self._edge_scores(x)
        seq_len = x.shape[1]
        if seq_len == 3:
            feats = torch.stack([scores[:, 0, 1], scores[:, 0, 2], scores[:, 1, 2]], dim=-1)
        elif seq_len == 2:
            feats = torch.stack(
                [scores[:, 0, 1], torch.zeros_like(scores[:, 0, 1]), -scores[:, 1, 0]], dim=-1
            )
        else:
            raise ValueError(f"Task A expects seq_len 2 or 3, got {seq_len}")
        return self.edge_head(feats).squeeze(-1)


def _run_task_a_algebraic_theorem_check() -> dict[str, Any]:
    """Verify exact FP64 identities for `J = [[0, -I], [I, 0]]` on `|W_c| = 5/27`."""
    j6 = build_canonical_symplectic_j(6, dtype=torch.float64)
    j2 = build_canonical_symplectic_j(2, dtype=torch.float64)
    eye6 = torch.eye(6, dtype=torch.float64)
    c6 = torch.diag(torch.cat([torch.ones(3), -torch.ones(3)])).to(torch.float64)
    c2 = torch.tensor([[1.0, 0.0], [0.0, -1.0]], dtype=torch.float64)

    j_proto = build_symplectic_j_matrix(6, dtype=torch.float64)

    gen = torch.Generator(device="cpu")
    gen.manual_seed(23100)
    thetas = torch.rand((64,), generator=gen, dtype=torch.float64) * (2.0 * math.pi)
    cfo = torch.complex(torch.cos(thetas), torch.sin(thetas))
    z1 = cfo * (1.0 / 3.0 + 0.0j)
    z2_pos = cfo * ((3.0 + 4.0j) / 9.0)
    z2_neg = cfo * ((3.0 - 4.0j) / 9.0)

    r1 = torch.stack([z1.real, z1.imag], dim=-1)
    r2_pos = torch.stack([z2_pos.real, z2_pos.imag], dim=-1)
    r2_neg = torch.stack([z2_neg.real, z2_neg.imag], dim=-1)

    sym_pos = (r1 * r2_pos).sum(dim=-1)
    sym_neg = (r1 * r2_neg).sum(dim=-1)
    skew_pos = -torch.einsum("ni,ij,nj->n", r1, j2, r2_pos)
    skew_neg = -torch.einsum("ni,ij,nj->n", r1, j2, r2_neg)

    r1_c = complex_conjugate_task_a_embeddings(r1)
    r2_pos_c = complex_conjugate_task_a_embeddings(r2_pos)
    skew_pos_c = -torch.einsum("ni,ij,nj->n", r1_c, j2, r2_pos_c)
    self_skew_max = float(torch.einsum("ni,ij,nj->n", r2_pos, j2, r2_pos).abs().max().item())

    return {
        "j_convention": "J = [[0, -I], [I, 0]] = -J_proto",
        "j_transpose_plus_j_max_abs": float((j6 + j6.T).abs().max().item()),
        "j_sq_plus_i_max_abs": float((j6 @ j6 + eye6).abs().max().item()),
        "conjugation_cjc_plus_j6_max_abs": float((c6.T @ j6 @ c6 + j6).abs().max().item()),
        "conjugation_cjc_plus_j2_max_abs": float((c2.T @ j2 @ c2 + j2).abs().max().item()),
        "relation_to_proto_j_max_abs": float((j6 + j_proto).abs().max().item()),
        "self_skew_qjq_max_abs": self_skew_max,
        "edge_pair_wc_abs_exact": float(5.0 / 27.0),
        "edge_pair_re_exact": float(3.0 / 27.0),
        "edge_pair_im_pos_exact": float(4.0 / 27.0),
        "edge_pair_sym_pos_mean": float(sym_pos.mean().item()),
        "edge_pair_sym_neg_mean": float(sym_neg.mean().item()),
        "edge_pair_sym_chirality_gap_max_abs": float((sym_pos - sym_neg).abs().max().item()),
        "edge_pair_neg_qjk_pos_mean": float(skew_pos.mean().item()),
        "edge_pair_neg_qjk_neg_mean": float(skew_neg.mean().item()),
        "edge_pair_neg_qjk_pos_err_vs_im_wc": float((skew_pos - 4.0 / 27.0).abs().max().item()),
        "edge_pair_neg_qjk_neg_err_vs_im_wc": float((skew_neg + 4.0 / 27.0).abs().max().item()),
        "edge_pair_conjugation_odd_parity_err": float((skew_pos + skew_pos_c).abs().max().item()),
        "edge_pair_chirality_gap": float((skew_pos - skew_neg).mean().item()),
    }


def _train_eval_task_a_mode(
    mode: TaskAMode,
    x_tr: torch.Tensor,
    y_tr: torch.Tensor,
    x_te: torch.Tensor,
    y_te: torch.Tensor,
    *,
    seeds: tuple[int, ...],
    steps: int = 80,
    lr: float = 0.05,
) -> dict[str, Any]:
    per_seed: list[dict[str, Any]] = []
    yf = y_tr.float()
    pos_mask = y_te == 1
    neg_mask = y_te == 0
    x_te_conj = complex_conjugate_task_a_embeddings(x_te)

    for seed in seeds:
        torch.manual_seed(int(seed))
        model = OneLayerChiralityProbe(in_dim=x_tr.shape[-1], mode=mode, d_proj=8)
        opt = torch.optim.Adam(model.parameters(), lr=lr, foreach=True)
        final_loss = 0.0
        model.train()
        for _ in range(steps):
            opt.zero_grad(set_to_none=True)
            logits = model(x_tr)
            loss = F.binary_cross_entropy_with_logits(logits, yf)
            loss.backward()
            opt.step()
            final_loss = float(loss.detach().item())

        model.eval()
        with torch.no_grad():
            te_logits = model(x_te)
            te_preds = (te_logits > 0.0).long()
            te_acc = float((te_preds == y_te).float().mean().item())
            logit_gap = float((te_logits[pos_mask].mean() - te_logits[neg_mask].mean()).item())
            max_abs_logit_diff = float((te_logits[pos_mask] - te_logits[neg_mask]).abs().max().item())

            te_logits_conj = model(x_te_conj)
            conj_preds = (te_logits_conj > 0.0).long()
            conj_flip_rate = float((conj_preds != te_preds).float().mean().item())
            conj_odd_err = float((te_logits + te_logits_conj).abs().max().item())

        per_seed.append(
            {
                "seed": int(seed),
                "trainable_params": count_trainable_params(model),
                "final_train_loss": final_loss,
                "test_acc": te_acc,
                "mean_logit_gap_pos_minus_neg": logit_gap,
                "max_abs_paired_logit_diff": max_abs_logit_diff,
                "conjugation_flip_rate": conj_flip_rate,
                "conjugation_odd_parity_max_err": conj_odd_err,
            }
        )

    return {
        "mode": mode,
        "trainable_params": per_seed[0]["trainable_params"],
        "mean_test_acc": float(np.mean([r["test_acc"] for r in per_seed])),
        "std_test_acc": float(np.std([r["test_acc"] for r in per_seed])),
        "mean_logit_gap": float(np.mean([r["mean_logit_gap_pos_minus_neg"] for r in per_seed])),
        "max_abs_paired_logit_diff": float(np.max([r["max_abs_paired_logit_diff"] for r in per_seed])),
        "mean_conjugation_flip_rate": float(np.mean([r["conjugation_flip_rate"] for r in per_seed])),
        "max_conjugation_odd_parity_err": float(
            np.max([r["conjugation_odd_parity_max_err"] for r in per_seed])
        ),
        "per_seed": per_seed,
    }


def run_task_a_benchmark(*, seeds: tuple[int, ...] = (11, 22, 33), steps: int = 80) -> dict[str, Any]:
    """Run Task A: exact FP64 algebraic proofs + 1-layer empirical chirality benchmark."""
    _ensure_single_thread()
    t0 = time.perf_counter()

    algebra = _run_task_a_algebraic_theorem_check()
    x_tr, y_tr, tr_stats = build_task_a_3blk_qpsk_batch(128, seed=23101, representation="raw_blocks")
    x_te, y_te, te_stats = build_task_a_3blk_qpsk_batch(128, seed=23201, representation="raw_blocks")
    x_edge_tr, y_edge_tr, edge_tr_stats = build_task_a_3blk_qpsk_batch(
        64, seed=23301, representation="edge_pair"
    )
    x_edge_te, y_edge_te, edge_te_stats = build_task_a_3blk_qpsk_batch(
        64, seed=23401, representation="edge_pair"
    )

    raw_modes: tuple[TaskAMode, ...] = (
        "sym_dot_equivariant",
        "sym_dot_tied",
        "unconstrained_dot",
        "symplectic_skew",
    )
    edge_modes: tuple[TaskAMode, ...] = ("sym_dot_equivariant", "symplectic_skew")

    raw_results = {
        mode: _train_eval_task_a_mode(mode, x_tr, y_tr, x_te, y_te, seeds=seeds, steps=steps, lr=0.05)
        for mode in raw_modes
    }
    edge_results = {
        mode: _train_eval_task_a_mode(
            mode, x_edge_tr, y_edge_tr, x_edge_te, y_edge_te, seeds=seeds, steps=steps, lr=0.05
        )
        for mode in edge_modes
    }

    return {
        "task_name": "Task A: 3-block QPSK Angular Chirality CURVED(+) vs CURVED(-)",
        "wilson_loop_magnitude_exact": "5/27",
        "algebraic_theorem_checks": algebra,
        "raw_blocks_train_invariants": tr_stats,
        "raw_blocks_test_invariants": te_stats,
        "edge_pair_train_invariants": edge_tr_stats,
        "edge_pair_test_invariants": edge_te_stats,
        "one_layer_raw_blocks_haar_u3": raw_results,
        "one_layer_edge_pair_cfo": edge_results,
        "wall_seconds": float(time.perf_counter() - t0),
    }


# ---------------------------------------------------------------------------
# Task B: 2-hop Indirect Addressing + Mod-4 Sum under CFO Gauge Rotation
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TaskBConfig:
    d_model: int = 64
    n_heads: int = 4
    n_pause_tokens: int = 4
    seeds: tuple[int, ...] = (101, 202, 303)
    train_pool_size: int = 2048
    eval_size: int = 512
    steps: int = 350
    batch_size: int = 64
    lr: float = 6e-3
    eta_min: float = 5e-4
    weight_decay: float = 1e-4
    grad_clip: float = 1.0
    aux_hop_weight: float = 0.5
    grad_snr_microbatches: int = 8
    log_interval: int = 50
    base_data_seed: int = 23500


def build_task_b_pool(
    n_samples: int,
    *,
    seed: int,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """Generate continuous RF 2-hop indirect addressing + Mod-4 sum episodes under CFO.

    Graph topology: 3-node shuffled table with a strict 3-cycle derangement
    (`shift in {1, 2}`, zero self-loops so every lookup is strictly 2-hop),
    distinct query nodes `u1 != u2` (ensuring exact uniform `{0, 1, 2, 3}` target
    distribution with zero `u1 == u2` even-parity shortcut), and random
    continuous CFO `theta_cfo ~ U[0, 2*pi)` applied to every QPSK payload and
    reference pilot:
      - `t = 0..2`: `[self_oh(3), next_oh(3), cos(theta + pi/2*s), sin(...), is_rec, 0, 0]`
      - `t = 3`:    pilot `[0(6), cos(theta), sin(theta), 0, is_pilot, 0]`
      - `t = 4`:    query `[u1_oh(3), u2_oh(3), 0, 0, 0, 0, is_q]`

    Returns `(tokens [N, 5, 11], y [N], s1 [N], s2 [N], theta_cfo [N])`.
    Complex conjugation (`tokens[..., 7] *= -1`) maps `theta -> -theta`,
    `s_k -> (-s_k) mod 4`, and `y -> (-y) mod 4` (`1 <-> 3`, `0 -> 0`, `2 -> 2`).
    """
    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(seed))

    n = int(n_samples)
    theta = torch.rand(n, generator=gen) * (2.0 * math.pi)
    ct, st = torch.cos(theta), torch.sin(theta)
    node_order = torch.argsort(torch.rand((n, TASK_B_N_NODES), generator=gen), dim=-1)
    shift = torch.randint(1, TASK_B_N_NODES, (n,), generator=gen).unsqueeze(-1)
    next_of = (torch.arange(TASK_B_N_NODES).unsqueeze(0) + shift) % TASK_B_N_NODES
    vals = torch.randint(0, 4, (n, TASK_B_N_NODES), generator=gen)

    u1 = torch.randint(0, TASK_B_N_NODES, (n,), generator=gen)
    u2 = (u1 + torch.randint(1, TASK_B_N_NODES, (n,), generator=gen)) % TASK_B_N_NODES
    b_idx = torch.arange(n)
    s1 = vals[b_idx, next_of[b_idx, u1]]
    s2 = vals[b_idx, next_of[b_idx, u2]]
    y = (s1 + s2) % 4

    x = torch.zeros((n, TASK_B_TOTAL_LEN, TASK_B_INPUT_DIM), dtype=torch.float32)
    for pos in range(TASK_B_N_NODES):
        uid = node_order[:, pos]
        pid = next_of[b_idx, uid]
        sv = vals[b_idx, uid]
        x[b_idx, pos, uid] = 1.0
        x[b_idx, pos, 3 + pid] = 1.0
        ang = theta + 0.5 * math.pi * sv.float()
        x[:, pos, 6] = torch.cos(ang)
        x[:, pos, 7] = torch.sin(ang)
        x[:, pos, 8] = 1.0

    x[:, 3, 6] = ct
    x[:, 3, 7] = st
    x[:, 3, 9] = 1.0

    x[b_idx, 4, u1] = 1.0
    x[b_idx, 4, 3 + u2] = 1.0
    x[:, 4, 10] = 1.0
    return x, y.long(), s1.long(), s2.long(), theta


def complex_conjugate_task_b_tokens(x: torch.Tensor) -> torch.Tensor:
    """Apply complex conjugation (`im -> -im`) to Task B complex RF payload/pilot channel."""
    out = x.clone()
    out[..., 7] = -out[..., 7]
    return out


class RealCausalAttentionBlock(nn.Module):
    """Causal standard real dot-product attention (`q^T k`) + fused SwiGLU FFN."""

    def __init__(self, d_model: int, n_heads: int, mlp_hidden: int, seq_len: int) -> None:
        super().__init__()
        self.d_model = int(d_model)
        self.n_heads = int(n_heads)
        self.head_dim = self.d_model // self.n_heads
        self.norm1 = RMSNorm(self.d_model)
        self.qkv = nn.Linear(self.d_model, 3 * self.d_model, bias=False)
        self.out_proj = nn.Linear(self.d_model, self.d_model, bias=False)
        self.norm2 = RMSNorm(self.d_model)
        self.mlp = FusedSwiGLUMLP(self.d_model, mlp_hidden)
        allow = torch.ones((1, 1, seq_len, seq_len), dtype=torch.bool).tril()
        self.register_buffer("allow_mask", allow, persistent=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        bsz, seq_len, _ = x.shape
        u = self.norm1(x)
        q, k, v = self.qkv(u).split(self.d_model, dim=-1)
        q = q.view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)
        k = k.view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)
        v = v.view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)
        scores = torch.matmul(q, k.transpose(-2, -1)) / math.sqrt(float(self.head_dim))
        attn = F.softmax(scores.masked_fill(~self.allow_mask, -1e9), dim=-1)
        out = torch.matmul(attn, v).transpose(1, 2).contiguous().view(bsz, seq_len, self.d_model)
        x = x + self.out_proj(out)
        return x + self.mlp(self.norm2(x))


class RealLinearGDNBlock(nn.Module):
    """Causal real linear Gated DeltaNet recurrence + fused SwiGLU FFN."""

    def __init__(self, d_model: int, n_heads: int, mlp_hidden: int, seq_len: int) -> None:
        super().__init__()
        self.d_model = int(d_model)
        self.n_heads = int(n_heads)
        self.head_dim = self.d_model // self.n_heads
        self.norm1 = RMSNorm(self.d_model)
        self.in_proj = nn.Linear(self.d_model, 4 * self.d_model + 2 * self.n_heads, bias=False)
        self.dt_bias = nn.Parameter(torch.full((self.n_heads,), 2.0))
        self.out_norm = RMSNorm(self.head_dim)
        self.out_proj = nn.Linear(self.d_model, self.d_model, bias=False)
        self.norm2 = RMSNorm(self.d_model)
        self.mlp = FusedSwiGLUMLP(self.d_model, mlp_hidden)

        tril = torch.ones((seq_len, seq_len), dtype=torch.bool).tril()
        self.register_buffer("tril", tril, persistent=False)
        self.register_buffer("strict_tril", tril.tril(-1), persistent=False)
        self.register_buffer("eye", torch.eye(seq_len), persistent=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        bsz, seq_len, _ = x.shape
        u = self.norm1(x)
        q, k, v, z, a, b = self.in_proj(u).split(
            [self.d_model, self.d_model, self.d_model, self.d_model, self.n_heads, self.n_heads],
            dim=-1,
        )
        inv_sqrt = 1.0 / math.sqrt(float(self.head_dim))
        q = (F.normalize(q.view(bsz, seq_len, self.n_heads, self.head_dim), dim=-1) * inv_sqrt).transpose(1, 2)
        k = F.normalize(k.view(bsz, seq_len, self.n_heads, self.head_dim), dim=-1).transpose(1, 2)
        v = v.view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)
        alpha = torch.sigmoid(a + self.dt_bias).transpose(1, 2)
        beta = torch.sigmoid(b).transpose(1, 2)
        o_seq = parallel_delta_net_solve(
            q, k, v, alpha, beta, tril=self.tril, strict_tril=self.strict_tril, eye=self.eye
        ).transpose(1, 2)
        o_gated = self.out_norm(o_seq) * F.silu(z.view(bsz, seq_len, self.n_heads, self.head_dim))
        x = x + self.out_proj(o_gated.reshape(bsz, seq_len, self.d_model))
        return x + self.mlp(self.norm2(x))


class SymplecticAttentionLayer(nn.Module):
    """BiPrefix skew-bilinear symplectic attention (`q^T k + alpha * q^T J k`).

    Bidirectional strictly inside `[0:sig_len]` (reusing
    `research.stage23_nextgen_proto.build_biprefix_attention_mask`), strictly
    causal on query and pause tokens (query-blind on the signal prefix).
    L2-normalized symplectic scores `(q_hat @ J) @ k_hat^T in [-1, 1]` enter
    both softmax logits (`alpha_logit`) and signed value gating (`alpha_val`),
    initialized at `0.0` so step-1 gradients verify saddle escape.
    """

    def __init__(
        self, d_model: int, n_heads: int, mlp_hidden: int, seq_len: int, sig_len: int
    ) -> None:
        super().__init__()
        self.d_model = int(d_model)
        self.n_heads = int(n_heads)
        self.head_dim = self.d_model // self.n_heads
        if self.head_dim % 2 != 0:
            raise ValueError("head_dim must be even for symplectic J")
        self.norm1 = RMSNorm(self.d_model)
        self.qkv = nn.Linear(self.d_model, 3 * self.d_model, bias=False)
        self.out_proj = nn.Linear(self.d_model, self.d_model, bias=False)
        self.alpha_logit = nn.Parameter(torch.zeros(self.n_heads))
        self.alpha_val = nn.Parameter(torch.zeros(self.n_heads))
        self.register_buffer("J", build_canonical_symplectic_j(self.head_dim), persistent=True)

        sig_mask = torch.zeros((1, seq_len), dtype=torch.bool)
        sig_mask[:, :sig_len] = True
        allow = build_biprefix_attention_mask(sig_mask, seq_len, enforce_single_prefix_span=True)
        self.register_buffer("allow_mask", allow, persistent=False)

        self.norm2 = RMSNorm(self.d_model)
        self.mlp = FusedSwiGLUMLP(self.d_model, mlp_hidden)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        bsz, seq_len, _ = x.shape
        u = self.norm1(x)
        q, k, v = self.qkv(u).split(self.d_model, dim=-1)
        q = q.view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)
        k = k.view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)
        v = v.view(bsz, seq_len, self.n_heads, self.head_dim).transpose(1, 2)

        sym_scores = torch.matmul(q, k.transpose(-2, -1)) / math.sqrt(float(self.head_dim))
        j_mat = self.J.to(dtype=q.dtype, device=q.device)
        qn = F.normalize(q, dim=-1)
        kn = F.normalize(k, dim=-1)
        skew_scores = torch.matmul(torch.matmul(qn, j_mat), kn.transpose(-2, -1))

        a_logit = self.alpha_logit.view(1, self.n_heads, 1, 1)
        a_val = self.alpha_val.view(1, self.n_heads, 1, 1)
        logits = (sym_scores + a_logit * skew_scores).masked_fill(~self.allow_mask, -1e9)
        attn = F.softmax(logits, dim=-1)
        signed_attn = attn + a_val * (attn * skew_scores)
        out = torch.matmul(signed_attn, v).transpose(1, 2).contiguous().view(bsz, seq_len, self.d_model)
        x = x + self.out_proj(out)
        return x + self.mlp(self.norm2(x))


class StandardRealAttentionModel(nn.Module):
    """(1) 2-layer causal Standard Real Attention (`q^T k`, `d_model=64`)."""

    def __init__(self, d_model: int = 64, n_heads: int = 4) -> None:
        super().__init__()
        self.in_proj = nn.Linear(TASK_B_INPUT_DIM, d_model, bias=False)
        self.layers = nn.ModuleList(
            [RealCausalAttentionBlock(d_model, n_heads, 128, TASK_B_TOTAL_LEN) for _ in range(2)]
        )
        self.out_norm = RMSNorm(d_model)
        self.head_y = nn.Linear(d_model, TASK_B_NUM_CLASSES, bias=False)
        self.head_s1 = nn.Linear(d_model, TASK_B_NUM_CLASSES, bias=False)
        self.head_s2 = nn.Linear(d_model, TASK_B_NUM_CLASSES, bias=False)

    def forward(self, x: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        h = self.in_proj(x)
        for layer in self.layers:
            h = layer(h)
        f = self.out_norm(h[:, -1, :])
        return self.head_y(f), self.head_s1(f), self.head_s2(f)


class RealLinearGDNModel(nn.Module):
    """(2) 2-layer causal Real Linear GDN Recurrence (`d_model=64`, param-matched)."""

    def __init__(self, d_model: int = 64, n_heads: int = 4) -> None:
        super().__init__()
        self.in_proj = nn.Linear(TASK_B_INPUT_DIM, d_model, bias=False)
        self.layers = nn.ModuleList(
            [RealLinearGDNBlock(d_model, n_heads, 104, TASK_B_TOTAL_LEN) for _ in range(2)]
        )
        self.out_norm = RMSNorm(d_model)
        self.head_y = nn.Linear(d_model, TASK_B_NUM_CLASSES, bias=False)
        self.head_s1 = nn.Linear(d_model, TASK_B_NUM_CLASSES, bias=False)
        self.head_s2 = nn.Linear(d_model, TASK_B_NUM_CLASSES, bias=False)

    def forward(self, x: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        h = self.in_proj(x)
        for layer in self.layers:
            h = layer(h)
        f = self.out_norm(h[:, -1, :])
        return self.head_y(f), self.head_s1(f), self.head_s2(f)


class BiPrefixSymplecticGDN(nn.Module):
    """(3) BiPrefix Symplectic Attention (`q^T k + alpha * q^T J k`) + GDN + 4 pause tokens."""

    def __init__(self, d_model: int = 64, n_heads: int = 4, n_pause_tokens: int = 4) -> None:
        super().__init__()
        self.n_pause_tokens = int(n_pause_tokens)
        total_len = TASK_B_TOTAL_LEN + self.n_pause_tokens
        self.in_proj = nn.Linear(TASK_B_INPUT_DIM, d_model, bias=False)
        self.pause_tokens = nn.Parameter(torch.randn(1, self.n_pause_tokens, d_model) * 0.02)
        self.symp_layer = SymplecticAttentionLayer(d_model, n_heads, 128, total_len, TASK_B_SIG_LEN)
        self.gdn_layer = RealLinearGDNBlock(d_model, n_heads, 102, total_len)
        self.out_norm = RMSNorm(d_model)
        self.head_y = nn.Linear(d_model, TASK_B_NUM_CLASSES, bias=False)
        self.head_s1 = nn.Linear(d_model, TASK_B_NUM_CLASSES, bias=False)
        self.head_s2 = nn.Linear(d_model, TASK_B_NUM_CLASSES, bias=False)

    def forward(self, x: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        bsz = x.shape[0]
        h = self.in_proj(x)
        if self.n_pause_tokens > 0:
            h = torch.cat([h, self.pause_tokens.expand(bsz, -1, -1)], dim=1)
        h = self.symp_layer(h)
        h = self.gdn_layer(h)
        f = self.out_norm(h[:, -1, :])
        return self.head_y(f), self.head_s1(f), self.head_s2(f)


def _build_task_b_model(name: TaskBModelName, cfg: TaskBConfig) -> nn.Module:
    if name == "std_real_attn":
        return StandardRealAttentionModel(d_model=cfg.d_model, n_heads=cfg.n_heads)
    if name == "real_linear_gdn":
        return RealLinearGDNModel(d_model=cfg.d_model, n_heads=cfg.n_heads)
    if name == "biprefix_symplectic_gdn":
        return BiPrefixSymplecticGDN(
            d_model=cfg.d_model, n_heads=cfg.n_heads, n_pause_tokens=cfg.n_pause_tokens
        )
    raise ValueError(f"Unknown Task B model: {name!r}")


def _task_b_loss(
    logits_tuple: tuple[torch.Tensor, torch.Tensor, torch.Tensor],
    y: torch.Tensor,
    s1: torch.Tensor,
    s2: torch.Tensor,
    aux_weight: float,
) -> torch.Tensor:
    ly, l1, l2 = logits_tuple
    loss = F.cross_entropy(ly, y)
    if aux_weight > 0.0:
        loss = loss + aux_weight * (F.cross_entropy(l1, s1) + F.cross_entropy(l2, s2))
    return loss


def _compute_gradient_snr(
    model: nn.Module,
    x_diag: torch.Tensor,
    y_diag: torch.Tensor,
    s1_diag: torch.Tensor,
    s2_diag: torch.Tensor,
    aux_weight: float,
    n_micro: int,
) -> float:
    """Compute gradient SNR = `||E[g]||_2 / sqrt(E[||g||_2^2])` over `n_micro` slices."""
    was_training = model.training
    model.train()
    params = [p for p in model.parameters() if p.requires_grad]
    mb = max(1, x_diag.shape[0] // n_micro)
    vecs: list[torch.Tensor] = []
    for m in range(n_micro):
        s = m * mb
        e = s + mb
        if e > x_diag.shape[0]:
            break
        model.zero_grad(set_to_none=True)
        loss = _task_b_loss(model(x_diag[s:e]), y_diag[s:e], s1_diag[s:e], s2_diag[s:e], aux_weight)
        loss.backward()
        vecs.append(
            torch.cat(
                [
                    (p.grad.detach().reshape(-1).float() if p.grad is not None else torch.zeros(p.numel()))
                    for p in params
                ],
                dim=0,
            )
        )
    model.zero_grad(set_to_none=True)
    if not was_training:
        model.eval()
    if not vecs:
        return 0.0
    mat = torch.stack(vecs, dim=0)
    mean_norm = float(mat.mean(dim=0).norm(p=2).item())
    rms_norm = float(torch.sqrt(mat.pow(2).sum(dim=1).mean()).item())
    if rms_norm <= 1e-12:
        return 0.0
    return mean_norm / rms_norm


@torch.no_grad()
def _eval_task_b(
    model: nn.Module,
    x_eval: torch.Tensor,
    y_eval: torch.Tensor,
    s1_eval: torch.Tensor,
    s2_eval: torch.Tensor,
) -> dict[str, float]:
    model.eval()
    ly, l1, l2 = model(x_eval)
    loss_y = float(F.cross_entropy(ly, y_eval).item())
    preds = ly.argmax(dim=-1)
    acc = float((preds == y_eval).float().mean().item())
    s1_acc = float((l1.argmax(dim=-1) == s1_eval).float().mean().item())
    s2_acc = float((l2.argmax(dim=-1) == s2_eval).float().mean().item())

    x_conj = complex_conjugate_task_b_tokens(x_eval)
    y_conj = (4 - y_eval) % 4
    preds_conj = model(x_conj)[0].argmax(dim=-1)
    conj_all_acc = float((preds_conj == y_conj).float().mean().item())

    chiral_mask = (y_eval == 1) | (y_eval == 3)
    if bool(chiral_mask.any().item()):
        p0 = preds[chiral_mask]
        p1 = preds_conj[chiral_mask]
        chiral_target_match = float((p1 == y_conj[chiral_mask]).float().mean().item())
        chiral_flip_rate = float(
            (((p0 == 1) & (p1 == 3)) | ((p0 == 3) & (p1 == 1))).float().mean().item()
        )
        chiral_any_change_rate = float((p1 != p0).float().mean().item())
    else:
        chiral_target_match = 0.0
        chiral_flip_rate = 0.0
        chiral_any_change_rate = 0.0

    even_mask = (y_eval == 0) | (y_eval == 2)
    even_invariance = (
        float((preds_conj[even_mask] == preds[even_mask]).float().mean().item())
        if bool(even_mask.any().item())
        else 0.0
    )
    return {
        "test_loss_y": loss_y,
        "test_acc": acc,
        "s1_acc": s1_acc,
        "s2_acc": s2_acc,
        "conj_target_acc_all": conj_all_acc,
        "chiral_conj_target_acc": chiral_target_match,
        "chiral_conj_flip_1_3_rate": chiral_flip_rate,
        "chiral_conj_any_change_rate": chiral_any_change_rate,
        "even_conj_invariance_rate": even_invariance,
    }


def _train_task_b_seed(
    model_name: TaskBModelName,
    seed: int,
    cfg: TaskBConfig,
    train_pool: tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor],
    eval_pool: tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor],
    snr_batch: tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor],
) -> dict[str, Any]:
    x_tr, y_tr, s1_tr, s2_tr, _ = train_pool
    x_ev, y_ev, s1_ev, s2_ev, _ = eval_pool
    x_snr, y_snr, s1_snr, s2_snr, _ = snr_batch

    torch.manual_seed(int(seed))
    model = _build_task_b_model(model_name, cfg)
    n_params = count_trainable_params(model)
    opt = torch.optim.AdamW(
        model.parameters(), lr=cfg.lr, weight_decay=cfg.weight_decay, foreach=True
    )
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=cfg.steps, eta_min=cfg.eta_min)
    batch_gen = torch.Generator(device="cpu")
    batch_gen.manual_seed(int(seed) + 7001)

    curve: list[dict[str, float | int]] = []
    grad_snrs: list[dict[str, float | int]] = []
    step1_alpha_grad_norm = 0.0
    snr_steps = {1, max(1, cfg.steps // 2), cfg.steps}

    t0 = time.perf_counter()
    for step in range(1, cfg.steps + 1):
        if step in snr_steps:
            snr = _compute_gradient_snr(
                model, x_snr, y_snr, s1_snr, s2_snr, cfg.aux_hop_weight, cfg.grad_snr_microbatches
            )
            grad_snrs.append({"step": int(step), "grad_snr": float(snr)})

        idx = torch.randint(0, x_tr.shape[0], (cfg.batch_size,), generator=batch_gen)
        xb, yb, s1b, s2b = x_tr[idx], y_tr[idx], s1_tr[idx], s2_tr[idx]

        model.train()
        opt.zero_grad(set_to_none=True)
        out = model(xb)
        loss = _task_b_loss(out, yb, s1b, s2b, cfg.aux_hop_weight)
        loss.backward()

        if step == 1 and isinstance(model, BiPrefixSymplecticGDN):
            g_l = model.symp_layer.alpha_logit.grad
            g_v = model.symp_layer.alpha_val.grad
            sq = 0.0
            if g_l is not None:
                sq += float(g_l.detach().float().pow(2).sum().item())
            if g_v is not None:
                sq += float(g_v.detach().float().pow(2).sum().item())
            step1_alpha_grad_norm = math.sqrt(sq)

        torch.nn.utils.clip_grad_norm_(model.parameters(), cfg.grad_clip)
        opt.step()
        sched.step()

        if step == 1 or step % cfg.log_interval == 0 or step == cfg.steps:
            train_acc_y = float((out[0].detach().argmax(dim=-1) == yb).float().mean().item())
            ev = _eval_task_b(model, x_ev, y_ev, s1_ev, s2_ev)
            curve.append(
                {
                    "step": int(step),
                    "train_loss": float(loss.detach().item()),
                    "train_acc_y": train_acc_y,
                    "test_loss_y": ev["test_loss_y"],
                    "test_acc": ev["test_acc"],
                    "s1_acc": ev["s1_acc"],
                    "s2_acc": ev["s2_acc"],
                    "chiral_conj_flip_1_3_rate": ev["chiral_conj_flip_1_3_rate"],
                }
            )

    wall_s = time.perf_counter() - t0
    final_eval = _eval_task_b(model, x_ev, y_ev, s1_ev, s2_ev)
    alpha_state: dict[str, list[float]] | None = None
    if isinstance(model, BiPrefixSymplecticGDN):
        alpha_state = {
            "alpha_logit": [float(v) for v in model.symp_layer.alpha_logit.detach().tolist()],
            "alpha_val": [float(v) for v in model.symp_layer.alpha_val.detach().tolist()],
        }

    return {
        "seed": int(seed),
        "trainable_params": n_params,
        "wall_seconds": float(wall_s),
        "final_metrics": final_eval,
        "mean_grad_snr": float(np.mean([g["grad_snr"] for g in grad_snrs])),
        "step1_grad_snr": float(grad_snrs[0]["grad_snr"]),
        "final_grad_snr": float(grad_snrs[-1]["grad_snr"]),
        "step1_alpha_grad_norm": float(step1_alpha_grad_norm),
        "alpha_final": alpha_state,
        "grad_snr_curve": grad_snrs,
        "training_curve": curve,
    }


def run_task_b_benchmark(cfg: TaskBConfig | None = None) -> dict[str, Any]:
    """Run Task B parameter-matched 3-seed CPU comparison."""
    _ensure_single_thread()
    if cfg is None:
        cfg = TaskBConfig()
    t0 = time.perf_counter()

    train_pool = build_task_b_pool(cfg.train_pool_size, seed=cfg.base_data_seed + 100)
    eval_pool = build_task_b_pool(cfg.eval_size, seed=cfg.base_data_seed + 999991)
    snr_batch = build_task_b_pool(cfg.batch_size, seed=cfg.base_data_seed + 888881)
    y_eval = eval_pool[1]

    model_names: tuple[TaskBModelName, ...] = (
        "std_real_attn",
        "real_linear_gdn",
        "biprefix_symplectic_gdn",
    )
    results: dict[str, Any] = {}
    parity_rows: list[dict[str, Any]] = []
    ref_params: int | None = None

    for name in model_names:
        per_seed = [
            _train_task_b_seed(name, seed, cfg, train_pool, eval_pool, snr_batch)
            for seed in cfg.seeds
        ]
        n_params = int(per_seed[0]["trainable_params"])
        if ref_params is None:
            ref_params = n_params
        pct_diff = 100.0 * (n_params - ref_params) / float(ref_params)

        accs = [r["final_metrics"]["test_acc"] for r in per_seed]
        s1_accs = [r["final_metrics"]["s1_acc"] for r in per_seed]
        s2_accs = [r["final_metrics"]["s2_acc"] for r in per_seed]
        flips = [r["final_metrics"]["chiral_conj_flip_1_3_rate"] for r in per_seed]
        ctarget = [r["final_metrics"]["chiral_conj_target_acc"] for r in per_seed]
        snrs = [r["mean_grad_snr"] for r in per_seed]
        parity_rows.append(
            {
                "model": name,
                "d_model": int(cfg.d_model),
                "n_heads": int(cfg.n_heads),
                "n_pause_tokens": int(cfg.n_pause_tokens if name == "biprefix_symplectic_gdn" else 0),
                "trainable_params": n_params,
                "delta_vs_std_real_attn_pct": float(pct_diff),
            }
        )
        results[name] = {
            "trainable_params": n_params,
            "mean_test_acc": float(np.mean(accs)),
            "std_test_acc": float(np.std(accs)),
            "min_test_acc": float(np.min(accs)),
            "max_test_acc": float(np.max(accs)),
            "mean_s1_acc": float(np.mean(s1_accs)),
            "mean_s2_acc": float(np.mean(s2_accs)),
            "mean_chiral_conj_flip_1_3_rate": float(np.mean(flips)),
            "mean_chiral_conj_target_acc": float(np.mean(ctarget)),
            "mean_even_conj_invariance_rate": float(
                np.mean([r["final_metrics"]["even_conj_invariance_rate"] for r in per_seed])
            ),
            "mean_grad_snr": float(np.mean(snrs)),
            "mean_wall_seconds": float(np.mean([r["wall_seconds"] for r in per_seed])),
            "per_seed": per_seed,
        }

    return {
        "task_name": "Task B: 2-hop Indirect Addressing + Mod-4 Sum under CFO Gauge Rotation",
        "config": {
            "n_nodes": TASK_B_N_NODES,
            "derangement_no_self_loops": True,
            "distinct_query_pair": True,
            "d_model": int(cfg.d_model),
            "n_heads": int(cfg.n_heads),
            "n_pause_tokens": int(cfg.n_pause_tokens),
            "seeds": [int(s) for s in cfg.seeds],
            "train_pool_size": int(cfg.train_pool_size),
            "eval_size": int(cfg.eval_size),
            "steps": int(cfg.steps),
            "batch_size": int(cfg.batch_size),
            "lr": float(cfg.lr),
            "eta_min": float(cfg.eta_min),
            "weight_decay": float(cfg.weight_decay),
            "aux_hop_weight": float(cfg.aux_hop_weight),
            "grad_snr_microbatches": int(cfg.grad_snr_microbatches),
            "torch_num_threads": int(torch.get_num_threads()),
        },
        "eval_label_counts": {str(c): int((y_eval == c).sum().item()) for c in range(4)},
        "parameter_parity_table": parity_rows,
        "models": results,
        "wall_seconds": float(time.perf_counter() - t0),
    }


def run_full_study(
    *,
    task_b_cfg: TaskBConfig | None = None,
    task_a_seeds: tuple[int, ...] = (11, 22, 33),
    task_a_steps: int = 80,
) -> dict[str, Any]:
    """Execute complete deterministic CPU study (Task A + Task B)."""
    _ensure_single_thread()
    t0 = time.perf_counter()
    task_a = run_task_a_benchmark(seeds=task_a_seeds, steps=task_a_steps)
    task_b = run_task_b_benchmark(cfg=task_b_cfg)
    total_wall = float(time.perf_counter() - t0)

    payload: dict[str, Any] = {
        "study_tag": STUDY_TAG,
        "arch_tag": STAGE23_ARCH_TAG,
        "schema_version": STUDY_SCHEMA_VERSION,
        "runtime": {
            "torch_version": torch.__version__,
            "numpy_version": np.__version__,
            "torch_num_threads": int(torch.get_num_threads()),
            "total_wall_seconds": total_wall,
        },
        "task_a": task_a,
        "task_b": task_b,
    }
    _assert_finite(payload)
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent / "study_results.json",
        help="Output path for finite JSON results.",
    )
    parser.add_argument(
        "--steps",
        type=int,
        default=350,
        help="Task B optimization steps per seed (default: 350).",
    )
    parser.add_argument(
        "--fast",
        action="store_true",
        help="Fast smoke mode (Task B steps=80, single seed=101, Task A steps=40).",
    )
    args = parser.parse_args(argv)

    if args.fast:
        tb_cfg = TaskBConfig(seeds=(101,), steps=80, log_interval=40)
        ta_steps = 40
    else:
        tb_cfg = TaskBConfig(steps=int(args.steps))
        ta_steps = 80

    payload = run_full_study(task_b_cfg=tb_cfg, task_a_steps=ta_steps)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n"
    args.out.write_bytes(text.encode("utf-8"))
    print(
        json.dumps(
            {
                "study_tag": payload["study_tag"],
                "total_wall_seconds": payload["runtime"]["total_wall_seconds"],
                "task_a_raw_acc": {
                    k: v["mean_test_acc"]
                    for k, v in payload["task_a"]["one_layer_raw_blocks_haar_u3"].items()
                },
                "task_b_acc": {
                    k: v["mean_test_acc"] for k, v in payload["task_b"]["models"].items()
                },
                "task_b_flip_1_3": {
                    k: v["mean_chiral_conj_flip_1_3_rate"]
                    for k, v in payload["task_b"]["models"].items()
                },
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
