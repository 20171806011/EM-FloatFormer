"""Phase 2 Complex-Covariant Relational Encoder, Protected Orthogonal Injection, EM-MAE & Heisenberg-Weyl Scaffold.

CPU-import-safe module (zero modal / transformers / peft / fla imports) implementing:
1. ``OrthogonalSubspaceProjector`` and ``Phase2ProtectedRelationalFrontend`` wrapping
   ``ReversibleIQFrontend`` without modifying ``iq_frontend.py``:
   - Preserves the 64 raw + 4 meta protected bytes bitwise in BF16 (and identical analytical
     raw inversion ``reconstruct_raw_from_embeddings``).
   - Routes ``rho == 0.0`` and ``power_only`` / ``raw_only`` / ``meta_only`` directly to the
     legacy ``ReversibleIQFrontend`` path before relational encoder or orthogonal mixing
     (``relation_calls == 0``).
   - Computes exact complete-QR orthogonal complement ``Q_perp`` of ``[Q_r, Q_s, Q_m]`` (or
     ``Q_s`` alone) and injects ``e_j = beta_s * [sqrt(1 - rho^2) Q_s s_j + rho U h_j]`` on the
     24 spectral slots only.
2. ``ComplexRelationalEncoder``:
   - 64-patch/page stem + 4 width-192 blocks (2 local ``r_loc=3`` + 2 global, plus ``local_only``
     ablation mode) separating charged complex channels (``C_c=64``, bias-free ``ComplexLinearNoBias``
     + smooth ``ComplexRadialGate``) from real invariant channels (``C_r=64``).
   - Global Hermitian (Re + Im) attention keeping charged complex channels alive into global
     layers + explicit directed antisymmetric imaginary edge lane ``Im(z_i conj(z_j))``.
   - Fixed 24 summary queries ``q0`` acting strictly on real invariant channels ``R`` only
     (never ``Re(q0^H k_j)`` on charged complex keys).
   - Unit-norm output with deterministic finite unit sentinel on silence / all-masked inputs.
3. Discrete Heisenberg-Weyl operator composition & exact 3-mask intersection
   ``V(n) = M_out(n) & M_mid(n - d1) & M_src(n - d1 - d2)`` with pre-forward common-support
   cropping and explicit empty-support handling.
4. Pre-norm EM-MAE parent masking (``apply_pre_norm_parent_mask``, ``slice_masked_parent_pages``,
   ``EMMAERelationalPretrainer``) and deterministic equal-norm nuisance lane baselines
   (``constant``, ``random``, ``shuffled_mismatch``).
"""
from __future__ import annotations

import hashlib
import math
from pathlib import Path
from typing import Any, Literal, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from .iq_frontend import (
    ASINH_KAPPA,
    AcquisitionMetadata,
    COMPAND_KAPPA,
    MULTIPAGE_HOP_SAMPLES,
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    RAW_GAIN_MIN,
    RAW_TOKEN_IN_DIM,
    ReversibleIQFrontend,
    SAMPLES_PER_RAW_TOKEN,
    SPEC_FREQ_BANDS,
    SPEC_TIME_REGIONS,
    SPEC_TOKEN_IN_DIM,
    STFT_SCALES,
    TOTAL_PAGE_TOKENS,
    _as_complex_page_tensor,
    _normalize_multipage_metadata,
)
from .public_datasets import default_external_cache_dir

STAGE14B_FULL_SHA256: str = "ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698"

DEFAULT_C_COMPLEX: int = 64
DEFAULT_C_REAL: int = 64
DEFAULT_D_REL: int = 192
DEFAULT_NUM_HEADS: int = 4
DEFAULT_R_LOC: int = 3
DEFAULT_RHO: float = 0.5
BF16_UNIT_ROUNDING_U: float = 2.0 ** -8  # 1/256 = 0.00390625

EncoderMode = Literal["global_4layer", "local_only"]
OrthMode = Literal["joint", "spectral_only"]
LaneMode = Literal["relational", "constant", "random", "shuffled_mismatch"]


# ---------------------------------------------------------------------------
# Complex Gauge-Covariant Primitives & Directed Antisymmetric Edges
# ---------------------------------------------------------------------------


class ComplexLinearNoBias(nn.Module):
    """Bias-free complex linear map preserving exact U(1) gauge law (e^{i theta} Z) -> e^{i theta} (W Z)."""

    def __init__(self, in_features: int, out_features: int, *, seed: int | None = None) -> None:
        super().__init__()
        self.in_features = int(in_features)
        self.out_features = int(out_features)
        scale = 1.0 / math.sqrt(float(2 * max(1, self.in_features)))
        if seed is not None:
            gen = torch.Generator(device="cpu").manual_seed(int(seed))
            w_re = torch.randn((self.out_features, self.in_features), generator=gen, dtype=torch.float32) * scale
            w_im = torch.randn((self.out_features, self.in_features), generator=gen, dtype=torch.float32) * scale
        else:
            w_re = torch.randn((self.out_features, self.in_features), dtype=torch.float32) * scale
            w_im = torch.randn((self.out_features, self.in_features), dtype=torch.float32) * scale
        self.weight_re = nn.Parameter(w_re)
        self.weight_im = nn.Parameter(w_im)

    def forward(self, z_re: torch.Tensor, z_im: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        xr = z_re.to(dtype=torch.float32)
        xi = z_im.to(dtype=torch.float32)
        wr = self.weight_re.to(dtype=torch.float32)
        wi = self.weight_im.to(dtype=torch.float32)
        out_re = F.linear(xr, wr) - F.linear(xi, wi)
        out_im = F.linear(xr, wi) + F.linear(xi, wr)
        return out_re, out_im


class ComplexRadialGate(nn.Module):
    """Smooth U(1)-covariant radial gate g(|Z|, R) * Z in (0, 1) with zero division-by-zero."""

    def __init__(self, c_complex: int, c_real: int) -> None:
        super().__init__()
        self.c_complex = int(c_complex)
        self.c_real = int(c_real)
        in_dim = self.c_complex + self.c_real
        hidden = max(self.c_complex, 64)
        self.gate_mlp = nn.Sequential(
            nn.Linear(in_dim, hidden),
            nn.GELU(),
            nn.Linear(hidden, self.c_complex),
        )

    def forward(
        self,
        z_re: torch.Tensor,
        z_im: torch.Tensor,
        r_inv: torch.Tensor,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        zr = z_re.to(dtype=torch.float32)
        zi = z_im.to(dtype=torch.float32)
        mag = (torch.sqrt(zr * zr + zi * zi + 1e-16) - 1e-8).clamp(min=0.0)
        gate_in = torch.cat([mag, r_inv.to(dtype=torch.float32)], dim=-1)
        g = torch.sigmoid(self.gate_mlp(gate_in))
        return g * zr, g * zi


def compute_directed_complex_edges(
    z: torch.Tensor | tuple[torch.Tensor, torch.Tensor],
    token_valid_mask: torch.Tensor | None = None,
    *,
    num_heads: int = DEFAULT_NUM_HEADS,
    return_real_and_imag: bool = False,
) -> torch.Tensor | tuple[torch.Tensor, torch.Tensor]:
    """Compute explicit directed antisymmetric imaginary edge lane Im(z_i conj(z_j)).

    Args:
        z: Complex tensor ``(B, N, C_c)`` or tuple ``(z_re, z_im)`` each ``(B, N, C_c)``.
        token_valid_mask: Optional boolean mask ``(B, N)``.
        num_heads: Number of heads splitting ``C_c``.
        return_real_and_imag: If True, return ``(e_re, e_im)``; otherwise return ``e_im`` of shape
            ``(B, N, N, num_heads)``.

    Algebraic invariants:
        - Antisymmetry: ``e_im[:, j, i, :] == -e_im[:, i, j, :]``.
        - Anti-conjugacy: under ``z -> conj(z)``, ``e_im -> -e_im`` and ``e_re -> e_re``.
        - U(1) invariance: under ``z -> e^{i theta} z``, both ``e_re`` and ``e_im`` are invariant.
    """
    if isinstance(z, tuple):
        zr, zi = z[0].to(dtype=torch.float32), z[1].to(dtype=torch.float32)
    elif torch.is_tensor(z) and z.is_complex():
        zr, zi = z.real.to(dtype=torch.float32), z.imag.to(dtype=torch.float32)
    else:
        raise TypeError("z must be a complex tensor or (z_re, z_im) tuple")

    if zr.ndim != 3 or zi.shape != zr.shape:
        raise ValueError(f"Expected shape (B, N, C_c), got {tuple(zr.shape)} and {tuple(zi.shape)}")
    bsz, n_pos, c_c = zr.shape
    h_cnt = int(num_heads)
    if h_cnt <= 0 or (c_c % h_cnt) != 0:
        raise ValueError(f"C_c={c_c} must be divisible by num_heads={h_cnt}")
    d_h = c_c // h_cnt
    scale = 1.0 / math.sqrt(float(d_h))

    zr_h = zr.reshape(bsz, n_pos, h_cnt, d_h).permute(0, 2, 1, 3)  # (B, H, N, d_h)
    zi_h = zi.reshape(bsz, n_pos, h_cnt, d_h).permute(0, 2, 1, 3)

    # Re(z_i conj(z_j)) = Re_i Re_j + Im_i Im_j
    e_re = (
        torch.matmul(zr_h, zr_h.transpose(-1, -2)) + torch.matmul(zi_h, zi_h.transpose(-1, -2))
    ) * scale
    # Im(z_i conj(z_j)) = Im_i Re_j - Re_i Im_j  (strictly antisymmetric in i <-> j)
    e_im = (
        torch.matmul(zi_h, zr_h.transpose(-1, -2)) - torch.matmul(zr_h, zi_h.transpose(-1, -2))
    ) * scale
    # Enforce exact zero diagonal against FP rounding noise
    diag_idx = torch.arange(n_pos, device=e_im.device)
    e_im[:, :, diag_idx, diag_idx] = 0.0

    if token_valid_mask is not None:
        vm = token_valid_mask.to(dtype=torch.bool, device=zr.device)
        if vm.shape != (bsz, n_pos):
            raise ValueError(f"token_valid_mask shape {tuple(vm.shape)} != ({bsz}, {n_pos})")
        pair_valid = vm.unsqueeze(1).unsqueeze(-1) & vm.unsqueeze(1).unsqueeze(-2)
        e_re = torch.where(pair_valid, e_re, torch.zeros_like(e_re))
        e_im = torch.where(pair_valid, e_im, torch.zeros_like(e_im))

    e_re_out = e_re.permute(0, 2, 3, 1).contiguous()  # (B, N, N, H)
    e_im_out = e_im.permute(0, 2, 3, 1).contiguous()  # (B, N, N, H)
    if return_real_and_imag:
        return e_re_out, e_im_out
    return e_im_out


def _global_complex_rms(
    z_re: torch.Tensor,
    z_im: torch.Tensor,
    patch_valid: torch.Tensor,
) -> torch.Tensor:
    """Compute U(1)-invariant per-observation scalar RMS over valid complex channels."""
    sq = (z_re * z_re + z_im * z_im).mean(dim=-1)  # (B, N)
    vm = patch_valid.to(dtype=torch.float32)
    denom = vm.sum(dim=-1, keepdim=True).clamp(min=1.0)
    mean_sq = (sq * vm).sum(dim=-1, keepdim=True) / denom
    return torch.sqrt(mean_sq.clamp(min=1e-12)).unsqueeze(-1)  # (B, 1, 1)


class CovariantAttentionBlock(nn.Module):
    """Width-192 (C_c=64 complex + C_r=64 real) U(1)-covariant attention block.

    Maintains charged complex stream Z (charge +1) and real invariant stream R (charge 0)
    while injecting Hermitian Re/Im attention logits and directed antisymmetric Im(z_i conj(z_j))
    edges into R without collapsing phase chirality.
    """

    def __init__(
        self,
        *,
        c_complex: int = DEFAULT_C_COMPLEX,
        c_real: int = DEFAULT_C_REAL,
        num_heads: int = DEFAULT_NUM_HEADS,
        is_local: bool = True,
        r_loc: int = DEFAULT_R_LOC,
    ) -> None:
        super().__init__()
        self.c_complex = int(c_complex)
        self.c_real = int(c_real)
        self.num_heads = int(num_heads)
        self.is_local = bool(is_local)
        self.r_loc = int(r_loc)
        if self.c_complex % self.num_heads != 0 or self.c_real % self.num_heads != 0:
            raise ValueError("c_complex and c_real must be divisible by num_heads")
        self.d_hc = self.c_complex // self.num_heads
        self.d_hr = self.c_real // self.num_heads

        # Charged complex projections (bias-free)
        self.q_c = ComplexLinearNoBias(self.c_complex, self.c_complex)
        self.k_c = ComplexLinearNoBias(self.c_complex, self.c_complex)
        self.v_c = ComplexLinearNoBias(self.c_complex, self.c_complex)
        self.o_c = ComplexLinearNoBias(self.c_complex, self.c_complex)
        self.edge_c = ComplexLinearNoBias(self.c_complex, self.c_complex)
        self.c_gate_attn = ComplexRadialGate(self.c_complex, self.c_real)

        # Complex FFN (bias-free + radial gate)
        self.ffn_c1 = ComplexLinearNoBias(self.c_complex, self.c_complex * 2)
        self.ffn_c2 = ComplexLinearNoBias(self.c_complex * 2, self.c_complex)
        self.c_gate_ffn1 = ComplexRadialGate(self.c_complex * 2, self.c_real)
        self.c_gate_ffn2 = ComplexRadialGate(self.c_complex, self.c_real)

        # Real invariant projections
        self.r_norm1 = nn.LayerNorm(self.c_real)
        self.q_r = nn.Linear(self.c_real, self.c_real)
        self.k_r = nn.Linear(self.c_real, self.c_real)
        self.v_r = nn.Linear(self.c_real, self.c_real)

        # Learnable per-head Hermitian attention weights (Re + Im) & relative-position bias
        self.alpha_re = nn.Parameter(torch.ones((1, self.num_heads, 1, 1), dtype=torch.float32))
        self.alpha_im = nn.Parameter(torch.ones((1, self.num_heads, 1, 1), dtype=torch.float32))
        self.rel_pos_bias = nn.Sequential(
            nn.Linear(3, 16),
            nn.GELU(),
            nn.Linear(16, self.num_heads),
        )

        # Real edge + value fusion
        edge_fuse_in = self.c_real + 3 * self.num_heads + 1
        self.r_edge_fuse = nn.Sequential(
            nn.LayerNorm(edge_fuse_in),
            nn.Linear(edge_fuse_in, self.c_real * 2),
            nn.GELU(),
            nn.Linear(self.c_real * 2, self.c_real),
        )
        self.r_norm2 = nn.LayerNorm(self.c_real)
        self.r_ffn = nn.Sequential(
            nn.Linear(self.c_real, self.c_real * 2),
            nn.GELU(),
            nn.Linear(self.c_real * 2, self.c_real),
        )

    def forward(
        self,
        z_re: torch.Tensor,
        z_im: torch.Tensor,
        r_inv: torch.Tensor,
        pos_norm: torch.Tensor,
        patch_valid: torch.Tensor,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        bsz, n_pos, _ = z_re.shape
        dev = z_re.device
        vm = patch_valid.to(dtype=torch.bool, device=dev)

        # Scale-stabilize Z using U(1)-invariant global complex RMS before Q/K dot products
        z_rms = _global_complex_rms(z_re, z_im, vm)
        z_re_n = z_re / z_rms
        z_im_n = z_im / z_rms

        qc_re, qc_im = self.q_c(z_re_n, z_im_n)
        kc_re, kc_im = self.k_c(z_re_n, z_im_n)
        vc_re, vc_im = self.v_c(z_re, z_im)

        r_n = self.r_norm1(r_inv)
        qr = self.q_r(r_n)
        kr = self.k_r(r_n)
        vr = self.v_r(r_n)

        # Reshape to heads
        qc_re_h = qc_re.reshape(bsz, n_pos, self.num_heads, self.d_hc).permute(0, 2, 1, 3)
        qc_im_h = qc_im.reshape(bsz, n_pos, self.num_heads, self.d_hc).permute(0, 2, 1, 3)
        kc_re_h = kc_re.reshape(bsz, n_pos, self.num_heads, self.d_hc).permute(0, 2, 1, 3)
        kc_im_h = kc_im.reshape(bsz, n_pos, self.num_heads, self.d_hc).permute(0, 2, 1, 3)
        vc_re_h = vc_re.reshape(bsz, n_pos, self.num_heads, self.d_hc).permute(0, 2, 1, 3)
        vc_im_h = vc_im.reshape(bsz, n_pos, self.num_heads, self.d_hc).permute(0, 2, 1, 3)

        qr_h = qr.reshape(bsz, n_pos, self.num_heads, self.d_hr).permute(0, 2, 1, 3)
        kr_h = kr.reshape(bsz, n_pos, self.num_heads, self.d_hr).permute(0, 2, 1, 3)
        vr_h = vr.reshape(bsz, n_pos, self.num_heads, self.d_hr).permute(0, 2, 1, 3)

        # Hermitian inner product <Q_c,i, K_c,j>_H = sum_d conj(Q_c,i,d) K_c,j,d
        re_qk = torch.matmul(qc_re_h, kc_re_h.transpose(-1, -2)) + torch.matmul(qc_im_h, kc_im_h.transpose(-1, -2))
        im_qk = torch.matmul(qc_re_h, kc_im_h.transpose(-1, -2)) - torch.matmul(qc_im_h, kc_re_h.transpose(-1, -2))
        c_scale = 1.0 / math.sqrt(float(2 * self.d_hc))
        r_scale = 1.0 / math.sqrt(float(self.d_hr))

        # Signed relative physical coordinate features (B, N, N, 3)
        delta_p = pos_norm.unsqueeze(2) - pos_norm.unsqueeze(1)  # (B, N, N)
        abs_dp = delta_p.abs()
        log_dp = torch.log1p(abs_dp * 64.0) / math.log1p(64.0)
        rel_feats = torch.stack([delta_p, abs_dp, log_dp], dim=-1)
        pos_bias = self.rel_pos_bias(rel_feats).permute(0, 3, 1, 2)  # (B, H, N, N)

        logits = (
            (self.alpha_re * re_qk + self.alpha_im * im_qk) * c_scale
            + torch.matmul(qr_h, kr_h.transpose(-1, -2)) * r_scale
            + pos_bias
        )

        # Valid attention mask (and local receptive window when local)
        key_valid = vm.unsqueeze(1).unsqueeze(2).expand(bsz, 1, n_pos, n_pos)
        query_valid = vm.unsqueeze(1).unsqueeze(3).expand(bsz, 1, n_pos, n_pos)
        attn_mask = key_valid & query_valid
        if self.is_local:
            idx = torch.arange(n_pos, device=dev)
            local_win = (idx.unsqueeze(1) - idx.unsqueeze(0)).abs() <= self.r_loc
            attn_mask = attn_mask & local_win.unsqueeze(0).unsqueeze(0)

        has_any_key = attn_mask.any(dim=-1, keepdim=True)
        safe_logits = torch.where(attn_mask, logits, torch.full_like(logits, -1e9))
        attn_weights = torch.where(
            has_any_key,
            torch.softmax(safe_logits, dim=-1),
            torch.zeros_like(safe_logits),
        )

        # Update charged complex stream Z (keeps charge +1 alive)
        zc_attn_re = torch.matmul(attn_weights, vc_re_h).permute(0, 2, 1, 3).reshape(bsz, n_pos, self.c_complex)
        zc_attn_im = torch.matmul(attn_weights, vc_im_h).permute(0, 2, 1, 3).reshape(bsz, n_pos, self.c_complex)
        zc_upd_re, zc_upd_im = self.o_c(zc_attn_re, zc_attn_im)
        z_next_re, z_next_im = self.c_gate_attn(z_re + zc_upd_re, z_im + zc_upd_im, r_inv)

        # Explicit directed antisymmetric imaginary edge lane Im(z_i conj(z_j))
        ze_re, ze_im = self.edge_c(z_next_re, z_next_im)
        ze_rms = _global_complex_rms(ze_re, ze_im, vm)
        ze_re_n = ze_re / ze_rms
        ze_im_n = ze_im / ze_rms
        e_re_ij, e_im_ij = compute_directed_complex_edges(
            (ze_re_n, ze_im_n),
            vm,
            num_heads=self.num_heads,
            return_real_and_imag=True,
        )  # (B, N, N, H)
        e_re_h = e_re_ij.permute(0, 3, 1, 2)  # (B, H, N, N)
        e_im_h = e_im_ij.permute(0, 3, 1, 2)  # (B, H, N, N)

        sgn_dir = torch.tanh(delta_p * 4.0).unsqueeze(1)  # (B, 1, N, N)
        edge_re_agg = (attn_weights * e_re_h).sum(dim=-1).permute(0, 2, 1)       # (B, N, H)
        edge_im_agg = (attn_weights * e_im_h).sum(dim=-1).permute(0, 2, 1)       # (B, N, H)
        edge_im_dir_agg = (attn_weights * sgn_dir * e_im_h).sum(dim=-1).permute(0, 2, 1)  # (B, N, H)

        vr_attn = torch.matmul(attn_weights, vr_h).permute(0, 2, 1, 3).reshape(bsz, n_pos, self.c_real)
        rel_pos_agg = (attn_weights.mean(dim=1) * delta_p).sum(dim=-1, keepdim=True)  # (B, N, 1)

        r_cat = torch.cat([vr_attn, edge_re_agg, edge_im_agg, edge_im_dir_agg, rel_pos_agg], dim=-1)
        r_mid = r_inv + self.r_edge_fuse(r_cat)
        r_next = r_mid + self.r_ffn(self.r_norm2(r_mid))

        # Complex FFN preserving charge +1
        cf_re, cf_im = self.ffn_c1(z_next_re, z_next_im)
        cf_re, cf_im = self.c_gate_ffn1(cf_re, cf_im, r_next)
        cf_re, cf_im = self.ffn_c2(cf_re, cf_im)
        z_out_re, z_out_im = self.c_gate_ffn2(z_next_re + cf_re, z_next_im + cf_im, r_next)

        vm_f = vm.unsqueeze(-1).to(dtype=torch.float32)
        return z_out_re * vm_f, z_out_im * vm_f, r_next * vm_f


class ComplexRelationalEncoder(nn.Module):
    """Question-blind U(1)-covariant relational encoder emitting 24 unit-norm summaries/page.

    Architecture:
      - 64-patch/page stem separating charged complex channels (C_c=64) from real invariant
        channels (C_r=64), total block width 192.
      - 4 width-192 blocks: 2 local (r_loc=3) + 2 global (or all 4 local in ``local_only``).
      - Fixed 24 summary queries ``q0`` cross-attending strictly over real invariant stream ``R``
        only (never computing ``Re(q0^H k_j)`` on charged complex keys).
      - Unit-norm output ``(B, 24 * P, d_rel)`` with finite deterministic unit sentinel on silence
        or all-masked inputs.
    """

    def __init__(
        self,
        *,
        d_rel: int = DEFAULT_D_REL,
        c_complex: int = DEFAULT_C_COMPLEX,
        c_real: int = DEFAULT_C_REAL,
        num_heads: int = DEFAULT_NUM_HEADS,
        r_loc: int = DEFAULT_R_LOC,
        encoder_mode: EncoderMode = "global_4layer",
        seed: int = 24101,
    ) -> None:
        super().__init__()
        if encoder_mode not in ("global_4layer", "local_only"):
            raise ValueError(f"Unknown encoder_mode={encoder_mode!r}")
        self.d_rel = int(d_rel)
        self.c_complex = int(c_complex)
        self.c_real = int(c_real)
        self.num_heads = int(num_heads)
        self.r_loc = int(r_loc)
        self.encoder_mode: EncoderMode = encoder_mode

        # Charged complex stem: 2 complex channels * 128 samples = 256 complex inputs -> C_c
        self.complex_stem = ComplexLinearNoBias(2 * SAMPLES_PER_RAW_TOKEN, self.c_complex, seed=seed)
        self.stem_gate = ComplexRadialGate(self.c_complex, self.c_real)

        # Real invariant stem: 11 per-patch scalar invariants -> C_r
        self.real_in_dim = 11
        self.real_stem = nn.Sequential(
            nn.Linear(self.real_in_dim, self.c_real),
            nn.LayerNorm(self.c_real),
            nn.GELU(),
        )

        # 4 width-192 blocks (2 local + 2 global, or 4 local in local_only)
        self.blocks = nn.ModuleList(
            [
                CovariantAttentionBlock(
                    c_complex=self.c_complex,
                    c_real=self.c_real,
                    num_heads=self.num_heads,
                    is_local=(True if (b_idx < 2 or self.encoder_mode == "local_only") else False),
                    r_loc=self.r_loc,
                )
                for b_idx in range(4)
            ]
        )

        # Fixed 24 summary queries q0 reading ONLY real invariant stream R
        gen = torch.Generator(device="cpu").manual_seed(int(seed) + 77)
        q0_init = torch.randn((1, NUM_SPEC_TOKENS, self.c_real), generator=gen, dtype=torch.float32) * 0.02
        self.q0 = nn.Parameter(q0_init)
        self.read_norm = nn.LayerNorm(self.c_real)
        self.read_k = nn.Linear(self.c_real, self.c_real)
        self.read_v = nn.Linear(self.c_real, self.c_real)
        self.read_out = nn.Linear(self.c_real, self.d_rel)

        # Static scale/time-region positional anchors (3 scales x 8 time regions)
        region_centers = torch.linspace(-1.0 + 1.0 / SPEC_TIME_REGIONS, 1.0 - 1.0 / SPEC_TIME_REGIONS, SPEC_TIME_REGIONS)
        centers_24 = region_centers.repeat(len(STFT_SCALES))  # (24,)
        scales_24 = torch.repeat_interleave(torch.arange(len(STFT_SCALES), dtype=torch.float32), SPEC_TIME_REGIONS)
        self.register_buffer("query_region_centers", centers_24)
        self.register_buffer("query_scale_idx", scales_24)
        self.region_bias_proj = nn.Linear(4, 1)

        # Deterministic finite unit sentinel [1, 0, ..., 0]
        sentinel = torch.zeros((self.d_rel,), dtype=torch.float32)
        sentinel[0] = 1.0
        self.register_buffer("unit_sentinel", sentinel)

    def _prepare_inputs(
        self,
        iq_pages: torch.Tensor,
        *,
        valid_samples: torch.Tensor | None = None,
        metadata_pages: Sequence[Sequence[AcquisitionMetadata]] | None = None,
        sample_valid_mask: torch.Tensor | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        if iq_pages.ndim == 2:
            iq_p = iq_pages.unsqueeze(1)
        elif iq_pages.ndim == 3:
            iq_p = iq_pages
        else:
            raise ValueError(f"Expected (B, 8192) or (B, P, 8192), got {tuple(iq_pages.shape)}")

        bsz, num_pages, page_len = iq_p.shape
        if page_len != PAGE_SAMPLES:
            raise ValueError(f"Expected PAGE_SAMPLES={PAGE_SAMPLES}, got {page_len}")
        dev = iq_p.device
        iq_c = iq_p.to(dtype=torch.complex64)

        if valid_samples is None:
            if metadata_pages is not None:
                vs = torch.tensor(
                    [[max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in row] for row in metadata_pages],
                    device=dev,
                    dtype=torch.long,
                )
            else:
                vs = torch.full((bsz, num_pages), PAGE_SAMPLES, device=dev, dtype=torch.long)
        else:
            vs = valid_samples.to(device=dev, dtype=torch.long)
            if vs.ndim == 1:
                vs = vs.unsqueeze(1)

        s_idx = torch.arange(PAGE_SAMPLES, device=dev).view(1, 1, PAGE_SAMPLES)
        vmask = s_idx < vs.unsqueeze(-1)
        if sample_valid_mask is not None:
            svm = sample_valid_mask.to(dtype=torch.bool, device=dev)
            if svm.ndim == 2:
                svm = svm.unsqueeze(1)
            if svm.shape != (bsz, num_pages, PAGE_SAMPLES):
                raise ValueError(f"sample_valid_mask shape {tuple(svm.shape)} != ({bsz}, {num_pages}, {PAGE_SAMPLES})")
            vmask = vmask & svm

        x_clean = torch.where(vmask, iq_c, torch.zeros_like(iq_c))

        # Per-page visible RMS (computed strictly over visible valid samples)
        vis_counts = vmask.float().sum(dim=-1).clamp(min=1.0)  # (B, P)
        page_pow = (x_clean.real.pow(2) + x_clean.imag.pow(2)).sum(dim=-1) / vis_counts
        page_rms = torch.sqrt(page_pow.clamp(min=0.0))  # (B, P)

        # Physical patch coordinates
        n_pos = num_pages * NUM_RAW_TOKENS
        patch_centers_local = (
            torch.arange(NUM_RAW_TOKENS, device=dev, dtype=torch.float32) + 0.5
        ) * float(SAMPLES_PER_RAW_TOKEN)
        if metadata_pages is not None:
            starts = torch.tensor(
                [[float(m.start_sample_offset) for m in row] for row in metadata_pages],
                device=dev,
                dtype=torch.float32,
            )  # (B, P)
            fs_valid = torch.tensor(
                [[1.0 if (m.sample_rate_hz is not None and m.sample_rate_hz > 0.0) else 0.0 for m in row] for row in metadata_pages],
                device=dev,
                dtype=torch.float32,
            )
            fs_log = torch.tensor(
                [[math.log10(max(m.sample_rate_hz, 10.0)) / 10.0 if (m.sample_rate_hz is not None and m.sample_rate_hz > 0.0) else 0.1 for m in row] for row in metadata_pages],
                device=dev,
                dtype=torch.float32,
            )
        else:
            starts = (
                torch.arange(num_pages, device=dev, dtype=torch.float32) * float(MULTIPAGE_HOP_SAMPLES)
            ).unsqueeze(0).expand(bsz, num_pages)
            fs_valid = torch.zeros((bsz, num_pages), device=dev, dtype=torch.float32)
            fs_log = torch.full((bsz, num_pages), 0.1, device=dev, dtype=torch.float32)

        abs_centers = starts.unsqueeze(-1) + patch_centers_local.view(1, 1, NUM_RAW_TOKENS)  # (B, P, 64)
        abs_flat = abs_centers.reshape(bsz, n_pos)
        win_min = starts.min(dim=1, keepdim=True).values  # (B, 1)
        win_max = (starts.max(dim=1, keepdim=True).values + float(PAGE_SAMPLES)).clamp(min=1.0)
        win_span = (win_max - win_min).clamp(min=float(PAGE_SAMPLES))
        pos_norm = 2.0 * ((abs_flat - win_min) / win_span) - 1.0  # in [-1, 1]

        # Page-local normalized center in [-1, 1] for 24-query scale/time-region prior
        local_norm = (2.0 * (patch_centers_local / float(PAGE_SAMPLES)) - 1.0).view(1, 1, NUM_RAW_TOKENS).expand(bsz, num_pages, NUM_RAW_TOKENS)

        return x_clean, vmask, page_rms, pos_norm, local_norm, torch.stack([fs_valid, fs_log], dim=-1)

    def encode_backbone(
        self,
        iq_pages: torch.Tensor,
        *,
        valid_samples: torch.Tensor | None = None,
        metadata_pages: Sequence[Sequence[AcquisitionMetadata]] | None = None,
        sample_valid_mask: torch.Tensor | None = None,
    ) -> dict[str, torch.Tensor]:
        """Run patch stem and 4 covariant blocks, returning charged Z, invariant R, and masks."""
        x_clean, vmask, page_rms, pos_norm, local_norm, fs_info = self._prepare_inputs(
            iq_pages,
            valid_samples=valid_samples,
            metadata_pages=metadata_pages,
            sample_valid_mask=sample_valid_mask,
        )
        bsz, num_pages, _ = x_clean.shape
        n_pos = num_pages * NUM_RAW_TOKENS

        blocks = x_clean.reshape(bsz, n_pos, SAMPLES_PER_RAW_TOKEN)
        block_vmask = vmask.reshape(bsz, n_pos, SAMPLES_PER_RAW_TOKEN)
        patch_valid = block_vmask.any(dim=-1)  # (B, N_pos)

        mag = torch.abs(blocks)  # (B, N_pos, 128)
        a_j = mag.amax(dim=-1)   # (B, N_pos)
        is_nonzero = (a_j > 0.0).float()

        safe_a = torch.where(a_j > 0.0, a_j, torch.ones_like(a_j)).unsqueeze(-1)
        safe_mag = torch.where(mag > 0.0, mag, torch.ones_like(mag))
        unit_phasor = torch.where(mag > 0.0, blocks / safe_mag, torch.zeros_like(blocks))
        comp_mag = torch.asinh(COMPAND_KAPPA * (mag / safe_a)) / ASINH_KAPPA
        u_phasor = unit_phasor * comp_mag  # charge +1, |u| <= 1

        page_rms_patch = page_rms.unsqueeze(-1).expand(bsz, num_pages, NUM_RAW_TOKENS).reshape(bsz, n_pos)
        safe_page_rms = page_rms_patch.clamp(min=1e-12).unsqueeze(-1)
        x_rel = blocks / safe_page_rms
        mag_rel = torch.abs(x_rel)
        safe_mag_rel = torch.where(mag_rel > 0.0, mag_rel, torch.ones_like(mag_rel))
        clamp_scale = torch.where(mag_rel > 0.0, mag_rel.clamp(max=1e3) / safe_mag_rel, torch.zeros_like(mag_rel))
        x_rel = x_rel * clamp_scale  # charge +1

        c_in_re = torch.cat([u_phasor.real, x_rel.real], dim=-1)  # (B, N_pos, 256)
        c_in_im = torch.cat([u_phasor.imag, x_rel.imag], dim=-1)  # (B, N_pos, 256)

        # U(1)-invariant real patch scalars (charge 0)
        patch_vis_cnt = block_vmask.float().sum(dim=-1).clamp(min=1.0)
        patch_pow = (blocks.real.pow(2) + blocks.imag.pow(2)).sum(dim=-1) / patch_vis_cnt
        patch_rms = torch.sqrt(patch_pow.clamp(min=0.0))

        log_a = torch.where(a_j > 0.0, torch.log10(a_j.clamp(min=1e-30)), torch.full_like(a_j, RAW_GAIN_MIN))
        log_a_norm = (log_a + 3.0) / 9.0
        log_a_rel = torch.where(
            a_j > 0.0,
            torch.log10((a_j / page_rms_patch.clamp(min=1e-30)).clamp(min=1e-12)) / 6.0,
            torch.full_like(a_j, -2.0),
        )
        log_patch_rms = torch.where(
            patch_rms > 0.0,
            (torch.log10(patch_rms.clamp(min=1e-30)) + 3.0) / 9.0,
            torch.full_like(patch_rms, -1.0),
        )
        log_page_rms = torch.where(
            page_rms_patch > 0.0,
            (torch.log10(page_rms_patch.clamp(min=1e-30)) + 3.0) / 9.0,
            torch.full_like(page_rms_patch, -1.0),
        )
        valid_frac = block_vmask.float().mean(dim=-1)
        near_peak = (mag >= 0.999999 * safe_a) & (mag > 0.0)
        has_clip = (near_peak.sum(dim=-1) >= 3).float()

        fs_v_patch = fs_info[:, :, 0].unsqueeze(-1).expand(bsz, num_pages, NUM_RAW_TOKENS).reshape(bsz, n_pos)
        fs_l_patch = fs_info[:, :, 1].unsqueeze(-1).expand(bsz, num_pages, NUM_RAW_TOKENS).reshape(bsz, n_pos)
        page_idx_norm = (
            torch.arange(num_pages, device=x_clean.device, dtype=torch.float32) / float(max(1, num_pages - 1))
            if num_pages > 1
            else torch.zeros((1,), device=x_clean.device, dtype=torch.float32)
        ).view(1, num_pages, 1).expand(bsz, num_pages, NUM_RAW_TOKENS).reshape(bsz, n_pos)

        r_scalars = torch.stack(
            [
                log_a_norm,
                log_a_rel,
                log_patch_rms,
                log_page_rms,
                valid_frac,
                is_nonzero,
                has_clip,
                pos_norm,
                page_idx_norm,
                fs_v_patch,
                fs_l_patch,
            ],
            dim=-1,
        )  # (B, N_pos, 11)

        vm_f = patch_valid.unsqueeze(-1).to(dtype=torch.float32)
        r_inv = self.real_stem(r_scalars) * vm_f
        z_re, z_im = self.complex_stem(c_in_re, c_in_im)
        z_re, z_im = self.stem_gate(z_re, z_im, r_inv)
        z_re = z_re * vm_f
        z_im = z_im * vm_f

        for blk in self.blocks:
            z_re, z_im, r_inv = blk(z_re, z_im, r_inv, pos_norm, patch_valid)

        return {
            "z_re": z_re,
            "z_im": z_im,
            "r_inv": r_inv,
            "patch_valid": patch_valid,
            "page_rms": page_rms,
            "pos_norm": pos_norm,
            "local_norm": local_norm,
            "num_pages": torch.tensor(num_pages, device=x_clean.device),
        }

    def compute_directed_complex_edges(
        self,
        iq_pages: torch.Tensor,
        *,
        valid_samples: torch.Tensor | None = None,
        metadata_pages: Sequence[Sequence[AcquisitionMetadata]] | None = None,
        sample_valid_mask: torch.Tensor | None = None,
    ) -> torch.Tensor:
        """Return the (B, N_pos, N_pos, H) directed antisymmetric Im(z_i conj(z_j)) tensor."""
        bb = self.encode_backbone(
            iq_pages,
            valid_samples=valid_samples,
            metadata_pages=metadata_pages,
            sample_valid_mask=sample_valid_mask,
        )
        e_im = compute_directed_complex_edges(
            (bb["z_re"], bb["z_im"]),
            bb["patch_valid"],
            num_heads=self.num_heads,
            return_real_and_imag=False,
        )
        assert torch.is_tensor(e_im)
        return e_im

    def forward(
        self,
        iq_pages: torch.Tensor,
        *,
        valid_samples: torch.Tensor | None = None,
        metadata_pages: Sequence[Sequence[AcquisitionMetadata]] | None = None,
        sample_valid_mask: torch.Tensor | None = None,
    ) -> torch.Tensor:
        """Encode observation into unit-norm (B, 24 * P, d_rel) summaries using real-only q0."""
        bb = self.encode_backbone(
            iq_pages,
            valid_samples=valid_samples,
            metadata_pages=metadata_pages,
            sample_valid_mask=sample_valid_mask,
        )
        r_inv = bb["r_inv"]              # (B, 64*P, C_r)
        patch_valid = bb["patch_valid"]  # (B, 64*P)
        page_rms = bb["page_rms"]        # (B, P)
        local_norm = bb["local_norm"]    # (B, P, 64)
        bsz, num_pages = page_rms.shape
        n_pos = num_pages * NUM_RAW_TOKENS

        # Readout strictly over real invariant stream R (NEVER Re(q0^H k_j) on charged Z!)
        r_n = self.read_norm(r_inv)
        k_r = self.read_k(r_n)  # (B, N_pos, C_r)
        v_r = self.read_v(r_n)  # (B, N_pos, C_r)

        # Build 24 * P page-indexed fixed queries q0
        q_all = self.q0.expand(bsz, -1, -1)  # (B, 24, C_r)
        q_pages = q_all.unsqueeze(1).expand(bsz, num_pages, NUM_SPEC_TOKENS, self.c_real).reshape(
            bsz, num_pages * NUM_SPEC_TOKENS, self.c_real
        )

        # Scale / time-region positional prior matching query (p, m) to patch j
        q_centers = self.query_region_centers.view(1, NUM_SPEC_TOKENS).expand(num_pages, NUM_SPEC_TOKENS).reshape(-1)
        q_scales = (self.query_scale_idx / float(max(1, len(STFT_SCALES) - 1))).view(1, NUM_SPEC_TOKENS).expand(num_pages, NUM_SPEC_TOKENS).reshape(-1)
        q_page_id = torch.arange(num_pages, device=r_inv.device, dtype=torch.float32).unsqueeze(1).expand(num_pages, NUM_SPEC_TOKENS).reshape(-1)
        j_page_id = torch.arange(num_pages, device=r_inv.device, dtype=torch.float32).unsqueeze(1).expand(num_pages, NUM_RAW_TOKENS).reshape(-1)

        same_page = (q_page_id.unsqueeze(1) == j_page_id.unsqueeze(0)).float()  # (24*P, 64*P)
        j_local = local_norm.reshape(bsz, n_pos)
        dp_local = q_centers.view(1, -1, 1) - j_local.unsqueeze(1)  # (B, 24*P, 64*P)
        q_sc_b = q_scales.view(1, -1, 1).expand(bsz, num_pages * NUM_SPEC_TOKENS, n_pos)
        sp_b = same_page.unsqueeze(0).expand(bsz, -1, -1)
        bias_feats = torch.stack([dp_local, dp_local.abs(), sp_b, q_sc_b], dim=-1)
        region_bias = self.region_bias_proj(bias_feats).squeeze(-1)  # (B, 24*P, 64*P)

        logits = torch.matmul(q_pages, k_r.transpose(-1, -2)) / math.sqrt(float(self.c_real)) + region_bias
        k_mask = patch_valid.unsqueeze(1).expand(bsz, num_pages * NUM_SPEC_TOKENS, n_pos)
        has_any_valid = k_mask.any(dim=-1, keepdim=True)
        safe_logits = torch.where(k_mask, logits, torch.full_like(logits, -1e9))
        attn = torch.where(
            has_any_valid,
            torch.softmax(safe_logits, dim=-1),
            torch.zeros_like(safe_logits),
        )
        pooled = torch.matmul(attn, v_r)  # (B, 24*P, C_r)
        raw_h = self.read_out(pooled)     # (B, 24*P, d_rel)

        # Normalize to exact unit L2 norm with finite unit sentinel for silence / all-masked
        page_has_valid = patch_valid.reshape(bsz, num_pages, NUM_RAW_TOKENS).any(dim=-1)
        page_active = page_has_valid & (page_rms > 1e-20)  # (B, P)
        obs_active = page_active.any(dim=-1, keepdim=True).unsqueeze(-1)  # (B, 1, 1)

        norms = raw_h.norm(dim=-1, keepdim=True)
        valid_norm = obs_active & (norms > 1e-12)
        safe_norms = norms.clamp(min=1e-12)
        h_unit = raw_h / safe_norms
        sentinel = self.unit_sentinel.view(1, 1, self.d_rel).expand_as(h_unit)
        return torch.where(valid_norm, h_unit, sentinel)


# ---------------------------------------------------------------------------
# Orthogonal Subspace Complement & Protected Relational Frontend
# ---------------------------------------------------------------------------


def verify_subspace_orthogonality(
    q_r: torch.Tensor,
    q_s: torch.Tensor,
    q_m: torch.Tensor,
    u: torch.Tensor,
    *,
    tol: float = 1e-4,
    orth_mode: OrthMode = "joint",
    raise_on_fail: bool = False,
) -> dict[str, Any]:
    """Verify FP32 spectral-norm column orthonormality and cross-subspace orthogonality < tol."""
    qr_f = q_r.detach().to(dtype=torch.float32)
    qs_f = q_s.detach().to(dtype=torch.float32)
    qm_f = q_m.detach().to(dtype=torch.float32)
    u_f = u.detach().to(dtype=torch.float32)

    def _iso_err(mat: torch.Tensor) -> float:
        gram = mat.transpose(0, 1) @ mat
        eye = torch.eye(mat.shape[1], dtype=torch.float32, device=mat.device)
        return float(torch.linalg.matrix_norm(gram - eye, ord=2).item())

    def _cross_norm(a: torch.Tensor, b: torch.Tensor) -> float:
        return float(torch.linalg.matrix_norm(a.transpose(0, 1) @ b, ord=2).item())

    err_qr = _iso_err(qr_f)
    err_qs = _iso_err(qs_f)
    err_qm = _iso_err(qm_f)
    err_u = _iso_err(u_f)

    cross_ru = _cross_norm(qr_f, u_f)
    cross_su = _cross_norm(qs_f, u_f)
    cross_mu = _cross_norm(qm_f, u_f)

    cross_rs = _cross_norm(qr_f, qs_f)
    cross_rm = _cross_norm(qr_f, qm_f)
    cross_sm = _cross_norm(qs_f, qm_f)

    if orth_mode == "joint":
        max_cross_u = max(cross_ru, cross_su, cross_mu)
    elif orth_mode == "spectral_only":
        max_cross_u = cross_su
    else:
        raise ValueError(f"Unknown orth_mode={orth_mode!r}")

    max_iso = max(err_qr, err_qs, err_qm, err_u)
    passed = bool(max_iso < float(tol) and max_cross_u < float(tol))
    report = {
        "passed": passed,
        "orth_mode": orth_mode,
        "tol": float(tol),
        "err_qr_iso": err_qr,
        "err_qs_iso": err_qs,
        "err_qm_iso": err_qm,
        "err_u_iso": err_u,
        "cross_qr_u": cross_ru,
        "cross_qs_u": cross_su,
        "cross_qm_u": cross_mu,
        "cross_qr_qs": cross_rs,
        "cross_qr_qm": cross_rm,
        "cross_qs_qm": cross_sm,
        "max_isometry_error": max_iso,
        "max_cross_u_error": max_cross_u,
    }
    if raise_on_fail and not passed:
        raise RuntimeError(f"Subspace orthogonality check failed: {report}")
    return report


def invert_spectral_features(
    spec_emb: torch.Tensor,
    q_s: torch.Tensor,
    beta_s: torch.Tensor | float,
    rho: float,
) -> torch.Tensor:
    """Analytical left-inverse s_hat = Q_s^T e / (beta_s * sqrt(1 - rho^2)) rejecting rho >= 1.0."""
    rho_f = float(rho)
    if rho_f < 0.0 or rho_f >= 1.0:
        raise ValueError(f"Spectral left-inverse requires 0 <= rho < 1.0 (rho=1.0 is non-invertible), got {rho}")
    a = math.sqrt(1.0 - rho_f * rho_f)
    beta_f = float(beta_s.item()) if torch.is_tensor(beta_s) else float(beta_s)
    return torch.matmul(spec_emb.to(dtype=torch.float32) / (beta_f * a), q_s.detach().to(dtype=torch.float32))


def invert_relational_summaries(
    spec_emb: torch.Tensor,
    u: torch.Tensor,
    beta_s: torch.Tensor | float,
    rho: float,
) -> torch.Tensor:
    """Analytical left-inverse h_hat = U^T e / (beta_s * rho) for 0 < rho < 1."""
    rho_f = float(rho)
    if rho_f <= 0.0 or rho_f >= 1.0:
        raise ValueError(f"Relational left-inverse requires 0 < rho < 1.0, got {rho}")
    beta_f = float(beta_s.item()) if torch.is_tensor(beta_s) else float(beta_s)
    return torch.matmul(spec_emb.to(dtype=torch.float32) / (beta_f * rho_f), u.detach().to(dtype=torch.float32))


def bf16_spectral_inversion_bound(
    rho: float,
    *,
    eta_q: float = 0.0,
    eta_c: float = 0.0,
    u_bf16: float = BF16_UNIT_ROUNDING_U,
) -> float:
    """Theoretical FP64 worst-case BF16 quantization error bound on s_hat: u/a + eta_q + rho*eta_c/a."""
    rho_f = float(rho)
    if rho_f < 0.0 or rho_f >= 1.0:
        raise ValueError(f"Inversion bound requires 0 <= rho < 1.0, got {rho}")
    a = math.sqrt(1.0 - rho_f * rho_f)
    return float(u_bf16) / a + float(eta_q) + (rho_f * float(eta_c)) / a


class OrthogonalSubspaceProjector(nn.Module):
    """Exact FP32 orthogonal complement projector U = Q_perp @ U_local orthogonal to [Q_r, Q_s, Q_m]."""

    def __init__(
        self,
        hidden_size: int,
        q_r: torch.Tensor,
        q_s: torch.Tensor,
        q_m: torch.Tensor,
        *,
        d_rel: int = DEFAULT_D_REL,
        orth_mode: OrthMode = "joint",
        learn_u: bool = False,
        u_seed: int = 24001,
        rank_tol: float = 1e-5,
    ) -> None:
        super().__init__()
        self.hidden_size = int(hidden_size)
        self.d_rel = int(d_rel)
        self.orth_mode: OrthMode = orth_mode

        if orth_mode == "joint":
            q_block = torch.cat(
                [
                    q_r.detach().to(dtype=torch.float32),
                    q_s.detach().to(dtype=torch.float32),
                    q_m.detach().to(dtype=torch.float32),
                ],
                dim=1,
            )
        elif orth_mode == "spectral_only":
            q_block = q_s.detach().to(dtype=torch.float32)
        else:
            raise ValueError(f"Unknown orth_mode={orth_mode!r}")

        if q_block.shape[0] != self.hidden_size:
            raise ValueError(f"Expected row dim {self.hidden_size}, got {q_block.shape[0]}")
        block_rank = int(q_block.shape[1])
        if self.hidden_size < block_rank + self.d_rel:
            raise ValueError(
                f"hidden_size={self.hidden_size} too small for orth_mode={orth_mode!r} "
                f"(subspace dim {block_rank} + d_rel {self.d_rel} = {block_rank + self.d_rel})"
            )

        s_vals = torch.linalg.svdvals(q_block)
        if float(s_vals.min().item()) <= float(rank_tol):
            raise ValueError(
                f"Subspace matrix is rank-deficient (min singular value {float(s_vals.min().item()):.3e} <= {rank_tol})"
            )

        q_full, _ = torch.linalg.qr(q_block, mode="complete")
        q_perp = q_full[:, block_rank:].contiguous()
        self.complement_dim = int(q_perp.shape[1])
        self.register_buffer("q_perp", q_perp)

        gen = torch.Generator(device="cpu").manual_seed(int(u_seed))
        mat = torch.randn((self.complement_dim, self.d_rel), generator=gen, dtype=torch.float32)
        u_init, r_init = torch.linalg.qr(mat, mode="reduced")
        diag_sign = torch.where(torch.diagonal(r_init) >= 0.0, 1.0, -1.0)
        u_init = u_init * diag_sign.unsqueeze(0)
        self.raw_u_weight = nn.Parameter(u_init, requires_grad=bool(learn_u))

    def orthogonal_u(self) -> torch.Tensor:
        """Return exact FP32 orthonormal matrix U of shape (hidden_size, d_rel) in Q_perp."""
        u_loc, r_u = torch.linalg.qr(self.raw_u_weight.to(dtype=torch.float32), mode="reduced")
        diag_sign = torch.where(torch.diagonal(r_u) >= 0.0, 1.0, -1.0)
        u_loc = u_loc * diag_sign.unsqueeze(0)
        return self.q_perp.to(dtype=torch.float32) @ u_loc

    def forward(self, h: torch.Tensor) -> torch.Tensor:
        u = self.orthogonal_u()
        return F.linear(h.to(dtype=torch.float32), u)


class Phase2ProtectedRelationalFrontend(nn.Module):
    """Protected Phase 2 wrapper around ``ReversibleIQFrontend`` with orthogonal spectral injection.

    Guarantees:
      - ``64`` raw + ``4`` meta tokens match ``legacy_frontend`` bitwise in BF16 (``torch.equal``).
      - ``reconstruct_raw_from_embeddings`` / ``reconstruct_pages_from_embeddings`` unchanged.
      - ``rho == 0.0`` and ``power_only`` / ``raw_only`` / ``meta_only`` execute the exact legacy
        ``ReversibleIQFrontend`` path before invoking ``relational_encoder`` or orthogonal mixing.
      - Equal-norm nuisance lane baselines (``constant``, ``random``, ``shuffled_mismatch``).
    """

    def __init__(
        self,
        legacy_frontend: ReversibleIQFrontend,
        *,
        relational_encoder: ComplexRelationalEncoder | None = None,
        rho: float = DEFAULT_RHO,
        d_rel: int = DEFAULT_D_REL,
        orth_mode: OrthMode = "joint",
        lane_mode: LaneMode = "relational",
        nuisance_seed: int = 24501,
        freeze_legacy_raw_meta: bool = True,
        freeze_legacy_spec: bool = True,
        learn_u: bool = False,
        u_seed: int = 24001,
    ) -> None:
        super().__init__()
        rho_f = float(rho)
        if rho_f < 0.0 or rho_f >= 1.0:
            raise ValueError(f"rho must lie in [0.0, 1.0), got {rho}")
        if lane_mode not in ("relational", "constant", "random", "shuffled_mismatch"):
            raise ValueError(f"Unknown lane_mode={lane_mode!r}")

        self.legacy_frontend = legacy_frontend
        self.hidden_size = int(legacy_frontend.hidden_size)
        self.rho = rho_f
        self.d_rel = int(d_rel)
        self.orth_mode: OrthMode = orth_mode
        self.lane_mode: LaneMode = lane_mode
        self.nuisance_seed = int(nuisance_seed)
        self.relation_calls: int = 0
        self.orth_mix_calls: int = 0

        if freeze_legacy_raw_meta:
            for p in self.legacy_frontend.raw_proj.parameters():
                p.requires_grad_(False)
            for p in self.legacy_frontend.meta_proj.parameters():
                p.requires_grad_(False)
        if freeze_legacy_spec:
            for p in self.legacy_frontend.spec_proj.parameters():
                p.requires_grad_(False)

        if relational_encoder is None:
            self.relational_encoder = ComplexRelationalEncoder(d_rel=self.d_rel)
        else:
            if int(relational_encoder.d_rel) != self.d_rel:
                raise ValueError(
                    f"relational_encoder.d_rel={relational_encoder.d_rel} != d_rel={self.d_rel}"
                )
            self.relational_encoder = relational_encoder

        q_r = self.legacy_frontend.raw_proj.orthogonal_weight()
        q_s = self.legacy_frontend.spec_proj.orthogonal_weight()
        q_m = self.legacy_frontend.meta_proj.orthogonal_weight()
        self.orth_proj = OrthogonalSubspaceProjector(
            self.hidden_size,
            q_r,
            q_s,
            q_m,
            d_rel=self.d_rel,
            orth_mode=orth_mode,
            learn_u=learn_u,
            u_seed=u_seed,
        )

        # Deterministic per-slot constant unit vectors (independent of input, label, hash, batch)
        gen = torch.Generator(device="cpu").manual_seed(self.nuisance_seed + 17)
        c_raw = torch.randn((NUM_SPEC_TOKENS, self.d_rel), generator=gen, dtype=torch.float32)
        c_unit = c_raw / c_raw.norm(dim=-1, keepdim=True).clamp(min=1e-12)
        self.register_buffer("const_nuisance", c_unit)

    @property
    def ablation_mode(self) -> str:
        return self.legacy_frontend.ablation_mode

    @ablation_mode.setter
    def ablation_mode(self, mode: str) -> None:
        if mode not in ("full", "raw_only", "power_only", "meta_only"):
            raise ValueError(f"Unknown ablation_mode={mode!r}")
        self.legacy_frontend.ablation_mode = mode  # type: ignore[assignment]

    def reset_call_counters(self) -> None:
        self.relation_calls = 0
        self.orth_mix_calls = 0

    def verify_orthogonality(self, *, tol: float = 1e-4, raise_on_fail: bool = False) -> dict[str, Any]:
        q_r = self.legacy_frontend.raw_proj.orthogonal_weight()
        q_s = self.legacy_frontend.spec_proj.orthogonal_weight()
        q_m = self.legacy_frontend.meta_proj.orthogonal_weight()
        u = self.orth_proj.orthogonal_u()
        return verify_subspace_orthogonality(
            q_r,
            q_s,
            q_m,
            u,
            tol=tol,
            orth_mode=self.orth_mode,
            raise_on_fail=raise_on_fail,
        )

    def _compute_lane_summaries(
        self,
        iq_pages: torch.Tensor,
        *,
        valid_samples: torch.Tensor,
        metadata_pages: Sequence[Sequence[AcquisitionMetadata]],
        sample_valid_mask: torch.Tensor | None = None,
    ) -> torch.Tensor:
        bsz, num_pages, _ = iq_pages.shape
        n_spec = num_pages * NUM_SPEC_TOKENS
        dev = iq_pages.device

        if self.lane_mode == "relational":
            self.relation_calls += 1
            return self.relational_encoder(
                iq_pages,
                valid_samples=valid_samples,
                metadata_pages=metadata_pages,
                sample_valid_mask=sample_valid_mask,
            )

        if self.lane_mode == "constant":
            base = self.const_nuisance.to(device=dev, dtype=torch.float32)  # (24, d_rel)
            per_page = base.unsqueeze(0).unsqueeze(0).expand(bsz, num_pages, NUM_SPEC_TOKENS, self.d_rel)
            return per_page.reshape(bsz, n_spec, self.d_rel)

        if self.lane_mode == "random":
            # Preregistered explicit seed only (never derived from waveform, label, or filename)
            gen = torch.Generator(device="cpu").manual_seed(self.nuisance_seed)
            raw = torch.randn((bsz, n_spec, self.d_rel), generator=gen, dtype=torch.float32)
            unit = raw / raw.norm(dim=-1, keepdim=True).clamp(min=1e-12)
            return unit.to(device=dev)

        if self.lane_mode == "shuffled_mismatch":
            if bsz < 2:
                raise ValueError(f"shuffled_mismatch nuisance lane requires batch_size >= 2, got {bsz}")
            self.relation_calls += 1
            h_real = self.relational_encoder(
                iq_pages,
                valid_samples=valid_samples,
                metadata_pages=metadata_pages,
                sample_valid_mask=sample_valid_mask,
            )
            perm = torch.tensor([(b + 1) % bsz for b in range(bsz)], device=dev, dtype=torch.long)
            return h_real.index_select(0, perm)

        raise ValueError(f"Unknown lane_mode={self.lane_mode!r}")

    def forward_with_summaries(
        self,
        iq: np.ndarray | torch.Tensor,
        metadata: Sequence[AcquisitionMetadata] | AcquisitionMetadata | None = None,
        *,
        sample_valid_mask: torch.Tensor | None = None,
        out_dtype: torch.dtype | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor | None, tuple[torch.Tensor, torch.Tensor, torch.Tensor] | None]:
        """Forward single-page batch returning ``(tokens, h_or_none, feats_tuple_or_none)``."""
        if self.rho < 0.0 or self.rho >= 1.0:
            raise ValueError(f"rho must lie in [0.0, 1.0), got {self.rho}")

        # Strict early cutoff BEFORE relational encoder or orthogonal mix
        if self.ablation_mode in ("power_only", "raw_only", "meta_only") or self.rho == 0.0:
            out = self.legacy_frontend(iq, metadata, out_dtype=out_dtype)
            return out, None, None

        dev = self.legacy_frontend.raw_proj.log_beta.device
        iq_t = _as_complex_page_tensor(iq, device=dev)
        bsz = iq_t.shape[0]
        if metadata is None:
            meta_list = [AcquisitionMetadata() for _ in range(bsz)]
        elif isinstance(metadata, AcquisitionMetadata):
            meta_list = [metadata for _ in range(bsz)]
        else:
            meta_list = list(metadata)
            if len(meta_list) != bsz:
                raise ValueError(f"metadata len {len(meta_list)} != batch size {bsz}")

        raw_feats, spec_feats, meta_feats = self.legacy_frontend.encode_features(iq_t, meta_list)
        raw_emb = self.legacy_frontend.raw_proj(raw_feats)
        meta_emb = self.legacy_frontend.meta_proj(meta_feats)

        valid_samples = torch.tensor(
            [max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in meta_list],
            device=dev,
            dtype=torch.long,
        )
        h = self._compute_lane_summaries(
            iq_t.unsqueeze(1),
            valid_samples=valid_samples.unsqueeze(1),
            metadata_pages=[[m] for m in meta_list],
            sample_valid_mask=sample_valid_mask.unsqueeze(1) if sample_valid_mask is not None else None,
        )  # (B, 24, d_rel)

        self.orth_mix_calls += 1
        a = math.sqrt(1.0 - float(self.rho) ** 2)
        q_s = self.legacy_frontend.spec_proj.orthogonal_weight()
        u = self.orth_proj.orthogonal_u()
        beta_s = self.legacy_frontend.spec_proj.beta
        spec_base = F.linear(spec_feats.to(dtype=torch.float32), q_s)
        rel_orth = F.linear(h.to(dtype=torch.float32), u)
        spec_emb = beta_s * (a * spec_base + float(self.rho) * rel_orth)

        out = torch.cat([raw_emb, spec_emb, meta_emb], dim=1)
        assert out.shape == (bsz, TOTAL_PAGE_TOKENS, self.hidden_size)
        if out_dtype is not None:
            out = out.to(dtype=out_dtype)
        return out, h, (raw_feats, spec_feats, meta_feats)

    def forward(
        self,
        iq: np.ndarray | torch.Tensor,
        metadata: Sequence[AcquisitionMetadata] | AcquisitionMetadata | None = None,
        *,
        sample_valid_mask: torch.Tensor | None = None,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        out, _, _ = self.forward_with_summaries(
            iq,
            metadata,
            sample_valid_mask=sample_valid_mask,
            out_dtype=out_dtype,
        )
        return out

    def forward_pages_with_summaries(
        self,
        iq_pages: np.ndarray | torch.Tensor,
        metadata_pages: Sequence[AcquisitionMetadata] | Sequence[Sequence[AcquisitionMetadata]] | None = None,
        *,
        page_valid_mask: torch.Tensor | None = None,
        context_budget_tokens: int | None = None,
        prompt_tokens: int = 0,
        reserved_answer_tokens: int = 0,
        sample_valid_mask: torch.Tensor | None = None,
        out_dtype: torch.dtype | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor | None, tuple[torch.Tensor, torch.Tensor, torch.Tensor] | None]:
        """Forward overlapping multi-page batch returning ``(tokens, h_or_none, feats_tuple_or_none)``."""
        if self.rho < 0.0 or self.rho >= 1.0:
            raise ValueError(f"rho must lie in [0.0, 1.0), got {self.rho}")

        if self.ablation_mode in ("power_only", "raw_only", "meta_only") or self.rho == 0.0:
            out = self.legacy_frontend.forward_pages(
                iq_pages,
                metadata_pages,
                page_valid_mask=page_valid_mask,
                context_budget_tokens=context_budget_tokens,
                prompt_tokens=prompt_tokens,
                reserved_answer_tokens=reserved_answer_tokens,
                out_dtype=out_dtype,
            )
            return out, None, None

        dev = self.legacy_frontend.raw_proj.log_beta.device
        iq_t = self.legacy_frontend._as_complex_multipage_tensor(iq_pages, device=dev)
        bsz, num_pages, _ = iq_t.shape

        from .iq_frontend import MAX_PAGES_4K_CONTEXT, max_pages_for_budget

        page_cap = (
            max_pages_for_budget(
                int(context_budget_tokens),
                prompt_tokens=int(prompt_tokens),
                reserved_answer_tokens=int(reserved_answer_tokens),
            )
            if context_budget_tokens is not None
            else MAX_PAGES_4K_CONTEXT
        )
        if num_pages > page_cap:
            raise ValueError(f"num_pages={num_pages} exceeds allowed page cap {page_cap}")

        meta_grid = _normalize_multipage_metadata(metadata_pages, batch_size=bsz, num_pages=num_pages)

        if page_valid_mask is not None:
            pvm = torch.as_tensor(page_valid_mask, dtype=torch.bool, device=dev)
            if pvm.ndim == 1 and bsz == 1 and pvm.shape[0] == num_pages:
                pvm = pvm.unsqueeze(0)
            if pvm.shape != (bsz, num_pages):
                raise ValueError(f"page_valid_mask shape {tuple(pvm.shape)} != ({bsz}, {num_pages})")
        else:
            pvm = torch.ones((bsz, num_pages), dtype=torch.bool, device=dev)

        flat_meta: list[AcquisitionMetadata] = []
        valid_page_flags = torch.zeros((bsz, num_pages), dtype=torch.bool, device=dev)
        eff_meta_grid: list[list[AcquisitionMetadata]] = [[] for _ in range(bsz)]
        valid_samples_grid = torch.zeros((bsz, num_pages), dtype=torch.long, device=dev)

        for b_idx in range(bsz):
            for p_idx in range(num_pages):
                m = meta_grid[b_idx][p_idx]
                is_valid = bool(pvm[b_idx, p_idx].item()) and (int(m.valid_samples) > 0)
                valid_page_flags[b_idx, p_idx] = is_valid
                if not is_valid and int(m.valid_samples) != 0:
                    m = AcquisitionMetadata(
                        sample_rate_hz=m.sample_rate_hz,
                        center_freq_hz=m.center_freq_hz,
                        valid_samples=0,
                        page_index=m.page_index,
                        total_pages=m.total_pages,
                        start_sample_offset=m.start_sample_offset,
                        overlap_samples=m.overlap_samples,
                        is_calibrated=m.is_calibrated,
                        cal_scale_dbm_offset=m.cal_scale_dbm_offset,
                        adc_fullscale=m.adc_fullscale,
                        iq_convention=m.iq_convention,
                        has_gap=m.has_gap,
                        is_last_page=m.is_last_page,
                        clip_fraction=m.clip_fraction,
                    )
                flat_meta.append(m)
                eff_meta_grid[b_idx].append(m)
                valid_samples_grid[b_idx, p_idx] = max(0, min(PAGE_SAMPLES, int(m.valid_samples)))

        flat_iq = iq_t.reshape(bsz * num_pages, PAGE_SAMPLES)
        raw_feats, spec_feats, meta_feats = self.legacy_frontend.encode_features(flat_iq, flat_meta)
        raw_emb = self.legacy_frontend.raw_proj(raw_feats).reshape(bsz, num_pages, NUM_RAW_TOKENS, self.hidden_size)
        meta_emb = self.legacy_frontend.meta_proj(meta_feats).reshape(bsz, num_pages, NUM_META_TOKENS, self.hidden_size)

        h = self._compute_lane_summaries(
            iq_t,
            valid_samples=valid_samples_grid,
            metadata_pages=eff_meta_grid,
            sample_valid_mask=sample_valid_mask,
        )  # (B, 24*P, d_rel)
        h_pages = h.reshape(bsz, num_pages, NUM_SPEC_TOKENS, self.d_rel)

        self.orth_mix_calls += 1
        a = math.sqrt(1.0 - float(self.rho) ** 2)
        q_s = self.legacy_frontend.spec_proj.orthogonal_weight()
        u = self.orth_proj.orthogonal_u()
        beta_s = self.legacy_frontend.spec_proj.beta
        spec_base = F.linear(spec_feats.to(dtype=torch.float32), q_s).reshape(
            bsz, num_pages, NUM_SPEC_TOKENS, self.hidden_size
        )
        rel_orth = F.linear(h_pages.to(dtype=torch.float32), u)
        spec_emb = beta_s * (a * spec_base + float(self.rho) * rel_orth)

        embs = torch.cat([raw_emb, spec_emb, meta_emb], dim=2)  # (B, P, 92, D)
        if not bool(valid_page_flags.all().item()):
            embs = embs * valid_page_flags.to(dtype=embs.dtype).unsqueeze(-1).unsqueeze(-1)
        out = embs.reshape(bsz, num_pages * TOTAL_PAGE_TOKENS, self.hidden_size)
        if out_dtype is not None:
            out = out.to(dtype=out_dtype)
        return out, h, (
            raw_feats.reshape(bsz, num_pages, NUM_RAW_TOKENS, RAW_TOKEN_IN_DIM),
            spec_feats.reshape(bsz, num_pages, NUM_SPEC_TOKENS, SPEC_TOKEN_IN_DIM),
            meta_feats.reshape(bsz, num_pages, NUM_META_TOKENS, 64),
        )

    def forward_pages(
        self,
        iq_pages: np.ndarray | torch.Tensor,
        metadata_pages: Sequence[AcquisitionMetadata] | Sequence[Sequence[AcquisitionMetadata]] | None = None,
        *,
        page_valid_mask: torch.Tensor | None = None,
        context_budget_tokens: int | None = None,
        prompt_tokens: int = 0,
        reserved_answer_tokens: int = 0,
        sample_valid_mask: torch.Tensor | None = None,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        out, _, _ = self.forward_pages_with_summaries(
            iq_pages,
            metadata_pages,
            page_valid_mask=page_valid_mask,
            context_budget_tokens=context_budget_tokens,
            prompt_tokens=prompt_tokens,
            reserved_answer_tokens=reserved_answer_tokens,
            sample_valid_mask=sample_valid_mask,
            out_dtype=out_dtype,
        )
        return out

    @torch.no_grad()
    def reconstruct_raw_from_embeddings(self, page_embeddings: torch.Tensor) -> torch.Tensor:
        return self.legacy_frontend.reconstruct_raw_from_embeddings(page_embeddings)

    @torch.no_grad()
    def reconstruct_pages_from_embeddings(self, multipage_embeddings: torch.Tensor) -> torch.Tensor:
        return self.legacy_frontend.reconstruct_pages_from_embeddings(multipage_embeddings)


def load_phase2_from_stage14b_checkpoint(
    ckpt_path: Path | str | None = None,
    *,
    expected_sha256: str | None = STAGE14B_FULL_SHA256,
    rho: float = DEFAULT_RHO,
    d_rel: int = DEFAULT_D_REL,
    orth_mode: OrthMode = "joint",
    lane_mode: LaneMode = "relational",
    encoder_mode: EncoderMode = "global_4layer",
    ablation_mode_override: str | None = None,
    device: torch.device | str = "cpu",
) -> tuple[Phase2ProtectedRelationalFrontend, dict[str, Any]]:
    """Load Stage 14B frozen ``ReversibleIQFrontend`` checkpoint and wrap with Phase 2 relational frontend."""
    if ckpt_path is None or not str(ckpt_path).strip():
        resolved = default_external_cache_dir() / "checkpoints" / "stage14b" / "stage14b_full_final.pt"
    else:
        resolved = Path(ckpt_path)
    if not resolved.is_file():
        raise FileNotFoundError(f"Stage 14B checkpoint not found: {resolved.name}")

    h = hashlib.sha256()
    with resolved.open("rb") as rf:
        while True:
            chunk = rf.read(8 * 1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    act_sha = h.hexdigest()
    if expected_sha256 and act_sha != str(expected_sha256).strip():
        raise RuntimeError(f"Checkpoint SHA-256 mismatch: {act_sha} != {expected_sha256}")

    payload = torch.load(resolved, map_location="cpu", weights_only=True)
    if not isinstance(payload, Mapping) or "frontend_state_dict" not in payload:
        raise RuntimeError("Checkpoint missing 'frontend_state_dict'")

    sd = payload["frontend_state_dict"]
    raw_w = sd.get("raw_proj.raw_weight")
    inferred_hidden = int(raw_w.shape[0]) if isinstance(raw_w, torch.Tensor) else int(payload.get("hidden_size", 2560))
    hidden_size = int(payload.get("hidden_size", inferred_hidden))
    beta_init = float(payload.get("beta_init", 1.0))
    ablation_mode = str(ablation_mode_override or payload.get("ablation_mode", "full"))

    legacy = ReversibleIQFrontend(
        hidden_size=hidden_size,
        beta_init=beta_init,
        learn_beta=True,
        ablation_mode=ablation_mode,  # type: ignore[arg-type]
        seed=14001,
    )
    legacy.load_state_dict(sd, strict=True)
    legacy.to(device=device)
    legacy.eval()

    rel_enc = ComplexRelationalEncoder(d_rel=d_rel, encoder_mode=encoder_mode).to(device=device)
    phase2 = Phase2ProtectedRelationalFrontend(
        legacy,
        relational_encoder=rel_enc,
        rho=rho,
        d_rel=d_rel,
        orth_mode=orth_mode,
        lane_mode=lane_mode,
        freeze_legacy_raw_meta=True,
        freeze_legacy_spec=True,
    ).to(device=device)

    orth_report = phase2.verify_orthogonality(tol=1e-4, raise_on_fail=True)
    info = {
        "schema": str(payload.get("schema", "")),
        "checkpoint_name": resolved.name,
        "sha256": act_sha,
        "hidden_size": hidden_size,
        "beta_init": beta_init,
        "ablation_mode": ablation_mode,
        "orthogonality": orth_report,
    }
    return phase2, info


# ---------------------------------------------------------------------------
# Heisenberg-Weyl Discrete Group Actions & Exact 3-Mask Intersection
# ---------------------------------------------------------------------------


def shift_bool_mask(mask: torch.Tensor, d: int) -> torch.Tensor:
    """Shift boolean mask along last axis: shifted[..., n] = mask[..., n - d] if in [0, N), else False."""
    m = mask.to(dtype=torch.bool)
    n_len = int(m.shape[-1])
    out = torch.zeros_like(m, dtype=torch.bool)
    if n_len == 0 or abs(int(d)) >= n_len:
        return out
    shift = int(d)
    if shift == 0:
        return m.clone()
    if shift > 0:
        out[..., shift:] = m[..., : n_len - shift]
    else:
        k = -shift
        out[..., : n_len - k] = m[..., k:]
    return out


def heisenberg_weyl_apply(
    x: torch.Tensor,
    phi: float,
    nu: float,
    d: int,
    *,
    src_mask: torch.Tensor | None = None,
    out_mask: torch.Tensor | None = None,
) -> torch.Tensor:
    """Apply finite-window discrete Heisenberg-Weyl operator G(phi, nu, d) x[n] = exp(i(phi + 2pi nu n)) x[n-d]."""
    if not x.is_complex():
        raise TypeError(f"Expected complex tensor, got {x.dtype}")
    n_len = int(x.shape[-1])
    x_work = x
    if src_mask is not None:
        x_work = torch.where(src_mask.to(dtype=torch.bool, device=x.device), x_work, torch.zeros_like(x_work))

    shifted = torch.zeros_like(x_work)
    shift = int(d)
    if n_len > 0 and abs(shift) < n_len:
        if shift == 0:
            shifted = x_work.clone()
        elif shift > 0:
            shifted[..., shift:] = x_work[..., : n_len - shift]
        else:
            k = -shift
            shifted[..., : n_len - k] = x_work[..., k:]

    n_idx = torch.arange(n_len, device=x.device, dtype=torch.float64)
    theta = float(phi) + 2.0 * math.pi * float(nu) * n_idx
    mod = torch.complex(torch.cos(theta), torch.sin(theta))
    out = (shifted.to(dtype=torch.complex128) * mod).to(dtype=x.dtype)
    if out_mask is not None:
        out = torch.where(out_mask.to(dtype=torch.bool, device=x.device), out, torch.zeros_like(out))
    return out


def heisenberg_weyl_compose(
    phi1: float,
    nu1: float,
    d1: int,
    phi2: float,
    nu2: float,
    d2: int,
) -> tuple[float, float, int]:
    """Exact group composition g1 o g2 (g2 acts first): phi12 = phi1 + phi2 - 2*pi*nu2*d1."""
    d1_i = int(d1)
    d2_i = int(d2)
    phi12 = float(phi1) + float(phi2) - 2.0 * math.pi * float(nu2) * float(d1_i)
    nu12 = float(nu1) + float(nu2)
    d12 = d1_i + d2_i
    return phi12, nu12, d12


def heisenberg_weyl_3mask_intersection(
    m_src: torch.Tensor,
    m_mid: torch.Tensor,
    m_out: torch.Tensor,
    d1: int,
    d2: int,
) -> torch.Tensor:
    """Exact 3-mask intersection V(n) = M_out(n) & M_mid(n - d1) & M_src(n - d1 - d2)."""
    mo = m_out.to(dtype=torch.bool)
    mm_shift = shift_bool_mask(m_mid, int(d1))
    ms_shift = shift_bool_mask(m_src, int(d1) + int(d2))
    return mo & mm_shift & ms_shift


def heisenberg_weyl_consistency_loss(
    x_composed: torch.Tensor,
    x_direct: torch.Tensor,
    common_mask: torch.Tensor,
) -> dict[str, Any]:
    """Compute exact masked L2 consistency loss with explicit empty-support reporting."""
    mask = common_mask.to(dtype=torch.bool, device=x_composed.device)
    valid_count = int(mask.sum().item())
    if valid_count == 0:
        return {
            "loss": torch.zeros((), dtype=torch.float64, device=x_composed.device),
            "valid_count": 0,
            "empty_support": True,
            "max_abs_err": 0.0,
        }
    diff = x_composed - x_direct
    sq_err = diff.real * diff.real + diff.imag * diff.imag
    masked_sq = torch.where(mask, sq_err, torch.zeros_like(sq_err))
    loss = masked_sq.sum() / float(valid_count)
    abs_err = torch.sqrt(torch.where(mask, sq_err, torch.zeros_like(sq_err)))
    max_err = float(abs_err.max().item())
    return {
        "loss": loss,
        "valid_count": valid_count,
        "empty_support": False,
        "max_abs_err": max_err,
    }


def crop_views_to_common_support(
    view_a: torch.Tensor,
    mask_a: torch.Tensor,
    view_b: torch.Tensor,
    mask_b: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, bool]:
    """Crop two views strictly to their matched common physical support BEFORE forward pass."""
    common = mask_a.to(dtype=torch.bool, device=view_a.device) & mask_b.to(dtype=torch.bool, device=view_b.device)
    va = torch.where(common, view_a, torch.zeros_like(view_a))
    vb = torch.where(common, view_b, torch.zeros_like(view_b))
    empty = not bool(common.any().item())
    return va, vb, common, empty


# ---------------------------------------------------------------------------
# Pre-Norm EM-MAE Parent Masking & Auxiliary Pretrainer
# ---------------------------------------------------------------------------


def apply_pre_norm_parent_mask(
    x_parent: torch.Tensor,
    parent_keep_mask: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Sanitize hidden parent samples strictly BEFORE any RMS, AGC, STFT, slicing, or metadata."""
    keep = parent_keep_mask.to(dtype=torch.bool, device=x_parent.device)
    if keep.shape != x_parent.shape:
        raise ValueError(f"parent_keep_mask shape {tuple(keep.shape)} != x_parent shape {tuple(x_parent.shape)}")
    x_vis = torch.where(keep, x_parent, torch.zeros_like(x_parent)).detach().clone()
    return x_vis, keep.detach().clone()


def slice_masked_parent_pages(
    x_parent: torch.Tensor,
    parent_keep_mask: torch.Tensor,
    *,
    page_samples: int = PAGE_SAMPLES,
    hop_samples: int = MULTIPAGE_HOP_SAMPLES,
    sample_rate_hz: float | None = None,
    center_freq_hz: float | None = None,
    is_calibrated: bool = False,
    cal_scale_dbm_offset: float | None = None,
    adc_fullscale: float | None = None,
    iq_convention: str = "complex64",
) -> dict[str, Any]:
    """Draw mask on parent recording first, sanitize, then slice into overlapping pages.

    Ensures any sample hidden in page p's overlap tail is equally hidden in page p+1's prefix,
    and ensures ALL derived metadata (``clip_fraction``, ``valid_samples``, ``page_rms``) and
    visible pages depend strictly on visible samples only.
    """
    squeeze_b = False
    if x_parent.ndim == 1:
        xp = x_parent.unsqueeze(0)
        km = parent_keep_mask.unsqueeze(0)
        squeeze_b = True
    elif x_parent.ndim == 2:
        xp = x_parent
        km = parent_keep_mask
    else:
        raise ValueError(f"Expected 1D or 2D x_parent, got {tuple(x_parent.shape)}")

    bsz, total_len = xp.shape
    if total_len < 1:
        raise ValueError("Parent recording must have at least 1 sample")
    if hop_samples <= 0 or hop_samples > page_samples:
        raise ValueError(f"Invalid hop_samples={hop_samples} for page_samples={page_samples}")

    # Step 1: Sanitize parent BEFORE slicing or computing any statistics
    x_vis_parent, keep_parent = apply_pre_norm_parent_mask(xp, km)

    # Step 2: Determine deterministic page start offsets from recording length
    starts: list[int] = [0]
    while starts[-1] + page_samples < total_len:
        nxt = starts[-1] + hop_samples
        if nxt >= total_len:
            break
        starts.append(nxt)
    num_pages = len(starts)
    overlap_samples = page_samples - hop_samples
    dev = xp.device

    vis_pages = torch.zeros((bsz, num_pages, page_samples), dtype=torch.complex64, device=dev)
    keep_pages = torch.zeros((bsz, num_pages, page_samples), dtype=torch.bool, device=dev)
    target_pages = torch.zeros((bsz, num_pages, page_samples), dtype=torch.complex64, device=dev)
    target_mask_pages = torch.zeros((bsz, num_pages, page_samples), dtype=torch.bool, device=dev)
    metadata_pages: list[list[AcquisitionMetadata]] = []

    xp_c = xp.to(dtype=torch.complex64)
    x_vis_c = x_vis_parent.to(dtype=torch.complex64)

    for b_idx in range(bsz):
        row_meta: list[AcquisitionMetadata] = []
        for p_idx, s0 in enumerate(starts):
            s1 = min(total_len, s0 + page_samples)
            seg_len = s1 - s0

            vis_pages[b_idx, p_idx, :seg_len] = x_vis_c[b_idx, s0:s1]
            keep_pages[b_idx, p_idx, :seg_len] = keep_parent[b_idx, s0:s1]
            target_pages[b_idx, p_idx, :seg_len] = xp_c[b_idx, s0:s1].detach()
            target_mask_pages[b_idx, p_idx, :seg_len] = ~keep_parent[b_idx, s0:s1]

            # Metadata computed strictly from visible samples in this page (zero hidden dependency)
            if adc_fullscale is not None and float(adc_fullscale) > 0.0:
                vis_seg = vis_pages[b_idx, p_idx, :seg_len]
                k_seg = keep_pages[b_idx, p_idx, :seg_len]
                vis_cnt = max(1, int(k_seg.sum().item()))
                clipped = (torch.abs(vis_seg) >= 0.999 * float(adc_fullscale)) & k_seg
                clip_frac: float | None = float(clipped.sum().item()) / float(vis_cnt)
            else:
                clip_frac = None

            row_meta.append(
                AcquisitionMetadata(
                    sample_rate_hz=sample_rate_hz,
                    center_freq_hz=center_freq_hz,
                    valid_samples=seg_len,
                    page_index=p_idx,
                    total_pages=num_pages,
                    start_sample_offset=s0,
                    overlap_samples=overlap_samples if p_idx > 0 else 0,
                    is_calibrated=is_calibrated,
                    cal_scale_dbm_offset=cal_scale_dbm_offset,
                    adc_fullscale=adc_fullscale,
                    iq_convention=iq_convention,  # type: ignore[arg-type]
                    has_gap=False,
                    is_last_page=(p_idx == num_pages - 1),
                    clip_fraction=clip_frac,
                )
            )
        metadata_pages.append(row_meta)

    if squeeze_b:
        return {
            "x_vis_pages": vis_pages[0],
            "keep_pages": keep_pages[0],
            "metadata_pages": metadata_pages[0],
            "target_pages": target_pages[0],
            "target_mask_pages": target_mask_pages[0],
            "starts": starts,
        }
    return {
        "x_vis_pages": vis_pages,
        "keep_pages": keep_pages,
        "metadata_pages": metadata_pages,
        "target_pages": target_pages,
        "target_mask_pages": target_mask_pages,
        "starts": starts,
    }


class EMMAERelationalPretrainer(nn.Module):
    """Auxiliary EM-MAE pretrainer reading ONLY the 24 learned relational summaries (discarded before LLM)."""

    def __init__(self, frontend: Phase2ProtectedRelationalFrontend, *, decoder_hidden: int = 256) -> None:
        super().__init__()
        self.frontend = frontend
        self.d_rel = int(frontend.d_rel)
        self.decoder_hidden = int(decoder_hidden)

        # Auxiliary decoder reads ONLY the 24 summary vectors h_j (never 64 raw tokens)
        self.summary_proj = nn.Linear(self.d_rel, self.decoder_hidden)
        self.patch_queries = nn.Parameter(torch.randn(1, NUM_RAW_TOKENS, self.decoder_hidden) * 0.02)
        self.cross_attn = nn.MultiheadAttention(self.decoder_hidden, num_heads=4, batch_first=True)
        self.dec_norm = nn.LayerNorm(self.decoder_hidden)
        self.head = nn.Sequential(
            nn.Linear(self.decoder_hidden, self.decoder_hidden),
            nn.GELU(),
            nn.Linear(self.decoder_hidden, 2 * SAMPLES_PER_RAW_TOKEN),
        )

    def decode_from_summaries(self, h: torch.Tensor, *, num_pages: int) -> torch.Tensor:
        """Reconstruct complex waveform pages (B, P, 8192) strictly from (B, 24*P, d_rel) summaries."""
        bsz = h.shape[0]
        h_pages = h.reshape(bsz * num_pages, NUM_SPEC_TOKENS, self.d_rel)
        kv = self.summary_proj(h_pages.to(dtype=torch.float32))
        q = self.patch_queries.expand(bsz * num_pages, -1, -1)
        attn_out, _ = self.cross_attn(q, kv, kv, need_weights=False)
        dec = self.dec_norm(q + attn_out)
        pred_ri = self.head(dec)  # (B*P, 64, 256)
        pred_re = pred_ri[..., :SAMPLES_PER_RAW_TOKEN].reshape(bsz, num_pages, PAGE_SAMPLES)
        pred_im = pred_ri[..., SAMPLES_PER_RAW_TOKEN:].reshape(bsz, num_pages, PAGE_SAMPLES)
        return torch.complex(pred_re, pred_im)

    def forward_mae(
        self,
        x_parent: torch.Tensor,
        parent_keep_mask: torch.Tensor,
        *,
        sample_rate_hz: float | None = None,
        center_freq_hz: float | None = None,
        is_calibrated: bool = False,
        cal_scale_dbm_offset: float | None = None,
        adc_fullscale: float | None = None,
        out_dtype: torch.dtype | None = torch.bfloat16,
    ) -> dict[str, Any]:
        """Execute strict pre-norm EM-MAE forward & masked loss (target is detached, zero leakage)."""
        xp = x_parent.unsqueeze(0) if x_parent.ndim == 1 else x_parent
        km = parent_keep_mask.unsqueeze(0) if parent_keep_mask.ndim == 1 else parent_keep_mask

        sliced = slice_masked_parent_pages(
            xp,
            km,
            sample_rate_hz=sample_rate_hz,
            center_freq_hz=center_freq_hz,
            is_calibrated=is_calibrated,
            cal_scale_dbm_offset=cal_scale_dbm_offset,
            adc_fullscale=adc_fullscale,
        )
        x_vis_pages = sliced["x_vis_pages"]
        keep_pages = sliced["keep_pages"]
        metadata_pages = sliced["metadata_pages"]
        target_pages = sliced["target_pages"]
        target_mask_pages = sliced["target_mask_pages"]
        num_pages = int(x_vis_pages.shape[1])

        tokens, h, feats = self.frontend.forward_pages_with_summaries(
            x_vis_pages,
            metadata_pages,
            sample_valid_mask=keep_pages,
            out_dtype=out_dtype,
        )
        if h is None:
            raise RuntimeError("EMMAERelationalPretrainer requires active relational summaries (rho > 0, full mode)")

        pred_pages = self.decode_from_summaries(h, num_pages=num_pages)

        t_count = int(target_mask_pages.sum().item())
        if t_count == 0:
            loss = torch.zeros((), dtype=torch.float32, device=pred_pages.device)
        else:
            diff = pred_pages - target_pages.detach()
            sq = diff.real * diff.real + diff.imag * diff.imag
            cart_loss = torch.where(target_mask_pages, sq, torch.zeros_like(sq)).sum() / float(t_count)

            # Bounded multi-resolution complex STFT error on target pages
            pred_flat = pred_pages.reshape(-1, PAGE_SAMPLES)
            targ_flat = target_pages.detach().reshape(-1, PAGE_SAMPLES)
            stft_losses: list[torch.Tensor] = []
            for n_fft in (64, 256):
                win = torch.hann_window(n_fft, periodic=True, dtype=torch.float32, device=pred_flat.device)
                zp = torch.stft(pred_flat, n_fft=n_fft, hop_length=n_fft // 4, window=win, center=False, return_complex=True, onesided=False)
                zt = torch.stft(targ_flat, n_fft=n_fft, hop_length=n_fft // 4, window=win, center=False, return_complex=True, onesided=False)
                stft_diff = zp - zt
                s_err = (stft_diff.real.pow(2) + stft_diff.imag.pow(2)).mean()
                denom = (zt.real.pow(2) + zt.imag.pow(2)).mean().detach().clamp(min=1e-6)
                stft_losses.append((s_err / denom).clamp(max=100.0))
            loss = cart_loss + 0.1 * torch.stack(stft_losses).mean()

        assert feats is not None
        raw_feats, spec_feats, meta_feats = feats
        return {
            "loss": loss,
            "target_count": t_count,
            "tokens": tokens,
            "h": h,
            "raw_feats": raw_feats,
            "spec_feats": spec_feats,
            "meta_feats": meta_feats,
            "x_vis_pages": x_vis_pages,
            "keep_pages": keep_pages,
            "metadata_pages": metadata_pages,
            "target_pages": target_pages,
            "target_mask_pages": target_mask_pages,
            "pred_pages": pred_pages,
        }


__all__ = [
    "STAGE14B_FULL_SHA256",
    "DEFAULT_C_COMPLEX",
    "DEFAULT_C_REAL",
    "DEFAULT_D_REL",
    "DEFAULT_NUM_HEADS",
    "DEFAULT_R_LOC",
    "DEFAULT_RHO",
    "BF16_UNIT_ROUNDING_U",
    "ComplexLinearNoBias",
    "ComplexRadialGate",
    "CovariantAttentionBlock",
    "ComplexRelationalEncoder",
    "OrthogonalSubspaceProjector",
    "Phase2ProtectedRelationalFrontend",
    "EMMAERelationalPretrainer",
    "compute_directed_complex_edges",
    "verify_subspace_orthogonality",
    "invert_spectral_features",
    "invert_relational_summaries",
    "bf16_spectral_inversion_bound",
    "load_phase2_from_stage14b_checkpoint",
    "shift_bool_mask",
    "heisenberg_weyl_apply",
    "heisenberg_weyl_compose",
    "heisenberg_weyl_3mask_intersection",
    "heisenberg_weyl_consistency_loss",
    "crop_views_to_common_support",
    "apply_pre_norm_parent_mask",
    "slice_masked_parent_pages",
]
