"""Shared 307D physical coordinates & fixed-seed nested orthogonal lift across host widths."""
from __future__ import annotations

import math
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage14_open_signal.iq_frontend import (
    AcquisitionMetadata,
    META_TOKEN_IN_DIM,
    MIN_ISOMETRIC_HIDDEN_SIZE,
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    RAW_TOKEN_IN_DIM,
    ReversibleIQFrontend,
    SPEC_TOKEN_IN_DIM,
    TOTAL_PAGE_TOKENS,
    invert_raw_block_features,
)

MAX_NESTED_HIDDEN_SIZE: int = 2560
SEED_NESTED_RAW: int = 16101
SEED_NESTED_SPEC: int = 16201
SEED_NESTED_META: int = 16301

BetaScaleMode = Literal["native_embed_rms", "native_embed_mean_l2_norm"]
LiftAblationMode = Literal["full", "raw_only", "power_only", "meta_only"]


def canon_zero_f32(t: torch.Tensor) -> torch.Tensor:
    """Normalize -0.0 -> +0.0 on FP32 contiguous tensor and verify finiteness."""
    x = t.to(dtype=torch.float32).contiguous()
    if not bool(torch.isfinite(x).all().item()):
        raise ValueError("Non-finite tensor encountered")
    return torch.where(x == 0.0, torch.zeros_like(x), x).contiguous()


def qr_positive(mat: torch.Tensor) -> torch.Tensor:
    """Compute reduced Householder QR with positive R-diagonal sign fixing in CPU FP32."""
    m = mat.to(device="cpu", dtype=torch.float32)
    if m.ndim != 2 or m.shape[0] < m.shape[1]:
        raise ValueError(f"Expected 2D tall matrix H >= D, got shape {tuple(m.shape)}")
    q, r = torch.linalg.qr(m, mode="reduced")
    diag_sign = torch.where(torch.diagonal(r) >= 0.0, 1.0, -1.0)
    return (q * diag_sign.unsqueeze(0)).contiguous()


def build_nested_generator_matrix(
    in_dim: int,
    *,
    seed: int,
    max_hidden_size: int = MAX_NESTED_HIDDEN_SIZE,
) -> torch.Tensor:
    """Draw the single shared CPU FP32 Gaussian generator matrix G_max of shape (max_H, in_dim)."""
    if max_hidden_size < in_dim:
        raise ValueError(f"max_hidden_size={max_hidden_size} < in_dim={in_dim}")
    gen = torch.Generator(device="cpu").manual_seed(int(seed))
    return torch.randn((int(max_hidden_size), int(in_dim)), generator=gen, dtype=torch.float32)


def build_nested_orthogonal_matrix(
    hidden_size: int,
    in_dim: int,
    *,
    seed: int,
    max_hidden_size: int = MAX_NESTED_HIDDEN_SIZE,
) -> torch.Tensor:
    """Slice G_H = G_max[:H, :] and return positive-diagonal reduced QR Q_H in R^{H x in_dim}."""
    h = int(hidden_size)
    d = int(in_dim)
    if h < d:
        raise ValueError(f"hidden_size={h} must be >= in_dim={d}")
    if h > max_hidden_size:
        raise ValueError(f"hidden_size={h} exceeds max_hidden_size={max_hidden_size}")
    g_max = build_nested_generator_matrix(d, seed=seed, max_hidden_size=max_hidden_size)
    return qr_positive(g_max[:h, :])


def compute_embed_scale_stats(embed_weight: torch.Tensor) -> dict[str, float]:
    """Measure native token-embedding RMS and mean L2 norm from a host embedding weight matrix."""
    w = embed_weight.detach().to(device="cpu", dtype=torch.float64)
    rms = float(torch.sqrt(w.pow(2).mean()).item())
    mean_l2 = float(w.norm(dim=-1).mean().item())
    return {
        "native_embed_rms": rms,
        "native_embed_mean_l2_norm": mean_l2,
        "hidden_size": int(w.shape[1]),
        "vocab_size": int(w.shape[0]),
    }


def resolve_beta_h(
    embed_weight: torch.Tensor | None = None,
    *,
    beta_scale_mode: BetaScaleMode = "native_embed_rms",
    beta_override: float | None = None,
) -> tuple[float, dict[str, float]]:
    """Resolve frozen scale beta_H from host embedding statistics or explicit override."""
    if beta_scale_mode not in ("native_embed_rms", "native_embed_mean_l2_norm"):
        raise ValueError(f"Unsupported beta_scale_mode={beta_scale_mode!r}")
    if embed_weight is not None:
        stats = compute_embed_scale_stats(embed_weight)
        beta = float(stats[beta_scale_mode]) if beta_override is None else float(beta_override)
    elif beta_override is not None:
        beta = float(beta_override)
        stats = {beta_scale_mode: beta}
    else:
        raise ValueError("Must provide either embed_weight or beta_override")
    if not (math.isfinite(beta) and beta > 0.0):
        raise ValueError(f"beta_H must be finite and > 0, got {beta}")
    return beta, stats


class NestedOrthogonalLift(nn.Module):
    """Frozen nested orthogonal lift from shared 307D/271D/64D coordinates to host width H.

    Guarantees:
      - Exact same 307D/271D/64D coordinate features via ``ReversibleIQFrontend.encode_features``.
      - Deterministic nested generator slice ``G_H = G_max[:H, :]`` with positive-diagonal QR ``Q_H``.
      - Exact column orthonormality ``||Q_H^T Q_H - I||_2 < 1e-5``.
      - Frozen ``learn_beta = False`` with explicit ``beta_scale_mode``.
      - Analytical left-inverse ``raw_hat = (emb / beta_H) @ Q_H`` directly from host-entering tokens.
    """

    def __init__(
        self,
        hidden_size: int,
        *,
        beta_h: float,
        beta_scale_mode: BetaScaleMode = "native_embed_rms",
        raw_seed: int = SEED_NESTED_RAW,
        spec_seed: int = SEED_NESTED_SPEC,
        meta_seed: int = SEED_NESTED_META,
        max_hidden_size: int = MAX_NESTED_HIDDEN_SIZE,
    ) -> None:
        super().__init__()
        h = int(hidden_size)
        if h < MIN_ISOMETRIC_HIDDEN_SIZE:
            raise ValueError(f"hidden_size={h} must be >= {MIN_ISOMETRIC_HIDDEN_SIZE}")
        if beta_scale_mode not in ("native_embed_rms", "native_embed_mean_l2_norm"):
            raise ValueError(f"Unsupported beta_scale_mode={beta_scale_mode!r}")
        if not (math.isfinite(float(beta_h)) and float(beta_h) > 0.0):
            raise ValueError(f"beta_h must be finite positive, got {beta_h}")

        self.hidden_size = h
        self.beta_h = float(beta_h)
        self.beta_scale_mode: BetaScaleMode = beta_scale_mode
        self.learn_beta = False
        self.raw_seed = int(raw_seed)
        self.spec_seed = int(spec_seed)
        self.meta_seed = int(meta_seed)
        self.max_hidden_size = int(max_hidden_size)

        q_raw = build_nested_orthogonal_matrix(h, RAW_TOKEN_IN_DIM, seed=self.raw_seed, max_hidden_size=self.max_hidden_size)
        q_spec = build_nested_orthogonal_matrix(h, SPEC_TOKEN_IN_DIM, seed=self.spec_seed, max_hidden_size=self.max_hidden_size)
        q_meta = build_nested_orthogonal_matrix(h, META_TOKEN_IN_DIM, seed=self.meta_seed, max_hidden_size=self.max_hidden_size)

        self.register_buffer("q_raw", q_raw)
        self.register_buffer("q_spec", q_spec)
        self.register_buffer("q_meta", q_meta)

        # Coordinate-only ReversibleIQFrontend extractors (zero label tuning, frozen)
        self._coord_fe_full = ReversibleIQFrontend(
            hidden_size=MIN_ISOMETRIC_HIDDEN_SIZE,
            beta_init=1.0,
            learn_beta=False,
            ablation_mode="full",
            seed=self.raw_seed,
        ).eval()
        self._coord_fe_pow = ReversibleIQFrontend(
            hidden_size=MIN_ISOMETRIC_HIDDEN_SIZE,
            beta_init=1.0,
            learn_beta=False,
            ablation_mode="power_only",
            seed=self.raw_seed,
        ).eval()
        for p in list(self._coord_fe_full.parameters()) + list(self._coord_fe_pow.parameters()):
            p.requires_grad_(False)

    @classmethod
    def from_embed_weight(
        cls,
        embed_weight: torch.Tensor,
        *,
        beta_scale_mode: BetaScaleMode = "native_embed_rms",
        beta_override: float | None = None,
        raw_seed: int = SEED_NESTED_RAW,
        spec_seed: int = SEED_NESTED_SPEC,
        meta_seed: int = SEED_NESTED_META,
        max_hidden_size: int = MAX_NESTED_HIDDEN_SIZE,
    ) -> NestedOrthogonalLift:
        hidden_size = int(embed_weight.shape[1])
        beta_h, _ = resolve_beta_h(
            embed_weight,
            beta_scale_mode=beta_scale_mode,
            beta_override=beta_override,
        )
        return cls(
            hidden_size=hidden_size,
            beta_h=beta_h,
            beta_scale_mode=beta_scale_mode,
            raw_seed=raw_seed,
            spec_seed=spec_seed,
            meta_seed=meta_seed,
            max_hidden_size=max_hidden_size,
        )

    @torch.no_grad()
    def isometry_error(self) -> dict[str, float]:
        """Compute spectral norm ||Q^T Q - I||_2 in CPU FP32 for raw, spec, and meta lifts."""
        errs: dict[str, float] = {}
        for name, q in (("raw", self.q_raw), ("spec", self.q_spec), ("meta", self.q_meta)):
            qf = q.detach().to(device="cpu", dtype=torch.float32)
            gram = qf.transpose(0, 1) @ qf
            eye = torch.eye(qf.shape[1], dtype=torch.float32)
            errs[name] = float(torch.linalg.matrix_norm(gram - eye, ord=2).item())
        errs["max"] = max(errs.values())
        return errs

    @torch.no_grad()
    def encode_features(
        self,
        iq: np.ndarray | torch.Tensor,
        metadata: Sequence[AcquisitionMetadata] | AcquisitionMetadata | None = None,
        *,
        ablation_mode: LiftAblationMode = "full",
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        """Extract exact unembedded (307D, 271D, 64D) coordinates via ReversibleIQFrontend.encode_features."""
        if ablation_mode not in ("full", "raw_only", "power_only", "meta_only"):
            raise ValueError(f"Unsupported ablation_mode={ablation_mode!r}")
        fe = self._coord_fe_pow if ablation_mode == "power_only" else self._coord_fe_full
        raw_feats, spec_feats, meta_feats = fe.encode_features(iq, metadata)
        return canon_zero_f32(raw_feats), canon_zero_f32(spec_feats), canon_zero_f32(meta_feats)

    @torch.no_grad()
    def lift_features(
        self,
        raw_feats: torch.Tensor,
        spec_feats: torch.Tensor,
        meta_feats: torch.Tensor,
        *,
        ablation_mode: LiftAblationMode = "full",
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        """Lift (307D, 271D, 64D) coordinates via frozen Q_H and beta_H into [B, 92, H]."""
        if ablation_mode not in ("full", "raw_only", "power_only", "meta_only"):
            raise ValueError(f"Unsupported ablation_mode={ablation_mode!r}")
        dev = self.q_raw.device
        raw_emb = F.linear(raw_feats.to(device=dev, dtype=torch.float32), self.q_raw.to(dtype=torch.float32)) * self.beta_h
        spec_emb = F.linear(spec_feats.to(device=dev, dtype=torch.float32), self.q_spec.to(dtype=torch.float32)) * self.beta_h
        meta_emb = F.linear(meta_feats.to(device=dev, dtype=torch.float32), self.q_meta.to(dtype=torch.float32)) * self.beta_h

        if ablation_mode == "raw_only":
            spec_emb = torch.zeros_like(spec_emb)
        elif ablation_mode == "power_only":
            raw_emb = torch.zeros_like(raw_emb)
        elif ablation_mode == "meta_only":
            raw_emb = torch.zeros_like(raw_emb)
            spec_emb = torch.zeros_like(spec_emb)

        out = canon_zero_f32(torch.cat([raw_emb, spec_emb, meta_emb], dim=1))
        assert out.shape[1:] == (TOTAL_PAGE_TOKENS, self.hidden_size)
        if out_dtype is not None and out_dtype != torch.float32:
            out = out.to(dtype=out_dtype)
        return out

    @torch.no_grad()
    def forward(
        self,
        iq: np.ndarray | torch.Tensor,
        metadata: Sequence[AcquisitionMetadata] | AcquisitionMetadata | None = None,
        *,
        ablation_mode: LiftAblationMode = "full",
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        """Encode I/Q page(s) into [B, 92, H] host-entering embeddings."""
        raw_feats, spec_feats, meta_feats = self.encode_features(iq, metadata, ablation_mode=ablation_mode)
        return self.lift_features(
            raw_feats,
            spec_feats,
            meta_feats,
            ablation_mode=ablation_mode,
            out_dtype=out_dtype,
        )

    @torch.no_grad()
    def reconstruct_raw_from_embeddings(self, page_embeddings: torch.Tensor) -> torch.Tensor:
        """Analytical left-inverse raw_hat = (emb / beta_H) @ Q_H -> complex64 [..., 8192]."""
        if page_embeddings.ndim < 2 or page_embeddings.shape[-1] != self.hidden_size:
            raise ValueError(
                f"Expected shape (..., {TOTAL_PAGE_TOKENS}|{NUM_RAW_TOKENS}, {self.hidden_size}), "
                f"got {tuple(page_embeddings.shape)}"
            )
        n_tok = int(page_embeddings.shape[-2])
        if n_tok not in (TOTAL_PAGE_TOKENS, NUM_RAW_TOKENS):
            raise ValueError(f"Expected {TOTAL_PAGE_TOKENS} or {NUM_RAW_TOKENS} tokens, got {n_tok}")
        raw_emb = page_embeddings[..., :NUM_RAW_TOKENS, :].to(device=self.q_raw.device, dtype=torch.float32)
        raw_feats_hat = torch.matmul(raw_emb / self.beta_h, self.q_raw.to(dtype=torch.float32))
        return invert_raw_block_features(raw_feats_hat)

    def metadata_summary(self) -> dict[str, Any]:
        return {
            "hidden_size": self.hidden_size,
            "beta_h": self.beta_h,
            "beta_scale_mode": self.beta_scale_mode,
            "learn_beta": self.learn_beta,
            "lift_seeds": {
                "raw": self.raw_seed,
                "spec": self.spec_seed,
                "meta": self.meta_seed,
            },
            "tokens": {
                "raw": NUM_RAW_TOKENS,
                "spec": NUM_SPEC_TOKENS,
                "meta": NUM_META_TOKENS,
                "total": TOTAL_PAGE_TOKENS,
            },
            "isometry_error": self.isometry_error(),
        }
