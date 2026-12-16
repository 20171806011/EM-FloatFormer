"""Strict raw-only 68-token physical frontend for Stage 3B (zero STFT cross-page leakage).

Architectural guarantees:
1. Canonical 68-token layout:
   - 64 independent 128-sample raw complex I/Q block tokens via
     `research/stage14_open_signal/iq_frontend.py::build_raw_block_features` ([B, 64, 307]).
   - 4 strictly constant/data-free 64D metadata tokens (`page_rms=0.0`, `valid_samples=8192`).
   - Zero STFT tokens, zero prompt visibility, zero data-dependent prefix, zero cross-block mixing.
2. Fixed-seed nested orthogonal lift:
   - `Q_raw` (H x 307) built from a shared CPU FP32 Gaussian generator `G_max (2560, 307)` with `seed=16101`.
   - `Q_meta` (H x 64) built from a shared CPU FP32 Gaussian generator `G_meta_max (2560, 64)` with `seed=16301`.
   - `power_only` mode cleanly zeroes the 64 raw embeddings (exact +0.0) so equal-power twins
     produce byte-identical outputs.
3. Non-support perturbation invariance audit (`audit_non_support_invariance`) and separate
   non-blocking STFT support-union documentation helper (`stft_support_union_report`).
"""
from __future__ import annotations

import math
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn

from research.stage14_open_signal.iq_frontend import (
    AcquisitionMetadata,
    META_TOKEN_IN_DIM,
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    PAGE_SAMPLES,
    RAW_TOKEN_IN_DIM,
    SAMPLES_PER_RAW_TOKEN,
    SPEC_TIME_REGIONS,
    STFT_SCALES,
    _as_complex_page_tensor,
    build_metadata_features,
    build_raw_block_features,
    invert_raw_block_features,
)

RAW_ONLY_TOTAL_TOKENS: int = NUM_RAW_TOKENS + NUM_META_TOKENS  # 68
MAX_NESTED_HIDDEN_SIZE: int = 2560
RAW_SEED: int = 16101
META_SEED: int = 16301

RawOnlyAblationMode = Literal["raw_only", "power_only"]


def canon_zero_f32(t: torch.Tensor) -> torch.Tensor:
    """Normalize -0.0 -> +0.0 on FP32 contiguous tensor while preserving identity autograd."""
    x = t.to(dtype=torch.float32).contiguous()
    if not bool(torch.isfinite(x.detach()).all().item()):
        raise ValueError("Non-finite FP32 tensor encountered")
    # IEEE-754: (-0.0) + (+0.0) == +0.0 bit-identically with unit derivative everywhere (incl. x == 0.0)
    return (x + 0.0).contiguous()


def qr_positive(mat: torch.Tensor) -> torch.Tensor:
    """Reduced Householder QR with positive R-diagonal sign fixing in CPU FP32."""
    q, r = torch.linalg.qr(mat.to(dtype=torch.float32), mode="reduced")
    diag_sign = torch.where(torch.diagonal(r) >= 0.0, 1.0, -1.0)
    return (q * diag_sign.unsqueeze(0)).contiguous()


def build_nested_orthogonal_matrix(
    in_dim: int,
    hidden_size: int,
    *,
    seed: int,
    max_hidden_size: int = MAX_NESTED_HIDDEN_SIZE,
) -> torch.Tensor:
    """Construct nested isometric matrix Q_H in R^{H x in_dim} from shared G_max[:H, :]."""
    if hidden_size < in_dim:
        raise ValueError(f"hidden_size ({hidden_size}) must be >= in_dim ({in_dim})")
    if hidden_size > max_hidden_size:
        raise ValueError(
            f"hidden_size ({hidden_size}) exceeds max_hidden_size ({max_hidden_size})"
        )
    gen = torch.Generator(device="cpu").manual_seed(int(seed))
    g_max = torch.randn((int(max_hidden_size), int(in_dim)), generator=gen, dtype=torch.float32)
    return qr_positive(g_max[: int(hidden_size), :])


def build_constant_meta_features(
    batch_size: int = 1,
    device: torch.device | str = "cpu",
) -> torch.Tensor:
    """Build strictly constant, data-free [B, 4, 64] metadata tokens (page_rms=0.0, valid_samples=8192)."""
    if batch_size < 1:
        raise ValueError(f"batch_size must be >= 1, got {batch_size}")
    const_meta = AcquisitionMetadata(
        sample_rate_hz=None,
        center_freq_hz=None,
        valid_samples=PAGE_SAMPLES,
        page_index=0,
        total_pages=1,
        start_sample_offset=0,
        overlap_samples=0,
        is_calibrated=False,
        cal_scale_dbm_offset=None,
        adc_fullscale=None,
        iq_convention="unknown",
        has_gap=False,
        is_last_page=True,
        clip_fraction=None,
    )
    zero_rms = torch.zeros((1,), dtype=torch.float32, device="cpu")
    single = build_metadata_features([const_meta], zero_rms, device="cpu")
    single = canon_zero_f32(single).to(device=device)
    if batch_size == 1:
        return single
    return single.expand(batch_size, -1, -1).contiguous()


class StrictRawOnlyFrontend(nn.Module):
    """Canonical 68-token strict raw-only complex I/Q frontend (64 raw blocks + 4 constant meta)."""

    def __init__(
        self,
        hidden_size: int = 2560,
        *,
        beta_H: float = 1.0,
        raw_seed: int = RAW_SEED,
        meta_seed: int = META_SEED,
        ablation_mode: RawOnlyAblationMode = "raw_only",
    ) -> None:
        super().__init__()
        if hidden_size < RAW_TOKEN_IN_DIM:
            raise ValueError(
                f"hidden_size ({hidden_size}) must be >= RAW_TOKEN_IN_DIM ({RAW_TOKEN_IN_DIM})"
            )
        if ablation_mode not in ("raw_only", "power_only"):
            raise ValueError(f"Unknown ablation_mode={ablation_mode!r}")
        if beta_H <= 0.0:
            raise ValueError(f"beta_H must be positive, got {beta_H}")

        self.hidden_size = int(hidden_size)
        self.beta_H = float(beta_H)
        self.raw_seed = int(raw_seed)
        self.meta_seed = int(meta_seed)
        self.ablation_mode: RawOnlyAblationMode = ablation_mode

        q_raw = build_nested_orthogonal_matrix(RAW_TOKEN_IN_DIM, self.hidden_size, seed=self.raw_seed)
        q_meta = build_nested_orthogonal_matrix(META_TOKEN_IN_DIM, self.hidden_size, seed=self.meta_seed)
        const_meta = build_constant_meta_features(batch_size=1, device="cpu")

        self.register_buffer("Q_raw", q_raw, persistent=True)
        self.register_buffer("Q_meta", q_meta, persistent=True)
        self.register_buffer("const_meta_feats", const_meta, persistent=True)

    @torch.no_grad()
    def isometry_errors(self) -> dict[str, float]:
        q_r = self.Q_raw.to(dtype=torch.float32)
        q_m = self.Q_meta.to(dtype=torch.float32)
        err_r = float(
            torch.linalg.matrix_norm(
                q_r.transpose(0, 1) @ q_r - torch.eye(RAW_TOKEN_IN_DIM, dtype=torch.float32, device=q_r.device),
                ord=2,
            ).item()
        )
        err_m = float(
            torch.linalg.matrix_norm(
                q_m.transpose(0, 1) @ q_m - torch.eye(META_TOKEN_IN_DIM, dtype=torch.float32, device=q_m.device),
                ord=2,
            ).item()
        )
        return {"raw": err_r, "meta": err_m, "max": max(err_r, err_m)}

    def encode_features(self, iq: np.ndarray | torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        """Extract strictly block-local [B, 64, 307] raw features and constant [B, 4, 64] meta."""
        dev = self.Q_raw.device
        iq_t = _as_complex_page_tensor(iq, device=dev)
        bsz = iq_t.shape[0]
        valid_samples = torch.full((bsz,), PAGE_SAMPLES, dtype=torch.long, device=dev)
        raw_feats, _ = build_raw_block_features(iq_t, valid_samples)
        raw_feats = canon_zero_f32(raw_feats)
        meta_feats = self.const_meta_feats.expand(bsz, -1, -1).contiguous()
        return raw_feats, meta_feats

    def lift_features(
        self,
        raw_feats: torch.Tensor,
        meta_feats: torch.Tensor,
        *,
        bridge: nn.Module | None = None,
        soft_tokens: nn.Module | None = None,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        """Apply optional FP32 bridge on raw_feats, lift via frozen Q_raw/Q_meta, and attach optional soft tokens."""
        z_raw = raw_feats.to(dtype=torch.float32)
        if bridge is not None:
            z_raw = bridge(z_raw).to(dtype=torch.float32)

        q_raw = self.Q_raw.to(dtype=torch.float32, device=z_raw.device)
        q_meta = self.Q_meta.to(dtype=torch.float32, device=meta_feats.device)

        raw_emb = self.beta_H * torch.matmul(z_raw, q_raw.transpose(0, 1))
        if self.ablation_mode == "power_only":
            raw_emb = raw_emb * 0.0

        meta_emb = self.beta_H * torch.matmul(meta_feats.to(dtype=torch.float32), q_meta.transpose(0, 1))
        parts = [raw_emb, meta_emb]
        if soft_tokens is not None:
            soft_emb = soft_tokens.lift_to_host(
                q_raw,
                beta_H=self.beta_H,
                batch_size=z_raw.shape[0],
                host_dtype=torch.float32,
            )
            parts.append(soft_emb)

        out = canon_zero_f32(torch.cat(parts, dim=1))
        if out_dtype is not None and out_dtype != torch.float32:
            out = out.to(dtype=out_dtype)
        return out

    def forward(
        self,
        iq: np.ndarray | torch.Tensor,
        *,
        bridge: nn.Module | None = None,
        soft_tokens: nn.Module | None = None,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        """Encode complex I/Q page(s) into canonical [B, 68, H] (or [B, 76, H] with soft tokens) embeddings."""
        raw_feats, meta_feats = self.encode_features(iq)
        return self.lift_features(
            raw_feats,
            meta_feats,
            bridge=bridge,
            soft_tokens=soft_tokens,
            out_dtype=out_dtype,
        )

    @torch.no_grad()
    def reconstruct_raw_from_embeddings(self, page_embeddings: torch.Tensor) -> torch.Tensor:
        """Analytically invert the 64 raw tokens from [B, >=68, H] embeddings."""
        if page_embeddings.shape[-2] < RAW_ONLY_TOTAL_TOKENS or page_embeddings.shape[-1] != self.hidden_size:
            raise ValueError(
                f"Expected shape (..., >={RAW_ONLY_TOTAL_TOKENS}, {self.hidden_size}), "
                f"got {tuple(page_embeddings.shape)}"
            )
        raw_emb = page_embeddings[..., :NUM_RAW_TOKENS, :].to(dtype=torch.float32)
        q_raw = self.Q_raw.to(dtype=torch.float32, device=raw_emb.device)
        raw_feats_hat = torch.matmul(raw_emb / self.beta_H, q_raw)
        return invert_raw_block_features(raw_feats_hat)


@torch.no_grad()
def audit_non_support_invariance(
    frontend: StrictRawOnlyFrontend,
    iq_base: np.ndarray | torch.Tensor,
    iq_perturbed: np.ndarray | torch.Tensor,
    *,
    perturbed_blocks: Sequence[int],
    bridge: nn.Module | None = None,
) -> dict[str, Any]:
    """Verify strict block-local non-support invariance across 307D and Q_H-lifted tokens.

    For every raw token `j not in perturbed_blocks` AND all 4 metadata tokens (`64..67`),
    asserts `max_abs_diff == 0.0` AND `tobytes()` is strictly identical.
    """
    perturbed_set = {int(b) for b in perturbed_blocks}
    for b in perturbed_set:
        if not (0 <= b < NUM_RAW_TOKENS):
            raise ValueError(f"Block index {b} out of range [0, {NUM_RAW_TOKENS})")

    raw_a, meta_a = frontend.encode_features(iq_base)
    raw_b, meta_b = frontend.encode_features(iq_perturbed)
    emb_a = frontend.lift_features(raw_a, meta_a, bridge=bridge, out_dtype=torch.float32)
    emb_b = frontend.lift_features(raw_b, meta_b, bridge=bridge, out_dtype=torch.float32)

    non_support_blocks = [j for j in range(NUM_RAW_TOKENS) if j not in perturbed_set]

    max_diff_307d = 0.0
    bytes_equal_307d = True
    for j in non_support_blocks:
        diff = float((raw_a[:, j, :] - raw_b[:, j, :]).abs().max().item())
        max_diff_307d = max(max_diff_307d, diff)
        if raw_a[:, j, :].cpu().numpy().tobytes() != raw_b[:, j, :].cpu().numpy().tobytes():
            bytes_equal_307d = False

    meta_diff_64d = float((meta_a - meta_b).abs().max().item())
    meta_bytes_64d = meta_a.cpu().numpy().tobytes() == meta_b.cpu().numpy().tobytes()

    max_diff_lifted = 0.0
    bytes_equal_lifted = True
    for j in non_support_blocks:
        diff = float((emb_a[:, j, :] - emb_b[:, j, :]).abs().max().item())
        max_diff_lifted = max(max_diff_lifted, diff)
        if emb_a[:, j, :].cpu().numpy().tobytes() != emb_b[:, j, :].cpu().numpy().tobytes():
            bytes_equal_lifted = False

    meta_lifted_diff = float((emb_a[:, NUM_RAW_TOKENS:, :] - emb_b[:, NUM_RAW_TOKENS:, :]).abs().max().item())
    meta_lifted_bytes = (
        emb_a[:, NUM_RAW_TOKENS:, :].cpu().numpy().tobytes()
        == emb_b[:, NUM_RAW_TOKENS:, :].cpu().numpy().tobytes()
    )

    passed = (
        max_diff_307d == 0.0
        and bytes_equal_307d
        and meta_diff_64d == 0.0
        and meta_bytes_64d
        and max_diff_lifted == 0.0
        and bytes_equal_lifted
        and meta_lifted_diff == 0.0
        and meta_lifted_bytes
    )
    return {
        "passed": bool(passed),
        "perturbed_blocks": sorted(perturbed_set),
        "non_support_raw_blocks_checked": len(non_support_blocks),
        "raw_307d_max_abs_diff": max_diff_307d,
        "raw_307d_bytes_identical": bytes_equal_307d,
        "meta_64d_max_abs_diff": meta_diff_64d,
        "meta_64d_bytes_identical": meta_bytes_64d,
        "lifted_raw_max_abs_diff": max_diff_lifted,
        "lifted_raw_bytes_identical": bytes_equal_lifted,
        "lifted_meta_max_abs_diff": meta_lifted_diff,
        "lifted_meta_bytes_identical": meta_lifted_bytes,
    }


def stft_support_union_report() -> dict[str, Any]:
    """Separate non-blocking documentation helper auditing legacy STFT token support union."""
    scales_info: list[dict[str, Any]] = []
    for n_fft in STFT_SCALES:
        hop = n_fft // 4
        n_frames = (PAGE_SAMPLES - n_fft) // hop + 1
        t_edges = np.linspace(0, n_frames, SPEC_TIME_REGIONS + 1, dtype=int)
        regions: list[dict[str, Any]] = []
        for r_idx in range(SPEC_TIME_REGIONS):
            t0 = int(t_edges[r_idx])
            t1 = min(max(t0 + 1, int(t_edges[r_idx + 1])), n_frames)
            tl0 = min(t0, max(0, n_frames - 2))
            tl1 = min(max(tl0 + 1, t1 - 1), n_frames - 1)
            f_start = min(t0, tl0)
            f_end = max(t1 - 1, tl1)
            sample_start = f_start * hop
            sample_end = min(PAGE_SAMPLES, f_end * hop + n_fft)
            block_start = sample_start // SAMPLES_PER_RAW_TOKEN
            block_end = int(math.ceil(sample_end / SAMPLES_PER_RAW_TOKEN))
            regions.append(
                {
                    "region": r_idx,
                    "sample_support": [sample_start, sample_end],
                    "block_support_union": [block_start, block_end],
                }
            )
        scales_info.append(
            {
                "n_fft": n_fft,
                "hop": hop,
                "n_frames": n_frames,
                "regions": regions,
            }
        )
    return {
        "purpose": "Non-blocking audit explaining why legacy STFT frontend is excluded from Stage 3B primary",
        "global_leakage_sources": [
            "build_spectral_coherence_features computes page-global page_rms_c1 across all 8192 samples in every STFT token",
            "build_spectral_coherence_features pools neighbor-time and neighbor-frequency lag products across up to 1024-sample Hann windows (up to 16+ raw blocks)",
            "build_metadata_features Token 3 embeds global page_rms across all 8192 samples",
        ],
        "strict_raw_only_remediation": (
            "StrictRawOnlyFrontend retains only 64 independent 128-sample raw block tokens plus "
            "4 strictly constant data-free metadata tokens (page_rms=0.0, valid_samples=8192)."
        ),
        "stft_scales_support_union": scales_info,
    }
