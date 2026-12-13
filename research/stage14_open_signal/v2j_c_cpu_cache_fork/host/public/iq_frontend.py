"""Task-Agnostic Reversible C1+C5 Complex I/Q & Typed CSI Frontend for Stage 14.

Architectural invariants grounded in Lean 4.36.0 theorems C1-C5 and Dec 05 WiAR ceiling proofs:
1. Question-independent & task-agnostic: zero prompt access, zero CFO/modulation heads, zero cumulants.
2. Reversible primary evidence path: 64 raw tokens carry 8,192 complex samples (128 samples/token)
   via invertible phase-preserving asinh(32 * |x|/a_j) companding + singularity-free sphere lift
   (v, sqrt(1 - ||v||^2)) + per-block gain a_j (honoring dec05-wiar-gain-ceiling: no shared scalar gain).
3. C5 complex coherence path: 24 multi-scale STFT tokens (Hann 64/256/1024, 8 time x 16 signed freq bands)
   carry pooled power + real & imaginary neighbor-time and neighbor-frequency lag products alongside
   denominator powers and low-energy validity masks.
4. Explicit physical coordinate system: 4 metadata tokens encode fs, split coarse+fine center frequency
   (preventing BF16 Hz roundoff at GHz carriers), calibration/ADC validity masks, and page offsets/gaps.
5. C1 exact constant-norm isometric write: every token has exact unit L2 norm before FP32 Householder-
   orthogonal projection e = beta * Q * psi_token (Q^T Q = I, ||Q^T Q - I||_2 < 1e-4) replacing Layer-0
   input embeddings (h_0 = 0).
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any, Literal, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

PAGE_SAMPLES: int = 8192
MULTIPAGE_OVERLAP_SAMPLES: int = 1024
MULTIPAGE_HOP_SAMPLES: int = PAGE_SAMPLES - MULTIPAGE_OVERLAP_SAMPLES  # 7168
MAX_PAGES_2K_CONTEXT: int = 16
MAX_PAGES_4K_CONTEXT: int = 32
NUM_RAW_TOKENS: int = 64
SAMPLES_PER_RAW_TOKEN: int = PAGE_SAMPLES // NUM_RAW_TOKENS  # 128
STFT_SCALES: tuple[int, ...] = (64, 256, 1024)
SPEC_TIME_REGIONS: int = 8
SPEC_FREQ_BANDS: int = 16
NUM_SPEC_TOKENS: int = len(STFT_SCALES) * SPEC_TIME_REGIONS  # 24
NUM_META_TOKENS: int = 4
TOTAL_PAGE_TOKENS: int = NUM_RAW_TOKENS + NUM_SPEC_TOKENS + NUM_META_TOKENS  # 92

COMPAND_KAPPA: float = 32.0
ASINH_KAPPA: float = math.asinh(COMPAND_KAPPA)

# Subblock specifications (all dimensions & energy shares explicitly frozen)
RAW_WAVE_DIMS: int = 2 * SAMPLES_PER_RAW_TOKEN + 1  # 257 (sphere-lifted 128 complex)
RAW_GAIN_KNOTS: int = 18  # [-12, +6] log10 amplitude (360 dB, 1.0 decade per knot)
RAW_GAIN_MIN: float = -12.0
RAW_GAIN_MAX: float = 6.0
RAW_GAIN_DIMS: int = 2 * RAW_GAIN_KNOTS  # 36
RAW_STATE_DIMS: int = 14  # is_nonzero(2) + valid_frac(K=4 -> 8) + gain_oob(2) + has_clip(2)
RAW_TOKEN_IN_DIM: int = RAW_WAVE_DIMS + RAW_GAIN_DIMS + RAW_STATE_DIMS  # 307

RAW_W_WAVE: float = 0.80
RAW_W_GAIN: float = 0.14
RAW_W_STATE_NONZERO: float = 0.02
RAW_W_STATE_VALID: float = 0.02
RAW_W_STATE_OOB: float = 0.01
RAW_W_STATE_CLIP: float = 0.01

SPEC_PER_BAND_DIMS: int = 16  # rel_pow(4) + abs_pow(4) + time_coh(3) + freq_coh(3) + valid(2)
SPEC_HEADER_DIMS: int = 15    # scale_1h(3) + time_1h(8) + page_rms_c1(K=2 -> 4)
SPEC_TOKEN_IN_DIM: int = SPEC_FREQ_BANDS * SPEC_PER_BAND_DIMS + SPEC_HEADER_DIMS  # 271

META_TOKEN_IN_DIM: int = 64
MIN_ISOMETRIC_HIDDEN_SIZE: int = max(RAW_TOKEN_IN_DIM, SPEC_TOKEN_IN_DIM, META_TOKEN_IN_DIM)  # 307

FrontendAblationMode = Literal["full", "raw_only", "power_only", "meta_only"]
IQConvention = Literal["complex64", "int16", "int8", "float32_norm", "unknown"]
IQ_CONVENTION_TO_IDX: dict[str, int] = {
    "complex64": 0,
    "int16": 1,
    "int8": 2,
    "float32_norm": 3,
    "unknown": 3,
}


@dataclass(frozen=True)
class AcquisitionMetadata:
    """Strictly allowlisted physical coordinate metadata (zero labels, filenames, or device IDs)."""

    sample_rate_hz: float | None = None
    center_freq_hz: float | None = None
    valid_samples: int = PAGE_SAMPLES
    page_index: int = 0
    total_pages: int = 1
    start_sample_offset: int = 0
    overlap_samples: int = 0
    is_calibrated: bool = False
    cal_scale_dbm_offset: float | None = None
    adc_fullscale: float | None = None
    iq_convention: IQConvention = "unknown"
    has_gap: bool = False
    is_last_page: bool = True
    clip_fraction: float | None = None

    def to_allowlist_dict(self) -> dict[str, Any]:
        return {
            "sample_rate_hz": None if self.sample_rate_hz is None else float(self.sample_rate_hz),
            "center_freq_hz": None if self.center_freq_hz is None else float(self.center_freq_hz),
            "valid_samples": int(self.valid_samples),
            "page_index": int(self.page_index),
            "total_pages": int(self.total_pages),
            "start_sample_offset": int(self.start_sample_offset),
            "overlap_samples": int(self.overlap_samples),
            "is_calibrated": bool(self.is_calibrated),
            "cal_scale_dbm_offset": None if self.cal_scale_dbm_offset is None else float(self.cal_scale_dbm_offset),
            "adc_fullscale": None if self.adc_fullscale is None else float(self.adc_fullscale),
            "iq_convention": str(self.iq_convention),
            "has_gap": bool(self.has_gap),
            "is_last_page": bool(self.is_last_page),
            "clip_fraction": None if self.clip_fraction is None else float(self.clip_fraction),
        }


def encode_c1_paired_scalar(
    x: torch.Tensor,
    low: float,
    high: float,
    num_intervals: int,
) -> torch.Tensor:
    """C1 continuous piecewise-linear paired code psi_K(x) with exact unit L2 norm.

    For K uniform intervals [t_k, t_{k+1}] spanning [low, high]:
      u_k(x) = clip((x - t_k) / delta, 0, 1)
      psi_k(x) = K^{-1/2} * (sqrt(1 - u_k(x)), sqrt(u_k(x)))
    Returns tensor of shape (*x.shape, 2 * num_intervals) in FP32 with ||psi||_2 == 1.
    """
    if num_intervals <= 0:
        raise ValueError(f"num_intervals must be positive, got {num_intervals}")
    if high <= low:
        raise ValueError(f"Expected high > low, got [{low}, {high}]")
    xf = x.to(dtype=torch.float32)
    k_int = int(num_intervals)
    delta = (float(high) - float(low)) / float(k_int)
    t_starts = torch.linspace(
        float(low),
        float(high) - delta,
        k_int,
        device=xf.device,
        dtype=torch.float32,
    )
    u = ((xf.unsqueeze(-1) - t_starts) / delta).clamp(0.0, 1.0)
    scale = 1.0 / math.sqrt(float(k_int))
    c_part = torch.sqrt((1.0 - u).clamp(min=0.0)) * scale
    s_part = torch.sqrt(u.clamp(min=0.0)) * scale
    return torch.stack([c_part, s_part], dim=-1).reshape(*xf.shape, 2 * k_int)


def decode_c1_paired_scalar(
    psi: torch.Tensor,
    low: float,
    high: float,
    num_intervals: int,
) -> torch.Tensor:
    """Analytical inverse of ``encode_c1_paired_scalar`` with quadratic noise suppression on saturated bins."""
    k_int = int(num_intervals)
    if psi.shape[-1] != 2 * k_int:
        raise ValueError(f"Expected last dim {2 * k_int}, got {psi.shape[-1]}")
    pairs = psi.to(dtype=torch.float32).reshape(*psi.shape[:-1], k_int, 2)
    c_pos = pairs[..., 0].clamp(min=0.0)
    s_pos = pairs[..., 1].clamp(min=0.0)
    c2 = c_pos * c_pos
    s2 = s_pos * s_pos
    u_hat = (s2 / (c2 + s2).clamp(min=1e-12)).clamp(0.0, 1.0)
    delta = (float(high) - float(low)) / float(k_int)
    return float(low) + delta * u_hat.sum(dim=-1)


def encode_c1_bit(flag: torch.Tensor) -> torch.Tensor:
    """Encode boolean/float in [0, 1] into exact unit-norm 2D paired vector (sqrt(1-p), sqrt(p))."""
    p = flag.to(dtype=torch.float32).clamp(0.0, 1.0)
    return torch.stack([torch.sqrt((1.0 - p).clamp(min=0.0)), torch.sqrt(p)], dim=-1)


def decode_c1_bit(vec: torch.Tensor) -> torch.Tensor:
    """Analytical inverse of ``encode_c1_bit`` returning probability in [0, 1]."""
    c_pos = vec[..., 0].to(dtype=torch.float32).clamp(min=0.0)
    s_pos = vec[..., 1].to(dtype=torch.float32).clamp(min=0.0)
    c2 = c_pos * c_pos
    s2 = s_pos * s_pos
    return (s2 / (c2 + s2).clamp(min=1e-12)).clamp(0.0, 1.0)


def sphere_lift_unit(v: torch.Tensor, max_sq_norm: float = 1.0) -> torch.Tensor:
    """Append sqrt(max(0, max_sq_norm - ||v||^2)) / sqrt(max_sq_norm) to yield exact unit L2 norm."""
    vf = v.to(dtype=torch.float32)
    if max_sq_norm != 1.0:
        vf = vf / math.sqrt(float(max_sq_norm))
    sq = (vf * vf).sum(dim=-1, keepdim=True).clamp(max=1.0)
    comp = torch.sqrt((1.0 - sq).clamp(min=0.0))
    return torch.cat([vf, comp], dim=-1)


def _as_complex_page_tensor(
    iq: np.ndarray | torch.Tensor,
    device: torch.device | str | None = None,
) -> torch.Tensor:
    """Normalize input I/Q to FP32 complex tensor of shape (B, PAGE_SAMPLES)."""
    if isinstance(iq, np.ndarray):
        if np.iscomplexobj(iq):
            arr = iq.astype(np.complex64, copy=False)
            t = torch.from_numpy(arr)
        elif iq.ndim >= 1 and iq.shape[-1] == 2:
            arr = iq.astype(np.float32, copy=False)
            t = torch.complex(torch.from_numpy(arr[..., 0]), torch.from_numpy(arr[..., 1]))
        else:
            raise ValueError(f"Expected complex array or (..., 2) real/imag array, got shape {iq.shape}, dtype {iq.dtype}")
    elif torch.is_tensor(iq):
        if iq.is_complex():
            t = iq.to(dtype=torch.complex64)
        elif iq.ndim >= 1 and iq.shape[-1] == 2:
            t = torch.complex(iq[..., 0].float(), iq[..., 1].float())
        else:
            raise ValueError(f"Expected complex tensor or (..., 2) real/imag tensor, got shape {tuple(iq.shape)}")
    else:
        raise TypeError(f"Unsupported I/Q input type: {type(iq)}")

    if t.ndim == 1:
        t = t.unsqueeze(0)
    if t.ndim != 2:
        raise ValueError(f"Expected 1D or 2D complex page tensor, got shape {tuple(t.shape)}")
    if t.shape[1] > PAGE_SAMPLES:
        raise ValueError(f"Page length {t.shape[1]} exceeds PAGE_SAMPLES={PAGE_SAMPLES}; slice into pages first")
    if t.shape[1] < PAGE_SAMPLES:
        pad = torch.zeros((t.shape[0], PAGE_SAMPLES - t.shape[1]), dtype=torch.complex64, device=t.device)
        t = torch.cat([t, pad], dim=1)
    if device is not None:
        t = t.to(device=device)
    if not bool((torch.isfinite(t.real) & torch.isfinite(t.imag)).all().item()):
        raise ValueError("Input complex I/Q contains NaN or Inf")
    return t


def build_raw_block_features(
    iq_pages: torch.Tensor,
    valid_samples: torch.Tensor,
    clip_threshold: float | None = None,
) -> tuple[torch.Tensor, dict[str, torch.Tensor]]:
    """Build exact unit-norm [B, 64, 307] raw complex features with invertible companding."""
    bsz = iq_pages.shape[0]
    dev = iq_pages.device
    blocks = iq_pages.reshape(bsz, NUM_RAW_TOKENS, SAMPLES_PER_RAW_TOKEN)
    # Zero out invalid tail samples strictly
    sample_idx = torch.arange(PAGE_SAMPLES, device=dev).reshape(1, NUM_RAW_TOKENS, SAMPLES_PER_RAW_TOKEN)
    valid_mask = sample_idx < valid_samples.to(device=dev, dtype=torch.long).view(bsz, 1, 1)
    blocks_clean = torch.where(valid_mask, blocks, torch.zeros_like(blocks))

    mag = torch.abs(blocks_clean)  # (B, 64, 128) FP32
    a_j = mag.amax(dim=-1)         # (B, 64)
    is_nonzero = (a_j > 0.0).float()

    # Invertible phase-preserving compander: u = (x/|x|) * asinh(32*|x|/a_j) / asinh(32)
    safe_a = torch.where(a_j > 0.0, a_j, torch.ones_like(a_j)).unsqueeze(-1)
    safe_mag = torch.where(mag > 0.0, mag, torch.ones_like(mag))
    unit_phasor = torch.where(mag > 0.0, blocks_clean / safe_mag, torch.zeros_like(blocks_clean))
    comp_mag = torch.asinh(COMPAND_KAPPA * (mag / safe_a)) / ASINH_KAPPA
    u = unit_phasor * comp_mag  # |u| <= 1

    # v = vec(Re u, Im u) / sqrt(256) => ||v||^2 <= 128/256 = 0.5 (zero upper-bound singularity!)
    v = torch.cat([u.real, u.imag], dim=-1) / math.sqrt(float(2 * SAMPLES_PER_RAW_TOKEN))
    v_lift = sphere_lift_unit(v, max_sq_norm=1.0)  # (B, 64, 257), exact ||.||_2 == 1

    # Block gain log10(a_j) C1 paired code
    log_a = torch.where(
        a_j > 0.0,
        torch.log10(a_j.clamp(min=1e-30)),
        torch.full_like(a_j, RAW_GAIN_MIN),
    )
    gain_psi = encode_c1_paired_scalar(log_a, RAW_GAIN_MIN, RAW_GAIN_MAX, RAW_GAIN_KNOTS)  # (B, 64, 36)

    # State subblocks (14 dims total)
    valid_count_frac = valid_mask.float().mean(dim=-1)  # (B, 64) in [0, 1]
    state_nz = encode_c1_bit(is_nonzero)                # (B, 64, 2)
    state_vf = encode_c1_paired_scalar(valid_count_frac, 0.0, 1.0, 4)  # (B, 64, 8)
    gain_oob = ((a_j > 0.0) & ((log_a < RAW_GAIN_MIN) | (log_a > RAW_GAIN_MAX))).float()
    state_oob = encode_c1_bit(gain_oob)                 # (B, 64, 2)
    if clip_threshold is not None and clip_threshold > 0.0:
        has_clip = (a_j >= 0.999 * float(clip_threshold)).float()
    else:
        # Detect flat-top saturation (>= 3 samples within 1e-6 of nonzero block peak)
        near_peak = (mag >= 0.999999 * safe_a) & (mag > 0.0)
        has_clip = (near_peak.sum(dim=-1) >= 3).float()
    state_clip = encode_c1_bit(has_clip)                # (B, 64, 2)

    raw_feats = torch.cat(
        [
            v_lift * math.sqrt(RAW_W_WAVE),
            gain_psi * math.sqrt(RAW_W_GAIN),
            state_nz * math.sqrt(RAW_W_STATE_NONZERO),
            state_vf * math.sqrt(RAW_W_STATE_VALID),
            state_oob * math.sqrt(RAW_W_STATE_OOB),
            state_clip * math.sqrt(RAW_W_STATE_CLIP),
        ],
        dim=-1,
    )
    assert raw_feats.shape == (bsz, NUM_RAW_TOKENS, RAW_TOKEN_IN_DIM)
    return raw_feats, {"a_j": a_j, "is_nonzero": is_nonzero, "log_a": log_a}


def invert_raw_block_features(raw_feats: torch.Tensor) -> torch.Tensor:
    """Pure analytical inverse mapping [B, 64, 307] back to complex [B, 8192] waveform."""
    if raw_feats.shape[-2:] != (NUM_RAW_TOKENS, RAW_TOKEN_IN_DIM):
        raise ValueError(
            f"Expected raw_feats shape (..., {NUM_RAW_TOKENS}, {RAW_TOKEN_IN_DIM}), got {tuple(raw_feats.shape)}"
        )
    f = raw_feats.to(dtype=torch.float32)
    off = 0
    v_lift = f[..., off : off + RAW_WAVE_DIMS] / math.sqrt(RAW_W_WAVE)
    off += RAW_WAVE_DIMS
    gain_psi = f[..., off : off + RAW_GAIN_DIMS] / math.sqrt(RAW_W_GAIN)
    off += RAW_GAIN_DIMS
    state_nz = f[..., off : off + 2] / math.sqrt(RAW_W_STATE_NONZERO)

    v = v_lift[..., : 2 * SAMPLES_PER_RAW_TOKEN]
    u_vec = v * math.sqrt(float(2 * SAMPLES_PER_RAW_TOKEN))
    u_re = u_vec[..., :SAMPLES_PER_RAW_TOKEN]
    u_im = u_vec[..., SAMPLES_PER_RAW_TOKEN:]
    u_mag = torch.sqrt((u_re * u_re + u_im * u_im).clamp(min=0.0)).clamp(max=1.0)
    safe_umag = torch.where(u_mag > 1e-12, u_mag, torch.ones_like(u_mag))
    # x_mag_rel = sinh(|u| * asinh(32)) / 32
    x_mag_rel = torch.where(u_mag > 1e-12, torch.sinh(u_mag * ASINH_KAPPA) / COMPAND_KAPPA, torch.zeros_like(u_mag))
    scale_ratio = x_mag_rel / safe_umag

    log_a_hat = decode_c1_paired_scalar(gain_psi, RAW_GAIN_MIN, RAW_GAIN_MAX, RAW_GAIN_KNOTS)
    a_hat = torch.pow(10.0, log_a_hat)
    nz_prob = decode_c1_bit(state_nz)
    active = (nz_prob >= 0.5).float()
    a_eff = (a_hat * active).unsqueeze(-1)

    x_re = u_re * scale_ratio * a_eff
    x_im = u_im * scale_ratio * a_eff
    return torch.complex(x_re, x_im).reshape(*f.shape[:-2], PAGE_SAMPLES)


def build_spectral_coherence_features(
    iq_pages: torch.Tensor,
    valid_samples: torch.Tensor,
    *,
    power_only: bool = False,
) -> torch.Tensor:
    """Build exact unit-norm [B, 24, 271] multi-scale complex STFT + C5 lag-coherence features.

    Uses two-sided Hann STFT at lengths (64, 256, 1024) with hop L//4 and signed fftshift order
    [-fs/2, +fs/2). Pooled into 8 fixed time regions x 16 fixed frequency bands per scale.
    When ``power_only=True`` (C5 ablation control), zeros out complex lag-coherence features so
    only pooled band powers remain (maintaining exact unit L2 norm via sphere-lift complement).
    """
    bsz = iq_pages.shape[0]
    dev = iq_pages.device
    sample_idx = torch.arange(PAGE_SAMPLES, device=dev).unsqueeze(0)
    valid_mask = sample_idx < valid_samples.to(device=dev, dtype=torch.long).unsqueeze(1)
    x_clean = torch.where(valid_mask, iq_pages, torch.zeros_like(iq_pages))

    page_pow = (x_clean.real.pow(2) + x_clean.imag.pow(2)).sum(dim=-1) / valid_samples.to(device=dev, dtype=torch.float32).clamp(min=1.0)
    page_rms_log = torch.log10(torch.sqrt(page_pow.clamp(min=1e-24)))
    page_rms_c1 = encode_c1_paired_scalar(page_rms_log, -12.0, 6.0, 2)  # (B, 4)

    tokens: list[torch.Tensor] = []
    for s_idx, n_fft in enumerate(STFT_SCALES):
        hop = n_fft // 4
        win = torch.hann_window(n_fft, periodic=True, dtype=torch.float32, device=dev)
        # Explicit centered=False, normalized=False two-sided complex STFT:
        # Z[b, k, t] = sum_{m=0}^{L-1} w[m] x[t*hop + m] exp(-i 2pi k m / L)
        z = torch.stft(
            x_clean,
            n_fft=n_fft,
            hop_length=hop,
            win_length=n_fft,
            window=win,
            center=False,
            return_complex=True,
            onesided=False,
        )  # (B, n_fft, T_frames)
        # Signed frequency order: [-fs/2, ..., 0, ..., +fs/2)
        z = torch.fft.fftshift(z, dim=1)
        z_pow = z.real.pow(2) + z.imag.pow(2)  # (B, n_fft, T_frames)
        n_frames = z.shape[2]
        band_w = n_fft // SPEC_FREQ_BANDS
        assert band_w * SPEC_FREQ_BANDS == n_fft

        # Neighbor-time lag product Z_{t+1, k} * conj(Z_{t, k})
        z_t_prod = z[:, :, 1:] * torch.conj(z[:, :, :-1])  # (B, n_fft, T-1)
        p_t0 = z_pow[:, :, :-1]
        p_t1 = z_pow[:, :, 1:]

        # Neighbor-frequency lag product Z_{t, k+1} * conj(Z_{t, k})
        z_f_prod = z[:, 1:, :] * torch.conj(z[:, :-1, :])  # (B, n_fft-1, T)
        p_f0 = z_pow[:, :-1, :]
        p_f1 = z_pow[:, 1:, :]

        # Compute fixed 8 time region boundaries
        t_edges = np.linspace(0, n_frames, SPEC_TIME_REGIONS + 1, dtype=int)
        scale_1h = torch.zeros((bsz, len(STFT_SCALES)), dtype=torch.float32, device=dev)
        scale_1h[:, s_idx] = 1.0

        for r_idx in range(SPEC_TIME_REGIONS):
            t0 = int(t_edges[r_idx])
            t1 = max(t0 + 1, int(t_edges[r_idx + 1]))
            t1 = min(t1, n_frames)

            # Time-lag slice inside [t0, t1)
            tl0 = min(t0, max(0, n_frames - 2))
            tl1 = min(max(tl0 + 1, t1 - 1), n_frames - 1)

            band_vecs: list[torch.Tensor] = []
            for b_idx in range(SPEC_FREQ_BANDS):
                f0 = b_idx * band_w
                f1 = (b_idx + 1) * band_w
                p_slice = z_pow[:, f0:f1, t0:t1]
                p_band = p_slice.mean(dim=(1, 2))  # (B,)

                # Floor sub-100 dB relative FFT rounding noise before log-power so empty sidelobes stay phase-clean
                p_band_clean = torch.maximum(p_band, 1e-10 * page_pow * float(n_fft))
                rel_lp = torch.log10((p_band_clean / (page_pow * float(n_fft) + 1e-24)).clamp(min=1e-10))
                abs_lp = torch.log10(p_band_clean.clamp(min=1e-24))
                c1_rel = encode_c1_paired_scalar(rel_lp, -8.0, 2.0, 2)   # (B, 4)
                c1_abs = encode_c1_paired_scalar(abs_lp, -18.0, 6.0, 2)  # (B, 4)

                # Smooth validity ramp: 0 below -100 dB relative power, 1 above -80 dB (no hard noise-floor cliff)
                valid_b = (((rel_lp + 10.0) / 2.0).clamp(0.0, 1.0) * (page_pow > 1e-24).float())
                c1_val = encode_c1_bit(valid_b)  # (B, 2)

                if power_only:
                    zero2 = torch.zeros((bsz, 2), dtype=torch.float32, device=dev)
                    coh_t = sphere_lift_unit(zero2, max_sq_norm=1.0)
                    coh_f = sphere_lift_unit(zero2, max_sq_norm=1.0)
                else:
                    # Neighbor-time complex coherence
                    num_t = z_t_prod[:, f0:f1, tl0:tl1].sum(dim=(1, 2))
                    den_t = torch.sqrt(
                        (p_t0[:, f0:f1, tl0:tl1].sum(dim=(1, 2)) * p_t1[:, f0:f1, tl0:tl1].sum(dim=(1, 2))).clamp(min=1e-24)
                    )
                    gt = num_t / den_t
                    gt_vec = torch.stack([gt.real, gt.imag], dim=-1)
                    gt_norm = gt_vec.norm(dim=-1, keepdim=True).clamp(min=1.0)
                    gt_vec = (gt_vec / gt_norm) * valid_b.unsqueeze(-1)
                    coh_t = sphere_lift_unit(gt_vec, max_sq_norm=1.0)  # (B, 3)

                    # Neighbor-frequency complex coherence (within band, or boundary)
                    ff0 = f0
                    ff1 = min(f1 - 1, n_fft - 1) if (f1 - f0) > 1 else min(f0 + 1, n_fft - 1)
                    num_f = z_f_prod[:, ff0:ff1, t0:t1].sum(dim=(1, 2))
                    den_f = torch.sqrt(
                        (p_f0[:, ff0:ff1, t0:t1].sum(dim=(1, 2)) * p_f1[:, ff0:ff1, t0:t1].sum(dim=(1, 2))).clamp(min=1e-24)
                    )
                    gf = num_f / den_f
                    gf_vec = torch.stack([gf.real, gf.imag], dim=-1)
                    gf_norm = gf_vec.norm(dim=-1, keepdim=True).clamp(min=1.0)
                    gf_vec = (gf_vec / gf_norm) * valid_b.unsqueeze(-1)
                    coh_f = sphere_lift_unit(gf_vec, max_sq_norm=1.0)  # (B, 3)

                # Per-band exact unit-norm assembly (16 dims): 0.25 + 0.20 + 0.25 + 0.25 + 0.05 = 1.0
                b_vec = torch.cat(
                    [
                        c1_rel * math.sqrt(0.25),
                        c1_abs * math.sqrt(0.20),
                        coh_t * math.sqrt(0.25),
                        coh_f * math.sqrt(0.25),
                        c1_val * math.sqrt(0.05),
                    ],
                    dim=-1,
                )
                band_vecs.append(b_vec)

            bands_cat = torch.cat(band_vecs, dim=-1) / math.sqrt(float(SPEC_FREQ_BANDS))  # (B, 256), unit norm
            time_1h = torch.zeros((bsz, SPEC_TIME_REGIONS), dtype=torch.float32, device=dev)
            time_1h[:, r_idx] = 1.0
            # Exact unit norm: 0.90 + 0.03 + 0.04 + 0.03 = 1.0
            tok = torch.cat(
                [
                    bands_cat * math.sqrt(0.90),
                    scale_1h * math.sqrt(0.03),
                    time_1h * math.sqrt(0.04),
                    page_rms_c1 * math.sqrt(0.03),
                ],
                dim=-1,
            )
            assert tok.shape == (bsz, SPEC_TOKEN_IN_DIM)
            tokens.append(tok)

    return torch.stack(tokens, dim=1)  # (B, 24, 271)


def build_metadata_features(
    metadata_list: Sequence[AcquisitionMetadata],
    page_rms: torch.Tensor,
    device: torch.device | str = "cpu",
) -> torch.Tensor:
    """Build exact unit-norm [B, 4, 64] physical coordinate & calibration metadata tokens."""
    bsz = len(metadata_list)
    dev = torch.device(device)
    toks_per_b: list[torch.Tensor] = []

    for b_idx, m in enumerate(metadata_list):
        # Token 0: Sample rate & duration (64 dims = 2 + 18 + 8 + 18 + 14 + 4)
        fs_valid = 1.0 if (m.sample_rate_hz is not None and m.sample_rate_hz > 0.0) else 0.0
        fs_log = math.log10(max(m.sample_rate_hz, 10.0)) if fs_valid > 0.5 else 1.0
        valid_frac = float(max(0, min(PAGE_SAMPLES, m.valid_samples))) / float(PAGE_SAMPLES)
        dur_s = (float(max(1, m.valid_samples)) / float(m.sample_rate_hz)) if fs_valid > 0.5 else 1e-6
        dur_log = math.log10(max(dur_s, 1e-6))
        t0_id = torch.tensor([1.0, 0.0, 0.0, 0.0], device=dev)
        # 14 dims explicit sample-count fine resolution (K=7 -> 14)
        t0 = torch.cat(
            [
                encode_c1_bit(torch.tensor(fs_valid, device=dev)) * math.sqrt(0.10),
                encode_c1_paired_scalar(torch.tensor(fs_log, device=dev), 1.0, 10.0, 9) * math.sqrt(0.30),
                encode_c1_paired_scalar(torch.tensor(valid_frac, device=dev), 0.0, 1.0, 4) * math.sqrt(0.15),
                encode_c1_paired_scalar(torch.tensor(dur_log, device=dev), -6.0, 3.0, 9) * math.sqrt(0.25),
                encode_c1_paired_scalar(torch.tensor(valid_frac, device=dev), 0.0, 1.0, 7) * math.sqrt(0.10),
                t0_id * math.sqrt(0.10),
            ],
            dim=-1,
        )

        # Token 1: Coarse + fine center frequency (64 dims = 2 + 24 + 24 + 10 + 4)
        fc_valid = 1.0 if (m.center_freq_hz is not None and m.center_freq_hz >= 0.0) else 0.0
        fc_hz = float(m.center_freq_hz) if fc_valid > 0.5 else 0.0
        fc_coarse_log = math.log10(max(fc_hz, 1.0)) if fc_valid > 0.5 else 0.0
        fc_fine_mhz = (fc_hz % 1_000_000.0) / 1_000_000.0 if fc_valid > 0.5 else 0.0
        fc_sub_khz = (fc_hz % 1_000.0) / 1_000.0 if fc_valid > 0.5 else 0.0
        t1_id = torch.tensor([0.0, 1.0, 0.0, 0.0], device=dev)
        t1 = torch.cat(
            [
                encode_c1_bit(torch.tensor(fc_valid, device=dev)) * math.sqrt(0.10),
                encode_c1_paired_scalar(torch.tensor(fc_coarse_log, device=dev), 0.0, 12.0, 12) * math.sqrt(0.35),
                encode_c1_paired_scalar(torch.tensor(fc_fine_mhz, device=dev), 0.0, 1.0, 12) * math.sqrt(0.30),
                encode_c1_paired_scalar(torch.tensor(fc_sub_khz, device=dev), 0.0, 1.0, 5) * math.sqrt(0.15),
                t1_id * math.sqrt(0.10),
            ],
            dim=-1,
        )

        # Token 2: Calibration & ADC convention (64 dims = 2 + 24 + 24 + 4 + 6 + 4)
        is_cal = 1.0 if m.is_calibrated else 0.0
        adc_fs_log = math.log10(max(m.adc_fullscale, 1e-6)) if (m.adc_fullscale is not None and m.adc_fullscale > 0.0) else 0.0
        cal_off = float(m.cal_scale_dbm_offset) if (m.is_calibrated and m.cal_scale_dbm_offset is not None) else 0.0
        conv_1h = torch.zeros((4,), dtype=torch.float32, device=dev)
        conv_1h[IQ_CONVENTION_TO_IDX.get(str(m.iq_convention), 3)] = 1.0
        clip_f = float(m.clip_fraction) if m.clip_fraction is not None else 0.0
        t2_id = torch.tensor([0.0, 0.0, 1.0, 0.0], device=dev)
        t2 = torch.cat(
            [
                encode_c1_bit(torch.tensor(is_cal, device=dev)) * math.sqrt(0.15),
                encode_c1_paired_scalar(torch.tensor(adc_fs_log, device=dev), -6.0, 6.0, 12) * math.sqrt(0.25),
                encode_c1_paired_scalar(torch.tensor(cal_off, device=dev), -120.0, 60.0, 12) * math.sqrt(0.30),
                conv_1h * math.sqrt(0.10),
                encode_c1_paired_scalar(torch.tensor(clip_f, device=dev), 0.0, 1.0, 3) * math.sqrt(0.10),
                t2_id * math.sqrt(0.10),
            ],
            dim=-1,
        )

        # Token 3: Page index, offset, gap/overlap & page RMS (64 dims = 12 + 20 + 8 + 2 + 2 + 16 + 4)
        p_frac = float(m.page_index) / float(max(1, m.total_pages - 1)) if m.total_pages > 1 else 0.0
        start_log = math.log10(max(1.0, float(m.start_sample_offset + 1)))
        ov_frac = float(max(0, min(PAGE_SAMPLES, m.overlap_samples))) / float(PAGE_SAMPLES)
        rms_log = math.log10(max(float(page_rms[b_idx].item()), 1e-12))
        t3_id = torch.tensor([0.0, 0.0, 0.0, 1.0], device=dev)
        t3 = torch.cat(
            [
                encode_c1_paired_scalar(torch.tensor(p_frac, device=dev), 0.0, 1.0, 6) * math.sqrt(0.15),
                encode_c1_paired_scalar(torch.tensor(start_log, device=dev), 0.0, 10.0, 10) * math.sqrt(0.25),
                encode_c1_paired_scalar(torch.tensor(ov_frac, device=dev), 0.0, 1.0, 4) * math.sqrt(0.15),
                encode_c1_bit(torch.tensor(1.0 if m.has_gap else 0.0, device=dev)) * math.sqrt(0.075),
                encode_c1_bit(torch.tensor(1.0 if m.is_last_page else 0.0, device=dev)) * math.sqrt(0.075),
                encode_c1_paired_scalar(torch.tensor(rms_log, device=dev), -12.0, 6.0, 8) * math.sqrt(0.20),
                t3_id * math.sqrt(0.10),
            ],
            dim=-1,
        )
        toks_per_b.append(torch.stack([t0, t1, t2, t3], dim=0))

    out = torch.stack(toks_per_b, dim=0)
    assert out.shape == (bsz, NUM_META_TOKENS, META_TOKEN_IN_DIM)
    return out


class OrthogonalIsometricLinear(nn.Module):
    """FP32 bias-free linear map e = beta * Q * x with exact differentiable Householder QR (Q^T Q = I).

    Computes Q via LAPACK/cuSOLVER reduced QR with positive-diagonal sign fixing so column
    orthonormality ||Q^T Q - I||_2 < 1e-6 holds unconditionally before and after any optimizer
    step (including AdamW weight decay), without materializing a full (out_features x out_features)
    square matrix.
    """

    def __init__(
        self,
        in_features: int,
        out_features: int,
        *,
        beta_init: float = 1.0,
        learn_beta: bool = True,
        seed: int = 14001,
    ) -> None:
        super().__init__()
        if out_features < in_features:
            raise ValueError(
                f"Isometric column orthogonality Q^T Q = I requires out_features ({out_features}) >= in_features ({in_features})"
            )
        self.in_features = int(in_features)
        self.out_features = int(out_features)
        gen = torch.Generator(device="cpu").manual_seed(int(seed))
        mat = torch.randn((self.out_features, self.in_features), generator=gen, dtype=torch.float32)
        q_init, r_init = torch.linalg.qr(mat, mode="reduced")
        diag_sign = torch.where(torch.diagonal(r_init) >= 0.0, 1.0, -1.0)
        q_init = q_init * diag_sign.unsqueeze(0)
        self.raw_weight = nn.Parameter(q_init)
        self.log_beta = nn.Parameter(
            torch.tensor(math.log(max(float(beta_init), 1e-6)), dtype=torch.float32),
            requires_grad=bool(learn_beta),
        )

    @property
    def beta(self) -> torch.Tensor:
        return torch.exp(self.log_beta)

    def orthogonal_weight(self) -> torch.Tensor:
        """Return exact FP32 orthonormal column matrix Q of shape (out_features, in_features)."""
        q, r = torch.linalg.qr(self.raw_weight.to(dtype=torch.float32), mode="reduced")
        diag_sign = torch.where(torch.diagonal(r) >= 0.0, 1.0, -1.0)
        return q * diag_sign.unsqueeze(0)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        q = self.orthogonal_weight()
        return F.linear(x.to(dtype=torch.float32), q) * self.beta

    def invert_linear(self, y: torch.Tensor) -> torch.Tensor:
        """Exact analytical left-inverse Q^T (y / beta) in FP32."""
        q = self.orthogonal_weight().detach()  # (out_features, in_features)
        return torch.matmul(y.to(dtype=torch.float32) / self.beta.to(dtype=torch.float32), q)

    @torch.no_grad()
    def isometry_error(self) -> float:
        """Compute spectral norm ||Q^T Q - I||_2 in FP32."""
        q = self.orthogonal_weight().detach()
        gram = q.transpose(0, 1) @ q
        eye = torch.eye(self.in_features, dtype=torch.float32, device=gram.device)
        return float(torch.linalg.matrix_norm(gram - eye, ord=2).item())


class ReversibleIQFrontend(nn.Module):
    """Task-agnostic 92-token/page C1+C5 complex I/Q frontend replacing Layer-0 input embeddings."""

    def __init__(
        self,
        hidden_size: int = 2560,
        *,
        beta_init: float = 1.0,
        learn_beta: bool = True,
        ablation_mode: FrontendAblationMode = "full",
        seed: int = 14001,
    ) -> None:
        super().__init__()
        if hidden_size < MIN_ISOMETRIC_HIDDEN_SIZE:
            raise ValueError(
                f"hidden_size={hidden_size} must be >= {MIN_ISOMETRIC_HIDDEN_SIZE} for exact column isometry"
            )
        if ablation_mode not in ("full", "raw_only", "power_only", "meta_only"):
            raise ValueError(f"Unknown ablation_mode={ablation_mode!r}")
        self.hidden_size = int(hidden_size)
        self.ablation_mode: FrontendAblationMode = ablation_mode
        self.raw_proj = OrthogonalIsometricLinear(
            RAW_TOKEN_IN_DIM, self.hidden_size, beta_init=beta_init, learn_beta=learn_beta, seed=seed
        )
        self.spec_proj = OrthogonalIsometricLinear(
            SPEC_TOKEN_IN_DIM, self.hidden_size, beta_init=beta_init, learn_beta=learn_beta, seed=seed + 101
        )
        self.meta_proj = OrthogonalIsometricLinear(
            META_TOKEN_IN_DIM, self.hidden_size, beta_init=beta_init, learn_beta=learn_beta, seed=seed + 202
        )

    def encode_features(
        self,
        iq: np.ndarray | torch.Tensor,
        metadata: Sequence[AcquisitionMetadata] | AcquisitionMetadata | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        dev = self.raw_proj.log_beta.device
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

        valid_samples = torch.tensor(
            [max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in meta_list],
            device=dev,
            dtype=torch.long,
        )
        raw_feats, _ = build_raw_block_features(iq_t, valid_samples)
        spec_feats = build_spectral_coherence_features(
            iq_t,
            valid_samples,
            power_only=(self.ablation_mode == "power_only"),
        )
        sample_idx = torch.arange(PAGE_SAMPLES, device=dev).unsqueeze(0)
        vmask = sample_idx < valid_samples.unsqueeze(1)
        x_clean = torch.where(vmask, iq_t, torch.zeros_like(iq_t))
        page_pow = (x_clean.real.pow(2) + x_clean.imag.pow(2)).sum(dim=-1) / valid_samples.float().clamp(min=1.0)
        page_rms = torch.sqrt(page_pow.clamp(min=0.0))
        meta_feats = build_metadata_features(meta_list, page_rms, device=dev)
        return raw_feats, spec_feats, meta_feats

    def forward(
        self,
        iq: np.ndarray | torch.Tensor,
        metadata: Sequence[AcquisitionMetadata] | AcquisitionMetadata | None = None,
        *,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        """Encode complex I/Q page(s) into [B, 92, hidden_size] Layer-0 replacement embeddings."""
        raw_feats, spec_feats, meta_feats = self.encode_features(iq, metadata)
        raw_emb = self.raw_proj(raw_feats)
        spec_emb = self.spec_proj(spec_feats)
        meta_emb = self.meta_proj(meta_feats)

        if self.ablation_mode == "raw_only":
            spec_emb = torch.zeros_like(spec_emb)
        elif self.ablation_mode == "power_only":
            raw_emb = torch.zeros_like(raw_emb)
        elif self.ablation_mode == "meta_only":
            raw_emb = torch.zeros_like(raw_emb)
            spec_emb = torch.zeros_like(spec_emb)

        out = torch.cat([raw_emb, spec_emb, meta_emb], dim=1)
        assert out.shape[1:] == (TOTAL_PAGE_TOKENS, self.hidden_size)
        if out_dtype is not None:
            out = out.to(dtype=out_dtype)
        return out

    @torch.no_grad()
    def reconstruct_raw_from_embeddings(self, page_embeddings: torch.Tensor) -> torch.Tensor:
        """Analytically invert the 64 raw tokens from (possibly BF16-cast) [B, 92, D] embeddings."""
        if page_embeddings.shape[-2:] != (TOTAL_PAGE_TOKENS, self.hidden_size):
            raise ValueError(
                f"Expected shape (..., {TOTAL_PAGE_TOKENS}, {self.hidden_size}), got {tuple(page_embeddings.shape)}"
            )
        raw_emb = page_embeddings[..., :NUM_RAW_TOKENS, :]
        raw_feats_hat = self.raw_proj.invert_linear(raw_emb)
        return invert_raw_block_features(raw_feats_hat)

    @torch.no_grad()
    def max_isometry_error(self) -> dict[str, float]:
        errs = {
            "raw": self.raw_proj.isometry_error(),
            "spec": self.spec_proj.isometry_error(),
            "meta": self.meta_proj.isometry_error(),
        }
        errs["max"] = max(errs.values())
        return errs

    def _as_complex_multipage_tensor(
        self,
        iq_pages: np.ndarray | torch.Tensor,
        device: torch.device | str | None = None,
    ) -> torch.Tensor:
        """Normalize multi-page I/Q input into FP32 complex tensor of shape (B, P, PAGE_SAMPLES)."""
        if isinstance(iq_pages, np.ndarray):
            if np.iscomplexobj(iq_pages):
                t = torch.from_numpy(iq_pages.astype(np.complex64, copy=False))
            elif iq_pages.ndim >= 2 and iq_pages.shape[-1] == 2:
                arr = iq_pages.astype(np.float32, copy=False)
                t = torch.complex(torch.from_numpy(arr[..., 0]), torch.from_numpy(arr[..., 1]))
            else:
                raise ValueError(
                    f"Expected complex array or (..., 2) real/imag array for multi-page I/Q, got shape {iq_pages.shape}"
                )
        elif torch.is_tensor(iq_pages):
            if iq_pages.is_complex():
                t = iq_pages.to(dtype=torch.complex64)
            elif iq_pages.ndim >= 2 and iq_pages.shape[-1] == 2:
                t = torch.complex(iq_pages[..., 0].float(), iq_pages[..., 1].float())
            else:
                raise ValueError(
                    f"Expected complex tensor or (..., 2) real/imag tensor for multi-page I/Q, got shape {tuple(iq_pages.shape)}"
                )
        else:
            raise TypeError(f"Unsupported multi-page I/Q input type: {type(iq_pages)}")

        if t.ndim == 2:
            t = t.unsqueeze(0)
        if t.ndim != 3:
            raise ValueError(f"Expected 2D (P, L) or 3D (B, P, L) multi-page I/Q tensor, got shape {tuple(t.shape)}")
        if t.shape[1] < 1:
            raise ValueError(f"Multi-page input must contain at least P >= 1 page, got P={t.shape[1]}")
        if t.shape[2] > PAGE_SAMPLES:
            raise ValueError(f"Page length {t.shape[2]} exceeds PAGE_SAMPLES={PAGE_SAMPLES}")
        if t.shape[2] < PAGE_SAMPLES:
            pad = torch.zeros((t.shape[0], t.shape[1], PAGE_SAMPLES - t.shape[2]), dtype=torch.complex64, device=t.device)
            t = torch.cat([t, pad], dim=2)
        if device is not None:
            t = t.to(device=device)
        if not bool((torch.isfinite(t.real) & torch.isfinite(t.imag)).all().item()):
            raise ValueError("Multi-page complex I/Q contains NaN or Inf")
        return t

    def forward_pages(
        self,
        iq_pages: np.ndarray | torch.Tensor,
        metadata_pages: Sequence[AcquisitionMetadata] | Sequence[Sequence[AcquisitionMetadata]] | None = None,
        *,
        page_valid_mask: torch.Tensor | None = None,
        context_budget_tokens: int | None = None,
        prompt_tokens: int = 0,
        reserved_answer_tokens: int = 0,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        """Encode contiguous overlapping multi-page I/Q into [B, 92 * P, hidden_size] with zero inter-page delimiters."""
        dev = self.raw_proj.log_beta.device
        iq_t = self._as_complex_multipage_tensor(iq_pages, device=dev)
        bsz, num_pages, _ = iq_t.shape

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
            raise ValueError(
                f"num_pages={num_pages} exceeds allowed page cap {page_cap} "
                f"(context_budget_tokens={context_budget_tokens}, prompt_tokens={prompt_tokens}, reserved_answer_tokens={reserved_answer_tokens})"
            )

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

        flat_iq = iq_t.reshape(bsz * num_pages, PAGE_SAMPLES)
        flat_emb = self.forward(flat_iq, flat_meta, out_dtype=out_dtype)  # (B * P, 92, D)
        embs = flat_emb.reshape(bsz, num_pages, TOTAL_PAGE_TOKENS, self.hidden_size)
        if not bool(valid_page_flags.all().item()):
            embs = embs * valid_page_flags.to(dtype=embs.dtype).unsqueeze(-1).unsqueeze(-1)
        return embs.reshape(bsz, num_pages * TOTAL_PAGE_TOKENS, self.hidden_size)

    @torch.no_grad()
    def reconstruct_pages_from_embeddings(self, multipage_embeddings: torch.Tensor) -> torch.Tensor:
        """Analytically invert [..., 92 * P, hidden_size] contiguous embeddings into [..., P, 8192] complex64."""
        if multipage_embeddings.ndim < 2 or multipage_embeddings.shape[-1] != self.hidden_size:
            raise ValueError(
                f"Expected shape (..., 92*P, {self.hidden_size}), got {tuple(multipage_embeddings.shape)}"
            )
        n_tok = int(multipage_embeddings.shape[-2])
        if n_tok < TOTAL_PAGE_TOKENS or (n_tok % TOTAL_PAGE_TOKENS) != 0:
            raise ValueError(
                f"Token length {n_tok} must be a positive multiple of TOTAL_PAGE_TOKENS={TOTAL_PAGE_TOKENS}"
            )
        num_pages = n_tok // TOTAL_PAGE_TOKENS
        lead_shape = multipage_embeddings.shape[:-2]
        grouped = multipage_embeddings.reshape(*lead_shape, num_pages, TOTAL_PAGE_TOKENS, self.hidden_size)
        return self.reconstruct_raw_from_embeddings(grouped)


def max_pages_for_budget(
    context_budget_tokens: int,
    prompt_tokens: int = 0,
    reserved_answer_tokens: int = 0,
) -> int:
    """Compute maximum permitted I/Q pages under Astra Q5 context caps (16 @ 2k, 32 @ 4k)."""
    ctx = int(context_budget_tokens)
    p_tok = int(prompt_tokens)
    a_tok = int(reserved_answer_tokens)
    if ctx <= 0:
        raise ValueError(f"context_budget_tokens must be positive, got {ctx}")
    if p_tok < 0 or a_tok < 0:
        raise ValueError(f"prompt_tokens ({p_tok}) and reserved_answer_tokens ({a_tok}) must be >= 0")
    hard_cap = MAX_PAGES_2K_CONTEXT if ctx <= 2048 else MAX_PAGES_4K_CONTEXT
    avail_tokens = max(0, ctx - p_tok - a_tok)
    return min(hard_cap, avail_tokens // TOTAL_PAGE_TOKENS)


def _default_multipage_metadata(num_pages: int) -> list[AcquisitionMetadata]:
    return [
        AcquisitionMetadata(
            valid_samples=PAGE_SAMPLES,
            page_index=p,
            total_pages=num_pages,
            start_sample_offset=p * MULTIPAGE_HOP_SAMPLES,
            overlap_samples=MULTIPAGE_OVERLAP_SAMPLES if p > 0 else 0,
            is_last_page=(p == num_pages - 1),
        )
        for p in range(num_pages)
    ]


def _normalize_multipage_metadata(
    metadata_pages: Sequence[AcquisitionMetadata] | Sequence[Sequence[AcquisitionMetadata]] | None,
    *,
    batch_size: int,
    num_pages: int,
) -> list[list[AcquisitionMetadata]]:
    if metadata_pages is None:
        base = _default_multipage_metadata(num_pages)
        return [list(base) for _ in range(batch_size)]
    seq = list(metadata_pages)
    if not seq:
        raise ValueError("metadata_pages cannot be empty")
    if isinstance(seq[0], AcquisitionMetadata):
        flat = seq  # type: ignore[assignment]
        if len(flat) == num_pages:
            return [list(flat) for _ in range(batch_size)]
        if len(flat) == batch_size * num_pages:
            return [list(flat[b * num_pages : (b + 1) * num_pages]) for b in range(batch_size)]
        raise ValueError(f"1D metadata_pages length {len(flat)} incompatible with (B={batch_size}, P={num_pages})")
    grid = [list(row) for row in seq]  # type: ignore[arg-type]
    if len(grid) != batch_size:
        raise ValueError(f"metadata_pages batch len {len(grid)} != {batch_size}")
    for b_idx, row in enumerate(grid):
        if len(row) != num_pages:
            raise ValueError(f"metadata_pages[{b_idx}] page len {len(row)} != {num_pages}")
    return grid


def compute_multipage_sample_ownership(metadata_pages: Sequence[AcquisitionMetadata]) -> dict[str, Any]:
    """Compute earliest-page sample ownership intervals across multi-page AcquisitionMetadata."""
    pages = list(metadata_pages)
    if not pages:
        return {
            "num_pages": 0,
            "window_start": 0,
            "window_end": 0,
            "unique_valid_samples": 0,
            "gaps": [],
            "intervals": [],
        }

    covered_until: int | None = None
    prev_valid_s0: int | None = None
    intervals: list[dict[str, Any]] = []
    gaps: list[tuple[int, int]] = []
    unique_total = 0
    window_start: int | None = None
    window_end: int | None = None

    for p_idx, m in enumerate(pages):
        s0 = int(m.start_sample_offset)
        valid = max(0, min(PAGE_SAMPLES, int(m.valid_samples)))
        s1 = s0 + valid
        if valid == 0:
            intervals.append(
                {
                    "page_list_index": p_idx,
                    "page_index": int(m.page_index),
                    "page_start": s0,
                    "page_end": s0,
                    "owned_start": s0,
                    "owned_end": s0,
                    "local_owned_start": 0,
                    "local_owned_end": 0,
                    "is_padding_page": True,
                }
            )
            continue

        if s0 < 0:
            raise ValueError(f"start_sample_offset must be non-negative on valid page {p_idx}, got {s0}")
        if prev_valid_s0 is not None and s0 < prev_valid_s0:
            raise ValueError(
                f"Valid pages must have non-descending start_sample_offset: page {p_idx} has {s0} < {prev_valid_s0}"
            )
        prev_valid_s0 = s0

        window_start = s0 if window_start is None else min(window_start, s0)
        window_end = s1 if window_end is None else max(window_end, s1)
        if covered_until is not None and s0 > covered_until:
            gaps.append((covered_until, s0))
        owned_start = s0 if covered_until is None else max(s0, covered_until)
        owned_end = max(owned_start, s1)
        local_owned_start = owned_start - s0
        local_owned_end = owned_end - s0
        unique_total += owned_end - owned_start
        covered_until = s1 if covered_until is None else max(covered_until, s1)

        intervals.append(
            {
                "page_list_index": p_idx,
                "page_index": int(m.page_index),
                "page_start": s0,
                "page_end": s1,
                "owned_start": owned_start,
                "owned_end": owned_end,
                "local_owned_start": local_owned_start,
                "local_owned_end": local_owned_end,
                "is_padding_page": False,
            }
        )

    return {
        "num_pages": len(pages),
        "window_start": 0 if window_start is None else window_start,
        "window_end": 0 if window_end is None else window_end,
        "unique_valid_samples": unique_total,
        "gaps": gaps,
        "intervals": intervals,
    }


def declare_window_scope(metadata_pages: Sequence[AcquisitionMetadata]) -> dict[str, Any]:
    """Declare exact half-open recording intervals, gaps, and whether whole-record scope is valid (Astra Q5)."""
    own = compute_multipage_sample_ownership(metadata_pages)
    valid_pages = [m for m in metadata_pages if int(m.valid_samples) > 0]
    raw_spans = sorted(
        (int(m.start_sample_offset), int(m.start_sample_offset) + max(0, min(PAGE_SAMPLES, int(m.valid_samples))))
        for m in valid_pages
    )
    merged: list[tuple[int, int]] = []
    for s0, s1 in raw_spans:
        if not merged or s0 > merged[-1][1]:
            merged.append((s0, s1))
        else:
            merged[-1] = (merged[-1][0], max(merged[-1][1], s1))
    gaps = [(merged[i][1], merged[i + 1][0]) for i in range(len(merged) - 1) if merged[i + 1][0] > merged[i][1]]
    whole_record_permitted = bool(
        valid_pages
        and int(valid_pages[0].start_sample_offset) == 0
        and bool(valid_pages[-1].is_last_page)
        and len(gaps) == 0
        and not any(bool(m.has_gap) for m in valid_pages)
        and len(valid_pages) == int(valid_pages[-1].total_pages)
    )
    return {
        "scope": "window",
        "window_start": own["window_start"],
        "window_end": own["window_end"],
        "intervals": merged,
        "gaps": gaps,
        "unique_valid_samples": own["unique_valid_samples"],
        "whole_record_permitted": whole_record_permitted,
    }


def build_multipage_token_valid_mask(
    metadata_pages: Sequence[AcquisitionMetadata] | Sequence[Sequence[AcquisitionMetadata]],
    *,
    page_valid_mask: torch.Tensor | None = None,
    device: torch.device | str = "cpu",
) -> torch.Tensor:
    """Build Bool[B, 92 * P] token-validity mask marking padded/empty pages invalid."""
    seq = list(metadata_pages)
    if not seq:
        raise ValueError("metadata_pages cannot be empty")
    if isinstance(seq[0], AcquisitionMetadata):
        grid: list[list[AcquisitionMetadata]] = [seq]  # type: ignore[list-item]
    else:
        grid = [list(row) for row in seq]  # type: ignore[arg-type]

    bsz = len(grid)
    num_pages = len(grid[0])
    if num_pages < 1:
        raise ValueError("Each batch element must have at least 1 page")
    for b_idx, row in enumerate(grid):
        if len(row) != num_pages:
            raise ValueError(f"Inconsistent page count in row {b_idx}: {len(row)} != {num_pages}")

    dev = torch.device(device)
    p_valid = torch.tensor(
        [[int(m.valid_samples) > 0 for m in row] for row in grid],
        dtype=torch.bool,
        device=dev,
    )
    if page_valid_mask is not None:
        pvm = torch.as_tensor(page_valid_mask, dtype=torch.bool, device=dev)
        if pvm.ndim == 1 and bsz == 1 and pvm.shape[0] == num_pages:
            pvm = pvm.unsqueeze(0)
        if pvm.shape != (bsz, num_pages):
            raise ValueError(f"page_valid_mask shape {tuple(pvm.shape)} != ({bsz}, {num_pages})")
        p_valid = p_valid & pvm
    return p_valid.unsqueeze(-1).expand(bsz, num_pages, TOTAL_PAGE_TOKENS).reshape(bsz, num_pages * TOTAL_PAGE_TOKENS)


def stitch_reconstructed_pages(
    recon_pages: torch.Tensor,
    metadata_pages: Sequence[AcquisitionMetadata],
) -> tuple[torch.Tensor, torch.Tensor]:
    """Stitch reconstructed [..., P, 8192] pages into a window-relative buffer using earliest-page ownership.

    Returns ``(stitched_iq, sample_valid_mask)`` where gaps and tail padding have ``sample_valid_mask == False``
    and value ``0 + 0j``.
    """
    squeeze_batch = False
    if recon_pages.ndim == 2:
        rp = recon_pages.unsqueeze(0)
        squeeze_batch = True
    elif recon_pages.ndim == 3:
        rp = recon_pages
    else:
        raise ValueError(f"Expected 2D (P, 8192) or 3D (B, P, 8192) recon_pages, got {tuple(recon_pages.shape)}")

    bsz, num_pages, page_len = rp.shape
    if page_len != PAGE_SAMPLES:
        raise ValueError(f"Expected page_len={PAGE_SAMPLES}, got {page_len}")
    metas = list(metadata_pages)
    if len(metas) != num_pages:
        raise ValueError(f"metadata_pages len {len(metas)} != num_pages {num_pages}")

    own = compute_multipage_sample_ownership(metas)
    w0 = int(own["window_start"])
    w1 = int(own["window_end"])
    span = max(0, w1 - w0)
    dev = rp.device
    stitched = torch.zeros((bsz, span), dtype=torch.complex64, device=dev)
    mask = torch.zeros((span,), dtype=torch.bool, device=dev)

    for iv in own["intervals"]:
        if iv["is_padding_page"]:
            continue
        p_idx = int(iv["page_list_index"])
        loc0 = int(iv["local_owned_start"])
        loc1 = int(iv["local_owned_end"])
        if loc1 <= loc0:
            continue
        dst0 = int(iv["owned_start"]) - w0
        dst1 = int(iv["owned_end"]) - w0
        stitched[:, dst0:dst1] = rp[:, p_idx, loc0:loc1].to(dtype=torch.complex64)
        mask[dst0:dst1] = True

    if squeeze_batch:
        return stitched[0], mask
    return stitched, mask


ReversibleIQFrontend.stitch_reconstructed_pages = staticmethod(stitch_reconstructed_pages)  # type: ignore[attr-defined]


# ---------------------------------------------------------------------------
# Typed CSI Layout (explicitly separate from raw I/Q time axis)
# ---------------------------------------------------------------------------
CSI_FIXED_SUBCARRIERS: int = 64  # zero-padded with explicit valid-subcarrier mask
CSI_TOKEN_IN_DIM: int = 2 * CSI_FIXED_SUBCARRIERS + 1 + 36 + 16 + 12  # 193


@dataclass(frozen=True)
class CSIMetadata:
    """Allowlisted typed CSI coordinate metadata (antenna, subcarrier, phase-reference scope)."""

    num_antennas: int
    num_subcarriers: int
    num_packets: int
    bandwidth_hz: float | None = None
    subcarrier_spacing_hz: float | None = None
    center_freq_hz: float | None = None
    phase_reference_calibrated: bool = False
    relative_packet_times_s: tuple[float, ...] | None = None
    antenna_indices: tuple[int, ...] | None = None

    def to_allowlist_dict(self) -> dict[str, Any]:
        return {
            "num_antennas": int(self.num_antennas),
            "num_subcarriers": int(self.num_subcarriers),
            "num_packets": int(self.num_packets),
            "bandwidth_hz": None if self.bandwidth_hz is None else float(self.bandwidth_hz),
            "subcarrier_spacing_hz": None if self.subcarrier_spacing_hz is None else float(self.subcarrier_spacing_hz),
            "center_freq_hz": None if self.center_freq_hz is None else float(self.center_freq_hz),
            "phase_reference_calibrated": bool(self.phase_reference_calibrated),
            "relative_packet_times_s": None
            if self.relative_packet_times_s is None
            else [float(t) for t in self.relative_packet_times_s],
            "antenna_indices": None
            if self.antenna_indices is None
            else [int(a) for a in self.antenna_indices],
        }


class TypedCSIEncoder(nn.Module):
    """Typed complex CSI encoder preserving per-packet/per-antenna gains & cross-subcarrier coherence.

    Explicitly separates packet-time, antenna, and subcarrier axes (never treating subcarrier indices
    as raw I/Q time samples) and preserves independent per-antenna/per-packet local gain (honoring
    dec05-wiar-gain-ceiling).
    """

    def __init__(
        self,
        hidden_size: int = 2560,
        *,
        max_time_tokens: int = 16,
        beta_init: float = 1.0,
        learn_beta: bool = True,
        seed: int = 14501,
    ) -> None:
        super().__init__()
        self.hidden_size = int(hidden_size)
        self.max_time_tokens = int(max_time_tokens)
        self.csi_proj = OrthogonalIsometricLinear(
            CSI_TOKEN_IN_DIM, self.hidden_size, beta_init=beta_init, learn_beta=learn_beta, seed=seed
        )

    def encode_csi_tensor(
        self,
        csi: np.ndarray | torch.Tensor,
        meta: CSIMetadata,
        *,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        """Encode complex CSI tensor of shape (T_packets, N_ant, N_sub) -> (1, T_out * N_ant, hidden_size)."""
        dev = self.csi_proj.log_beta.device
        if isinstance(csi, np.ndarray):
            t = torch.from_numpy(csi.astype(np.complex64, copy=False)).to(device=dev)
        else:
            t = csi.to(device=dev, dtype=torch.complex64)
        if t.ndim != 3:
            raise ValueError(f"Expected 3D CSI tensor (T, N_ant, N_sub), got shape {tuple(t.shape)}")
        t_len, n_ant, n_sub = t.shape
        if n_sub > CSI_FIXED_SUBCARRIERS:
            # Uniformly stride-select or require caller chunking; slice cleanly to CSI_FIXED_SUBCARRIERS
            idx_s = torch.linspace(0, n_sub - 1, CSI_FIXED_SUBCARRIERS, device=dev).long()
            t = t[:, :, idx_s]
            eff_sub = CSI_FIXED_SUBCARRIERS
        else:
            eff_sub = n_sub

        # Subsample packet timeline uniformly up to max_time_tokens
        if t_len > self.max_time_tokens:
            idx_t = torch.linspace(0, t_len - 1, self.max_time_tokens, device=dev).long()
            t = t[idx_t]
        t_out = t.shape[0]

        padded = torch.zeros((t_out, n_ant, CSI_FIXED_SUBCARRIERS), dtype=torch.complex64, device=dev)
        padded[:, :, :eff_sub] = t

        mag = torch.abs(padded)
        a_ta = mag.amax(dim=-1)  # (T_out, N_ant): independent local gain per (packet, antenna)!
        safe_a = torch.where(a_ta > 0.0, a_ta, torch.ones_like(a_ta)).unsqueeze(-1)
        safe_mag = torch.where(mag > 0.0, mag, torch.ones_like(mag))
        unit_ph = torch.where(mag > 0.0, padded / safe_mag, torch.zeros_like(padded))
        u = unit_ph * (torch.asinh(COMPAND_KAPPA * (mag / safe_a)) / ASINH_KAPPA)
        v = torch.cat([u.real, u.imag], dim=-1) / math.sqrt(float(2 * CSI_FIXED_SUBCARRIERS))
        v_lift = sphere_lift_unit(v, max_sq_norm=1.0)  # (T_out, N_ant, 129)

        log_a = torch.where(a_ta > 0.0, torch.log10(a_ta.clamp(min=1e-30)), torch.full_like(a_ta, RAW_GAIN_MIN))
        gain_psi = encode_c1_paired_scalar(log_a, RAW_GAIN_MIN, RAW_GAIN_MAX, RAW_GAIN_KNOTS)  # (T_out, N_ant, 36)

        # Cross-subcarrier complex lag coherence (C5) across 4 fixed subcarrier quarters -> 4 * 3 = 12 dims + valid(4) = 16 dims
        coh_parts: list[torch.Tensor] = []
        q_w = max(1, eff_sub // 4)
        for q_idx in range(4):
            s0 = min(q_idx * q_w, max(0, eff_sub - 2))
            s1 = min((q_idx + 1) * q_w, eff_sub)
            if s1 - s0 >= 2:
                sl = padded[:, :, s0:s1]
                prod = (sl[:, :, 1:] * torch.conj(sl[:, :, :-1])).sum(dim=-1)
                p0 = (sl[:, :, :-1].real.pow(2) + sl[:, :, :-1].imag.pow(2)).sum(dim=-1)
                p1 = (sl[:, :, 1:].real.pow(2) + sl[:, :, 1:].imag.pow(2)).sum(dim=-1)
                g = prod / torch.sqrt((p0 * p1).clamp(min=1e-24))
                gv = torch.stack([g.real, g.imag], dim=-1)
                gv = gv / gv.norm(dim=-1, keepdim=True).clamp(min=1.0)
                coh_parts.append(sphere_lift_unit(gv, max_sq_norm=1.0))  # (T_out, N_ant, 3)
                coh_parts.append(((p0 * p1) > 1e-24).float().unsqueeze(-1))
            else:
                z2 = torch.zeros((t_out, n_ant, 2), dtype=torch.float32, device=dev)
                coh_parts.append(sphere_lift_unit(z2, max_sq_norm=1.0))
                coh_parts.append(torch.zeros((t_out, n_ant, 1), dtype=torch.float32, device=dev))
        coh_cat = torch.cat(coh_parts, dim=-1)  # (T_out, N_ant, 16)
        coh_norm = coh_cat / coh_cat.norm(dim=-1, keepdim=True).clamp(min=1e-12)

        # Coordinate/calibration header (12 dims = time_frac(K=2 -> 4) + ant_frac(K=2 -> 4) + sub_frac(2) + cal_bit(2))
        t_pos = torch.linspace(0.0, 1.0, t_out, device=dev).unsqueeze(1).expand(t_out, n_ant)
        a_pos = torch.linspace(0.0, 1.0, n_ant, device=dev).unsqueeze(0).expand(t_out, n_ant) if n_ant > 1 else torch.zeros((t_out, n_ant), device=dev)
        sub_f = torch.full((t_out, n_ant), float(eff_sub) / float(CSI_FIXED_SUBCARRIERS), device=dev)
        cal_f = torch.full((t_out, n_ant), 1.0 if meta.phase_reference_calibrated else 0.0, device=dev)
        hdr = torch.cat(
            [
                encode_c1_paired_scalar(t_pos, 0.0, 1.0, 2) * math.sqrt(0.30),
                encode_c1_paired_scalar(a_pos, 0.0, 1.0, 2) * math.sqrt(0.30),
                encode_c1_bit(sub_f) * math.sqrt(0.20),
                encode_c1_bit(cal_f) * math.sqrt(0.20),
            ],
            dim=-1,
        )  # (T_out, N_ant, 12), exact unit norm

        feats = torch.cat(
            [
                v_lift * math.sqrt(0.70),
                gain_psi * math.sqrt(0.15),
                coh_norm * math.sqrt(0.10),
                hdr * math.sqrt(0.05),
            ],
            dim=-1,
        ).reshape(1, t_out * n_ant, CSI_TOKEN_IN_DIM)
        emb = self.csi_proj(feats)
        if out_dtype is not None:
            emb = emb.to(dtype=out_dtype)
        return emb
