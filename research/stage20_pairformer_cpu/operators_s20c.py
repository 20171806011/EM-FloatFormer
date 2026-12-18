"""Stage 20C locked CPU/PyTorch computational graph: localization, 4 derotators, 4 graph arms, readouts.

Implements Contract EMFF-S20-21-A63-v1 Section 6.3 verbatim:
- CPU, batch=1, complex128/float64, eps=1e-12, zero training, zero validation tuning
- Upper-triangular Hermitian construction with explicit lower conjugate
- Shared localization (F) vs known-window slicing (K)
- 4 locked derotators: RAW, LAG1, Q4, MF (with q in {+1,-1}, 8W FFT + 4 safeguarded Newton steps,
  score contrast b, curvature diagnostic kappa, unflipped original c for g^h)
- 4 locked graph arms on identical support M_ij = (both ends valid & den_h > eps & min_h |g^h_ij| >= 0.20):
  EDGE, SINGER (per-component D^{-1/2} G D^{-1/2} with eigengap & amplitude abstention),
  LOOP_ONLY (pure W_ijk = U_ij U_jk U_ki, abstains on formal readouts),
  EM2 (exact 2-layer message passing with d_k = 0.25/sqrt(W) + sum_j |G_kj|, alpha=0.65, RMS norm, C tracking)
- Unified readout: unit direction * |g^h|, reporting BOTH discrete star and continuous star across all 3 arms,
  plus standalone B0_phys on F and privileged non-competing oracle_exact_timing_cfo reference.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any, Literal, Sequence

import numpy as np
import torch

from .data_s20c import (
    BURST_LEN,
    HALF_BURST_LEN,
    HOP_LEN,
    LETTERS_4,
    MAX_SLOTS,
    PAGE_BLOCKS,
    PAGE_LEN,
    PAIR_INDICES_4,
    CompQuerySpec,
    adc_i16_to_c128,
    canonical_power_f64,
    canonicalize_complex64,
)

EPS: float = 1e-12
LOCALIZE_PSI_ABS_MIN: float = 0.04
LOCALIZE_PSI_REL_MIN: float = 0.20
SUPPORT_MIN_COH: float = 0.20
SINGER_EIGENGAP_MIN: float = 1e-8
SINGER_AMP_MIN: float = 1e-8
EM2_ALPHA: float = 0.65

DEROTATOR_NAMES: tuple[str, ...] = ("RAW", "LAG1", "Q4", "MF")
GRAPH_ARM_NAMES: tuple[str, ...] = ("EDGE", "SINGER", "LOOP_ONLY", "EM2")
TRIANGLES_4: tuple[tuple[int, int, int], ...] = ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))

STAR_LABELS: tuple[str, ...] = ("CLEAN", "S0", "S1", "S2", "S3")
STAR_SIGNS: tuple[tuple[int, int, int, int], ...] = (
    (+1, +1, +1, +1),
    (-1, +1, +1, +1),
    (+1, -1, +1, +1),
    (+1, +1, -1, +1),
    (+1, +1, +1, -1),
)
_STAR_EDGE_SETS: dict[str, frozenset[tuple[int, int]]] = {
    "CLEAN": frozenset(),
    **{
        f"S{j}": frozenset((min(j, k), max(j, k)) for k in range(4) if k != j)
        for j in range(4)
    },
}

# Precomputed read-only constant index tables (zero mutable state)
_PAIR_I = torch.tensor([p[0] for p in PAIR_INDICES_4], dtype=torch.long)
_PAIR_J = torch.tensor([p[1] for p in PAIR_INDICES_4], dtype=torch.long)
_EYE4_BOOL = torch.eye(MAX_SLOTS, dtype=torch.bool)
_TRIU4_MASK = torch.triu(torch.ones((MAX_SLOTS, MAX_SLOTS), dtype=torch.bool), diagonal=1)

_TAU_CACHE: dict[int, tuple[torch.Tensor, torch.Tensor]] = {}
_FFTFREQ_CACHE: dict[int, torch.Tensor] = {}
_FAR_MASK_CACHE: dict[tuple[int, int], tuple[torch.Tensor, torch.Tensor]] = {}


def _get_tau(W: int) -> tuple[torch.Tensor, torch.Tensor]:
    cached = _TAU_CACHE.get(W)
    if cached is None:
        tau = torch.arange(W, dtype=torch.float64) - 0.5 * float(W - 1)
        cached = (tau, tau * tau)
        _TAU_CACHE[W] = cached
    return cached


def _get_fftfreqs(n_fft: int) -> torch.Tensor:
    cached = _FFTFREQ_CACHE.get(n_fft)
    if cached is None:
        cached = wrap_neg_pi_to_pi_torch(2.0 * math.pi * torch.fft.fftfreq(n_fft, dtype=torch.float64))
        _FFTFREQ_CACHE[n_fft] = cached
    return cached


def _get_far_mask_and_grid(M: int, min_sep: int) -> tuple[torch.Tensor, torch.Tensor]:
    key = (M, min_sep)
    cached = _FAR_MASK_CACHE.get(key)
    if cached is None:
        idx = torch.arange(M, dtype=torch.int64)
        far_mask = ((idx.unsqueeze(0) - idx.unsqueeze(1)).abs() >= min_sep).to(dtype=torch.float64)
        m_grid = idx.to(dtype=torch.float64)
        cached = (far_mask, m_grid)
        _FAR_MASK_CACHE[key] = cached
    return cached


# =============================================================================
# 0. Math & Hermitian Utilities
# =============================================================================


def wrap_neg_pi_to_pi_np(x: np.ndarray | float) -> np.ndarray | float:
    """Wrap angle(s) strictly into [-pi, pi)."""
    return ((x + math.pi) % (2.0 * math.pi)) - math.pi


def wrap_neg_pi_to_pi_torch(x: torch.Tensor) -> torch.Tensor:
    """Wrap angle tensor strictly into [-pi, pi)."""
    return torch.remainder(x + math.pi, 2.0 * math.pi) - math.pi


def circular_abs_error(est: float, truth: float) -> float:
    """Absolute circular angle error in [0, pi]."""
    return abs(float(wrap_neg_pi_to_pi_np(float(est) - float(truth))))


def enforce_upper_hermitian(mat: torch.Tensor, *, zero_diag: bool = True) -> torch.Tensor:
    """Construct exact Hermitian matrix from upper triangle with explicit lower conjugate."""
    upper = torch.triu(mat, diagonal=1)
    out = upper + torch.conj(upper.transpose(-1, -2))
    if not zero_diag:
        diag = torch.diagonal(mat, dim1=-2, dim2=-1).real.to(mat.dtype)
        out = out + torch.diag_embed(diag)
    return out


def _as_batch_c128(x_iq: torch.Tensor | np.ndarray) -> torch.Tensor:
    if isinstance(x_iq, torch.Tensor):
        t = x_iq.to(device="cpu", dtype=torch.complex128)
    else:
        t = torch.from_numpy(np.asarray(x_iq, dtype=np.complex128))
    if t.ndim == 1:
        t = t.unsqueeze(0)
    if t.ndim != 2:
        raise ValueError(f"Expected 1D or 2D [B, T] waveform, got shape={tuple(t.shape)}")
    return t.contiguous()


# =============================================================================
# 1. Shared Localization (F) & Known-Window Slicing (K) (Section 6.3)
# =============================================================================


@dataclass
class LocalizationResult:
    mode: Literal["F", "K"]
    window_len: int
    hop_len: int
    frames: torch.Tensor        # [B, M, W] complex128
    pooled: torch.Tensor        # [B, 4, W] complex128
    assign_A: torch.Tensor      # [B, 4, M] float64
    slot_valid: np.ndarray      # [B, 4] bool
    slot_centers: np.ndarray    # [B, 4] int64 (frame indices; -1 if invalid)
    slot_sample_starts: np.ndarray  # [B, 4] int64 (sample indices; -1 if invalid)
    slot_conf: np.ndarray       # [B, 4] float64 (psi / (max_psi + eps))
    slot_peak_s: np.ndarray     # [B, 4] float64 (s value at peak)
    psi: torch.Tensor           # [B, M] float64
    energy: torch.Tensor        # [B, M] float64
    score_s: torch.Tensor       # [B, M] float64
    C0: torch.Tensor            # [B, M, M] complex128
    C1: torch.Tensor            # [B, M, M] complex128


def compute_half_correlations_time(
    frames: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Unnormalized half-window correlations C^h_mn = sum conj(x_m) x_n / (W/2), exact upper-tri Hermitian."""
    W = int(frames.shape[-1])
    half = W // 2
    f0 = frames[..., :half]
    f1 = frames[..., half : 2 * half]
    inv_half = 1.0 / float(half)
    c0_raw = torch.matmul(torch.conj(f0), f0.transpose(-1, -2)) * inv_half
    c1_raw = torch.matmul(torch.conj(f1), f1.transpose(-1, -2)) * inv_half
    return enforce_upper_hermitian(c0_raw, zero_diag=False), enforce_upper_hermitian(c1_raw, zero_diag=False)


def audit_parseval_dft_equivalence(frames: torch.Tensor) -> float:
    """Audit Parseval equivalence between time-domain C^h and orthonormal DFT C^h (max abs diff)."""
    W = int(frames.shape[-1])
    half = W // 2
    c0_t, c1_t = compute_half_correlations_time(frames)
    f0_dft = torch.fft.fft(frames[..., :half], dim=-1, norm="ortho")
    f1_dft = torch.fft.fft(frames[..., half : 2 * half], dim=-1, norm="ortho")
    c0_f = enforce_upper_hermitian(
        torch.matmul(torch.conj(f0_dft), f0_dft.transpose(-1, -2)) / float(half),
        zero_diag=False,
    )
    c1_f = enforce_upper_hermitian(
        torch.matmul(torch.conj(f1_dft), f1_dft.transpose(-1, -2)) / float(half),
        zero_diag=False,
    )
    return max(float((c0_t - c0_f).abs().max().item()), float((c1_t - c1_f).abs().max().item()))


@torch.no_grad()
def localize_full_page(
    x_iq: torch.Tensor | np.ndarray,
    *,
    window_len: int = BURST_LEN,
    hop_len: int = HOP_LEN,
    min_sep_frames: int | None = None,
    eps: float = EPS,
) -> LocalizationResult:
    """Locked Section 6.3 shared full-page (F) localizer with explicit quality gate and soft pooling."""
    xb = _as_batch_c128(x_iq)
    B = int(xb.shape[0])
    W = int(window_len)
    H = int(hop_len)
    min_sep = max(2, W // (2 * H)) if min_sep_frames is None else int(min_sep_frames)

    frames = xb.unfold(dimension=-1, size=W, step=H).contiguous()  # [B, M, W]
    M = int(frames.shape[1])

    c0, c1 = compute_half_correlations_time(frames)
    far_mask, m_grid = _get_far_mask_and_grid(M, min_sep)

    mag2_0 = c0.real.square() + c0.imag.square()
    mag2_1 = c1.real.square() + c1.imag.square()
    psi = ((mag2_0 * mag2_1) * far_mask.unsqueeze(0)).sum(dim=-1)  # [B, M]
    energy = (frames.real.square() + frames.imag.square()).mean(dim=-1)  # [B, M]

    max_psi = psi.amax(dim=-1, keepdim=True)
    max_e = energy.amax(dim=-1, keepdim=True)
    score_s = psi / (max_psi + eps) + 0.005 * energy / (max_e + eps)

    assign_A = torch.zeros((B, MAX_SLOTS, M), dtype=torch.float64)
    slot_valid = np.zeros((B, MAX_SLOTS), dtype=bool)
    slot_centers = np.full((B, MAX_SLOTS), -1, dtype=np.int64)
    slot_sample_starts = np.full((B, MAX_SLOTS), -1, dtype=np.int64)
    slot_conf = np.zeros((B, MAX_SLOTS), dtype=np.float64)
    slot_peak_s = np.zeros((B, MAX_SLOTS), dtype=np.float64)

    log_s = 0.5 * torch.log(score_s.clamp_min(eps))
    s_all = score_s.numpy()
    psi_all = psi.numpy()

    for b in range(B):
        s_np = s_all[b]
        psi_np = psi_all[b]
        mp = float(np.max(psi_np)) if M > 0 else 0.0

        # Vectorized local peaks: s_m > s_{m-1} and s_m >= s_{m+1} (missing neighbor = -inf)
        left_ok = np.empty(M, dtype=bool)
        right_ok = np.empty(M, dtype=bool)
        left_ok[0] = True
        left_ok[1:] = s_np[1:] > s_np[:-1]
        right_ok[-1] = True
        right_ok[:-1] = s_np[:-1] >= s_np[1:]
        qual = left_ok & right_ok & (psi_np >= LOCALIZE_PSI_ABS_MIN) & (psi_np >= LOCALIZE_PSI_REL_MIN * mp)
        cand_idx = np.flatnonzero(qual)
        if cand_idx.size > 0:
            # Descending by s, ties broken by earlier index m
            order = sorted(cand_idx.tolist(), key=lambda m: (-float(s_np[m]), int(m)))
            picked: list[int] = []
            for m in order:
                if all(abs(m - p) >= min_sep for p in picked):
                    picked.append(m)
                    if len(picked) == MAX_SLOTS:
                        break
            picked.sort()
            k_p = len(picked)
            c_t = torch.tensor(picked, dtype=torch.float64).unsqueeze(1)  # [k_p, 1]
            logits = -12.0 * (m_grid.unsqueeze(0) - c_t).square() + log_s[b].unsqueeze(0)
            assign_A[b, :k_p] = torch.softmax(logits, dim=-1)
            for slot_i, c_idx in enumerate(picked):
                slot_valid[b, slot_i] = True
                slot_centers[b, slot_i] = int(c_idx)
                slot_sample_starts[b, slot_i] = int(c_idx) * H
                slot_conf[b, slot_i] = float(psi_np[c_idx] / (mp + eps))
                slot_peak_s[b, slot_i] = float(s_np[c_idx])

    pooled = torch.matmul(assign_A.to(dtype=torch.complex128), frames)
    return LocalizationResult(
        mode="F",
        window_len=W,
        hop_len=H,
        frames=frames,
        pooled=pooled,
        assign_A=assign_A,
        slot_valid=slot_valid,
        slot_centers=slot_centers,
        slot_sample_starts=slot_sample_starts,
        slot_conf=slot_conf,
        slot_peak_s=slot_peak_s,
        psi=psi,
        energy=energy,
        score_s=score_s,
        C0=c0,
        C1=c1,
    )


@torch.no_grad()
def slice_known_windows(
    x_iq: torch.Tensor | np.ndarray,
    known_starts: Sequence[int],
    *,
    window_len: int = BURST_LEN,
    hop_len: int = HOP_LEN,
    starts_in_samples: bool = False,
) -> LocalizationResult:
    """Known-window (K) slicing given true starts (no phase/CFO given)."""
    xb = _as_batch_c128(x_iq)
    B, T = int(xb.shape[0]), int(xb.shape[1])
    W = int(window_len)
    H = int(hop_len)
    pooled = torch.zeros((B, MAX_SLOTS, W), dtype=torch.complex128)
    slot_valid = np.zeros((B, MAX_SLOTS), dtype=bool)
    slot_centers = np.full((B, MAX_SLOTS), -1, dtype=np.int64)
    slot_sample_starts = np.full((B, MAX_SLOTS), -1, dtype=np.int64)
    slot_conf = np.zeros((B, MAX_SLOTS), dtype=np.float64)
    slot_peak_s = np.zeros((B, MAX_SLOTS), dtype=np.float64)

    for slot_i, st in enumerate(list(known_starts)[:MAX_SLOTS]):
        off = int(st) if starts_in_samples else int(st) * H
        if off < 0 or off + W > T:
            raise ValueError(f"Known window [{off}, {off + W}) out of bounds for T={T}")
        pooled[:, slot_i, :] = xb[:, off : off + W]
        slot_valid[:, slot_i] = True
        slot_sample_starts[:, slot_i] = off
        slot_centers[:, slot_i] = off // H if off % H == 0 else -1
        slot_conf[:, slot_i] = 1.0
        slot_peak_s[:, slot_i] = 1.0

    M = max(1, (T - W) // H + 1)
    return LocalizationResult(
        mode="K",
        window_len=W,
        hop_len=H,
        frames=torch.zeros((B, 0, W), dtype=torch.complex128),
        pooled=pooled,
        assign_A=torch.zeros((B, MAX_SLOTS, M), dtype=torch.float64),
        slot_valid=slot_valid,
        slot_centers=slot_centers,
        slot_sample_starts=slot_sample_starts,
        slot_conf=slot_conf,
        slot_peak_s=slot_peak_s,
        psi=torch.zeros((B, M), dtype=torch.float64),
        energy=torch.zeros((B, M), dtype=torch.float64),
        score_s=torch.zeros((B, M), dtype=torch.float64),
        C0=torch.zeros((B, 0, 0), dtype=torch.complex128),
        C1=torch.zeros((B, 0, 0), dtype=torch.complex128),
    )


# =============================================================================
# 2. Four Locked Derotators: RAW, LAG1, Q4, MF (Section 6.3)
# =============================================================================


@dataclass
class DerotationResult:
    name: Literal["RAW", "LAG1", "Q4", "MF"]
    nu: torch.Tensor            # [B, 4, 4] float64 antisymmetric relative CFO
    g_full: torch.Tensor        # [B, 4, 4] complex128 Hermitian diag=0
    g_h0: torch.Tensor          # [B, 4, 4] complex128 Hermitian diag=0
    g_h1: torch.Tensor          # [B, 4, 4] complex128 Hermitian diag=0
    den_full: torch.Tensor      # [B, 4, 4] float64
    den_h0: torch.Tensor        # [B, 4, 4] float64
    den_h1: torch.Tensor        # [B, 4, 4] float64
    pair_derot_valid: torch.Tensor  # [B, 4, 4] bool symmetric diag=False
    support_M: torch.Tensor     # [B, 4, 4] bool symmetric diag=False
    mf_b: torch.Tensor | None = None        # [B, 4, 4] float64 symmetric (MF only)
    mf_q_branch: torch.Tensor | None = None # [B, 4, 4] int64 (+1 or -1, MF only)
    kappa: torch.Tensor | None = None       # [B, 4, 4] complex128 Hermitian (MF only)
    slot_omega: torch.Tensor | None = None  # [B, 4] float64 (LAG1/Q4)
    slot_omega_valid: torch.Tensor | None = None  # [B, 4] bool (LAG1/Q4)


@torch.no_grad()
def _fft_newton_peak_batch(
    seqs: torch.Tensor,
    *,
    n_fft_mult: int = 8,
    newton_steps: int = 4,
    eps: float = EPS,
) -> tuple[torch.Tensor, torch.Tensor]:
    """8W FFT + 4 safeguarded Newton steps maximizing J(nu) = |sum seq[t] exp(-i nu tau[t])|^2."""
    N, W = int(seqs.shape[0]), int(seqs.shape[1])
    if N == 0:
        return torch.zeros((0,), dtype=torch.float64), torch.zeros((0,), dtype=torch.float64)
    n_fft = int(n_fft_mult) * W
    tau, tau2 = _get_tau(W)
    freqs = _get_fftfreqs(n_fft)
    max_step = math.pi / float(n_fft)

    spec = torch.fft.fft(seqs, n=n_fft, dim=-1)
    pow_spec = spec.real.square() + spec.imag.square()
    k_max = torch.argmax(pow_spec, dim=-1)
    nu = freqs[k_max].clone()

    tau_row = tau.unsqueeze(0)
    tau2_row = tau2.unsqueeze(0)

    def _eval_j(nu_vec: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        ph = -nu_vec.unsqueeze(-1) * tau_row
        se = seqs * torch.complex(torch.cos(ph), torch.sin(ph))
        s0 = se.sum(dim=-1)
        return se, s0, s0.real.square() + s0.imag.square()

    se, s0, j_cur = _eval_j(nu)
    neg_one = torch.tensor(-1.0, dtype=torch.float64)
    zero_f = torch.tensor(0.0, dtype=torch.float64)

    for _ in range(int(newton_steps)):
        s1 = (-1j * tau_row * se).sum(dim=-1)
        s2 = (-tau2_row * se).sum(dim=-1)
        j1 = 2.0 * (s0.real * s1.real + s0.imag * s1.imag)
        j2 = 2.0 * ((s1.real.square() + s1.imag.square()) + (s0.real * s2.real + s0.imag * s2.imag))

        good_curv = j2 < -eps
        safe_j2 = torch.where(good_curv, j2, neg_one)
        step = torch.where(good_curv, torch.clamp(j1 / safe_j2, -max_step, max_step), zero_f)
        nu_cand = wrap_neg_pi_to_pi_torch(nu - step)
        se_cand, s0_cand, j_cand = _eval_j(nu_cand)

        accept = good_curv & (j_cand >= j_cur)
        nu = torch.where(accept, nu_cand, nu)
        j_cur = torch.where(accept, j_cand, j_cur)
        s0 = torch.where(accept, s0_cand, s0)
        se = torch.where(accept.unsqueeze(-1), se_cand, se)

    return nu, j_cur


@torch.no_grad()
def estimate_slot_lag1(
    pooled: torch.Tensor,
    slot_valid: np.ndarray,
    *,
    eps: float = EPS,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Per-slot lag-1 CFO estimator: arg sum conj(F_t) F_{t+1} wrapped to [-pi, pi)."""
    prod = torch.conj(pooled[..., :-1]) * pooled[..., 1:]
    s = prod.sum(dim=-1)
    mag = torch.sqrt(s.real.square() + s.imag.square())
    sv_t = torch.from_numpy(np.asarray(slot_valid, dtype=bool))
    ok = sv_t & (mag > eps)
    ang = wrap_neg_pi_to_pi_torch(torch.atan2(s.imag, s.real))
    omega = torch.where(ok, ang, torch.zeros_like(ang))
    return omega, ok


@torch.no_grad()
def estimate_slot_q4(
    pooled: torch.Tensor,
    slot_valid: np.ndarray,
    *,
    eps: float = EPS,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Per-slot Q4 CFO estimator: F^4 -> 8W FFT + 4 safeguarded Newton steps -> wrap / 4."""
    B, K, _ = pooled.shape
    omega = torch.zeros((B, K), dtype=torch.float64)
    valid = torch.zeros((B, K), dtype=torch.bool)
    y4 = pooled.pow(4)
    e4 = (y4.real.square() + y4.imag.square()).sum(dim=-1)
    sv_t = torch.from_numpy(np.asarray(slot_valid, dtype=bool))
    ok = sv_t & (e4 > eps)

    idx_b, idx_k = torch.where(ok)
    if idx_b.numel() > 0:
        nu4, _ = _fft_newton_peak_batch(y4[idx_b, idx_k], n_fft_mult=8, newton_steps=4, eps=eps)
        omega[idx_b, idx_k] = wrap_neg_pi_to_pi_torch(nu4) * 0.25
        valid[idx_b, idx_k] = True
    return omega, valid


@torch.no_grad()
def _compute_pair_cross_and_dens(
    pooled: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """Vectorized upper-tri c_uv [B, 6, W] and half/full denominators [B, 4, 4]."""
    W = int(pooled.shape[-1])
    half = W // 2
    p2 = pooled.real.square() + pooled.imag.square()
    e0 = p2[..., :half].sum(dim=-1)
    e1 = p2[..., half : 2 * half].sum(dim=-1)
    ef = p2.sum(dim=-1)

    den0 = torch.sqrt((e0.unsqueeze(2) * e0.unsqueeze(1)).clamp_min(0.0))
    den1 = torch.sqrt((e1.unsqueeze(2) * e1.unsqueeze(1)).clamp_min(0.0))
    denf = torch.sqrt((ef.unsqueeze(2) * ef.unsqueeze(1)).clamp_min(0.0))

    c_pairs = torch.conj(pooled[:, _PAIR_I, :]) * pooled[:, _PAIR_J, :]  # [B, 6, W]
    return c_pairs, den0, den1, denf


@torch.no_grad()
def _build_derotation_from_nu(
    name: Literal["RAW", "LAG1", "Q4", "MF"],
    c_pairs: torch.Tensor,
    nu_pairs: torch.Tensor,
    pair_ok_pairs: torch.Tensor,
    den0: torch.Tensor,
    den1: torch.Tensor,
    denf: torch.Tensor,
    slot_valid: np.ndarray,
    *,
    eps: float = EPS,
    mf_b_pairs: torch.Tensor | None = None,
    mf_q_pairs: torch.Tensor | None = None,
    kappa_pairs: torch.Tensor | None = None,
    slot_omega: torch.Tensor | None = None,
    slot_omega_valid: torch.Tensor | None = None,
    apply_derot: bool = True,
) -> DerotationResult:
    """Vectorized upper-tri Hermitian assembly for g^0, g^1, g^full and support mask M."""
    B, _, W = c_pairs.shape
    half = W // 2
    tau, _ = _get_tau(W)

    if not apply_derot:
        c_derot = c_pairs
    else:
        ph = -nu_pairs.unsqueeze(-1) * tau.view(1, 1, W)
        c_derot = c_pairs * torch.complex(torch.cos(ph), torch.sin(ph))

    s0 = c_derot[..., :half].sum(dim=-1)         # [B, 6]
    s1 = c_derot[..., half : 2 * half].sum(dim=-1)
    sf = c_derot.sum(dim=-1)

    sv_t = torch.from_numpy(np.asarray(slot_valid, dtype=bool))
    ends_ok = sv_t[:, _PAIR_I] & sv_t[:, _PAIR_J] & pair_ok_pairs  # [B, 6]
    d0_p = den0[:, _PAIR_I, _PAIR_J]
    d1_p = den1[:, _PAIR_I, _PAIR_J]
    df_p = denf[:, _PAIR_I, _PAIR_J]
    both_den_ok = ends_ok & (d0_p > eps) & (d1_p > eps)
    full_den_ok = ends_ok & (df_p > eps)

    one_f = torch.tensor(1.0, dtype=torch.float64)
    zero_c = torch.tensor(0.0 + 0.0j, dtype=torch.complex128)
    v0 = torch.where(both_den_ok, s0 / torch.where(both_den_ok, d0_p, one_f), zero_c)
    v1 = torch.where(both_den_ok, s1 / torch.where(both_den_ok, d1_p, one_f), zero_c)
    vf = torch.where(full_den_ok, sf / torch.where(full_den_ok, df_p, one_f), zero_c)
    m_p = both_den_ok & (torch.minimum(v0.abs(), v1.abs()) >= SUPPORT_MIN_COH)

    g_h0 = torch.zeros((B, MAX_SLOTS, MAX_SLOTS), dtype=torch.complex128)
    g_h1 = torch.zeros((B, MAX_SLOTS, MAX_SLOTS), dtype=torch.complex128)
    g_full = torch.zeros((B, MAX_SLOTS, MAX_SLOTS), dtype=torch.complex128)
    nu_mat = torch.zeros((B, MAX_SLOTS, MAX_SLOTS), dtype=torch.float64)
    p_valid = torch.zeros((B, MAX_SLOTS, MAX_SLOTS), dtype=torch.bool)
    support_M = torch.zeros((B, MAX_SLOTS, MAX_SLOTS), dtype=torch.bool)

    g_h0[:, _PAIR_I, _PAIR_J] = v0
    g_h0[:, _PAIR_J, _PAIR_I] = torch.conj(v0)
    g_h1[:, _PAIR_I, _PAIR_J] = v1
    g_h1[:, _PAIR_J, _PAIR_I] = torch.conj(v1)
    g_full[:, _PAIR_I, _PAIR_J] = vf
    g_full[:, _PAIR_J, _PAIR_I] = torch.conj(vf)

    nu_masked = torch.where(ends_ok, nu_pairs, torch.zeros_like(nu_pairs))
    nu_mat[:, _PAIR_I, _PAIR_J] = nu_masked
    nu_mat[:, _PAIR_J, _PAIR_I] = -nu_masked

    p_valid[:, _PAIR_I, _PAIR_J] = both_den_ok
    p_valid[:, _PAIR_J, _PAIR_I] = both_den_ok
    support_M[:, _PAIR_I, _PAIR_J] = m_p
    support_M[:, _PAIR_J, _PAIR_I] = m_p

    mf_b = None
    mf_q = None
    kappa = None
    if mf_b_pairs is not None:
        mf_b = torch.zeros((B, MAX_SLOTS, MAX_SLOTS), dtype=torch.float64)
        b_m = torch.where(both_den_ok, mf_b_pairs, torch.zeros_like(mf_b_pairs))
        mf_b[:, _PAIR_I, _PAIR_J] = b_m
        mf_b[:, _PAIR_J, _PAIR_I] = b_m
    if mf_q_pairs is not None:
        mf_q = torch.ones((B, MAX_SLOTS, MAX_SLOTS), dtype=torch.int64)
        q_m = torch.where(both_den_ok, mf_q_pairs, torch.ones_like(mf_q_pairs))
        mf_q[:, _PAIR_I, _PAIR_J] = q_m
        mf_q[:, _PAIR_J, _PAIR_I] = q_m
    if kappa_pairs is not None:
        kappa = torch.zeros((B, MAX_SLOTS, MAX_SLOTS), dtype=torch.complex128)
        k_m = torch.where(both_den_ok, kappa_pairs, zero_c)
        kappa[:, _PAIR_I, _PAIR_J] = k_m
        kappa[:, _PAIR_J, _PAIR_I] = torch.conj(k_m)

    return DerotationResult(
        name=name,
        nu=nu_mat,
        g_full=g_full,
        g_h0=g_h0,
        g_h1=g_h1,
        den_full=denf,
        den_h0=den0,
        den_h1=den1,
        pair_derot_valid=p_valid,
        support_M=support_M,
        mf_b=mf_b,
        mf_q_branch=mf_q,
        kappa=kappa,
        slot_omega=slot_omega,
        slot_omega_valid=slot_omega_valid,
    )


@torch.no_grad()
def run_derotator(
    name: Literal["RAW", "LAG1", "Q4", "MF"],
    pooled: torch.Tensor,
    slot_valid: np.ndarray,
    *,
    eps: float = EPS,
    _precomputed: tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor] | None = None,
) -> DerotationResult:
    """Run one of the 4 locked Section 6.3 derotators on pooled [B, 4, W] slots."""
    B, _, W = pooled.shape
    half = W // 2
    c_pairs, den0, den1, denf = _compute_pair_cross_and_dens(pooled) if _precomputed is None else _precomputed

    if name == "RAW":
        nu_pairs = torch.zeros((B, 6), dtype=torch.float64)
        ok_pairs = torch.ones((B, 6), dtype=torch.bool)
        return _build_derotation_from_nu(
            "RAW", c_pairs, nu_pairs, ok_pairs, den0, den1, denf, slot_valid, eps=eps, apply_derot=False
        )

    if name == "LAG1":
        om, om_ok = estimate_slot_lag1(pooled, slot_valid, eps=eps)
        ok_pairs = om_ok[:, _PAIR_I] & om_ok[:, _PAIR_J]
        nu_pairs = wrap_neg_pi_to_pi_torch(om[:, _PAIR_J] - om[:, _PAIR_I])
        return _build_derotation_from_nu(
            "LAG1",
            c_pairs,
            nu_pairs,
            ok_pairs,
            den0,
            den1,
            denf,
            slot_valid,
            eps=eps,
            slot_omega=om,
            slot_omega_valid=om_ok,
        )

    if name == "Q4":
        om, om_ok = estimate_slot_q4(pooled, slot_valid, eps=eps)
        ok_pairs = om_ok[:, _PAIR_I] & om_ok[:, _PAIR_J]
        nu_pairs = wrap_neg_pi_to_pi_torch(om[:, _PAIR_J] - om[:, _PAIR_I])
        return _build_derotation_from_nu(
            "Q4",
            c_pairs,
            nu_pairs,
            ok_pairs,
            den0,
            den1,
            denf,
            slot_valid,
            eps=eps,
            slot_omega=om,
            slot_omega_valid=om_ok,
        )

    if name == "MF":
        sv_t = torch.from_numpy(np.asarray(slot_valid, dtype=bool))
        ok_pairs = sv_t[:, _PAIR_I] & sv_t[:, _PAIR_J] & (den0[:, _PAIR_I, _PAIR_J] > eps) & (den1[:, _PAIR_I, _PAIR_J] > eps)
        nu_pairs = torch.zeros((B, 6), dtype=torch.float64)
        b_pairs = torch.zeros((B, 6), dtype=torch.float64)
        q_pairs = torch.ones((B, 6), dtype=torch.int64)
        kappa_pairs = torch.zeros((B, 6), dtype=torch.complex128)

        idx_b, idx_p = torch.where(ok_pairs)
        n_act = int(idx_b.numel())
        if n_act > 0:
            c_act = c_pairs[idx_b, idx_p]  # [N_act, W]
            c_neg = c_act.clone()
            c_neg[:, half : 2 * half] = -c_neg[:, half : 2 * half]

            both_seqs = torch.cat([c_act, c_neg], dim=0)
            nu_all, j_all = _fft_newton_peak_batch(both_seqs, n_fft_mult=8, newton_steps=4, eps=eps)
            nu_pos, nu_neg = nu_all[:n_act], nu_all[n_act:]
            j_pos, j_neg = j_all[:n_act], j_all[n_act:]

            use_neg = j_neg > j_pos
            nu_pairs[idx_b, idx_p] = torch.where(use_neg, nu_neg, nu_pos)
            q_pairs[idx_b, idx_p] = torch.where(
                use_neg,
                torch.full((n_act,), -1, dtype=torch.int64),
                torch.ones((n_act,), dtype=torch.int64),
            )
            b_pairs[idx_b, idx_p] = (j_pos - j_neg) / (j_pos + j_neg + eps)

            Q = W // 4
            cq0 = c_act[:, 0:Q]
            cq1 = c_act[:, Q : 2 * Q]
            cq2 = c_act[:, 2 * Q : 3 * Q]
            cq3 = c_act[:, 3 * Q : 4 * Q]
            d0 = (torch.conj(cq0) * cq1).sum(dim=-1)
            d1 = (torch.conj(cq1) * cq2).sum(dim=-1)
            d2 = (torch.conj(cq2) * cq3).sum(dim=-1)
            kappa_pairs[idx_b, idx_p] = (torch.conj(d0) * d1 + torch.conj(d2) * d1) / (
                (d0 * d1).abs() + (d2 * d1).abs() + eps
            )

        return _build_derotation_from_nu(
            "MF",
            c_pairs,
            nu_pairs,
            ok_pairs,
            den0,
            den1,
            denf,
            slot_valid,
            eps=eps,
            mf_b_pairs=b_pairs,
            mf_q_pairs=q_pairs,
            kappa_pairs=kappa_pairs,
        )

    raise ValueError(f"Unknown derotator={name!r}")


# =============================================================================
# 3. Four Locked Graph Arms: EDGE, SINGER, LOOP_ONLY, EM2 (Section 6.3)
# =============================================================================


@dataclass
class EM2BranchTrace:
    layers: tuple[torch.Tensor, torch.Tensor, torch.Tensor]  # G^0, G^1, G^2 [B, 4, 4]
    C_vals: tuple[np.ndarray, np.ndarray, np.ndarray]        # [B] float64
    C_valid: tuple[np.ndarray, np.ndarray, np.ndarray]       # [B] bool


@dataclass
class LoopOnlyBranchOutput:
    triangle_valid: np.ndarray     # [B, 4] bool matching TRIANGLES_4
    W_vals: np.ndarray             # [B, 4] complex128 (0 if invalid)
    no_cycle: np.ndarray           # [B] bool


@dataclass
class GraphArmResult:
    arm: Literal["EDGE", "SINGER", "LOOP_ONLY", "EM2"]
    G_h0: torch.Tensor | None
    G_h1: torch.Tensor | None
    G_full: torch.Tensor | None
    R_h0: torch.Tensor | None
    R_h1: torch.Tensor | None
    R_valid_h0: torch.Tensor | None
    R_valid_h1: torch.Tensor | None
    loop_h0: LoopOnlyBranchOutput | None = None
    loop_h1: LoopOnlyBranchOutput | None = None
    em2_full: EM2BranchTrace | None = None
    em2_h0: EM2BranchTrace | None = None
    em2_h1: EM2BranchTrace | None = None


@torch.no_grad()
def _unified_readout_matrix(
    g_arm: torch.Tensor,
    arm_valid: torch.Tensor,
    g_raw: torch.Tensor,
    *,
    eps: float = EPS,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Unit-normalize arm output direction and multiply back input |g^h| (invalid if |g_arm| <= eps)."""
    mag_arm = g_arm.abs()
    ok = arm_valid & (mag_arm > eps)
    safe_mag = torch.where(ok, mag_arm, torch.ones_like(mag_arm))
    direction = torch.where(ok, g_arm / safe_mag, torch.zeros_like(g_arm))
    r_mat = enforce_upper_hermitian(direction * g_raw.abs(), zero_diag=True)
    return r_mat, ok


def _connected_components_from_adj(adj_bool: np.ndarray) -> list[list[int]]:
    n = int(adj_bool.shape[0])
    visited = [False] * n
    comps: list[list[int]] = []
    for start in range(n):
        if visited[start]:
            continue
        stack = [start]
        visited[start] = True
        comp: list[int] = []
        while stack:
            u = stack.pop()
            comp.append(u)
            for v in range(n):
                if adj_bool[u, v] and not visited[v]:
                    visited[v] = True
                    stack.append(v)
        comp.sort()
        comps.append(comp)
    return comps


@torch.no_grad()
def run_singer_single_branch(
    G: torch.Tensor,
    M: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Vectorized normalized Hermitian Singer sync per connected component with eigengap & amplitude abstention."""
    B = int(G.shape[0])
    out = torch.zeros_like(G)
    valid = torch.zeros_like(M)
    m_np_all = M.numpy()

    for b in range(B):
        adj = m_np_all[b]
        if not bool(adj.any()):
            continue
        g_b = G[b]
        for comp in _connected_components_from_adj(adj):
            if len(comp) <= 1:
                continue
            if len(comp) == MAX_SLOTS:
                g_c = enforce_upper_hermitian(g_b, zero_diag=True)
                deg = g_c.abs().sum(dim=-1)
                if bool((deg <= EPS).any()):
                    continue
                inv_s = torch.rsqrt(deg)
                a_c = enforce_upper_hermitian(g_c * (inv_s.unsqueeze(1) * inv_s.unsqueeze(0)), zero_diag=True)
                eigvals, eigvecs = torch.linalg.eigh(a_c)
                if float((eigvals[-1] - eigvals[-2]).item()) <= SINGER_EIGENGAP_MIN:
                    continue
                v = eigvecs[:, -1]
                v_abs = v.abs()
                if float(v_abs.min().item()) <= SINGER_AMP_MIN:
                    continue
                u = v / v_abs
                u = u * torch.conj(u[0])
                u = u / u.abs()
                sync = enforce_upper_hermitian(g_c.abs() * (u.unsqueeze(1) * torch.conj(u).unsqueeze(0)), zero_diag=True)
                m_b = M[b]
                out[b] = torch.where(m_b, sync, torch.zeros_like(sync))
                valid[b] = m_b
            else:
                idx = torch.tensor(comp, dtype=torch.long)
                g_c = enforce_upper_hermitian(g_b[idx][:, idx], zero_diag=True)
                deg = g_c.abs().sum(dim=-1)
                if bool((deg <= EPS).any()):
                    continue
                inv_s = torch.rsqrt(deg)
                a_c = enforce_upper_hermitian(g_c * (inv_s.unsqueeze(1) * inv_s.unsqueeze(0)), zero_diag=True)
                eigvals, eigvecs = torch.linalg.eigh(a_c)
                if float((eigvals[-1] - eigvals[-2]).item()) <= SINGER_EIGENGAP_MIN:
                    continue
                v = eigvecs[:, -1]
                v_abs = v.abs()
                if float(v_abs.min().item()) <= SINGER_AMP_MIN:
                    continue
                u = v / v_abs
                u = u * torch.conj(u[0])
                u = u / u.abs()
                sync_c = enforce_upper_hermitian(
                    g_c.abs() * (u.unsqueeze(1) * torch.conj(u).unsqueeze(0)), zero_diag=True
                )
                m_c = M[b][idx][:, idx]
                sub_out = torch.where(m_c, sync_c, torch.zeros_like(sync_c))
                # Write back to component coordinates
                out[b, idx.unsqueeze(1), idx.unsqueeze(0)] = sub_out
                valid[b, idx.unsqueeze(1), idx.unsqueeze(0)] = m_c

    return out, valid


@torch.no_grad()
def compute_wilson_C(G: torch.Tensor, *, eps: float = EPS) -> tuple[np.ndarray, np.ndarray]:
    """Compute C = Re tr(G^3) / tr(|G|^3) per batch item; missing if denom <= eps."""
    g2 = torch.matmul(G, G)
    # tr(G^3) = sum_{i,j} (G^2)_{ij} G_{ji} = sum_{i,j} (G^2)_{ij} conj(G_{ij}) for Hermitian G
    tr_re = (g2.real * G.real + g2.imag * G.imag).sum(dim=(-1, -2))
    ag = G.abs()
    ag2 = torch.matmul(ag, ag)
    tr_abs = (ag2 * ag).sum(dim=(-1, -2))

    tr_re_np = tr_re.numpy()
    tr_abs_np = tr_abs.numpy()
    c_valid = tr_abs_np > eps
    c_vals = np.where(c_valid, tr_re_np / np.where(c_valid, tr_abs_np, 1.0), 0.0).astype(np.float64)
    return c_vals, c_valid.astype(bool)


@torch.no_grad()
def run_em2_batched_branches(
    G_stack: torch.Tensor,
    M_stack: torch.Tensor,
    *,
    window_len: int = BURST_LEN,
    alphas: tuple[float, float] = (EM2_ALPHA, EM2_ALPHA),
    eps: float = EPS,
    compute_C: bool = True,
) -> tuple[torch.Tensor, torch.Tensor, tuple[torch.Tensor, torch.Tensor, torch.Tensor], list[tuple[np.ndarray, np.ndarray]]]:
    """Vectorized exact Section 6.3 2-layer EM2 on stacked branches [N_br, 4, 4]."""
    m_f = M_stack.to(dtype=torch.float64)
    g0 = enforce_upper_hermitian(G_stack * m_f, zero_diag=True)
    tau_deg = 0.25 / math.sqrt(float(window_len))

    layers: list[torch.Tensor] = [g0]
    c_list: list[tuple[np.ndarray, np.ndarray]] = [compute_wilson_C(g0, eps=eps)] if compute_C else []

    g_cur = g0
    sum_m = m_f.sum(dim=(-1, -2), keepdim=True)
    has_edges = sum_m > 0.0
    denom_m = sum_m.clamp_min(1.0)

    for ell in range(2):
        alpha = float(alphas[ell])
        d_k = tau_deg + g_cur.abs().sum(dim=-1)
        inv_d = (1.0 / d_k).to(dtype=torch.complex128)
        msg = torch.matmul(g_cur * inv_d.unsqueeze(1), g_cur)
        h = enforce_upper_hermitian((g_cur + alpha * msg) * m_f, zero_diag=True)
        rms = torch.sqrt((h.real.square() + h.imag.square()).sum(dim=(-1, -2), keepdim=True) / denom_m + eps)
        g_next = enforce_upper_hermitian(torch.where(has_edges, h / rms, torch.zeros_like(h)), zero_diag=True)
        layers.append(g_next)
        if compute_C:
            c_list.append(compute_wilson_C(g_next, eps=eps))
        g_cur = g_next

    return layers[2], M_stack.clone(), (layers[0], layers[1], layers[2]), c_list


@torch.no_grad()
def run_em2_single_branch(
    G_in: torch.Tensor,
    M: torch.Tensor,
    *,
    window_len: int = BURST_LEN,
    alphas: tuple[float, float] = (EM2_ALPHA, EM2_ALPHA),
    eps: float = EPS,
) -> tuple[torch.Tensor, torch.Tensor, EM2BranchTrace]:
    """Exact Section 6.3 2-layer EM2 on single [B, 4, 4] branch."""
    g2, m_out, layers, c_list = run_em2_batched_branches(
        G_in, M, window_len=window_len, alphas=alphas, eps=eps, compute_C=True
    )
    trace = EM2BranchTrace(
        layers=layers,
        C_vals=(c_list[0][0], c_list[1][0], c_list[2][0]),
        C_valid=(c_list[0][1], c_list[1][1], c_list[2][1]),
    )
    return g2, m_out, trace


def run_loop_only_single_branch(G: torch.Tensor, M: torch.Tensor, *, eps: float = EPS) -> LoopOnlyBranchOutput:
    """Strictly pure triangle holonomies W_ijk = U_ij U_jk U_ki (i<j<k); zero edge anchor leakage."""
    B = int(G.shape[0])
    tri_valid = np.zeros((B, len(TRIANGLES_4)), dtype=bool)
    w_vals = np.zeros((B, len(TRIANGLES_4)), dtype=np.complex128)
    no_cycle = np.ones((B,), dtype=bool)

    g_np = G.detach().cpu().numpy()
    m_np = M.detach().cpu().numpy()

    for b in range(B):
        any_tri = False
        for t_idx, (i, j, k) in enumerate(TRIANGLES_4):
            if m_np[b, i, j] and m_np[b, j, k] and m_np[b, k, i]:
                g_ij, g_jk, g_ki = g_np[b, i, j], g_np[b, j, k], g_np[b, k, i]
                a_ij, a_jk, a_ki = abs(g_ij), abs(g_jk), abs(g_ki)
                if a_ij > eps and a_jk > eps and a_ki > eps:
                    w_vals[b, t_idx] = (g_ij / a_ij) * (g_jk / a_jk) * (g_ki / a_ki)
                    tri_valid[b, t_idx] = True
                    any_tri = True
        no_cycle[b] = not any_tri
    return LoopOnlyBranchOutput(triangle_valid=tri_valid, W_vals=w_vals, no_cycle=no_cycle)


def detect_loop_defect(loop_out: LoopOnlyBranchOutput, *, b: int = 0, threshold: float = 0.5) -> str:
    """Pure LOOP_ONLY defect detector: max |1 - W_ijk| > 0.5 -> DEFECT else CLEAN (NO_CYCLE if none)."""
    if bool(loop_out.no_cycle[b]):
        return "NO_CYCLE"
    mask = loop_out.triangle_valid[b]
    diffs = np.abs(1.0 - loop_out.W_vals[b, mask])
    return "DEFECT" if float(np.max(diffs)) > float(threshold) else "CLEAN"


@torch.no_grad()
def run_graph_arm(
    arm: Literal["EDGE", "SINGER", "LOOP_ONLY", "EM2"],
    derot: DerotationResult,
    *,
    window_len: int = BURST_LEN,
    eps: float = EPS,
    compute_full_and_C: bool = True,
) -> GraphArmResult:
    """Execute one of the 4 locked graph arms on identical (g, M)."""
    B = int(derot.g_h0.shape[0])
    M = derot.support_M
    m_f = M.to(dtype=torch.float64)
    g0 = enforce_upper_hermitian(derot.g_h0 * m_f, zero_diag=True)
    g1 = enforce_upper_hermitian(derot.g_h1 * m_f, zero_diag=True)

    if arm == "EDGE":
        r0, v0 = _unified_readout_matrix(g0, M, derot.g_h0, eps=eps)
        r1, v1 = _unified_readout_matrix(g1, M, derot.g_h1, eps=eps)
        gf = enforce_upper_hermitian(derot.g_full * m_f, zero_diag=True) if compute_full_and_C else None
        return GraphArmResult("EDGE", g0, g1, gf, r0, r1, v0, v1)

    if arm == "SINGER":
        # Stack h0 and h1 into [2*B, 4, 4] for single pass
        g_pair = torch.cat([g0, g1], dim=0)
        m_pair = torch.cat([M, M], dim=0)
        s_pair, sv_pair = run_singer_single_branch(g_pair, m_pair)
        s0, s1 = s_pair[:B], s_pair[B:]
        sv0, sv1 = sv_pair[:B], sv_pair[B:]
        r0, v0 = _unified_readout_matrix(s0, sv0, derot.g_h0, eps=eps)
        r1, v1 = _unified_readout_matrix(s1, sv1, derot.g_h1, eps=eps)
        return GraphArmResult("SINGER", s0, s1, None, r0, r1, v0, v1)

    if arm == "LOOP_ONLY":
        lh0 = run_loop_only_single_branch(g0, M, eps=eps)
        lh1 = run_loop_only_single_branch(g1, M, eps=eps)
        return GraphArmResult("LOOP_ONLY", None, None, None, None, None, None, None, loop_h0=lh0, loop_h1=lh1)

    if arm == "EM2":
        if compute_full_and_C:
            gf = enforce_upper_hermitian(derot.g_full * m_f, zero_diag=True)
            g_stack = torch.cat([g0, g1, gf], dim=0)
            m_stack = torch.cat([M, M, M], dim=0)
            out_s, m_s, layers_s, c_list = run_em2_batched_branches(
                g_stack, m_stack, window_len=window_len, eps=eps, compute_C=True
            )
            e0, e1, ef = out_s[:B], out_s[B : 2 * B], out_s[2 * B :]
            ev0, ev1 = m_s[:B], m_s[B : 2 * B]

            def _slice_tr(offset: int) -> EM2BranchTrace:
                sl = slice(offset, offset + B)
                return EM2BranchTrace(
                    layers=(layers_s[0][sl], layers_s[1][sl], layers_s[2][sl]),
                    C_vals=(c_list[0][0][sl], c_list[1][0][sl], c_list[2][0][sl]),
                    C_valid=(c_list[0][1][sl], c_list[1][1][sl], c_list[2][1][sl]),
                )

            tr0, tr1, trf = _slice_tr(0), _slice_tr(B), _slice_tr(2 * B)
        else:
            g_stack = torch.cat([g0, g1], dim=0)
            m_stack = torch.cat([M, M], dim=0)
            out_s, m_s, _, _ = run_em2_batched_branches(
                g_stack, m_stack, window_len=window_len, eps=eps, compute_C=False
            )
            e0, e1 = out_s[:B], out_s[B:]
            ev0, ev1 = m_s[:B], m_s[B:]
            ef, tr0, tr1, trf = None, None, None, None

        r0, v0 = _unified_readout_matrix(e0, ev0, derot.g_h0, eps=eps)
        r1, v1 = _unified_readout_matrix(e1, ev1, derot.g_h1, eps=eps)
        return GraphArmResult("EM2", e0, e1, ef, r0, r1, v0, v1, em2_full=trf, em2_h0=tr0, em2_h1=tr1)

    raise ValueError(f"Unknown graph arm={arm!r}")


# =============================================================================
# 4. Unified Readouts (Section 6.3)
# =============================================================================


def readout_c1_sign(arm_res: GraphArmResult, u: int, v: int, *, b: int = 0) -> str:
    """Unified SIGN readout for C1 (ABSTAIN on LOOP_ONLY or missing edge or tie)."""
    if arm_res.arm == "LOOP_ONLY" or arm_res.R_h0 is None or arm_res.R_h1 is None:
        return "ABSTAIN"
    if not (bool(arm_res.R_valid_h0[b, u, v]) and bool(arm_res.R_valid_h1[b, u, v])):
        return "ABSTAIN"
    im_sum = float((arm_res.R_h0[b, u, v] + arm_res.R_h1[b, u, v]).imag)
    if im_sum > 0.0:
        return "POS"
    if im_sum < 0.0:
        return "NEG"
    return "ABSTAIN"


def readout_cab_axis(arm_res: GraphArmResult, u: int, v: int, *, b: int = 0) -> str:
    """Unified AXIS readout for CAB (ABSTAIN on LOOP_ONLY or missing edge)."""
    if arm_res.arm == "LOOP_ONLY" or arm_res.R_h0 is None or arm_res.R_h1 is None:
        return "ABSTAIN"
    if not (bool(arm_res.R_valid_h0[b, u, v]) and bool(arm_res.R_valid_h1[b, u, v])):
        return "ABSTAIN"
    z = complex((arm_res.R_h0[b, u, v] + arm_res.R_h1[b, u, v]).item())
    if abs(z.imag) > abs(z.real):
        return "POS" if z.imag > 0.0 else "NEG"
    return "NON_ORTHO"


def _z4_digit_from_complex(z: complex) -> int | None:
    re = float(z.real)
    im = float(z.imag)
    if abs(re) == abs(im):
        return None
    if abs(re) > abs(im):
        return 0 if re > 0.0 else 2
    return 1 if im > 0.0 else 3


def readout_c2_comp(
    arm_res: GraphArmResult,
    cq: CompQuerySpec,
    *,
    b: int = 0,
) -> tuple[int, int, int, int, str] | None:
    """Unified h0 SUM readout returning (a, b, s, r, L) or None (ABSTAIN)."""
    if arm_res.arm == "LOOP_ONLY" or arm_res.R_h0 is None or arm_res.R_valid_h0 is None:
        return None
    u1, v1 = cq.edge1
    u2, v2 = cq.edge2
    if not (bool(arm_res.R_valid_h0[b, u1, v1]) and bool(arm_res.R_valid_h0[b, u2, v2])):
        return None
    a = _z4_digit_from_complex(complex(arm_res.R_h0[b, u1, v1].item()))
    bv = _z4_digit_from_complex(complex(arm_res.R_h0[b, u2, v2].item()))
    if a is None or bv is None:
        return None
    s = (a + bv) % 4
    r = (s + cq.delta) % 4
    letter = LETTERS_4[cq.opt_residues.index(r)]
    return (a, bv, s, r, letter)


def readout_c2_jump_discrete(arm_res: GraphArmResult, *, b: int = 0) -> str:
    """Discrete complete-star jump readout: Re(conj(R^0) R^1) < 0 must form empty or 3-edge star."""
    if arm_res.arm == "LOOP_ONLY" or arm_res.R_h0 is None or arm_res.R_h1 is None:
        return "ABSTAIN"
    neg_edges: set[tuple[int, int]] = set()
    r0 = arm_res.R_h0[b].numpy()
    r1 = arm_res.R_h1[b].numpy()
    v0 = arm_res.R_valid_h0[b].numpy()
    v1 = arm_res.R_valid_h1[b].numpy()
    for i, j in PAIR_INDICES_4:
        if not (v0[i, j] and v1[i, j]):
            return "ABSTAIN"
        dot = float((np.conj(r0[i, j]) * r1[i, j]).real)
        if dot < 0.0:
            neg_edges.add((i, j))
    neg_f = frozenset(neg_edges)
    for lbl, star_set in _STAR_EDGE_SETS.items():
        if neg_f == star_set:
            return lbl
    return "ABSTAIN"


def readout_c2_jump_continuous(arm_res: GraphArmResult, *, b: int = 0) -> str:
    """Continuous star readout: argmax_j sum_{u<v} s^j_u s^j_v Re(conj(R^0_uv) R^1_uv), tie -> ABSTAIN."""
    if arm_res.arm == "LOOP_ONLY" or arm_res.R_h0 is None or arm_res.R_h1 is None:
        return "ABSTAIN"
    dots: list[float] = []
    r0 = arm_res.R_h0[b].numpy()
    r1 = arm_res.R_h1[b].numpy()
    v0 = arm_res.R_valid_h0[b].numpy()
    v1 = arm_res.R_valid_h1[b].numpy()
    for i, j in PAIR_INDICES_4:
        if not (v0[i, j] and v1[i, j]):
            return "ABSTAIN"
        dots.append(float((np.conj(r0[i, j]) * r1[i, j]).real))
    return _score_star_continuous(dots)


def readout_mf_b_diagnostic_star(derot: DerotationResult, *, b: int = 0) -> tuple[str, str]:
    """Standalone diagnostic star readout from MF score contrast b (NOT fed into EM2)."""
    if derot.mf_b is None:
        return "ABSTAIN", "ABSTAIN"
    m_np = derot.support_M[b].numpy()
    b_np = derot.mf_b[b].numpy()
    neg_edges: set[tuple[int, int]] = set()
    b_vals: list[float] = []
    for i, j in PAIR_INDICES_4:
        if not m_np[i, j]:
            return "ABSTAIN", "ABSTAIN"
        bv = float(b_np[i, j])
        b_vals.append(bv)
        if bv < 0.0:
            neg_edges.add((i, j))
    disc = "ABSTAIN"
    neg_f = frozenset(neg_edges)
    for lbl, star_set in _STAR_EDGE_SETS.items():
        if neg_f == star_set:
            disc = lbl
            break
    cont = _score_star_continuous(b_vals)
    return disc, cont


def _score_star_continuous(edge_scores: Sequence[float]) -> str:
    scores: list[float] = []
    for s_vec in STAR_SIGNS:
        tot = 0.0
        for (i, j), val in zip(PAIR_INDICES_4, edge_scores):
            tot += float(s_vec[i] * s_vec[j]) * float(val)
        scores.append(tot)
    max_s = max(scores)
    best_indices = [idx for idx, val in enumerate(scores) if val == max_s]
    if len(best_indices) != 1:
        return "ABSTAIN"
    return STAR_LABELS[best_indices[0]]


# =============================================================================
# 5. Full Pipeline Wrapper
# =============================================================================


@dataclass
class PagePipelineOutput:
    loc: LocalizationResult
    derots: dict[str, DerotationResult]
    arms: dict[tuple[str, str], GraphArmResult]


class Stage20COperatorPipeline:
    """Unified Stage 20C CPU FP64 operator runner (F or K, all 4 derotators x all 4 graph arms)."""

    def __init__(self, *, window_len: int = BURST_LEN, hop_len: int = HOP_LEN, eps: float = EPS) -> None:
        self.window_len = int(window_len)
        self.hop_len = int(hop_len)
        self.eps = float(eps)

    @torch.no_grad()
    def run_page(
        self,
        x_iq: torch.Tensor | np.ndarray,
        *,
        mode: Literal["F", "K"] = "F",
        known_starts: Sequence[int] | None = None,
        starts_in_samples: bool = False,
        derotators: Sequence[Literal["RAW", "LAG1", "Q4", "MF"]] = DEROTATOR_NAMES,
        graph_arms: Sequence[Literal["EDGE", "SINGER", "LOOP_ONLY", "EM2"]] = GRAPH_ARM_NAMES,
        compute_full_and_C: bool = True,
    ) -> PagePipelineOutput:
        if mode == "F":
            loc = localize_full_page(x_iq, window_len=self.window_len, hop_len=self.hop_len, eps=self.eps)
        elif mode == "K":
            if known_starts is None:
                raise ValueError("mode='K' requires known_starts")
            loc = slice_known_windows(
                x_iq,
                known_starts,
                window_len=self.window_len,
                hop_len=self.hop_len,
                starts_in_samples=starts_in_samples,
            )
        else:
            raise ValueError(f"Unknown mode={mode!r}")

        precomp = _compute_pair_cross_and_dens(loc.pooled)
        derot_map: dict[str, DerotationResult] = {}
        arm_map: dict[tuple[str, str], GraphArmResult] = {}
        for d_name in derotators:
            d_res = run_derotator(d_name, loc.pooled, loc.slot_valid, eps=self.eps, _precomputed=precomp)
            derot_map[d_name] = d_res
            for a_name in graph_arms:
                arm_map[(d_name, a_name)] = run_graph_arm(
                    a_name,
                    d_res,
                    window_len=self.window_len,
                    eps=self.eps,
                    compute_full_and_C=compute_full_and_C,
                )
        return PagePipelineOutput(loc=loc, derots=derot_map, arms=arm_map)


# =============================================================================
# 6. Non-Competing References: B0_phys on F & Privileged Oracle Exact Timing+CFO
# =============================================================================


@dataclass(frozen=True)
class B0PhysPageState:
    status: Literal["OK", "MISSING_OR_OVERFLOW", "AMBIGUOUS_WINDOW"]
    starts: tuple[int, ...]
    pair_rows: dict[tuple[int, int], tuple[int, int, int, int, int]]


def _b0_quant_unit(val: float) -> int:
    q = int(round(127.0 * max(-1.0, min(1.0, float(val)))))
    return 0 if q == 0 else q


def decode_b0_phys_page(
    page_c64: np.ndarray,
    *,
    energy_threshold: float = 0.50,
    burst_blocks: int = 4,
    min_guard_blocks: int = 2,
) -> B0PhysPageState:
    """Self-contained replica of Stage 17 B0_phys hard detector + quantized coherence on F."""
    c64 = canonicalize_complex64(page_c64)
    pwr = canonical_power_f64(c64).reshape(PAGE_BLOCKS, HOP_LEN)
    blk_mean = np.mean(pwr, axis=1)
    active = blk_mean >= float(energy_threshold)

    runs: list[tuple[int, int]] = []
    i = 0
    while i < PAGE_BLOCKS:
        if active[i]:
            j = i
            while j < PAGE_BLOCKS and active[j]:
                j += 1
            runs.append((i, j - i))
            i = j
        else:
            i += 1

    starts: list[int] = []
    ambig = False
    for st, length in runs:
        if length != burst_blocks:
            ambig = True
            continue
        if starts and (st - (starts[-1] + burst_blocks)) < min_guard_blocks:
            ambig = True
        starts.append(st)

    if ambig:
        status: Literal["OK", "MISSING_OR_OVERFLOW", "AMBIGUOUS_WINDOW"] = "AMBIGUOUS_WINDOW"
    elif len(starts) == 0 or len(starts) > MAX_SLOTS:
        status = "MISSING_OR_OVERFLOW"
    else:
        status = "OK"

    starts_kept = tuple(starts[:MAX_SLOTS])
    c128 = c64.astype(np.complex128)
    pair_rows: dict[tuple[int, int], tuple[int, int, int, int, int]] = {}
    for u, v in PAIR_INDICES_4:
        if status == "OK" and u < len(starts_kept) and v < len(starts_kept):
            ou = starts_kept[u] * HOP_LEN
            ov = starts_kept[v] * HOP_LEN
            a0, b0 = c128[ou : ou + HALF_BURST_LEN], c128[ov : ov + HALF_BURST_LEN]
            a1, b1 = c128[ou + HALF_BURST_LEN : ou + BURST_LEN], c128[ov + HALF_BURST_LEN : ov + BURST_LEN]
            d0 = math.sqrt(float(np.sum(np.abs(a0) ** 2)) * float(np.sum(np.abs(b0) ** 2)))
            d1 = math.sqrt(float(np.sum(np.abs(a1) ** 2)) * float(np.sum(np.abs(b1) ** 2)))
            if d0 <= EPS or d1 <= EPS:
                pair_rows[(u, v)] = (0, 0, 0, 0, 0)
            else:
                g0 = complex(np.vdot(a0, b0)) / d0
                g1 = complex(np.vdot(a1, b1)) / d1
                pair_rows[(u, v)] = (
                    1,
                    _b0_quant_unit(g0.real),
                    _b0_quant_unit(g0.imag),
                    _b0_quant_unit(g1.real),
                    _b0_quant_unit(g1.imag),
                )
        else:
            pair_rows[(u, v)] = (0, 0, 0, 0, 0)

    return B0PhysPageState(status=status, starts=starts_kept, pair_rows=pair_rows)


def _b0_lookup(st: B0PhysPageState, u: int, v: int) -> tuple[int, int, int, int, int]:
    if u == v:
        return (0, 0, 0, 0, 0)
    lo, hi = (u, v) if u < v else (v, u)
    val, r0, m0, r1, m1 = st.pair_rows[(lo, hi)]
    if u > v:
        return (val, r0, -m0, r1, -m1)
    return (val, r0, m0, r1, m1)


def b0_phys_readout_c1(st: B0PhysPageState, u: int, v: int) -> str:
    val, _, m0, _, m1 = _b0_lookup(st, u, v)
    if not val:
        return "ABSTAIN"
    s = m0 + m1
    if s > 0:
        return "POS"
    if s < 0:
        return "NEG"
    return "ABSTAIN"


def b0_phys_readout_cab(st: B0PhysPageState, u: int, v: int) -> str:
    val, r0, m0, r1, m1 = _b0_lookup(st, u, v)
    if not val:
        return "ABSTAIN"
    if abs(m0 + m1) > abs(r0 + r1):
        return "POS" if (m0 + m1) > 0 else "NEG"
    return "NON_ORTHO"


def b0_phys_readout_c2_jump(st: B0PhysPageState) -> str:
    if st.status != "OK" or len(st.starts) != 4:
        return "ABSTAIN"
    neg_edges: set[tuple[int, int]] = set()
    for i, j in PAIR_INDICES_4:
        val, r0, m0, r1, m1 = st.pair_rows[(i, j)]
        if not val:
            return "ABSTAIN"
        if (r0 * r1 + m0 * m1) < 0:
            neg_edges.add((i, j))
    neg_f = frozenset(neg_edges)
    for lbl, star_set in _STAR_EDGE_SETS.items():
        if neg_f == star_set:
            return lbl
    return "ABSTAIN"


def b0_phys_readout_c2_comp(st: B0PhysPageState, cq: CompQuerySpec) -> tuple[int, int, int, int, str] | None:
    v1, r1, m1, _, _ = _b0_lookup(st, cq.edge1[0], cq.edge1[1])
    v2, r2, m2, _, _ = _b0_lookup(st, cq.edge2[0], cq.edge2[1])
    if not (v1 and v2):
        return None
    a = _z4_digit_from_complex(complex(r1, m1))
    bv = _z4_digit_from_complex(complex(r2, m2))
    if a is None or bv is None:
        return None
    s = (a + bv) % 4
    r = (s + cq.delta) % 4
    return (a, bv, s, r, LETTERS_4[cq.opt_residues.index(r)])


@torch.no_grad()
def run_oracle_exact_timing_cfo(
    page_i16: np.ndarray,
    starts: Sequence[int],
    omegas: Sequence[float],
    *,
    eps: float = EPS,
) -> GraphArmResult:
    """Privileged NON-COMPETING oracle_exact_timing_cfo reference on the exact quantized noisy page."""
    c128 = adc_i16_to_c128(page_i16)
    loc = slice_known_windows(c128, starts, window_len=BURST_LEN, hop_len=HOP_LEN)
    c_pairs, den0, den1, denf = _compute_pair_cross_and_dens(loc.pooled)
    nu_pairs = torch.zeros((1, 6), dtype=torch.float64)
    ok_pairs = torch.zeros((1, 6), dtype=torch.bool)
    n_slots = len(starts)
    for p_idx, (i, j) in enumerate(PAIR_INDICES_4):
        if i < n_slots and j < n_slots:
            ok_pairs[0, p_idx] = True
            nu_pairs[0, p_idx] = float(wrap_neg_pi_to_pi_np(float(omegas[j]) - float(omegas[i])))
    derot = _build_derotation_from_nu(
        "RAW", c_pairs, nu_pairs, ok_pairs, den0, den1, denf, loc.slot_valid, eps=eps, apply_derot=True
    )
    return run_graph_arm("EDGE", derot, window_len=BURST_LEN, eps=eps, compute_full_and_C=False)
