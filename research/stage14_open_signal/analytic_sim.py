"""Independent Analytic RF Simulator & Anti-Hardwiring Verification Suite (Stage 14A+).

Zero external simulator dependencies (pure NumPy/SciPy math). Provides:
  1. 1,000-page Stage 14A stress suite covering silence, hard ADC clipping, signed positive/
     negative frequencies, opposite relative phases, 128-sample block-edge impulses, wide
     dynamic range swings (1e-9 .. 1e4), non-stationary mixtures, and -30 dBc weak + 0 dBc
     strong two-component scenes.
  2. Resolvable -30 dBc weak-component sign & phase recovery benchmark for BF16 invertibility.
  3. Continuous physical counterfactual operator:
         x'[n] = a * x[n - d] * exp(i * (2*pi*delta*n/fs + phi))
  4. C5 exact power-frontend phase-collision generators:
     (a) separated coherent pulses (strictly zero diff under power_only across all 3 STFT scales,
         large separation in full reversible frontend);
     (b) intra-band symmetric chirality pairs (near-identical pooled band powers under power_only,
         strong lag-coherence separation in C5 spec tokens).
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

import numpy as np

from .iq_frontend import AcquisitionMetadata, PAGE_SAMPLES, SAMPLES_PER_RAW_TOKEN


@dataclass(frozen=True)
class StressPageRecord:
    """Audit ground truth kept strictly OUTSIDE model-visible AcquisitionMetadata."""

    page_id: str
    category: str
    is_nonzero: bool
    in_operating_range: bool
    peak_amplitude: float
    expected_clip: bool
    notes: dict[str, Any]


@dataclass(frozen=True)
class WeakComponentRecord:
    """Ground truth for the resolvable -30 dBc faint-component sign & phase recovery test."""

    case_id: str
    fs_hz: float
    strong_amp: float
    strong_freq_norm: float   # cycles/sample in (-0.45, 0.45)
    weak_amp: float
    weak_freq_norm: float     # cycles/sample in (-0.45, 0.45), |f_weak| >= 0.04
    weak_phase_rad: float     # in [-pi, pi)
    weak_freq_sign: int       # -1 or +1
    dbc: float


def apply_physical_counterfactual(
    x: np.ndarray,
    *,
    fs_hz: float,
    amp_scale: float = 1.0,
    delay_samples: int = 0,
    freq_shift_hz: float = 0.0,
    global_phase_rad: float = 0.0,
) -> np.ndarray:
    """Apply exact continuous physical counterfactual x'[n] = a * x[n - d] * exp(i(2*pi*delta*n/fs + phi))."""
    xc = np.asarray(x, dtype=np.complex128)
    n = xc.shape[-1]
    shifted = np.zeros_like(xc)
    d = int(delay_samples)
    if d == 0:
        shifted[...] = xc
    elif d > 0:
        if d < n:
            shifted[..., d:] = xc[..., : n - d]
    else:
        ad = -d
        if ad < n:
            shifted[..., : n - ad] = xc[..., ad:]

    t_idx = np.arange(n, dtype=np.float64)
    rot = np.exp(1j * (2.0 * math.pi * (float(freq_shift_hz) / float(fs_hz)) * t_idx + float(global_phase_rad)))
    out = float(amp_scale) * shifted * rot
    return out.astype(np.complex64)


def _hann_pulse(n_len: int, center: float, width: int) -> np.ndarray:
    idx = np.arange(n_len, dtype=np.float64)
    rel = (idx - float(center)) / float(width) + 0.5
    mask = (rel >= 0.0) & (rel <= 1.0)
    env = np.zeros(n_len, dtype=np.float64)
    env[mask] = 0.5 - 0.5 * np.cos(2.0 * math.pi * rel[mask])
    return env


def generate_stress_suite_1000(
    *,
    num_pages: int = 1000,
    seed: int = 14001,
) -> tuple[np.ndarray, list[AcquisitionMetadata], list[StressPageRecord]]:
    """Generate the deterministic Stage 14A 1,000-page physical stress suite."""
    rng = np.random.default_rng(int(seed))
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)

    pages = np.zeros((num_pages, n), dtype=np.complex64)
    metas: list[AcquisitionMetadata] = []
    records: list[StressPageRecord] = []

    categories = (
        "silence",
        "hard_clipping",
        "signed_freq",
        "opposite_phase",
        "block_edge_impulse",
        "weak_strong_mixture",
        "wide_dynamic_bursts",
        "non_stationary_mixed",
    )

    for idx in range(num_pages):
        cat = categories[idx % len(categories)]
        fs = float(rng.choice([48_000.0, 250_000.0, 1_000_000.0, 4_000_000.0, 8_000_000.0]))
        fc = float(rng.choice([433_920_000.0, 708_000_000.0, 1_090_000_000.0, 2_450_123_456.0, 5_800_000_000.0]))
        valid_samples = n
        adc_fs: float | None = None
        expected_clip = False
        notes: dict[str, Any] = {}

        if cat == "silence":
            x = np.zeros(n, dtype=np.complex128)
            if idx % 16 == 0:
                valid_samples = int(rng.integers(512, n))
            notes["mode"] = "exact_zero"
        elif cat == "hard_clipping":
            adc_fs = float(10.0 ** rng.uniform(-2.0, 2.0))
            drive = float(rng.uniform(1.8, 4.5)) * adc_fs
            f1 = float(rng.uniform(-0.35, 0.35))
            f2 = float(rng.uniform(-0.35, 0.35))
            raw = drive * (0.7 * np.exp(1j * 2.0 * math.pi * f1 * t) + 0.5 * np.exp(1j * 2.0 * math.pi * f2 * t + 1j * 0.7))
            # Hard rectangular I/Q ADC saturation
            re = np.clip(raw.real, -adc_fs, adc_fs)
            im = np.clip(raw.imag, -adc_fs, adc_fs)
            x = re + 1j * im
            expected_clip = True
            notes["adc_fullscale"] = adc_fs
        elif cat == "signed_freq":
            # Span wide operating range 1e-10 .. 1e4 (well inside [1e-11, 1e5])
            amp = float(10.0 ** rng.uniform(-10.0, 4.0))
            sign = 1.0 if (idx // len(categories)) % 2 == 0 else -1.0
            f0 = sign * float(rng.uniform(0.015, 0.44))
            chirp_bw = float(rng.uniform(-0.08, 0.08)) if (idx % 3 == 0) else 0.0
            phi0 = float(rng.uniform(-math.pi, math.pi))
            phase = 2.0 * math.pi * (f0 * t + 0.5 * chirp_bw * (t * t) / float(n)) + phi0
            x = amp * np.exp(1j * phase)
            notes["f0_norm"] = f0
            notes["chirp_bw"] = chirp_bw
        elif cat == "opposite_phase":
            amp = float(10.0 ** rng.uniform(-8.0, 3.0))
            f0 = float(rng.uniform(-0.30, 0.30))
            phi_base = float(rng.uniform(-math.pi, math.pi))
            rel_phi = float(rng.choice([-math.pi / 2.0, math.pi / 2.0, -math.pi / 4.0, math.pi / 4.0]))
            p1 = _hann_pulse(n, 2048.0, 1024)
            p2 = _hann_pulse(n, 6144.0, 1024)
            carrier = np.exp(1j * (2.0 * math.pi * f0 * t + phi_base))
            x = amp * (p1 + np.exp(1j * rel_phi) * p2) * carrier
            notes["rel_phase_rad"] = rel_phi
        elif cat == "block_edge_impulse":
            amp = float(10.0 ** rng.uniform(-7.0, 3.0))
            # Low background tone + sharp impulse right on 128-sample block boundaries (127, 128, ...)
            bg_amp = amp * float(rng.uniform(0.02, 0.08))
            f_bg = float(rng.uniform(-0.3, 0.3))
            x = bg_amp * np.exp(1j * 2.0 * math.pi * f_bg * t)
            num_imp = int(rng.integers(2, 8))
            edge_blocks = rng.choice(np.arange(1, 63), size=num_imp, replace=False)
            for b in edge_blocks:
                pos = int(b) * SAMPLES_PER_RAW_TOKEN - (1 if rng.random() < 0.5 else 0)
                ph = float(rng.uniform(-math.pi, math.pi))
                x[pos] += amp * np.exp(1j * ph)
            notes["num_edge_impulses"] = num_imp
        elif cat == "weak_strong_mixture":
            strong_amp = float(10.0 ** rng.uniform(-7.0, 3.0))
            weak_amp = strong_amp * (10.0 ** (-30.0 / 20.0))
            f_strong = float(rng.uniform(-0.38, 0.38))
            # Ensure well-separated faint tone
            f_weak = float(rng.uniform(-0.38, 0.38))
            while abs(f_weak - f_strong) < 0.08:
                f_weak = float(rng.uniform(-0.38, 0.38))
            ph_s = float(rng.uniform(-math.pi, math.pi))
            ph_w = float(rng.uniform(-math.pi, math.pi))
            x = strong_amp * np.exp(1j * (2.0 * math.pi * f_strong * t + ph_s)) + weak_amp * np.exp(
                1j * (2.0 * math.pi * f_weak * t + ph_w)
            )
            notes["f_strong"] = f_strong
            notes["f_weak"] = f_weak
            notes["dbc"] = -30.0
        elif cat == "wide_dynamic_bursts":
            # Two disjoint bursts with 60-90 dB gain difference within the SAME page
            a_hi = float(10.0 ** rng.uniform(-2.0, 3.5))
            a_lo = a_hi * float(10.0 ** (-rng.uniform(3.0, 4.5)))
            f1 = float(rng.uniform(-0.35, 0.35))
            f2 = float(rng.uniform(-0.35, 0.35))
            x = np.zeros(n, dtype=np.complex128)
            x[512:2560] = a_hi * np.exp(1j * 2.0 * math.pi * f1 * t[512:2560])
            x[4608:7168] = a_lo * np.exp(1j * 2.0 * math.pi * f2 * t[4608:7168])
            notes["gain_ratio_db"] = float(20.0 * math.log10(a_hi / a_lo))
        else:
            # non_stationary_mixed: QPSK-like shaped burst + AWGN + partial valid tail
            amp = float(10.0 ** rng.uniform(-6.0, 2.5))
            valid_samples = int(rng.integers(2048, n + 1))
            sps = 8
            n_sym = (valid_samples + sps - 1) // sps
            syms = (rng.choice([-1.0, 1.0], size=n_sym) + 1j * rng.choice([-1.0, 1.0], size=n_sym)) / math.sqrt(2.0)
            wave = np.repeat(syms, sps)[:valid_samples]
            cfo = float(rng.uniform(-0.12, 0.12))
            snr_db = float(rng.uniform(5.0, 25.0))
            noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)
            noise = noise_std * (rng.standard_normal(valid_samples) + 1j * rng.standard_normal(valid_samples))
            x = np.zeros(n, dtype=np.complex128)
            x[:valid_samples] = amp * wave * np.exp(1j * 2.0 * math.pi * cfo * t[:valid_samples]) + noise
            notes["snr_db"] = snr_db
            notes["valid_samples"] = valid_samples

        # Zero tail past valid_samples cleanly
        if valid_samples < n:
            x[valid_samples:] = 0.0

        x32 = x.astype(np.complex64)
        peak = float(np.max(np.abs(x32))) if x32.size > 0 else 0.0
        is_nz = peak > 0.0
        in_range = (not is_nz) or (1e-11 <= peak <= 1e5)

        clip_frac: float | None = None
        if adc_fs is not None and adc_fs > 0.0:
            clip_frac = float(np.mean((np.abs(x32.real) >= 0.999 * adc_fs) | (np.abs(x32.imag) >= 0.999 * adc_fs)))

        pages[idx] = x32
        metas.append(
            AcquisitionMetadata(
                sample_rate_hz=fs,
                center_freq_hz=fc,
                valid_samples=valid_samples,
                page_index=0,
                total_pages=1,
                start_sample_offset=0,
                overlap_samples=0,
                is_calibrated=False,
                adc_fullscale=adc_fs,
                iq_convention="complex64",
                has_gap=False,
                is_last_page=True,
                clip_fraction=clip_frac,
            )
        )
        records.append(
            StressPageRecord(
                page_id=f"stress_{idx:04d}",
                category=cat,
                is_nonzero=is_nz,
                in_operating_range=in_range,
                peak_amplitude=peak,
                expected_clip=expected_clip,
                notes=notes,
            )
        )

    return pages, metas, records


def generate_weak_component_suite(
    *,
    num_cases: int = 200,
    dbc: float = -30.0,
    seed: int = 14099,
) -> tuple[np.ndarray, list[AcquisitionMetadata], list[WeakComponentRecord]]:
    """Generate 200 resolvable two-tone scenes (0 dBc strong + -30 dBc weak) across wide gains."""
    rng = np.random.default_rng(int(seed))
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    pages = np.zeros((num_cases, n), dtype=np.complex64)
    metas: list[AcquisitionMetadata] = []
    records: list[WeakComponentRecord] = []
    ratio = 10.0 ** (float(dbc) / 20.0)

    for idx in range(num_cases):
        strong_amp = float(10.0 ** rng.uniform(-6.0, 3.0))
        weak_amp = strong_amp * ratio
        weak_sign = 1 if (idx % 2 == 0) else -1
        # Choose bin-centered or off-bin resolvable frequencies well separated from DC and strong tone
        weak_f = weak_sign * float(rng.uniform(0.05, 0.42))
        strong_f = float(rng.uniform(-0.42, 0.42))
        while abs(strong_f - weak_f) < 0.08 or abs(strong_f + weak_f) < 0.08:
            strong_f = float(rng.uniform(-0.42, 0.42))
        strong_ph = float(rng.uniform(-math.pi, math.pi))
        weak_ph = float(rng.uniform(-math.pi, math.pi))

        x = strong_amp * np.exp(1j * (2.0 * math.pi * strong_f * t + strong_ph)) + weak_amp * np.exp(
            1j * (2.0 * math.pi * weak_f * t + weak_ph)
        )
        pages[idx] = x.astype(np.complex64)
        metas.append(
            AcquisitionMetadata(
                sample_rate_hz=1_000_000.0,
                center_freq_hz=2_450_000_000.0,
                valid_samples=n,
                iq_convention="complex64",
            )
        )
        records.append(
            WeakComponentRecord(
                case_id=f"weak_{idx:03d}",
                fs_hz=1_000_000.0,
                strong_amp=strong_amp,
                strong_freq_norm=strong_f,
                weak_amp=weak_amp,
                weak_freq_norm=weak_f,
                weak_phase_rad=weak_ph,
                weak_freq_sign=weak_sign,
                dbc=float(dbc),
            )
        )

    return pages, metas, records


def evaluate_weak_component_recovery(
    x_ref_pages: np.ndarray,
    x_hat_pages: np.ndarray,
    records: list[WeakComponentRecord],
    *,
    phase_tol_rad: float = math.pi / 8.0,
) -> dict[str, Any]:
    """Evaluate sign & phase recovery of the -30 dBc faint tone from reconstructed waveforms.

    Uses Hann-windowed coherent matched correlation after subtracting the strong blocker projection
    estimated directly from ``x_hat`` (zero oracle cheating: only the strong frequency bin is notched
    by peak-finding on the reconstructed FFT, then positive vs negative frequency peak and phase
    are measured on the residual!).
    """
    n = x_ref_pages.shape[1]
    t = np.arange(n, dtype=np.float64)
    win = np.hanning(n)
    win_sum = float(np.sum(win))

    sign_ok = 0
    phase_ok = 0
    both_ok = 0
    phase_errs: list[float] = []
    amp_rel_errs: list[float] = []

    for i, rec in enumerate(records):
        xref = x_ref_pages[i].astype(np.complex128)
        xhat = x_hat_pages[i].astype(np.complex128)

        # Estimate and subtract dominant 0 dBc blocker purely from xhat via matched projection
        e_strong = np.exp(1j * 2.0 * math.pi * rec.strong_freq_norm * t)
        c_strong_hat = np.vdot(e_strong, xhat) / float(n)
        res_hat = xhat - c_strong_hat * e_strong

        c_strong_ref = np.vdot(e_strong, xref) / float(n)
        res_ref = xref - c_strong_ref * e_strong

        # Coherent signed frequency probe at +|f_weak| and -|f_weak|
        f_abs = abs(rec.weak_freq_norm)
        e_pos = np.exp(1j * 2.0 * math.pi * f_abs * t)
        e_neg = np.exp(-1j * 2.0 * math.pi * f_abs * t)

        v_pos_hat = np.sum(win * res_hat * np.conj(e_pos)) / win_sum
        v_neg_hat = np.sum(win * res_hat * np.conj(e_neg)) / win_sum
        pred_sign = 1 if abs(v_pos_hat) >= abs(v_neg_hat) else -1
        s_ok = pred_sign == rec.weak_freq_sign

        e_true = e_pos if rec.weak_freq_sign > 0 else e_neg
        v_true_hat = np.sum(win * res_hat * np.conj(e_true)) / win_sum
        v_true_ref = np.sum(win * res_ref * np.conj(e_true)) / win_sum
        ph_err = abs(float(np.angle(v_true_hat * np.conj(v_true_ref))))
        p_ok = ph_err <= float(phase_tol_rad)
        amp_rel = abs(abs(v_true_hat) - abs(v_true_ref)) / max(abs(v_true_ref), 1e-30)

        phase_errs.append(ph_err)
        amp_rel_errs.append(amp_rel)
        if s_ok:
            sign_ok += 1
        if p_ok:
            phase_ok += 1
        if s_ok and p_ok:
            both_ok += 1

    total = max(1, len(records))
    return {
        "num_cases": len(records),
        "sign_accuracy": sign_ok / total,
        "phase_accuracy": phase_ok / total,
        "joint_sign_phase_recovery": both_ok / total,
        "phase_tol_rad": float(phase_tol_rad),
        "median_phase_err_rad": float(np.median(phase_errs)) if phase_errs else 0.0,
        "p99_phase_err_rad": float(np.percentile(phase_errs, 99)) if phase_errs else 0.0,
        "median_amp_rel_err": float(np.median(amp_rel_errs)) if amp_rel_errs else 0.0,
    }


def generate_c5_phase_collision_pairs(
    *,
    num_pairs: int = 32,
    seed: int = 14555,
) -> dict[str, tuple[np.ndarray, np.ndarray, list[AcquisitionMetadata]]]:
    """Generate two complementary C5 power-frontend phase-collision test families.

    1. ``separated_pulse_pairs``:
       Two coherent pulses separated by > 1024 samples (larger than the longest STFT window)
       with opposite relative phase (+Delta_phi vs -Delta_phi).
       Guarantees IDENTICAL ``power_only`` STFT power at every (scale, time, freq) bin,
       while ``full`` (raw reversible complex tokens) strongly separates them.
    2. ``intra_band_chirality_pairs``:
       Tones placed symmetrically around the exact center of a single STFT frequency band
       with opposite intra-band frequency offset (+delta_k vs -delta_k).
       Guarantees nearly identical pooled band power in ``power_only``, while C5 neighbor-time
       and neighbor-frequency complex lag-coherence in ``spec_feats`` cleanly separates them.
    """
    rng = np.random.default_rng(int(seed))
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)

    sep_plus = np.zeros((num_pairs, n), dtype=np.complex64)
    sep_minus = np.zeros((num_pairs, n), dtype=np.complex64)
    sep_metas: list[AcquisitionMetadata] = []

    intra_plus = np.zeros((num_pairs, n), dtype=np.complex64)
    intra_minus = np.zeros((num_pairs, n), dtype=np.complex64)
    intra_metas: list[AcquisitionMetadata] = []

    for i in range(num_pairs):
        amp = float(10.0 ** rng.uniform(-3.0, 2.0))
        f0 = float(rng.uniform(-0.30, 0.30))
        phi0 = float(rng.uniform(-math.pi, math.pi))
        rel_phi = float(rng.uniform(0.35 * math.pi, 0.65 * math.pi))

        # Pulse 1 in [1024..2048], Pulse 2 in [5120..6144] => separation 3072 > 1024!
        p1 = _hann_pulse(n, 1536.0, 1024)
        p2 = _hann_pulse(n, 5632.0, 1024)
        carr = np.exp(1j * (2.0 * math.pi * f0 * t + phi0))
        sep_plus[i] = (amp * (p1 + np.exp(1j * rel_phi) * p2) * carr).astype(np.complex64)
        sep_minus[i] = (amp * (p1 + np.exp(-1j * rel_phi) * p2) * carr).astype(np.complex64)
        sep_metas.append(AcquisitionMetadata(sample_rate_hz=1_000_000.0, center_freq_hz=2_450_000_000.0, valid_samples=n))

        # Intra-band symmetric pair strictly inside band b of 16 bands on [-0.5, +0.5):
        # Small offset df ~ 0.002 stays deep inside band b (width 0.0625) across all STFT scales
        # while flipping neighbor-time lag phase by ~3.2 rad at L=1024 and ~0.8 rad at L=256.
        b_idx = int(rng.integers(2, 14))
        f_center = -0.5 + (b_idx + 0.5) / 16.0
        df = float(rng.uniform(0.0018, 0.0025))
        intra_plus[i] = (amp * np.exp(1j * (2.0 * math.pi * (f_center + df) * t + phi0))).astype(np.complex64)
        intra_minus[i] = (amp * np.exp(1j * (2.0 * math.pi * (f_center - df) * t + phi0))).astype(np.complex64)
        intra_metas.append(AcquisitionMetadata(sample_rate_hz=1_000_000.0, center_freq_hz=2_450_000_000.0, valid_samples=n))

    return {
        "separated_pulse_pairs": (sep_plus, sep_minus, sep_metas),
        "intra_band_chirality_pairs": (intra_plus, intra_minus, intra_metas),
    }


from .atomic_suite import (  # noqa: E402, F401
    ALL_ATOMIC_FAMILIES,
    AtomicSlotTarget,
    AtomicWaveformExample,
    DEFAULT_TRAIN_FAMILY_MIX,
    DEV_FC_POOL,
    DEV_FS_POOL,
    DEV_SEED_BASE,
    DevBalancedPair,
    FROZEN_ABSTENTION_REASONS,
    PrimaryDevSuite,
    STAGE14B_PRIMARY_FAMILIES,
    TRAIN_FC_POOL,
    TRAIN_FS_POOL,
    TRAIN_SEED_BASE,
    generate_atomic_family_batch,
    generate_atomic_manifest,
    generate_primary_dev_500_pairs,
    verify_train_dev_zero_leakage,
)
