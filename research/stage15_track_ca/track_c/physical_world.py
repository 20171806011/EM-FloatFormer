"""Shared complex baseband physical recording generator for Track C.

One underlying physical recording model produces strictly label-free complex
baseband I/Q pages (length 8192) for BOTH Exam 1 (codeword stress) and Exam 2
(physical inference & unidentifiability), plus exact non-leaky acquisition
metadata. No private seeds, heldout keys, or model weights are touched.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import numpy as np

PAGE_SAMPLES = 8192
PACKET_SAMPLES = 768
REGION_BINS = 128
QPSK_CONSTELLATION = np.array([1.0 + 0.0j, 0.0 + 1.0j, -1.0 + 0.0j, 0.0 - 1.0j], dtype=np.complex128)
C4_PHASES = np.array([1.0 + 0.0j, 0.0 + 1.0j, -1.0 + 0.0j, 0.0 - 1.0j], dtype=np.complex128)


@dataclass(frozen=True)
class PublicMetadata:
    """Strictly whitelisted acquisition metadata (zero labels/identities)."""
    sample_rate_hz: float
    page_samples: int
    calibrated_adc: bool
    adc_scale_volts_per_unit: float | None
    known_tx_clock_offset: bool
    known_tx_waveform: bool


def synthesize_qpsk_burst(
    symbols: np.ndarray,
    *,
    sps: int,
    cfo_cycles_per_sample: float = 0.0,
    phase_rad: float = 0.0,
    amplitude: float = 1.0,
    chirp_rate: float = 0.0,
) -> np.ndarray:
    """Render a complex baseband rectangular-pulse QPSK burst."""
    if sps < 1:
        raise ValueError("sps must be >= 1")
    wave = np.repeat(symbols.astype(np.complex128), sps)[:PACKET_SAMPLES]
    n = np.arange(len(wave), dtype=np.float64)
    carrier = np.exp(1j * (2.0 * math.pi * (cfo_cycles_per_sample * n + 0.5 * chirp_rate * n * n) + phase_rad))
    return (amplitude * wave * carrier).astype(np.complex128)


def add_complex_awgn(signal: np.ndarray, snr_db: float, rng: np.random.Generator, ref_power: float = 1.0) -> tuple[np.ndarray, float]:
    """Add circularly symmetric complex AWGN at a specified per-sample SNR (dB).

    Returns (noisy_signal, noise_variance_per_complex_sample).
    Note: E[|w|^2] = noise_var, with Re(w), Im(w) ~ N(0, noise_var / 2).
    """
    noise_var = ref_power / (10.0 ** (snr_db / 10.0))
    sigma = math.sqrt(noise_var / 2.0)
    noise = sigma * (rng.standard_normal(signal.shape) + 1j * rng.standard_normal(signal.shape))
    return (signal + noise).astype(np.complex128), float(noise_var)


def embed_two_bursts_in_page(
    burst_early: np.ndarray,
    burst_late: np.ndarray,
    *,
    start_early: int,
    start_late: int,
    snr_db: float,
    rng: np.random.Generator,
    shared_noise: np.ndarray | None = None,
) -> tuple[np.ndarray, float]:
    """Place two disjoint bursts into an 8192-sample baseband page with AWGN."""
    if not (0 <= start_early and start_early + len(burst_early) <= start_late and start_late + len(burst_late) <= PAGE_SAMPLES):
        raise ValueError("Bursts must be disjoint, ordered, and within [0, 8192]")
    page = np.zeros(PAGE_SAMPLES, dtype=np.complex128)
    page[start_early : start_early + len(burst_early)] += burst_early
    page[start_late : start_late + len(burst_late)] += burst_late
    noise_var = 1.0 / (10.0 ** (snr_db / 10.0))
    if shared_noise is not None:
        if shared_noise.shape != (PAGE_SAMPLES,):
            raise ValueError("shared_noise shape mismatch")
        return (page + shared_noise).astype(np.complex128), float(noise_var)
    noisy, var = add_complex_awgn(page, snr_db=snr_db, rng=rng, ref_power=1.0)
    return noisy, var


def demod_soft_symbols(
    page: np.ndarray,
    *,
    start: int,
    sps: int,
    noise_var: float,
    cfo_cycles_per_sample: float = 0.0,
) -> tuple[np.ndarray, np.ndarray]:
    """Matched integrate-and-dump soft QPSK symbol estimator with exact symbol variance."""
    seg = page[start : start + PACKET_SAMPLES]
    n = np.arange(len(seg), dtype=np.float64)
    if cfo_cycles_per_sample != 0.0:
        seg = seg * np.exp(-1j * 2.0 * math.pi * cfo_cycles_per_sample * n)
    n_sym = (PACKET_SAMPLES + sps - 1) // sps
    z = np.empty(n_sym, dtype=np.complex128)
    var = np.empty(n_sym, dtype=np.float64)
    for idx in range(n_sym):
        lo = idx * sps
        hi = min(PACKET_SAMPLES, lo + sps)
        cnt = hi - lo
        z[idx] = seg[lo:hi].mean()
        # Complex variance of average of cnt samples is noise_var / cnt;
        # per real/imag axis variance is noise_var / (2 * cnt).
        var[idx] = max(1e-12, noise_var / (2.0 * cnt))
    return z, var
