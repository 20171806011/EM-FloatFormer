"""Byte-exact equal-power C5 relative phase blind panel generator.

Implements the exact protocol locked with Dot / 3x GPT-6.3 Astra persistent:
  - For each independent mother root:
      1. Generate one unit-modulus pilot sequence s of length 512 with a random
         global carrier phase theta_0.
      2. Draw two independent circularly symmetric complex AWGN vectors n_A, n_B
         (zero noise for clean dev self-check; fixed SNR = 10 dB for main blind panel).
      3. Set A = s + n_A and U = s + n_B.
      4. Construct B_+ = +1j * U = (-Im(U), +Re(U)) and B_- = -B_+ = (+Im(U), -Re(U))
         with exact IEEE-754 sign-bit / real-imag permutation (zero trig roundoff)
         and canonicalized +0.0 zeros.
      5. Embed A in [1024, 1536) and B_+/- in [5120, 5632) inside an 8192-sample
         complex64 page with exact +0.0 guard intervals (3584-sample separation >>
         max Hann STFT window 1024 -> zero cross-boundary STFT power leakage).
  - Guarantees exact float64 pointwise squared-power equality AND byte-identical
    `power_only` frontend embeddings (after canonicalizing -0.0 -> +0.0).
  - Strictly segregates disjoint seed namespaces:
      * clean_dev: 4 roots (development self-check, never enters blind n=32)
      * icl_calib: 4 roots (independent continuous ICL demonstration pool, disjoint from blind)
      * blind_main: 32 independent sealed roots (primary n=32 denominator; 32 x 2 signs x 2 orders = 128 queries/arm)
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import math
import numpy as np

PAGE_SAMPLES = 8192
BURST_LEN = 512
START_A = 1024
START_B = 5120
DEFAULT_SNR_DB = 10.0

# Strictly disjoint public deterministic seed namespaces (zero overlap by construction)
SEED_CLEAN_DEV = 1651000
SEED_ICL_CALIB = 1652000
SEED_BLIND_MAIN = 1653000


@dataclass(frozen=True)
class C5MotherRoot:
    root_id: str
    split: str  # "clean_dev", "icl_calib", "blind_main"
    root_index: int
    snr_db: float | None  # None means noiseless clean_dev
    start_a: int
    start_b: int
    burst_len: int
    page_pos: np.ndarray  # complex64 [8192], true relative phase +pi/2
    page_neg: np.ndarray  # complex64 [8192], true relative phase -pi/2
    raw_im_pos: float
    raw_im_neg: float
    pointwise_power_exact_equal: bool
    page_pos_sha256: str
    page_neg_sha256: str


def canonicalize_complex64(arr: np.ndarray) -> np.ndarray:
    """Normalize -0.0 -> +0.0 in both real and imaginary parts of a complex64 array."""
    c = np.asarray(arr, dtype=np.complex64)
    re = np.where(c.real == np.float32(0.0), np.float32(0.0), c.real)
    im = np.where(c.imag == np.float32(0.0), np.float32(0.0), c.imag)
    out = (re + 1j * im).astype(np.complex64)
    if not (np.isfinite(out.real).all() and np.isfinite(out.imag).all()):
        raise ValueError("Non-finite complex64 sample encountered")
    return np.ascontiguousarray(out)


def exact_quadrature_twin(u: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Return (B_+, B_-) = (+i * U, -i * U) via exact real/imag swap + sign flip."""
    u64 = canonicalize_complex64(u)
    re = u64.real
    im = u64.imag
    b_pos = canonicalize_complex64((-im) + 1j * re)
    b_neg = canonicalize_complex64(im + 1j * (-re))
    return b_pos, b_neg


def exact_pointwise_power_equal(x: np.ndarray, y: np.ndarray) -> bool:
    """Check exact float64 widened pointwise squared magnitude equality (no tolerance)."""
    px = x.real.astype(np.float64) ** 2 + x.imag.astype(np.float64) ** 2
    py = y.real.astype(np.float64) ** 2 + y.imag.astype(np.float64) ** 2
    return bool(np.array_equal(px, py))


def raw_cross_burst_im(page: np.ndarray, start_a: int = START_A, start_b: int = START_B, burst_len: int = BURST_LEN) -> float:
    """Frozen analytical raw phase witness: Im(<A, B>) = Im(sum(conj(A) * B))."""
    a = page[start_a : start_a + burst_len].astype(np.complex128)
    b = page[start_b : start_b + burst_len].astype(np.complex128)
    return float(np.imag(np.vdot(a, b)))


def build_c5_root(
    *,
    split: str,
    root_index: int,
    seed: int,
    snr_db: float | None,
    start_a: int = START_A,
    start_b: int = START_B,
    burst_len: int = BURST_LEN,
) -> C5MotherRoot:
    """Construct one independent C5 mother root with exact equal pointwise power."""
    if start_b - (start_a + burst_len) < 1024:
        raise ValueError("Guard interval between bursts must be >= 1024 samples (max Hann STFT window)")
    rng = np.random.default_rng(seed)
    angles = rng.uniform(-math.pi, math.pi, size=burst_len)
    global_ph = float(rng.uniform(-math.pi, math.pi))
    pilot = np.exp(1j * (angles + global_ph)).astype(np.complex64)

    if snr_db is None:
        a = canonicalize_complex64(pilot)
        u = canonicalize_complex64(pilot)
    else:
        noise_var = 1.0 / (10.0 ** (float(snr_db) / 10.0))
        sigma = math.sqrt(noise_var / 2.0)
        n_a = (sigma * (rng.standard_normal(burst_len) + 1j * rng.standard_normal(burst_len))).astype(np.complex64)
        n_b = (sigma * (rng.standard_normal(burst_len) + 1j * rng.standard_normal(burst_len))).astype(np.complex64)
        a = canonicalize_complex64(pilot + n_a)
        u = canonicalize_complex64(pilot + n_b)

    b_pos, b_neg = exact_quadrature_twin(u)

    page_pos = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    page_neg = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    page_pos[start_a : start_a + burst_len] = a
    page_pos[start_b : start_b + burst_len] = b_pos
    page_neg[start_a : start_a + burst_len] = a
    page_neg[start_b : start_b + burst_len] = b_neg
    page_pos = canonicalize_complex64(page_pos)
    page_neg = canonicalize_complex64(page_neg)

    pw_eq = exact_pointwise_power_equal(page_pos, page_neg)
    if not pw_eq:
        raise AssertionError(f"Pointwise power failed exact equality on {split}_{root_index}")

    im_pos = raw_cross_burst_im(page_pos, start_a, start_b, burst_len)
    im_neg = raw_cross_burst_im(page_neg, start_a, start_b, burst_len)

    return C5MotherRoot(
        root_id=f"{split}_r{root_index:02d}",
        split=split,
        root_index=root_index,
        snr_db=snr_db,
        start_a=start_a,
        start_b=start_b,
        burst_len=burst_len,
        page_pos=page_pos,
        page_neg=page_neg,
        raw_im_pos=im_pos,
        raw_im_neg=im_neg,
        pointwise_power_exact_equal=pw_eq,
        page_pos_sha256=hashlib.sha256(page_pos.tobytes()).hexdigest(),
        page_neg_sha256=hashlib.sha256(page_neg.tobytes()).hexdigest(),
    )


def build_all_panels(
    *,
    n_clean_dev: int = 4,
    n_icl_calib: int = 4,
    n_blind_main: int = 32,
    snr_db: float = DEFAULT_SNR_DB,
) -> dict[str, list[C5MotherRoot]]:
    """Build strictly disjoint clean_dev, icl_calib, and blind_main root panels."""
    clean_dev = [
        build_c5_root(split="clean_dev", root_index=i, seed=SEED_CLEAN_DEV + i, snr_db=None)
        for i in range(n_clean_dev)
    ]
    icl_calib = [
        build_c5_root(split="icl_calib", root_index=i, seed=SEED_ICL_CALIB + i, snr_db=snr_db)
        for i in range(n_icl_calib)
    ]
    blind_main = [
        build_c5_root(split="blind_main", root_index=i, seed=SEED_BLIND_MAIN + i, snr_db=snr_db)
        for i in range(n_blind_main)
    ]
    # Assert zero page-hash collision across all splits
    all_hashes = [r.page_pos_sha256 for s in (clean_dev, icl_calib, blind_main) for r in s] + [
        r.page_neg_sha256 for s in (clean_dev, icl_calib, blind_main) for r in s
    ]
    if len(all_hashes) != len(set(all_hashes)):
        raise AssertionError("Duplicate waveform page detected across panels")
    return {
        "clean_dev": clean_dev,
        "icl_calib": icl_calib,
        "blind_main": blind_main,
    }


def make_global_phase_rotated_copy(page: np.ndarray, phase_rad: float) -> np.ndarray:
    """Multiply an entire complex page by a uniform global phase exp(i * phase_rad)."""
    rot = np.complex64(math.cos(phase_rad) + 1j * math.sin(phase_rad))
    return canonicalize_complex64(page * rot)


def make_zero_signal_page() -> np.ndarray:
    """Exact +0.0 empty control page."""
    return np.zeros(PAGE_SAMPLES, dtype=np.complex64)
