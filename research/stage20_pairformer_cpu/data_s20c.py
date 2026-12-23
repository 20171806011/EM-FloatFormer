"""Stage 20C (EMFF_STAGE20_PAIR_CPU_V1) locked data generator, exact ADC/C4, and dual oracles.

Implements Contract EMFF-S20-21-A63-v1 Sections 2.1-2.3 and 6.2 verbatim:
- Domain: EMFF_STAGE20_PAIR_CPU_V1
- Seeding: tag = prefix|split|panel|r%06d|stream (UTF-8), SHA256[:16] big-endian -> PCG64
- Grid: g in {0, 0.25, 0.5, 1, 2, 4} rad x SNR in {0, 10, 20} dB x panel in {C1, CAB, C2} x 64 roots
  = 18 x 64 x 3 = 3,456 roots
- Geometry: L=512, Hhop=128, T=8192, neighbor spacing d_i in {7, 9, 12, 15}, sum(d) <= 60,
  s0 ~ Unif{0, ..., 60 - sum(d)}
- CFO split: random permutation assigns floor(nslot/2) slots to -g/(2L) and rest to +g/(2L),
  centered time axis tau = t - (L-1)/2
- Noise & ADC: whole-page AWGN added at base phase 0 BEFORE roundTiesToEven(2048 * [I, Q]) in
  [-32767, 32767] int16, then exact C4 rot_q4, half-window pi-jump, and 11 CF64 interventions
- Dual independent oracles (O1 generator truth vs O2 raw-IQ derotation) + exact int64/FP32/FP64
  pointwise power invariance verification.
"""
from __future__ import annotations

import hashlib
import itertools
import math
from dataclasses import dataclass
from typing import Any, Literal, Sequence

import numpy as np

DOMAIN_PREFIX: str = "EMFF_STAGE20_PAIR_CPU_V1"

PAGE_LEN: int = 8192
BURST_LEN: int = 512
HALF_BURST_LEN: int = 256
HOP_LEN: int = 128
PAGE_BLOCKS: int = PAGE_LEN // HOP_LEN  # 64
MAX_START_BLOCK: int = (PAGE_LEN - BURST_LEN) // HOP_LEN  # 60
MAX_SLOTS: int = 4

NEIGHBOR_SPACINGS: tuple[int, ...] = (7, 9, 12, 15)
G_GRID_RAD: tuple[float, ...] = (0.0, 0.25, 0.5, 1.0, 2.0, 4.0)
SNR_GRID_DB: tuple[float, ...] = (0.0, 10.0, 20.0)
PANELS: tuple[str, ...] = ("C1", "CAB", "C2")
N_ROOTS_PER_CELL: int = 64

ADC_SCALE: float = 2048.0
ADC_MIN_I16: int = -32767
ADC_MAX_I16: int = 32767

PAIR_INDICES_4: tuple[tuple[int, int], ...] = (
    (0, 1),
    (0, 2),
    (0, 3),
    (1, 2),
    (1, 3),
    (2, 3),
)
PAIR_INDICES_3: tuple[tuple[int, int], ...] = ((0, 1), (0, 2), (1, 2))
LETTERS_4: tuple[str, str, str, str] = ("A", "B", "C", "D")

PanelName = Literal["C1", "CAB", "C2"]


# =============================================================================
# 1. Deterministic Seeding (Section 2.1)
# =============================================================================


def make_root_tag(
    split: str,
    panel: str,
    root_idx: int,
    stream: str,
    *,
    prefix: str = DOMAIN_PREFIX,
) -> str:
    """Build locked UTF-8 pipe-separated tag: prefix|split|panel|r%06d|stream."""
    if any("\n" in x or "\r" in x or "|" in x for x in (prefix, split, panel, stream)):
        raise ValueError("Tag components must not contain pipe or newline characters")
    return f"{prefix}|{split}|{panel}|r{int(root_idx):06d}|{stream}"


def derive_seed(
    split: str,
    panel: str,
    root_idx: int,
    stream: str,
    *,
    prefix: str = DOMAIN_PREFIX,
) -> int:
    """Public-domain 128-bit big-endian seed from SHA256(tag)[:16]."""
    tag = make_root_tag(split, panel, root_idx, stream, prefix=prefix)
    digest = hashlib.sha256(tag.encode("utf-8")).digest()
    return int.from_bytes(digest[:16], "big")


def derive_rng(
    split: str,
    panel: str,
    root_idx: int,
    stream: str,
    *,
    prefix: str = DOMAIN_PREFIX,
) -> np.random.Generator:
    """Return deterministic NumPy PCG64 Generator for the given stream."""
    return np.random.Generator(np.random.PCG64(derive_seed(split, panel, root_idx, stream, prefix=prefix)))


def grid_split_name(g_idx: int, snr_idx: int) -> str:
    return f"grid:{int(g_idx)}:{int(snr_idx)}"


# =============================================================================
# 2. Exact ADC Quantization, Binary32 Conversion, C4 Rotation & Power Checks
# =============================================================================


def centered_tau(length: int = BURST_LEN) -> np.ndarray:
    """Centered time grid tau = t - (L - 1)/2 in FP64."""
    return np.arange(int(length), dtype=np.float64) - 0.5 * float(int(length) - 1)


def canonicalize_f32_zero(arr: np.ndarray) -> np.ndarray:
    out = np.asarray(arr, dtype=np.float32)
    return np.where(out == 0.0, np.float32(0.0), out).astype(np.float32)


def canonicalize_f64_zero(arr: np.ndarray) -> np.ndarray:
    out = np.asarray(arr, dtype=np.float64)
    return np.where(out == 0.0, np.float64(0.0), out).astype(np.float64)


def canonicalize_complex64(z: np.ndarray) -> np.ndarray:
    c = np.asarray(z, dtype=np.complex64)
    re = canonicalize_f32_zero(c.real)
    im = canonicalize_f32_zero(c.imag)
    return (re + 1j * im).astype(np.complex64)


def canonicalize_complex128(z: np.ndarray) -> np.ndarray:
    c = np.asarray(z, dtype=np.complex128)
    re = canonicalize_f64_zero(c.real)
    im = canonicalize_f64_zero(c.imag)
    return (re + 1j * im).astype(np.complex128)


def quantize_f64_to_adc_i16(z_f64: np.ndarray) -> np.ndarray:
    """Quantize FP64 complex signal via roundTiesToEven(2048 * [I, Q]) into [-32767, 32767] int16.

    Fail-closed: raises OverflowError if any sample falls outside [-32767, 32767] or is non-finite.
    NEVER clips, saturates, or negates -32768.
    """
    z = np.asarray(z_f64, dtype=np.complex128)
    if not (np.all(np.isfinite(z.real)) and np.all(np.isfinite(z.imag))):
        raise ValueError("Non-finite value passed to quantize_f64_to_adc_i16")
    re_q = np.rint(z.real * ADC_SCALE)
    im_q = np.rint(z.imag * ADC_SCALE)
    lo = float(min(np.min(re_q), np.min(im_q)))
    hi = float(max(np.max(re_q), np.max(im_q)))
    if lo < float(ADC_MIN_I16) or hi > float(ADC_MAX_I16):
        raise OverflowError(
            f"ADC quantization out of symmetric int16 range [{ADC_MIN_I16}, {ADC_MAX_I16}]: got [{lo}, {hi}]"
        )
    return np.stack([re_q.astype(np.int16), im_q.astype(np.int16)], axis=-1)


def adc_i16_to_c64(iq_i16: np.ndarray) -> np.ndarray:
    """Exact binary32 conversion int16 / 2048 with +0.0 canonicalization."""
    arr = np.asarray(iq_i16)
    if arr.dtype != np.int16 or arr.shape[-1] != 2:
        raise ValueError(f"Expected int16[..., 2], got dtype={arr.dtype}, shape={arr.shape}")
    inv_scale = np.float32(1.0 / ADC_SCALE)
    re = canonicalize_f32_zero(arr[..., 0].astype(np.float32) * inv_scale)
    im = canonicalize_f32_zero(arr[..., 1].astype(np.float32) * inv_scale)
    return (re + 1j * im).astype(np.complex64)


def adc_i16_to_c128(iq_i16: np.ndarray) -> np.ndarray:
    """Exact FP64 promotion of the binary32 ADC samples."""
    c64 = adc_i16_to_c64(iq_i16)
    return canonicalize_complex128(c64.astype(np.complex128))


def rot_q4_i16(iq_i16: np.ndarray, k: int) -> np.ndarray:
    """Exact C4 rotation on signed int16 [I, Q] promoted via int32, forbidding -32768.

    k mod 4: 0 -> (I, Q), 1 -> (-Q, I), 2 -> (-I, -Q), 3 -> (Q, -I).
    """
    arr = np.asarray(iq_i16)
    if arr.dtype != np.int16 or arr.shape[-1] != 2:
        raise ValueError(f"Expected int16[..., 2], got dtype={arr.dtype}, shape={arr.shape}")
    i32 = arr[..., 0].astype(np.int32)
    q32 = arr[..., 1].astype(np.int32)
    if int(np.min(i32)) < ADC_MIN_I16 or int(np.min(q32)) < ADC_MIN_I16:
        raise OverflowError("rot_q4_i16 forbids min-int (-32768) sample")
    km = int(k) % 4
    if km == 0:
        ri, rq = i32, q32
    elif km == 1:
        ri, rq = -q32, i32
    elif km == 2:
        ri, rq = -i32, -q32
    else:
        ri, rq = q32, -i32
    if (
        int(np.min(ri)) < ADC_MIN_I16
        or int(np.max(ri)) > ADC_MAX_I16
        or int(np.min(rq)) < ADC_MIN_I16
        or int(np.max(rq)) > ADC_MAX_I16
    ):
        raise OverflowError("rot_q4_i16 result exceeded [-32767, 32767]")
    return np.stack([ri.astype(np.int16), rq.astype(np.int16)], axis=-1)


def canonical_power_i64(iq_i16: np.ndarray) -> np.ndarray:
    """Exact int64 pointwise power I^2 + Q^2."""
    arr = np.asarray(iq_i16, dtype=np.int64)
    return arr[..., 0] * arr[..., 0] + arr[..., 1] * arr[..., 1]


def canonical_power_f32(z_c64: np.ndarray) -> np.ndarray:
    """Exact commutative binary32 pointwise power min(I^2, Q^2) + max(I^2, Q^2) with +0.0."""
    c = canonicalize_complex64(z_c64)
    i2 = np.square(c.real, dtype=np.float32)
    q2 = np.square(c.imag, dtype=np.float32)
    p = np.minimum(i2, q2) + np.maximum(i2, q2)
    return canonicalize_f32_zero(p)


def canonical_power_f64(z: np.ndarray) -> np.ndarray:
    """Exact commutative FP64 pointwise power min(I^2, Q^2) + max(I^2, Q^2) with +0.0."""
    c = canonicalize_complex128(z)
    i2 = np.square(c.real, dtype=np.float64)
    q2 = np.square(c.imag, dtype=np.float64)
    p = np.minimum(i2, q2) + np.maximum(i2, q2)
    return canonicalize_f64_zero(p)


def verify_c4_invariance(
    iq_before: np.ndarray,
    iq_after: np.ndarray,
    *,
    k: int | None = None,
    target_slice: slice | None = None,
) -> None:
    """Verify exact int64, FP32, and FP64 pointwise power bit-identity, inverse, and non-target samples."""
    p64_a = canonical_power_i64(iq_before)
    p64_b = canonical_power_i64(iq_after)
    if not np.array_equal(p64_a, p64_b):
        raise AssertionError("int64 pointwise power mismatch under C4 rotation")

    c64_a = adc_i16_to_c64(iq_before)
    c64_b = adc_i16_to_c64(iq_after)
    pf32_a = canonical_power_f32(c64_a)
    pf32_b = canonical_power_f32(c64_b)
    if not np.array_equal(pf32_a.view(np.uint32), pf32_b.view(np.uint32)):
        raise AssertionError("FP32 pointwise power bit-pattern mismatch under C4 rotation")

    pf64_a = canonical_power_f64(c64_a)
    pf64_b = canonical_power_f64(c64_b)
    if not np.array_equal(pf64_a.view(np.uint64), pf64_b.view(np.uint64)):
        raise AssertionError("FP64 pointwise power bit-pattern mismatch under C4 rotation")

    if target_slice is not None and k is not None:
        inv_slice = rot_q4_i16(iq_after[target_slice], (-int(k)) % 4)
        if not np.array_equal(inv_slice, iq_before[target_slice]):
            raise AssertionError("C4 inverse rotation failed on target slice")
        mask = np.ones(iq_before.shape[0], dtype=bool)
        mask[target_slice] = False
        if not np.array_equal(iq_before[mask], iq_after[mask]):
            raise AssertionError("Non-target samples modified by C4 rotation")


def apply_slot_c4_i16(
    page_i16: np.ndarray,
    start_block: int,
    k: int,
    *,
    half_only: Literal["full", "h0", "h1"] = "full",
    verify: bool = True,
) -> np.ndarray:
    """Apply exact C4 rotation k to a single slot (full, h0, or h1) on a copy of page_i16."""
    out = page_i16.copy()
    off = int(start_block) * HOP_LEN
    if half_only == "full":
        sl = slice(off, off + BURST_LEN)
    elif half_only == "h0":
        sl = slice(off, off + HALF_BURST_LEN)
    elif half_only == "h1":
        sl = slice(off + HALF_BURST_LEN, off + BURST_LEN)
    else:
        raise ValueError(f"Invalid half_only={half_only!r}")
    out[sl] = rot_q4_i16(out[sl], k)
    if verify:
        verify_c4_invariance(page_i16, out, k=k, target_slice=sl)
    return out


# =============================================================================
# 3. POWER0, POWERR, NULL Page Constructors (Section 6.4)
# =============================================================================


def make_power0_page(page_c64: np.ndarray) -> np.ndarray:
    """POWER0 = sqrt(P) + 0j from canonical pointwise power P of page_c64."""
    p = canonical_power_f64(page_c64)
    amp = canonicalize_f64_zero(np.sqrt(p))
    return canonicalize_complex128(amp + 0.0j)


def make_powerr_page(page_c64: np.ndarray, psi_t: np.ndarray) -> np.ndarray:
    """POWERR = sqrt(P) * exp(i * psi_t) using root-shared per-sample phases psi_t."""
    p = canonical_power_f64(page_c64)
    amp = np.sqrt(p)
    re = amp * np.cos(psi_t)
    im = amp * np.sin(psi_t)
    return canonicalize_complex128(re + 1j * im)


def make_null_page(length: int = PAGE_LEN) -> np.ndarray:
    """NULL = exact all-zero complex128 page."""
    return np.zeros(int(length), dtype=np.complex128)


# =============================================================================
# 4. Layout, Pilot, CFO, and Noise Sampling (Sections 2.1, 2.2, 6.2)
# =============================================================================


def eligible_spacing_vectors(n_slots: int) -> tuple[tuple[int, ...], ...]:
    """Enumerate all lexicographically ordered spacing vectors d with d_i in {7,9,12,15} and sum(d) <= 60."""
    vecs = [
        v
        for v in itertools.product(NEIGHBOR_SPACINGS, repeat=int(n_slots) - 1)
        if sum(v) <= MAX_START_BLOCK
    ]
    vecs.sort()
    return tuple(vecs)


_ELIGIBLE_D3 = eligible_spacing_vectors(3)
_ELIGIBLE_D4 = eligible_spacing_vectors(4)


def sample_slot_starts(n_slots: int, rng_layout: np.random.Generator) -> tuple[int, ...]:
    """Sample slot start block indices s_0 < ... < s_{n-1} per Sections 2.1 and 6.2."""
    if n_slots == 3:
        pool = _ELIGIBLE_D3
    elif n_slots == 4:
        pool = _ELIGIBLE_D4
    else:
        pool = eligible_spacing_vectors(n_slots)
    d_vec = pool[int(rng_layout.integers(0, len(pool)))]
    s0 = int(rng_layout.integers(0, MAX_START_BLOCK - sum(d_vec) + 1))
    starts = [s0]
    for step in d_vec:
        starts.append(starts[-1] + int(step))
    return tuple(starts)


def sample_unit_qpsk_pilot(rng_pilot: np.random.Generator, length: int = BURST_LEN) -> np.ndarray:
    """Pilot exp(i * theta) * i^k with theta ~ Unif[-pi, pi) and k ~ iid Z4."""
    theta = float(rng_pilot.uniform(-math.pi, math.pi))
    k = rng_pilot.integers(0, 4, size=int(length))
    angles = theta + 0.5 * math.pi * k.astype(np.float64)
    return np.cos(angles) + 1j * np.sin(angles)


def sample_whole_page_awgn(
    rng_noise: np.random.Generator,
    snr_db: float,
    length: int = PAGE_LEN,
) -> np.ndarray:
    """Whole-page AWGN: real part first, then imaginary part (Section 2.1)."""
    sigma = math.sqrt(0.5 * (10.0 ** (-float(snr_db) / 10.0)))
    re = rng_noise.normal(0.0, sigma, size=int(length))
    im = rng_noise.normal(0.0, sigma, size=int(length))
    return re + 1j * im


def sample_slot_cfos(
    n_slots: int,
    g_rad: float,
    rng_cfo: np.random.Generator,
    *,
    burst_len: int = BURST_LEN,
) -> tuple[float, ...]:
    """Assign floor(nslot/2) random slots to -g/(2L) and remainder to +g/(2L) (Section 6.2)."""
    perm = rng_cfo.permutation(int(n_slots))
    n_neg = int(n_slots) // 2
    half_rate = float(g_rad) / (2.0 * float(burst_len))
    omegas = np.full(int(n_slots), +half_rate, dtype=np.float64)
    omegas[perm[:n_neg]] = -half_rate
    return tuple(float(w) for w in omegas)


def synthesize_base_quantized_page(
    starts: Sequence[int],
    pilot: np.ndarray,
    omegas: Sequence[float],
    snr_db: float,
    rng_noise: np.random.Generator,
    *,
    pilots_per_slot: Sequence[np.ndarray] | None = None,
    amps: Sequence[float] | None = None,
) -> np.ndarray:
    """Synthesize base phase-0 page with centered CFO, add whole-page AWGN, and quantize to int16 ADC."""
    tau = centered_tau(BURST_LEN)
    page = np.zeros(PAGE_LEN, dtype=np.complex128)
    for idx, sb in enumerate(starts):
        p_s = pilot if pilots_per_slot is None else pilots_per_slot[idx]
        amp_s = 1.0 if amps is None else float(amps[idx])
        sig = amp_s * p_s * np.exp(1j * float(omegas[idx]) * tau)
        off = int(sb) * HOP_LEN
        page[off : off + BURST_LEN] += sig
    page_noisy = page + sample_whole_page_awgn(rng_noise, snr_db, PAGE_LEN)
    return quantize_f64_to_adc_i16(page_noisy)


# =============================================================================
# 5. Query and Root Dataclasses + Dual Independent Oracles (Sections 2.2-2.3, 6.2)
# =============================================================================


@dataclass(frozen=True)
class C1Query:
    query_id: str
    page_tag: str
    u: int
    v: int
    truth: Literal["POS", "NEG"]


@dataclass(frozen=True)
class C1Root:
    root_id: str
    split: str
    root_idx: int
    g_rad: float
    snr_db: float
    starts: tuple[int, int, int]
    omegas: tuple[float, float, float]
    base_phases_z4: tuple[int, int, int]
    anchor: int
    leaf_b: int
    leaf_c: int
    pages_i16: dict[str, np.ndarray]
    queries: tuple[C1Query, ...]
    powerr_psi_t: np.ndarray


@dataclass(frozen=True)
class CABQuery:
    query_id: str
    page_tag: str
    u: int
    v: int
    k_rel: int
    truth: Literal["POS", "NEG", "NON_ORTHO"]


@dataclass(frozen=True)
class CABRoot:
    root_id: str
    split: str
    root_idx: int
    g_rad: float
    snr_db: float
    starts: tuple[int, int, int]
    omegas: tuple[float, float, float]
    u_slot: int
    v_slot: int
    w_slot: int
    phi_u: int
    phi_w: int
    pages_i16: dict[str, np.ndarray]
    queries: tuple[CABQuery, ...]
    powerr_psi_t: np.ndarray


@dataclass(frozen=True)
class CompQuerySpec:
    query_id: str
    page_tag: str
    comp_name: Literal["comp1", "comp2"]
    variant: str
    edge1: tuple[int, int]
    edge2: tuple[int, int]
    delta: int
    opt_residues: tuple[int, int, int, int]  # letter idx 0..3 -> residue 0..3
    truth_a: int
    truth_b: int
    truth_s: int
    truth_r: int
    truth_letter: str


@dataclass(frozen=True)
class C2Root:
    root_id: str
    split: str
    root_idx: int
    g_rad: float
    snr_db: float
    starts: tuple[int, int, int, int]
    omegas: tuple[float, float, float, float]
    base_phases_z4: tuple[int, int, int, int]
    pi: tuple[int, int, int, int]
    pages_i16: dict[str, np.ndarray]
    jump_tags: tuple[str, ...]
    base_comp_queries: tuple[CompQuerySpec, CompQuerySpec]
    cf_queries: tuple[CompQuerySpec, ...]
    powerr_psi_t: np.ndarray


# --- Independent Oracle O2 (Raw IQ Derotation from quantized samples + starts + omegas) ---


def _o2_derotated_half_coherence(
    page_i16: np.ndarray,
    starts: Sequence[int],
    omegas: Sequence[float],
) -> tuple[np.ndarray, np.ndarray]:
    """Independent O2 oracle: derotate quantized ADC page by true omegas and compute FP64 g^0, g^1."""
    c128 = adc_i16_to_c128(page_i16)
    n_slots = len(starts)
    tau = centered_tau(BURST_LEN)
    derot = np.empty((n_slots, BURST_LEN), dtype=np.complex128)
    for m in range(n_slots):
        off = int(starts[m]) * HOP_LEN
        derot[m] = c128[off : off + BURST_LEN] * np.exp(-1j * float(omegas[m]) * tau)

    g0 = np.zeros((n_slots, n_slots), dtype=np.complex128)
    g1 = np.zeros((n_slots, n_slots), dtype=np.complex128)
    for i in range(n_slots):
        for j in range(i + 1, n_slots):
            a0, b0 = derot[i, :HALF_BURST_LEN], derot[j, :HALF_BURST_LEN]
            a1, b1 = derot[i, HALF_BURST_LEN:], derot[j, HALF_BURST_LEN:]
            d0 = math.sqrt(float(np.sum(np.abs(a0) ** 2)) * float(np.sum(np.abs(b0) ** 2)))
            d1 = math.sqrt(float(np.sum(np.abs(a1) ** 2)) * float(np.sum(np.abs(b1) ** 2)))
            if d0 <= 1e-12 or d1 <= 1e-12:
                raise AssertionError("O2 oracle encountered zero-energy half-window")
            v0 = complex(np.vdot(a0, b0)) / d0
            v1 = complex(np.vdot(a1, b1)) / d1
            g0[i, j] = v0
            g0[j, i] = np.conj(v0)
            g1[i, j] = v1
            g1[j, i] = np.conj(v1)
    return g0, g1


def _o2_z4_axis(z: complex) -> int:
    re = float(z.real)
    im = float(z.imag)
    if abs(re) == abs(im):
        raise AssertionError(f"O2 oracle principal-axis ambiguity: z={z}")
    if abs(re) > abs(im):
        return 0 if re > 0.0 else 2
    return 1 if im > 0.0 else 3


def verify_c1_dual_oracle(root: C1Root) -> None:
    """Verify O1 generator truth matches independent O2 raw-IQ derotation on all 6 C1 queries."""
    cache = {
        ptag: _o2_derotated_half_coherence(pg, root.starts, root.omegas)
        for ptag, pg in root.pages_i16.items()
    }
    for q in root.queries:
        g0, g1 = cache[q.page_tag]
        im_sum = float((g0[q.u, q.v] + g1[q.u, q.v]).imag)
        if im_sum == 0.0:
            raise AssertionError(f"O2 tie on {q.query_id}")
        o2_ans = "POS" if im_sum > 0.0 else "NEG"
        if o2_ans != q.truth:
            raise AssertionError(f"O1/O2 mismatch on {q.query_id}: O1={q.truth}, O2={o2_ans}")
    # Also verify non-target leaf stability on flip_b and flip_c
    g0_b, g1_b = cache["base"]
    g0_fb, g1_fb = cache["flip_b"]
    g0_fc, g1_fc = cache["flip_c"]
    s_c_base = "POS" if float((g0_b[root.anchor, root.leaf_c] + g1_b[root.anchor, root.leaf_c]).imag) > 0 else "NEG"
    s_c_fb = "POS" if float((g0_fb[root.anchor, root.leaf_c] + g1_fb[root.anchor, root.leaf_c]).imag) > 0 else "NEG"
    s_b_base = "POS" if float((g0_b[root.anchor, root.leaf_b] + g1_b[root.anchor, root.leaf_b]).imag) > 0 else "NEG"
    s_b_fc = "POS" if float((g0_fc[root.anchor, root.leaf_b] + g1_fc[root.anchor, root.leaf_b]).imag) > 0 else "NEG"
    if s_c_base != s_c_fb or s_b_base != s_b_fc:
        raise AssertionError(f"O2 non-target leaf invariance violated on {root.root_id}")


def verify_cab_dual_oracle(root: CABRoot) -> None:
    """Verify O1 generator truth matches independent O2 raw-IQ derotation on all 4 CAB queries."""
    for q in root.queries:
        g0, g1 = _o2_derotated_half_coherence(root.pages_i16[q.page_tag], root.starts, root.omegas)
        z = g0[q.u, q.v] + g1[q.u, q.v]
        if abs(z.imag) > abs(z.real):
            o2_ans = "POS" if z.imag > 0.0 else "NEG"
        else:
            o2_ans = "NON_ORTHO"
        if o2_ans != q.truth:
            raise AssertionError(f"O1/O2 mismatch on {q.query_id}: O1={q.truth}, O2={o2_ans}")


def verify_c2_dual_oracle(root: C2Root) -> None:
    """Verify O1 generator truth matches independent O2 raw-IQ derotation on all 5 jump + 2 base comp + 11 CF."""
    cache = {
        ptag: _o2_derotated_half_coherence(pg, root.starts, root.omegas)
        for ptag, pg in root.pages_i16.items()
    }
    # 1. Jump 5 pages
    for jtag in root.jump_tags:
        g0, g1 = cache[jtag]
        neg_edges = {
            (i, j)
            for i, j in PAIR_INDICES_4
            if float(np.real(np.conj(g0[i, j]) * g1[i, j])) < 0.0
        }
        if not neg_edges:
            o2_j = "CLEAN"
        else:
            o2_j = "AMBIGUOUS"
            for node in range(4):
                star = {(min(node, k), max(node, k)) for k in range(4) if k != node}
                if neg_edges == star:
                    o2_j = f"S{node}"
                    break
        if o2_j != jtag:
            raise AssertionError(f"O1/O2 jump mismatch on {root.root_id}/{jtag}: O2={o2_j}")

    # 2. Base comp (2) + CF (11)
    for cq in (*root.base_comp_queries, *root.cf_queries):
        g0, _ = cache[cq.page_tag]
        a = _o2_z4_axis(g0[cq.edge1[0], cq.edge1[1]])
        b = _o2_z4_axis(g0[cq.edge2[0], cq.edge2[1]])
        s = (a + b) % 4
        r = (s + cq.delta) % 4
        letter = LETTERS_4[cq.opt_residues.index(r)]
        if (a, b, s, r, letter) != (cq.truth_a, cq.truth_b, cq.truth_s, cq.truth_r, cq.truth_letter):
            raise AssertionError(
                f"O1/O2 comp mismatch on {cq.query_id}: O1={(cq.truth_a, cq.truth_b, cq.truth_s, cq.truth_r, cq.truth_letter)}, "
                f"O2={(a, b, s, r, letter)}"
            )


# =============================================================================
# 6. Panel Builders: C1, CAB, C2 (+ CF64) (Sections 2.3 & 6.2)
# =============================================================================


def _make_comp_query(
    *,
    query_id: str,
    page_tag: str,
    comp_name: Literal["comp1", "comp2"],
    variant: str,
    edge1: tuple[int, int],
    edge2: tuple[int, int],
    delta: int,
    opt_residues: tuple[int, int, int, int],
    phases_z4: Sequence[int],
) -> CompQuerySpec:
    a = (int(phases_z4[edge1[1]]) - int(phases_z4[edge1[0]])) % 4
    b = (int(phases_z4[edge2[1]]) - int(phases_z4[edge2[0]])) % 4
    s = (a + b) % 4
    r = (s + int(delta)) % 4
    letter = LETTERS_4[opt_residues.index(r)]
    return CompQuerySpec(
        query_id=query_id,
        page_tag=page_tag,
        comp_name=comp_name,
        variant=variant,
        edge1=edge1,
        edge2=edge2,
        delta=int(delta),
        opt_residues=opt_residues,
        truth_a=a,
        truth_b=b,
        truth_s=s,
        truth_r=r,
        truth_letter=letter,
    )


def build_c1_root(
    split: str,
    root_idx: int,
    g_rad: float,
    snr_db: float,
    *,
    verify_oracle: bool = True,
) -> C1Root:
    """Build one locked C1 root (3 slots, 3 equal-power pages, 6 formal SIGN queries)."""
    panel = "C1"
    rng_lay = derive_rng(split, panel, root_idx, "layout")
    rng_pil = derive_rng(split, panel, root_idx, "pilot")
    rng_noi = derive_rng(split, panel, root_idx, "noise")
    rng_pha = derive_rng(split, panel, root_idx, "phase")
    rng_adr = derive_rng(split, panel, root_idx, "address")
    rng_cfo = derive_rng(split, panel, root_idx, "order:cfo:0")
    rng_pwr = derive_rng(split, panel, root_idx, "augment:powerr:0")

    starts = sample_slot_starts(3, rng_lay)
    pilot = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
    omegas = sample_slot_cfos(3, g_rad, rng_cfo)

    anchor = int(rng_adr.integers(0, 3))
    leaves = [s for s in range(3) if s != anchor]
    leaf_b, leaf_c = leaves[0], leaves[1]

    phi_a = int(rng_pha.integers(0, 4))
    sb_rel = 1 if int(rng_pha.integers(0, 2)) == 0 else 3
    sc_rel = 1 if int(rng_pha.integers(0, 2)) == 0 else 3
    phases = [0, 0, 0]
    phases[anchor] = phi_a
    phases[leaf_b] = (phi_a + sb_rel) % 4
    phases[leaf_c] = (phi_a + sc_rel) % 4

    base_zero_i16 = synthesize_base_quantized_page(starts, pilot, omegas, snr_db, rng_noi)
    page_base = base_zero_i16.copy()
    for m in range(3):
        page_base = apply_slot_c4_i16(page_base, starts[m], phases[m], verify=True)

    page_flip_b = apply_slot_c4_i16(page_base, starts[leaf_b], 2, verify=True)
    page_flip_c = apply_slot_c4_i16(page_base, starts[leaf_c], 2, verify=True)

    lbl_b: Literal["POS", "NEG"] = "POS" if sb_rel == 1 else "NEG"
    lbl_b_flip: Literal["POS", "NEG"] = "NEG" if sb_rel == 1 else "POS"
    lbl_c: Literal["POS", "NEG"] = "POS" if sc_rel == 1 else "NEG"
    lbl_c_flip: Literal["POS", "NEG"] = "NEG" if sc_rel == 1 else "POS"

    rid = f"C1|{split}|r{root_idx:06d}"
    queries = (
        C1Query(f"{rid}|base_ab", "base", anchor, leaf_b, lbl_b),
        C1Query(f"{rid}|base_ac", "base", anchor, leaf_c, lbl_c),
        C1Query(f"{rid}|flipb_ab", "flip_b", anchor, leaf_b, lbl_b_flip),
        C1Query(f"{rid}|flipb_ba", "flip_b", leaf_b, anchor, lbl_b),
        C1Query(f"{rid}|flipc_ac", "flip_c", anchor, leaf_c, lbl_c_flip),
        C1Query(f"{rid}|flipc_ca", "flip_c", leaf_c, anchor, lbl_c),
    )

    root = C1Root(
        root_id=rid,
        split=split,
        root_idx=int(root_idx),
        g_rad=float(g_rad),
        snr_db=float(snr_db),
        starts=(starts[0], starts[1], starts[2]),
        omegas=(omegas[0], omegas[1], omegas[2]),
        base_phases_z4=(phases[0], phases[1], phases[2]),
        anchor=anchor,
        leaf_b=leaf_b,
        leaf_c=leaf_c,
        pages_i16={"base": page_base, "flip_b": page_flip_b, "flip_c": page_flip_c},
        queries=queries,
        powerr_psi_t=rng_pwr.uniform(-math.pi, math.pi, size=PAGE_LEN),
    )
    if verify_oracle:
        verify_c1_dual_oracle(root)
    return root


def build_cab_root(
    split: str,
    root_idx: int,
    g_rad: float,
    snr_db: float,
    *,
    verify_oracle: bool = True,
) -> CABRoot:
    """Build one locked CAB root (3 shared-pilot slots, 4 exact C4 pages on v, 4 AXIS queries)."""
    panel = "CAB"
    rng_lay = derive_rng(split, panel, root_idx, "layout")
    rng_pil = derive_rng(split, panel, root_idx, "pilot")
    rng_noi = derive_rng(split, panel, root_idx, "noise")
    rng_pha = derive_rng(split, panel, root_idx, "phase")
    rng_adr = derive_rng(split, panel, root_idx, "address")
    rng_cfo = derive_rng(split, panel, root_idx, "order:cfo:0")
    rng_pwr = derive_rng(split, panel, root_idx, "augment:powerr:0")

    starts = sample_slot_starts(3, rng_lay)
    pilot = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
    omegas = sample_slot_cfos(3, g_rad, rng_cfo)

    ordered_pairs = ((0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1))
    u_slot, v_slot = ordered_pairs[int(rng_adr.integers(0, len(ordered_pairs)))]
    w_slot = 3 - u_slot - v_slot

    phi_u = int(rng_pha.integers(0, 4))
    phi_w = int(rng_pha.integers(0, 4))

    base_zero_i16 = synthesize_base_quantized_page(starts, pilot, omegas, snr_db, rng_noi)
    page_uw = apply_slot_c4_i16(base_zero_i16, starts[u_slot], phi_u, verify=True)
    page_uw = apply_slot_c4_i16(page_uw, starts[w_slot], phi_w, verify=True)

    rid = f"CAB|{split}|r{root_idx:06d}"
    truth_map: tuple[Literal["POS", "NEG", "NON_ORTHO"], ...] = ("NON_ORTHO", "POS", "NON_ORTHO", "NEG")
    pages: dict[str, np.ndarray] = {}
    q_list: list[CABQuery] = []
    for k_rel in range(4):
        ptag = f"k{k_rel}"
        phi_v = (phi_u + k_rel) % 4
        pages[ptag] = apply_slot_c4_i16(page_uw, starts[v_slot], phi_v, verify=True)
        q_list.append(CABQuery(f"{rid}|{ptag}", ptag, u_slot, v_slot, k_rel, truth_map[k_rel]))

    root = CABRoot(
        root_id=rid,
        split=split,
        root_idx=int(root_idx),
        g_rad=float(g_rad),
        snr_db=float(snr_db),
        starts=(starts[0], starts[1], starts[2]),
        omegas=(omegas[0], omegas[1], omegas[2]),
        u_slot=u_slot,
        v_slot=v_slot,
        w_slot=w_slot,
        phi_u=phi_u,
        phi_w=phi_w,
        pages_i16=pages,
        queries=tuple(q_list),
        powerr_psi_t=rng_pwr.uniform(-math.pi, math.pi, size=PAGE_LEN),
    )
    if verify_oracle:
        verify_cab_dual_oracle(root)
    return root


def build_c2_root(
    split: str,
    root_idx: int,
    g_rad: float,
    snr_db: float,
    *,
    verify_oracle: bool = True,
) -> C2Root:
    """Build one locked C2 root (4 slots, 5 jump pages + 2 comp queries + 11 CF64 queries)."""
    panel = "C2"
    rng_lay = derive_rng(split, panel, root_idx, "layout")
    rng_pil = derive_rng(split, panel, root_idx, "pilot")
    rng_noi = derive_rng(split, panel, root_idx, "noise")
    rng_pha = derive_rng(split, panel, root_idx, "phase")
    rng_adr = derive_rng(split, panel, root_idx, "address")
    rng_dlt = derive_rng(split, panel, root_idx, "delta")
    rng_cho = derive_rng(split, panel, root_idx, "choice")
    rng_cfo = derive_rng(split, panel, root_idx, "order:cfo:0")
    rng_pwr = derive_rng(split, panel, root_idx, "augment:powerr:0")

    starts = sample_slot_starts(4, rng_lay)
    pilot = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
    omegas = sample_slot_cfos(4, g_rad, rng_cfo)
    phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))

    base_zero_i16 = synthesize_base_quantized_page(starts, pilot, omegas, snr_db, rng_noi)
    page_clean = base_zero_i16.copy()
    for m in range(4):
        page_clean = apply_slot_c4_i16(page_clean, starts[m], phases[m], verify=True)

    pages: dict[str, np.ndarray] = {"CLEAN": page_clean}
    for j in range(4):
        pages[f"S{j}"] = apply_slot_c4_i16(page_clean, starts[j], 2, half_only="h1", verify=True)

    pi = tuple(int(x) for x in rng_adr.permutation(4))
    delta1 = int(rng_dlt.integers(0, 2))
    delta2 = int(rng_dlt.integers(0, 2))
    opt1 = tuple(int(x) for x in rng_cho.permutation(4))
    opt2 = tuple(int(x) for x in rng_cho.permutation(4))
    opt1_shift = (opt1[1], opt1[2], opt1[3], opt1[0])
    opt2_shift = (opt2[1], opt2[2], opt2[3], opt2[0])

    c1_e1 = (pi[0], pi[1])
    c1_e2 = (pi[2], pi[3])
    c2_e1 = (pi[0], pi[2])
    c2_e2 = (pi[3], pi[2])

    rid = f"C2|{split}|r{root_idx:06d}"

    base_c1 = _make_comp_query(
        query_id=f"{rid}|comp1|base",
        page_tag="CLEAN",
        comp_name="comp1",
        variant="base",
        edge1=c1_e1,
        edge2=c1_e2,
        delta=delta1,
        opt_residues=opt1,
        phases_z4=phases,
    )
    base_c2 = _make_comp_query(
        query_id=f"{rid}|comp2|base",
        page_tag="CLEAN",
        comp_name="comp2",
        variant="base",
        edge1=c2_e1,
        edge2=c2_e2,
        delta=delta2,
        opt_residues=opt2,
        phases_z4=phases,
    )

    # --- 11 CF64 interventions (Section 2.3) ---
    # comp1: T1(1) rotates target pi[1] by +1; T2(1) rotates target pi[3] by +1; T1(1)T2(-1) rotates pi[1]+1, pi[3]-1
    p_c1_t1 = apply_slot_c4_i16(page_clean, starts[pi[1]], 1, verify=True)
    p_c1_t2 = apply_slot_c4_i16(page_clean, starts[pi[3]], 1, verify=True)
    p_c1_comp = apply_slot_c4_i16(p_c1_t1, starts[pi[3]], 3, verify=True)
    pages["cf_c1_T1"] = p_c1_t1
    pages["cf_c1_T2"] = p_c1_t2
    pages["cf_c1_T1T2"] = p_c1_comp

    ph_c1_t1 = list(phases)
    ph_c1_t1[pi[1]] = (ph_c1_t1[pi[1]] + 1) % 4
    ph_c1_t2 = list(phases)
    ph_c1_t2[pi[3]] = (ph_c1_t2[pi[3]] + 1) % 4
    ph_c1_comp = list(ph_c1_t1)
    ph_c1_comp[pi[3]] = (ph_c1_comp[pi[3]] + 3) % 4

    # comp2: T1(1) rotates source pi[0] by -1; T2(1) rotates source pi[3] by -1;
    #        T1(1)T2(-1) rotates pi[0]-1, pi[3]+1; shared target pi[2] by +1
    p_c2_t1 = apply_slot_c4_i16(page_clean, starts[pi[0]], 3, verify=True)
    p_c2_t2 = apply_slot_c4_i16(page_clean, starts[pi[3]], 3, verify=True)
    p_c2_comp = apply_slot_c4_i16(p_c2_t1, starts[pi[3]], 1, verify=True)
    p_c2_shared = apply_slot_c4_i16(page_clean, starts[pi[2]], 1, verify=True)
    pages["cf_c2_T1"] = p_c2_t1
    pages["cf_c2_T2"] = p_c2_t2
    pages["cf_c2_T1T2"] = p_c2_comp
    pages["cf_c2_shared"] = p_c2_shared

    ph_c2_t1 = list(phases)
    ph_c2_t1[pi[0]] = (ph_c2_t1[pi[0]] + 3) % 4
    ph_c2_t2 = list(phases)
    ph_c2_t2[pi[3]] = (ph_c2_t2[pi[3]] + 3) % 4
    ph_c2_comp = list(ph_c2_t1)
    ph_c2_comp[pi[3]] = (ph_c2_comp[pi[3]] + 1) % 4
    ph_c2_shared = list(phases)
    ph_c2_shared[pi[2]] = (ph_c2_shared[pi[2]] + 1) % 4

    cf_queries = (
        _make_comp_query(
            query_id=f"{rid}|comp1|T1",
            page_tag="cf_c1_T1",
            comp_name="comp1",
            variant="T1(1)",
            edge1=c1_e1,
            edge2=c1_e2,
            delta=delta1,
            opt_residues=opt1,
            phases_z4=ph_c1_t1,
        ),
        _make_comp_query(
            query_id=f"{rid}|comp1|T2",
            page_tag="cf_c1_T2",
            comp_name="comp1",
            variant="T2(1)",
            edge1=c1_e1,
            edge2=c1_e2,
            delta=delta1,
            opt_residues=opt1,
            phases_z4=ph_c1_t2,
        ),
        _make_comp_query(
            query_id=f"{rid}|comp1|T1T2",
            page_tag="cf_c1_T1T2",
            comp_name="comp1",
            variant="T1(1)T2(-1)",
            edge1=c1_e1,
            edge2=c1_e2,
            delta=delta1,
            opt_residues=opt1,
            phases_z4=ph_c1_comp,
        ),
        _make_comp_query(
            query_id=f"{rid}|comp1|delta_flip",
            page_tag="CLEAN",
            comp_name="comp1",
            variant="delta_flip",
            edge1=c1_e1,
            edge2=c1_e2,
            delta=1 - delta1,
            opt_residues=opt1,
            phases_z4=phases,
        ),
        _make_comp_query(
            query_id=f"{rid}|comp1|opt_shift",
            page_tag="CLEAN",
            comp_name="comp1",
            variant="opt_shift",
            edge1=c1_e1,
            edge2=c1_e2,
            delta=delta1,
            opt_residues=opt1_shift,
            phases_z4=phases,
        ),
        _make_comp_query(
            query_id=f"{rid}|comp2|T1",
            page_tag="cf_c2_T1",
            comp_name="comp2",
            variant="T1(1)",
            edge1=c2_e1,
            edge2=c2_e2,
            delta=delta2,
            opt_residues=opt2,
            phases_z4=ph_c2_t1,
        ),
        _make_comp_query(
            query_id=f"{rid}|comp2|T2",
            page_tag="cf_c2_T2",
            comp_name="comp2",
            variant="T2(1)",
            edge1=c2_e1,
            edge2=c2_e2,
            delta=delta2,
            opt_residues=opt2,
            phases_z4=ph_c2_t2,
        ),
        _make_comp_query(
            query_id=f"{rid}|comp2|T1T2",
            page_tag="cf_c2_T1T2",
            comp_name="comp2",
            variant="T1(1)T2(-1)",
            edge1=c2_e1,
            edge2=c2_e2,
            delta=delta2,
            opt_residues=opt2,
            phases_z4=ph_c2_comp,
        ),
        _make_comp_query(
            query_id=f"{rid}|comp2|delta_flip",
            page_tag="CLEAN",
            comp_name="comp2",
            variant="delta_flip",
            edge1=c2_e1,
            edge2=c2_e2,
            delta=1 - delta2,
            opt_residues=opt2,
            phases_z4=phases,
        ),
        _make_comp_query(
            query_id=f"{rid}|comp2|opt_shift",
            page_tag="CLEAN",
            comp_name="comp2",
            variant="opt_shift",
            edge1=c2_e1,
            edge2=c2_e2,
            delta=delta2,
            opt_residues=opt2_shift,
            phases_z4=phases,
        ),
        _make_comp_query(
            query_id=f"{rid}|comp2|shared_plus1",
            page_tag="cf_c2_shared",
            comp_name="comp2",
            variant="shared_target_plus1",
            edge1=c2_e1,
            edge2=c2_e2,
            delta=delta2,
            opt_residues=opt2,
            phases_z4=ph_c2_shared,
        ),
    )

    # Algebraic invariants on CF64 (Section 2.3)
    assert cf_queries[2].truth_s == base_c1.truth_s and cf_queries[2].truth_r == base_c1.truth_r
    assert cf_queries[2].truth_a == (base_c1.truth_a + 1) % 4 and cf_queries[2].truth_b == (base_c1.truth_b - 1) % 4
    assert cf_queries[3].truth_a == base_c1.truth_a and cf_queries[3].truth_b == base_c1.truth_b and cf_queries[3].truth_s == base_c1.truth_s
    assert cf_queries[4].truth_r == base_c1.truth_r and cf_queries[4].truth_letter != base_c1.truth_letter

    assert cf_queries[7].truth_s == base_c2.truth_s and cf_queries[7].truth_r == base_c2.truth_r
    assert cf_queries[7].truth_a == (base_c2.truth_a + 1) % 4 and cf_queries[7].truth_b == (base_c2.truth_b - 1) % 4
    assert cf_queries[8].truth_a == base_c2.truth_a and cf_queries[8].truth_b == base_c2.truth_b and cf_queries[8].truth_s == base_c2.truth_s
    assert cf_queries[9].truth_r == base_c2.truth_r and cf_queries[9].truth_letter != base_c2.truth_letter
    assert cf_queries[10].truth_a == (base_c2.truth_a + 1) % 4 and cf_queries[10].truth_b == (base_c2.truth_b + 1) % 4
    assert cf_queries[10].truth_s == (base_c2.truth_s + 2) % 4
    assert ((ph_c2_shared[pi[3]] - ph_c2_shared[pi[0]]) % 4) == ((phases[pi[3]] - phases[pi[0]]) % 4)

    root = C2Root(
        root_id=rid,
        split=split,
        root_idx=int(root_idx),
        g_rad=float(g_rad),
        snr_db=float(snr_db),
        starts=(starts[0], starts[1], starts[2], starts[3]),
        omegas=(omegas[0], omegas[1], omegas[2], omegas[3]),
        base_phases_z4=phases,
        pi=pi,
        pages_i16=pages,
        jump_tags=("CLEAN", "S0", "S1", "S2", "S3"),
        base_comp_queries=(base_c1, base_c2),
        cf_queries=cf_queries,
        powerr_psi_t=rng_pwr.uniform(-math.pi, math.pi, size=PAGE_LEN),
    )
    if verify_oracle:
        verify_c2_dual_oracle(root)
    return root


def build_c1_panel(
    g_idx: int,
    snr_idx: int,
    *,
    n_roots: int = N_ROOTS_PER_CELL,
    verify_oracle: bool = True,
) -> list[C1Root]:
    split = grid_split_name(g_idx, snr_idx)
    g_rad = G_GRID_RAD[int(g_idx)]
    snr_db = SNR_GRID_DB[int(snr_idx)]
    return [build_c1_root(split, r, g_rad, snr_db, verify_oracle=verify_oracle) for r in range(int(n_roots))]


def build_cab_panel(
    g_idx: int,
    snr_idx: int,
    *,
    n_roots: int = N_ROOTS_PER_CELL,
    verify_oracle: bool = True,
) -> list[CABRoot]:
    split = grid_split_name(g_idx, snr_idx)
    g_rad = G_GRID_RAD[int(g_idx)]
    snr_db = SNR_GRID_DB[int(snr_idx)]
    return [build_cab_root(split, r, g_rad, snr_db, verify_oracle=verify_oracle) for r in range(int(n_roots))]


def build_c2_panel(
    g_idx: int,
    snr_idx: int,
    *,
    n_roots: int = N_ROOTS_PER_CELL,
    verify_oracle: bool = True,
) -> list[C2Root]:
    split = grid_split_name(g_idx, snr_idx)
    g_rad = G_GRID_RAD[int(g_idx)]
    snr_db = SNR_GRID_DB[int(snr_idx)]
    return [build_c2_root(split, r, g_rad, snr_db, verify_oracle=verify_oracle) for r in range(int(n_roots))]


def edge_cfo_group(omegas: Sequence[float], u: int, v: int, burst_len: int = BURST_LEN) -> Literal["zero", "g"]:
    """Classify pair (u, v) into L|Delta_omega| == 0 vs == g (Section 6.2)."""
    dw = abs(float(omegas[v]) - float(omegas[u])) * float(burst_len)
    return "zero" if dw <= 1e-12 else "g"
