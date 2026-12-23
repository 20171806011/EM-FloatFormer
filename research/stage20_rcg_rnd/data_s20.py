"""Stage 20A/B Data Contract: Seeding, Sealed Isolation, Unified ADC, Dual Oracles & Panels.

Implements every specification of `EMFF-S20-21-A63-v1` Sections 2.1-2.4, 3.1 (table), 3.4 (AT), and 4.1:
- Deterministic SHA-256 (public) / HMAC-SHA256(K_scope) (sealed) 128-bit PCG64 RNG streams.
- Exhaustively verified disjoint neighbor-spacing supports (non-blind `{14,18}` vs sealed `{11,13,19,20}`).
- Unified ADC quantization `roundTiesToEven(2048 * x) -> int16 in [-32767, 32767] -> /2048.0` exact float32,
  with base-phase-0 noise added BEFORE exact integer C4 `rot_q4` and bitwise int64/FP32/FP64 power proofs.
- Prompt-blind `B0_phys` extraction (`known_slot_starts=None`) + independent dual oracles `O1` (raw I/Q FP64)
  and `O2` (quantized integer state) cross-checked 100% against generator truth (fail-closed, zero resampling).
- Panels: `B1` (6 eval/root), `AB` (4/root), `B2` (5 jump + 2 SUM comp = 7/root) + bound `CF64` (11 extra
  compositional interventions), `DIR` (independent twin roots), `SEL`/`ENG` (4-slot even/odd orthogonal 1.25x,
  16 core + 4 uncertain = 20 formal queries, all exact C4 rotations of noisy base), and strictly typed `AT`
  (`S20AtomicRoot`: `SIGN, AXIS, PHASE, JUMP`).
- Canonical ascending-start slot/edge/alias addressing, exact Section 2.4 prompts, constant-token-length
  `render_s20_struct_table` (`352` tokens on Qwen3.5-4B), `POWER_68` / `NULL_68` / `TEXT_STRUCT` controls,
  and Section 4.1 exhaustive `4^4 * 2^2 * 24` + C4-orbit + fit-only lookup baseline audits.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
import hashlib
import hmac
import itertools
import math
from typing import Any, Literal, Sequence

import numpy as np
import torch

from . import (
    S20_ALL_SPLITS,
    S20_DOMAIN_PREFIX,
    S20_NUM_OP_ROWS,
    S20_PANELS,
    S20_PUBLIC_SPLITS,
    S20_RAW_24_DIM,
    S20_RAW_307_DIM,
    S20_SEALED_SPLITS,
)

# ---------------------------------------------------------------------------
# Optional Reuse of Baseline Stage 17 Operator State (with Exact Fallback)
# ---------------------------------------------------------------------------

PAGE_BLOCKS: int = 64
SAMPLES_PER_BLOCK: int = 128
PAGE_SAMPLES: int = PAGE_BLOCKS * SAMPLES_PER_BLOCK  # 8192
BURST_BLOCKS: int = 4
BURST_LEN: int = BURST_BLOCKS * SAMPLES_PER_BLOCK  # 512
HALF_BURST_LEN: int = BURST_LEN // 2  # 256
MIN_GUARD_BLOCKS: int = 2
MAX_SLOTS: int = 4
PAIR_INDICES: tuple[tuple[int, int], ...] = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
DEFAULT_ENERGY_THRESHOLD: float = 0.50
DEFAULT_SNR_DB: float = 10.0
SEL_ENG_SNR_DB: float = 12.0
SEL_ENG_AMP: float = 1.25
ADC_SCALE: float = 2048.0
ADC_MAX_INT16: int = 32767

try:
    from research.stage17_route_ab.route_b_operator import (
        QuantizedOperatorState as _S17QuantizedOperatorState,
        encode_operator_state_to_307d_rows as _s17_encode_307,
        extract_prompt_blind_operator_state as _s17_extract_b0,
    )

    QuantizedOperatorState = _S17QuantizedOperatorState
    _HAS_S17_BASELINE = True
except Exception:
    _HAS_S17_BASELINE = False

    @dataclass(frozen=True)
    class QuantizedOperatorState:  # type: ignore[no-redef]
        """Prompt-blind quantized physical state shared identically by Interface A, Interface B, and O2."""

        mode: str
        detection_status: str
        num_detected: int
        slot_rows: tuple[tuple[int, int, int, int], ...]
        pair_rows: tuple[tuple[int, int, int, int, int], ...]
        state_sha256: str


# ---------------------------------------------------------------------------
# Exceptions
# ---------------------------------------------------------------------------

class SealedKeyError(ValueError):
    """Raised when a sealed split is accessed without a valid 32-byte key or a public split receives one."""


class AdcOverflowError(RuntimeError):
    """Raised on any ADC range violation (`|q| > 32767`), min-int16 (`-32768`), or C4 power mismatch."""


class OracleAuditError(RuntimeError):
    """Raised on any dual-oracle (`O1`, `O2`, generator truth) disagreement or phase ambiguity."""


class BlockedFeatureMappingError(RuntimeError):
    """Fail-closed exception raised when 24 -> 307 lossless reconstruction or row validation fails."""


class IsolationAuditError(RuntimeError):
    """Fail-closed exception raised on any cross-domain collision, lineage violation, or label conflict."""


# ---------------------------------------------------------------------------
# Section 2.4 Locked Text Protocol Constants (VERBATIM)
# ---------------------------------------------------------------------------

S20_SYSTEM_PROMPT: str = (
    "Read the signal before the late query. G(u,v)=conj(u)*v; reverse conjugates. "
    "Z4 axes +Re,+Im,-Re,-Im mean 0,1,2,3. SIGN: sign Im(h0+h1), POS or NEG. "
    "AXIS: SIGN if abs(Im)>abs(Re) on h0+h1, otherwise NON_ORTHO. "
    "JUMP: identify the unique h1 pi reversal or CLEAN. PHASE: return one h0 Z4 digit. "
    "SUM: return a|b|s|r|L where a,b are the ordered h0 digits, s=(a+b) mod 4, "
    "r=(s+d) mod 4, L is the option for r. For SIGN, AXIS and JUMP return one option letter. "
    "No other text."
)

S20_USER_PREFIX: str = "Observed RF baseband capture state:\n<iq_signal>\n"
S20_SIGNAL_CLOSE: str = "\n</iq_signal>\n"

PUBLIC_ALIAS_FAMILIES: tuple[tuple[str, ...], ...] = (
    ("Cedar", "Fern", "Moss", "Reed"),
    ("Ruby", "Opal", "Jade", "Onyx"),
)

SEALED_ALIAS_FAMILIES: tuple[tuple[str, ...], ...] = (
    ("Otter", "Hare", "Finch", "Lynx"),
    ("Sail", "Dock", "Mast", "Keel"),
)

AT_CLASSES: tuple[str, ...] = ("SIGN", "AXIS", "PHASE", "JUMP")
ABST_CROSS_PHASE_PAIRS: tuple[tuple[int, int], ...] = ((0, 1), (0, 3), (2, 1), (2, 3), (1, 3))
ALL_S4_PERMS: tuple[tuple[int, int, int, int], ...] = tuple(itertools.permutations((0, 1, 2, 3)))

# Disjoint spacing supports (Section 2.1.3)
NONBLIND_STEP_POOL: tuple[int, ...] = (14, 18)
SEALED_STEP_POOL: tuple[int, ...] = (11, 13, 19, 20)
FORBIDDEN_SEALED_SUBARRAY_SUMS: frozenset[int] = frozenset({14, 18, 28, 32, 36, 42, 46, 50, 54})
MAX_SPAN_BLOCKS: int = PAGE_BLOCKS - BURST_BLOCKS  # 60

S20Mode = Literal["full", "power_68", "null_68", "text_struct"]
S20TaskType = Literal["SIGN", "AXIS", "JUMP", "PHASE", "SUM"]


# ---------------------------------------------------------------------------
# Section 2.1 Deterministic Seeding & Sealed Isolation
# ---------------------------------------------------------------------------

def is_sealed_split(split: str) -> bool:
    if split in S20_SEALED_SPLITS:
        return True
    if split in S20_PUBLIC_SPLITS:
        return False
    raise ValueError(f"Unknown Stage 20 split={split!r}; expected one of {S20_ALL_SPLITS}")


def compute_key_commitment(scope: str, sealed_key: bytes, *, prefix: str = S20_DOMAIN_PREFIX) -> str:
    """Compute public pre-run commitment `SHA256(prefix || scope || K_scope)`."""
    if scope not in S20_SEALED_SPLITS:
        raise ValueError(f"Commitment scope must be a sealed split in {S20_SEALED_SPLITS}, got {scope!r}")
    if not isinstance(sealed_key, (bytes, bytearray)) or len(sealed_key) != 32:
        raise SealedKeyError(f"Sealed key for {scope!r} must be exactly 32 bytes")
    h = hashlib.sha256()
    h.update(prefix.encode("utf-8"))
    h.update(scope.encode("utf-8"))
    h.update(bytes(sealed_key))
    return h.hexdigest()


def make_seed_tag(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S20_DOMAIN_PREFIX,
) -> bytes:
    """Construct exact UTF-8 root stream tag `prefix|split|panel|r%06d|stream`."""
    if int(root_index) < 0:
        raise ValueError(f"root_index must be >= 0, got {root_index}")
    if "\n" in split or "\n" in panel or "\n" in stream or "|" in split or "|" in panel or "|" in stream:
        raise ValueError("Seed tag components must not contain newlines or '|'")
    return f"{prefix}|{split}|{panel}|r{int(root_index):06d}|{stream}".encode("utf-8")


def derive_s20_digest(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    sealed_key: bytes | None = None,
    prefix: str = S20_DOMAIN_PREFIX,
) -> bytes:
    """Derive 32-byte digest: SHA-256 on public splits, HMAC-SHA256(K_scope) on sealed splits."""
    sealed = is_sealed_split(split)
    tag = make_seed_tag(split, panel, root_index, stream, prefix=prefix)
    if sealed:
        if not isinstance(sealed_key, (bytes, bytearray)) or len(sealed_key) != 32:
            raise SealedKeyError(
                f"Sealed split {split!r} requires explicit 32-byte sealed_key (refusing to fabricate key)"
            )
        return hmac.new(bytes(sealed_key), tag, hashlib.sha256).digest()
    if sealed_key is not None:
        raise SealedKeyError(
            f"Public split {split!r} must NEVER receive a sealed_key (received {len(sealed_key)} bytes)"
        )
    return hashlib.sha256(tag).digest()


def derive_s20_seed128(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    sealed_key: bytes | None = None,
    prefix: str = S20_DOMAIN_PREFIX,
) -> int:
    """First 16 bytes interpreted as unsigned big-endian 128-bit integer."""
    digest = derive_s20_digest(split, panel, root_index, stream, sealed_key=sealed_key, prefix=prefix)
    return int.from_bytes(digest[:16], "big")


def derive_s20_rng(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    sealed_key: bytes | None = None,
    prefix: str = S20_DOMAIN_PREFIX,
) -> np.random.Generator:
    """Deterministic `numpy.random.Generator(PCG64(seed128))` for one isolated stream."""
    seed128 = derive_s20_seed128(split, panel, root_index, stream, sealed_key=sealed_key, prefix=prefix)
    return np.random.Generator(np.random.PCG64(seed128))


# ---------------------------------------------------------------------------
# Section 2.1.3 Disjoint Neighbor-Spacing Supports
# ---------------------------------------------------------------------------

def _contiguous_nonempty_subarray_sums(vec: Sequence[int]) -> set[int]:
    n = len(vec)
    sums: set[int] = set()
    for a in range(n):
        acc = 0
        for b in range(a, n):
            acc += int(vec[b])
            sums.add(acc)
    return sums


def enumerate_spacing_candidates(num_slots: int, *, sealed: bool) -> tuple[tuple[int, ...], ...]:
    """Enumerate all legal lexicographically sorted neighbor-spacing tuples `d` for 3 or 4 slots."""
    if num_slots not in (3, 4):
        raise ValueError(f"num_slots must be 3 or 4, got {num_slots}")
    n_steps = num_slots - 1
    out: list[tuple[int, ...]] = []
    if not sealed:
        for d in itertools.product(NONBLIND_STEP_POOL, repeat=n_steps):
            if sum(d) <= MAX_SPAN_BLOCKS:
                out.append(tuple(int(x) for x in d))
    else:
        for d in itertools.product(SEALED_STEP_POOL, repeat=n_steps):
            if sum(d) > MAX_SPAN_BLOCKS:
                continue
            if max(d) < 19:
                continue
            sub_sums = _contiguous_nonempty_subarray_sums(d)
            if not sub_sums.isdisjoint(FORBIDDEN_SEALED_SUBARRAY_SUMS):
                continue
            out.append(tuple(int(x) for x in d))
    out.sort()
    return tuple(out)


def pairwise_distances(starts: Sequence[int]) -> tuple[int, ...]:
    dists: list[int] = []
    for i in range(len(starts)):
        for j in range(i + 1, len(starts)):
            dists.append(int(starts[j]) - int(starts[i]))
    return tuple(sorted(dists))


def audit_spacing_supports() -> dict[str, Any]:
    """Exhaustively enumerate and verify disjointness of non-blind vs sealed spacing supports."""
    nb_3 = enumerate_spacing_candidates(3, sealed=False)
    nb_4 = enumerate_spacing_candidates(4, sealed=False)
    se_3 = enumerate_spacing_candidates(3, sealed=True)
    se_4 = enumerate_spacing_candidates(4, sealed=True)

    nb_all_dists = set()
    for d in nb_3 + nb_4:
        nb_all_dists.update(_contiguous_nonempty_subarray_sums(d))
    se_all_dists = set()
    for d in se_3 + se_4:
        se_all_dists.update(_contiguous_nonempty_subarray_sums(d))

    # Legacy S19 supports for cross-stage separation verification (Section 2.1.3)
    s19_nb3 = set(itertools.product((6, 9, 12, 15), repeat=2))
    s19_bl3 = set(itertools.product((7, 10, 13, 16), repeat=2))
    s19_nb4 = {d for d in itertools.product((6, 8, 10), repeat=3) if sum(d) <= 26}
    s19_bl4 = {d for d in itertools.product((7, 9, 11, 13, 15, 17), repeat=3) if sum(d) <= 60}
    s19_eng4 = {(8, 9, 11)}

    disjoint_nb_vs_sealed_all_dists = nb_all_dists.isdisjoint(se_all_dists)
    disjoint_from_s19_3 = set(nb_3 + se_3).isdisjoint(s19_nb3 | s19_bl3)
    disjoint_from_s19_4 = set(nb_4 + se_4).isdisjoint(s19_nb4 | s19_bl4 | s19_eng4)
    forbidden_match = nb_all_dists == set(FORBIDDEN_SEALED_SUBARRAY_SUMS)

    passed = (
        len(nb_3) > 0
        and len(nb_4) > 0
        and len(se_3) > 0
        and len(se_4) > 0
        and disjoint_nb_vs_sealed_all_dists
        and disjoint_from_s19_3
        and disjoint_from_s19_4
        and forbidden_match
    )
    if not passed:
        raise IsolationAuditError(
            f"Spacing support audit failed: nb_dists={sorted(nb_all_dists)}, se_dists={sorted(se_all_dists)}"
        )
    return {
        "nonblind_3_count": len(nb_3),
        "nonblind_4_count": len(nb_4),
        "sealed_3_count": len(se_3),
        "sealed_4_count": len(se_4),
        "nonblind_3_candidates": [list(d) for d in nb_3],
        "nonblind_4_candidates": [list(d) for d in nb_4],
        "sealed_3_candidates": [list(d) for d in se_3],
        "sealed_4_candidates": [list(d) for d in se_4],
        "nonblind_all_pairwise_dists": sorted(nb_all_dists),
        "sealed_all_pairwise_dists": sorted(se_all_dists),
        "nonblind_vs_sealed_all_dists_disjoint": disjoint_nb_vs_sealed_all_dists,
        "disjoint_from_s19_3slot": disjoint_from_s19_3,
        "disjoint_from_s19_4slot": disjoint_from_s19_4,
        "forbidden_set_exact_match": forbidden_match,
        "passed": True,
    }


def sample_slot_starts(num_slots: int, split: str, rng: np.random.Generator) -> tuple[int, ...]:
    """Sample `(s0, s1, ...)` per Section 2.1.3: uniform over lexicographic `d`, then uniform `s0`."""
    cands = enumerate_spacing_candidates(num_slots, sealed=is_sealed_split(split))
    d = cands[int(rng.integers(0, len(cands)))]
    max_s0 = MAX_SPAN_BLOCKS - sum(d)
    s0 = int(rng.integers(0, max_s0 + 1))
    starts = [s0]
    for step in d:
        starts.append(starts[-1] + int(step))
    return tuple(starts)


# ---------------------------------------------------------------------------
# Section 2.2 Unified ADC (`int16 / 2048`) & Bit-Exact C4 `rot_q4`
# ---------------------------------------------------------------------------

def canonicalize_complex64(arr: np.ndarray) -> np.ndarray:
    """Normalize -0.0 -> +0.0 on both real and imag parts of complex64 array."""
    c = np.asarray(arr, dtype=np.complex64)
    re = np.where(c.real == 0.0, np.float32(0.0), c.real).astype(np.float32)
    im = np.where(c.imag == 0.0, np.float32(0.0), c.imag).astype(np.float32)
    return (re + np.complex64(1j) * im).astype(np.complex64)


def canonical_pointwise_power_f32(page: np.ndarray) -> np.ndarray:
    """Exact commutative FP32 pointwise power `min(I^2, Q^2) + max(I^2, Q^2)` with +0.0 normalization."""
    c = canonicalize_complex64(page)
    r2 = np.square(c.real, dtype=np.float32)
    i2 = np.square(c.imag, dtype=np.float32)
    lo = np.minimum(r2, i2)
    hi = np.maximum(r2, i2)
    p = (lo + hi).astype(np.float32)
    return np.where(p == 0.0, np.float32(0.0), p).astype(np.float32)


def canonical_pointwise_power_f64(page: np.ndarray) -> np.ndarray:
    """Exact commutative FP64 pointwise power `min(I^2, Q^2) + max(I^2, Q^2)` with +0.0 normalization."""
    c = canonicalize_complex64(page)
    r64 = c.real.astype(np.float64)
    i64 = c.imag.astype(np.float64)
    r2 = r64 * r64
    i2 = i64 * i64
    lo = np.minimum(r2, i2)
    hi = np.maximum(r2, i2)
    p = lo + hi
    return np.where(p == 0.0, np.float64(0.0), p).astype(np.float64)


def adc_quantize_complex_fp64(z_f64: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Unified ADC: `roundTiesToEven(2048 * [I, Q])` -> strict `int16` in `[-32767, 32767]`."""
    z = np.asarray(z_f64, dtype=np.complex128)
    if not (np.all(np.isfinite(z.real)) and np.all(np.isfinite(z.imag))):
        raise AdcOverflowError("Non-finite FP64 waveform passed to ADC")
    # np.rint implements IEEE-754 roundTiesToEven
    i_r = np.rint(ADC_SCALE * z.real)
    q_r = np.rint(ADC_SCALE * z.imag)
    max_abs = max(
        float(np.max(np.abs(i_r))) if i_r.size else 0.0,
        float(np.max(np.abs(q_r))) if q_r.size else 0.0,
    )
    if max_abs > float(ADC_MAX_INT16):
        raise AdcOverflowError(
            f"ADC sample exceeded symmetric int16 bound [-{ADC_MAX_INT16}, {ADC_MAX_INT16}]: max_abs={max_abs}"
        )
    return i_r.astype(np.int16), q_r.astype(np.int16)


def int16_iq_to_complex64(i_i16: np.ndarray, q_i16: np.ndarray) -> np.ndarray:
    """Exact binary32 scaling `int16 / 2048.0` with `-0.0 -> +0.0`."""
    ii = np.asarray(i_i16, dtype=np.int16)
    qq = np.asarray(q_i16, dtype=np.int16)
    if ii.shape != qq.shape:
        raise ValueError(f"Mismatched I/Q int16 shapes: {ii.shape} vs {qq.shape}")
    if ii.size and (int(np.min(ii)) < -ADC_MAX_INT16 or int(np.min(qq)) < -ADC_MAX_INT16):
        raise AdcOverflowError("Forbidden int16 minimum (-32768) encountered")
    re = (ii.astype(np.float32) / np.float32(ADC_SCALE)).astype(np.float32)
    im = (qq.astype(np.float32) / np.float32(ADC_SCALE)).astype(np.float32)
    re = np.where(re == 0.0, np.float32(0.0), re).astype(np.float32)
    im = np.where(im == 0.0, np.float32(0.0), im).astype(np.float32)
    return (re + np.complex64(1j) * im).astype(np.complex64)


def complex64_to_int16_iq(page: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Recover exact `int16` ADC samples from an ADC-quantized `complex64` array."""
    c = canonicalize_complex64(page)
    re_s = c.real.astype(np.float64) * ADC_SCALE
    im_s = c.imag.astype(np.float64) * ADC_SCALE
    re_r = np.rint(re_s)
    im_r = np.rint(im_s)
    if not (np.array_equal(re_s, re_r) and np.array_equal(im_s, im_r)):
        raise AdcOverflowError("complex64 array is not exact int16/2048 ADC quantized")
    if re_r.size and (
        float(np.max(np.abs(re_r))) > float(ADC_MAX_INT16)
        or float(np.max(np.abs(im_r))) > float(ADC_MAX_INT16)
    ):
        raise AdcOverflowError("complex64 array exceeds symmetric [-32767, 32767] int16 range")
    return re_r.astype(np.int16), im_r.astype(np.int16)


def rot_q4_int16(i_i16: np.ndarray, q_i16: np.ndarray, k: int) -> tuple[np.ndarray, np.ndarray]:
    """Exact integer C4 rotation in int32 -> int16 (forbids `-32768`, no wrap/clip/saturation)."""
    ii_raw = np.asarray(i_i16, dtype=np.int16)
    qq_raw = np.asarray(q_i16, dtype=np.int16)
    if ii_raw.shape != qq_raw.shape:
        raise ValueError(f"Mismatched I/Q int16 shapes: {ii_raw.shape} vs {qq_raw.shape}")
    if ii_raw.size and (int(np.min(ii_raw)) < -ADC_MAX_INT16 or int(np.min(qq_raw)) < -ADC_MAX_INT16):
        raise AdcOverflowError("rot_q4_int16 forbids int16 minimum (-32768) to prevent negation wrap")
    ii = ii_raw.astype(np.int32)
    qq = qq_raw.astype(np.int32)
    km = int(k) % 4
    if km == 0:
        ri, rq = ii, qq
    elif km == 1:
        ri, rq = -qq, ii
    elif km == 2:
        ri, rq = -ii, -qq
    else:
        ri, rq = qq, -ii
    return ri.astype(np.int16), rq.astype(np.int16)


def rot_q4_c64(z: np.ndarray, k: int) -> np.ndarray:
    """Exact C4 rotation on ADC-quantized complex64 array with full integer/FP32/FP64 power audit."""
    i0, q0 = complex64_to_int16_iq(z)
    i1, q1 = rot_q4_int16(i0, q0, k)
    out = int16_iq_to_complex64(i1, q1)
    # Inverse check
    i_inv, q_inv = rot_q4_int16(i1, q1, (-int(k)) % 4)
    if not (np.array_equal(i_inv, i0) and np.array_equal(q_inv, q0)):
        raise AdcOverflowError("rot_q4_c64 inverse check failed")
    verify_c4_power_equal(z, out)
    return out


def verify_c4_power_equal(
    page_a: np.ndarray,
    page_b: np.ndarray,
    *,
    unchanged_mask: np.ndarray | None = None,
) -> None:
    """Verify per-sample int64 `I^2+Q^2`, FP32, and FP64 bit-exact power equality (Section 2.2)."""
    ia, qa = complex64_to_int16_iq(page_a)
    ib, qb = complex64_to_int16_iq(page_b)
    pa_i64 = ia.astype(np.int64) ** 2 + qa.astype(np.int64) ** 2
    pb_i64 = ib.astype(np.int64) ** 2 + qb.astype(np.int64) ** 2
    if not np.array_equal(pa_i64, pb_i64):
        raise AdcOverflowError("C4 int64 pointwise power mismatch")
    pa_f32 = canonical_pointwise_power_f32(page_a)
    pb_f32 = canonical_pointwise_power_f32(page_b)
    if pa_f32.tobytes() != pb_f32.tobytes():
        raise AdcOverflowError("C4 FP32 bitwise pointwise power mismatch")
    pa_f64 = canonical_pointwise_power_f64(page_a)
    pb_f64 = canonical_pointwise_power_f64(page_b)
    if pa_f64.tobytes() != pb_f64.tobytes():
        raise AdcOverflowError("C4 FP64 bitwise pointwise power mismatch")
    if unchanged_mask is not None:
        m = np.asarray(unchanged_mask, dtype=bool)
        if not (np.array_equal(ia[m], ib[m]) and np.array_equal(qa[m], qb[m])):
            raise AdcOverflowError("C4 transform modified non-target samples")


def rotate_page_slot_c64(
    page: np.ndarray,
    start_block: int,
    k_rot: int,
    *,
    half_only: Literal["full", "h1"] = "full",
) -> np.ndarray:
    """Rotate one burst (full 512 samples or `h1` `[256:512]` only) via exact integer C4 `rot_q4`."""
    ia, qa = complex64_to_int16_iq(page)
    ib, qb = ia.copy(), qa.copy()
    off = int(start_block) * SAMPLES_PER_BLOCK
    if half_only == "full":
        sl = slice(off, off + BURST_LEN)
    elif half_only == "h1":
        sl = slice(off + HALF_BURST_LEN, off + BURST_LEN)
    else:
        raise ValueError(f"Unknown half_only={half_only!r}")
    ri, rq = rot_q4_int16(ia[sl], qa[sl], k_rot)
    ib[sl] = ri
    qb[sl] = rq
    out = int16_iq_to_complex64(ib, qb)
    unchanged = np.ones(PAGE_SAMPLES, dtype=bool)
    unchanged[sl] = False
    verify_c4_power_equal(page, out, unchanged_mask=unchanged)
    return out


def page_sha256(page: np.ndarray) -> str:
    return hashlib.sha256(canonicalize_complex64(page).tobytes()).hexdigest()


def _unit_qpsk_pilot_fp64(rng: np.random.Generator, length: int = BURST_LEN) -> np.ndarray:
    """FP64 unit-modulus pilot `exp(i * theta) * (i)^k`, drawing `theta` then `k` (Section 2.1.1)."""
    theta = float(rng.uniform(-math.pi, math.pi))
    sym = rng.integers(0, 4, size=int(length))
    angles = theta + (0.5 * math.pi) * sym.astype(np.float64)
    return (np.cos(angles) + 1j * np.sin(angles)).astype(np.complex128)


def _cn_noise_fp64(rng: np.random.Generator, snr_db: float, length: int = BURST_LEN) -> np.ndarray:
    """FP64 complex circular Gaussian noise: full real vector then full imag vector (Section 2.1.1)."""
    sigma = math.sqrt(0.5 * (10.0 ** (-float(snr_db) / 10.0)))
    re = rng.normal(0.0, sigma, size=int(length))
    im = rng.normal(0.0, sigma, size=int(length))
    return (re + 1j * im).astype(np.complex128)


def _draw_page_noise_bursts_fp64(
    rng: np.random.Generator,
    starts: Sequence[int],
    snr_db: float,
) -> list[np.ndarray]:
    """Section 2.1.1 locked whole-page noise RNG draw order:
    draw full chronological 8192-sample real vector first, then full 8192-sample imag vector;
    inactive regions stay zero when placed and active slot bursts slice `[sb*128 : sb*128 + 512]`.
    """
    sigma = math.sqrt(0.5 * (10.0 ** (-float(snr_db) / 10.0)))
    re_page = rng.normal(0.0, sigma, size=PAGE_SAMPLES)
    im_page = rng.normal(0.0, sigma, size=PAGE_SAMPLES)
    bursts: list[np.ndarray] = []
    for sb in starts:
        off = int(sb) * SAMPLES_PER_BLOCK
        bursts.append((re_page[off : off + BURST_LEN] + 1j * im_page[off : off + BURST_LEN]).astype(np.complex128))
    return bursts


def _synthesize_base0_quantized_burst(
    pilot_fp64: np.ndarray,
    noise_fp64: np.ndarray,
    *,
    mask_fp64: np.ndarray | None = None,
    amp: float = 1.0,
) -> tuple[np.ndarray, np.ndarray]:
    """Add independent noise at base phase 0, apply optional mask*amp last, then ADC-quantize to int16."""
    z = pilot_fp64 + noise_fp64
    if mask_fp64 is not None:
        z = z * (float(amp) * mask_fp64)
    elif amp != 1.0:
        z = z * float(amp)
    return adc_quantize_complex_fp64(z)


def _place_int16_bursts(
    starts: Sequence[int],
    bursts_iq: Sequence[tuple[np.ndarray, np.ndarray]],
) -> np.ndarray:
    """Place int16 bursts into zero-filled 8192-sample page and return exact complex64."""
    i_page = np.zeros(PAGE_SAMPLES, dtype=np.int16)
    q_page = np.zeros(PAGE_SAMPLES, dtype=np.int16)
    for sb, (bi, bq) in zip(starts, bursts_iq):
        off = int(sb) * SAMPLES_PER_BLOCK
        i_page[off : off + BURST_LEN] = bi
        q_page[off : off + BURST_LEN] = bq
    return int16_iq_to_complex64(i_page, q_page)


# ---------------------------------------------------------------------------
# Section 2.2 Common Frontend `B0_phys` + 307D Encoder + Dual Oracles O1/O2
# ---------------------------------------------------------------------------

def _hash_state_rows(
    slot_rows: Sequence[tuple[int, int, int, int]],
    pair_rows: Sequence[tuple[int, int, int, int, int]],
) -> str:
    h = hashlib.sha256()
    h.update(repr((tuple(slot_rows), tuple(pair_rows))).encode("ascii"))
    return h.hexdigest()


def _quant_unit(val: float) -> int:
    q = int(round(127.0 * max(-1.0, min(1.0, float(val)))))
    return 0 if q == 0 else q


def _quant_power(val: float) -> int:
    q = int(round(100.0 * max(0.0, float(val))))
    return max(0, min(9999, q))


def normalized_coherence_fp64(u: np.ndarray, v: np.ndarray, eps: float = 1e-12) -> tuple[complex, bool]:
    """FP64 normalized coherence `g = sum(conj(u)*v) / sqrt(sum|u|^2 * sum|v|^2)` with denom guard."""
    u64 = np.asarray(u, dtype=np.complex128)
    v64 = np.asarray(v, dtype=np.complex128)
    pu = float(np.sum(u64.real * u64.real + u64.imag * u64.imag))
    pv = float(np.sum(v64.real * v64.real + v64.imag * v64.imag))
    denom = math.sqrt(pu * pv)
    if denom <= eps or not math.isfinite(denom):
        return 0.0 + 0.0j, False
    return complex(np.vdot(u64, v64) / denom), True


def _local_extract_b0(
    page: np.ndarray,
    *,
    mode: Literal["full", "power_68", "null_68"] = "full",
    energy_threshold: float = DEFAULT_ENERGY_THRESHOLD,
) -> QuantizedOperatorState:
    """Bit-identical local implementation of S17 `extract_prompt_blind_operator_state` (`known_slot_starts=None`)."""
    if mode == "null_68":
        slots = tuple((0, -1, 0, 0) for _ in range(MAX_SLOTS))
        pairs = tuple((0, 0, 0, 0, 0) for _ in PAIR_INDICES)
        return QuantizedOperatorState(
            mode="null_68",
            detection_status="OK",
            num_detected=0,
            slot_rows=slots,
            pair_rows=pairs,
            state_sha256=_hash_state_rows(slots, pairs),
        )

    pwr = canonical_pointwise_power_f32(page)
    block_mean = np.mean(pwr.reshape(PAGE_BLOCKS, SAMPLES_PER_BLOCK), axis=1, dtype=np.float64)
    active = block_mean >= float(energy_threshold)

    runs: list[tuple[int, int]] = []
    idx = 0
    while idx < PAGE_BLOCKS:
        if active[idx]:
            j = idx
            while j < PAGE_BLOCKS and active[j]:
                j += 1
            runs.append((idx, j - idx))
            idx = j
        else:
            idx += 1

    starts: list[int] = []
    ambiguous = False
    for st_b, length in runs:
        if length != BURST_BLOCKS:
            ambiguous = True
            continue
        if starts and (st_b - (starts[-1] + BURST_BLOCKS)) < MIN_GUARD_BLOCKS:
            ambiguous = True
        starts.append(st_b)

    if ambiguous:
        starts = starts[:MAX_SLOTS]
        status = "AMBIGUOUS_WINDOW"
    elif len(starts) == 0 or len(starts) > MAX_SLOTS:
        starts = starts[:MAX_SLOTS]
        status = "MISSING_OR_OVERFLOW"
    else:
        status = "OK"

    c64 = canonicalize_complex64(page)
    slot_rows_list: list[tuple[int, int, int, int]] = []
    for s_idx in range(MAX_SLOTS):
        if s_idx < len(starts):
            st_blk = starts[s_idx]
            off = st_blk * SAMPLES_PER_BLOCK
            p0 = float(np.mean(pwr[off : off + HALF_BURST_LEN], dtype=np.float64))
            p1 = float(np.mean(pwr[off + HALF_BURST_LEN : off + BURST_LEN], dtype=np.float64))
            slot_rows_list.append((1, st_blk, _quant_power(p0), _quant_power(p1)))
        else:
            slot_rows_list.append((0, -1, 0, 0))

    pair_rows_list: list[tuple[int, int, int, int, int]] = []
    for i, j in PAIR_INDICES:
        if i < len(starts) and j < len(starts):
            if mode == "power_68":
                pair_rows_list.append((1, 0, 0, 0, 0))
            else:
                oi = starts[i] * SAMPLES_PER_BLOCK
                oj = starts[j] * SAMPLES_PER_BLOCK
                g0, ok0 = normalized_coherence_fp64(c64[oi : oi + HALF_BURST_LEN], c64[oj : oj + HALF_BURST_LEN])
                g1, ok1 = normalized_coherence_fp64(
                    c64[oi + HALF_BURST_LEN : oi + BURST_LEN],
                    c64[oj + HALF_BURST_LEN : oj + BURST_LEN],
                )
                r0, m0 = (_quant_unit(g0.real), _quant_unit(g0.imag)) if ok0 else (0, 0)
                r1, m1 = (_quant_unit(g1.real), _quant_unit(g1.imag)) if ok1 else (0, 0)
                pair_rows_list.append((1, r0, m0, r1, m1))
        else:
            pair_rows_list.append((0, 0, 0, 0, 0))

    slots_t = tuple(slot_rows_list)
    pairs_t = tuple(pair_rows_list)
    return QuantizedOperatorState(
        mode=mode,
        detection_status=status,
        num_detected=len(starts),
        slot_rows=slots_t,
        pair_rows=pairs_t,
        state_sha256=_hash_state_rows(slots_t, pairs_t),
    )


def extract_s20_operator_state(
    page: np.ndarray,
    *,
    mode: S20Mode = "full",
    energy_threshold: float = DEFAULT_ENERGY_THRESHOLD,
) -> QuantizedOperatorState:
    """Strictly prompt-blind `B0_phys` extraction (`known_slot_starts=None`) supporting all 4 Stage-20 modes."""
    if mode not in ("full", "power_68", "null_68", "text_struct"):
        raise ValueError(f"Unknown mode={mode!r}")

    if mode == "text_struct":
        # Public structure, slot positions & validity ONLY; zero powers & zero complex correlations (Section 4.3)
        base_pow = extract_s20_operator_state(page, mode="power_68", energy_threshold=energy_threshold)
        slots_t = tuple((v, sb, 0, 0) for (v, sb, _p0, _p1) in base_pow.slot_rows)
        pairs_t = tuple((v, 0, 0, 0, 0) for (v, _r0, _m0, _r1, _m1) in base_pow.pair_rows)
        return QuantizedOperatorState(
            mode="text_struct",  # type: ignore[arg-type]
            detection_status=base_pow.detection_status,
            num_detected=base_pow.num_detected,
            slot_rows=slots_t,
            pair_rows=pairs_t,
            state_sha256=_hash_state_rows(slots_t, pairs_t),
        )

    if _HAS_S17_BASELINE:
        return _s17_extract_b0(
            page,
            mode=mode,
            energy_threshold=energy_threshold,
            known_slot_starts=None,
        )
    return _local_extract_b0(page, mode=mode, energy_threshold=energy_threshold)


def canon_zero_f32(t: torch.Tensor) -> torch.Tensor:
    """Normalize -0.0 -> +0.0 on FP32 contiguous tensor while preserving identity autograd."""
    x = t.to(dtype=torch.float32).contiguous()
    if not bool(torch.isfinite(x.detach()).all().item()):
        raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: non-finite FP32 tensor")
    return (x + 0.0).contiguous()


def encode_s20_state_to_307d_rows(state: QuantizedOperatorState) -> torch.Tensor:
    """Encode `QuantizedOperatorState` into `[10, 307]` FP32 rows identical to S17 `encode_operator_state_to_307d_rows`."""
    if _HAS_S17_BASELINE:
        return _s17_encode_307(state)
    rows = np.zeros((S20_NUM_OP_ROWS, S20_RAW_307_DIM), dtype=np.float32)
    for s_idx, (v, sb, p0, p1) in enumerate(state.slot_rows):
        rows[s_idx, 0] = 1.0
        rows[s_idx, 2 + s_idx] = 1.0
        rows[s_idx, 16] = float(v)
        rows[s_idx, 17] = float(sb) / 64.0 if v else 0.0
        rows[s_idx, 18] = float(p0) / 100.0
        rows[s_idx, 19] = float(p1) / 100.0
    for p_idx, ((i, j), (v, r0, m0, r1, m1)) in enumerate(zip(PAIR_INDICES, state.pair_rows)):
        row_i = MAX_SLOTS + p_idx
        rows[row_i, 1] = 1.0
        rows[row_i, 6 + p_idx] = 1.0
        rows[row_i, 12 + i] = 1.0
        rows[row_i, 12 + j] = 1.0
        rows[row_i, 16] = float(v)
        fr0, fm0, fr1, fm1 = float(r0) / 127.0, float(m0) / 127.0, float(r1) / 127.0, float(m1) / 127.0
        rows[row_i, 20:24] = (fr0, fm0, fr1, fm1)
        for rep in range(1, 16):
            base = 24 + (rep - 1) * 8
            rows[row_i, base + 0] = fr0
            rows[row_i, base + 1] = fm0
            rows[row_i, base + 2] = fr1
            rows[row_i, base + 3] = fm1
            rows[row_i, base + 4] = float(i) / 3.0
            rows[row_i, base + 5] = float(j) / 3.0
            rows[row_i, base + 6] = float(v)
            rows[row_i, base + 7] = 1.0
    return canon_zero_f32(torch.from_numpy(rows))


def extract_24d_from_307d(rows_307: torch.Tensor) -> torch.Tensor:
    t = torch.as_tensor(rows_307, dtype=torch.float32)
    if t.ndim not in (2, 3) or t.shape[-2:] != (S20_NUM_OP_ROWS, S20_RAW_307_DIM):
        raise BlockedFeatureMappingError(
            f"BLOCKED_FEATURE_MAPPING: expected shape (..., {S20_NUM_OP_ROWS}, {S20_RAW_307_DIM}), got {tuple(t.shape)}"
        )
    if not bool(torch.isfinite(t).all().item()):
        raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: non-finite value in 307D rows")
    return canon_zero_f32(t[..., :S20_RAW_24_DIM])


_PAIR_LUT_CACHE: dict[torch.device, tuple[torch.Tensor, torch.Tensor]] = {}


def _get_pair_luts(device: torch.device) -> tuple[torch.Tensor, torch.Tensor]:
    cached = _PAIR_LUT_CACHE.get(device)
    if cached is not None:
        return cached
    end_rows = []
    ij_rows = []
    for i, j in PAIR_INDICES:
        e = [0.0, 0.0, 0.0, 0.0]
        e[i] = 1.0
        e[j] = 1.0
        end_rows.append(e)
        ij_rows.append([float(i) / 3.0, float(j) / 3.0])
    pair_end = torch.tensor(end_rows, dtype=torch.float32, device=device)
    pair_ij = torch.tensor(ij_rows, dtype=torch.float32, device=device)
    _PAIR_LUT_CACHE[device] = (pair_end, pair_ij)
    return pair_end, pair_ij


def reconstruct_307d_from_24d(rows_24: torch.Tensor) -> torch.Tensor:
    """Pure-tensor vectorized exact `24D -> 307D` reconstruction (ZERO Python scalar loops / CUDA sync storms)."""
    r24 = torch.as_tensor(rows_24, dtype=torch.float32)
    if r24.ndim not in (2, 3) or r24.shape[-2:] != (S20_NUM_OP_ROWS, S20_RAW_24_DIM):
        raise BlockedFeatureMappingError(
            f"BLOCKED_FEATURE_MAPPING: expected shape (..., {S20_NUM_OP_ROWS}, {S20_RAW_24_DIM}), got {tuple(r24.shape)}"
        )

    squeeze_back = r24.ndim == 2
    src = r24.unsqueeze(0) if squeeze_back else r24
    bsz = int(src.shape[0])
    pair_end_lut, pair_ij_lut = _get_pair_luts(src.device)

    is_slot = (src[..., 0] == 1.0) & (src[..., 1] == 0.0)
    is_pair = (src[..., 0] == 0.0) & (src[..., 1] == 1.0)
    type_ok = is_slot | is_pair

    slot_oh = src[..., 2:6]
    slot_oh_ok = ((slot_oh == 0.0) | (slot_oh == 1.0)).all(dim=-1) & (slot_oh.sum(dim=-1) == 1.0)
    slot_res_ok = (src[..., 6:16] == 0.0).all(dim=-1) & (src[..., 20:24] == 0.0).all(dim=-1)
    slot_valid = (~is_slot) | (slot_oh_ok & slot_res_ok)

    pair_oh = src[..., 6:12]
    pair_oh_ok = ((pair_oh == 0.0) | (pair_oh == 1.0)).all(dim=-1) & (pair_oh.sum(dim=-1) == 1.0)
    pair_res_ok = (src[..., 2:6] == 0.0).all(dim=-1) & (src[..., 17:20] == 0.0).all(dim=-1)
    p_idx = torch.argmax(pair_oh, dim=-1)
    end_exp = pair_end_lut[p_idx]
    pair_end_ok = (src[..., 12:16] == end_exp).all(dim=-1)
    pair_valid = (~is_pair) | (pair_oh_ok & pair_res_ok & pair_end_ok)

    # Single combined device->host sync on the happy path
    all_ok = torch.isfinite(src).all() & type_ok.all() & slot_valid.all() & pair_valid.all()
    if not bool(all_ok.item()):
        if not bool(torch.isfinite(src).all().item()):
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: non-finite value in 24D rows")
        if not bool(type_ok.all().item()):
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: invalid type anchor in 24D rows")
        if not bool(((~is_slot) | slot_oh_ok).all().item()):
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: invalid slot one-hot in 24D rows")
        if not bool(((~is_slot) | slot_res_ok).all().item()):
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: non-zero reserved slot cols in 24D rows")
        if not bool(((~is_pair) | pair_res_ok).all().item()):
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: non-zero reserved pair cols in 24D rows")
        if not bool(((~is_pair) | pair_oh_ok).all().item()):
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: invalid pair one-hot in 24D rows")
        raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: pair one-hot mismatches endpoints")

    out = torch.zeros((bsz, S20_NUM_OP_ROWS, S20_RAW_307_DIM), dtype=torch.float32, device=src.device)
    out[..., :S20_RAW_24_DIM] = src

    ij_norm = pair_ij_lut[p_idx]  # (B, 10, 2)
    ones_col = torch.ones((bsz, S20_NUM_OP_ROWS, 1), dtype=torch.float32, device=src.device)
    block8 = torch.cat([src[..., 20:24], ij_norm, src[..., 16:17], ones_col], dim=-1)  # (B, 10, 8)
    block8 = torch.where(is_pair.unsqueeze(-1), block8, torch.zeros_like(block8))
    rep_block = block8.unsqueeze(2).expand(bsz, S20_NUM_OP_ROWS, 15, 8).reshape(bsz, S20_NUM_OP_ROWS, 120)
    out[..., 24:144] = rep_block

    out = canon_zero_f32(out)
    return out[0] if squeeze_back else out


def verify_lossless_24_to_307(state_or_rows: QuantizedOperatorState | torch.Tensor) -> dict[str, Any]:
    """Verify exact FP32 `torch.equal` lossless round-trip `307D -> 24D -> 307D` (`diff == 0.0`)."""
    rows_307 = (
        encode_s20_state_to_307d_rows(state_or_rows)
        if isinstance(state_or_rows, QuantizedOperatorState)
        else torch.as_tensor(state_or_rows, dtype=torch.float32)
    )
    rows_24 = extract_24d_from_307d(rows_307)
    rows_hat = reconstruct_307d_from_24d(rows_24)
    exact = bool(torch.equal(rows_hat, rows_307))
    if not exact:
        diff = float((rows_hat - rows_307).abs().max().item())
        raise BlockedFeatureMappingError(f"BLOCKED_FEATURE_MAPPING: 24->307 residual max_abs_diff={diff}")
    return {"status": "OK", "max_abs_diff": 0.0, "ieee754_exact": True}


# ---------------------------------------------------------------------------
# Section 2.4 Canonical Addressing, Permutation & Constant-Token Table Renderer
# ---------------------------------------------------------------------------

def permute_operator_state(state: QuantizedOperatorState, perm: Sequence[int]) -> QuantizedOperatorState:
    """Apply slot bijection `old_i -> new_i = perm[old_i]` conjugating reversed pairs (`perm[i] > perm[j]`)."""
    if sorted(int(x) for x in perm) != [0, 1, 2, 3]:
        raise ValueError(f"perm must be a permutation of [0,1,2,3], got {perm}")
    p = tuple(int(x) for x in perm)
    new_slots: list[tuple[int, int, int, int]] = [(0, -1, 0, 0)] * MAX_SLOTS
    for old_i, row in enumerate(state.slot_rows):
        new_slots[p[old_i]] = row

    pair_lookup: dict[tuple[int, int], tuple[int, int, int, int, int]] = {}
    for (old_i, old_j), (v, r0, m0, r1, m1) in zip(PAIR_INDICES, state.pair_rows):
        ni, nj = p[old_i], p[old_j]
        if ni < nj:
            pair_lookup[(ni, nj)] = (v, r0, m0, r1, m1)
        else:
            pair_lookup[(nj, ni)] = (v, r0, -m0, r1, -m1)
    new_pairs = tuple(pair_lookup[idx] for idx in PAIR_INDICES)
    slots_t = tuple(new_slots)
    return QuantizedOperatorState(
        mode=state.mode,
        detection_status=state.detection_status,
        num_detected=state.num_detected,
        slot_rows=slots_t,
        pair_rows=new_pairs,
        state_sha256=_hash_state_rows(slots_t, new_pairs),
    )


def mask_slot_and_incident_pairs(state: QuantizedOperatorState, slot_idx: int) -> QuantizedOperatorState:
    """OOD diagnostic mask applied AFTER canonicalization: zero slot `slot_idx` and all incident pairs."""
    if not (0 <= int(slot_idx) < MAX_SLOTS):
        raise ValueError(f"slot_idx out of range: {slot_idx}")
    new_slots = tuple(
        (0, -1, 0, 0) if i == int(slot_idx) else row
        for i, row in enumerate(state.slot_rows)
    )
    new_pairs = tuple(
        (0, 0, 0, 0, 0) if (int(slot_idx) in p) else row
        for p, row in zip(PAIR_INDICES, state.pair_rows)
    )
    return QuantizedOperatorState(
        mode=state.mode,
        detection_status=state.detection_status,
        num_detected=sum(1 for row in new_slots if row[0] == 1),
        slot_rows=new_slots,
        pair_rows=new_pairs,
        state_sha256=_hash_state_rows(new_slots, new_pairs),
    )


def canonicalize_state_and_aliases(
    state: QuantizedOperatorState,
    alias_to_old_slot: dict[str, int] | None = None,
) -> tuple[QuantizedOperatorState, dict[str, int], dict[int, int]]:
    """Section 2.4 Canonical Addressing: sort valid slots by ascending `start_blk`, invalid after.

    Rejects duplicate valid `start_blk`. Rebuilds upper-triangle edges conjugating whenever
    `old_to_new[i] > old_to_new[j]`, and applies the exact same bijection to `alias_to_old_slot`.
    """
    valid_entries: list[tuple[int, int]] = []
    invalid_indices: list[int] = []
    seen_starts: set[int] = set()
    for old_i, (v, sb, _p0, _p1) in enumerate(state.slot_rows):
        if int(v) == 1:
            if int(sb) < 0:
                raise ValueError(f"Valid slot {old_i} has negative start_blk={sb}")
            if int(sb) in seen_starts:
                raise ValueError(f"Duplicate valid start_blk={sb} rejected by canonicalizer")
            seen_starts.add(int(sb))
            valid_entries.append((int(sb), old_i))
        else:
            invalid_indices.append(old_i)

    valid_entries.sort(key=lambda item: item[0])
    ordered_old_indices = [old_i for _, old_i in valid_entries] + invalid_indices
    old_to_new: dict[int, int] = {old_i: new_i for new_i, old_i in enumerate(ordered_old_indices)}
    perm = [old_to_new[old_i] for old_i in range(MAX_SLOTS)]
    canon_state = permute_operator_state(state, perm)

    canon_aliases: dict[str, int] = {}
    if alias_to_old_slot is not None:
        for alias, old_s in alias_to_old_slot.items():
            if int(old_s) not in old_to_new:
                raise ValueError(f"Alias {alias!r} points to invalid slot {old_s}")
            canon_aliases[alias] = old_to_new[int(old_s)]
    return canon_state, canon_aliases, old_to_new


def format_alias_map(alias_to_slot: dict[str, int]) -> str:
    """Format `Cedar=S0,Fern=S1,...` sorted by ascending canonical slot index, zero ellipsis."""
    ordered = sorted(alias_to_slot.items(), key=lambda kv: (int(kv[1]), kv[0]))
    return ",".join(f"{alias}=S{int(slot)}" for alias, slot in ordered)


def format_options_line(opt_map: Sequence[tuple[str, str]]) -> str:
    """Format `A=value;B=value;...` with NO trailing semicolon (Section 2.4)."""
    return ";".join(f"{ltr}={val}" for ltr, val in opt_map)


def format_s20_user_suffix(
    *,
    is_sealed: bool,
    alias_to_slot: dict[str, int],
    expr: str,
    opts_line: str,
) -> str:
    """Exact Section 2.4 `suffix_public` or `suffix_sealed` starting with `\\n</iq_signal>\\n`."""
    amap = format_alias_map(alias_to_slot)
    if is_sealed:
        return f"{S20_SIGNAL_CLOSE}Registry: {amap}\nEvaluate: {expr}\n{opts_line}\nOutput:"
    return f"{S20_SIGNAL_CLOSE}Bindings: {amap}\nTask: {expr}\n{opts_line}\nReply:"


def _fmt_s20_sb(sb: int) -> str:
    # Real Qwen/Qwen3.5-4B BPE merges " -" on literal "-1" (21 tokens vs 22);
    # "-01" keeps pure ASCII zero-left-padding and exact constant 22 tokens per slot row -> 352 total!
    return "-01" if int(sb) < 0 else f"{int(sb):02d}"


def _fmt_s20_coord(val: int) -> str:
    iv = int(val)
    if iv == 0:
        return "+000"
    return f"{iv:+04d}"


def render_s20_struct_table(state: QuantizedOperatorState) -> str:
    """Render constant-token-length Stage 20 symbolic table (`352` tokens on Qwen/Qwen3.5-4B).

    Preserves S18 headers, spaces, `|`, and LF with zero-left-padded integer fields:
      `v:1d`, `sb: '-01' if sb < 0 else f'{sb:02d}'`, `p0/p1:04d`, `re/im: '+000' if 0 else f'{x:+04d}'`.
    Used uniformly for FULL, POWER_68, NULL_68, and TEXT_STRUCT.
    """
    lines = ["SLOTS (slot | valid | start_blk | p0_x100 | p1_x100):"]
    for s_idx, (v, sb, p0, p1) in enumerate(state.slot_rows):
        lines.append(f"  S{s_idx} | {int(v):1d} | {_fmt_s20_sb(sb)} | {int(p0):04d} | {int(p1):04d}")
    lines.append(
        "PAIRS G(i,j)=conj(Si)*Sj (pair | valid | re_h0 | im_h0 | re_h1 | im_h1; scale=127, G(j,i)=conj(G(i,j))):"
    )
    for (i, j), (v, r0, m0, r1, m1) in zip(PAIR_INDICES, state.pair_rows):
        lines.append(
            f"  (S{i},S{j}) | {int(v):1d} | {_fmt_s20_coord(r0)} | {_fmt_s20_coord(m0)} | "
            f"{_fmt_s20_coord(r1)} | {_fmt_s20_coord(m1)}"
        )
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Section 2.2 Independent Dual Oracles: O1 (Raw I/Q FP64) & O2 (Quantized Int)
# ---------------------------------------------------------------------------

def _o1_raw_pair_coherence(page: np.ndarray, starts: Sequence[int], u: int, v: int) -> tuple[complex, complex]:
    c64 = canonicalize_complex64(page)
    ou = int(starts[u]) * SAMPLES_PER_BLOCK
    ov = int(starts[v]) * SAMPLES_PER_BLOCK
    g0, ok0 = normalized_coherence_fp64(c64[ou : ou + HALF_BURST_LEN], c64[ov : ov + HALF_BURST_LEN])
    g1, ok1 = normalized_coherence_fp64(
        c64[ou + HALF_BURST_LEN : ou + BURST_LEN],
        c64[ov + HALF_BURST_LEN : ov + BURST_LEN],
    )
    if not (ok0 and ok1):
        raise OracleAuditError(f"O1 denominator <= 1e-12 on pair ({u}, {v})")
    return g0, g1


def _o1_z4_axis(g0: complex) -> int:
    re, im = float(g0.real), float(g0.imag)
    if abs(re) == abs(im) or (re == 0.0 and im == 0.0):
        raise OracleAuditError(f"O1 ambiguous Z4 principal axis: g0={g0}")
    if abs(re) > abs(im):
        return 0 if re > 0.0 else 2
    return 1 if im > 0.0 else 3


def oracle_o1_raw_solve(
    page: np.ndarray,
    starts: Sequence[int],
    *,
    task_type: S20TaskType,
    expr_spec: dict[str, Any],
    option_map: Sequence[tuple[str, str]],
    aliases_by_slot: Sequence[str],
) -> tuple[str, dict[str, Any]]:
    """Independent Oracle O1: operates strictly on raw I/Q FP64 segments."""
    val_to_ltr = {val: ltr for ltr, val in option_map}
    if task_type == "SIGN":
        u, v = int(expr_spec["u"]), int(expr_spec["v"])
        g0, g1 = _o1_raw_pair_coherence(page, starts, u, v)
        im_sum = float((g0 + g1).imag)
        if im_sum == 0.0:
            raise OracleAuditError("O1 SIGN exact zero Im(g0+g1)")
        lbl = "POS" if im_sum > 0.0 else "NEG"
        return val_to_ltr[lbl], {"label": lbl}
    if task_type == "AXIS":
        u, v = int(expr_spec["u"]), int(expr_spec["v"])
        g0, g1 = _o1_raw_pair_coherence(page, starts, u, v)
        s_g = g0 + g1
        if abs(s_g.imag) == abs(s_g.real):
            raise OracleAuditError(f"O1 AXIS exact boundary tie |I|==|R|: {s_g}")
        if abs(s_g.imag) > abs(s_g.real):
            lbl = "POS" if s_g.imag > 0.0 else "NEG"
        else:
            lbl = "NON_ORTHO"
        return val_to_ltr[lbl], {"label": lbl}
    if task_type == "PHASE":
        u, v = int(expr_spec["u"]), int(expr_spec["v"])
        g0, _ = _o1_raw_pair_coherence(page, starts, u, v)
        k = _o1_z4_axis(g0)
        return str(k), {"k": k}
    if task_type == "JUMP":
        if len(starts) != 4:
            raise OracleAuditError(f"O1 JUMP requires 4 slots, got {len(starts)}")
        deg = [0, 0, 0, 0]
        for i, j in PAIR_INDICES:
            g0, g1 = _o1_raw_pair_coherence(page, starts, i, j)
            dot = float(g0.real * g1.real + g0.imag * g1.imag)
            if dot == 0.0:
                raise OracleAuditError(f"O1 JUMP exact zero dot on ({i},{j})")
            if dot < 0.0:
                deg[i] += 1
                deg[j] += 1
        if sum(deg) == 0:
            lbl = "CLEAN"
        else:
            centers = [i for i, d in enumerate(deg) if d == 3]
            if len(centers) != 1 or sorted(deg) != [1, 1, 1, 3]:
                raise OracleAuditError(f"O1 JUMP non-star negative-edge degrees: {deg}")
            lbl = aliases_by_slot[centers[0]]
        return val_to_ltr[lbl], {"label": lbl}
    if task_type == "SUM":
        e1 = (int(expr_spec["e1"][0]), int(expr_spec["e1"][1]))
        e2 = (int(expr_spec["e2"][0]), int(expr_spec["e2"][1]))
        delta = int(expr_spec["delta"])
        g0_1, _ = _o1_raw_pair_coherence(page, starts, e1[0], e1[1])
        g0_2, _ = _o1_raw_pair_coherence(page, starts, e2[0], e2[1])
        a = _o1_z4_axis(g0_1)
        b = _o1_z4_axis(g0_2)
        s = (a + b) % 4
        r = (s + delta) % 4
        ltr = val_to_ltr[str(r)]
        return f"{a}|{b}|{s}|{r}|{ltr}", {"a": a, "b": b, "s": s, "r": r, "L": ltr}
    raise ValueError(f"Unknown task_type={task_type!r}")


def _o2_lookup_pair(state: QuantizedOperatorState, u: int, v: int) -> tuple[int, int, int, int, int]:
    if u == v:
        return (0, 0, 0, 0, 0)
    lo, hi = (u, v) if u < v else (v, u)
    p_idx = PAIR_INDICES.index((lo, hi))
    valid, re0, im0, re1, im1 = state.pair_rows[p_idx]
    if u > v:
        return (int(valid), int(re0), -int(im0), int(re1), -int(im1))
    return (int(valid), int(re0), int(im0), int(re1), int(im1))


def _o2_int_z4_axis(re_q: int, im_q: int) -> int:
    if abs(re_q) == abs(im_q) or (re_q == 0 and im_q == 0):
        raise OracleAuditError(f"O2 ambiguous integer Z4 axis: re={re_q}, im={im_q}")
    if abs(re_q) > abs(im_q):
        return 0 if re_q > 0 else 2
    return 1 if im_q > 0 else 3


def oracle_o2_state_solve(
    state: QuantizedOperatorState,
    *,
    task_type: S20TaskType,
    expr_spec: dict[str, Any],
    option_map: Sequence[tuple[str, str]],
    aliases_by_slot: Sequence[str],
) -> tuple[str, dict[str, Any]]:
    """Independent Oracle O2: operates strictly with integer arithmetic on `QuantizedOperatorState`."""
    val_to_ltr = {val: ltr for ltr, val in option_map}
    if task_type == "SIGN":
        u, v = int(expr_spec["u"]), int(expr_spec["v"])
        valid, _r0, m0, _r1, m1 = _o2_lookup_pair(state, u, v)
        if not valid:
            raise OracleAuditError(f"O2 SIGN invalid pair ({u},{v})")
        im_sum = m0 + m1
        if im_sum == 0:
            raise OracleAuditError(f"O2 SIGN exact zero im0+im1 on ({u},{v})")
        lbl = "POS" if im_sum > 0 else "NEG"
        return val_to_ltr[lbl], {"label": lbl}
    if task_type == "AXIS":
        u, v = int(expr_spec["u"]), int(expr_spec["v"])
        valid, r0, m0, r1, m1 = _o2_lookup_pair(state, u, v)
        if not valid:
            raise OracleAuditError(f"O2 AXIS invalid pair ({u},{v})")
        re_sum, im_sum = r0 + r1, m0 + m1
        if abs(im_sum) == abs(re_sum):
            raise OracleAuditError(f"O2 AXIS exact tie |I|==|R| on ({u},{v}): ({re_sum},{im_sum})")
        if abs(im_sum) > abs(re_sum):
            lbl = "POS" if im_sum > 0 else "NEG"
        else:
            lbl = "NON_ORTHO"
        return val_to_ltr[lbl], {"label": lbl}
    if task_type == "PHASE":
        u, v = int(expr_spec["u"]), int(expr_spec["v"])
        valid, r0, m0, _r1, _m1 = _o2_lookup_pair(state, u, v)
        if not valid:
            raise OracleAuditError(f"O2 PHASE invalid pair ({u},{v})")
        k = _o2_int_z4_axis(r0, m0)
        return str(k), {"k": k}
    if task_type == "JUMP":
        if state.num_detected != 4:
            raise OracleAuditError(f"O2 JUMP requires 4 detected slots, got {state.num_detected}")
        deg = [0, 0, 0, 0]
        for (i, j), (valid, r0, m0, r1, m1) in zip(PAIR_INDICES, state.pair_rows):
            if not valid:
                raise OracleAuditError(f"O2 JUMP invalid pair ({i},{j})")
            dot = int(r0) * int(r1) + int(m0) * int(m1)
            if dot == 0:
                raise OracleAuditError(f"O2 JUMP exact zero dot on ({i},{j})")
            if dot < 0:
                deg[i] += 1
                deg[j] += 1
        if sum(deg) == 0:
            lbl = "CLEAN"
        else:
            centers = [i for i, d in enumerate(deg) if d == 3]
            if len(centers) != 1 or sorted(deg) != [1, 1, 1, 3]:
                raise OracleAuditError(f"O2 JUMP non-star negative-edge degrees: {deg}")
            lbl = aliases_by_slot[centers[0]]
        return val_to_ltr[lbl], {"label": lbl}
    if task_type == "SUM":
        e1 = (int(expr_spec["e1"][0]), int(expr_spec["e1"][1]))
        e2 = (int(expr_spec["e2"][0]), int(expr_spec["e2"][1]))
        delta = int(expr_spec["delta"])
        v1, r1, m1, _, _ = _o2_lookup_pair(state, e1[0], e1[1])
        v2, r2, m2, _, _ = _o2_lookup_pair(state, e2[0], e2[1])
        if not (v1 and v2):
            raise OracleAuditError(f"O2 SUM invalid edges {e1}, {e2}")
        a = _o2_int_z4_axis(r1, m1)
        b = _o2_int_z4_axis(r2, m2)
        s = (a + b) % 4
        r = (s + delta) % 4
        ltr = val_to_ltr[str(r)]
        return f"{a}|{b}|{s}|{r}|{ltr}", {"a": a, "b": b, "s": s, "r": r, "L": ltr}
    raise ValueError(f"Unknown task_type={task_type!r}")


def verify_dual_oracles_for_query(
    page: np.ndarray,
    expected_starts: Sequence[int],
    query: S20QuerySpec,
    *,
    aliases_by_slot: Sequence[str],
    precomputed_state: QuantizedOperatorState | None = None,
) -> QuantizedOperatorState:
    """Verify B0_phys detection == generator starts AND O1 == O2 == generator truth (fail-closed)."""
    if precomputed_state is None:
        st = extract_s20_operator_state(page, mode="full")
        if st.detection_status != "OK":
            raise OracleAuditError(f"B0_phys detection failed ({st.detection_status}) for {query.query_id}")
        det_starts = tuple(row[1] for row in st.slot_rows if row[0] == 1)
        if det_starts != tuple(int(s) for s in expected_starts):
            raise OracleAuditError(
                f"B0_phys starts {det_starts} != generator starts {tuple(expected_starts)} for {query.query_id}"
            )
        verify_lossless_24_to_307(st)
    else:
        st = precomputed_state

    o1_out, o1_fields = oracle_o1_raw_solve(
        page,
        expected_starts,
        task_type=query.task_type,
        expr_spec=query.expr_spec,
        option_map=query.option_map,
        aliases_by_slot=aliases_by_slot,
    )
    o2_out, o2_fields = oracle_o2_state_solve(
        st,
        task_type=query.task_type,
        expr_spec=query.expr_spec,
        option_map=query.option_map,
        aliases_by_slot=aliases_by_slot,
    )
    if o1_out != query.truth_output or o2_out != query.truth_output:
        raise OracleAuditError(
            f"Dual-oracle mismatch on {query.query_id}: gen={query.truth_output!r}, "
            f"O1={o1_out!r}, O2={o2_out!r}"
        )
    if o1_fields != o2_fields:
        raise OracleAuditError(
            f"Dual-oracle field mismatch on {query.query_id}: O1={o1_fields}, O2={o2_fields}"
        )
    return st


# ---------------------------------------------------------------------------
# Stage 20 Panel Data Structures
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class S20QuerySpec:
    query_id: str
    page_tag: str
    task_type: S20TaskType
    user_suffix: str  # Full Section 2.4 suffix starting with "\n</iq_signal>\n"
    expr: str
    opts_line: str
    alias_to_slot: dict[str, int]
    option_map: tuple[tuple[str, str], ...]
    valid_first_tokens: tuple[str, ...]  # Legal letters or digits for first token
    truth_output: str  # Single letter, single digit (PHASE), or "a|b|s|r|L" (SUM)
    truth_fields: dict[str, Any]
    expr_spec: dict[str, Any]
    meta: dict[str, Any]


@dataclass(frozen=True)
class S20B1Root:
    root_id: str
    split: str
    panel: Literal["B1"]
    root_index: int
    starts: tuple[int, int, int]
    pairwise_distances: tuple[int, ...]
    anchor: int
    leaf1: int
    leaf2: int
    s1_base: int
    s2_base: int
    aliases: tuple[str, str, str]
    pages_by_tag: dict[str, np.ndarray]  # "base", "flip_leaf1", "flip_leaf2"
    queries_by_page: dict[str, tuple[S20QuerySpec, ...]]  # Strictly 6 formal eval queries
    # Train-only extra queries (same suffixes as formal reverse / forward queries) for exact 6 S2 pairs/root
    train_extra_queries: dict[str, S20QuerySpec]
    provenance: dict[str, Any]


@dataclass(frozen=True)
class S20AbstRoot:
    root_id: str
    split: str
    panel: Literal["AB"]
    root_index: int
    starts: tuple[int, int, int]
    pairwise_distances: tuple[int, ...]
    u_slot: int
    v_slot: int
    decoy_slot: int
    aliases: tuple[str, str, str]
    pages_by_tag: dict[str, np.ndarray]  # "k0", "k1_pos", "k2_pi", "k3_neg"
    queries_by_page: dict[str, tuple[S20QuerySpec, ...]]  # Strictly 4 formal eval queries
    provenance: dict[str, Any]


@dataclass(frozen=True)
class S20B2Root:
    root_id: str
    split: str
    panel: Literal["B2"]
    root_index: int
    starts: tuple[int, int, int, int]
    pairwise_distances: tuple[int, ...]
    phases_z4: tuple[int, int, int, int]
    pi: tuple[int, int, int, int]
    deltas: tuple[int, int]
    aliases: tuple[str, str, str, str]
    pages_by_tag: dict[str, np.ndarray]  # "CLEAN", "S0", "S1", "S2", "S3"
    queries_by_page: dict[str, tuple[S20QuerySpec, ...]]  # Strictly 5 jump + 2 comp = 7 formal eval queries
    # Bound CF64 (11 extra compositional intervention queries + their equal-power pages)
    cf_pages_by_tag: dict[str, np.ndarray]
    cf_queries: tuple[S20QuerySpec, ...]  # Exact 11 extra CF queries
    # S2 comp training intervention directions t1, t2 in {+1, -1} (drawn from augment stream)
    train_comp_t: dict[str, tuple[int, int]]
    provenance: dict[str, Any]


@dataclass(frozen=True)
class S20DirectionRoot:
    root_id: str
    split: str
    panel: Literal["DIR"]
    root_index: int
    starts: tuple[int, int, int]
    pairwise_distances: tuple[int, ...]
    u_slot: int
    v_slot: int
    decoy_slot: int
    reversed_query: bool
    aliases: tuple[str, str, str]
    pages_by_tag: dict[str, np.ndarray]  # "pos_k1", "neg_k3"
    eval_page_order: tuple[str, str]
    query_pos: S20QuerySpec
    query_neg: S20QuerySpec
    provenance: dict[str, Any]


@dataclass(frozen=True)
class S20SelEngRoot:
    root_id: str
    split: str
    panel: Literal["SEL", "ENG"]
    root_index: int
    starts: tuple[int, int, int, int]
    pairwise_distances: tuple[int, ...]
    role_slots: tuple[int, int, int, int]  # (u1, v1, u2, v2)
    aliases: tuple[str, str, str, str]
    # Core 4 pages: "++", "-+", "+-", "--"
    # Uncertain pair-1 pages: "unc1_k0", "unc1_k2" (formal ENG 4 queries + SEL pair-1 AXIS)
    # Uncertain pair-2 pages: "unc2_k0", "unc2_k2" (for SEL pair-2 AXIS training pairs)
    pages_by_tag: dict[str, np.ndarray]
    # Formal ENG queries: 16 core (4 pages x 4 queries) + 4 uncertain (2 pages x 2 queries) = 20 queries
    queries_by_page: dict[str, tuple[S20QuerySpec, ...]]
    # Pair-2 AXIS queries for SEL training (u2>v2 on ++, +-, unc2_k0, unc2_k2)
    sel_p2_axis_queries: dict[str, S20QuerySpec]
    # Pair-1 AXIS queries on ++ and -+ for SEL training (matching unc1_k0 / unc1_k2 suffix)
    sel_p1_axis_queries: dict[str, S20QuerySpec]
    provenance: dict[str, Any]


@dataclass(frozen=True)
class S20AtomicRoot:
    """Strictly typed atomic pair root (`SIGN`, `AXIS`, `PHASE`, `JUMP`) — ONLY accepted by `atomic_val`."""

    root_id: str
    split: str
    panel: Literal["AT"]
    root_index: int
    atom_class: Literal["SIGN", "AXIS", "PHASE", "JUMP"]
    starts: tuple[int, ...]
    pairwise_distances: tuple[int, ...]
    aliases: tuple[str, ...]
    page_a: np.ndarray
    page_b: np.ndarray
    query_a: S20QuerySpec
    query_b: S20QuerySpec
    provenance: dict[str, Any]


# ---------------------------------------------------------------------------
# Internal Helpers for Alias Drawing, Option Shuffling & Query Construction
# ---------------------------------------------------------------------------

def _draw_aliases(
    num_slots: int,
    *,
    is_sealed: bool,
    rng_alias: np.random.Generator,
) -> tuple[str, ...]:
    """Section 2.1.1 & 2.4: draw family uniformly, take first `n`, permute via `Generator.permutation`."""
    fams = SEALED_ALIAS_FAMILIES if is_sealed else PUBLIC_ALIAS_FAMILIES
    fam = fams[int(rng_alias.integers(0, len(fams)))]
    base = list(fam[:num_slots])
    perm = rng_alias.permutation(num_slots)
    return tuple(base[int(k)] for k in perm)


def _shuffle_options(
    naive_values: Sequence[str],
    rng_choice: np.random.Generator,
) -> tuple[tuple[str, str], ...]:
    """Uniformly shuffle `naive_values` via Fisher-Yates and map to uppercase letters A, B, ..."""
    perm = rng_choice.permutation(len(naive_values))
    letters = ("A", "B", "C", "D", "E")[: len(naive_values)]
    return tuple((letters[i], str(naive_values[int(perm[i])])) for i in range(len(naive_values)))


def _build_query_spec(
    *,
    query_id: str,
    page_tag: str,
    task_type: S20TaskType,
    is_sealed: bool,
    aliases: Sequence[str],
    expr: str,
    option_map: tuple[tuple[str, str], ...],
    truth_output: str,
    truth_fields: dict[str, Any],
    expr_spec: dict[str, Any],
    meta: dict[str, Any],
) -> S20QuerySpec:
    alias_to_slot = {aliases[i]: i for i in range(len(aliases))}
    if task_type == "PHASE":
        opts_line = "Digit 0..3"
        valid_first = ("0", "1", "2", "3")
    elif task_type == "SUM":
        opts_line = format_options_line(option_map)
        valid_first = ("0", "1", "2", "3")
    else:
        opts_line = format_options_line(option_map)
        valid_first = tuple(ltr for ltr, _ in option_map)
    suffix = format_s20_user_suffix(
        is_sealed=is_sealed,
        alias_to_slot=alias_to_slot,
        expr=expr,
        opts_line=opts_line,
    )
    return S20QuerySpec(
        query_id=query_id,
        page_tag=page_tag,
        task_type=task_type,
        user_suffix=suffix,
        expr=expr,
        opts_line=opts_line,
        alias_to_slot=alias_to_slot,
        option_map=option_map,
        valid_first_tokens=valid_first,
        truth_output=truth_output,
        truth_fields=truth_fields,
        expr_spec=expr_spec,
        meta=meta,
    )


def rebuild_query_with_canonical_aliases(
    query: S20QuerySpec,
    canonical_alias_to_slot: dict[str, int],
    *,
    is_sealed: bool,
) -> S20QuerySpec:
    """Section 2.4: rewrite ONLY the `Bindings:`/`Registry:` address bijection, keeping everything else unchanged."""
    new_suffix = format_s20_user_suffix(
        is_sealed=is_sealed,
        alias_to_slot=canonical_alias_to_slot,
        expr=query.expr,
        opts_line=query.opts_line,
    )
    return S20QuerySpec(
        query_id=query.query_id,
        page_tag=query.page_tag,
        task_type=query.task_type,
        user_suffix=new_suffix,
        expr=query.expr,
        opts_line=query.opts_line,
        alias_to_slot=dict(canonical_alias_to_slot),
        option_map=query.option_map,
        valid_first_tokens=query.valid_first_tokens,
        truth_output=query.truth_output,
        truth_fields=dict(query.truth_fields),
        expr_spec=dict(query.expr_spec),
        meta=dict(query.meta),
    )


def _root_provenance(
    split: str,
    panel: str,
    root_index: int,
    pilot_bytes: list[bytes],
    noise_bytes: list[bytes],
    *,
    sealed_key: bytes | None,
) -> dict[str, Any]:
    master_hex = derive_s20_digest(split, panel, root_index, "master", sealed_key=sealed_key).hex()
    hp = hashlib.sha256()
    for b in pilot_bytes:
        hp.update(b)
    hn = hashlib.sha256()
    for b in noise_bytes:
        hn.update(b)
    return {
        "lineage": f"{S20_DOMAIN_PREFIX}|{split}|{panel}|r{int(root_index):06d}",
        "master_digest": master_hex,
        "pilot_sha256": hp.hexdigest(),
        "noise_sha256": hn.hexdigest(),
    }


# ---------------------------------------------------------------------------
# Section 2.3 Panel Builders (Strict Public vs Sealed Isolation + Dual Oracle)
# ---------------------------------------------------------------------------

def build_s20_b1_panel(
    split: str,
    n_roots: int,
    *,
    sealed_key: bytes | None = None,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20B1Root]:
    """Build Stage 20 B1 panel (3 slots, shared pilot, 6 formal eval queries/root + train stability extras)."""
    sealed = is_sealed_split(split)
    roots: list[S20B1Root] = []
    for idx in range(int(n_roots)):
        rng_lay = derive_s20_rng(split, "B1", idx, "layout", sealed_key=sealed_key)
        rng_pil = derive_s20_rng(split, "B1", idx, "pilot", sealed_key=sealed_key)
        rng_noi = derive_s20_rng(split, "B1", idx, "noise", sealed_key=sealed_key)
        rng_pha = derive_s20_rng(split, "B1", idx, "phase", sealed_key=sealed_key)
        rng_adr = derive_s20_rng(split, "B1", idx, "address", sealed_key=sealed_key)
        rng_ali = derive_s20_rng(split, "B1", idx, "alias", sealed_key=sealed_key)

        starts = sample_slot_starts(3, split, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(3)]

        s1 = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
        s2 = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
        anchor = int(rng_adr.integers(0, 3))
        leaves = [s for s in range(3) if s != anchor]
        leaf1, leaf2 = leaves[0], leaves[1]

        k_map = {anchor: 0, leaf1: (1 if s1 > 0 else 3), leaf2: (1 if s2 > 0 else 3)}
        base_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], k_map[s]) for s in range(3)]
        pg_base = _place_int16_bursts(starts, base_iq)
        pg_f1 = rotate_page_slot_c64(pg_base, starts[leaf1], 2, half_only="full")
        pg_f2 = rotate_page_slot_c64(pg_base, starts[leaf2], 2, half_only="full")

        aliases = _draw_aliases(3, is_sealed=sealed, rng_alias=rng_ali)

        # Distinct late queries in first-appearance order: e1_fwd, e2_fwd, e1_rev, e2_rev
        om_e1 = _shuffle_options(("POS", "NEG"), derive_s20_rng(split, "B1", idx, "choice:q:0", sealed_key=sealed_key))
        om_e2 = _shuffle_options(("POS", "NEG"), derive_s20_rng(split, "B1", idx, "choice:q:1", sealed_key=sealed_key))
        om_e1r = _shuffle_options(("POS", "NEG"), derive_s20_rng(split, "B1", idx, "choice:q:2", sealed_key=sealed_key))
        om_e2r = _shuffle_options(("POS", "NEG"), derive_s20_rng(split, "B1", idx, "choice:q:3", sealed_key=sealed_key))

        def _mk_sign(qid: str, ptag: str, u: int, v: int, sign_val: int, om: tuple[tuple[str, str], ...]) -> S20QuerySpec:
            lbl = "POS" if sign_val > 0 else "NEG"
            v2l = {val: ltr for ltr, val in om}
            return _build_query_spec(
                query_id=qid,
                page_tag=ptag,
                task_type="SIGN",
                is_sealed=sealed,
                aliases=aliases,
                expr=f"SIGN {aliases[u]}>{aliases[v]}",
                option_map=om,
                truth_output=v2l[lbl],
                truth_fields={"label": lbl},
                expr_spec={"u": u, "v": v},
                meta={"u": u, "v": v, "expected_sign": sign_val},
            )

        q_base = (
            _mk_sign(f"b1_{split}_{idx:06d}_base_e1", "base", anchor, leaf1, s1, om_e1),
            _mk_sign(f"b1_{split}_{idx:06d}_base_e2", "base", anchor, leaf2, s2, om_e2),
        )
        q_f1 = (
            _mk_sign(f"b1_{split}_{idx:06d}_f1_e1", "flip_leaf1", anchor, leaf1, -s1, om_e1),
            _mk_sign(f"b1_{split}_{idx:06d}_f1_e1rev", "flip_leaf1", leaf1, anchor, +s1, om_e1r),
        )
        q_f2 = (
            _mk_sign(f"b1_{split}_{idx:06d}_f2_e2", "flip_leaf2", anchor, leaf2, -s2, om_e2),
            _mk_sign(f"b1_{split}_{idx:06d}_f2_e2rev", "flip_leaf2", leaf2, anchor, +s2, om_e2r),
        )
        train_extras = {
            "base_e1rev": _mk_sign(f"b1_{split}_{idx:06d}_tr_base_e1rev", "base", leaf1, anchor, -s1, om_e1r),
            "base_e2rev": _mk_sign(f"b1_{split}_{idx:06d}_tr_base_e2rev", "base", leaf2, anchor, -s2, om_e2r),
            "f2_e1_stable": _mk_sign(f"b1_{split}_{idx:06d}_tr_f2_e1", "flip_leaf2", anchor, leaf1, s1, om_e1),
            "f1_e2_stable": _mk_sign(f"b1_{split}_{idx:06d}_tr_f1_e2", "flip_leaf1", anchor, leaf2, s2, om_e2),
        }

        pages = {"base": pg_base, "flip_leaf1": pg_f1, "flip_leaf2": pg_f2}
        queries = {"base": q_base, "flip_leaf1": q_f1, "flip_leaf2": q_f2}

        if verify_oracles:
            st_cache: dict[str, QuantizedOperatorState] = {}
            for ptag, qs in queries.items():
                for q in qs:
                    st_cache[ptag] = verify_dual_oracles_for_query(
                        pages[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag)
                    )
            for q in train_extras.values():
                ptag = q.page_tag
                st_cache[ptag] = verify_dual_oracles_for_query(
                    pages[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag)
                )

        roots.append(
            S20B1Root(
                root_id=f"s20_B1_{split}_{idx:06d}",
                split=split,
                panel="B1",
                root_index=idx,
                starts=(starts[0], starts[1], starts[2]),
                pairwise_distances=pairwise_distances(starts),
                anchor=anchor,
                leaf1=leaf1,
                leaf2=leaf2,
                s1_base=s1,
                s2_base=s2,
                aliases=(aliases[0], aliases[1], aliases[2]),
                pages_by_tag=pages,
                queries_by_page=queries,
                train_extra_queries=train_extras,
                provenance=_root_provenance(
                    split, "B1", idx, [pilot.tobytes()], [n.tobytes() for n in noises], sealed_key=sealed_key
                ),
            )
        )
    return roots


def build_s20_ab_panel(
    split: str,
    n_roots: int,
    *,
    sealed_key: bytes | None = None,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20AbstRoot]:
    """Build Stage 20 AB (`B_ABST`) panel: 3 slots (ordered u,v shared pilot + independent decoy), 4 C4 pages."""
    sealed = is_sealed_split(split)
    phase_defs = (("k0", 0, "NON_ORTHO"), ("k1_pos", 1, "POS"), ("k2_pi", 2, "NON_ORTHO"), ("k3_neg", 3, "NEG"))
    roots: list[S20AbstRoot] = []

    for idx in range(int(n_roots)):
        rng_lay = derive_s20_rng(split, "AB", idx, "layout", sealed_key=sealed_key)
        rng_pil = derive_s20_rng(split, "AB", idx, "pilot", sealed_key=sealed_key)
        rng_noi = derive_s20_rng(split, "AB", idx, "noise", sealed_key=sealed_key)
        rng_adr = derive_s20_rng(split, "AB", idx, "address", sealed_key=sealed_key)
        rng_ali = derive_s20_rng(split, "AB", idx, "alias", sealed_key=sealed_key)
        rng_ch = derive_s20_rng(split, "AB", idx, "choice:q:0", sealed_key=sealed_key)

        starts = sample_slot_starts(3, split, rng_lay)
        perm_roles = [int(x) for x in rng_adr.permutation(3)]
        u_slot, v_slot, d_slot = perm_roles[0], perm_roles[1], perm_roles[2]

        # Section 2.1.1: pilots drawn in ascending order of first-used physical slot index
        shared_first = min(u_slot, v_slot)
        if shared_first < d_slot:
            p_shared = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            p_decoy = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [p_shared.tobytes(), p_decoy.tobytes()]
        else:
            p_decoy = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            p_shared = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [p_decoy.tobytes(), p_shared.tobytes()]

        slot_pilots = [p_decoy if s == d_slot else p_shared for s in range(3)]
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(slot_pilots[s], noises[s]) for s in range(3)]
        pg_k0 = _place_int16_bursts(starts, base0_iq)

        pages_by_tag: dict[str, np.ndarray] = {"k0": pg_k0}
        for ptag, k_rot, _ in phase_defs[1:]:
            pages_by_tag[ptag] = rotate_page_slot_c64(pg_k0, starts[v_slot], k_rot, half_only="full")

        aliases = _draw_aliases(3, is_sealed=sealed, rng_alias=rng_ali)
        om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
        v2l = {val: ltr for ltr, val in om}

        queries_by_page: dict[str, tuple[S20QuerySpec, ...]] = {}
        for ptag, k_rot, lbl in phase_defs:
            q = _build_query_spec(
                query_id=f"ab_{split}_{idx:06d}_{ptag}",
                page_tag=ptag,
                task_type="AXIS",
                is_sealed=sealed,
                aliases=aliases,
                expr=f"AXIS {aliases[u_slot]}>{aliases[v_slot]}",
                option_map=om,
                truth_output=v2l[lbl],
                truth_fields={"label": lbl},
                expr_spec={"u": u_slot, "v": v_slot},
                meta={"u": u_slot, "v": v_slot, "phase_k": k_rot, "phase_tag": ptag},
            )
            if verify_oracles:
                verify_dual_oracles_for_query(pages_by_tag[ptag], starts, q, aliases_by_slot=aliases)
            queries_by_page[ptag] = (q,)

        roots.append(
            S20AbstRoot(
                root_id=f"s20_AB_{split}_{idx:06d}",
                split=split,
                panel="AB",
                root_index=idx,
                starts=(starts[0], starts[1], starts[2]),
                pairwise_distances=pairwise_distances(starts),
                u_slot=u_slot,
                v_slot=v_slot,
                decoy_slot=d_slot,
                aliases=(aliases[0], aliases[1], aliases[2]),
                pages_by_tag=pages_by_tag,
                queries_by_page=queries_by_page,
                provenance=_root_provenance(
                    split, "AB", idx, pil_bytes, [n.tobytes() for n in noises], sealed_key=sealed_key
                ),
            )
        )
    return roots


def _make_sum_query(
    *,
    qid: str,
    ptag: str,
    is_sealed: bool,
    aliases: Sequence[str],
    e1: tuple[int, int],
    e2: tuple[int, int],
    delta: int,
    phases: Sequence[int],
    om: tuple[tuple[str, str], ...],
    meta: dict[str, Any],
) -> S20QuerySpec:
    a = (int(phases[e1[1]]) - int(phases[e1[0]])) % 4
    b = (int(phases[e2[1]]) - int(phases[e2[0]])) % 4
    s = (a + b) % 4
    r = (s + int(delta)) % 4
    v2l = {val: ltr for ltr, val in om}
    ltr = v2l[str(r)]
    return _build_query_spec(
        query_id=qid,
        page_tag=ptag,
        task_type="SUM",
        is_sealed=is_sealed,
        aliases=aliases,
        expr=f"SUM {aliases[e1[0]]}>{aliases[e1[1]]} {aliases[e2[0]]}>{aliases[e2[1]]} d={int(delta)}",
        option_map=om,
        truth_output=f"{a}|{b}|{s}|{r}|{ltr}",
        truth_fields={"a": a, "b": b, "s": s, "r": r, "L": ltr},
        expr_spec={"e1": e1, "e2": e2, "delta": int(delta)},
        meta=meta,
    )


def _cyclic_left_shift_option_map(om: tuple[tuple[str, str], ...]) -> tuple[tuple[str, str], ...]:
    """Shift option semantics cyclically left by 1 position while keeping letters A, B, C, D fixed."""
    n = len(om)
    return tuple((om[i][0], om[(i + 1) % n][1]) for i in range(n))


def build_s20_b2_panel(
    split: str,
    n_roots: int,
    *,
    sealed_key: bytes | None = None,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20B2Root]:
    """Build Stage 20 B2 panel (5 jump + 2 SUM comp = 7 formal queries) + bound CF64 (11 extra queries)."""
    sealed = is_sealed_split(split)
    roots: list[S20B2Root] = []

    for idx in range(int(n_roots)):
        rng_lay = derive_s20_rng(split, "B2", idx, "layout", sealed_key=sealed_key)
        rng_pil = derive_s20_rng(split, "B2", idx, "pilot", sealed_key=sealed_key)
        rng_noi = derive_s20_rng(split, "B2", idx, "noise", sealed_key=sealed_key)
        rng_pha = derive_s20_rng(split, "B2", idx, "phase", sealed_key=sealed_key)
        rng_adr = derive_s20_rng(split, "B2", idx, "address", sealed_key=sealed_key)
        rng_ali = derive_s20_rng(split, "B2", idx, "alias", sealed_key=sealed_key)
        rng_del = derive_s20_rng(split, "B2", idx, "delta", sealed_key=sealed_key)
        rng_aug = derive_s20_rng(split, "B2", idx, "augment", sealed_key=sealed_key)

        starts = sample_slot_starts(4, split, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]

        phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
        pi = tuple(int(x) for x in rng_adr.permutation(4))
        aliases = _draw_aliases(4, is_sealed=sealed, rng_alias=rng_ali)
        delta1 = int(rng_del.integers(0, 2))
        delta2 = int(rng_del.integers(0, 2))

        clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
        pg_clean = _place_int16_bursts(starts, clean_iq)
        pages_by_tag: dict[str, np.ndarray] = {"CLEAN": pg_clean}
        for s_j in range(4):
            pages_by_tag[f"S{s_j}"] = rotate_page_slot_c64(pg_clean, starts[s_j], 2, half_only="h1")

        # 5 jump queries (shared suffix & option map over CLEAN, alias[0..3])
        om_jump = _shuffle_options(
            ("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]),
            derive_s20_rng(split, "B2", idx, "choice:q:0", sealed_key=sealed_key),
        )
        v2l_j = {val: ltr for ltr, val in om_jump}

        # 2 formal SUM comp queries on CLEAN
        om_c1 = _shuffle_options(("0", "1", "2", "3"), derive_s20_rng(split, "B2", idx, "choice:q:1", sealed_key=sealed_key))
        om_c2 = _shuffle_options(("0", "1", "2", "3"), derive_s20_rng(split, "B2", idx, "choice:q:2", sealed_key=sealed_key))

        e1_c1, e2_c1 = (pi[0], pi[1]), (pi[2], pi[3])
        e1_c2, e2_c2 = (pi[0], pi[2]), (pi[3], pi[2])

        q_c1 = _make_sum_query(
            qid=f"b2_{split}_{idx:06d}_comp1",
            ptag="CLEAN",
            is_sealed=sealed,
            aliases=aliases,
            e1=e1_c1,
            e2=e2_c1,
            delta=delta1,
            phases=phases,
            om=om_c1,
            meta={"task": "comp", "comp_name": "comp1", "delta": delta1, "pi": list(pi)},
        )
        q_c2 = _make_sum_query(
            qid=f"b2_{split}_{idx:06d}_comp2",
            ptag="CLEAN",
            is_sealed=sealed,
            aliases=aliases,
            e1=e1_c2,
            e2=e2_c2,
            delta=delta2,
            phases=phases,
            om=om_c2,
            meta={"task": "comp", "comp_name": "comp2", "delta": delta2, "pi": list(pi)},
        )

        queries_by_page: dict[str, tuple[S20QuerySpec, ...]] = {}
        for ptag in ("CLEAN", "S0", "S1", "S2", "S3"):
            lbl = "CLEAN" if ptag == "CLEAN" else aliases[int(ptag[1])]
            jq = _build_query_spec(
                query_id=f"b2_{split}_{idx:06d}_jump_{ptag}",
                page_tag=ptag,
                task_type="JUMP",
                is_sealed=sealed,
                aliases=aliases,
                expr="JUMP",
                option_map=om_jump,
                truth_output=v2l_j[lbl],
                truth_fields={"label": lbl},
                expr_spec={},
                meta={"task": "jump", "target": ptag},
            )
            if ptag == "CLEAN":
                queries_by_page[ptag] = (jq, q_c1, q_c2)
            else:
                queries_by_page[ptag] = (jq,)

        # Bound CF64: 11 extra compositional intervention queries (Section 2.3)
        def _rot_phases(base_ph: Sequence[int], shifts: dict[int, int]) -> tuple[int, ...]:
            return tuple((int(base_ph[s]) + int(shifts.get(s, 0))) % 4 for s in range(4))

        def _rot_page_multi(shifts: dict[int, int]) -> np.ndarray:
            pg = pg_clean
            for sl_i, k_sh in sorted(shifts.items()):
                if int(k_sh) % 4 != 0:
                    pg = rotate_page_slot_c64(pg, starts[sl_i], int(k_sh), half_only="full")
            return pg

        cf_pages: dict[str, np.ndarray] = {}
        cf_qs: list[S20QuerySpec] = []

        # comp1: T1(t) rotates pi[1] by +t; T2(t) rotates pi[3] by +t
        c1_pg_specs = [
            ("c1_T1_p1", {pi[1]: 1}),
            ("c1_T2_p1", {pi[3]: 1}),
            ("c1_T1_p1_T2_m1", {pi[1]: 1, pi[3]: 3}),
        ]
        for tag, sh in c1_pg_specs:
            pg_cf = _rot_page_multi(sh)
            cf_pages[tag] = pg_cf
            ph_cf = _rot_phases(phases, sh)
            cf_qs.append(
                _make_sum_query(
                    qid=f"b2_{split}_{idx:06d}_cf_{tag}",
                    ptag=tag,
                    is_sealed=sealed,
                    aliases=aliases,
                    e1=e1_c1,
                    e2=e2_c1,
                    delta=delta1,
                    phases=ph_cf,
                    om=om_c1,
                    meta={"task": "cf", "comp_name": "comp1", "cf_kind": tag},
                )
            )
        # comp1 delta flip & option cyclic left shift (on CLEAN)
        cf_qs.append(
            _make_sum_query(
                qid=f"b2_{split}_{idx:06d}_cf_c1_flip_delta",
                ptag="CLEAN",
                is_sealed=sealed,
                aliases=aliases,
                e1=e1_c1,
                e2=e2_c1,
                delta=1 - delta1,
                phases=phases,
                om=om_c1,
                meta={"task": "cf", "comp_name": "comp1", "cf_kind": "c1_flip_delta"},
            )
        )
        cf_qs.append(
            _make_sum_query(
                qid=f"b2_{split}_{idx:06d}_cf_c1_shift_opts",
                ptag="CLEAN",
                is_sealed=sealed,
                aliases=aliases,
                e1=e1_c1,
                e2=e2_c1,
                delta=delta1,
                phases=phases,
                om=_cyclic_left_shift_option_map(om_c1),
                meta={"task": "cf", "comp_name": "comp1", "cf_kind": "c1_shift_opts"},
            )
        )

        # comp2: T1(t) rotates pi[0] by -t; T2(t) rotates pi[3] by -t; shared target pi[2] by +1
        c2_pg_specs = [
            ("c2_T1_p1", {pi[0]: 3}),
            ("c2_T2_p1", {pi[3]: 3}),
            ("c2_T1_p1_T2_m1", {pi[0]: 3, pi[3]: 1}),
            ("c2_shared_pi2_p1", {pi[2]: 1}),
        ]
        for tag, sh in c2_pg_specs:
            pg_cf = _rot_page_multi(sh)
            cf_pages[tag] = pg_cf
            ph_cf = _rot_phases(phases, sh)
            cf_qs.append(
                _make_sum_query(
                    qid=f"b2_{split}_{idx:06d}_cf_{tag}",
                    ptag=tag,
                    is_sealed=sealed,
                    aliases=aliases,
                    e1=e1_c2,
                    e2=e2_c2,
                    delta=delta2,
                    phases=ph_cf,
                    om=om_c2,
                    meta={"task": "cf", "comp_name": "comp2", "cf_kind": tag},
                )
            )
        # comp2 delta flip & option cyclic left shift (on CLEAN)
        cf_qs.append(
            _make_sum_query(
                qid=f"b2_{split}_{idx:06d}_cf_c2_flip_delta",
                ptag="CLEAN",
                is_sealed=sealed,
                aliases=aliases,
                e1=e1_c2,
                e2=e2_c2,
                delta=1 - delta2,
                phases=phases,
                om=om_c2,
                meta={"task": "cf", "comp_name": "comp2", "cf_kind": "c2_flip_delta"},
            )
        )
        cf_qs.append(
            _make_sum_query(
                qid=f"b2_{split}_{idx:06d}_cf_c2_shift_opts",
                ptag="CLEAN",
                is_sealed=sealed,
                aliases=aliases,
                e1=e1_c2,
                e2=e2_c2,
                delta=delta2,
                phases=phases,
                om=_cyclic_left_shift_option_map(om_c2),
                meta={"task": "cf", "comp_name": "comp2", "cf_kind": "c2_shift_opts"},
            )
        )

        # Verify exact CF64 algebraic invariants (Section 2.3)
        assert len(cf_qs) == 11
        # Check compensation invariants (T1(1)T2(-1): a'!=a, b'!=b, s'==s, r'==r, L'==L)
        c1_comp = next(q for q in cf_qs if q.meta["cf_kind"] == "c1_T1_p1_T2_m1")
        assert c1_comp.truth_fields["a"] == (q_c1.truth_fields["a"] + 1) % 4
        assert c1_comp.truth_fields["b"] == (q_c1.truth_fields["b"] - 1) % 4
        assert c1_comp.truth_fields["s"] == q_c1.truth_fields["s"]
        assert c1_comp.truth_fields["L"] == q_c1.truth_fields["L"]
        c2_comp = next(q for q in cf_qs if q.meta["cf_kind"] == "c2_T1_p1_T2_m1")
        assert c2_comp.truth_fields["a"] == (q_c2.truth_fields["a"] + 1) % 4
        assert c2_comp.truth_fields["b"] == (q_c2.truth_fields["b"] - 1) % 4
        assert c2_comp.truth_fields["s"] == q_c2.truth_fields["s"]
        assert c2_comp.truth_fields["L"] == q_c2.truth_fields["L"]
        # Check shared target pi[2] +1: a+1, b+1, s+2, r+2, edge pi0->pi3 unchanged
        c2_sh = next(q for q in cf_qs if q.meta["cf_kind"] == "c2_shared_pi2_p1")
        assert c2_sh.truth_fields["a"] == (q_c2.truth_fields["a"] + 1) % 4
        assert c2_sh.truth_fields["b"] == (q_c2.truth_fields["b"] + 1) % 4
        assert c2_sh.truth_fields["s"] == (q_c2.truth_fields["s"] + 2) % 4

        # S2 comp training intervention signs t in {+1, -1} (Section 3.4)
        train_comp_t = {
            "comp1": (
                1 if int(rng_aug.integers(0, 2)) == 0 else -1,
                1 if int(rng_aug.integers(0, 2)) == 0 else -1,
            ),
            "comp2": (
                1 if int(rng_aug.integers(0, 2)) == 0 else -1,
                1 if int(rng_aug.integers(0, 2)) == 0 else -1,
            ),
        }

        if verify_oracles:
            st_cache: dict[str, QuantizedOperatorState] = {}
            for ptag, qs in queries_by_page.items():
                for q in qs:
                    st_cache[ptag] = verify_dual_oracles_for_query(
                        pages_by_tag[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag)
                    )
            for q in cf_qs:
                ptag = q.page_tag
                pg_use = pg_clean if ptag == "CLEAN" else cf_pages[ptag]
                st_cache[ptag] = verify_dual_oracles_for_query(
                    pg_use, starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag)
                )

        roots.append(
            S20B2Root(
                root_id=f"s20_B2_{split}_{idx:06d}",
                split=split,
                panel="B2",
                root_index=idx,
                starts=(starts[0], starts[1], starts[2], starts[3]),
                pairwise_distances=pairwise_distances(starts),
                phases_z4=phases,
                pi=pi,
                deltas=(delta1, delta2),
                aliases=(aliases[0], aliases[1], aliases[2], aliases[3]),
                pages_by_tag=pages_by_tag,
                queries_by_page=queries_by_page,
                cf_pages_by_tag=cf_pages,
                cf_queries=tuple(cf_qs),
                train_comp_t=train_comp_t,
                provenance=_root_provenance(
                    split, "B2", idx, [pilot.tobytes()], [n.tobytes() for n in noises], sealed_key=sealed_key
                ),
            )
        )
    return roots


def build_s20_dir_panel(
    split: str,
    n_roots: int = 64,
    *,
    sealed_key: bytes | None = None,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20DirectionRoot]:
    """Build Stage 20 DIR panel (independent roots, AB-type decoy, +pi/2 vs -pi/2 twin, fixed query)."""
    sealed = is_sealed_split(split)
    roots: list[S20DirectionRoot] = []

    for idx in range(int(n_roots)):
        rng_lay = derive_s20_rng(split, "DIR", idx, "layout", sealed_key=sealed_key)
        rng_pil = derive_s20_rng(split, "DIR", idx, "pilot", sealed_key=sealed_key)
        rng_noi = derive_s20_rng(split, "DIR", idx, "noise", sealed_key=sealed_key)
        rng_adr = derive_s20_rng(split, "DIR", idx, "address", sealed_key=sealed_key)
        rng_ali = derive_s20_rng(split, "DIR", idx, "alias", sealed_key=sealed_key)
        rng_ch = derive_s20_rng(split, "DIR", idx, "choice:q:0", sealed_key=sealed_key)
        rng_ord = derive_s20_rng(split, "DIR", idx, "order", sealed_key=sealed_key)

        starts = sample_slot_starts(3, split, rng_lay)
        perm_roles = [int(x) for x in rng_adr.permutation(3)]
        u_slot, v_slot, d_slot = perm_roles[0], perm_roles[1], perm_roles[2]
        reversed_q = bool(int(rng_adr.integers(0, 2)) == 1)

        shared_first = min(u_slot, v_slot)
        if shared_first < d_slot:
            p_shared = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            p_decoy = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [p_shared.tobytes(), p_decoy.tobytes()]
        else:
            p_decoy = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            p_shared = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [p_decoy.tobytes(), p_shared.tobytes()]

        slot_pilots = [p_decoy if s == d_slot else p_shared for s in range(3)]
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(slot_pilots[s], noises[s]) for s in range(3)]
        pg_k0 = _place_int16_bursts(starts, base0_iq)
        pg_pos = rotate_page_slot_c64(pg_k0, starts[v_slot], 1, half_only="full")
        pg_neg = rotate_page_slot_c64(pg_k0, starts[v_slot], 3, half_only="full")
        verify_c4_power_equal(pg_pos, pg_neg)

        aliases = _draw_aliases(3, is_sealed=sealed, rng_alias=rng_ali)
        om = _shuffle_options(("POS", "NEG"), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        qu, qv = (v_slot, u_slot) if reversed_q else (u_slot, v_slot)
        lbl_pos = "NEG" if reversed_q else "POS"
        lbl_neg = "POS" if reversed_q else "NEG"

        q_pos = _build_query_spec(
            query_id=f"dir_{split}_{idx:06d}_pos_k1",
            page_tag="pos_k1",
            task_type="SIGN",
            is_sealed=sealed,
            aliases=aliases,
            expr=f"SIGN {aliases[qu]}>{aliases[qv]}",
            option_map=om,
            truth_output=v2l[lbl_pos],
            truth_fields={"label": lbl_pos},
            expr_spec={"u": qu, "v": qv},
            meta={"reversed_query": reversed_q, "page_role": "pos_k1"},
        )
        q_neg = _build_query_spec(
            query_id=f"dir_{split}_{idx:06d}_neg_k3",
            page_tag="neg_k3",
            task_type="SIGN",
            is_sealed=sealed,
            aliases=aliases,
            expr=f"SIGN {aliases[qu]}>{aliases[qv]}",
            option_map=om,
            truth_output=v2l[lbl_neg],
            truth_fields={"label": lbl_neg},
            expr_spec={"u": qu, "v": qv},
            meta={"reversed_query": reversed_q, "page_role": "neg_k3"},
        )
        assert q_pos.user_suffix == q_neg.user_suffix
        assert q_pos.truth_output != q_neg.truth_output

        if verify_oracles:
            verify_dual_oracles_for_query(pg_pos, starts, q_pos, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg_neg, starts, q_neg, aliases_by_slot=aliases)

        eval_order = ("pos_k1", "neg_k3") if int(rng_ord.integers(0, 2)) == 0 else ("neg_k3", "pos_k1")
        roots.append(
            S20DirectionRoot(
                root_id=f"s20_DIR_{split}_{idx:06d}",
                split=split,
                panel="DIR",
                root_index=idx,
                starts=(starts[0], starts[1], starts[2]),
                pairwise_distances=pairwise_distances(starts),
                u_slot=u_slot,
                v_slot=v_slot,
                decoy_slot=d_slot,
                reversed_query=reversed_q,
                aliases=(aliases[0], aliases[1], aliases[2]),
                pages_by_tag={"pos_k1": pg_pos, "neg_k3": pg_neg},
                eval_page_order=eval_order,
                query_pos=q_pos,
                query_neg=q_neg,
                provenance=_root_provenance(
                    split, "DIR", idx, pil_bytes, [n.tobytes() for n in noises], sealed_key=sealed_key
                ),
            )
        )
    return roots


def build_s20_sel_eng_panel(
    split: str,
    panel: Literal["SEL", "ENG"],
    n_roots: int,
    *,
    sealed_key: bytes | None = None,
    snr_db: float = SEL_ENG_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20SelEngRoot]:
    """Build Stage 20 SEL/ENG panel (4 slots, even/odd orthogonal masks * 1.25, exact C4 rotations)."""
    if panel not in ("SEL", "ENG"):
        raise ValueError(f"panel must be 'SEL' or 'ENG', got {panel!r}")
    sealed = is_sealed_split(split)
    even_mask = np.zeros(BURST_LEN, dtype=np.float64)
    even_mask[0::2] = 1.0
    odd_mask = np.zeros(BURST_LEN, dtype=np.float64)
    odd_mask[1::2] = 1.0

    roots: list[S20SelEngRoot] = []
    for idx in range(int(n_roots)):
        rng_lay = derive_s20_rng(split, panel, idx, "layout", sealed_key=sealed_key)
        rng_pil = derive_s20_rng(split, panel, idx, "pilot", sealed_key=sealed_key)
        rng_noi = derive_s20_rng(split, panel, idx, "noise", sealed_key=sealed_key)
        rng_adr = derive_s20_rng(split, panel, idx, "address", sealed_key=sealed_key)
        rng_ali = derive_s20_rng(split, panel, idx, "alias", sealed_key=sealed_key)

        starts = sample_slot_starts(4, split, rng_lay)
        perm_roles = [int(x) for x in rng_adr.permutation(4)]
        u1, v1, u2, v2 = perm_roles[0], perm_roles[1], perm_roles[2], perm_roles[3]

        # Pilots in ascending order of first-used physical slot index
        p1_first = min(u1, v1)
        p2_first = min(u2, v2)
        if p1_first < p2_first:
            p1 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            p2 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [p1.tobytes(), p2.tobytes()]
        else:
            p2 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            p1 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [p2.tobytes(), p1.tobytes()]

        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq: list[tuple[np.ndarray, np.ndarray]] = []
        for s in range(4):
            if s in (u1, v1):
                base0_iq.append(_synthesize_base0_quantized_burst(p1, noises[s], mask_fp64=even_mask, amp=SEL_ENG_AMP))
            else:
                base0_iq.append(_synthesize_base0_quantized_burst(p2, noises[s], mask_fp64=odd_mask, amp=SEL_ENG_AMP))

        # Exact cross-pair Gram == 0.0 audit on quantized base0 bursts
        for s1_i in (u1, v1):
            z1 = int16_iq_to_complex64(base0_iq[s1_i][0], base0_iq[s1_i][1])
            for s2_i in (u2, v2):
                z2 = int16_iq_to_complex64(base0_iq[s2_i][0], base0_iq[s2_i][1])
                cross = np.vdot(z1.astype(np.complex128), z2.astype(np.complex128))
                if cross != 0.0 + 0.0j:
                    raise OracleAuditError(f"Non-zero cross-pair Gram in {panel}: {cross}")

        # Construct ALL pages purely via exact C4 rotation of base0_iq
        pg_00 = _place_int16_bursts(starts, base0_iq)
        pg_pp = rotate_page_slot_c64(
            rotate_page_slot_c64(pg_00, starts[v1], 1, half_only="full"), starts[v2], 1, half_only="full"
        )
        pg_mp = rotate_page_slot_c64(pg_pp, starts[v1], 2, half_only="full")
        pg_pm = rotate_page_slot_c64(pg_pp, starts[v2], 2, half_only="full")
        pg_mm = rotate_page_slot_c64(pg_mp, starts[v2], 2, half_only="full")
        # Uncertain pair-1 pages derived strictly from `++` by rotating v1 to k=0 and k=2 (exact C4!)
        pg_unc1_k0 = rotate_page_slot_c64(pg_pp, starts[v1], 3, half_only="full")  # k=1 -> 0
        pg_unc1_k2 = rotate_page_slot_c64(pg_pp, starts[v1], 1, half_only="full")  # k=1 -> 2
        # Uncertain pair-2 pages for SEL training (v1=+, v2 rotated to k=0 and k=2)
        pg_unc2_k0 = rotate_page_slot_c64(pg_pp, starts[v2], 3, half_only="full")
        pg_unc2_k2 = rotate_page_slot_c64(pg_pp, starts[v2], 1, half_only="full")

        pages_by_tag = {
            "++": pg_pp,
            "-+": pg_mp,
            "+-": pg_pm,
            "--": pg_mm,
            "unc1_k0": pg_unc1_k0,
            "unc1_k2": pg_unc1_k2,
            "unc2_k0": pg_unc2_k0,
            "unc2_k2": pg_unc2_k2,
        }
        for ptag, pg in pages_by_tag.items():
            verify_c4_power_equal(pg_pp, pg)

        aliases = _draw_aliases(4, is_sealed=sealed, rng_alias=rng_ali)
        # Same option map for fwd/rev within each SEL/ENG pair (Section 2.4)
        om_p1_sign = _shuffle_options(("POS", "NEG"), derive_s20_rng(split, panel, idx, "choice:q:0", sealed_key=sealed_key))
        om_p2_sign = _shuffle_options(("POS", "NEG"), derive_s20_rng(split, panel, idx, "choice:q:1", sealed_key=sealed_key))
        om_p1_axis = _shuffle_options(
            ("POS", "NEG", "NON_ORTHO"), derive_s20_rng(split, panel, idx, "choice:q:2", sealed_key=sealed_key)
        )
        om_p2_axis = _shuffle_options(
            ("POS", "NEG", "NON_ORTHO"), derive_s20_rng(split, panel, idx, "choice:q:3", sealed_key=sealed_key)
        )

        def _mk_s(qid: str, ptag: str, u: int, v: int, pos_bool: bool, om: tuple[tuple[str, str], ...], role: str) -> S20QuerySpec:
            lbl = "POS" if pos_bool else "NEG"
            v2l = {val: ltr for ltr, val in om}
            return _build_query_spec(
                query_id=qid,
                page_tag=ptag,
                task_type="SIGN",
                is_sealed=sealed,
                aliases=aliases,
                expr=f"SIGN {aliases[u]}>{aliases[v]}",
                option_map=om,
                truth_output=v2l[lbl],
                truth_fields={"label": lbl},
                expr_spec={"u": u, "v": v},
                meta={"role": role, "u": u, "v": v},
            )

        def _mk_a(qid: str, ptag: str, u: int, v: int, lbl: str, om: tuple[tuple[str, str], ...], role: str) -> S20QuerySpec:
            v2l = {val: ltr for ltr, val in om}
            return _build_query_spec(
                query_id=qid,
                page_tag=ptag,
                task_type="AXIS",
                is_sealed=sealed,
                aliases=aliases,
                expr=f"AXIS {aliases[u]}>{aliases[v]}",
                option_map=om,
                truth_output=v2l[lbl],
                truth_fields={"label": lbl},
                expr_spec={"u": u, "v": v},
                meta={"role": role, "u": u, "v": v},
            )

        queries_by_page: dict[str, tuple[S20QuerySpec, ...]] = {}
        for ptag, p1_pos, p2_pos in (
            ("++", True, True),
            ("-+", False, True),
            ("+-", True, False),
            ("--", False, False),
        ):
            queries_by_page[ptag] = (
                _mk_s(f"{panel.lower()}_{split}_{idx:06d}_{ptag}_p1fwd", ptag, u1, v1, p1_pos, om_p1_sign, "p1_fwd"),
                _mk_s(f"{panel.lower()}_{split}_{idx:06d}_{ptag}_p1rev", ptag, v1, u1, not p1_pos, om_p1_sign, "p1_rev"),
                _mk_s(f"{panel.lower()}_{split}_{idx:06d}_{ptag}_p2fwd", ptag, u2, v2, p2_pos, om_p2_sign, "p2_fwd"),
                _mk_s(f"{panel.lower()}_{split}_{idx:06d}_{ptag}_p2rev", ptag, v2, u2, not p2_pos, om_p2_sign, "p2_rev"),
            )

        for ptag in ("unc1_k0", "unc1_k2"):
            queries_by_page[ptag] = (
                _mk_a(f"{panel.lower()}_{split}_{idx:06d}_{ptag}_p1axis", ptag, u1, v1, "NON_ORTHO", om_p1_axis, "unc_p1_axis"),
                _mk_s(f"{panel.lower()}_{split}_{idx:06d}_{ptag}_p2fwd", ptag, u2, v2, True, om_p2_sign, "unc_p2_fwd"),
            )

        sel_p1_axis = {
            "++": _mk_a(f"{panel.lower()}_{split}_{idx:06d}_pp_p1axis", "++", u1, v1, "POS", om_p1_axis, "sel_p1_axis"),
            "-+": _mk_a(f"{panel.lower()}_{split}_{idx:06d}_mp_p1axis", "-+", u1, v1, "NEG", om_p1_axis, "sel_p1_axis"),
            "unc1_k0": queries_by_page["unc1_k0"][0],
            "unc1_k2": queries_by_page["unc1_k2"][0],
        }
        sel_p2_axis = {
            "++": _mk_a(f"{panel.lower()}_{split}_{idx:06d}_pp_p2axis", "++", u2, v2, "POS", om_p2_axis, "sel_p2_axis"),
            "+-": _mk_a(f"{panel.lower()}_{split}_{idx:06d}_pm_p2axis", "+-", u2, v2, "NEG", om_p2_axis, "sel_p2_axis"),
            "unc2_k0": _mk_a(f"{panel.lower()}_{split}_{idx:06d}_unc2k0_p2axis", "unc2_k0", u2, v2, "NON_ORTHO", om_p2_axis, "sel_p2_axis"),
            "unc2_k2": _mk_a(f"{panel.lower()}_{split}_{idx:06d}_unc2k2_p2axis", "unc2_k2", u2, v2, "NON_ORTHO", om_p2_axis, "sel_p2_axis"),
        }

        if verify_oracles:
            st_cache: dict[str, QuantizedOperatorState] = {}
            for ptag, qs in queries_by_page.items():
                for q in qs:
                    st_cache[ptag] = verify_dual_oracles_for_query(
                        pages_by_tag[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag)
                    )
            for ptag, q in sel_p1_axis.items():
                st_cache[ptag] = verify_dual_oracles_for_query(
                    pages_by_tag[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag)
                )
            for ptag, q in sel_p2_axis.items():
                st_cache[ptag] = verify_dual_oracles_for_query(
                    pages_by_tag[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag)
                )

        roots.append(
            S20SelEngRoot(
                root_id=f"s20_{panel}_{split}_{idx:06d}",
                split=split,
                panel=panel,
                root_index=idx,
                starts=(starts[0], starts[1], starts[2], starts[3]),
                pairwise_distances=pairwise_distances(starts),
                role_slots=(u1, v1, u2, v2),
                aliases=(aliases[0], aliases[1], aliases[2], aliases[3]),
                pages_by_tag=pages_by_tag,
                queries_by_page=queries_by_page,
                sel_p1_axis_queries=sel_p1_axis,
                sel_p2_axis_queries=sel_p2_axis,
                provenance=_root_provenance(
                    split, panel, idx, pil_bytes, [n.tobytes() for n in noises], sealed_key=sealed_key
                ),
            )
        )
    return roots


def build_s20_at_panel(
    split: str,
    n_per_class: int,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20AtomicRoot]:
    """Build strictly typed Stage 20 AT panel (`SIGN, AXIS, PHASE, JUMP`, `4 * n_per_class` roots).

    Public splits ONLY (never accepts sealed keys). Returns strictly typed `S20AtomicRoot` objects.
    """
    if is_sealed_split(split):
        raise SealedKeyError(f"AT panel is public-only; refusing sealed split={split!r}")
    if int(n_per_class) < 1:
        raise ValueError(f"n_per_class must be >= 1, got {n_per_class}")

    ordered_pairs_4 = [(u, v) for u in range(4) for v in range(4) if u != v]
    roots: list[S20AtomicRoot] = []
    total = 4 * int(n_per_class)
    for idx in range(total):
        atom_cls = AT_CLASSES[idx % 4]
        rng_lay = derive_s20_rng(split, "AT", idx, "layout")
        rng_pil = derive_s20_rng(split, "AT", idx, "pilot")
        rng_noi = derive_s20_rng(split, "AT", idx, "noise")
        rng_pha = derive_s20_rng(split, "AT", idx, "phase")
        rng_adr = derive_s20_rng(split, "AT", idx, "address")
        rng_ali = derive_s20_rng(split, "AT", idx, "alias")
        rng_ch = derive_s20_rng(split, "AT", idx, "choice:q:0")
        rng_ord = derive_s20_rng(split, "AT", idx, "order")

        if atom_cls == "SIGN":
            starts = sample_slot_starts(3, split, rng_lay)
            use_b1_mode = int(rng_adr.integers(0, 2)) == 0
            aliases = _draw_aliases(3, is_sealed=False, rng_alias=rng_ali)
            om = _shuffle_options(("POS", "NEG"), rng_ch)
            v2l = {val: ltr for ltr, val in om}
            if use_b1_mode:
                # 3-slot B1-type with live distractor leaf
                anchor = int(rng_adr.integers(0, 3))
                leaves = [s for s in range(3) if s != anchor]
                target_leaf = leaves[int(rng_adr.integers(0, 2))]
                other_leaf = leaves[1] if target_leaf == leaves[0] else leaves[0]
                rev = bool(int(rng_adr.integers(0, 2)) == 1)
                pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                pil_bytes = [pilot.tobytes()]
                noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
                base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(3)]
                s_t = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
                s_o = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
                k_map = {anchor: 0, target_leaf: (1 if s_t > 0 else 3), other_leaf: (1 if s_o > 0 else 3)}
                p0_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], k_map[s]) for s in range(3)]
                pg0 = _place_int16_bursts(starts, p0_iq)
                pg1 = rotate_page_slot_c64(pg0, starts[target_leaf], 2, half_only="full")
                qu, qv = (target_leaf, anchor) if rev else (anchor, target_leaf)
                eff_sign0 = -s_t if rev else s_t
                lbl0 = "POS" if eff_sign0 > 0 else "NEG"
                lbl1 = "NEG" if eff_sign0 > 0 else "POS"
                submode = "b1_live_leaf"
            else:
                # 3-slot DIR-type with independent decoy
                perm_roles = [int(x) for x in rng_adr.permutation(3)]
                u_s, v_s, d_s = perm_roles[0], perm_roles[1], perm_roles[2]
                rev = bool(int(rng_adr.integers(0, 2)) == 1)
                if min(u_s, v_s) < d_s:
                    p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    pil_bytes = [p_sh.tobytes(), p_dc.tobytes()]
                else:
                    p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    pil_bytes = [p_dc.tobytes(), p_sh.tobytes()]
                noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
                s_pils = [p_dc if s == d_s else p_sh for s in range(3)]
                base0_iq = [_synthesize_base0_quantized_burst(s_pils[s], noises[s]) for s in range(3)]
                pg_k0 = _place_int16_bursts(starts, base0_iq)
                pg0 = rotate_page_slot_c64(pg_k0, starts[v_s], 1, half_only="full")
                pg1 = rotate_page_slot_c64(pg_k0, starts[v_s], 3, half_only="full")
                qu, qv = (v_s, u_s) if rev else (u_s, v_s)
                lbl0 = "NEG" if rev else "POS"
                lbl1 = "POS" if rev else "NEG"
                submode = "dir_decoy"

            if int(rng_ord.integers(0, 2)) == 1:
                pg0, pg1 = pg1, pg0
                lbl0, lbl1 = lbl1, lbl0
            qa = _build_query_spec(
                query_id=f"at_{split}_{idx:06d}_SIGN_a",
                page_tag="a",
                task_type="SIGN",
                is_sealed=False,
                aliases=aliases,
                expr=f"SIGN {aliases[qu]}>{aliases[qv]}",
                option_map=om,
                truth_output=v2l[lbl0],
                truth_fields={"label": lbl0},
                expr_spec={"u": qu, "v": qv},
                meta={"atom_class": "SIGN", "submode": submode},
            )
            qb = _build_query_spec(
                query_id=f"at_{split}_{idx:06d}_SIGN_b",
                page_tag="b",
                task_type="SIGN",
                is_sealed=False,
                aliases=aliases,
                expr=f"SIGN {aliases[qu]}>{aliases[qv]}",
                option_map=om,
                truth_output=v2l[lbl1],
                truth_fields={"label": lbl1},
                expr_spec={"u": qu, "v": qv},
                meta={"atom_class": "SIGN", "submode": submode},
            )

        elif atom_cls == "AXIS":
            starts = sample_slot_starts(3, split, rng_lay)
            perm_roles = [int(x) for x in rng_adr.permutation(3)]
            u_s, v_s, d_s = perm_roles[0], perm_roles[1], perm_roles[2]
            if min(u_s, v_s) < d_s:
                p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                pil_bytes = [p_sh.tobytes(), p_dc.tobytes()]
            else:
                p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                pil_bytes = [p_dc.tobytes(), p_sh.tobytes()]
            noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
            s_pils = [p_dc if s == d_s else p_sh for s in range(3)]
            base0_iq = [_synthesize_base0_quantized_burst(s_pils[s], noises[s]) for s in range(3)]
            pg_k0 = _place_int16_bursts(starts, base0_iq)
            ka, kb = ABST_CROSS_PHASE_PAIRS[int(rng_pha.integers(0, len(ABST_CROSS_PHASE_PAIRS)))]
            if int(rng_ord.integers(0, 2)) == 1:
                ka, kb = kb, ka
            pg0 = rotate_page_slot_c64(pg_k0, starts[v_s], ka, half_only="full")
            pg1 = rotate_page_slot_c64(pg_k0, starts[v_s], kb, half_only="full")
            k_to_lbl = {0: "NON_ORTHO", 1: "POS", 2: "NON_ORTHO", 3: "NEG"}
            lbl0, lbl1 = k_to_lbl[ka], k_to_lbl[kb]
            aliases = _draw_aliases(3, is_sealed=False, rng_alias=rng_ali)
            om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
            v2l = {val: ltr for ltr, val in om}
            qa = _build_query_spec(
                query_id=f"at_{split}_{idx:06d}_AXIS_a",
                page_tag="a",
                task_type="AXIS",
                is_sealed=False,
                aliases=aliases,
                expr=f"AXIS {aliases[u_s]}>{aliases[v_s]}",
                option_map=om,
                truth_output=v2l[lbl0],
                truth_fields={"label": lbl0},
                expr_spec={"u": u_s, "v": v_s},
                meta={"atom_class": "AXIS", "ka": ka, "kb": kb},
            )
            qb = _build_query_spec(
                query_id=f"at_{split}_{idx:06d}_AXIS_b",
                page_tag="b",
                task_type="AXIS",
                is_sealed=False,
                aliases=aliases,
                expr=f"AXIS {aliases[u_s]}>{aliases[v_s]}",
                option_map=om,
                truth_output=v2l[lbl1],
                truth_fields={"label": lbl1},
                expr_spec={"u": u_s, "v": v_s},
                meta={"atom_class": "AXIS", "ka": ka, "kb": kb},
            )

        elif atom_cls == "PHASE":
            starts = sample_slot_starts(4, split, rng_lay)
            pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [pilot.tobytes()]
            noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
            base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]
            phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
            clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
            pg_base = _place_int16_bursts(starts, clean_iq)
            u_s, v_s = ordered_pairs_4[int(rng_adr.integers(0, len(ordered_pairs_4)))]
            t_step = 1 if int(rng_adr.integers(0, 2)) == 0 else -1
            pg_rot = rotate_page_slot_c64(pg_base, starts[v_s], t_step % 4, half_only="full")
            k0 = (phases[v_s] - phases[u_s]) % 4
            k1 = (k0 + t_step) % 4
            pg0, pg1 = pg_base, pg_rot
            if int(rng_ord.integers(0, 2)) == 1:
                pg0, pg1 = pg1, pg0
                k0, k1 = k1, k0
            aliases = _draw_aliases(4, is_sealed=False, rng_alias=rng_ali)
            qa = _build_query_spec(
                query_id=f"at_{split}_{idx:06d}_PHASE_a",
                page_tag="a",
                task_type="PHASE",
                is_sealed=False,
                aliases=aliases,
                expr=f"PHASE {aliases[u_s]}>{aliases[v_s]}",
                option_map=(),
                truth_output=str(k0),
                truth_fields={"k": k0},
                expr_spec={"u": u_s, "v": v_s},
                meta={"atom_class": "PHASE", "t_step": t_step},
            )
            qb = _build_query_spec(
                query_id=f"at_{split}_{idx:06d}_PHASE_b",
                page_tag="b",
                task_type="PHASE",
                is_sealed=False,
                aliases=aliases,
                expr=f"PHASE {aliases[u_s]}>{aliases[v_s]}",
                option_map=(),
                truth_output=str(k1),
                truth_fields={"k": k1},
                expr_spec={"u": u_s, "v": v_s},
                meta={"atom_class": "PHASE", "t_step": t_step},
            )

        else:  # JUMP
            starts = sample_slot_starts(4, split, rng_lay)
            pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
            pil_bytes = [pilot.tobytes()]
            noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
            base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]
            phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
            clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
            pg_clean = _place_int16_bursts(starts, clean_iq)
            j_slot = int(rng_adr.integers(0, 4))
            pg_jump = rotate_page_slot_c64(pg_clean, starts[j_slot], 2, half_only="h1")
            aliases = _draw_aliases(4, is_sealed=False, rng_alias=rng_ali)
            om = _shuffle_options(("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]), rng_ch)
            v2l = {val: ltr for ltr, val in om}
            lbl0, lbl1 = "CLEAN", aliases[j_slot]
            pg0, pg1 = pg_clean, pg_jump
            if int(rng_ord.integers(0, 2)) == 1:
                pg0, pg1 = pg1, pg0
                lbl0, lbl1 = lbl1, lbl0
            qa = _build_query_spec(
                query_id=f"at_{split}_{idx:06d}_JUMP_a",
                page_tag="a",
                task_type="JUMP",
                is_sealed=False,
                aliases=aliases,
                expr="JUMP",
                option_map=om,
                truth_output=v2l[lbl0],
                truth_fields={"label": lbl0},
                expr_spec={},
                meta={"atom_class": "JUMP", "jump_slot": j_slot},
            )
            qb = _build_query_spec(
                query_id=f"at_{split}_{idx:06d}_JUMP_b",
                page_tag="b",
                task_type="JUMP",
                is_sealed=False,
                aliases=aliases,
                expr="JUMP",
                option_map=om,
                truth_output=v2l[lbl1],
                truth_fields={"label": lbl1},
                expr_spec={},
                meta={"atom_class": "JUMP", "jump_slot": j_slot},
            )

        verify_c4_power_equal(pg0, pg1)
        assert qa.user_suffix == qb.user_suffix
        assert qa.truth_output != qb.truth_output
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)

        roots.append(
            S20AtomicRoot(
                root_id=f"s20_AT_{split}_{idx:06d}",
                split=split,
                panel="AT",
                root_index=idx,
                atom_class=atom_cls,  # type: ignore[arg-type]
                starts=starts,
                pairwise_distances=pairwise_distances(starts),
                aliases=aliases,
                page_a=pg0,
                page_b=pg1,
                query_a=qa,
                query_b=qb,
                provenance=_root_provenance(
                    split, "AT", idx, pil_bytes, [n.tobytes() for n in noises], sealed_key=None
                ),
            )
        )
    return roots


def build_s20_sealed_escrow_bundle(
    *,
    key_blind: bytes,
    key_dir: bytes,
    key_eng: bytes,
    n_blind: int = 64,
    n_dir: int = 64,
    n_eng: int = 8,
) -> dict[str, Any]:
    """Escrow-only sealed instantiation requiring three distinct 32-byte keys (Section 2.1)."""
    if len({bytes(key_blind), bytes(key_dir), bytes(key_eng)}) != 3:
        raise SealedKeyError("Sealed scopes blind, dir_64, eng_8 must use three distinct 32-byte keys")
    return {
        "blind": {
            "B1": build_s20_b1_panel("blind", n_blind, sealed_key=key_blind),
            "AB": build_s20_ab_panel("blind", n_blind, sealed_key=key_blind),
            "B2": build_s20_b2_panel("blind", n_blind, sealed_key=key_blind),
        },
        "dir_64": {"DIR": build_s20_dir_panel("dir_64", n_dir, sealed_key=key_dir)},
        "eng_8": {"ENG": build_s20_sel_eng_panel("eng_8", "ENG", n_eng, sealed_key=key_eng)},
    }


# ---------------------------------------------------------------------------
# Section 2.1.4 Isolation Registry & Section 4.1 Exhaustive Algebraic / Lookup Audits
# ---------------------------------------------------------------------------

def audit_domain_isolation_registry(
    split_bundles: dict[str, dict[str, Sequence[Any]]],
) -> dict[str, Any]:
    """Audit full lineage, pilot/noise digests, page bytes, FULL states, and label conflicts (Section 2.1.4)."""
    seen_root_ids: set[str] = set()
    master_owners: dict[str, str] = {}
    pilot_owners: dict[str, str] = {}
    noise_owners: dict[str, str] = {}
    page_owners: dict[str, str] = {}
    full_input_truths: dict[tuple[str, str], str] = {}
    power_input_truths: dict[tuple[str, str], set[str]] = defaultdict(set)
    null_input_truths: dict[tuple[str, str], set[str]] = defaultdict(set)
    pure_query_full_states: dict[str, set[str]] = defaultdict(set)
    collisions: list[dict[str, Any]] = []
    intentional_same_root_page_reuses = 0
    total_roots = 0
    total_pages = 0
    total_queries = 0

    for split_name, panels_dict in split_bundles.items():
        for panel_name, roots in panels_dict.items():
            for r in roots:
                total_roots += 1
                prov = r.provenance
                rid = r.root_id
                if rid in seen_root_ids:
                    collisions.append({"kind": "duplicate_root_id", "root_id": rid})
                seen_root_ids.add(rid)
                for reg, key_name, val in (
                    (master_owners, "master_digest", prov["master_digest"]),
                    (pilot_owners, "pilot_sha256", prov["pilot_sha256"]),
                    (noise_owners, "noise_sha256", prov["noise_sha256"]),
                ):
                    if val in reg:
                        collisions.append({"kind": key_name, "a": reg[val], "b": rid, "digest": val})
                    reg[val] = rid

                # Collect (page_tag, page, queries) including secondary train/SEL queries (F-12)
                if isinstance(r, S20AtomicRoot):
                    pq_list: list[tuple[str, np.ndarray, Sequence[S20QuerySpec]]] = [
                        ("a", r.page_a, (r.query_a,)),
                        ("b", r.page_b, (r.query_b,)),
                    ]
                elif isinstance(r, S20DirectionRoot):
                    pq_list = [
                        ("pos_k1", r.pages_by_tag["pos_k1"], (r.query_pos,)),
                        ("neg_k3", r.pages_by_tag["neg_k3"], (r.query_neg,)),
                    ]
                elif isinstance(r, S20B1Root):
                    pq_list = [(pt, r.pages_by_tag[pt], r.queries_by_page[pt]) for pt in r.queries_by_page]
                    for _ex_k, ex_q in r.train_extra_queries.items():
                        pq_list.append((ex_q.page_tag, r.pages_by_tag[ex_q.page_tag], (ex_q,)))
                elif isinstance(r, S20B2Root):
                    pq_list = [(pt, r.pages_by_tag[pt], r.queries_by_page[pt]) for pt in r.queries_by_page]
                    for cfq in r.cf_queries:
                        pg = r.pages_by_tag["CLEAN"] if cfq.page_tag == "CLEAN" else r.cf_pages_by_tag[cfq.page_tag]
                        pq_list.append((cfq.page_tag, pg, (cfq,)))
                elif isinstance(r, S20SelEngRoot):
                    pq_list = [(pt, r.pages_by_tag[pt], r.queries_by_page[pt]) for pt in r.queries_by_page]
                    for pt, ax_q in r.sel_p1_axis_queries.items():
                        pq_list.append((pt, r.pages_by_tag[pt], (ax_q,)))
                    for pt, ax_q in r.sel_p2_axis_queries.items():
                        pq_list.append((pt, r.pages_by_tag[pt], (ax_q,)))
                else:
                    pq_list = [(pt, r.pages_by_tag[pt], r.queries_by_page[pt]) for pt in r.queries_by_page]

                seen_page_hashes_in_root: set[str] = set()
                st_cache_in_root: dict[str, tuple[QuantizedOperatorState, QuantizedOperatorState, QuantizedOperatorState]] = {}
                for _pt, pg, qs in pq_list:
                    ph = page_sha256(pg)
                    if ph in seen_page_hashes_in_root:
                        intentional_same_root_page_reuses += 1
                    else:
                        seen_page_hashes_in_root.add(ph)
                        total_pages += 1
                    if ph in page_owners and page_owners[ph] != rid:
                        collisions.append({"kind": "cross_root_page_bytes", "a": page_owners[ph], "b": rid, "digest": ph})
                    page_owners[ph] = rid

                    cached_st = st_cache_in_root.get(ph)
                    if cached_st is None:
                        st_full = extract_s20_operator_state(pg, mode="full")
                        st_pow = extract_s20_operator_state(pg, mode="power_68")
                        st_null = extract_s20_operator_state(pg, mode="null_68")
                        st_cache_in_root[ph] = (st_full, st_pow, st_null)
                    else:
                        st_full, st_pow, st_null = cached_st

                    for q in qs:
                        total_queries += 1
                        inp_key = (st_full.state_sha256, q.user_suffix)
                        if inp_key in full_input_truths and full_input_truths[inp_key] != q.truth_output:
                            collisions.append(
                                {
                                    "kind": "conflicting_truth_same_full_input",
                                    "root_id": rid,
                                    "query_id": q.query_id,
                                    "prev": full_input_truths[inp_key],
                                    "cur": q.truth_output,
                                }
                            )
                        full_input_truths[inp_key] = q.truth_output
                        power_input_truths[(st_pow.state_sha256, q.user_suffix)].add(q.truth_output)
                        null_input_truths[(st_null.state_sha256, q.user_suffix)].add(q.truth_output)
                        pure_query_full_states[q.user_suffix].add(st_full.state_sha256)

    if collisions:
        raise IsolationAuditError(f"Isolation audit failed with {len(collisions)} collisions: {collisions[:3]}")
    pow_conflicts = sum(1 for truths in power_input_truths.values() if len(truths) > 1)
    null_conflicts = sum(1 for truths in null_input_truths.values() if len(truths) > 1)
    pure_q_groups = sum(1 for states in pure_query_full_states.values() if len(states) > 1)
    return {
        "total_roots": total_roots,
        "total_unique_pages": total_pages,
        "total_queries": total_queries,
        "intentional_same_root_page_reuses": intentional_same_root_page_reuses,
        "intentional_power_68_conflict_groups": pow_conflicts,
        "intentional_null_68_conflict_groups": null_conflicts,
        "identical_pure_query_groups": pure_q_groups,
        "unconditional_resamples": 0,
        "collisions": [],
        "passed": True,
    }


def audit_s20_exhaustive_comp_and_orbit(fixture_b2_root: S20B2Root) -> dict[str, Any]:
    """Section 4.1 exhaustive `4^4 * 2^2 * 24 = 24,576` comp/permutation/option/intervention + C4 orbit audit."""
    # 1. Exact 4^4 * 2^2 * 24 enumeration over (phases, d1, d2, pi)
    total_configs = 0
    joint_16 = Counter()
    edge_c1_buckets: dict[tuple[int, int], Counter[tuple[int, int, int]]] = {p: Counter() for p in PAIR_INDICES}
    edge_c2_buckets: dict[tuple[int, int], Counter[tuple[int, int, int]]] = {p: Counter() for p in PAIR_INDICES}
    c2_parity_ok = True

    for ph in itertools.product(range(4), repeat=4):
        for d1 in (0, 1):
            for d2 in (0, 1):
                for pi in ALL_S4_PERMS:
                    total_configs += 1
                    a1 = (ph[pi[1]] - ph[pi[0]]) % 4
                    b1 = (ph[pi[3]] - ph[pi[2]]) % 4
                    r1 = (a1 + b1 + d1) % 4
                    a2 = (ph[pi[2]] - ph[pi[0]]) % 4
                    b2 = (ph[pi[2]] - ph[pi[3]]) % 4
                    r2 = (a2 + b2 + d2) % 4
                    joint_16[(r1, r2)] += 1
                    k03 = (ph[pi[3]] - ph[pi[0]]) % 4
                    if (r2 % 2) != ((k03 + d2) % 2):
                        c2_parity_ok = False
                    # Record edge value in pi-coordinates for single-edge ceiling audit
                    for u_i, v_i in PAIR_INDICES:
                        k_uv = (ph[pi[v_i]] - ph[pi[u_i]]) % 4
                        edge_c1_buckets[(u_i, v_i)][(k_uv, d1, r1)] += 1
                        edge_c2_buckets[(u_i, v_i)][(k_uv, d2, r2)] += 1

    assert total_configs == 4**4 * 2**2 * 24

    def _bucket_ceiling(counter: Counter[tuple[int, int, int]]) -> float:
        by_key: dict[tuple[int, int], Counter[int]] = defaultdict(Counter)
        tot = 0
        for (k_uv, d, y), cnt in counter.items():
            by_key[(k_uv, d)][y] += cnt
            tot += cnt
        return sum(max(c.values()) for c in by_key.values()) / float(tot)

    c1_edge_ceilings = {f"pi{u}->pi{v}": _bucket_ceiling(cnt) for (u, v), cnt in edge_c1_buckets.items()}
    c2_edge_ceilings = {f"pi{u}->pi{v}": _bucket_ceiling(cnt) for (u, v), cnt in edge_c2_buckets.items()}

    # 2. All 24 option permutations x 2 comp questions + T1/T2/comp/shared interventions on representative states
    opt_perms_24 = list(itertools.permutations(("0", "1", "2", "3")))
    opt_bijection_ok = True
    for vals in opt_perms_24:
        om = tuple(zip(("A", "B", "C", "D"), vals))
        v2l = {v: l for l, v in om}
        l2v = {l: v for l, v in om}
        for r in range(4):
            if l2v[v2l[str(r)]] != str(r):
                opt_bijection_ok = False

    # 3. Fixed-noise-and-layout entire 4^4 C4 phase orbit byte-bucket ceiling on `fixture_b2_root`
    # Strip fixture_b2_root back to base phase 0 by inverse C4 rotating each slot
    pg_base0 = fixture_b2_root.pages_by_tag["CLEAN"]
    for s_i in range(4):
        pg_base0 = rotate_page_slot_c64(pg_base0, fixture_b2_root.starts[s_i], (-fixture_b2_root.phases_z4[s_i]) % 4)
    pi = fixture_b2_root.pi
    d1, d2 = fixture_b2_root.deltas
    slot_row_c1_buckets: list[dict[bytes, Counter[int]]] = [defaultdict(Counter) for _ in range(4)]
    pair_row_c1_buckets: list[dict[bytes, Counter[int]]] = [defaultdict(Counter) for _ in range(6)]
    pair_row_c2_buckets: list[dict[bytes, Counter[int]]] = [defaultdict(Counter) for _ in range(6)]
    slot_row_phase_invariant = True
    ref_slot_rows: tuple[tuple[int, int, int, int], ...] | None = None

    for ph in itertools.product(range(4), repeat=4):
        pg = pg_base0
        for s_i in range(4):
            if ph[s_i] != 0:
                pg = rotate_page_slot_c64(pg, fixture_b2_root.starts[s_i], ph[s_i])
        st = extract_s20_operator_state(pg, mode="full")
        if ref_slot_rows is None:
            ref_slot_rows = st.slot_rows
        elif st.slot_rows != ref_slot_rows:
            slot_row_phase_invariant = False
        r1 = ((ph[pi[1]] - ph[pi[0]]) + (ph[pi[3]] - ph[pi[2]]) + d1) % 4
        r2 = ((ph[pi[2]] - ph[pi[0]]) + (ph[pi[2]] - ph[pi[3]]) + d2) % 4
        for s_i in range(4):
            slot_row_c1_buckets[s_i][repr(st.slot_rows[s_i]).encode("ascii")][r1] += 1
        for p_i in range(6):
            key = repr(st.pair_rows[p_i]).encode("ascii")
            pair_row_c1_buckets[p_i][key][r1] += 1
            pair_row_c2_buckets[p_i][key][r2] += 1

    def _row_ceil(bdict: dict[bytes, Counter[int]]) -> float:
        return sum(max(c.values()) for c in bdict.values()) / 256.0

    orbit_slot_max_c1 = max(_row_ceil(b) for b in slot_row_c1_buckets)
    orbit_pair_c1_ceils = [_row_ceil(b) for b in pair_row_c1_buckets]
    orbit_pair_c2_ceils = [_row_ceil(b) for b in pair_row_c2_buckets]

    # Identify physical pair index corresponding to (pi0, pi3)
    e03_phys = (min(pi[0], pi[3]), max(pi[0], pi[3]))
    e03_pidx = PAIR_INDICES.index(e03_phys)

    passed = (
        total_configs == 24576
        and set(joint_16.values()) == {24576 // 16}
        and c2_parity_ok
        and all(abs(v - 0.25) < 1e-12 for v in c1_edge_ceilings.values())
        and abs(c2_edge_ceilings["pi0->pi3"] - 0.5) < 1e-12
        and all(abs(v - 0.25) < 1e-12 for k, v in c2_edge_ceilings.items() if k != "pi0->pi3")
        and opt_bijection_ok
        and slot_row_phase_invariant
        and orbit_slot_max_c1 <= 0.25 + 1e-12
        and all(v <= 0.25 + 1e-12 for v in orbit_pair_c1_ceils)
        and orbit_pair_c2_ceils[e03_pidx] <= 0.50 + 1e-12
        and all(v <= 0.25 + 1e-12 for i, v in enumerate(orbit_pair_c2_ceils) if i != e03_pidx)
    )
    if not passed:
        raise OracleAuditError("Section 4.1 exhaustive algebraic/orbit audit failed")

    return {
        "total_enumerated_configs": total_configs,
        "joint_16_cell_count": 24576 // 16,
        "c2_parity_identity_all_configs": c2_parity_ok,
        "c1_single_edge_ceilings": c1_edge_ceilings,
        "c2_single_edge_ceilings": c2_edge_ceilings,
        "option_24_bijection_ok": opt_bijection_ok,
        "orbit_slot_rows_phase_invariant": slot_row_phase_invariant,
        "orbit_slot_max_c1_ceiling": orbit_slot_max_c1,
        "orbit_pair_c1_ceilings": orbit_pair_c1_ceils,
        "orbit_pair_c2_ceilings": orbit_pair_c2_ceils,
        "orbit_e03_pair_index": e03_pidx,
        "passed": True,
    }


def evaluate_fit_only_lookup_baselines(
    fit_b2_roots: Sequence[S20B2Root],
    eval_b2_roots: Sequence[S20B2Root],
) -> dict[str, Any]:
    """Section 4.1 fit-only lookup baselines (NEVER fit on eval/sealed; unseen -> fit marginal mode, min tie).

    Reports per-question (`comp1`, `comp2`) AND joint strict (`comp1 & comp2`) hit rates.
    """
    fit_states = [extract_s20_operator_state(r.pages_by_tag["CLEAN"], mode="full") for r in fit_b2_roots]
    eval_states = [extract_s20_operator_state(r.pages_by_tag["CLEAN"], mode="full") for r in eval_b2_roots]

    def _fit_and_predict(key_fn: Any, comp_idx: int) -> tuple[dict[str, Any], list[bool]]:
        table: dict[Any, Counter[int]] = defaultdict(Counter)
        marginal: Counter[int] = Counter()
        for r, st in zip(fit_b2_roots, fit_states):
            q = r.queries_by_page["CLEAN"][1 + comp_idx]
            y = int(q.truth_fields["r"])
            k = key_fn(r, st, q)
            table[k][y] += 1
            marginal[y] += 1

        def _mode(cnt: Counter[int]) -> int:
            best_c = max(cnt.values())
            return min(val for val, c in cnt.items() if c == best_c)

        fallback = _mode(marginal) if marginal else 0
        frozen_map = {k: _mode(c) for k, c in table.items()}

        hits_vec: list[bool] = []
        for r, st in zip(eval_b2_roots, eval_states):
            q = r.queries_by_page["CLEAN"][1 + comp_idx]
            y = int(q.truth_fields["r"])
            pred = frozen_map.get(key_fn(r, st, q), fallback)
            hits_vec.append(pred == y)
        hits = sum(1 for h in hits_vec if h)
        n = max(1, len(eval_b2_roots))
        return {"hits": hits, "n": len(eval_b2_roots), "acc": hits / float(n)}, hits_vec

    def _eval_pair_with_joint(key_fn: Any) -> dict[str, Any]:
        c1, v1 = _fit_and_predict(key_fn, 0)
        c2, v2 = _fit_and_predict(key_fn, 1)
        joint_hits = sum(1 for a, b in zip(v1, v2) if a and b)
        n = max(1, len(eval_b2_roots))
        return {
            "comp1": c1,
            "comp2": c2,
            "joint_strict": {"hits": joint_hits, "n": len(eval_b2_roots), "acc": joint_hits / float(n)},
        }

    results: dict[str, Any] = {"single_row_10": {}, "text_plus_layout": {}, "power_only": {}, "other_comp_residual": {}}
    for row_idx in range(10):
        def _mk_row_fn(ri: int) -> Any:
            def _fn(r: S20B2Root, st: QuantizedOperatorState, q: S20QuerySpec) -> Any:
                del r
                row_val = st.slot_rows[ri] if ri < 4 else st.pair_rows[ri - 4]
                return (row_val, int(q.expr_spec["delta"]))
            return _fn

        results["single_row_10"][f"row_{row_idx}"] = _eval_pair_with_joint(_mk_row_fn(row_idx))

    results["text_plus_layout"] = _eval_pair_with_joint(lambda r, st, q: (r.starts, q.expr, q.opts_line))
    results["power_only"] = _eval_pair_with_joint(lambda r, st, q: (st.slot_rows, int(q.expr_spec["delta"])))
    # Privileged scorer diagnostic: predicting comp2 from comp1 truth (and vice versa)
    c1_from_c2, _ = _fit_and_predict(
        lambda r, st, q: (int(r.queries_by_page["CLEAN"][2].truth_fields["r"]), int(q.expr_spec["delta"])), 0
    )
    c2_from_c1, _ = _fit_and_predict(
        lambda r, st, q: (int(r.queries_by_page["CLEAN"][1].truth_fields["r"]), int(q.expr_spec["delta"])), 1
    )
    results["other_comp_residual"] = {
        "comp1_from_comp2": c1_from_c2,
        "comp2_from_comp1": c2_from_c1,
    }
    return results


__all__ = [
    "ABST_CROSS_PHASE_PAIRS",
    "ADC_MAX_INT16",
    "ADC_SCALE",
    "ALL_S4_PERMS",
    "AT_CLASSES",
    "AdcOverflowError",
    "BURST_BLOCKS",
    "BURST_LEN",
    "BlockedFeatureMappingError",
    "DEFAULT_ENERGY_THRESHOLD",
    "DEFAULT_SNR_DB",
    "FORBIDDEN_SEALED_SUBARRAY_SUMS",
    "HALF_BURST_LEN",
    "IsolationAuditError",
    "MAX_SLOTS",
    "MAX_SPAN_BLOCKS",
    "MIN_GUARD_BLOCKS",
    "NONBLIND_STEP_POOL",
    "OracleAuditError",
    "PAGE_BLOCKS",
    "PAGE_SAMPLES",
    "PAIR_INDICES",
    "PUBLIC_ALIAS_FAMILIES",
    "QuantizedOperatorState",
    "S20AbstRoot",
    "S20AtomicRoot",
    "S20B1Root",
    "S20B2Root",
    "S20DirectionRoot",
    "S20Mode",
    "S20QuerySpec",
    "S20SelEngRoot",
    "S20TaskType",
    "S20_SIGNAL_CLOSE",
    "S20_SYSTEM_PROMPT",
    "S20_USER_PREFIX",
    "SAMPLES_PER_BLOCK",
    "SEALED_ALIAS_FAMILIES",
    "SEALED_STEP_POOL",
    "SEL_ENG_AMP",
    "SEL_ENG_SNR_DB",
    "SealedKeyError",
    "adc_quantize_complex_fp64",
    "audit_domain_isolation_registry",
    "audit_s20_exhaustive_comp_and_orbit",
    "audit_spacing_supports",
    "build_s20_ab_panel",
    "build_s20_at_panel",
    "build_s20_b1_panel",
    "build_s20_b2_panel",
    "build_s20_dir_panel",
    "build_s20_sealed_escrow_bundle",
    "build_s20_sel_eng_panel",
    "canon_zero_f32",
    "canonical_pointwise_power_f32",
    "canonical_pointwise_power_f64",
    "canonicalize_complex64",
    "canonicalize_state_and_aliases",
    "complex64_to_int16_iq",
    "compute_key_commitment",
    "derive_s20_digest",
    "derive_s20_rng",
    "derive_s20_seed128",
    "encode_s20_state_to_307d_rows",
    "enumerate_spacing_candidates",
    "evaluate_fit_only_lookup_baselines",
    "extract_24d_from_307d",
    "extract_s20_operator_state",
    "format_alias_map",
    "format_options_line",
    "format_s20_user_suffix",
    "int16_iq_to_complex64",
    "is_sealed_split",
    "make_seed_tag",
    "mask_slot_and_incident_pairs",
    "normalized_coherence_fp64",
    "oracle_o1_raw_solve",
    "oracle_o2_state_solve",
    "page_sha256",
    "pairwise_distances",
    "permute_operator_state",
    "rebuild_query_with_canonical_aliases",
    "reconstruct_307d_from_24d",
    "render_s20_struct_table",
    "rot_q4_c64",
    "rot_q4_int16",
    "rotate_page_slot_c64",
    "sample_slot_starts",
    "verify_c4_power_equal",
    "verify_dual_oracles_for_query",
    "verify_lossless_24_to_307",
]
