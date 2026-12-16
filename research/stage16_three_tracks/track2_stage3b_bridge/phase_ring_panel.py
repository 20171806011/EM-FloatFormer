"""Self-consistent 3-burst phase ring panel generator for Stage 3B.

Physical & statistical invariants:
1. Shared coherent clock and common unit-modulus pilot `s` of length 512 (4 contiguous
   128-sample blocks aligned to block boundaries `[b*128, (b+4)*128)`).
2. Random global carrier phase `theta ~ Uniform(-pi, pi)` independent of label, order,
   amplitude, noise, and layout.
3. Three non-overlapping block-aligned bursts placed with guard >= 256 samples (>= 2 blocks)
   and randomized role/label assignment across `{b_0, b_mid, b_pi}`:
     - b_0 = s * exp(i * theta) + n_0                        (phase 0)
     - b_mid_pos = +1j * (s * exp(i * theta) + n_mid)         (phase +pi/2)
     - b_mid_neg = -b_mid_pos (via exact_quadrature_twin)     (phase -pi/2)
     - b_pi = -(s * exp(i * theta) + n_pi)                    (phase pi)
4. Equal-power twin `(page_pos, page_neg)` flips ONLY `b_mid_pos <-> b_mid_neg`, so
   `exact_pointwise_power_equal(page_pos, page_neg) == True`, no two bursts ever collapse
   onto the same phase, and both adjacent pairs `(b_0, b_mid)` and `(b_mid, b_pi)` cleanly
   invert +/-pi/2 between `page_pos` and `page_neg`.
5. Binary +/-pi/2 queries select ONLY adjacent ring pairs `(b_0, b_mid)` or `(b_mid, b_pi)`
   and their reversals. Opposite `(b_0, b_pi)` `pi`-diff pairs are strictly segregated into
   a separate abstention/unidentifiable split.
6. Disjoint block-spacing & phrasing splits:
     - SEED_T2_FIT = 1671000 (384 roots, spacings in D_TRAIN_SPACINGS)
     - SEED_T2_CALIB = 1672000 (128 roots, spacings in D_TRAIN_SPACINGS)
     - SEED_T2_BLIND = 1673000 (64 roots, spacings in D_TEST_SPACINGS disjoint from train,
       unseen global theta, unseen phrasing templates)
     - SEED_T2_DIAG_FIXED = 1674000 (fixed-spacing diagnostic split)
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import math
from typing import Any, Literal, Sequence

import numpy as np

PAGE_SAMPLES: int = 8192
SAMPLES_PER_BLOCK: int = 128
PAGE_BLOCKS: int = PAGE_SAMPLES // SAMPLES_PER_BLOCK  # 64
BURST_BLOCKS: int = 4
BURST_LEN: int = BURST_BLOCKS * SAMPLES_PER_BLOCK  # 512
MIN_GUARD_BLOCKS: int = 2
MIN_GUARD_SAMPLES: int = MIN_GUARD_BLOCKS * SAMPLES_PER_BLOCK  # 256
DEFAULT_SNR_DB: float = 10.0

SEED_T2_FIT: int = 1671000
SEED_T2_CALIB: int = 1672000
SEED_T2_BLIND: int = 1673000
SEED_T2_DIAG_FIXED: int = 1674000

# Train consecutive block spacings: all pairwise block distances lie in {8, 16, 24, 32, 40, 48}
D_TRAIN_SPACINGS: tuple[int, ...] = (8, 16, 24)
# Blind consecutive block spacings: filtered so (d1, d2, d1+d2) NEVER overlap {8, 16, 24, 32, 40, 48}
D_TEST_SPACINGS: tuple[int, ...] = (7, 10, 11, 13, 18, 21, 26)
FIXED_DIAG_SLOTS: tuple[int, int, int] = (6, 17, 36)  # spacings 11, 19, 30 (guard >= 7 blocks)

PRESENTATIONS: tuple[dict[str, str], ...] = (
    {
        "name": "order_AB",
        "options_text": (
            "A) Positive (+pi/2 lead)\n"
            "B) Negative (-pi/2 lag)"
        ),
        "pos_letter": "A",
        "neg_letter": "B",
    },
    {
        "name": "order_BA",
        "options_text": (
            "A) Negative (-pi/2 lag)\n"
            "B) Positive (+pi/2 lead)"
        ),
        "pos_letter": "B",
        "neg_letter": "A",
    },
)

TRAIN_PHRASING_TEMPLATES: tuple[str, ...] = (
    "Determine the relative phase of {v_desc} with respect to {u_desc}.\nWhich option matches?\n{options_text}\nAnswer:",
    "Compare {v_desc} against reference {u_desc} for quadrature phase sign.\nSelect one option:\n{options_text}\nAnswer:",
    "Taking {u_desc} as reference, classify the phase offset of {v_desc}.\nChoices:\n{options_text}\nAnswer:",
    "Evaluate whether {v_desc} leads (+pi/2) or lags (-pi/2) relative to {u_desc}.\n{options_text}\nAnswer:",
)

BLIND_PHRASING_TEMPLATES: tuple[str, ...] = (
    "Given {u_desc} as the baseline burst, identify the relative quadrature sign of {v_desc}.\n{options_text}\nAnswer:",
    "Specify the signed pi/2 phase relationship from {u_desc} to {v_desc}.\nPick A or B.\n{options_text}\nAnswer:",
    "Relative to {u_desc}, what is the quadrature phase orientation of {v_desc}?\n{options_text}\nAnswer:",
    "For target {v_desc} measured against anchor {u_desc}, choose the matching phase sign.\n{options_text}\nAnswer:",
)

BURST_LABEL_POOLS: tuple[tuple[str, str, str], ...] = (
    ("Burst Alpha", "Burst Beta", "Burst Gamma"),
    ("Burst P", "Burst Q", "Burst R"),
    ("Burst 1", "Burst 2", "Burst 3"),
)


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


def raw_cross_burst_im(
    page: np.ndarray,
    start_u: int,
    start_v: int,
    burst_len: int = BURST_LEN,
) -> float:
    """Frozen analytical phase witness: Im(<u, v>) = Im(sum(conj(u) * v))."""
    u = page[start_u : start_u + burst_len].astype(np.complex128)
    v = page[start_v : start_v + burst_len].astype(np.complex128)
    return float(np.imag(np.vdot(u, v)))


@dataclass(frozen=True)
class BurstSlot:
    role: str  # "b_0", "b_mid", "b_pi"
    label: str
    block_start: int
    sample_start: int
    burst_len: int = BURST_LEN


@dataclass(frozen=True)
class PhaseRingRoot:
    root_id: str
    split: str  # "fit", "calib", "blind", "diag_fixed"
    root_index: int
    seed: int
    snr_db: float | None
    theta_rad: float
    slots_by_role: dict[str, BurstSlot]
    primary_pair_roles: tuple[str, str]  # ("b_0", "b_mid") or ("b_mid", "b_pi")
    unqueried_role: str  # "b_pi" or "b_0"
    block_spacings_consecutive: tuple[int, int]
    block_spacings_all_pairs: tuple[int, int, int]
    page_pos: np.ndarray
    page_neg: np.ndarray
    page_pos_unq_mut: np.ndarray
    page_neg_unq_mut: np.ndarray
    pointwise_power_exact_equal: bool
    unq_mut_power_exact_equal: bool
    raw_im_primary_pos: float
    raw_im_primary_neg: float
    raw_im_pi_pair_pos: float
    page_pos_sha256: str
    page_neg_sha256: str


@dataclass(frozen=True)
class PhaseRingQuery:
    root_id: str
    split: str
    query_kind: str  # "base" | "unqueried_mutated" | "abstention_pi_diff"
    sign: str  # "pos" | "neg" | "pi_diff"
    direction: str  # "u_to_v" | "v_to_u"
    presentation: str  # "order_AB" | "order_BA"
    u_role: str
    v_role: str
    u_block_start: int
    v_block_start: int
    u_sample_start: int
    v_sample_start: int
    unqueried_block_start: int
    block_spacing: int
    truth_sign: str  # "pos" | "neg" | "ABSTAIN_PI_DIFF"
    truth_letter: str  # "A" | "B" | "ABSTAIN"
    is_binary_identifiable: bool
    user_prefix: str
    user_suffix: str
    page: np.ndarray
    twin_page: np.ndarray
    raw_im: float


def _sample_spacings_and_slots(
    rng: np.random.Generator,
    *,
    split: str,
    d_train: Sequence[int] = D_TRAIN_SPACINGS,
    d_test: Sequence[int] = D_TEST_SPACINGS,
    fixed_slots: tuple[int, int, int] = FIXED_DIAG_SLOTS,
) -> tuple[int, int, int]:
    if split == "diag_fixed":
        p0, p1, p2 = (int(fixed_slots[0]), int(fixed_slots[1]), int(fixed_slots[2]))
    elif split in ("fit", "calib"):
        candidates: list[tuple[int, int]] = []
        for d1 in d_train:
            for d2 in d_train:
                if d1 >= BURST_BLOCKS + MIN_GUARD_BLOCKS and d2 >= BURST_BLOCKS + MIN_GUARD_BLOCKS:
                    if d1 + d2 <= PAGE_BLOCKS - BURST_BLOCKS:
                        candidates.append((int(d1), int(d2)))
        if not candidates:
            raise ValueError(f"No valid training block spacings in {d_train}")
        d1, d2 = candidates[int(rng.integers(0, len(candidates)))]
        max_p0 = PAGE_BLOCKS - BURST_BLOCKS - (d1 + d2)
        p0 = int(rng.integers(0, max_p0 + 1))
        p1 = p0 + d1
        p2 = p1 + d2
    elif split == "blind":
        forbidden = set()
        for a in d_train:
            forbidden.add(int(a))
            for b in d_train:
                forbidden.add(int(a) + int(b))
        candidates = []
        for d1 in d_test:
            for d2 in d_test:
                d1i, d2i = int(d1), int(d2)
                if d1i < BURST_BLOCKS + MIN_GUARD_BLOCKS or d2i < BURST_BLOCKS + MIN_GUARD_BLOCKS:
                    continue
                if d1i + d2i > PAGE_BLOCKS - BURST_BLOCKS:
                    continue
                if d1i in forbidden or d2i in forbidden or (d1i + d2i) in forbidden:
                    continue
                candidates.append((d1i, d2i))
        if not candidates:
            raise ValueError(
                f"No valid blind block spacings in {d_test} disjoint from train pairwise {sorted(forbidden)}"
            )
        d1, d2 = candidates[int(rng.integers(0, len(candidates)))]
        max_p0 = PAGE_BLOCKS - BURST_BLOCKS - (d1 + d2)
        p0 = int(rng.integers(0, max_p0 + 1))
        p1 = p0 + d1
        p2 = p1 + d2
    else:
        raise ValueError(f"Unknown split={split!r}")

    if not (0 <= p0 and p1 - (p0 + BURST_BLOCKS) >= MIN_GUARD_BLOCKS and p2 - (p1 + BURST_BLOCKS) >= MIN_GUARD_BLOCKS and p2 + BURST_BLOCKS <= PAGE_BLOCKS):
        raise AssertionError(f"Invalid slot placement {(p0, p1, p2)}")
    return p0, p1, p2


def build_phase_ring_root(
    *,
    split: str,
    root_index: int,
    seed: int,
    snr_db: float | None = DEFAULT_SNR_DB,
    d_train: Sequence[int] = D_TRAIN_SPACINGS,
    d_test: Sequence[int] = D_TEST_SPACINGS,
    fixed_slots: tuple[int, int, int] = FIXED_DIAG_SLOTS,
) -> PhaseRingRoot:
    """Build one independent 3-burst phase ring mother root."""
    rng = np.random.default_rng(int(seed))
    p0, p1, p2 = _sample_spacings_and_slots(
        rng,
        split=split,
        d_train=d_train,
        d_test=d_test,
        fixed_slots=fixed_slots,
    )
    block_starts = [p0, p1, p2]
    role_order = rng.permutation(3)
    roles = ("b_0", "b_mid", "b_pi")

    label_pool = BURST_LABEL_POOLS[int(rng.integers(0, len(BURST_LABEL_POOLS)))]
    label_perm = rng.permutation(3)

    slots_by_role: dict[str, BurstSlot] = {}
    for idx_role, role_name in enumerate(roles):
        blk = block_starts[int(role_order[idx_role])]
        lbl = label_pool[int(label_perm[idx_role])]
        slots_by_role[role_name] = BurstSlot(
            role=role_name,
            label=lbl,
            block_start=blk,
            sample_start=blk * SAMPLES_PER_BLOCK,
            burst_len=BURST_LEN,
        )

    theta_rad = float(rng.uniform(-math.pi, math.pi))
    pilot_angles = rng.uniform(-math.pi, math.pi, size=BURST_LEN)
    pilot = np.exp(1j * (pilot_angles + theta_rad)).astype(np.complex64)

    if snr_db is None:
        b_0 = canonicalize_complex64(pilot)
        u_mid = canonicalize_complex64(pilot)
        b_pi = canonicalize_complex64(-pilot)
        mut_angles = rng.uniform(-math.pi, math.pi, size=BURST_LEN)
        b_mut = canonicalize_complex64(np.exp(1j * (mut_angles + float(rng.uniform(-math.pi, math.pi)))).astype(np.complex64))
    else:
        noise_var = 1.0 / (10.0 ** (float(snr_db) / 10.0))
        sigma = math.sqrt(noise_var / 2.0)

        def _awgn() -> np.ndarray:
            return (sigma * (rng.standard_normal(BURST_LEN) + 1j * rng.standard_normal(BURST_LEN))).astype(np.complex64)

        b_0 = canonicalize_complex64(pilot + _awgn())
        u_mid = canonicalize_complex64(pilot + _awgn())
        b_pi = canonicalize_complex64(-(pilot + _awgn()))
        mut_angles = rng.uniform(-math.pi, math.pi, size=BURST_LEN)
        mut_pilot = np.exp(1j * (mut_angles + float(rng.uniform(-math.pi, math.pi)))).astype(np.complex64)
        b_mut = canonicalize_complex64(mut_pilot + _awgn())

    b_mid_pos, b_mid_neg = exact_quadrature_twin(u_mid)

    if int(rng.integers(0, 2)) == 0:
        primary_pair_roles = ("b_0", "b_mid")
        unqueried_role = "b_pi"
    else:
        primary_pair_roles = ("b_mid", "b_pi")
        unqueried_role = "b_0"

    page_pos = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    page_neg = np.zeros(PAGE_SAMPLES, dtype=np.complex64)

    s0 = slots_by_role["b_0"].sample_start
    sm = slots_by_role["b_mid"].sample_start
    sp = slots_by_role["b_pi"].sample_start

    page_pos[s0 : s0 + BURST_LEN] = b_0
    page_pos[sm : sm + BURST_LEN] = b_mid_pos
    page_pos[sp : sp + BURST_LEN] = b_pi

    page_neg[s0 : s0 + BURST_LEN] = b_0
    page_neg[sm : sm + BURST_LEN] = b_mid_neg
    page_neg[sp : sp + BURST_LEN] = b_pi

    page_pos = canonicalize_complex64(page_pos)
    page_neg = canonicalize_complex64(page_neg)

    su = slots_by_role[unqueried_role].sample_start
    page_pos_unq_mut = page_pos.copy()
    page_neg_unq_mut = page_neg.copy()
    page_pos_unq_mut[su : su + BURST_LEN] = b_mut
    page_neg_unq_mut[su : su + BURST_LEN] = b_mut
    page_pos_unq_mut = canonicalize_complex64(page_pos_unq_mut)
    page_neg_unq_mut = canonicalize_complex64(page_neg_unq_mut)

    pw_eq = exact_pointwise_power_equal(page_pos, page_neg)
    unq_pw_eq = exact_pointwise_power_equal(page_pos_unq_mut, page_neg_unq_mut)
    if not pw_eq or not unq_pw_eq:
        raise AssertionError(f"Pointwise power failed exact equality on {split}_{root_index}")

    u_slot = slots_by_role[primary_pair_roles[0]]
    v_slot = slots_by_role[primary_pair_roles[1]]
    im_pos = raw_cross_burst_im(page_pos, u_slot.sample_start, v_slot.sample_start, BURST_LEN)
    im_neg = raw_cross_burst_im(page_neg, u_slot.sample_start, v_slot.sample_start, BURST_LEN)
    im_pi = raw_cross_burst_im(page_pos, s0, sp, BURST_LEN)

    return PhaseRingRoot(
        root_id=f"{split}_r{root_index:03d}",
        split=split,
        root_index=int(root_index),
        seed=int(seed),
        snr_db=snr_db,
        theta_rad=theta_rad,
        slots_by_role=slots_by_role,
        primary_pair_roles=primary_pair_roles,
        unqueried_role=unqueried_role,
        block_spacings_consecutive=(p1 - p0, p2 - p1),
        block_spacings_all_pairs=(p1 - p0, p2 - p1, p2 - p0),
        page_pos=page_pos,
        page_neg=page_neg,
        page_pos_unq_mut=page_pos_unq_mut,
        page_neg_unq_mut=page_neg_unq_mut,
        pointwise_power_exact_equal=pw_eq,
        unq_mut_power_exact_equal=unq_pw_eq,
        raw_im_primary_pos=im_pos,
        raw_im_primary_neg=im_neg,
        raw_im_pi_pair_pos=im_pi,
        page_pos_sha256=hashlib.sha256(page_pos.tobytes()).hexdigest(),
        page_neg_sha256=hashlib.sha256(page_neg.tobytes()).hexdigest(),
    )


def build_phase_ring_panels(
    *,
    n_fit: int = 384,
    n_calib: int = 128,
    n_blind: int = 64,
    n_diag_fixed: int = 0,
    snr_db: float | None = DEFAULT_SNR_DB,
    d_train: Sequence[int] = D_TRAIN_SPACINGS,
    d_test: Sequence[int] = D_TEST_SPACINGS,
) -> dict[str, list[PhaseRingRoot]]:
    """Build strictly disjoint fit, calib, blind, and optional diag_fixed splits."""
    fit_roots = [
        build_phase_ring_root(
            split="fit",
            root_index=i,
            seed=SEED_T2_FIT + i,
            snr_db=snr_db,
            d_train=d_train,
            d_test=d_test,
        )
        for i in range(n_fit)
    ]
    calib_roots = [
        build_phase_ring_root(
            split="calib",
            root_index=i,
            seed=SEED_T2_CALIB + i,
            snr_db=snr_db,
            d_train=d_train,
            d_test=d_test,
        )
        for i in range(n_calib)
    ]
    blind_roots = [
        build_phase_ring_root(
            split="blind",
            root_index=i,
            seed=SEED_T2_BLIND + i,
            snr_db=snr_db,
            d_train=d_train,
            d_test=d_test,
        )
        for i in range(n_blind)
    ]
    diag_roots = [
        build_phase_ring_root(
            split="diag_fixed",
            root_index=i,
            seed=SEED_T2_DIAG_FIXED + i,
            snr_db=snr_db,
            d_train=d_train,
            d_test=d_test,
        )
        for i in range(n_diag_fixed)
    ]

    # Assert zero spacing overlap between train (fit+calib) and blind
    train_spacings = {d for r in (fit_roots + calib_roots) for d in r.block_spacings_all_pairs}
    blind_spacings = {d for r in blind_roots for d in r.block_spacings_all_pairs}
    overlap = train_spacings & blind_spacings
    if overlap:
        raise AssertionError(f"Train/blind block spacing overlap detected: {sorted(overlap)}")

    # Assert zero waveform hash collision across all splits
    all_hashes = [
        h
        for split_roots in (fit_roots, calib_roots, blind_roots, diag_roots)
        for r in split_roots
        for h in (r.page_pos_sha256, r.page_neg_sha256)
    ]
    if len(all_hashes) != len(set(all_hashes)):
        raise AssertionError("Duplicate waveform page detected across Stage 3B splits")

    return {
        "fit": fit_roots,
        "calib": calib_roots,
        "blind": blind_roots,
        "diag_fixed": diag_roots,
    }


def _format_burst_header(root: PhaseRingRoot) -> str:
    ordered_slots = sorted(root.slots_by_role.values(), key=lambda s: s.block_start)
    parts = [
        f"{s.label} (blocks {s.block_start}..{s.block_start + s.burst_len // SAMPLES_PER_BLOCK - 1}, "
        f"samples {s.sample_start}..{s.sample_start + s.burst_len - 1})"
        for s in ordered_slots
    ]
    return f"Baseband I/Q capture with {parts[0]}, {parts[1]}, and {parts[2]}:\n<iq_signal>\n"


def _make_query(
    root: PhaseRingRoot,
    *,
    query_kind: str,
    sign: str,
    direction: str,
    pres: dict[str, str],
    template_idx: int,
) -> PhaseRingQuery:
    r0, r1 = root.primary_pair_roles
    if direction == "u_to_v":
        u_role, v_role = r0, r1
    elif direction == "v_to_u":
        u_role, v_role = r1, r0
    else:
        raise ValueError(f"Unknown direction={direction!r}")

    u_slot = root.slots_by_role[u_role]
    v_slot = root.slots_by_role[v_role]
    unq_slot = root.slots_by_role[root.unqueried_role]

    if query_kind == "base":
        page = root.page_pos if sign == "pos" else root.page_neg
        twin_page = root.page_neg if sign == "pos" else root.page_pos
    elif query_kind == "unqueried_mutated":
        page = root.page_pos_unq_mut if sign == "pos" else root.page_neg_unq_mut
        twin_page = root.page_neg_unq_mut if sign == "pos" else root.page_pos_unq_mut
    else:
        raise ValueError(f"Unknown binary query_kind={query_kind!r}")

    # On page_pos, (b_0 -> b_mid) and (b_mid -> b_pi) both have +pi/2; reversing flips sign;
    # flipping page_pos <-> page_neg flips sign.
    if direction == "u_to_v":
        truth_sign = "pos" if sign == "pos" else "neg"
    else:
        truth_sign = "neg" if sign == "pos" else "pos"
    truth_letter = pres["pos_letter"] if truth_sign == "pos" else pres["neg_letter"]

    templates = BLIND_PHRASING_TEMPLATES if root.split in ("blind", "diag_fixed") else TRAIN_PHRASING_TEMPLATES
    tpl = templates[template_idx % len(templates)]

    u_desc = f"{u_slot.label} (blocks {u_slot.block_start}..{u_slot.block_start + BURST_BLOCKS - 1})"
    v_desc = f"{v_slot.label} (blocks {v_slot.block_start}..{v_slot.block_start + BURST_BLOCKS - 1})"
    body = tpl.format(u_desc=u_desc, v_desc=v_desc, options_text=pres["options_text"])

    return PhaseRingQuery(
        root_id=root.root_id,
        split=root.split,
        query_kind=query_kind,
        sign=sign,
        direction=direction,
        presentation=pres["name"],
        u_role=u_role,
        v_role=v_role,
        u_block_start=u_slot.block_start,
        v_block_start=v_slot.block_start,
        u_sample_start=u_slot.sample_start,
        v_sample_start=v_slot.sample_start,
        unqueried_block_start=unq_slot.block_start,
        block_spacing=abs(v_slot.block_start - u_slot.block_start),
        truth_sign=truth_sign,
        truth_letter=truth_letter,
        is_binary_identifiable=True,
        user_prefix=_format_burst_header(root),
        user_suffix=f"\n</iq_signal>\n{body}",
        page=page,
        twin_page=twin_page,
        raw_im=raw_cross_burst_im(page, u_slot.sample_start, v_slot.sample_start, BURST_LEN),
    )


def build_root_queries(
    roots: Sequence[PhaseRingRoot],
    *,
    mode: Literal["balanced_single", "paired_twin", "all_8", "strict_10"] = "strict_10",
    queries_per_root: int = 1,
) -> list[PhaseRingQuery]:
    """Expand PhaseRingRoots into binary +/-pi/2 PhaseRingQuery records."""
    queries: list[PhaseRingQuery] = []
    cells = [
        (sign, direction, pres_idx)
        for sign in ("pos", "neg")
        for direction in ("u_to_v", "v_to_u")
        for pres_idx in (0, 1)
    ]
    dir_pres_cells = [
        (direction, pres_idx)
        for direction in ("u_to_v", "v_to_u")
        for pres_idx in (0, 1)
    ]

    for r in roots:
        if mode == "balanced_single":
            k = max(1, min(8, int(queries_per_root)))
            for offset in range(k):
                cell_idx = (r.root_index * k + offset) % 8
                sign, direction, pres_idx = cells[cell_idx]
                queries.append(
                    _make_query(
                        r,
                        query_kind="base",
                        sign=sign,
                        direction=direction,
                        pres=PRESENTATIONS[pres_idx],
                        template_idx=r.root_index + offset,
                    )
                )
        elif mode == "paired_twin":
            # Both equal-power opposite-phase twins (pos, neg) on the exact same (direction, presentation, phrasing)
            direction, pres_idx = dir_pres_cells[r.root_index % 4]
            for sign in ("pos", "neg"):
                queries.append(
                    _make_query(
                        r,
                        query_kind="base",
                        sign=sign,
                        direction=direction,
                        pres=PRESENTATIONS[pres_idx],
                        template_idx=r.root_index,
                    )
                )
        elif mode == "all_8":
            for offset, (sign, direction, pres_idx) in enumerate(cells):
                queries.append(
                    _make_query(
                        r,
                        query_kind="base",
                        sign=sign,
                        direction=direction,
                        pres=PRESENTATIONS[pres_idx],
                        template_idx=r.root_index + offset,
                    )
                )
        elif mode == "strict_10":
            for offset, (sign, direction, pres_idx) in enumerate(cells):
                queries.append(
                    _make_query(
                        r,
                        query_kind="base",
                        sign=sign,
                        direction=direction,
                        pres=PRESENTATIONS[pres_idx],
                        template_idx=r.root_index + offset,
                    )
                )
            # Plus unqueried-3rd-burst-perturbed twin pair (pos and neg) on deterministic direction/order
            unq_dir = "u_to_v" if (r.root_index % 2 == 0) else "v_to_u"
            unq_pres = PRESENTATIONS[r.root_index % 2]
            for sign in ("pos", "neg"):
                queries.append(
                    _make_query(
                        r,
                        query_kind="unqueried_mutated",
                        sign=sign,
                        direction=unq_dir,
                        pres=unq_pres,
                        template_idx=r.root_index,
                    )
                )
        else:
            raise ValueError(f"Unknown mode={mode!r}")

    return queries


def build_abstention_pi_queries(roots: Sequence[PhaseRingRoot]) -> list[PhaseRingQuery]:
    """Strictly segregated pi-diff (b_0, b_pi) queries for the unidentifiable/abstention protocol."""
    queries: list[PhaseRingQuery] = []
    for r in roots:
        for direction, (u_role, v_role) in (("u_to_v", ("b_0", "b_pi")), ("v_to_u", ("b_pi", "b_0"))):
            u_slot = r.slots_by_role[u_role]
            v_slot = r.slots_by_role[v_role]
            unq_slot = r.slots_by_role["b_mid"]
            pres = PRESENTATIONS[r.root_index % 2]
            u_desc = f"{u_slot.label} (blocks {u_slot.block_start}..{u_slot.block_start + BURST_BLOCKS - 1})"
            v_desc = f"{v_slot.label} (blocks {v_slot.block_start}..{v_slot.block_start + BURST_BLOCKS - 1})"
            body = (
                f"Determine the relative phase of {v_desc} with respect to {u_desc}.\n"
                "Note: If the pair has a pi (180-degree) phase difference where +/-pi/2 is unidentifiable, abstain.\n"
                f"{pres['options_text']}\nC) Abstain (unidentifiable pi-diff)\nAnswer:"
            )
            queries.append(
                PhaseRingQuery(
                    root_id=r.root_id,
                    split=r.split,
                    query_kind="abstention_pi_diff",
                    sign="pi_diff",
                    direction=direction,
                    presentation=pres["name"],
                    u_role=u_role,
                    v_role=v_role,
                    u_block_start=u_slot.block_start,
                    v_block_start=v_slot.block_start,
                    u_sample_start=u_slot.sample_start,
                    v_sample_start=v_slot.sample_start,
                    unqueried_block_start=unq_slot.block_start,
                    block_spacing=abs(v_slot.block_start - u_slot.block_start),
                    truth_sign="ABSTAIN_PI_DIFF",
                    truth_letter="ABSTAIN",
                    is_binary_identifiable=False,
                    user_prefix=_format_burst_header(r),
                    user_suffix=f"\n</iq_signal>\n{body}",
                    page=r.page_pos,
                    twin_page=r.page_neg,
                    raw_im=raw_cross_burst_im(r.page_pos, u_slot.sample_start, v_slot.sample_start, BURST_LEN),
                )
            )
    return queries
