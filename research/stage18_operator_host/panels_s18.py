"""Stage 18 Domain-Separated Synthetic Panels, B0 Table Renderer, Oracles, and Selective Engineering Suite.

Implements every data, causality, and zero-leak invariant from the locked Dot x Astra 6.3 persistent
Stage 18 contract:
- Domain prefix `EMFF_STAGE18_OPERATOR_HOST_V1` (100% disjoint from Stage 15/16/17).
- Disjoint exact pairwise block spacings and unseen surface aliases/phrasings between fit/calib/dev
  and blind/direction_blind.
- Exact quarter-turn C4 rotation (`_rot_q4`) applied to BOTH affected burst AND its matched noise so
  pointwise power |I+jQ|^2 is bit-identical across all twin/counterfactual pages (POWER_68 exact).
- B1 (6 queries/root across 3 pages), B_ABST (4 queries/root covering all 4 phases [0,+pi/2,pi,-pi/2]
  on the same pair with exact |I|>|R| rule and separate 0/pi reporting), B2 (5-page half-window pi-jump
  star + 2 zero-parity-leak mod-4 composition queries verified uniform over all 16 Z4xZ4 pairs!).
- Independent Direction Panel (`n=64` fresh counterfactual twin roots NOT in B1/B_ABST/B2/ENG).
- Selective Intervention Engineering Panel (`n=8` pre-locked roots, 512 samples, blocks [0,8,17,28],
  amp 1.25, even/odd disjoint supports -> block power 0.78125, all 4 cross-pair Gram entries strictly 0,
  2x2 independent pages + reverse conjugation + row-permutation invariance + masked/uncertain check).
- Shared `render_s18_struct_table(state)` exposing ONLY the exact 4 slot rows + 6 pair rows (zero extra
  detector status/count header fields unavailable to B-Cont!).
"""
from __future__ import annotations

import hashlib
from dataclasses import dataclass
from typing import Any, Literal, Sequence

import numpy as np

from research.stage17_route_ab.root_split import (
    BURST_BLOCKS,
    BURST_LEN,
    HALF_BURST_LEN,
    MIN_GUARD_BLOCKS,
    PAGE_BLOCKS,
    PAGE_SAMPLES,
    SAMPLES_PER_BLOCK,
    compute_train_forbidden_distances,
)
from research.stage17_route_ab.route_b_operator import (
    MAX_SLOTS,
    PAIR_INDICES,
    QuantizedOperatorState,
    _hash_state_rows,
    extract_prompt_blind_operator_state,
    solve_b1_edge_rule,
    solve_b2_comp_rule,
    solve_b2_jump_rule,
    solve_b_abst_rule,
)
from research.stage17_route_ab.synthetic_panels import (
    canonical_pointwise_power,
    canonicalize_complex64,
    normalized_coherence,
    page_sha256,
)

S18_DOMAIN_PREFIX: str = "EMFF_STAGE18_OPERATOR_HOST_V1"

S18SplitName = Literal[
    "fit",
    "calib",
    "dev_gate",
    "a_smoke_nonblind",
    "blind",
    "direction_blind",
    "selective_eng",
]

# Strictly disjoint surface alias families between non-blind (fit/calib/dev) and blind/direction/eng
NONBLIND_ALIAS_SETS: tuple[tuple[str, ...], ...] = (
    ("Alpha", "Beta", "Gamma", "Delta"),
    ("Node0", "Node1", "Node2", "Node3"),
    ("BurstA", "BurstB", "BurstC", "BurstD"),
)
BLIND_ALIAS_SETS: tuple[tuple[str, ...], ...] = (
    ("Kestrel", "Lantern", "Quartz", "Vortex"),
    ("Harbor", "Summit", "Canyon", "Meadow"),
    ("BeaconW", "BeaconX", "BeaconY", "BeaconZ"),
)

NONBLIND_B1_TEMPLATES: tuple[str, ...] = (
    "Alias map: {alias_map}. Using the observed state above, determine the sign of Im(G({au}, {av})) = Im(conj({au})*{av}).\nOptions:\n{opts}\nReply with ONLY the single option letter:",
    "Slot bindings: {alias_map}. For ordered pair ({au} -> {av}), classify the relative quadrature orientation conj({au})*{av}.\nOptions:\n{opts}\nReply with ONLY the single option letter:",
)
BLIND_B1_TEMPLATES: tuple[str, ...] = (
    "Channel registry: {alias_map}. From the prefilled physical capture, report whether {av} leads (+pi/2) or lags (-pi/2) relative to reference {au} under conj({au})*{av}.\nChoices:\n{opts}\nOutput ONLY one uppercase option letter:",
    "Active bindings: {alias_map}. Inspect the ordered relation ({au}, {av}) via conj({au})*{av} and select the matching quadrature sign.\nChoices:\n{opts}\nOutput ONLY one uppercase option letter:",
)

NONBLIND_ABST_TEMPLATES: tuple[str, ...] = (
    "Alias map: {alias_map}. Classify ordered pair ({au}, {av}) using G = conj({au})*{av} summed across both halves (I = im_h0+im_h1, R = re_h0+re_h1): if |I|>|R| select +pi/2 (I>0) or -pi/2 (I<0), else NON_ORTHO.\nOptions:\n{opts}\nReply with ONLY the single option letter:",
)
BLIND_ABST_TEMPLATES: tuple[str, ...] = (
    "Channel registry: {alias_map}. Evaluate ordered pair ({au}, {av}) via G = conj({au})*{av} over both half-windows (I = im_h0+im_h1, R = re_h0+re_h1): choose POS (+pi/2) when |I|>|R| and I>0, NEG (-pi/2) when |I|>|R| and I<0, otherwise NON_ORTHO (0/pi real axis).\nChoices:\n{opts}\nOutput ONLY one uppercase option letter:",
)

NONBLIND_B2_JUMP_TEMPLATES: tuple[str, ...] = (
    "Alias map: {alias_map}. Between half-window h0 and half-window h1, determine whether no burst jumped by pi (CLEAN) or which unique burst underwent a half-window pi phase reversal.\nOptions:\n{opts}\nReply with ONLY the single option letter:",
)
BLIND_B2_JUMP_TEMPLATES: tuple[str, ...] = (
    "Channel registry: {alias_map}. Comparing h0 against h1 coherence across all six pairs, identify the unique burst that experienced a pi phase jump in h1 (or CLEAN if none reversed).\nChoices:\n{opts}\nOutput ONLY one uppercase option letter:",
)

NONBLIND_B2_COMP_TEMPLATES: tuple[str, ...] = (
    "Alias map: {alias_map}. Using half-window h0 only (Z4 phase k in {{0:0, 1:+pi/2, 2:pi, 3:-pi/2}}), compute [k({a1}->{b1}) + k({a2}->{b2}) + {delta}] mod 4.\nOptions:\n{opts}\nReply with ONLY the single option letter:",
)
BLIND_B2_COMP_TEMPLATES: tuple[str, ...] = (
    "Channel registry: {alias_map}. From half-window h0 Z4 phases (0=0, 1=+pi/2, 2=pi, 3=-pi/2), evaluate the modular sum (phase({a1}->{b1}) + phase({a2}->{b2}) + {delta}) mod 4.\nChoices:\n{opts}\nOutput ONLY one uppercase option letter:",
)

# Exact C4 quarter-turn helpers (exact swaps & sign flips -> bitwise identical |I+jQ|^2!)
def rot_q4(z: np.ndarray, k: int) -> np.ndarray:
    """Exact quarter-turn multiplication by (i)^k in complex64 with bit-identical pointwise power."""
    k = int(k) % 4
    c = canonicalize_complex64(z)
    re = c.real.copy()
    im = c.imag.copy()
    if k == 0:
        out = re + 1j * im
    elif k == 1:
        out = (-im) + 1j * re
    elif k == 2:
        out = (-re) + 1j * (-im)
    else:
        out = im + 1j * (-re)
    return canonicalize_complex64(out.astype(np.complex64))


def derive_s18_seed(panel: str, split: str, root_index: int, stream: str = "master") -> int:
    tag = f"{S18_DOMAIN_PREFIX}|{panel}|{split}|r{int(root_index):05d}|{stream}".encode("utf-8")
    return int.from_bytes(hashlib.sha256(tag).digest()[:8], "big")


def derive_s18_rng(panel: str, split: str, root_index: int, stream: str) -> np.random.Generator:
    return np.random.default_rng(derive_s18_seed(panel, split, root_index, stream))


def _pairwise_distances(starts: tuple[int, ...]) -> tuple[int, ...]:
    out: list[int] = []
    for i in range(len(starts)):
        for j in range(i + 1, len(starts)):
            out.append(int(starts[j] - starts[i]))
    return tuple(sorted(out))


def _is_blind_split(split: str) -> bool:
    return split in ("blind", "direction_blind", "selective_eng")


def _sample_disjoint_starts(num_slots: int, split: str, rng: np.random.Generator) -> tuple[int, ...]:
    """Sample slot start blocks with strictly disjoint pairwise spacing pools between train/dev and blind."""
    forb_train = compute_train_forbidden_distances(num_slots)
    is_blind = _is_blind_split(split)
    if num_slots == 3:
        if not is_blind:
            ds = (6, 9, 12, 15)
            cands = [(d1, d2) for d1 in ds for d2 in ds if d1 + d2 <= PAGE_BLOCKS - BURST_BLOCKS - 2]
        else:
            ds = (7, 10, 13, 16)
            cands = [
                (d1, d2)
                for d1 in ds
                for d2 in ds
                if d1 + d2 <= PAGE_BLOCKS - BURST_BLOCKS - 2
                and {d1, d2, d1 + d2}.isdisjoint(forb_train)
            ]
        d1, d2 = cands[int(rng.integers(0, len(cands)))]
        max_s0 = PAGE_BLOCKS - BURST_BLOCKS - (d1 + d2)
        s0 = int(rng.integers(0, max_s0 + 1))
        return (s0, s0 + d1, s0 + d1 + d2)

    if num_slots == 4:
        if not is_blind:
            ds = (6, 8, 10)
            cands = [
                (d1, d2, d3)
                for d1 in ds
                for d2 in ds
                for d3 in ds
                if d1 + d2 + d3 <= 26
            ]
        else:
            ds = (7, 9, 11, 13, 15, 17)
            cands = [
                (d1, d2, d3)
                for d1 in ds
                for d2 in ds
                for d3 in ds
                if d1 + d2 + d3 <= PAGE_BLOCKS - BURST_BLOCKS
                and {d1, d2, d3, d1 + d2, d2 + d3, d1 + d2 + d3}.isdisjoint(forb_train)
            ]
        d1, d2, d3 = cands[int(rng.integers(0, len(cands)))]
        max_s0 = PAGE_BLOCKS - BURST_BLOCKS - (d1 + d2 + d3)
        s0 = int(rng.integers(0, max_s0 + 1))
        return (s0, s0 + d1, s0 + d1 + d2, s0 + d1 + d2 + d3)

    raise ValueError(f"Unsupported num_slots={num_slots}")


def _unit_qpsk_pilot(rng: np.random.Generator, length: int = BURST_LEN) -> np.ndarray:
    """Unit-modulus pilot rotated by a fresh uniform global U(1) phase."""
    theta = float(rng.uniform(-np.pi, np.pi))
    sym = rng.integers(0, 4, size=length)
    angles = theta + (np.pi / 2.0) * sym.astype(np.float64)
    return canonicalize_complex64((np.cos(angles) + 1j * np.sin(angles)).astype(np.complex64))


def _cn_noise(rng: np.random.Generator, snr_db: float, length: int = BURST_LEN) -> np.ndarray:
    """Complex circular Gaussian noise at specified SNR relative to unit-power signal."""
    sigma = float(np.sqrt(0.5 * (10.0 ** (-float(snr_db) / 10.0))))
    n = rng.normal(0.0, sigma, size=length) + 1j * rng.normal(0.0, sigma, size=length)
    return canonicalize_complex64(n.astype(np.complex64))


def _place_bursts(starts: Sequence[int], bursts: Sequence[np.ndarray]) -> np.ndarray:
    page = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    for sb, b in zip(starts, bursts):
        off = int(sb) * SAMPLES_PER_BLOCK
        page[off : off + BURST_LEN] = canonicalize_complex64(b)
    return canonicalize_complex64(page)


def _format_alias_map(aliases: Sequence[str]) -> str:
    return ", ".join(f"{a}=S{i}" for i, a in enumerate(aliases))


def _format_options(opt_map: Sequence[tuple[str, str]]) -> str:
    return "\n".join(f"{ltr}) {desc}" for ltr, desc in opt_map)


# ---------------------------------------------------------------------------
# Unified Stage 18 B-Struct Renderer (Strict Parity with B-Cont!)
# ---------------------------------------------------------------------------

def render_s18_struct_table(state: QuantizedOperatorState) -> str:
    """Render ONLY the exact 4 slot rows + 6 pair rows shared with B-Cont.

    Strictly omits `detected=` and `status=` header fields so B-Struct never receives
    detector metadata absent from B-Cont's 10 continuous tokens.
    """
    lines = [
        "SLOTS (slot | valid | start_blk | p0_x100 | p1_x100):",
    ]
    for s_idx, (v, sb, p0, p1) in enumerate(state.slot_rows):
        lines.append(f"  S{s_idx} | {v:1d} | {sb:2d} | {p0:4d} | {p1:4d}")
    lines.append("PAIRS G(i,j)=conj(Si)*Sj (pair | valid | re_h0 | im_h0 | re_h1 | im_h1; scale=127, G(j,i)=conj(G(i,j))):")
    for (i, j), (v, r0, m0, r1, m1) in zip(PAIR_INDICES, state.pair_rows):
        lines.append(f"  (S{i},S{j}) | {v:1d} | {r0:+4d} | {m0:+4d} | {r1:+4d} | {m1:+4d}")
    return "\n".join(lines)


def permute_operator_state(state: QuantizedOperatorState, perm: Sequence[int]) -> QuantizedOperatorState:
    """Permute slot IDs old_i -> new_i = perm[old_i], conjugating pair (i,j) whenever perm[i] > perm[j]."""
    if sorted(perm) != [0, 1, 2, 3]:
        raise ValueError(f"perm must be a permutation of [0,1,2,3], got {perm}")
    new_slots: list[tuple[int, int, int, int]] = [(0, -1, 0, 0)] * MAX_SLOTS
    for old_i, row in enumerate(state.slot_rows):
        new_slots[perm[old_i]] = row

    pair_lookup: dict[tuple[int, int], tuple[int, int, int, int, int]] = {}
    for (old_i, old_j), (v, r0, m0, r1, m1) in zip(PAIR_INDICES, state.pair_rows):
        ni, nj = perm[old_i], perm[old_j]
        if ni < nj:
            pair_lookup[(ni, nj)] = (v, r0, m0, r1, m1)
        else:
            pair_lookup[(nj, ni)] = (v, r0, -m0, r1, -m1)
    new_pairs = tuple(pair_lookup[p] for p in PAIR_INDICES)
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
    """Conformal OOD mask: zero out slot row `slot_idx` AND all incident pair rows containing `slot_idx`."""
    new_slots = tuple(
        (0, -1, 0, 0) if i == slot_idx else row
        for i, row in enumerate(state.slot_rows)
    )
    new_pairs = tuple(
        (0, 0, 0, 0, 0) if (slot_idx in p) else row
        for p, row in zip(PAIR_INDICES, state.pair_rows)
    )
    return QuantizedOperatorState(
        mode=state.mode,
        detection_status=state.detection_status,
        num_detected=sum(1 for r in new_slots if r[0] == 1),
        slot_rows=new_slots,
        pair_rows=new_pairs,
        state_sha256=_hash_state_rows(new_slots, new_pairs),
    )


# ---------------------------------------------------------------------------
# Stage 18 Panel Data Structures
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class S18QuerySpec:
    query_id: str
    page_tag: str
    user_suffix: str
    letters: tuple[str, ...]
    truth_letter: str
    truth_label: str
    meta: dict[str, Any]


@dataclass(frozen=True)
class S18B1Root:
    root_id: str
    split: str
    root_index: int
    starts: tuple[int, int, int]
    pairwise_distances: tuple[int, ...]
    anchor: int
    leaf1: int
    leaf2: int
    s1_base: int  # +1 (+pi/2) or -1 (-pi/2)
    s2_base: int
    aliases: tuple[str, str, str]
    page_base: np.ndarray
    page_flip_leaf1: np.ndarray
    page_flip_leaf2: np.ndarray
    queries_by_page: dict[str, tuple[S18QuerySpec, ...]]


@dataclass(frozen=True)
class S18AbstRoot:
    root_id: str
    split: str
    root_index: int
    starts: tuple[int, int, int]
    pairwise_distances: tuple[int, ...]
    u_slot: int
    v_slot: int
    aliases: tuple[str, str, str]
    # 4 pages for the exact same (u, v) pair with relative phase k in {0, 1 (+pi/2), 2 (pi), 3 (-pi/2)}
    pages_by_phase: dict[str, np.ndarray]  # keys: "k0", "k1_pos", "k2_pi", "k3_neg"
    queries_by_page: dict[str, tuple[S18QuerySpec, ...]]


@dataclass(frozen=True)
class S18B2Root:
    root_id: str
    split: str
    root_index: int
    starts: tuple[int, int, int, int]
    pairwise_distances: tuple[int, ...]
    phases_z4: tuple[int, int, int, int]
    aliases: tuple[str, str, str, str]
    pages_by_tag: dict[str, np.ndarray]  # "CLEAN", "S0", "S1", "S2", "S3"
    queries_by_page: dict[str, tuple[S18QuerySpec, ...]]  # 5 jump + 2 comp on CLEAN = 7 queries


@dataclass(frozen=True)
class S18DirectionRoot:
    root_id: str
    split: str
    root_index: int
    starts: tuple[int, int, int]
    pairwise_distances: tuple[int, ...]
    u_slot: int
    v_slot: int
    reversed_query: bool
    aliases: tuple[str, str, str]
    page_pos: np.ndarray  # truth_pos
    page_neg: np.ndarray  # truth_neg (exact power-preserving pi flip of v + matched noise!)
    user_suffix: str  # BYTE-IDENTICAL suffix & option map bound to BOTH pages!
    letters: tuple[str, str]
    truth_pos: str
    truth_neg: str


@dataclass(frozen=True)
class S18SelectiveEngRoot:
    root_id: str
    root_index: int
    starts: tuple[int, int, int, int]  # [0, 8, 17, 28]
    aliases: tuple[str, str, str, str]
    # 2x2 independent pages keyed by ("p1_pos_p2_pos", "p1_neg_p2_pos", "p1_pos_p2_neg", "p1_neg_p2_neg")
    pages_2x2: dict[str, np.ndarray]
    # Recalculated valid uncertain page (Pair 1 set to real-axis 0 phase -> NON_ORTHO, Pair 2 orthogonal)
    page_uncertain_p1: np.ndarray
    # Shared suffixes (same suffix bound across counterfactual flips!)
    suffix_p1_fwd: str
    suffix_p1_rev: str
    suffix_p2_fwd: str
    suffix_p1_abst: str
    letters_bin: tuple[str, str]
    letters_abst: tuple[str, str, str]
    # Truth lookup: (page_key, query_key) -> truth_letter
    truth_map: dict[tuple[str, str], str]
    # Row permutation test metadata
    perm: tuple[int, int, int, int]
    suffix_p1_fwd_permuted: str


# ---------------------------------------------------------------------------
# Panel Builders (Exact Quarter-Turn Rotations & Zero-Parity-Leak B2)
# ---------------------------------------------------------------------------

def build_s18_b1_panel(split: S18SplitName, n_roots: int, *, snr_db: float = 10.0) -> list[S18B1Root]:
    """Build Stage 18 B1 panel (6 queries/root across 3 counterfactual equal-power pages)."""
    roots: list[S18B1Root] = []
    is_blind = _is_blind_split(split)
    alias_pool = BLIND_ALIAS_SETS if is_blind else NONBLIND_ALIAS_SETS
    tpl_pool = BLIND_B1_TEMPLATES if is_blind else NONBLIND_B1_TEMPLATES

    for idx in range(int(n_roots)):
        rng_lay = derive_s18_rng("B1", split, idx, "layout")
        rng_pil = derive_s18_rng("B1", split, idx, "pilot")
        rng_noi = derive_s18_rng("B1", split, idx, "noise")
        rng_ori = derive_s18_rng("B1", split, idx, "orientation")
        rng_q = derive_s18_rng("B1", split, idx, "query")

        starts = _sample_disjoint_starts(3, split, rng_lay)
        anchor = int(rng_ori.integers(0, 3))
        leaves = [i for i in range(3) if i != anchor]
        leaf1, leaf2 = leaves[0], leaves[1]

        if is_blind:
            # Strict i.i.d. uniform orientation draw on blind!
            s1 = 1 if int(rng_ori.integers(0, 2)) == 0 else -1
            s2 = 1 if int(rng_ori.integers(0, 2)) == 0 else -1
        else:
            # Balanced 2x2 quota on fit/calib/dev
            s1 = 1 if (idx % 4) in (0, 1) else -1
            s2 = 1 if (idx % 4) in (0, 2) else -1

        p = _unit_qpsk_pilot(rng_pil, BURST_LEN)
        n_a = _cn_noise(rng_noi, snr_db, BURST_LEN)
        n_1 = _cn_noise(rng_noi, snr_db, BURST_LEN)
        n_2 = _cn_noise(rng_noi, snr_db, BURST_LEN)

        b_a = canonicalize_complex64(p + n_a)
        k1 = 1 if s1 > 0 else 3
        k2 = 1 if s2 > 0 else 3
        b_1 = canonicalize_complex64(rot_q4(p, k1) + n_1)
        b_2 = canonicalize_complex64(rot_q4(p, k2) + n_2)
        # Counterfactual pi-flips rotate BOTH burst and its matched noise by exact k=2 (-x) -> bit-identical power!
        b_1_flip = rot_q4(b_1, 2)
        b_2_flip = rot_q4(b_2, 2)

        def _mk_page(v1: np.ndarray, v2: np.ndarray) -> np.ndarray:
            arrs = [None, None, None]
            arrs[anchor] = b_a
            arrs[leaf1] = v1
            arrs[leaf2] = v2
            return _place_bursts(starts, [arrs[0], arrs[1], arrs[2]])  # type: ignore[list-item]

        pg_base = _mk_page(b_1, b_2)
        pg_f1 = _mk_page(b_1_flip, b_2)
        pg_f2 = _mk_page(b_1, b_2_flip)

        base_aliases = alias_pool[int(rng_q.integers(0, len(alias_pool)))][:3]
        perm_al = rng_q.permutation(3)
        aliases = tuple(base_aliases[int(k)] for k in perm_al)
        amap = _format_alias_map(aliases)
        tpl = tpl_pool[int(rng_q.integers(0, len(tpl_pool)))]

        # Build query templates FIRST, then bind to counterfactual pages so base vs flip shares IDENTICAL suffix/options!
        def _make_edge_q(qid: str, ptag: str, u: int, v: int, expected_sign: int, opt_flip: bool) -> S18QuerySpec:
            if not opt_flip:
                om = (("A", "POS (+pi/2, Im > 0)"), ("B", "NEG (-pi/2, Im < 0)"))
                tl = "A" if expected_sign > 0 else "B"
            else:
                om = (("A", "NEG (-pi/2, Im < 0)"), ("B", "POS (+pi/2, Im > 0)"))
                tl = "B" if expected_sign > 0 else "A"
            suf = tpl.format(alias_map=amap, au=aliases[u], av=aliases[v], opts=_format_options(om))
            return S18QuerySpec(
                query_id=qid,
                page_tag=ptag,
                user_suffix=suf,
                letters=("A", "B"),
                truth_letter=tl,
                truth_label="pos" if expected_sign > 0 else "neg",
                meta={"u": u, "v": v, "expected_sign": expected_sign},
            )

        # Shared option flips for each edge so base vs counterfactual flip uses BYTE-IDENTICAL suffix!
        of_e1 = bool(rng_q.integers(0, 2))
        of_e1_rev = bool(rng_q.integers(0, 2))
        of_e2 = bool(rng_q.integers(0, 2))
        of_e2_rev = bool(rng_q.integers(0, 2))

        # 6 queries/root:
        # base: (anchor, leaf1) [e1_fwd], (anchor, leaf2) [e2_fwd]
        # flip_leaf1: (anchor, leaf1) [e1_fwd flipped!], (leaf1, anchor) [e1_rev conjugated!]
        # flip_leaf2: (anchor, leaf2) [e2_fwd flipped!], (leaf2, anchor) [e2_rev conjugated!]
        q_base = (
            _make_edge_q(f"b1_{idx}_base_e1", "base", anchor, leaf1, s1, of_e1),
            _make_edge_q(f"b1_{idx}_base_e2", "base", anchor, leaf2, s2, of_e2),
        )
        q_f1 = (
            _make_edge_q(f"b1_{idx}_f1_e1", "flip_leaf1", anchor, leaf1, -s1, of_e1),
            _make_edge_q(f"b1_{idx}_f1_e1rev", "flip_leaf1", leaf1, anchor, +s1, of_e1_rev),
        )
        q_f2 = (
            _make_edge_q(f"b1_{idx}_f2_e2", "flip_leaf2", anchor, leaf2, -s2, of_e2),
            _make_edge_q(f"b1_{idx}_f2_e2rev", "flip_leaf2", leaf2, anchor, +s2, of_e2_rev),
        )

        roots.append(
            S18B1Root(
                root_id=f"s18_B1_{split}_{idx:04d}",
                split=split,
                root_index=idx,
                starts=(starts[0], starts[1], starts[2]),
                pairwise_distances=_pairwise_distances(starts),
                anchor=anchor,
                leaf1=leaf1,
                leaf2=leaf2,
                s1_base=s1,
                s2_base=s2,
                aliases=(aliases[0], aliases[1], aliases[2]),
                page_base=pg_base,
                page_flip_leaf1=pg_f1,
                page_flip_leaf2=pg_f2,
                queries_by_page={"base": q_base, "flip_leaf1": q_f1, "flip_leaf2": q_f2},
            )
        )
    return roots


def build_s18_abst_panel(split: S18SplitName, n_roots: int, *, snr_db: float = 10.0) -> list[S18AbstRoot]:
    """Build Stage 18 B_ABST panel: 4 queries/root on SAME pair covering [0, +pi/2, pi, -pi/2].

    Exact quarter-turn C4 rotation of slot v + its matched noise guarantees bit-identical POWER_68
    across all 4 pages while achieving exact [NON_ORTHO, POS, NON_ORTHO, NEG] truths!
    """
    roots: list[S18AbstRoot] = []
    is_blind = _is_blind_split(split)
    alias_pool = BLIND_ALIAS_SETS if is_blind else NONBLIND_ALIAS_SETS
    tpl_pool = BLIND_ABST_TEMPLATES if is_blind else NONBLIND_ABST_TEMPLATES

    phase_tags = (
        ("k0", 0, "NON_ORTHO"),
        ("k1_pos", 1, "POS"),
        ("k2_pi", 2, "NON_ORTHO"),
        ("k3_neg", 3, "NEG"),
    )
    class_descs = {
        "POS": "POS (+pi/2 quadrature lead, |I|>|R| and I>0)",
        "NEG": "NEG (-pi/2 quadrature lag, |I|>|R| and I<0)",
        "NON_ORTHO": "NON_ORTHO (abstain: 0 or pi real-axis, |I|<=|R|)",
    }

    for idx in range(int(n_roots)):
        rng_lay = derive_s18_rng("B_ABST", split, idx, "layout")
        rng_pil = derive_s18_rng("B_ABST", split, idx, "pilot")
        rng_noi = derive_s18_rng("B_ABST", split, idx, "noise")
        rng_ori = derive_s18_rng("B_ABST", split, idx, "orientation")
        rng_q = derive_s18_rng("B_ABST", split, idx, "query")

        starts = _sample_disjoint_starts(3, split, rng_lay)
        perm_slots = rng_ori.permutation(3)
        u_slot, v_slot, d_slot = int(perm_slots[0]), int(perm_slots[1]), int(perm_slots[2])

        p = _unit_qpsk_pilot(rng_pil, BURST_LEN)
        b_u = canonicalize_complex64(p + _cn_noise(rng_noi, snr_db, BURST_LEN))
        b_v0 = canonicalize_complex64(p + _cn_noise(rng_noi, snr_db, BURST_LEN))
        # Decoy 3rd burst with independent pilot
        p_decoy = _unit_qpsk_pilot(rng_pil, BURST_LEN)
        b_d = canonicalize_complex64(p_decoy + _cn_noise(rng_noi, snr_db, BURST_LEN))

        base_aliases = alias_pool[int(rng_q.integers(0, len(alias_pool)))][:3]
        perm_al = rng_q.permutation(3)
        aliases = tuple(base_aliases[int(k)] for k in perm_al)
        amap = _format_alias_map(aliases)
        tpl = tpl_pool[int(rng_q.integers(0, len(tpl_pool)))]

        # Randomize option order ONCE per root so all 4 phase pages share the exact same suffix & options!
        cls_order = ["POS", "NEG", "NON_ORTHO"]
        perm_cls = [cls_order[int(c)] for c in rng_q.permutation(3)]
        letters3 = ("A", "B", "C")
        opt_map = tuple((letters3[i], class_descs[perm_cls[i]]) for i in range(3))
        cls_to_letter = {perm_cls[i]: letters3[i] for i in range(3)}
        shared_suf = tpl.format(alias_map=amap, au=aliases[u_slot], av=aliases[v_slot], opts=_format_options(opt_map))

        pages_by_phase: dict[str, np.ndarray] = {}
        queries_by_page: dict[str, tuple[S18QuerySpec, ...]] = {}
        for ptag, k_rot, truth_cls in phase_tags:
            b_v = rot_q4(b_v0, k_rot)
            arrs = [None, None, None]
            arrs[u_slot] = b_u
            arrs[v_slot] = b_v
            arrs[d_slot] = b_d
            pages_by_phase[ptag] = _place_bursts(starts, [arrs[0], arrs[1], arrs[2]])  # type: ignore[list-item]
            queries_by_page[ptag] = (
                S18QuerySpec(
                    query_id=f"abst_{idx}_{ptag}",
                    page_tag=ptag,
                    user_suffix=shared_suf,
                    letters=letters3,
                    truth_letter=cls_to_letter[truth_cls],
                    truth_label=truth_cls,
                    meta={"u": u_slot, "v": v_slot, "phase_k": k_rot, "phase_tag": ptag},
                ),
            )

        roots.append(
            S18AbstRoot(
                root_id=f"s18_BABST_{split}_{idx:04d}",
                split=split,
                root_index=idx,
                starts=(starts[0], starts[1], starts[2]),
                pairwise_distances=_pairwise_distances(starts),
                u_slot=u_slot,
                v_slot=v_slot,
                aliases=(aliases[0], aliases[1], aliases[2]),
                pages_by_phase=pages_by_phase,
                queries_by_page=queries_by_page,
            )
        )
    return roots


def verify_b2_comp_zero_parity_leak() -> dict[str, Any]:
    """Exact enumeration over all 4^4 = 256 Z4 phase tuples proving zero parity leak & 1-edge unsolvability.

    Query 1: X1 = (phi_1 - phi_0) + (phi_3 - phi_2) mod 4   (edges 0->1, 2->3)
    Query 2: X2 = (phi_2 - phi_0) + (phi_2 - phi_3) mod 4   (edges 0->2, 3->2)
    """
    joint_counts: dict[tuple[int, int], int] = {(a, b): 0 for a in range(4) for b in range(4)}
    for p0 in range(4):
        for p1 in range(4):
            for p2 in range(4):
                for p3 in range(4):
                    x1 = ((p1 - p0) + (p3 - p2)) % 4
                    x2 = ((p2 - p0) + (p2 - p3)) % 4
                    joint_counts[(x1, x2)] += 1
    counts_vals = list(joint_counts.values())
    all_uniform_16 = all(c == 16 for c in counts_vals)

    # Verify single-edge conditional uniformity for BOTH X1 and X2
    e01_to_x1: dict[int, set[int]] = {k: set() for k in range(4)}
    e02_to_x2: dict[int, set[int]] = {k: set() for k in range(4)}
    for p0 in range(4):
        for p1 in range(4):
            for p2 in range(4):
                for p3 in range(4):
                    e01_to_x1[(p1 - p0) % 4].add(((p1 - p0) + (p3 - p2)) % 4)
                    e02_to_x2[(p2 - p0) % 4].add(((p2 - p0) + (p2 - p3)) % 4)
    one_edge_unsolvable = all(len(s) == 4 for s in e01_to_x1.values()) and all(
        len(s) == 4 for s in e02_to_x2.values()
    )
    return {
        "total_states": 256,
        "joint_16_cells_all_equal_16": all_uniform_16,
        "min_cell": min(counts_vals),
        "max_cell": max(counts_vals),
        "one_edge_unsolvable": one_edge_unsolvable,
        "passed": bool(all_uniform_16 and one_edge_unsolvable),
    }


def build_s18_b2_panel(split: S18SplitName, n_roots: int, *, snr_db: float = 10.0) -> list[S18B2Root]:
    """Build Stage 18 B2 panel: 5 equal-power half-window pi-jump star pages + 2 zero-parity-leak comp queries."""
    roots: list[S18B2Root] = []
    is_blind = _is_blind_split(split)
    alias_pool = BLIND_ALIAS_SETS if is_blind else NONBLIND_ALIAS_SETS
    j_tpl_pool = BLIND_B2_JUMP_TEMPLATES if is_blind else NONBLIND_B2_JUMP_TEMPLATES
    c_tpl_pool = BLIND_B2_COMP_TEMPLATES if is_blind else NONBLIND_B2_COMP_TEMPLATES

    for idx in range(int(n_roots)):
        rng_lay = derive_s18_rng("B2", split, idx, "layout")
        rng_pil = derive_s18_rng("B2", split, idx, "pilot")
        rng_noi = derive_s18_rng("B2", split, idx, "noise")
        rng_ori = derive_s18_rng("B2", split, idx, "orientation")
        rng_q = derive_s18_rng("B2", split, idx, "query")

        starts = _sample_disjoint_starts(4, split, rng_lay)
        phases = tuple(int(x) for x in rng_ori.integers(0, 4, size=4))
        p = _unit_qpsk_pilot(rng_pil, BURST_LEN)

        clean_bursts: list[np.ndarray] = []
        for s_i in range(4):
            n_h0 = _cn_noise(rng_noi, snr_db, HALF_BURST_LEN)
            n_h1 = _cn_noise(rng_noi, snr_db, HALF_BURST_LEN)
            sig = rot_q4(p, phases[s_i])
            b = np.concatenate([sig[:HALF_BURST_LEN] + n_h0, sig[HALF_BURST_LEN:] + n_h1]).astype(np.complex64)
            clean_bursts.append(canonicalize_complex64(b))

        pages_by_tag: dict[str, np.ndarray] = {"CLEAN": _place_bursts(starts, clean_bursts)}
        for j_slot in range(4):
            jb = list(clean_bursts)
            orig = clean_bursts[j_slot].copy()
            # Flip ONLY second half-window (signal + noise together -> bit-identical power!)
            orig[HALF_BURST_LEN:] = rot_q4(orig[HALF_BURST_LEN:], 2)
            jb[j_slot] = canonicalize_complex64(orig)
            pages_by_tag[f"S{j_slot}"] = _place_bursts(starts, jb)

        base_aliases = alias_pool[int(rng_q.integers(0, len(alias_pool)))]
        perm_al = rng_q.permutation(4)
        aliases = tuple(base_aliases[int(k)] for k in perm_al)
        amap = _format_alias_map(aliases)

        # Shared randomized 5-way option mapping across all 5 jump pages of this root
        j_tpl = j_tpl_pool[int(rng_q.integers(0, len(j_tpl_pool)))]
        j_classes = ["CLEAN", "S0", "S1", "S2", "S3"]
        j_perm = [j_classes[int(c)] for c in rng_q.permutation(5)]
        letters5 = ("A", "B", "C", "D", "E")
        j_descs = {
            "CLEAN": "CLEAN (no half-window pi jump)",
            "S0": f"{aliases[0]} (S0 half-window pi jump)",
            "S1": f"{aliases[1]} (S1 half-window pi jump)",
            "S2": f"{aliases[2]} (S2 half-window pi jump)",
            "S3": f"{aliases[3]} (S3 half-window pi jump)",
        }
        j_opt_map = tuple((letters5[i], j_descs[j_perm[i]]) for i in range(5))
        j_cls_to_ltr = {j_perm[i]: letters5[i] for i in range(5)}
        shared_j_suf = j_tpl.format(alias_map=amap, opts=_format_options(j_opt_map))

        queries_by_page: dict[str, tuple[S18QuerySpec, ...]] = {}
        for ptag in ("CLEAN", "S0", "S1", "S2", "S3"):
            jq = S18QuerySpec(
                query_id=f"b2_{idx}_jump_{ptag}",
                page_tag=ptag,
                user_suffix=shared_j_suf,
                letters=letters5,
                truth_letter=j_cls_to_ltr[ptag],
                truth_label=ptag,
                meta={"task": "jump", "target": ptag},
            )
            if ptag != "CLEAN":
                queries_by_page[ptag] = (jq,)
            else:
                # 2 zero-parity-leak comp queries on CLEAN using randomly permuted slot labeling pi:
                # Q1: (pi0->pi1) + (pi2->pi3) + delta1 mod 4
                # Q2: (pi0->pi2) + (pi3->pi2) + delta2 mod 4
                pi = [int(x) for x in rng_q.permutation(4)]
                comp_defs = [
                    ("comp1", (pi[0], pi[1]), (pi[2], pi[3]), int(rng_q.integers(0, 2))),
                    ("comp2", (pi[0], pi[2]), (pi[3], pi[2]), int(rng_q.integers(0, 2))),
                ]
                c_tpl = c_tpl_pool[int(rng_q.integers(0, len(c_tpl_pool)))]
                letters4 = ("A", "B", "C", "D")
                cqs: list[S18QuerySpec] = [jq]
                for ctag, e1, e2, delta in comp_defs:
                    truth_val = ((phases[e1[1]] - phases[e1[0]]) + (phases[e2[1]] - phases[e2[0]]) + delta) % 4
                    c_perm = [int(x) for x in rng_q.permutation(4)]
                    c_opts = tuple((letters4[i], f"residue {c_perm[i]} (mod 4)") for i in range(4))
                    val_to_ltr = {c_perm[i]: letters4[i] for i in range(4)}
                    csuf = c_tpl.format(
                        alias_map=amap,
                        a1=aliases[e1[0]],
                        b1=aliases[e1[1]],
                        a2=aliases[e2[0]],
                        b2=aliases[e2[1]],
                        delta=delta,
                        opts=_format_options(c_opts),
                    )
                    cqs.append(
                        S18QuerySpec(
                            query_id=f"b2_{idx}_{ctag}",
                            page_tag="CLEAN",
                            user_suffix=csuf,
                            letters=letters4,
                            truth_letter=val_to_ltr[truth_val],
                            truth_label=f"mod4_{truth_val}",
                            meta={"task": "comp", "edge1": e1, "edge2": e2, "delta": delta, "truth_val": truth_val},
                        )
                    )
                queries_by_page["CLEAN"] = tuple(cqs)

        roots.append(
            S18B2Root(
                root_id=f"s18_B2_{split}_{idx:04d}",
                split=split,
                root_index=idx,
                starts=(starts[0], starts[1], starts[2], starts[3]),
                pairwise_distances=_pairwise_distances(starts),
                phases_z4=(phases[0], phases[1], phases[2], phases[3]),
                aliases=(aliases[0], aliases[1], aliases[2], aliases[3]),
                pages_by_tag=pages_by_tag,
                queries_by_page=queries_by_page,
            )
        )
    return roots


def build_s18_direction_panel(n_roots: int = 64, *, snr_db: float = 10.0) -> list[S18DirectionRoot]:
    """Build Stage 18 independent Direction Panel (n=64 fresh counterfactual twin roots NOT in main panels)."""
    roots: list[S18DirectionRoot] = []
    split: S18SplitName = "direction_blind"

    for idx in range(int(n_roots)):
        rng_lay = derive_s18_rng("DIR", split, idx, "layout")
        rng_pil = derive_s18_rng("DIR", split, idx, "pilot")
        rng_noi = derive_s18_rng("DIR", split, idx, "noise")
        rng_ori = derive_s18_rng("DIR", split, idx, "orientation")
        rng_q = derive_s18_rng("DIR", split, idx, "query")

        starts = _sample_disjoint_starts(3, split, rng_lay)
        perm_slots = rng_ori.permutation(3)
        u_slot, v_slot, d_slot = int(perm_slots[0]), int(perm_slots[1]), int(perm_slots[2])
        reversed_q = bool(rng_ori.integers(0, 2))

        p = _unit_qpsk_pilot(rng_pil, BURST_LEN)
        b_u = canonicalize_complex64(p + _cn_noise(rng_noi, snr_db, BURST_LEN))
        b_v_pos = canonicalize_complex64(rot_q4(p, 1) + _cn_noise(rng_noi, snr_db, BURST_LEN))
        b_v_neg = rot_q4(b_v_pos, 2)  # exact pi flip of burst + matched noise!
        b_d = canonicalize_complex64(_unit_qpsk_pilot(rng_pil, BURST_LEN) + _cn_noise(rng_noi, snr_db, BURST_LEN))

        def _mk(bv: np.ndarray) -> np.ndarray:
            arrs = [None, None, None]
            arrs[u_slot] = b_u
            arrs[v_slot] = bv
            arrs[d_slot] = b_d
            return _place_bursts(starts, [arrs[0], arrs[1], arrs[2]])  # type: ignore[list-item]

        pg_pos = _mk(b_v_pos)
        pg_neg = _mk(b_v_neg)

        base_aliases = BLIND_ALIAS_SETS[int(rng_q.integers(0, len(BLIND_ALIAS_SETS)))][:3]
        aliases = tuple(base_aliases[int(k)] for k in rng_q.permutation(3))
        amap = _format_alias_map(aliases)
        tpl = BLIND_B1_TEMPLATES[int(rng_q.integers(0, len(BLIND_B1_TEMPLATES)))]

        qa, qb = (v_slot, u_slot) if reversed_q else (u_slot, v_slot)
        # On pg_pos, G(u, v) = +i, so G(qa, qb) = -i if reversed_q else +i
        sign_on_pos = -1 if reversed_q else +1
        opt_flip = bool(rng_q.integers(0, 2))
        if not opt_flip:
            om = (("A", "POS (+pi/2, Im > 0)"), ("B", "NEG (-pi/2, Im < 0)"))
            t_pos = "A" if sign_on_pos > 0 else "B"
            t_neg = "B" if sign_on_pos > 0 else "A"
        else:
            om = (("A", "NEG (-pi/2, Im < 0)"), ("B", "POS (+pi/2, Im > 0)"))
            t_pos = "B" if sign_on_pos > 0 else "A"
            t_neg = "A" if sign_on_pos > 0 else "B"

        suf = tpl.format(alias_map=amap, au=aliases[qa], av=aliases[qb], opts=_format_options(om))
        roots.append(
            S18DirectionRoot(
                root_id=f"s18_DIR_{idx:04d}",
                split=split,
                root_index=idx,
                starts=(starts[0], starts[1], starts[2]),
                pairwise_distances=_pairwise_distances(starts),
                u_slot=qa,
                v_slot=qb,
                reversed_query=reversed_q,
                aliases=(aliases[0], aliases[1], aliases[2]),
                page_pos=pg_pos,
                page_neg=pg_neg,
                user_suffix=suf,
                letters=("A", "B"),
                truth_pos=t_pos,
                truth_neg=t_neg,
            )
        )
    return roots


def build_s18_selective_eng_panel(n_roots: int = 8, *, snr_db: float = 12.0) -> list[S18SelectiveEngRoot]:
    """Build Dot's exact 8-root Selective Intervention Engineering Panel.

    Exact physical construction:
    - 512 samples/burst, 4 start blocks [0, 8, 17, 28], amplitude 1.25.
    - Pair 1 (S0, S1) supported strictly on EVEN sample indices 0,2,...,510 (noise also even-only).
    - Pair 2 (S2, S3) supported strictly on ODD sample indices 1,3,...,511 (noise also odd-only).
    - Block mean power = 0.5 * 1.25^2 = 0.78125 >= 0.50; all 4 cross-pair Gram entries strictly 0+0j!
    - 2x2 independent power-preserving pages: (s1, s2) in {+1, -1}^2.
    """
    starts = (0, 8, 17, 28)
    amp = 1.25
    roots: list[S18SelectiveEngRoot] = []

    for idx in range(int(n_roots)):
        rng_pil = derive_s18_rng("ENG", "selective_eng", idx, "pilot")
        rng_noi = derive_s18_rng("ENG", "selective_eng", idx, "noise")
        rng_q = derive_s18_rng("ENG", "selective_eng", idx, "query")

        even_mask = np.zeros(BURST_LEN, dtype=np.float32)
        even_mask[0::2] = 1.0
        odd_mask = np.zeros(BURST_LEN, dtype=np.float32)
        odd_mask[1::2] = 1.0

        p1 = canonicalize_complex64((amp * _unit_qpsk_pilot(rng_pil, BURST_LEN) * even_mask).astype(np.complex64))
        p2 = canonicalize_complex64((amp * _unit_qpsk_pilot(rng_pil, BURST_LEN) * odd_mask).astype(np.complex64))

        # Support-restricted noise (scaled to amp)
        n0 = canonicalize_complex64((amp * _cn_noise(rng_noi, snr_db, BURST_LEN) * even_mask).astype(np.complex64))
        n1 = canonicalize_complex64((amp * _cn_noise(rng_noi, snr_db, BURST_LEN) * even_mask).astype(np.complex64))
        n2 = canonicalize_complex64((amp * _cn_noise(rng_noi, snr_db, BURST_LEN) * odd_mask).astype(np.complex64))
        n3 = canonicalize_complex64((amp * _cn_noise(rng_noi, snr_db, BURST_LEN) * odd_mask).astype(np.complex64))

        s0 = canonicalize_complex64(p1 + n0)
        s1_pos = canonicalize_complex64(rot_q4(p1, 1) + n1)
        s1_neg = rot_q4(s1_pos, 2)
        s1_zero = canonicalize_complex64(p1 + n1)  # 0-phase real-axis valid uncertain page

        s2 = canonicalize_complex64(p2 + n2)
        s3_pos = canonicalize_complex64(rot_q4(p2, 1) + n3)
        s3_neg = rot_q4(s3_pos, 2)

        pages_2x2 = {
            "p1_pos_p2_pos": _place_bursts(starts, [s0, s1_pos, s2, s3_pos]),
            "p1_neg_p2_pos": _place_bursts(starts, [s0, s1_neg, s2, s3_pos]),
            "p1_pos_p2_neg": _place_bursts(starts, [s0, s1_pos, s2, s3_neg]),
            "p1_neg_p2_neg": _place_bursts(starts, [s0, s1_neg, s2, s3_neg]),
        }
        page_uncertain_p1 = _place_bursts(starts, [s0, s1_zero, s2, s3_pos])

        base_aliases = BLIND_ALIAS_SETS[int(rng_q.integers(0, len(BLIND_ALIAS_SETS)))]
        aliases = tuple(base_aliases[int(k)] for k in rng_q.permutation(4))
        amap = _format_alias_map(aliases)
        b1_tpl = BLIND_B1_TEMPLATES[int(rng_q.integers(0, len(BLIND_B1_TEMPLATES)))]
        ab_tpl = BLIND_ABST_TEMPLATES[0]

        opt_flip = bool(rng_q.integers(0, 2))
        if not opt_flip:
            om = (("A", "POS (+pi/2, Im > 0)"), ("B", "NEG (-pi/2, Im < 0)"))
            ltr_pos, ltr_neg = "A", "B"
        else:
            om = (("A", "NEG (-pi/2, Im < 0)"), ("B", "POS (+pi/2, Im > 0)"))
            ltr_pos, ltr_neg = "B", "A"

        suf_p1_fwd = b1_tpl.format(alias_map=amap, au=aliases[0], av=aliases[1], opts=_format_options(om))
        suf_p1_rev = b1_tpl.format(alias_map=amap, au=aliases[1], av=aliases[0], opts=_format_options(om))
        suf_p2_fwd = b1_tpl.format(alias_map=amap, au=aliases[2], av=aliases[3], opts=_format_options(om))

        # Permuted slot addresses test (fixed non-trivial permutation per root)
        perm_arr = [int(x) for x in rng_q.permutation(4)]
        if perm_arr == [0, 1, 2, 3]:
            perm_arr = [2, 3, 0, 1]
        perm = (perm_arr[0], perm_arr[1], perm_arr[2], perm_arr[3])
        # Build synced alias map where alias `aliases[old_i]` now binds to `S{perm[old_i]}`!
        perm_amap = ", ".join(f"{aliases[old_i]}=S{perm[old_i]}" for old_i in range(4))
        suf_p1_fwd_perm = b1_tpl.format(alias_map=perm_amap, au=aliases[0], av=aliases[1], opts=_format_options(om))

        # 3-way abstention suffix for Pair 1 uncertain page
        letters3 = ("A", "B", "C")
        ab_descs = {
            "POS": "POS (+pi/2 quadrature lead, |I|>|R| and I>0)",
            "NEG": "NEG (-pi/2 quadrature lag, |I|>|R| and I<0)",
            "NON_ORTHO": "NON_ORTHO (abstain: 0 or pi real-axis, |I|<=|R|)",
        }
        ab_cls = ["POS", "NEG", "NON_ORTHO"]
        ab_perm = [ab_cls[int(c)] for c in rng_q.permutation(3)]
        ab_opts = tuple((letters3[i], ab_descs[ab_perm[i]]) for i in range(3))
        ab_to_ltr = {ab_perm[i]: letters3[i] for i in range(3)}
        suf_p1_abst = ab_tpl.format(alias_map=amap, au=aliases[0], av=aliases[1], opts=_format_options(ab_opts))

        truth_map: dict[tuple[str, str], str] = {}
        for pk, (s1_val, s2_val) in (
            ("p1_pos_p2_pos", (+1, +1)),
            ("p1_neg_p2_pos", (-1, +1)),
            ("p1_pos_p2_neg", (+1, -1)),
            ("p1_neg_p2_neg", (-1, -1)),
        ):
            truth_map[(pk, "p1_fwd")] = ltr_pos if s1_val > 0 else ltr_neg
            truth_map[(pk, "p1_rev")] = ltr_neg if s1_val > 0 else ltr_pos
            truth_map[(pk, "p2_fwd")] = ltr_pos if s2_val > 0 else ltr_neg
        truth_map[("uncertain_p1", "p1_abst")] = ab_to_ltr["NON_ORTHO"]

        roots.append(
            S18SelectiveEngRoot(
                root_id=f"s18_ENG_{idx:02d}",
                root_index=idx,
                starts=starts,
                aliases=(aliases[0], aliases[1], aliases[2], aliases[3]),
                pages_2x2=pages_2x2,
                page_uncertain_p1=page_uncertain_p1,
                suffix_p1_fwd=suf_p1_fwd,
                suffix_p1_rev=suf_p1_rev,
                suffix_p2_fwd=suf_p2_fwd,
                suffix_p1_abst=suf_p1_abst,
                letters_bin=("A", "B"),
                letters_abst=letters3,
                truth_map=truth_map,
                perm=perm,
                suffix_p1_fwd_permuted=suf_p1_fwd_perm,
            )
        )
    return roots


# ---------------------------------------------------------------------------
# Dual Independent Oracles (Raw Analytical Waveform vs B0 Quantized Rule Reader)
# ---------------------------------------------------------------------------

def _raw_pair_coherence(page: np.ndarray, starts: Sequence[int], u: int, v: int) -> tuple[complex, complex]:
    ou = int(starts[u]) * SAMPLES_PER_BLOCK
    ov = int(starts[v]) * SAMPLES_PER_BLOCK
    xu = page[ou : ou + BURST_LEN]
    xv = page[ov : ov + BURST_LEN]
    g0 = normalized_coherence(xu[:HALF_BURST_LEN], xv[:HALF_BURST_LEN])
    g1 = normalized_coherence(xu[HALF_BURST_LEN:], xv[HALF_BURST_LEN:])
    return g0, g1


def audit_s18_panels_cpu(
    b1_roots: Sequence[S18B1Root],
    abst_roots: Sequence[S18AbstRoot],
    b2_roots: Sequence[S18B2Root],
    dir_roots: Sequence[S18DirectionRoot],
    eng_roots: Sequence[S18SelectiveEngRoot],
) -> dict[str, Any]:
    """Run dual-oracle (raw analytical + B0 quantized rule) & POWER_68/NULL_68 byte-exact audit."""
    # 1. B1
    b1_raw_ok = b1_b0_ok = b1_det_ok = b1_pow_eq = 0
    b1_min_margin = float("inf")
    for r in b1_roots:
        pages = {"base": r.page_base, "flip_leaf1": r.page_flip_leaf1, "flip_leaf2": r.page_flip_leaf2}
        det_ok = True
        raw_ok = True
        b0_ok = True
        pow_hashes = set()
        for ptag, pg in pages.items():
            st = extract_prompt_blind_operator_state(pg, mode="full")
            st_p = extract_prompt_blind_operator_state(pg, mode="power_68")
            pow_hashes.add(st_p.state_sha256)
            if st.detection_status != "OK" or tuple(s[1] for s in st.slot_rows if s[0] == 1) != r.starts:
                det_ok = False
            for q in r.queries_by_page[ptag]:
                u, v = int(q.meta["u"]), int(q.meta["v"])
                g0, g1 = _raw_pair_coherence(pg, r.starts, u, v)
                im_raw = float((g0 + g1).imag)
                b1_min_margin = min(b1_min_margin, abs(im_raw))
                if ("pos" if im_raw > 0 else "neg") != q.truth_label:
                    raw_ok = False
                if solve_b1_edge_rule(st, u, v) != q.truth_label:
                    b0_ok = False
        b1_det_ok += int(det_ok)
        b1_raw_ok += int(raw_ok)
        b1_b0_ok += int(b0_ok)
        b1_pow_eq += int(len(pow_hashes) == 1)

    # 2. B_ABST
    ab_raw_ok = ab_b0_ok = ab_det_ok = ab_pow_eq = 0
    ab_min_margin = float("inf")
    for r in abst_roots:
        det_ok = raw_ok = b0_ok = True
        pow_hashes = set()
        for ptag, pg in r.pages_by_phase.items():
            st = extract_prompt_blind_operator_state(pg, mode="full")
            st_p = extract_prompt_blind_operator_state(pg, mode="power_68")
            pow_hashes.add(st_p.state_sha256)
            if st.detection_status != "OK" or tuple(s[1] for s in st.slot_rows if s[0] == 1) != r.starts:
                det_ok = False
            q = r.queries_by_page[ptag][0]
            g0, g1 = _raw_pair_coherence(pg, r.starts, r.u_slot, r.v_slot)
            gs = g0 + g1
            ab_min_margin = min(ab_min_margin, abs(abs(gs.imag) - abs(gs.real)))
            raw_cls = ("POS" if gs.imag > 0 else "NEG") if abs(gs.imag) > abs(gs.real) else "NON_ORTHO"
            if raw_cls != q.truth_label:
                raw_ok = False
            if solve_b_abst_rule(st, r.u_slot, r.v_slot) != q.truth_label:
                b0_ok = False
        ab_det_ok += int(det_ok)
        ab_raw_ok += int(raw_ok)
        ab_b0_ok += int(b0_ok)
        ab_pow_eq += int(len(pow_hashes) == 1)

    # 3. B2
    b2_raw_ok = b2_b0_ok = b2_det_ok = b2_pow_eq = 0
    for r in b2_roots:
        det_ok = raw_ok = b0_ok = True
        pow_hashes = set()
        for ptag, pg in r.pages_by_tag.items():
            st = extract_prompt_blind_operator_state(pg, mode="full")
            st_p = extract_prompt_blind_operator_state(pg, mode="power_68")
            pow_hashes.add(st_p.state_sha256)
            if st.detection_status != "OK" or tuple(s[1] for s in st.slot_rows if s[0] == 1) != r.starts:
                det_ok = False
            for q in r.queries_by_page[ptag]:
                if q.meta["task"] == "jump":
                    if solve_b2_jump_rule(st) != q.truth_label:
                        b0_ok = False
                    # Raw jump check
                    deg = [0, 0, 0, 0]
                    for i, j in PAIR_INDICES:
                        g0, g1 = _raw_pair_coherence(pg, r.starts, i, j)
                        if (g0.real * g1.real + g0.imag * g1.imag) < 0.0:
                            deg[i] += 1
                            deg[j] += 1
                    raw_j = "CLEAN" if sum(deg) == 0 else f"S{deg.index(3)}"
                    if raw_j != q.truth_label:
                        raw_ok = False
                else:
                    e1 = tuple(q.meta["edge1"])
                    e2 = tuple(q.meta["edge2"])
                    delta = int(q.meta["delta"])
                    if f"mod4_{solve_b2_comp_rule(st, e1, e2, delta)}" != q.truth_label:
                        b0_ok = False
                    g1_0, _ = _raw_pair_coherence(pg, r.starts, e1[0], e1[1])
                    g2_0, _ = _raw_pair_coherence(pg, r.starts, e2[0], e2[1])
                    k1 = (0 if g1_0.real >= 0 else 2) if abs(g1_0.real) >= abs(g1_0.imag) else (1 if g1_0.imag >= 0 else 3)
                    k2 = (0 if g2_0.real >= 0 else 2) if abs(g2_0.real) >= abs(g2_0.imag) else (1 if g2_0.imag >= 0 else 3)
                    if f"mod4_{(k1 + k2 + delta) % 4}" != q.truth_label:
                        raw_ok = False
        b2_det_ok += int(det_ok)
        b2_raw_ok += int(raw_ok)
        b2_b0_ok += int(b0_ok)
        b2_pow_eq += int(len(pow_hashes) == 1)

    # 4. Direction Panel (64 fresh twin roots)
    dir_b0_ok = dir_pow_eq = 0
    for r in dir_roots:
        st_p = extract_prompt_blind_operator_state(r.page_pos, mode="full")
        st_n = extract_prompt_blind_operator_state(r.page_neg, mode="full")
        pow_p = extract_prompt_blind_operator_state(r.page_pos, mode="power_68")
        pow_n = extract_prompt_blind_operator_state(r.page_neg, mode="power_68")
        dir_pow_eq += int(pow_p.state_sha256 == pow_n.state_sha256)
        ok_p = solve_b1_edge_rule(st_p, r.u_slot, r.v_slot) != solve_b1_edge_rule(st_n, r.u_slot, r.v_slot)
        dir_b0_ok += int(ok_p and st_p.detection_status == "OK" and st_n.detection_status == "OK")

    # 5. Selective Engineering Panel (8 roots: exact cross-pair Gram == 0 & block power ~ 0.78125!)
    eng_ok = eng_cross_zero_ok = eng_pow_eq = eng_perm_ok = 0
    max_cross_gram = 0.0
    for r in eng_roots:
        pow_hashes = set()
        cross_zero = True
        rule_ok = True
        for pk, pg in r.pages_2x2.items():
            st = extract_prompt_blind_operator_state(pg, mode="full")
            pow_hashes.add(extract_prompt_blind_operator_state(pg, mode="power_68").state_sha256)
            if st.detection_status != "OK" or tuple(s[1] for s in st.slot_rows) != r.starts:
                rule_ok = False
            # Verify all 4 cross-pair edges (0,2),(0,3),(1,2),(1,3) are strictly zero in quantized & raw!
            for cp in ((0, 2), (0, 3), (1, 2), (1, 3)):
                p_idx = PAIR_INDICES.index(cp)
                v, r0, m0, r1, m1 = st.pair_rows[p_idx]
                if not (v == 1 and r0 == 0 and m0 == 0 and r1 == 0 and m1 == 0):
                    cross_zero = False
                g0, g1 = _raw_pair_coherence(pg, r.starts, cp[0], cp[1])
                max_cross_gram = max(max_cross_gram, abs(g0), abs(g1))
            s1_exp = "pos" if "p1_pos" in pk else "neg"
            s2_exp = "pos" if "p2_pos" in pk else "neg"
            if solve_b1_edge_rule(st, 0, 1) != s1_exp:
                rule_ok = False
            if solve_b1_edge_rule(st, 1, 0) != ("neg" if s1_exp == "pos" else "pos"):
                rule_ok = False
            if solve_b1_edge_rule(st, 2, 3) != s2_exp:
                rule_ok = False
        # Permuted state invariance check
        st0 = extract_prompt_blind_operator_state(r.pages_2x2["p1_pos_p2_pos"], mode="full")
        st_perm = permute_operator_state(st0, r.perm)
        perm_ok = solve_b1_edge_rule(st_perm, r.perm[0], r.perm[1]) == "pos"
        # Uncertain page abstention check
        st_unc = extract_prompt_blind_operator_state(r.page_uncertain_p1, mode="full")
        if solve_b_abst_rule(st_unc, 0, 1) != "NON_ORTHO":
            rule_ok = False
        eng_ok += int(rule_ok)
        eng_cross_zero_ok += int(cross_zero and max_cross_gram == 0.0)
        eng_pow_eq += int(len(pow_hashes) == 1)
        eng_perm_ok += int(perm_ok)

    b2_enum = verify_b2_comp_zero_parity_leak()
    all_passed = (
        b1_det_ok == len(b1_roots)
        and b1_raw_ok == len(b1_roots)
        and b1_b0_ok == len(b1_roots)
        and b1_pow_eq == len(b1_roots)
        and ab_det_ok == len(abst_roots)
        and ab_raw_ok == len(abst_roots)
        and ab_b0_ok == len(abst_roots)
        and ab_pow_eq == len(abst_roots)
        and b2_det_ok == len(b2_roots)
        and b2_raw_ok == len(b2_roots)
        and b2_b0_ok == len(b2_roots)
        and b2_pow_eq == len(b2_roots)
        and dir_b0_ok == len(dir_roots)
        and dir_pow_eq == len(dir_roots)
        and eng_ok == len(eng_roots)
        and eng_cross_zero_ok == len(eng_roots)
        and eng_pow_eq == len(eng_roots)
        and eng_perm_ok == len(eng_roots)
        and b2_enum["passed"]
    )
    return {
        "B1": {"n": len(b1_roots), "det": b1_det_ok, "raw": b1_raw_ok, "b0": b1_b0_ok, "pow_eq": b1_pow_eq, "min_im_margin": round(b1_min_margin, 4)},
        "B_ABST": {"n": len(abst_roots), "det": ab_det_ok, "raw": ab_raw_ok, "b0": ab_b0_ok, "pow_eq": ab_pow_eq, "min_margin": round(ab_min_margin, 4)},
        "B2": {"n": len(b2_roots), "det": b2_det_ok, "raw": b2_raw_ok, "b0": b2_b0_ok, "pow_eq": b2_pow_eq, "zero_parity_enum": b2_enum},
        "DIR": {"n": len(dir_roots), "b0": dir_b0_ok, "pow_eq": dir_pow_eq},
        "ENG": {"n": len(eng_roots), "rule_ok": eng_ok, "cross_zero_ok": eng_cross_zero_ok, "max_cross_gram": max_cross_gram, "pow_eq": eng_pow_eq, "perm_ok": eng_perm_ok},
        "all_passed": all_passed,
    }
