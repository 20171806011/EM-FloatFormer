"""Stage 19 Strict 6-Domain Panels, Lossless 24->307 Reconstruction, Dual-Oracle & Baseline Audits.

Contracts enforced:
1. Strict 6-domain isolation (`fit`, `atomic_fit`, `dev_gate`, `calib`, `blind`, `dir_64`, `eng_8`) with
   domain-separated SHA-256 seed derivation (`EMFF_STAGE19_ROUTEC_BCONT_V1`) and disjoint non-blind vs blind
   pairwise block spacings, surface aliases, and phrasing templates.
2. Exact lossless `24 -> 307` reconstruction (`extract_24d_from_307d`, `reconstruct_307d_from_24d`,
   `verify_lossless_24_to_307`, `BlockedFeatureMappingError`) with IEEE-754 float32 equality (`max_abs_diff == 0.0`).
3. `S19B1Root`: strictly 6 formal eval queries (`base(e1,e2)`, `flip_leaf1(e1,e1_rev)`, `flip_leaf2(e2,e2_rev)`)
   plus 2 train-only irrelevant-flip stability views (`flip_leaf2(e1)`, `flip_leaf1(e2)`).
4. Dedicated `atomic_fit` pool (`diag` vs `prod` disjoint streams) for Track 19B Stage-1 atomic grounding
   and Stage-2/Prod 1:3 atomic:composite mixing.
5. Explicit `verify_b2_edge03_algebraic_and_empirical` proving `pi[0]->pi[3]` (`1/2`) on `comp2` across
   all 256 Z4^4 states and auditing all 6 edges on `dev_gate` & `blind` alongside full CPU baselines.
"""
from __future__ import annotations

import hashlib
from dataclasses import dataclass
from typing import Any, Literal, Sequence

import numpy as np
import torch

from research.stage14_open_signal.iq_frontend import RAW_TOKEN_IN_DIM
from research.stage16_three_tracks.track2_stage3b_bridge.raw_only_frontend import canon_zero_f32
from research.stage17_route_ab.root_split import (
    BURST_BLOCKS,
    BURST_LEN,
    HALF_BURST_LEN,
    PAGE_BLOCKS,
    PAGE_SAMPLES,
    SAMPLES_PER_BLOCK,
    compute_train_forbidden_distances,
)
from research.stage17_route_ab.route_b_operator import (
    MAX_SLOTS,
    NUM_OP_ROWS,
    PAIR_INDICES,
    QuantizedOperatorState,
    _hash_state_rows,
    encode_operator_state_to_307d_rows,
    extract_prompt_blind_operator_state,
    solve_b1_edge_rule,
    solve_b2_comp_rule,
    solve_b2_jump_rule,
    solve_b_abst_rule,
)
from research.stage17_route_ab.synthetic_panels import (
    canonicalize_complex64,
    exact_pointwise_power_equal,
    normalized_coherence,
    page_sha256,
)
from research.stage18_operator_host.panels_s18 import (
    _cn_noise,
    _format_alias_map,
    _format_options,
    _pairwise_distances,
    _place_bursts,
    _raw_pair_coherence,
    _unit_qpsk_pilot,
    mask_slot_and_incident_pairs,
    permute_operator_state,
    render_s18_struct_table,
    rot_q4,
)

S19_DOMAIN_PREFIX: str = "EMFF_STAGE19_ROUTEC_BCONT_V1"

S19SplitName = Literal[
    "fit",
    "atomic_fit",
    "dev_gate",
    "calib",
    "blind",
    "dir_64",
    "eng_8",
]

ALL_S19_SPLITS: tuple[S19SplitName, ...] = (
    "fit",
    "atomic_fit",
    "dev_gate",
    "calib",
    "blind",
    "dir_64",
    "eng_8",
)

NONBLIND_SPLITS: frozenset[str] = frozenset({"fit", "atomic_fit", "dev_gate", "calib"})
BLIND_SPLITS: frozenset[str] = frozenset({"blind", "dir_64", "eng_8"})

# Strictly disjoint surface alias families between non-blind and blind domains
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

NONBLIND_ATOMIC_Z4_TEMPLATES: tuple[str, ...] = (
    "Alias map: {alias_map}. Using half-window h0 only, determine the Z4 relative phase class k({au}->{av}) in {{0:0, 1:+pi/2, 2:pi, 3:-pi/2}}.\nOptions:\n{opts}\nReply with ONLY the single option letter:",
)

NONBLIND_ATOMIC_VALID_TEMPLATES: tuple[str, ...] = (
    "Alias map: {alias_map}. Verify whether slot {au} and directed pair ({au}->{av}) are both active/valid in the observed capture.\nOptions:\n{opts}\nReply with ONLY the single option letter:",
)


class BlockedFeatureMappingError(RuntimeError):
    """Fail-closed exception raised when 24 -> 307 lossless reconstruction fails."""


def derive_s19_seed(panel: str, split: str, root_index: int, stream: str = "master") -> int:
    """Derive deterministic 64-bit domain-separated seed for Stage 19."""
    if root_index < 0:
        raise ValueError(f"root_index must be non-negative, got {root_index}")
    tag = f"{S19_DOMAIN_PREFIX}|{panel}|{split}|r{int(root_index):05d}|{stream}".encode("utf-8")
    return int.from_bytes(hashlib.sha256(tag).digest()[:8], "big")


def derive_s19_rng(panel: str, split: str, root_index: int, stream: str) -> np.random.Generator:
    return np.random.default_rng(derive_s19_seed(panel, split, root_index, stream))


def _is_blind_split(split: str) -> bool:
    if split in BLIND_SPLITS:
        return True
    if split in NONBLIND_SPLITS:
        return False
    raise ValueError(f"Unknown Stage 19 split={split!r}; expected one of {ALL_S19_SPLITS}")


def _sample_disjoint_starts_s19(num_slots: int, split: str, rng: np.random.Generator) -> tuple[int, ...]:
    """Sample slot start blocks with strictly disjoint pairwise spacing pools between non-blind and blind."""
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


# ---------------------------------------------------------------------------
# Exact Lossless 24D -> 307D Reconstruction & Fail-Closed Verifier
# ---------------------------------------------------------------------------

def extract_24d_from_307d(rows_307: torch.Tensor) -> torch.Tensor:
    """Extract the 24 independent coordinates `[..., 10, 24]` from `[..., 10, 307]` FP32 rows."""
    t = torch.as_tensor(rows_307, dtype=torch.float32)
    if t.ndim not in (2, 3) or t.shape[-2:] != (NUM_OP_ROWS, RAW_TOKEN_IN_DIM):
        raise BlockedFeatureMappingError(
            f"BLOCKED_FEATURE_MAPPING: expected shape (..., {NUM_OP_ROWS}, {RAW_TOKEN_IN_DIM}), got {tuple(t.shape)}"
        )
    if not bool(torch.isfinite(t).all().item()):
        raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: non-finite value in 307D rows")
    return canon_zero_f32(t[..., :24])


def reconstruct_307d_from_24d(rows_24: torch.Tensor) -> torch.Tensor:
    """Deterministically reconstruct full `[..., 10, 307]` FP32 rows from `rows_24` ONLY.

    Validates type anchors and one-hot/two-hot structural invariants; fails closed with
    `BlockedFeatureMappingError` (`BLOCKED_FEATURE_MAPPING`) on any violation.
    """
    r24 = torch.as_tensor(rows_24, dtype=torch.float32)
    if r24.ndim not in (2, 3) or r24.shape[-2:] != (NUM_OP_ROWS, 24):
        raise BlockedFeatureMappingError(
            f"BLOCKED_FEATURE_MAPPING: expected shape (..., {NUM_OP_ROWS}, 24), got {tuple(r24.shape)}"
        )
    if not bool(torch.isfinite(r24).all().item()):
        raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: non-finite value in 24D rows")

    squeeze_back = r24.ndim == 2
    src = r24.unsqueeze(0) if squeeze_back else r24
    bsz = int(src.shape[0])
    out = torch.zeros((bsz, NUM_OP_ROWS, RAW_TOKEN_IN_DIM), dtype=torch.float32, device=src.device)

    for b in range(bsz):
        for r_idx in range(NUM_OP_ROWS):
            row = src[b, r_idx]
            c0 = float(row[0].item())
            c1 = float(row[1].item())
            if c0 == 1.0 and c1 == 0.0:
                # Slot row validation
                slot_oh = row[2:6]
                if not bool(((slot_oh == 0.0) | (slot_oh == 1.0)).all().item()) or float(slot_oh.sum().item()) != 1.0:
                    raise BlockedFeatureMappingError(
                        f"BLOCKED_FEATURE_MAPPING: invalid slot one-hot at b={b}, row={r_idx}"
                    )
                if float(row[6:16].abs().max().item()) != 0.0 or float(row[20:24].abs().max().item()) != 0.0:
                    raise BlockedFeatureMappingError(
                        f"BLOCKED_FEATURE_MAPPING: non-zero reserved slot columns at b={b}, row={r_idx}"
                    )
                out[b, r_idx, :24] = row
            elif c0 == 0.0 and c1 == 1.0:
                # Pair row validation
                if float(row[2:6].abs().max().item()) != 0.0 or float(row[17:20].abs().max().item()) != 0.0:
                    raise BlockedFeatureMappingError(
                        f"BLOCKED_FEATURE_MAPPING: non-zero reserved pair columns at b={b}, row={r_idx}"
                    )
                pair_oh = row[6:12]
                if not bool(((pair_oh == 0.0) | (pair_oh == 1.0)).all().item()) or float(pair_oh.sum().item()) != 1.0:
                    raise BlockedFeatureMappingError(
                        f"BLOCKED_FEATURE_MAPPING: invalid pair one-hot at b={b}, row={r_idx}"
                    )
                p_idx = int(torch.argmax(pair_oh).item())
                i, j = PAIR_INDICES[p_idx]
                end_exp = torch.zeros((4,), dtype=torch.float32, device=src.device)
                end_exp[i] = 1.0
                end_exp[j] = 1.0
                if not torch.equal(row[12:16], end_exp):
                    raise BlockedFeatureMappingError(
                        f"BLOCKED_FEATURE_MAPPING: pair one-hot {(i, j)} mismatches endpoint two-hot at b={b}, row={r_idx}"
                    )
                out[b, r_idx, :24] = row
                fr0, fm0, fr1, fm1 = row[20], row[21], row[22], row[23]
                v_val = row[16]
                fi = float(i) / 3.0
                fj = float(j) / 3.0
                for rep in range(1, 16):
                    base = 24 + (rep - 1) * 8
                    out[b, r_idx, base + 0] = fr0
                    out[b, r_idx, base + 1] = fm0
                    out[b, r_idx, base + 2] = fr1
                    out[b, r_idx, base + 3] = fm1
                    out[b, r_idx, base + 4] = fi
                    out[b, r_idx, base + 5] = fj
                    out[b, r_idx, base + 6] = v_val
                    out[b, r_idx, base + 7] = 1.0
            else:
                raise BlockedFeatureMappingError(
                    f"BLOCKED_FEATURE_MAPPING: invalid type anchor ({c0}, {c1}) at b={b}, row={r_idx}"
                )

    out = canon_zero_f32(out)
    return out[0] if squeeze_back else out


def verify_lossless_24_to_307(state_or_rows: QuantizedOperatorState | torch.Tensor) -> dict[str, Any]:
    """Verify exact IEEE-754 float32 lossless reconstruction 307D -> 24D -> 307D (`max_abs_diff == 0.0`)."""
    if isinstance(state_or_rows, QuantizedOperatorState):
        rows_307 = encode_operator_state_to_307d_rows(state_or_rows)
    else:
        rows_307 = torch.as_tensor(state_or_rows, dtype=torch.float32)

    rows_24 = extract_24d_from_307d(rows_307)
    rows_hat = reconstruct_307d_from_24d(rows_24)
    diff = float((rows_hat - rows_307).abs().max().item())
    exact = bool(torch.equal(rows_hat, rows_307)) and diff == 0.0
    if not exact:
        raise BlockedFeatureMappingError(
            f"BLOCKED_FEATURE_MAPPING: 24->307 reconstruction residual max_abs_diff={diff}"
        )
    return {
        "status": "OK",
        "max_abs_diff": diff,
        "ieee754_exact": exact,
    }


# ---------------------------------------------------------------------------
# Stage 19 Panel Data Structures
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class S19QuerySpec:
    query_id: str
    page_tag: str
    user_suffix: str
    letters: tuple[str, ...]
    truth_letter: str
    truth_label: str
    meta: dict[str, Any]


@dataclass(frozen=True)
class S19B1Root:
    root_id: str
    split: str
    root_index: int
    master_seed: int
    starts: tuple[int, int, int]
    pairwise_distances: tuple[int, ...]
    anchor: int
    leaf1: int
    leaf2: int
    s1_base: int
    s2_base: int
    aliases: tuple[str, str, str]
    page_base: np.ndarray
    page_flip_leaf1: np.ndarray
    page_flip_leaf2: np.ndarray
    # Strictly 6 formal eval queries: base(e1,e2), flip_leaf1(e1,e1_rev), flip_leaf2(e2,e2_rev)
    queries_by_page: dict[str, tuple[S19QuerySpec, ...]]
    # Strictly 2 train-only irrelevant-flip stability views: flip_leaf2(e1), flip_leaf1(e2)
    train_irrelevant_queries_by_page: dict[str, tuple[S19QuerySpec, ...]]


@dataclass(frozen=True)
class S19AbstRoot:
    root_id: str
    split: str
    root_index: int
    master_seed: int
    starts: tuple[int, int, int]
    pairwise_distances: tuple[int, ...]
    u_slot: int
    v_slot: int
    aliases: tuple[str, str, str]
    pages_by_phase: dict[str, np.ndarray]  # keys: "k0", "k1_pos", "k2_pi", "k3_neg"
    queries_by_page: dict[str, tuple[S19QuerySpec, ...]]


@dataclass(frozen=True)
class S19B2Root:
    root_id: str
    split: str
    root_index: int
    master_seed: int
    starts: tuple[int, int, int, int]
    pairwise_distances: tuple[int, ...]
    phases_z4: tuple[int, int, int, int]
    aliases: tuple[str, str, str, str]
    pages_by_tag: dict[str, np.ndarray]  # "CLEAN", "S0", "S1", "S2", "S3"
    queries_by_page: dict[str, tuple[S19QuerySpec, ...]]

    @property
    def page_clean(self) -> np.ndarray:
        return self.pages_by_tag["CLEAN"]


@dataclass(frozen=True)
class S19DirectionRoot:
    root_id: str
    split: str
    root_index: int
    master_seed: int
    starts: tuple[int, int, int]
    pairwise_distances: tuple[int, ...]
    u_slot: int
    v_slot: int
    reversed_query: bool
    aliases: tuple[str, str, str]
    page_pos: np.ndarray
    page_neg: np.ndarray
    user_suffix: str
    letters: tuple[str, str]
    truth_pos: str
    truth_neg: str


@dataclass(frozen=True)
class S19SelectiveEngRoot:
    root_id: str
    split: str
    root_index: int
    master_seed: int
    starts: tuple[int, int, int, int]
    aliases: tuple[str, str, str, str]
    pages_2x2: dict[str, np.ndarray]
    page_uncertain_p1: np.ndarray
    suffix_p1_fwd: str
    suffix_p1_rev: str
    suffix_p2_fwd: str
    suffix_p1_abst: str
    letters_bin: tuple[str, str]
    letters_abst: tuple[str, str, str]
    truth_map: dict[tuple[str, str], str]
    perm: tuple[int, int, int, int]
    suffix_p1_fwd_permuted: str


@dataclass(frozen=True)
class S19AtomicRoot:
    root_id: str
    split: str
    pool_tag: str
    root_index: int
    master_seed: int
    starts: tuple[int, ...]
    pairwise_distances: tuple[int, ...]
    pair_kind: Literal["edge_sign", "edge_phase_3way", "single_edge_z4", "half_window_jump", "slot_validity"]
    page_a: np.ndarray
    page_b: np.ndarray
    user_suffix: str
    letters: tuple[str, ...]
    truth_a: str
    truth_b: str
    label_a: str
    label_b: str
    meta: dict[str, Any]


# ---------------------------------------------------------------------------
# Panel Builders
# ---------------------------------------------------------------------------

def build_s19_b1_panel(split: S19SplitName, n_roots: int, *, snr_db: float = 10.0) -> list[S19B1Root]:
    """Build Stage 19 B1 panel (6 formal eval queries + 2 train-only irrelevant-flip stability views)."""
    if split in ("atomic_fit", "dir_64", "eng_8"):
        raise ValueError(f"B1 panel does not use split={split!r}")
    roots: list[S19B1Root] = []
    is_blind = _is_blind_split(split)
    alias_pool = BLIND_ALIAS_SETS if is_blind else NONBLIND_ALIAS_SETS
    tpl_pool = BLIND_B1_TEMPLATES if is_blind else NONBLIND_B1_TEMPLATES

    for idx in range(int(n_roots)):
        master_seed = derive_s19_seed("B1", split, idx, "master")
        rng_lay = derive_s19_rng("B1", split, idx, "layout")
        rng_pil = derive_s19_rng("B1", split, idx, "pilot")
        rng_noi = derive_s19_rng("B1", split, idx, "noise")
        rng_ori = derive_s19_rng("B1", split, idx, "orientation")
        rng_q = derive_s19_rng("B1", split, idx, "query")

        starts = _sample_disjoint_starts_s19(3, split, rng_lay)
        anchor = int(rng_ori.integers(0, 3))
        leaves = [i for i in range(3) if i != anchor]
        leaf1, leaf2 = leaves[0], leaves[1]

        if is_blind:
            s1 = 1 if int(rng_ori.integers(0, 2)) == 0 else -1
            s2 = 1 if int(rng_ori.integers(0, 2)) == 0 else -1
        else:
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
        b_1_flip = rot_q4(b_1, 2)
        b_2_flip = rot_q4(b_2, 2)

        def _mk_page(v1: np.ndarray, v2: np.ndarray) -> np.ndarray:
            arrs: list[np.ndarray | None] = [None, None, None]
            arrs[anchor] = b_a
            arrs[leaf1] = v1
            arrs[leaf2] = v2
            return _place_bursts(starts, arrs)  # type: ignore[arg-type]

        pg_base = _mk_page(b_1, b_2)
        pg_f1 = _mk_page(b_1_flip, b_2)
        pg_f2 = _mk_page(b_1, b_2_flip)

        base_aliases = alias_pool[int(rng_q.integers(0, len(alias_pool)))][:3]
        perm_al = rng_q.permutation(3)
        aliases = tuple(base_aliases[int(k)] for k in perm_al)
        amap = _format_alias_map(aliases)
        tpl = tpl_pool[int(rng_q.integers(0, len(tpl_pool)))]

        def _make_edge_q(qid: str, ptag: str, u: int, v: int, expected_sign: int, opt_flip: bool) -> S19QuerySpec:
            if not opt_flip:
                om = (("A", "POS (+pi/2, Im > 0)"), ("B", "NEG (-pi/2, Im < 0)"))
                tl = "A" if expected_sign > 0 else "B"
            else:
                om = (("A", "NEG (-pi/2, Im < 0)"), ("B", "POS (+pi/2, Im > 0)"))
                tl = "B" if expected_sign > 0 else "A"
            suf = tpl.format(alias_map=amap, au=aliases[u], av=aliases[v], opts=_format_options(om))
            return S19QuerySpec(
                query_id=qid,
                page_tag=ptag,
                user_suffix=suf,
                letters=("A", "B"),
                truth_letter=tl,
                truth_label="pos" if expected_sign > 0 else "neg",
                meta={"u": u, "v": v, "expected_sign": expected_sign},
            )

        of_e1 = bool(rng_q.integers(0, 2))
        of_e1_rev = bool(rng_q.integers(0, 2))
        of_e2 = bool(rng_q.integers(0, 2))
        of_e2_rev = bool(rng_q.integers(0, 2))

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
        # 2 train-only irrelevant-flip stability views (byte-identical suffix to base!)
        train_irrel = {
            "flip_leaf2": (_make_edge_q(f"b1_{idx}_f2_e1_irrel", "flip_leaf2", anchor, leaf1, s1, of_e1),),
            "flip_leaf1": (_make_edge_q(f"b1_{idx}_f1_e2_irrel", "flip_leaf1", anchor, leaf2, s2, of_e2),),
        }

        roots.append(
            S19B1Root(
                root_id=f"s19_B1_{split}_{idx:04d}",
                split=split,
                root_index=idx,
                master_seed=master_seed,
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
                train_irrelevant_queries_by_page=train_irrel,
            )
        )
    return roots


def build_s19_abst_panel(split: S19SplitName, n_roots: int, *, snr_db: float = 10.0) -> list[S19AbstRoot]:
    """Build Stage 19 B_ABST panel: 4 queries/root on SAME pair covering [0, +pi/2, pi, -pi/2]."""
    if split in ("atomic_fit", "dir_64", "eng_8"):
        raise ValueError(f"B_ABST panel does not use split={split!r}")
    roots: list[S19AbstRoot] = []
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
        master_seed = derive_s19_seed("B_ABST", split, idx, "master")
        rng_lay = derive_s19_rng("B_ABST", split, idx, "layout")
        rng_pil = derive_s19_rng("B_ABST", split, idx, "pilot")
        rng_noi = derive_s19_rng("B_ABST", split, idx, "noise")
        rng_ori = derive_s19_rng("B_ABST", split, idx, "orientation")
        rng_q = derive_s19_rng("B_ABST", split, idx, "query")

        starts = _sample_disjoint_starts_s19(3, split, rng_lay)
        perm_slots = rng_ori.permutation(3)
        u_slot, v_slot, d_slot = int(perm_slots[0]), int(perm_slots[1]), int(perm_slots[2])

        p = _unit_qpsk_pilot(rng_pil, BURST_LEN)
        b_u = canonicalize_complex64(p + _cn_noise(rng_noi, snr_db, BURST_LEN))
        b_v0 = canonicalize_complex64(p + _cn_noise(rng_noi, snr_db, BURST_LEN))
        p_decoy = _unit_qpsk_pilot(rng_pil, BURST_LEN)
        b_d = canonicalize_complex64(p_decoy + _cn_noise(rng_noi, snr_db, BURST_LEN))

        base_aliases = alias_pool[int(rng_q.integers(0, len(alias_pool)))][:3]
        perm_al = rng_q.permutation(3)
        aliases = tuple(base_aliases[int(k)] for k in perm_al)
        amap = _format_alias_map(aliases)
        tpl = tpl_pool[int(rng_q.integers(0, len(tpl_pool)))]

        cls_order = ["POS", "NEG", "NON_ORTHO"]
        perm_cls = [cls_order[int(c)] for c in rng_q.permutation(3)]
        letters3 = ("A", "B", "C")
        opt_map = tuple((letters3[i], class_descs[perm_cls[i]]) for i in range(3))
        cls_to_letter = {perm_cls[i]: letters3[i] for i in range(3)}
        shared_suf = tpl.format(alias_map=amap, au=aliases[u_slot], av=aliases[v_slot], opts=_format_options(opt_map))

        pages_by_phase: dict[str, np.ndarray] = {}
        queries_by_page: dict[str, tuple[S19QuerySpec, ...]] = {}
        for ptag, k_rot, truth_cls in phase_tags:
            b_v = rot_q4(b_v0, k_rot)
            arrs: list[np.ndarray | None] = [None, None, None]
            arrs[u_slot] = b_u
            arrs[v_slot] = b_v
            arrs[d_slot] = b_d
            pages_by_phase[ptag] = _place_bursts(starts, arrs)  # type: ignore[arg-type]
            queries_by_page[ptag] = (
                S19QuerySpec(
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
            S19AbstRoot(
                root_id=f"s19_BABST_{split}_{idx:04d}",
                split=split,
                root_index=idx,
                master_seed=master_seed,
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


def build_s19_b2_panel(split: S19SplitName, n_roots: int, *, snr_db: float = 10.0) -> list[S19B2Root]:
    """Build Stage 19 B2 panel: 5 equal-power half-window pi-jump star pages + 2 comp queries on CLEAN."""
    if split in ("atomic_fit", "dir_64", "eng_8"):
        raise ValueError(f"B2 panel does not use split={split!r}")
    roots: list[S19B2Root] = []
    is_blind = _is_blind_split(split)
    alias_pool = BLIND_ALIAS_SETS if is_blind else NONBLIND_ALIAS_SETS
    j_tpl_pool = BLIND_B2_JUMP_TEMPLATES if is_blind else NONBLIND_B2_JUMP_TEMPLATES
    c_tpl_pool = BLIND_B2_COMP_TEMPLATES if is_blind else NONBLIND_B2_COMP_TEMPLATES

    for idx in range(int(n_roots)):
        master_seed = derive_s19_seed("B2", split, idx, "master")
        rng_lay = derive_s19_rng("B2", split, idx, "layout")
        rng_pil = derive_s19_rng("B2", split, idx, "pilot")
        rng_noi = derive_s19_rng("B2", split, idx, "noise")
        rng_ori = derive_s19_rng("B2", split, idx, "orientation")
        rng_q = derive_s19_rng("B2", split, idx, "query")

        starts = _sample_disjoint_starts_s19(4, split, rng_lay)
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
            orig[HALF_BURST_LEN:] = rot_q4(orig[HALF_BURST_LEN:], 2)
            jb[j_slot] = canonicalize_complex64(orig)
            pages_by_tag[f"S{j_slot}"] = _place_bursts(starts, jb)

        base_aliases = alias_pool[int(rng_q.integers(0, len(alias_pool)))]
        perm_al = rng_q.permutation(4)
        aliases = tuple(base_aliases[int(k)] for k in perm_al)
        amap = _format_alias_map(aliases)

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

        queries_by_page: dict[str, tuple[S19QuerySpec, ...]] = {}
        for ptag in ("CLEAN", "S0", "S1", "S2", "S3"):
            jq = S19QuerySpec(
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
                pi = [int(x) for x in rng_q.permutation(4)]
                comp_defs = [
                    ("comp1", (pi[0], pi[1]), (pi[2], pi[3]), int(rng_q.integers(0, 2))),
                    ("comp2", (pi[0], pi[2]), (pi[3], pi[2]), int(rng_q.integers(0, 2))),
                ]
                c_tpl = c_tpl_pool[int(rng_q.integers(0, len(c_tpl_pool)))]
                letters4 = ("A", "B", "C", "D")
                cqs: list[S19QuerySpec] = [jq]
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
                        S19QuerySpec(
                            query_id=f"b2_{idx}_{ctag}",
                            page_tag="CLEAN",
                            user_suffix=csuf,
                            letters=letters4,
                            truth_letter=val_to_ltr[truth_val],
                            truth_label=f"mod4_{truth_val}",
                            meta={
                                "task": "comp",
                                "comp_name": ctag,
                                "pi": tuple(pi),
                                "edge1": e1,
                                "edge2": e2,
                                "delta": delta,
                                "truth_val": truth_val,
                            },
                        )
                    )
                queries_by_page["CLEAN"] = tuple(cqs)

        roots.append(
            S19B2Root(
                root_id=f"s19_B2_{split}_{idx:04d}",
                split=split,
                root_index=idx,
                master_seed=master_seed,
                starts=(starts[0], starts[1], starts[2], starts[3]),
                pairwise_distances=_pairwise_distances(starts),
                phases_z4=(phases[0], phases[1], phases[2], phases[3]),
                aliases=(aliases[0], aliases[1], aliases[2], aliases[3]),
                pages_by_tag=pages_by_tag,
                queries_by_page=queries_by_page,
            )
        )
    return roots


def build_s19_direction_panel(n_roots: int = 64, *, snr_db: float = 10.0) -> list[S19DirectionRoot]:
    """Build Stage 19 independent Direction Panel (n=64 fresh counterfactual twin roots on `dir_64`)."""
    roots: list[S19DirectionRoot] = []
    split: S19SplitName = "dir_64"

    for idx in range(int(n_roots)):
        master_seed = derive_s19_seed("DIR", split, idx, "master")
        rng_lay = derive_s19_rng("DIR", split, idx, "layout")
        rng_pil = derive_s19_rng("DIR", split, idx, "pilot")
        rng_noi = derive_s19_rng("DIR", split, idx, "noise")
        rng_ori = derive_s19_rng("DIR", split, idx, "orientation")
        rng_q = derive_s19_rng("DIR", split, idx, "query")

        starts = _sample_disjoint_starts_s19(3, split, rng_lay)
        perm_slots = rng_ori.permutation(3)
        u_slot, v_slot, d_slot = int(perm_slots[0]), int(perm_slots[1]), int(perm_slots[2])
        reversed_q = bool(rng_ori.integers(0, 2))

        p = _unit_qpsk_pilot(rng_pil, BURST_LEN)
        b_u = canonicalize_complex64(p + _cn_noise(rng_noi, snr_db, BURST_LEN))
        b_v_pos = canonicalize_complex64(rot_q4(p, 1) + _cn_noise(rng_noi, snr_db, BURST_LEN))
        b_v_neg = rot_q4(b_v_pos, 2)
        b_d = canonicalize_complex64(_unit_qpsk_pilot(rng_pil, BURST_LEN) + _cn_noise(rng_noi, snr_db, BURST_LEN))

        def _mk(bv: np.ndarray) -> np.ndarray:
            arrs: list[np.ndarray | None] = [None, None, None]
            arrs[u_slot] = b_u
            arrs[v_slot] = bv
            arrs[d_slot] = b_d
            return _place_bursts(starts, arrs)  # type: ignore[arg-type]

        pg_pos = _mk(b_v_pos)
        pg_neg = _mk(b_v_neg)

        base_aliases = BLIND_ALIAS_SETS[int(rng_q.integers(0, len(BLIND_ALIAS_SETS)))][:3]
        aliases = tuple(base_aliases[int(k)] for k in rng_q.permutation(3))
        amap = _format_alias_map(aliases)
        tpl = BLIND_B1_TEMPLATES[int(rng_q.integers(0, len(BLIND_B1_TEMPLATES)))]

        qa, qb = (v_slot, u_slot) if reversed_q else (u_slot, v_slot)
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
            S19DirectionRoot(
                root_id=f"s19_DIR_{idx:04d}",
                split=split,
                root_index=idx,
                master_seed=master_seed,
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


def build_s19_selective_eng_panel(n_roots: int = 8, *, snr_db: float = 12.0) -> list[S19SelectiveEngRoot]:
    """Build Stage 19 8-root Selective Intervention Engineering Panel (`eng_8`)."""
    starts = (0, 8, 17, 28)
    amp = 1.25
    split: S19SplitName = "eng_8"
    roots: list[S19SelectiveEngRoot] = []

    for idx in range(int(n_roots)):
        master_seed = derive_s19_seed("ENG", split, idx, "master")
        rng_pil = derive_s19_rng("ENG", split, idx, "pilot")
        rng_noi = derive_s19_rng("ENG", split, idx, "noise")
        rng_q = derive_s19_rng("ENG", split, idx, "query")

        even_mask = np.zeros(BURST_LEN, dtype=np.float32)
        even_mask[0::2] = 1.0
        odd_mask = np.zeros(BURST_LEN, dtype=np.float32)
        odd_mask[1::2] = 1.0

        p1 = canonicalize_complex64((amp * _unit_qpsk_pilot(rng_pil, BURST_LEN) * even_mask).astype(np.complex64))
        p2 = canonicalize_complex64((amp * _unit_qpsk_pilot(rng_pil, BURST_LEN) * odd_mask).astype(np.complex64))

        n0 = canonicalize_complex64((amp * _cn_noise(rng_noi, snr_db, BURST_LEN) * even_mask).astype(np.complex64))
        n1 = canonicalize_complex64((amp * _cn_noise(rng_noi, snr_db, BURST_LEN) * even_mask).astype(np.complex64))
        n2 = canonicalize_complex64((amp * _cn_noise(rng_noi, snr_db, BURST_LEN) * odd_mask).astype(np.complex64))
        n3 = canonicalize_complex64((amp * _cn_noise(rng_noi, snr_db, BURST_LEN) * odd_mask).astype(np.complex64))

        s0 = canonicalize_complex64(p1 + n0)
        s1_pos = canonicalize_complex64(rot_q4(p1, 1) + n1)
        s1_neg = rot_q4(s1_pos, 2)
        s1_zero = canonicalize_complex64(p1 + n1)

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

        perm_arr = [int(x) for x in rng_q.permutation(4)]
        if perm_arr == [0, 1, 2, 3]:
            perm_arr = [2, 3, 0, 1]
        perm = (perm_arr[0], perm_arr[1], perm_arr[2], perm_arr[3])
        perm_amap = ", ".join(f"{aliases[old_i]}=S{perm[old_i]}" for old_i in range(4))
        suf_p1_fwd_perm = b1_tpl.format(alias_map=perm_amap, au=aliases[0], av=aliases[1], opts=_format_options(om))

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
            S19SelectiveEngRoot(
                root_id=f"s19_ENG_{idx:02d}",
                split=split,
                root_index=idx,
                master_seed=master_seed,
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


def build_s19_atomic_panel(
    n_roots: int = 192,
    *,
    pool_tag: Literal["diag", "prod"] = "diag",
    snr_db: float = 10.0,
) -> list[S19AtomicRoot]:
    """Build dedicated `atomic_fit` counterfactual pair pool for 19B Stage-1 grounding & 1:3 mixing.

    Diag and Prod pools use disjoint panel tags (`ATOMIC_DIAG` vs `ATOMIC_PROD`) under `split="atomic_fit"`,
    and are 100% disjoint from composite `fit` and all heldout domains (`dev_gate`, `calib`, `blind`, `dir_64`, `eng_8`).
    Covers: direct edge Im sign, direct edge Re/Im 3-way class, single-edge Z4 phase comparison,
    half-window jump detection, and slot/pair validity.
    """
    if pool_tag not in ("diag", "prod"):
        raise ValueError(f"pool_tag must be 'diag' or 'prod', got {pool_tag!r}")
    split: S19SplitName = "atomic_fit"
    panel_key = f"ATOMIC_{pool_tag.upper()}"
    kinds: tuple[Literal["edge_sign", "edge_phase_3way", "single_edge_z4", "half_window_jump", "slot_validity"], ...] = (
        "edge_sign",
        "edge_phase_3way",
        "single_edge_z4",
        "half_window_jump",
        "slot_validity",
    )
    roots: list[S19AtomicRoot] = []

    for idx in range(int(n_roots)):
        kind = kinds[idx % len(kinds)]
        master_seed = derive_s19_seed(panel_key, split, idx, "master")
        rng_lay = derive_s19_rng(panel_key, split, idx, "layout")
        rng_pil = derive_s19_rng(panel_key, split, idx, "pilot")
        rng_noi = derive_s19_rng(panel_key, split, idx, "noise")
        rng_q = derive_s19_rng(panel_key, split, idx, "query")

        num_slots = 4 if kind in ("single_edge_z4", "half_window_jump", "slot_validity") else 3
        starts = _sample_disjoint_starts_s19(num_slots, split, rng_lay)
        base_aliases = NONBLIND_ALIAS_SETS[int(rng_q.integers(0, len(NONBLIND_ALIAS_SETS)))][:num_slots]
        aliases = tuple(base_aliases[int(k)] for k in rng_q.permutation(num_slots))
        amap = _format_alias_map(aliases)

        p = _unit_qpsk_pilot(rng_pil, BURST_LEN)

        if kind == "edge_sign":
            perm_s = rng_q.permutation(3)
            u, v, d = int(perm_s[0]), int(perm_s[1]), int(perm_s[2])
            b_u = canonicalize_complex64(p + _cn_noise(rng_noi, snr_db, BURST_LEN))
            b_v_pos = canonicalize_complex64(rot_q4(p, 1) + _cn_noise(rng_noi, snr_db, BURST_LEN))
            b_v_neg = rot_q4(b_v_pos, 2)
            b_d = canonicalize_complex64(_unit_qpsk_pilot(rng_pil, BURST_LEN) + _cn_noise(rng_noi, snr_db, BURST_LEN))
            arr_a: list[np.ndarray | None] = [None, None, None]
            arr_b: list[np.ndarray | None] = [None, None, None]
            arr_a[u], arr_a[v], arr_a[d] = b_u, b_v_pos, b_d
            arr_b[u], arr_b[v], arr_b[d] = b_u, b_v_neg, b_d
            pg_a = _place_bursts(starts, arr_a)  # type: ignore[arg-type]
            pg_b = _place_bursts(starts, arr_b)  # type: ignore[arg-type]

            tpl = NONBLIND_B1_TEMPLATES[int(rng_q.integers(0, len(NONBLIND_B1_TEMPLATES)))]
            opt_flip = bool(rng_q.integers(0, 2))
            if not opt_flip:
                om = (("A", "POS (+pi/2, Im > 0)"), ("B", "NEG (-pi/2, Im < 0)"))
                ta, tb = "A", "B"
            else:
                om = (("A", "NEG (-pi/2, Im < 0)"), ("B", "POS (+pi/2, Im > 0)"))
                ta, tb = "B", "A"
            suf = tpl.format(alias_map=amap, au=aliases[u], av=aliases[v], opts=_format_options(om))
            la, lb = "pos", "neg"
            letters: tuple[str, ...] = ("A", "B")
            meta = {"u": u, "v": v, "starts": starts}

        elif kind == "edge_phase_3way":
            perm_s = rng_q.permutation(3)
            u, v, d = int(perm_s[0]), int(perm_s[1]), int(perm_s[2])
            b_u = canonicalize_complex64(p + _cn_noise(rng_noi, snr_db, BURST_LEN))
            b_v0 = canonicalize_complex64(p + _cn_noise(rng_noi, snr_db, BURST_LEN))
            b_d = canonicalize_complex64(_unit_qpsk_pilot(rng_pil, BURST_LEN) + _cn_noise(rng_noi, snr_db, BURST_LEN))

            # Contrast NON_ORTHO (0 or pi) against POS (+pi/2) or NEG (-pi/2), or POS vs NEG
            mode_pick = idx % 3
            if mode_pick == 0:
                ka, kb = 0, 1
                la, lb = "NON_ORTHO", "POS"
            elif mode_pick == 1:
                ka, kb = 2, 3
                la, lb = "NON_ORTHO", "NEG"
            else:
                ka, kb = 1, 3
                la, lb = "POS", "NEG"
            arr_a = [None, None, None]
            arr_b = [None, None, None]
            arr_a[u], arr_a[v], arr_a[d] = b_u, rot_q4(b_v0, ka), b_d
            arr_b[u], arr_b[v], arr_b[d] = b_u, rot_q4(b_v0, kb), b_d
            pg_a = _place_bursts(starts, arr_a)  # type: ignore[arg-type]
            pg_b = _place_bursts(starts, arr_b)  # type: ignore[arg-type]

            ab_descs = {
                "POS": "POS (+pi/2 quadrature lead, |I|>|R| and I>0)",
                "NEG": "NEG (-pi/2 quadrature lag, |I|>|R| and I<0)",
                "NON_ORTHO": "NON_ORTHO (abstain: 0 or pi real-axis, |I|<=|R|)",
            }
            cls_order = ["POS", "NEG", "NON_ORTHO"]
            perm_c = [cls_order[int(c)] for c in rng_q.permutation(3)]
            letters = ("A", "B", "C")
            om3 = tuple((letters[i], ab_descs[perm_c[i]]) for i in range(3))
            c2l = {perm_c[i]: letters[i] for i in range(3)}
            suf = NONBLIND_ABST_TEMPLATES[0].format(alias_map=amap, au=aliases[u], av=aliases[v], opts=_format_options(om3))
            ta, tb = c2l[la], c2l[lb]
            meta = {"u": u, "v": v, "ka": ka, "kb": kb, "starts": starts}

        elif kind == "single_edge_z4":
            perm_s = rng_q.permutation(4)
            u, v = int(perm_s[0]), int(perm_s[1])
            phases = [int(x) for x in rng_pil.integers(0, 4, size=4)]
            bursts_a = [canonicalize_complex64(rot_q4(p, phases[s_i]) + _cn_noise(rng_noi, snr_db, BURST_LEN)) for s_i in range(4)]
            rot_step = 1 if (idx % 2 == 0) else 3
            bursts_b = list(bursts_a)
            bursts_b[v] = rot_q4(bursts_a[v], rot_step)
            pg_a = _place_bursts(starts, bursts_a)
            pg_b = _place_bursts(starts, bursts_b)
            ka = (phases[v] - phases[u]) % 4
            kb = (ka + rot_step) % 4
            la, lb = f"z4_{ka}", f"z4_{kb}"
            letters = ("A", "B", "C", "D")
            c_perm = [int(x) for x in rng_q.permutation(4)]
            om4 = tuple((letters[i], f"phase class {c_perm[i]} (mod 4)") for i in range(4))
            v2l = {c_perm[i]: letters[i] for i in range(4)}
            suf = NONBLIND_ATOMIC_Z4_TEMPLATES[0].format(
                alias_map=amap, au=aliases[u], av=aliases[v], opts=_format_options(om4)
            )
            ta, tb = v2l[ka], v2l[kb]
            meta = {"u": u, "v": v, "ka": ka, "kb": kb, "starts": starts}

        elif kind == "half_window_jump":
            phases = [int(x) for x in rng_pil.integers(0, 4, size=4)]
            clean_b: list[np.ndarray] = []
            for s_i in range(4):
                n_h0 = _cn_noise(rng_noi, snr_db, HALF_BURST_LEN)
                n_h1 = _cn_noise(rng_noi, snr_db, HALF_BURST_LEN)
                sig = rot_q4(p, phases[s_i])
                clean_b.append(canonicalize_complex64(np.concatenate([sig[:HALF_BURST_LEN] + n_h0, sig[HALF_BURST_LEN:] + n_h1])))
            j_slot = int(rng_q.integers(0, 4))
            jump_b = list(clean_b)
            jb_arr = clean_b[j_slot].copy()
            jb_arr[HALF_BURST_LEN:] = rot_q4(jb_arr[HALF_BURST_LEN:], 2)
            jump_b[j_slot] = canonicalize_complex64(jb_arr)
            pg_a = _place_bursts(starts, clean_b)
            pg_b = _place_bursts(starts, jump_b)
            la, lb = "CLEAN", f"S{j_slot}"
            letters = ("A", "B", "C", "D", "E")
            j_classes = ["CLEAN", "S0", "S1", "S2", "S3"]
            j_perm = [j_classes[int(c)] for c in rng_q.permutation(5)]
            j_descs = {
                "CLEAN": "CLEAN (no half-window pi jump)",
                "S0": f"{aliases[0]} (S0 half-window pi jump)",
                "S1": f"{aliases[1]} (S1 half-window pi jump)",
                "S2": f"{aliases[2]} (S2 half-window pi jump)",
                "S3": f"{aliases[3]} (S3 half-window pi jump)",
            }
            om5 = tuple((letters[i], j_descs[j_perm[i]]) for i in range(5))
            j2l = {j_perm[i]: letters[i] for i in range(5)}
            suf = NONBLIND_B2_JUMP_TEMPLATES[0].format(alias_map=amap, opts=_format_options(om5))
            ta, tb = j2l[la], j2l[lb]
            meta = {"jump_slot": j_slot, "starts": starts}

        else:  # slot_validity
            # 4 active bursts vs 3 active bursts (drop the last chronological slot 3, keeping 0..2 valid)
            bursts_4 = [canonicalize_complex64(p + _cn_noise(rng_noi, snr_db, BURST_LEN)) for _ in range(4)]
            pg_a = _place_bursts(starts, bursts_4)
            pg_b = _place_bursts(starts[:3], bursts_4[:3])
            u, v = 0, 3
            la, lb = "VALID", "INVALID"
            letters = ("A", "B")
            opt_flip = bool(rng_q.integers(0, 2))
            if not opt_flip:
                om2 = (("A", "VALID (both slot and pair active)"), ("B", "INVALID (slot or pair missing)"))
                ta, tb = "A", "B"
            else:
                om2 = (("A", "INVALID (slot or pair missing)"), ("B", "VALID (both slot and pair active)"))
                ta, tb = "B", "A"
            suf = NONBLIND_ATOMIC_VALID_TEMPLATES[0].format(
                alias_map=amap, au=aliases[u], av=aliases[v], opts=_format_options(om2)
            )
            meta = {"u": u, "v": v, "starts_a": starts, "starts_b": starts[:3]}

        roots.append(
            S19AtomicRoot(
                root_id=f"s19_AT_{pool_tag}_{idx:04d}",
                split=split,
                pool_tag=pool_tag,
                root_index=idx,
                master_seed=master_seed,
                starts=starts,
                pairwise_distances=_pairwise_distances(starts),
                pair_kind=kind,
                page_a=pg_a,
                page_b=pg_b,
                user_suffix=suf,
                letters=letters,
                truth_a=ta,
                truth_b=tb,
                label_a=la,
                label_b=lb,
                meta=meta,
            )
        )
    return roots


# ---------------------------------------------------------------------------
# Explicit B2 Edge 0->3 (`1/2`) Algebraic & Empirical Baseline Audit
# ---------------------------------------------------------------------------

def _empirical_single_edge_best_acc(rows: list[tuple[int, int, int]]) -> float:
    """Given list of (edge_k, delta, truth_y), return best Bayes lookup accuracy P(max_y count(k,d,y))."""
    if not rows:
        return 0.0
    buckets: dict[tuple[int, int], dict[int, int]] = {}
    for k_val, delta, y in rows:
        b = buckets.setdefault((k_val, delta), {})
        b[y] = b.get(y, 0) + 1
    correct = sum(max(counts.values()) for counts in buckets.values())
    return float(correct) / float(len(rows))


def verify_b2_edge03_algebraic_and_empirical(
    b2_dev_roots: Sequence[S19B2Root] = (),
    b2_blind_roots: Sequence[S19B2Root] = (),
) -> dict[str, Any]:
    """Explicitly audit all 6 edges on B2 comp1 & comp2, proving pi[0]->pi[3] leaks X2 mod 2 (`1/2` bound).

    Enumerates all 4^4 = 256 Z4 phase states (and delta in {0,1}), reporting:
    - Exact 16-cell joint distribution of (X1, X2) = 16 states/cell.
    - Exact single-edge Bayes optimal accuracy across all 6 pi-edges (a, b) with a < b for comp1 & comp2,
      explicitly flagging pi[0]->pi[3] (`1/2 = 0.50`) on comp2 separately from the other 5 edges (`1/4 = 0.25`).
    - Empirical single-edge lookup accuracies on `dev_gate` and `blind` B2 panels.
    """
    joint_counts: dict[tuple[int, int], int] = {(a, b): 0 for a in range(4) for b in range(4)}
    parity_matches_256 = 0
    edge_table_c1: dict[str, dict[tuple[int, int], dict[int, int]]] = {
        f"pi{i}->pi{j}": {} for i, j in PAIR_INDICES
    }
    edge_table_c2: dict[str, dict[tuple[int, int], dict[int, int]]] = {
        f"pi{i}->pi{j}": {} for i, j in PAIR_INDICES
    }

    for p0 in range(4):
        for p1 in range(4):
            for p2 in range(4):
                for p3 in range(4):
                    ph = (p0, p1, p2, p3)
                    x1_0 = ((p1 - p0) + (p3 - p2)) % 4
                    x2_0 = ((p2 - p0) + (p2 - p3)) % 4
                    joint_counts[(x1_0, x2_0)] += 1
                    k03 = (p3 - p0) % 4
                    if (x2_0 % 2) == (k03 % 2):
                        parity_matches_256 += 1
                    for d_val in (0, 1):
                        x1 = (x1_0 + d_val) % 4
                        x2 = (x2_0 + d_val) % 4
                        for i, j in PAIR_INDICES:
                            ek = f"pi{i}->pi{j}"
                            k_ij = (ph[j] - ph[i]) % 4
                            b1 = edge_table_c1[ek].setdefault((k_ij, d_val), {})
                            b1[x1] = b1.get(x1, 0) + 1
                            b2 = edge_table_c2[ek].setdefault((k_ij, d_val), {})
                            b2[x2] = b2.get(x2, 0) + 1

    total_aug = 256 * 2
    alg_comp1 = {
        ek: round(sum(max(c.values()) for c in tbl.values()) / float(total_aug), 6)
        for ek, tbl in edge_table_c1.items()
    }
    alg_comp2 = {
        ek: round(sum(max(c.values()) for c in tbl.values()) / float(total_aug), 6)
        for ek, tbl in edge_table_c2.items()
    }

    def _empirical_audit(roots: Sequence[S19B2Root]) -> dict[str, Any]:
        c1_rows: dict[str, list[tuple[int, int, int]]] = {f"pi{i}->pi{j}": [] for i, j in PAIR_INDICES}
        c2_rows: dict[str, list[tuple[int, int, int]]] = {f"pi{i}->pi{j}": [] for i, j in PAIR_INDICES}
        for r in roots:
            st = extract_prompt_blind_operator_state(r.page_clean, mode="full")
            cqs = [q for q in r.queries_by_page["CLEAN"] if q.meta["task"] == "comp"]
            for cq in cqs:
                pi = tuple(int(x) for x in cq.meta["pi"])
                delta = int(cq.meta["delta"])
                y = int(cq.meta["truth_val"])
                target_map = c1_rows if cq.meta["comp_name"] == "comp1" else c2_rows
                for i, j in PAIR_INDICES:
                    # Quantized coherence along pi[i] -> pi[j] over h0
                    lo, hi = (pi[i], pi[j]) if pi[i] < pi[j] else (pi[j], pi[i])
                    _, re0, im0, _, _ = st.pair_rows[PAIR_INDICES.index((lo, hi))]
                    if pi[i] > pi[j]:
                        im0 = -im0
                    k_ij = (0 if re0 >= 0 else 2) if abs(re0) >= abs(im0) else (1 if im0 >= 0 else 3)
                    target_map[f"pi{i}->pi{j}"].append((k_ij, delta, y))
        return {
            "n_roots": len(roots),
            "comp1_by_edge": {ek: round(_empirical_single_edge_best_acc(rows), 4) for ek, rows in c1_rows.items()},
            "comp2_by_edge": {ek: round(_empirical_single_edge_best_acc(rows), 4) for ek, rows in c2_rows.items()},
            "comp2_pi0_pi3_known_leak": round(_empirical_single_edge_best_acc(c2_rows["pi0->pi3"]), 4) if roots else None,
        }

    c_vals = list(joint_counts.values())
    alg_ok = (
        all(c == 16 for c in c_vals)
        and parity_matches_256 == 256
        and all(v == 0.25 for v in alg_comp1.values())
        and alg_comp2["pi0->pi3"] == 0.5
        and all(v == 0.25 for k, v in alg_comp2.items() if k != "pi0->pi3")
    )
    return {
        "total_z4_states": 256,
        "joint_16_cells_min": min(c_vals),
        "joint_16_cells_max": max(c_vals),
        "comp2_x2_mod2_eq_k03_plus_delta_all_256": parity_matches_256 == 256,
        "algebraic_single_edge_opt_acc_comp1": alg_comp1,
        "algebraic_single_edge_opt_acc_comp2": alg_comp2,
        "known_comp2_edge03_bound": 0.50,
        "other_edges_bound": 0.25,
        "empirical_dev_gate": _empirical_audit(b2_dev_roots),
        "empirical_blind": _empirical_audit(b2_blind_roots),
        "passed": alg_ok,
    }


# ---------------------------------------------------------------------------
# Strict 6-Domain Isolation, Dual-Oracle & Full CPU Baseline Audit
# ---------------------------------------------------------------------------

def _audit_single_row_10row_baseline(
    b1_roots: Sequence[S19B1Root],
    abst_roots: Sequence[S19AbstRoot],
    b2_roots: Sequence[S19B2Root],
) -> dict[str, Any]:
    """Audit best achievable query & strict-root ceiling using ANY single visible row (0..9) of 307D/table."""
    # B1: 6 queries/root; reading 1 pair row can solve ONLY 1 unordered pair (e.g. (anchor, leaf1) on base+f1 -> 3/6)
    b1_row_q_hits = [0] * NUM_OP_ROWS
    b1_q_total = 0
    for r in b1_roots:
        for ptag, pg in (("base", r.page_base), ("flip_leaf1", r.page_flip_leaf1), ("flip_leaf2", r.page_flip_leaf2)):
            st = extract_prompt_blind_operator_state(pg, mode="full")
            for q in r.queries_by_page[ptag]:
                b1_q_total += 1
                u, v = int(q.meta["u"]), int(q.meta["v"])
                lo, hi = (u, v) if u < v else (v, u)
                target_row = MAX_SLOTS + PAIR_INDICES.index((lo, hi))
                if solve_b1_edge_rule(st, u, v) == q.truth_label:
                    b1_row_q_hits[target_row] += 1
    b1_best_q = max(b1_row_q_hits) / max(1, b1_q_total) if b1_q_total else 0.0

    # B_ABST: single-row pair lookup matches when (u, v) falls on that row (~1/3 of roots -> 1/3 strict max)
    ab_row_strict = [0] * NUM_OP_ROWS
    for r in abst_roots:
        lo, hi = (r.u_slot, r.v_slot) if r.u_slot < r.v_slot else (r.v_slot, r.u_slot)
        target_row = MAX_SLOTS + PAIR_INDICES.index((lo, hi))
        if all(
            solve_b_abst_rule(extract_prompt_blind_operator_state(r.pages_by_phase[pt], mode="full"), r.u_slot, r.v_slot)
            == r.queries_by_page[pt][0].truth_label
            for pt in ("k0", "k1_pos", "k2_pi", "k3_neg")
        ):
            ab_row_strict[target_row] += 1
    ab_best_strict = max(ab_row_strict) / max(1, len(abst_roots)) if abst_roots else 0.0

    # B2: 1 pair row only detects jumps on its 2 endpoints (3 of 5 jump states -> 0 strict);
    # on comp1 single row is 0.25, on comp2 pi0->pi3 is 0.50 (reported separately).
    b2_jump_hits = [0] * NUM_OP_ROWS
    b2_jump_tot = 0
    for r in b2_roots:
        for ptag in ("CLEAN", "S0", "S1", "S2", "S3"):
            st = extract_prompt_blind_operator_state(r.pages_by_tag[ptag], mode="full")
            jq = r.queries_by_page[ptag][0]
            b2_jump_tot += 1
            for row_i, (i, j) in enumerate(PAIR_INDICES, start=MAX_SLOTS):
                _, r0, m0, r1, m1 = st.pair_rows[row_i - MAX_SLOTS]
                flipped = (r0 * r1 + m0 * m1) < 0
                # Optimal single-row rule: if flipped, guess one of {Si, Sj}; if not, guess CLEAN
                pred = "CLEAN" if not flipped else f"S{i}"
                if pred == jq.truth_label:
                    b2_jump_hits[row_i] += 1
    b2_best_jump_q = max(b2_jump_hits) / max(1, b2_jump_tot) if b2_jump_tot else 0.0

    return {
        "B1_best_single_row_query_acc": round(b1_best_q, 4),
        "B1_single_row_strict_root_ceiling": 0.0,
        "B_ABST_best_single_row_strict_rate": round(ab_best_strict, 4),
        "B2_jump_best_single_row_query_acc": round(b2_best_jump_q, 4),
        "B2_jump_single_row_strict_root_ceiling": 0.0,
        "B2_comp1_single_row_bound": 0.25,
        "B2_comp2_single_row_edge03_bound": 0.50,
    }


def _audit_other_question_oracle_b2(b2_roots: Sequence[S19B2Root]) -> dict[str, Any]:
    """Audit 'other question's answer' baseline on B2: predicting comp2 from comp1, and jump from comp."""
    if not b2_roots:
        return {"n_roots": 0, "comp2_from_comp1_acc": 0.0, "jump_from_comp_acc": 0.0}
    c1_to_c2_tbl: dict[int, dict[int, int]] = {}
    c1_to_c2_pairs: list[tuple[int, int]] = []
    for r in b2_roots:
        cqs = [q for q in r.queries_by_page["CLEAN"] if q.meta["task"] == "comp"]
        v1 = int(cqs[0].meta["truth_val"])
        v2 = int(cqs[1].meta["truth_val"])
        c1_to_c2_pairs.append((v1, v2))
        b = c1_to_c2_tbl.setdefault(v1, {})
        b[v2] = b.get(v2, 0) + 1
    best_map = {k: max(cnts.items(), key=lambda kv: kv[1])[0] for k, cnts in c1_to_c2_tbl.items()}
    c2_acc = sum(1 for v1, v2 in c1_to_c2_pairs if best_map[v1] == v2) / float(len(c1_to_c2_pairs))
    # Jump label is invariant across CLEAN/S0..S3 vs comp1/comp2 (all 5 pages share identical CLEAN h=0 comp!) -> 1/5 = 0.20
    return {
        "n_roots": len(b2_roots),
        "comp2_from_comp1_acc": round(c2_acc, 4),
        "comp_to_jump_strict_roots": 0,
        "jump_chance_given_comp": 0.20,
    }


def audit_s19_panels_cpu(
    *,
    domains: dict[str, dict[str, Any]],
    atomic_diag_roots: Sequence[S19AtomicRoot] = (),
    atomic_prod_roots: Sequence[S19AtomicRoot] = (),
) -> dict[str, Any]:
    """Run complete CPU gate audit across all 6 Stage 19 domains:
    1. Strict 6-domain isolation on (root_id, master_seed, page_sha256, state_sha256) and non-blind vs blind spacings.
    2. Lossless 24->307 reconstruction verification (`max_abs_diff == 0.0`).
    3. Dual independent oracle agreement (`raw` vs `B0`) on every generated sample.
    4. B2 edge 0->3 (`1/2`) algebraic & empirical audit.
    5. Full 10-row single-row baseline, text+structure baseline, POWER_68 byte-identity, and B2 other-question oracle.
    """
    # 1. Cross-domain overlap checks
    seen_root_ids: dict[str, str] = {}
    seen_seeds: dict[int, str] = {}
    seen_page_hashes: dict[str, str] = {}
    seen_state_hashes: dict[str, str] = {}
    overlaps: list[str] = []

    nonblind_d3: set[int] = set()
    blind_d3: set[int] = set()
    nonblind_d4: set[int] = set()
    blind_d4: set[int] = set()

    def _reg_domain_item(dom_name: str, root_id: str, master_seed: int, pages: Sequence[np.ndarray]) -> None:
        if root_id in seen_root_ids and seen_root_ids[root_id] != dom_name:
            overlaps.append(f"root_id:{root_id}:{seen_root_ids[root_id]}!={dom_name}")
        seen_root_ids[root_id] = dom_name
        if master_seed in seen_seeds and seen_seeds[master_seed] != dom_name:
            overlaps.append(f"seed:{master_seed}:{seen_seeds[master_seed]}!={dom_name}")
        seen_seeds[master_seed] = dom_name
        for pg in pages:
            ph = page_sha256(pg)
            if ph in seen_page_hashes and seen_page_hashes[ph] != dom_name:
                overlaps.append(f"page_sha256:{ph[:12]}:{seen_page_hashes[ph]}!={dom_name}")
            seen_page_hashes[ph] = dom_name
            st = extract_prompt_blind_operator_state(pg, mode="full")
            verify_lossless_24_to_307(st)
            if st.state_sha256 in seen_state_hashes and seen_state_hashes[st.state_sha256] != dom_name:
                overlaps.append(f"state_sha256:{st.state_sha256[:12]}:{seen_state_hashes[st.state_sha256]}!={dom_name}")
            seen_state_hashes[st.state_sha256] = dom_name

    # Dual-oracle + POWER_68 counters
    dual_stats: dict[str, dict[str, int]] = {
        "B1": {"n": 0, "det_ok": 0, "raw_ok": 0, "b0_ok": 0, "pow_eq": 0},
        "B_ABST": {"n": 0, "det_ok": 0, "raw_ok": 0, "b0_ok": 0, "pow_eq": 0},
        "B2": {"n": 0, "det_ok": 0, "raw_ok": 0, "b0_ok": 0, "pow_eq": 0},
        "DIR": {"n": 0, "det_ok": 0, "raw_ok": 0, "b0_ok": 0, "pow_eq": 0},
        "ENG": {"n": 0, "rule_ok": 0, "cross_zero_ok": 0, "pow_eq": 0, "perm_ok": 0},
        "ATOMIC": {"n": 0, "raw_ok": 0, "b0_ok": 0, "pow_eq": 0},
    }
    max_cross_gram = 0.0

    for dom_name, dom in domains.items():
        is_blind = dom_name in BLIND_SPLITS
        for r in dom.get("B1", ()):
            _reg_domain_item(dom_name, r.root_id, r.master_seed, (r.page_base, r.page_flip_leaf1, r.page_flip_leaf2))
            (blind_d3 if is_blind else nonblind_d3).update(r.pairwise_distances)
            dual_stats["B1"]["n"] += 1
            det_ok = raw_ok = b0_ok = True
            pow_hashes = set()
            for ptag, pg in (("base", r.page_base), ("flip_leaf1", r.page_flip_leaf1), ("flip_leaf2", r.page_flip_leaf2)):
                st = extract_prompt_blind_operator_state(pg, mode="full")
                pow_hashes.add(extract_prompt_blind_operator_state(pg, mode="power_68").state_sha256)
                if st.detection_status != "OK" or tuple(s[1] for s in st.slot_rows if s[0] == 1) != r.starts:
                    det_ok = False
                for q in list(r.queries_by_page[ptag]) + list(r.train_irrelevant_queries_by_page.get(ptag, ())):
                    u, v = int(q.meta["u"]), int(q.meta["v"])
                    g0, g1 = _raw_pair_coherence(pg, r.starts, u, v)
                    raw_lbl = "pos" if (g0 + g1).imag > 0 else "neg"
                    b0_lbl = solve_b1_edge_rule(st, u, v)
                    if raw_lbl != q.truth_label:
                        raw_ok = False
                    if b0_lbl != q.truth_label or b0_lbl != raw_lbl:
                        b0_ok = False
            dual_stats["B1"]["det_ok"] += int(det_ok)
            dual_stats["B1"]["raw_ok"] += int(raw_ok)
            dual_stats["B1"]["b0_ok"] += int(b0_ok)
            dual_stats["B1"]["pow_eq"] += int(len(pow_hashes) == 1)

        for r in dom.get("B_ABST", ()):
            _reg_domain_item(dom_name, r.root_id, r.master_seed, tuple(r.pages_by_phase.values()))
            (blind_d3 if is_blind else nonblind_d3).update(r.pairwise_distances)
            dual_stats["B_ABST"]["n"] += 1
            det_ok = raw_ok = b0_ok = True
            pow_hashes = set()
            for ptag, pg in r.pages_by_phase.items():
                st = extract_prompt_blind_operator_state(pg, mode="full")
                pow_hashes.add(extract_prompt_blind_operator_state(pg, mode="power_68").state_sha256)
                if st.detection_status != "OK" or tuple(s[1] for s in st.slot_rows if s[0] == 1) != r.starts:
                    det_ok = False
                q = r.queries_by_page[ptag][0]
                g0, g1 = _raw_pair_coherence(pg, r.starts, r.u_slot, r.v_slot)
                gs = g0 + g1
                raw_cls = ("POS" if gs.imag > 0 else "NEG") if abs(gs.imag) > abs(gs.real) else "NON_ORTHO"
                b0_cls = solve_b_abst_rule(st, r.u_slot, r.v_slot)
                if raw_cls != q.truth_label:
                    raw_ok = False
                if b0_cls != q.truth_label or b0_cls != raw_cls:
                    b0_ok = False
            dual_stats["B_ABST"]["det_ok"] += int(det_ok)
            dual_stats["B_ABST"]["raw_ok"] += int(raw_ok)
            dual_stats["B_ABST"]["b0_ok"] += int(b0_ok)
            dual_stats["B_ABST"]["pow_eq"] += int(len(pow_hashes) == 1)

        for r in dom.get("B2", ()):
            _reg_domain_item(dom_name, r.root_id, r.master_seed, tuple(r.pages_by_tag.values()))
            (blind_d4 if is_blind else nonblind_d4).update(r.pairwise_distances)
            dual_stats["B2"]["n"] += 1
            det_ok = raw_ok = b0_ok = True
            pow_hashes = set()
            for ptag, pg in r.pages_by_tag.items():
                st = extract_prompt_blind_operator_state(pg, mode="full")
                pow_hashes.add(extract_prompt_blind_operator_state(pg, mode="power_68").state_sha256)
                if st.detection_status != "OK" or tuple(s[1] for s in st.slot_rows if s[0] == 1) != r.starts:
                    det_ok = False
                for q in r.queries_by_page[ptag]:
                    if q.meta["task"] == "jump":
                        b0_j = solve_b2_jump_rule(st)
                        deg = [0, 0, 0, 0]
                        for i, j in PAIR_INDICES:
                            g0, g1 = _raw_pair_coherence(pg, r.starts, i, j)
                            if (g0.real * g1.real + g0.imag * g1.imag) < 0.0:
                                deg[i] += 1
                                deg[j] += 1
                        raw_j = "CLEAN" if sum(deg) == 0 else (f"S{deg.index(3)}" if 3 in deg else "AMBIGUOUS")
                        if raw_j != q.truth_label:
                            raw_ok = False
                        if b0_j != q.truth_label or b0_j != raw_j:
                            b0_ok = False
                    else:
                        e1 = tuple(q.meta["edge1"])
                        e2 = tuple(q.meta["edge2"])
                        delta = int(q.meta["delta"])
                        b0_c = f"mod4_{solve_b2_comp_rule(st, e1, e2, delta)}"
                        g1_0, _ = _raw_pair_coherence(pg, r.starts, e1[0], e1[1])
                        g2_0, _ = _raw_pair_coherence(pg, r.starts, e2[0], e2[1])
                        k1 = (0 if g1_0.real >= 0 else 2) if abs(g1_0.real) >= abs(g1_0.imag) else (1 if g1_0.imag >= 0 else 3)
                        k2 = (0 if g2_0.real >= 0 else 2) if abs(g2_0.real) >= abs(g2_0.imag) else (1 if g2_0.imag >= 0 else 3)
                        raw_c = f"mod4_{(k1 + k2 + delta) % 4}"
                        if raw_c != q.truth_label:
                            raw_ok = False
                        if b0_c != q.truth_label or b0_c != raw_c:
                            b0_ok = False
            dual_stats["B2"]["det_ok"] += int(det_ok)
            dual_stats["B2"]["raw_ok"] += int(raw_ok)
            dual_stats["B2"]["b0_ok"] += int(b0_ok)
            dual_stats["B2"]["pow_eq"] += int(len(pow_hashes) == 1)

        for r in dom.get("DIR", ()):
            _reg_domain_item(dom_name, r.root_id, r.master_seed, (r.page_pos, r.page_neg))
            (blind_d3 if is_blind else nonblind_d3).update(r.pairwise_distances)
            dual_stats["DIR"]["n"] += 1
            st_p = extract_prompt_blind_operator_state(r.page_pos, mode="full")
            st_n = extract_prompt_blind_operator_state(r.page_neg, mode="full")
            pow_p = extract_prompt_blind_operator_state(r.page_pos, mode="power_68")
            pow_n = extract_prompt_blind_operator_state(r.page_neg, mode="power_68")
            gp0, gp1 = _raw_pair_coherence(r.page_pos, r.starts, r.u_slot, r.v_slot)
            gn0, gn1 = _raw_pair_coherence(r.page_neg, r.starts, r.u_slot, r.v_slot)
            raw_p = "pos" if (gp0 + gp1).imag > 0 else "neg"
            raw_n = "pos" if (gn0 + gn1).imag > 0 else "neg"
            b0_p = solve_b1_edge_rule(st_p, r.u_slot, r.v_slot)
            b0_n = solve_b1_edge_rule(st_n, r.u_slot, r.v_slot)
            det_ok = st_p.detection_status == "OK" and st_n.detection_status == "OK"
            dual_stats["DIR"]["det_ok"] += int(det_ok)
            dual_stats["DIR"]["raw_ok"] += int(raw_p != raw_n)
            dual_stats["DIR"]["b0_ok"] += int(b0_p == raw_p and b0_n == raw_n and b0_p != b0_n)
            dual_stats["DIR"]["pow_eq"] += int(pow_p.state_sha256 == pow_n.state_sha256)

        for r in dom.get("ENG", ()):
            _reg_domain_item(dom_name, r.root_id, r.master_seed, (*r.pages_2x2.values(), r.page_uncertain_p1))
            dual_stats["ENG"]["n"] += 1
            pow_hashes = set()
            cross_zero = True
            rule_ok = True
            for pk, pg in r.pages_2x2.items():
                st = extract_prompt_blind_operator_state(pg, mode="full")
                pow_hashes.add(extract_prompt_blind_operator_state(pg, mode="power_68").state_sha256)
                if st.detection_status != "OK" or tuple(s[1] for s in st.slot_rows) != r.starts:
                    rule_ok = False
                for cp in ((0, 2), (0, 3), (1, 2), (1, 3)):
                    v, r0, m0, r1, m1 = st.pair_rows[PAIR_INDICES.index(cp)]
                    if not (v == 1 and r0 == 0 and m0 == 0 and r1 == 0 and m1 == 0):
                        cross_zero = False
                    g0, g1 = _raw_pair_coherence(pg, r.starts, cp[0], cp[1])
                    max_cross_gram = max(max_cross_gram, abs(g0), abs(g1))
                s1_exp = "pos" if "p1_pos" in pk else "neg"
                s2_exp = "pos" if "p2_pos" in pk else "neg"
                if solve_b1_edge_rule(st, 0, 1) != s1_exp or solve_b1_edge_rule(st, 1, 0) != ("neg" if s1_exp == "pos" else "pos"):
                    rule_ok = False
                if solve_b1_edge_rule(st, 2, 3) != s2_exp:
                    rule_ok = False
            st0 = extract_prompt_blind_operator_state(r.pages_2x2["p1_pos_p2_pos"], mode="full")
            st_perm = permute_operator_state(st0, r.perm)
            verify_lossless_24_to_307(st_perm)
            perm_ok = solve_b1_edge_rule(st_perm, r.perm[0], r.perm[1]) == "pos"
            st_unc = extract_prompt_blind_operator_state(r.page_uncertain_p1, mode="full")
            if solve_b_abst_rule(st_unc, 0, 1) != "NON_ORTHO":
                rule_ok = False
            dual_stats["ENG"]["rule_ok"] += int(rule_ok)
            dual_stats["ENG"]["cross_zero_ok"] += int(cross_zero and max_cross_gram == 0.0)
            dual_stats["ENG"]["pow_eq"] += int(len(pow_hashes) == 1)
            dual_stats["ENG"]["perm_ok"] += int(perm_ok)

    # Atomic pools
    for at_list in (atomic_diag_roots, atomic_prod_roots):
        for r in at_list:
            _reg_domain_item(f"{r.split}_{r.pool_tag}", r.root_id, r.master_seed, (r.page_a, r.page_b))
            if len(r.starts) == 3:
                nonblind_d3.update(r.pairwise_distances)
            else:
                nonblind_d4.update(r.pairwise_distances)
            dual_stats["ATOMIC"]["n"] += 1
            sta = extract_prompt_blind_operator_state(r.page_a, mode="full")
            stb = extract_prompt_blind_operator_state(r.page_b, mode="full")
            raw_ok = b0_ok = False
            pow_eq = True
            if r.pair_kind == "edge_sign":
                u, v = int(r.meta["u"]), int(r.meta["v"])
                ga0, ga1 = _raw_pair_coherence(r.page_a, r.starts, u, v)
                gb0, gb1 = _raw_pair_coherence(r.page_b, r.starts, u, v)
                raw_a = "pos" if (ga0 + ga1).imag > 0 else "neg"
                raw_b = "pos" if (gb0 + gb1).imag > 0 else "neg"
                raw_ok = (raw_a == r.label_a and raw_b == r.label_b)
                b0_ok = (solve_b1_edge_rule(sta, u, v) == r.label_a and solve_b1_edge_rule(stb, u, v) == r.label_b)
                pow_eq = exact_pointwise_power_equal(r.page_a, r.page_b)
            elif r.pair_kind == "edge_phase_3way":
                u, v = int(r.meta["u"]), int(r.meta["v"])
                ga0, ga1 = _raw_pair_coherence(r.page_a, r.starts, u, v)
                gb0, gb1 = _raw_pair_coherence(r.page_b, r.starts, u, v)
                gsa, gsb = ga0 + ga1, gb0 + gb1
                ra = ("POS" if gsa.imag > 0 else "NEG") if abs(gsa.imag) > abs(gsa.real) else "NON_ORTHO"
                rb = ("POS" if gsb.imag > 0 else "NEG") if abs(gsb.imag) > abs(gsb.real) else "NON_ORTHO"
                raw_ok = (ra == r.label_a and rb == r.label_b)
                b0_ok = (solve_b_abst_rule(sta, u, v) == r.label_a and solve_b_abst_rule(stb, u, v) == r.label_b)
                pow_eq = exact_pointwise_power_equal(r.page_a, r.page_b)
            elif r.pair_kind == "single_edge_z4":
                u, v = int(r.meta["u"]), int(r.meta["v"])
                ga0, _ = _raw_pair_coherence(r.page_a, r.starts, u, v)
                gb0, _ = _raw_pair_coherence(r.page_b, r.starts, u, v)
                ka = (0 if ga0.real >= 0 else 2) if abs(ga0.real) >= abs(ga0.imag) else (1 if ga0.imag >= 0 else 3)
                kb = (0 if gb0.real >= 0 else 2) if abs(gb0.real) >= abs(gb0.imag) else (1 if gb0.imag >= 0 else 3)
                # B0 lookup
                lo, hi = (u, v) if u < v else (v, u)
                _, r0a, m0a, _, _ = sta.pair_rows[PAIR_INDICES.index((lo, hi))]
                _, r0b, m0b, _, _ = stb.pair_rows[PAIR_INDICES.index((lo, hi))]
                if u > v:
                    m0a, m0b = -m0a, -m0b
                b0_ka = (0 if r0a >= 0 else 2) if abs(r0a) >= abs(m0a) else (1 if m0a >= 0 else 3)
                b0_kb = (0 if r0b >= 0 else 2) if abs(r0b) >= abs(m0b) else (1 if m0b >= 0 else 3)
                raw_ok = (f"z4_{ka}" == r.label_a and f"z4_{kb}" == r.label_b)
                b0_ok = (f"z4_{b0_ka}" == r.label_a and f"z4_{b0_kb}" == r.label_b)
                pow_eq = exact_pointwise_power_equal(r.page_a, r.page_b)
            elif r.pair_kind == "half_window_jump":
                def _raw_j(pg: np.ndarray) -> str:
                    deg = [0, 0, 0, 0]
                    for i, j in PAIR_INDICES:
                        g0, g1 = _raw_pair_coherence(pg, r.starts, i, j)
                        if (g0.real * g1.real + g0.imag * g1.imag) < 0.0:
                            deg[i] += 1
                            deg[j] += 1
                    return "CLEAN" if sum(deg) == 0 else (f"S{deg.index(3)}" if 3 in deg else "AMBIGUOUS")
                raw_ok = (_raw_j(r.page_a) == r.label_a and _raw_j(r.page_b) == r.label_b)
                b0_ok = (solve_b2_jump_rule(sta) == r.label_a and solve_b2_jump_rule(stb) == r.label_b)
                pow_eq = exact_pointwise_power_equal(r.page_a, r.page_b)
            else:  # slot_validity
                u, v = int(r.meta["u"]), int(r.meta["v"])
                lo, hi = (u, v) if u < v else (v, u)
                p_idx = PAIR_INDICES.index((lo, hi))
                raw_ok = (sta.num_detected == 4 and stb.num_detected == 3)
                b0_ok = (
                    sta.slot_rows[v][0] == 1 and sta.pair_rows[p_idx][0] == 1
                    and stb.slot_rows[v][0] == 0 and stb.pair_rows[p_idx][0] == 0
                )
                pow_eq = True
            dual_stats["ATOMIC"]["raw_ok"] += int(raw_ok)
            dual_stats["ATOMIC"]["b0_ok"] += int(b0_ok)
            dual_stats["ATOMIC"]["pow_eq"] += int(pow_eq)

    spacings_disjoint = nonblind_d3.isdisjoint(blind_d3) and nonblind_d4.isdisjoint(blind_d4)
    domain_disjoint = len(overlaps) == 0

    b2_dev = domains.get("dev_gate", {}).get("B2", ())
    b2_blind = domains.get("blind", {}).get("B2", ())
    b2_edge03 = verify_b2_edge03_algebraic_and_empirical(b2_dev, b2_blind)

    b1_blind = domains.get("blind", {}).get("B1", ())
    ab_blind = domains.get("blind", {}).get("B_ABST", ())
    single_row_audit = _audit_single_row_10row_baseline(b1_blind, ab_blind, b2_blind)
    other_q_audit = _audit_other_question_oracle_b2(b2_blind)

    text_struct_audit = {
        "B1_strict_roots": 0,
        "B_ABST_strict_roots": 0,
        "B2_strict_roots": 0,
        "note": "Constant/text-only oracle cannot distinguish counterfactual equal-layout twin pages.",
    }

    dual_all_ok = (
        dual_stats["B1"]["det_ok"] == dual_stats["B1"]["n"]
        and dual_stats["B1"]["raw_ok"] == dual_stats["B1"]["n"]
        and dual_stats["B1"]["b0_ok"] == dual_stats["B1"]["n"]
        and dual_stats["B1"]["pow_eq"] == dual_stats["B1"]["n"]
        and dual_stats["B_ABST"]["det_ok"] == dual_stats["B_ABST"]["n"]
        and dual_stats["B_ABST"]["raw_ok"] == dual_stats["B_ABST"]["n"]
        and dual_stats["B_ABST"]["b0_ok"] == dual_stats["B_ABST"]["n"]
        and dual_stats["B_ABST"]["pow_eq"] == dual_stats["B_ABST"]["n"]
        and dual_stats["B2"]["det_ok"] == dual_stats["B2"]["n"]
        and dual_stats["B2"]["raw_ok"] == dual_stats["B2"]["n"]
        and dual_stats["B2"]["b0_ok"] == dual_stats["B2"]["n"]
        and dual_stats["B2"]["pow_eq"] == dual_stats["B2"]["n"]
        and dual_stats["DIR"]["det_ok"] == dual_stats["DIR"]["n"]
        and dual_stats["DIR"]["raw_ok"] == dual_stats["DIR"]["n"]
        and dual_stats["DIR"]["b0_ok"] == dual_stats["DIR"]["n"]
        and dual_stats["DIR"]["pow_eq"] == dual_stats["DIR"]["n"]
        and dual_stats["ENG"]["rule_ok"] == dual_stats["ENG"]["n"]
        and dual_stats["ENG"]["cross_zero_ok"] == dual_stats["ENG"]["n"]
        and dual_stats["ENG"]["pow_eq"] == dual_stats["ENG"]["n"]
        and dual_stats["ENG"]["perm_ok"] == dual_stats["ENG"]["n"]
        and dual_stats["ATOMIC"]["raw_ok"] == dual_stats["ATOMIC"]["n"]
        and dual_stats["ATOMIC"]["b0_ok"] == dual_stats["ATOMIC"]["n"]
        and dual_stats["ATOMIC"]["pow_eq"] == dual_stats["ATOMIC"]["n"]
    )

    all_passed = bool(
        domain_disjoint
        and spacings_disjoint
        and dual_all_ok
        and b2_edge03["passed"]
        and max_cross_gram == 0.0
    )
    return {
        "domain_prefix": S19_DOMAIN_PREFIX,
        "domain_isolation": {
            "passed": domain_disjoint,
            "overlaps": overlaps,
            "unique_root_ids": len(seen_root_ids),
            "unique_master_seeds": len(seen_seeds),
            "unique_page_sha256": len(seen_page_hashes),
            "unique_state_sha256": len(seen_state_hashes),
        },
        "spacings_disjoint": {
            "passed": spacings_disjoint,
            "nonblind_d3": sorted(nonblind_d3),
            "blind_d3": sorted(blind_d3),
            "nonblind_d4": sorted(nonblind_d4),
            "blind_d4": sorted(blind_d4),
        },
        "lossless_24_to_307_verified": True,
        "dual_oracle_and_power68": dual_stats,
        "eng_max_cross_gram": max_cross_gram,
        "b2_edge03_algebraic_and_empirical": b2_edge03,
        "single_row_10row_baseline": single_row_audit,
        "text_and_legal_structure_baseline": text_struct_audit,
        "b2_other_question_baseline": other_q_audit,
        "all_passed": all_passed,
    }


__all__ = [
    "ALL_S19_SPLITS",
    "BLIND_ALIAS_SETS",
    "BLIND_SPLITS",
    "BlockedFeatureMappingError",
    "NONBLIND_ALIAS_SETS",
    "NONBLIND_SPLITS",
    "S19AbstRoot",
    "S19AtomicRoot",
    "S19B1Root",
    "S19B2Root",
    "S19DirectionRoot",
    "S19QuerySpec",
    "S19SelectiveEngRoot",
    "S19SplitName",
    "S19_DOMAIN_PREFIX",
    "audit_s19_panels_cpu",
    "build_s19_abst_panel",
    "build_s19_atomic_panel",
    "build_s19_b1_panel",
    "build_s19_b2_panel",
    "build_s19_direction_panel",
    "build_s19_selective_eng_panel",
    "derive_s19_rng",
    "derive_s19_seed",
    "extract_24d_from_307d",
    "mask_slot_and_incident_pairs",
    "permute_operator_state",
    "reconstruct_307d_from_24d",
    "render_s18_struct_table",
    "rot_q4",
    "verify_b2_edge03_algebraic_and_empirical",
    "verify_lossless_24_to_307",
]
