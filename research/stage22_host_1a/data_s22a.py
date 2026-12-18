"""Stage 22A Data Contract: Disjoint Public Streams, A-S1/A-D0R/A-S2 Pools & B2_NONDEG64.

Reuses Stage 20's verified physical primitives read-only:
- `int16/2048` ADC quantization & exact integer C4 `rot_q4` bitwise power invariance.
- Prompt-blind `B0_phys` extraction (`known_slot_starts=None`) & canonical ascending-start relabeling.
- Constant `352`-token symbolic signal table (`render_s20_struct_table`) for Round 1 GPU.
- Independent Dual Oracles `O1` (raw I/Q FP64) and `O2` (quantized integer state).

Adds Stage 22A domain-isolated (`EMFF_STAGE22_HOST_1A_V1`) datasets and audits:
1. `A-S1` Atomic + Addressing Warmup: 5 tasks (`SIGN, AXIS, JUMP, PHASE, SEL`) x 128 roots/task
   (640 pairs x 2 epochs / 8 pairs per step = 160 steps) with guaranteed full 4-slot (`S0..S3`)
   support across ALL 5 tasks, balanced `u<v` / `u>v`, full `S_4` alias relabeling coverage,
   randomized option remaps, and non-monotonic alias-to-time mappings.
2. `A-D0R` 16-root Recovery Diagnostic Manifest (`B1, B_ABST, B2` with separate `B2-jump` and
   `B2-comp` training flows and evaluation metrics, 256 steps x 8 pairs/step).
3. `A-S2` Balanced Compositional Training: 4 balanced flows (`B1, B_ABST, B2-jump, B2-comp`) x
   256 independent roots/flow x 2 epochs / 8 pairs per step = 256 steps (2 pairs/flow/step),
   explicitly balancing all 32 `(k1, k2, d) in Z4 x Z4 x {0, 1}` combinations (8 roots/combo)
   and tagging every `SUM` query with `structural_class in {degenerate, shared_node, four_distinct}`.
4. `B2_NONDEG64`: 64 roots exhaustively covering all `4^3 = 64` canonical `Z4^4 / Z4` phase states
   (`p_0 = 0`), strictly 4 physically distinct slots, strictly 2 disjoint directed edges
   (`four_distinct`, Case D non-degenerate), exact balanced `(k1, k2, d)`, randomized aliases &
   option remaps, same-page late queries, zero composite-result fields.
5. Matched `dev_gate64` (`B1, B_ABST, B2-jump, B2-comp` + `CF64` + `joint_root64`) and `ENG-8`
   (explicitly labeled as regression stress set, NOT unseen blind).
"""
from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
import hashlib
import itertools
import math
from typing import Any, Literal, Sequence

import numpy as np

from research.stage20_rcg_rnd.data_s20 import (
    ABST_CROSS_PHASE_PAIRS,
    ALL_S4_PERMS,
    BURST_LEN,
    DEFAULT_SNR_DB,
    IsolationAuditError,
    MAX_SPAN_BLOCKS,
    OracleAuditError,
    PAGE_SAMPLES,
    PAIR_INDICES,
    PUBLIC_ALIAS_FAMILIES,
    QuantizedOperatorState,
    S20AbstRoot,
    S20B1Root,
    S20B2Root,
    S20Mode,
    S20QuerySpec,
    S20SelEngRoot,
    S20TaskType,
    SAMPLES_PER_BLOCK,
    SEL_ENG_AMP,
    SEL_ENG_SNR_DB,
    adc_quantize_complex_fp64,
    canonicalize_state_and_aliases,
    enumerate_spacing_candidates,
    extract_s20_operator_state,
    format_alias_map,
    format_options_line,
    format_s20_user_suffix,
    int16_iq_to_complex64,
    page_sha256,
    pairwise_distances,
    render_s20_struct_table,
    rot_q4_int16,
    rotate_page_slot_c64,
    verify_c4_power_equal,
    verify_dual_oracles_for_query,
    verify_lossless_24_to_307,
)

from . import (
    S22A_DOMAIN_PREFIX,
    S22A_PUBLIC_SPLITS,
    S22A_S1_TASKS,
    S22A_S2_FLOWS,
)

SumStructuralClass = Literal["degenerate", "shared_node", "four_distinct"]

# Ordered slot pairs interleaved by direction AND slot coverage (first 2 cover S0..S3 & both u<v/u>v!)
ORDERED_PAIRS_4_BALANCED: tuple[tuple[int, int], ...] = (
    (0, 1), (3, 2),
    (2, 3), (1, 0),
    (0, 2), (3, 1),
    (1, 3), (2, 0),
    (0, 3), (2, 1),
    (1, 2), (3, 0),
)

ORDERED_PAIRS_3_BALANCED: tuple[tuple[int, int], ...] = (
    (0, 1), (1, 0),
    (0, 2), (2, 0),
    (1, 2), (2, 1),
)

# Forbidden composite-result keywords that must NEVER appear in the signal table
FORBIDDEN_SIGNAL_TABLE_COMPOSITE_TOKENS: tuple[str, ...] = (
    "SUM",
    "d=",
    "delta",
    "a|b|s|r|L",
    "Reply:",
    "Output:",
    "Task:",
    "Bindings:",
    "A=",
    "B=",
)


# ---------------------------------------------------------------------------
# Deterministic Public SHA-256 -> 128-bit PCG64 Streams (Disjoint from S19/S20)
# ---------------------------------------------------------------------------

def make_s22a_seed_tag(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S22A_DOMAIN_PREFIX,
) -> bytes:
    if split not in S22A_PUBLIC_SPLITS:
        raise ValueError(f"Unknown Stage 22A public split={split!r}; expected one of {S22A_PUBLIC_SPLITS}")
    if int(root_index) < 0:
        raise ValueError(f"root_index must be >= 0, got {root_index}")
    for part in (split, panel, stream):
        if "\n" in part or "|" in part:
            raise ValueError(f"Invalid delimiter in seed tag component: {part!r}")
    return f"{prefix}|{split}|{panel}|r{int(root_index):06d}|{stream}".encode("utf-8")


def derive_s22a_digest(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S22A_DOMAIN_PREFIX,
) -> bytes:
    return hashlib.sha256(make_s22a_seed_tag(split, panel, root_index, stream, prefix=prefix)).digest()


def derive_s22a_seed128(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S22A_DOMAIN_PREFIX,
) -> int:
    return int.from_bytes(derive_s22a_digest(split, panel, root_index, stream, prefix=prefix)[:16], "big")


def derive_s22a_rng(
    split: str,
    panel: str,
    root_index: int,
    stream: str,
    *,
    prefix: str = S22A_DOMAIN_PREFIX,
) -> np.random.Generator:
    return np.random.Generator(np.random.PCG64(derive_s22a_seed128(split, panel, root_index, stream, prefix=prefix)))


# ---------------------------------------------------------------------------
# Physical Waveform Helpers (Public-API-Only Wrapper Around Stage 20 ADC/C4)
# ---------------------------------------------------------------------------

def sample_s22a_slot_starts(num_slots: int, rng: np.random.Generator) -> tuple[int, ...]:
    """Sample canonical ascending slot starts using non-blind spacing support `{14, 18}`."""
    cands = enumerate_spacing_candidates(num_slots, sealed=False)
    d = cands[int(rng.integers(0, len(cands)))]
    max_s0 = MAX_SPAN_BLOCKS - sum(d)
    s0 = int(rng.integers(0, max_s0 + 1))
    starts = [s0]
    for step in d:
        starts.append(starts[-1] + int(step))
    return tuple(starts)


def _unit_qpsk_pilot_fp64(rng: np.random.Generator, length: int = BURST_LEN) -> np.ndarray:
    theta = float(rng.uniform(-math.pi, math.pi))
    sym = rng.integers(0, 4, size=int(length))
    angles = theta + (0.5 * math.pi) * sym.astype(np.float64)
    return (np.cos(angles) + 1j * np.sin(angles)).astype(np.complex128)


def _draw_page_noise_bursts_fp64(
    rng: np.random.Generator,
    starts: Sequence[int],
    snr_db: float,
) -> list[np.ndarray]:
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
    i_page = np.zeros(PAGE_SAMPLES, dtype=np.int16)
    q_page = np.zeros(PAGE_SAMPLES, dtype=np.int16)
    for sb, (bi, bq) in zip(starts, bursts_iq):
        off = int(sb) * SAMPLES_PER_BLOCK
        i_page[off : off + BURST_LEN] = bi
        q_page[off : off + BURST_LEN] = bq
    return int16_iq_to_complex64(i_page, q_page)


def _draw_aliases_s22a(
    num_slots: int,
    rng_alias: np.random.Generator,
    *,
    forced_s4_perm: tuple[int, int, int, int] | None = None,
) -> tuple[str, ...]:
    fam = PUBLIC_ALIAS_FAMILIES[int(rng_alias.integers(0, len(PUBLIC_ALIAS_FAMILIES)))]
    if num_slots == 4 and forced_s4_perm is not None:
        return tuple(fam[int(k)] for k in forced_s4_perm)
    base = list(fam[:num_slots])
    perm = rng_alias.permutation(num_slots)
    return tuple(base[int(k)] for k in perm)


def _shuffle_options(
    naive_values: Sequence[str],
    rng_choice: np.random.Generator,
) -> tuple[tuple[str, str], ...]:
    perm = rng_choice.permutation(len(naive_values))
    letters = ("A", "B", "C", "D", "E")[: len(naive_values)]
    return tuple((letters[i], str(naive_values[int(perm[i])])) for i in range(len(naive_values)))


def cyclic_left_shift_option_map(om: tuple[tuple[str, str], ...]) -> tuple[tuple[str, str], ...]:
    n = len(om)
    return tuple((om[i][0], om[(i + 1) % n][1]) for i in range(n))


def _s22a_provenance(
    split: str,
    panel: str,
    root_index: int,
    pilot_bytes: list[bytes],
    noise_bytes: list[bytes],
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    master_hex = derive_s22a_digest(split, panel, root_index, "master").hex()
    hp = hashlib.sha256()
    for b in pilot_bytes:
        hp.update(b)
    hn = hashlib.sha256()
    for b in noise_bytes:
        hn.update(b)
    prov: dict[str, Any] = {
        "domain_prefix": S22A_DOMAIN_PREFIX,
        "lineage": f"{S22A_DOMAIN_PREFIX}|{split}|{panel}|r{int(root_index):06d}",
        "master_digest": master_hex,
        "pilot_sha256": hp.hexdigest(),
        "noise_sha256": hn.hexdigest(),
    }
    if extra:
        prov.update(extra)
    return prov


# ---------------------------------------------------------------------------
# SUM Edge Structural Classification & Query Builders
# ---------------------------------------------------------------------------

def classify_sum_edge_structure(e1: tuple[int, int], e2: tuple[int, int]) -> SumStructuralClass:
    """Classify 2-edge directed SUM query `(u1>v1, u2>v2)` into exact structural class.

    - `degenerate`: self-loop, repeated/opposite single pair (`<= 2` nodes), or telescoping chain
      (`v1 == u2` or `u1 == v2`, where `a + b mod 4` collapses to a single pair row).
    - `shared_node`: 3 distinct nodes with non-telescoping shared source (`u1 == u2`) or
      shared target (`v1 == v2`), matching Stage 20 `comp2`.
    - `four_distinct`: 4 distinct nodes (strictly 2 disjoint directed edges: Case D non-degenerate).
    """
    u1, v1 = int(e1[0]), int(e1[1])
    u2, v2 = int(e2[0]), int(e2[1])
    n_distinct = len({u1, v1, u2, v2})
    if u1 == v1 or u2 == v2 or n_distinct <= 2:
        return "degenerate"
    if v1 == u2 or u1 == v2:
        return "degenerate"
    if n_distinct == 3:
        return "shared_node"
    if n_distinct == 4:
        return "four_distinct"
    raise ValueError(f"Unexpected edge pair {e1}, {e2}")


def _build_s22a_query(
    *,
    query_id: str,
    page_tag: str,
    task_type: S20TaskType,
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
        valid_first: tuple[str, ...] = ("0", "1", "2", "3")
    elif task_type == "SUM":
        opts_line = format_options_line(option_map)
        valid_first = ("0", "1", "2", "3")
    else:
        opts_line = format_options_line(option_map)
        valid_first = tuple(ltr for ltr, _ in option_map)
    suffix = format_s20_user_suffix(
        is_sealed=False,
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


def make_s22a_sum_query(
    *,
    qid: str,
    ptag: str,
    aliases: Sequence[str],
    e1: tuple[int, int],
    e2: tuple[int, int],
    delta: int,
    phases: Sequence[int],
    om: tuple[tuple[str, str], ...],
    meta: dict[str, Any] | None = None,
) -> S20QuerySpec:
    a = (int(phases[e1[1]]) - int(phases[e1[0]])) % 4
    b = (int(phases[e2[1]]) - int(phases[e2[0]])) % 4
    s = (a + b) % 4
    r = (s + int(delta)) % 4
    v2l = {val: ltr for ltr, val in om}
    ltr = v2l[str(r)]
    sclass = classify_sum_edge_structure(e1, e2)
    full_meta: dict[str, Any] = {
        **(meta or {}),
        "structural_class": sclass,
        "k1": a,
        "k2": b,
        "delta": int(delta),
        "e1": [int(e1[0]), int(e1[1])],
        "e2": [int(e2[0]), int(e2[1])],
    }
    return _build_s22a_query(
        query_id=qid,
        page_tag=ptag,
        task_type="SUM",
        aliases=aliases,
        expr=f"SUM {aliases[e1[0]]}>{aliases[e1[1]]} {aliases[e2[0]]}>{aliases[e2[1]]} d={int(delta)}",
        option_map=om,
        truth_output=f"{a}|{b}|{s}|{r}|{ltr}",
        truth_fields={"a": a, "b": b, "s": s, "r": r, "L": ltr},
        expr_spec={"e1": e1, "e2": e2, "delta": int(delta)},
        meta=full_meta,
    )


# ---------------------------------------------------------------------------
# Stage 22A Data Structures
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class S22APairRoot:
    """Single counterfactual pair root used by `A-S1` (5 tasks) and `A-S2` (4 balanced flows)."""

    root_id: str
    split: str
    flow_name: str  # A-S1: SIGN|AXIS|JUMP|PHASE|SEL; A-S2: B1|B_ABST|B2-jump|B2-comp
    root_index: int
    num_slots: int
    starts: tuple[int, ...]
    pairwise_distances: tuple[int, ...]
    aliases: tuple[str, ...]
    snr_db: float
    page_a: np.ndarray
    page_b: np.ndarray
    query_a: S20QuerySpec
    query_b: S20QuerySpec
    is_first_id_diff: bool
    meta: dict[str, Any]
    provenance: dict[str, Any]


@dataclass(frozen=True)
class S22AB2NonDegRoot:
    """Single root in `B2_NONDEG64`: 4 slots, canonical `p_0=0` phase state, 2 same-page disjoint-edge SUMs."""

    root_id: str
    split: str
    panel: Literal["B2_NONDEG64"]
    root_index: int
    starts: tuple[int, int, int, int]
    pairwise_distances: tuple[int, ...]
    canonical_phases_z4: tuple[int, int, int, int]  # (0, p1, p2, p3)
    pi: tuple[int, int, int, int]
    deltas: tuple[int, int]
    aliases: tuple[str, str, str, str]
    snr_db: float
    page: np.ndarray
    queries: tuple[S20QuerySpec, S20QuerySpec]  # 2 same-page late queries, both four_distinct
    provenance: dict[str, Any]


# ---------------------------------------------------------------------------
# 1. Mandatory A-S1 Atomic + Addressing Warmup Pools (5 Tasks x 128 Roots)
# ---------------------------------------------------------------------------

def build_s22a_s1_pools(
    split: str = "a_s1_fit",
    n_per_task: int = 128,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> dict[str, list[S22APairRoot]]:
    """Build `A-S1` 5-task warmup pools (`SIGN, AXIS, JUMP, PHASE, SEL`) with full 4-slot `S0..S3` support."""
    n = int(n_per_task)
    if n < 1:
        raise ValueError(f"n_per_task must be >= 1, got {n}")

    even_mask = np.zeros(BURST_LEN, dtype=np.float64)
    even_mask[0::2] = 1.0
    odd_mask = np.zeros(BURST_LEN, dtype=np.float64)
    odd_mask[1::2] = 1.0

    pools: dict[str, list[S22APairRoot]] = {task: [] for task in S22A_S1_TASKS}

    # How many 4-slot vs 3-slot roots for SIGN and AXIS: 75% 4-slot (guarantees full S0..S3 + all 24 S4 perms)
    n_four_for_sign_axis = n if n < 4 else (n - (n // 4))

    for task_pos, task_name in enumerate(S22A_S1_TASKS):
        panel_tag = f"S1_{task_name}"
        for idx in range(n):
            rng_lay = derive_s22a_rng(split, panel_tag, idx, "layout")
            rng_pil = derive_s22a_rng(split, panel_tag, idx, "pilot")
            rng_noi = derive_s22a_rng(split, panel_tag, idx, "noise")
            rng_pha = derive_s22a_rng(split, panel_tag, idx, "phase")
            rng_adr = derive_s22a_rng(split, panel_tag, idx, "address")
            rng_ali = derive_s22a_rng(split, panel_tag, idx, "alias")
            rng_ch = derive_s22a_rng(split, panel_tag, idx, "choice:q:0")
            rng_ord = derive_s22a_rng(split, panel_tag, idx, "order")

            # Guarantee full 24/24 S4 alias relabeling coverage on all 4-slot roots
            s4_perm_alias = ALL_S4_PERMS[(idx + 5 * task_pos) % 24]
            root_snr = SEL_ENG_SNR_DB if task_name == "SEL" else float(snr_db)

            if task_name == "SIGN":
                is_four = idx < n_four_for_sign_axis
                num_slots = 4 if is_four else 3
                starts = sample_s22a_slot_starts(num_slots, rng_lay)
                aliases = _draw_aliases_s22a(
                    num_slots, rng_ali, forced_s4_perm=(s4_perm_alias if is_four else None)
                )
                om = _shuffle_options(("POS", "NEG"), rng_ch)
                v2l = {val: ltr for ltr, val in om}
                if is_four:
                    qu, qv = ORDERED_PAIRS_4_BALANCED[idx % len(ORDERED_PAIRS_4_BALANCED)]
                    others = [s for s in range(4) if s not in (qu, qv)]
                    use_shared = (idx % 2 == 0)
                    noises = _draw_page_noise_bursts_fp64(rng_noi, starts, root_snr)
                    if use_shared:
                        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                        pil_bytes = [pilot.tobytes()]
                        slot_pilots = [pilot] * 4
                        submode = "sign4_shared_live"
                    else:
                        p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                        p_d1 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                        p_d2 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                        pil_bytes = [p_sh.tobytes(), p_d1.tobytes(), p_d2.tobytes()]
                        slot_pilots = [p_sh] * 4
                        slot_pilots[others[0]] = p_d1
                        slot_pilots[others[1]] = p_d2
                        submode = "sign4_two_decoys"
                    base0_iq = [_synthesize_base0_quantized_burst(slot_pilots[s], noises[s]) for s in range(4)]
                    p_u = int(rng_pha.integers(0, 4))
                    s0_sign = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
                    k_map = {
                        qu: p_u,
                        qv: (p_u + (1 if s0_sign > 0 else 3)) % 4,
                        others[0]: int(rng_pha.integers(0, 4)),
                        others[1]: int(rng_pha.integers(0, 4)),
                    }
                    p0_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], k_map[s]) for s in range(4)]
                    pg0 = _place_int16_bursts(starts, p0_iq)
                    pg1 = rotate_page_slot_c64(pg0, starts[qv], 2, half_only="full")
                    lbl0 = "POS" if s0_sign > 0 else "NEG"
                    lbl1 = "NEG" if s0_sign > 0 else "POS"
                else:
                    qu, qv = ORDERED_PAIRS_3_BALANCED[(idx - n_four_for_sign_axis) % len(ORDERED_PAIRS_3_BALANCED)]
                    other = next(s for s in range(3) if s not in (qu, qv))
                    pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    pil_bytes = [pilot.tobytes()]
                    noises = _draw_page_noise_bursts_fp64(rng_noi, starts, root_snr)
                    base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(3)]
                    p_u = int(rng_pha.integers(0, 4))
                    s0_sign = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
                    k_map = {
                        qu: p_u,
                        qv: (p_u + (1 if s0_sign > 0 else 3)) % 4,
                        other: (p_u + (1 if int(rng_pha.integers(0, 2)) == 0 else 3)) % 4,
                    }
                    p0_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], k_map[s]) for s in range(3)]
                    pg0 = _place_int16_bursts(starts, p0_iq)
                    pg1 = rotate_page_slot_c64(pg0, starts[qv], 2, half_only="full")
                    lbl0 = "POS" if s0_sign > 0 else "NEG"
                    lbl1 = "NEG" if s0_sign > 0 else "POS"
                    submode = "sign3_live_leaf"

                if int(rng_ord.integers(0, 2)) == 1:
                    pg0, pg1 = pg1, pg0
                    lbl0, lbl1 = lbl1, lbl0
                qa = _build_s22a_query(
                    query_id=f"s22a_{split}_S1_SIGN_{idx:06d}_a",
                    page_tag="a",
                    task_type="SIGN",
                    aliases=aliases,
                    expr=f"SIGN {aliases[qu]}>{aliases[qv]}",
                    option_map=om,
                    truth_output=v2l[lbl0],
                    truth_fields={"label": lbl0},
                    expr_spec={"u": qu, "v": qv},
                    meta={"s1_task": "SIGN", "submode": submode, "u": qu, "v": qv, "num_slots": num_slots},
                )
                qb = _build_s22a_query(
                    query_id=f"s22a_{split}_S1_SIGN_{idx:06d}_b",
                    page_tag="b",
                    task_type="SIGN",
                    aliases=aliases,
                    expr=f"SIGN {aliases[qu]}>{aliases[qv]}",
                    option_map=om,
                    truth_output=v2l[lbl1],
                    truth_fields={"label": lbl1},
                    expr_spec={"u": qu, "v": qv},
                    meta={"s1_task": "SIGN", "submode": submode, "u": qu, "v": qv, "num_slots": num_slots},
                )
                extra_meta = {"u": qu, "v": qv, "active_slots": list(range(num_slots)), "queried_slots": [qu, qv]}

            elif task_name == "AXIS":
                is_four = idx < n_four_for_sign_axis
                num_slots = 4 if is_four else 3
                starts = sample_s22a_slot_starts(num_slots, rng_lay)
                aliases = _draw_aliases_s22a(
                    num_slots, rng_ali, forced_s4_perm=(s4_perm_alias if is_four else None)
                )
                om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
                v2l = {val: ltr for ltr, val in om}
                if is_four:
                    qu, qv = ORDERED_PAIRS_4_BALANCED[idx % len(ORDERED_PAIRS_4_BALANCED)]
                    others = [s for s in range(4) if s not in (qu, qv)]
                    p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    p_d1 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    p_d2 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    pil_bytes = [p_sh.tobytes(), p_d1.tobytes(), p_d2.tobytes()]
                    slot_pilots = [p_sh] * 4
                    slot_pilots[others[0]] = p_d1
                    slot_pilots[others[1]] = p_d2
                else:
                    qu, qv = ORDERED_PAIRS_3_BALANCED[(idx - n_four_for_sign_axis) % len(ORDERED_PAIRS_3_BALANCED)]
                    other = next(s for s in range(3) if s not in (qu, qv))
                    p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                    pil_bytes = [p_sh.tobytes(), p_dc.tobytes()]
                    slot_pilots = [p_dc if s == other else p_sh for s in range(3)]
                noises = _draw_page_noise_bursts_fp64(rng_noi, starts, root_snr)
                base0_iq = [_synthesize_base0_quantized_burst(slot_pilots[s], noises[s]) for s in range(num_slots)]
                p_u = int(rng_pha.integers(0, 4))
                rot_base_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], p_u if s in (qu, qv) else 0) for s in range(num_slots)]
                pg_k0 = _place_int16_bursts(starts, rot_base_iq)
                ka, kb = ABST_CROSS_PHASE_PAIRS[idx % len(ABST_CROSS_PHASE_PAIRS)]
                if int(rng_ord.integers(0, 2)) == 1:
                    ka, kb = kb, ka
                pg0 = rotate_page_slot_c64(pg_k0, starts[qv], ka, half_only="full")
                pg1 = rotate_page_slot_c64(pg_k0, starts[qv], kb, half_only="full")
                k_to_lbl = {0: "NON_ORTHO", 1: "POS", 2: "NON_ORTHO", 3: "NEG"}
                lbl0, lbl1 = k_to_lbl[ka], k_to_lbl[kb]
                qa = _build_s22a_query(
                    query_id=f"s22a_{split}_S1_AXIS_{idx:06d}_a",
                    page_tag="a",
                    task_type="AXIS",
                    aliases=aliases,
                    expr=f"AXIS {aliases[qu]}>{aliases[qv]}",
                    option_map=om,
                    truth_output=v2l[lbl0],
                    truth_fields={"label": lbl0},
                    expr_spec={"u": qu, "v": qv},
                    meta={"s1_task": "AXIS", "ka": ka, "kb": kb, "u": qu, "v": qv, "num_slots": num_slots},
                )
                qb = _build_s22a_query(
                    query_id=f"s22a_{split}_S1_AXIS_{idx:06d}_b",
                    page_tag="b",
                    task_type="AXIS",
                    aliases=aliases,
                    expr=f"AXIS {aliases[qu]}>{aliases[qv]}",
                    option_map=om,
                    truth_output=v2l[lbl1],
                    truth_fields={"label": lbl1},
                    expr_spec={"u": qu, "v": qv},
                    meta={"s1_task": "AXIS", "ka": ka, "kb": kb, "u": qu, "v": qv, "num_slots": num_slots},
                )
                extra_meta = {"u": qu, "v": qv, "active_slots": list(range(num_slots)), "queried_slots": [qu, qv]}

            elif task_name == "JUMP":
                num_slots = 4
                starts = sample_s22a_slot_starts(4, rng_lay)
                aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=s4_perm_alias)
                pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                pil_bytes = [pilot.tobytes()]
                noises = _draw_page_noise_bursts_fp64(rng_noi, starts, root_snr)
                base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]
                phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
                clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
                pg_clean = _place_int16_bursts(starts, clean_iq)
                j_slot = idx % 4  # exact uniform S0..S3
                pg_jump = rotate_page_slot_c64(pg_clean, starts[j_slot], 2, half_only="h1")
                om = _shuffle_options(("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]), rng_ch)
                v2l = {val: ltr for ltr, val in om}
                lbl0, lbl1 = "CLEAN", aliases[j_slot]
                pg0, pg1 = pg_clean, pg_jump
                if int(rng_ord.integers(0, 2)) == 1:
                    pg0, pg1 = pg1, pg0
                    lbl0, lbl1 = lbl1, lbl0
                qa = _build_s22a_query(
                    query_id=f"s22a_{split}_S1_JUMP_{idx:06d}_a",
                    page_tag="a",
                    task_type="JUMP",
                    aliases=aliases,
                    expr="JUMP",
                    option_map=om,
                    truth_output=v2l[lbl0],
                    truth_fields={"label": lbl0},
                    expr_spec={},
                    meta={"s1_task": "JUMP", "jump_slot": j_slot, "num_slots": 4},
                )
                qb = _build_s22a_query(
                    query_id=f"s22a_{split}_S1_JUMP_{idx:06d}_b",
                    page_tag="b",
                    task_type="JUMP",
                    aliases=aliases,
                    expr="JUMP",
                    option_map=om,
                    truth_output=v2l[lbl1],
                    truth_fields={"label": lbl1},
                    expr_spec={},
                    meta={"s1_task": "JUMP", "jump_slot": j_slot, "num_slots": 4},
                )
                extra_meta = {"jump_slot": j_slot, "active_slots": [0, 1, 2, 3], "queried_slots": [j_slot]}

            elif task_name == "PHASE":
                num_slots = 4
                starts = sample_s22a_slot_starts(4, rng_lay)
                aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=s4_perm_alias)
                pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                pil_bytes = [pilot.tobytes()]
                noises = _draw_page_noise_bursts_fp64(rng_noi, starts, root_snr)
                base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]
                qu, qv = ORDERED_PAIRS_4_BALANCED[idx % len(ORDERED_PAIRS_4_BALANCED)]
                # Balance k0 across Z4
                k0 = idx % 4
                p_u = int(rng_pha.integers(0, 4))
                phases_list = [int(x) for x in rng_pha.integers(0, 4, size=4)]
                phases_list[qu] = p_u
                phases_list[qv] = (p_u + k0) % 4
                clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases_list[s]) for s in range(4)]
                pg_base = _place_int16_bursts(starts, clean_iq)
                t_step = 1 if (idx % 2 == 0) else -1
                pg_rot = rotate_page_slot_c64(pg_base, starts[qv], t_step % 4, half_only="full")
                k1 = (k0 + t_step) % 4
                pg0, pg1 = pg_base, pg_rot
                if int(rng_ord.integers(0, 2)) == 1:
                    pg0, pg1 = pg1, pg0
                    k0, k1 = k1, k0
                qa = _build_s22a_query(
                    query_id=f"s22a_{split}_S1_PHASE_{idx:06d}_a",
                    page_tag="a",
                    task_type="PHASE",
                    aliases=aliases,
                    expr=f"PHASE {aliases[qu]}>{aliases[qv]}",
                    option_map=(),
                    truth_output=str(k0),
                    truth_fields={"k": k0},
                    expr_spec={"u": qu, "v": qv},
                    meta={"s1_task": "PHASE", "u": qu, "v": qv, "t_step": t_step, "num_slots": 4},
                )
                qb = _build_s22a_query(
                    query_id=f"s22a_{split}_S1_PHASE_{idx:06d}_b",
                    page_tag="b",
                    task_type="PHASE",
                    aliases=aliases,
                    expr=f"PHASE {aliases[qu]}>{aliases[qv]}",
                    option_map=(),
                    truth_output=str(k1),
                    truth_fields={"k": k1},
                    expr_spec={"u": qu, "v": qv},
                    meta={"s1_task": "PHASE", "u": qu, "v": qv, "t_step": t_step, "num_slots": 4},
                )
                extra_meta = {"u": qu, "v": qv, "active_slots": [0, 1, 2, 3], "queried_slots": [qu, qv]}

            else:  # SEL (4-slot orthogonal even/odd masks * 1.25, SNR=12dB)
                num_slots = 4
                starts = sample_s22a_slot_starts(4, rng_lay)
                aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=s4_perm_alias)
                role_perm = ALL_S4_PERMS[(idx * 7 + int(rng_adr.integers(0, 24))) % 24]
                u1, v1, u2, v2 = role_perm
                p1 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                p2 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
                pil_bytes = [p1.tobytes(), p2.tobytes()]
                noises = _draw_page_noise_bursts_fp64(rng_noi, starts, root_snr)
                base0_iq = []
                for s in range(4):
                    if s in (u1, v1):
                        base0_iq.append(_synthesize_base0_quantized_burst(p1, noises[s], mask_fp64=even_mask, amp=SEL_ENG_AMP))
                    else:
                        base0_iq.append(_synthesize_base0_quantized_burst(p2, noises[s], mask_fp64=odd_mask, amp=SEL_ENG_AMP))
                pg_00 = _place_int16_bursts(starts, base0_iq)
                pg_pp = rotate_page_slot_c64(
                    rotate_page_slot_c64(pg_00, starts[v1], 1, half_only="full"), starts[v2], 1, half_only="full"
                )
                # Alternate pair-1 vs pair-2, and enforce exact 50/50 u<v vs u>v
                use_p1 = (idx % 2 == 0)
                tu, tv = (u1, v1) if use_p1 else (u2, v2)
                want_rev = ((idx // 2) % 2 == 1)
                if (tu < tv and want_rev) or (tu > tv and not want_rev):
                    qu, qv = tv, tu
                else:
                    qu, qv = tu, tv
                is_axis_mode = (idx % 4 == 3)  # 25% AXIS non-ortho contrast, 75% SIGN flip
                if is_axis_mode:
                    om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
                    v2l = {val: ltr for ltr, val in om}
                    # Rotate target tv from k=1 to k=0 (or k=2) for NON_ORTHO vs POS/NEG
                    pg_ortho = pg_pp
                    k_no = 3 if (idx % 8 < 4) else 1  # k=1+3=0 or k=1+1=2
                    pg_nonortho = rotate_page_slot_c64(pg_pp, starts[tv], k_no, half_only="full")
                    lbl_ortho = "POS" if (qu == tu) else "NEG"
                    lbl_no = "NON_ORTHO"
                    pg0, pg1 = pg_ortho, pg_nonortho
                    lbl0, lbl1 = lbl_ortho, lbl_no
                    if int(rng_ord.integers(0, 2)) == 1:
                        pg0, pg1 = pg1, pg0
                        lbl0, lbl1 = lbl1, lbl0
                    qa = _build_s22a_query(
                        query_id=f"s22a_{split}_S1_SEL_{idx:06d}_a",
                        page_tag="a",
                        task_type="AXIS",
                        aliases=aliases,
                        expr=f"AXIS {aliases[qu]}>{aliases[qv]}",
                        option_map=om,
                        truth_output=v2l[lbl0],
                        truth_fields={"label": lbl0},
                        expr_spec={"u": qu, "v": qv},
                        meta={"s1_task": "SEL", "sel_subtask": "AXIS", "u": qu, "v": qv, "num_slots": 4},
                    )
                    qb = _build_s22a_query(
                        query_id=f"s22a_{split}_S1_SEL_{idx:06d}_b",
                        page_tag="b",
                        task_type="AXIS",
                        aliases=aliases,
                        expr=f"AXIS {aliases[qu]}>{aliases[qv]}",
                        option_map=om,
                        truth_output=v2l[lbl1],
                        truth_fields={"label": lbl1},
                        expr_spec={"u": qu, "v": qv},
                        meta={"s1_task": "SEL", "sel_subtask": "AXIS", "u": qu, "v": qv, "num_slots": 4},
                    )
                else:
                    om = _shuffle_options(("POS", "NEG"), rng_ch)
                    v2l = {val: ltr for ltr, val in om}
                    pg0 = pg_pp
                    pg1 = rotate_page_slot_c64(pg_pp, starts[tv], 2, half_only="full")
                    lbl0 = "POS" if (qu == tu) else "NEG"
                    lbl1 = "NEG" if (qu == tu) else "POS"
                    if int(rng_ord.integers(0, 2)) == 1:
                        pg0, pg1 = pg1, pg0
                        lbl0, lbl1 = lbl1, lbl0
                    qa = _build_s22a_query(
                        query_id=f"s22a_{split}_S1_SEL_{idx:06d}_a",
                        page_tag="a",
                        task_type="SIGN",
                        aliases=aliases,
                        expr=f"SIGN {aliases[qu]}>{aliases[qv]}",
                        option_map=om,
                        truth_output=v2l[lbl0],
                        truth_fields={"label": lbl0},
                        expr_spec={"u": qu, "v": qv},
                        meta={"s1_task": "SEL", "sel_subtask": "SIGN", "u": qu, "v": qv, "num_slots": 4},
                    )
                    qb = _build_s22a_query(
                        query_id=f"s22a_{split}_S1_SEL_{idx:06d}_b",
                        page_tag="b",
                        task_type="SIGN",
                        aliases=aliases,
                        expr=f"SIGN {aliases[qu]}>{aliases[qv]}",
                        option_map=om,
                        truth_output=v2l[lbl1],
                        truth_fields={"label": lbl1},
                        expr_spec={"u": qu, "v": qv},
                        meta={"s1_task": "SEL", "sel_subtask": "SIGN", "u": qu, "v": qv, "num_slots": 4},
                    )
                extra_meta = {"u": qu, "v": qv, "role_slots": list(role_perm), "active_slots": [0, 1, 2, 3], "queried_slots": [qu, qv]}

            verify_c4_power_equal(pg0, pg1)
            assert qa.user_suffix == qb.user_suffix
            assert qa.truth_output != qb.truth_output
            if verify_oracles:
                verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
                verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)

            pools[task_name].append(
                S22APairRoot(
                    root_id=f"s22a_{split}_{panel_tag}_{idx:06d}",
                    split=split,
                    flow_name=task_name,
                    root_index=idx,
                    num_slots=num_slots,
                    starts=starts,
                    pairwise_distances=pairwise_distances(starts),
                    aliases=aliases,
                    snr_db=root_snr,
                    page_a=pg0,
                    page_b=pg1,
                    query_a=qa,
                    query_b=qb,
                    is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                    meta={**extra_meta, "alias_non_monotonic": (list(aliases) != sorted(aliases))},
                    provenance=_s22a_provenance(
                        split, panel_tag, idx, pil_bytes, [ns.tobytes() for ns in noises]
                    ),
                )
            )
    return pools


def audit_s22a_s1_coverage(s1_pools: dict[str, list[S22APairRoot]]) -> dict[str, Any]:
    """Audit full 4-slot (`S0..S3`) support, both edge directions, `S_4` relabeling & option remaps."""
    report: dict[str, Any] = {"tasks": {}, "all_tasks_have_s0_to_s3_support": True, "all_directed_have_both_dirs": True}
    for task_name, roots in s1_pools.items():
        slot_counts = {f"S{s}": 0 for s in range(4)}
        queried_slot_counts = {f"S{s}": 0 for s in range(4)}
        u_lt_v = 0
        u_gt_v = 0
        s4_perms_seen: set[tuple[int, ...]] = set()
        non_mono = 0
        option_maps_seen: set[tuple[tuple[str, str], ...]] = set()

        for r in roots:
            for s in r.meta.get("active_slots", []):
                slot_counts[f"S{s}"] += 1
            for s in r.meta.get("queried_slots", []):
                queried_slot_counts[f"S{s}"] += 1
            if "u" in r.meta and "v" in r.meta:
                if int(r.meta["u"]) < int(r.meta["v"]):
                    u_lt_v += 1
                else:
                    u_gt_v += 1
            if r.num_slots == 4:
                fam = next(f for f in PUBLIC_ALIAS_FAMILIES if set(r.aliases) == set(f))
                s4_perms_seen.add(tuple(fam.index(a) for a in r.aliases))
            if r.meta.get("alias_non_monotonic", False):
                non_mono += 1
            if r.query_a.option_map:
                option_maps_seen.add(r.query_a.option_map)

        has_all_4 = all(queried_slot_counts[f"S{s}"] > 0 for s in range(4))
        if not has_all_4:
            report["all_tasks_have_s0_to_s3_support"] = False
        if task_name in ("SIGN", "AXIS", "PHASE", "SEL") and (u_lt_v == 0 or u_gt_v == 0):
            report["all_directed_have_both_dirs"] = False

        report["tasks"][task_name] = {
            "n_roots": len(roots),
            "active_slot_counts": slot_counts,
            "queried_slot_counts": queried_slot_counts,
            "u_lt_v": u_lt_v,
            "u_gt_v": u_gt_v,
            "s4_alias_perms_covered": len(s4_perms_seen),
            "non_monotonic_alias_fraction": round(non_mono / float(max(1, len(roots))), 4),
            "unique_option_maps": len(option_maps_seen),
        }
    report["passed"] = bool(report["all_tasks_have_s0_to_s3_support"] and report["all_directed_have_both_dirs"])
    return report


# ---------------------------------------------------------------------------
# 2. Shared Stage 22A Multi-Page Panel Builders (`B1`, `B_ABST`, `B2+CF64`, `ENG-8`)
# ---------------------------------------------------------------------------

def build_s22a_b1_eval_panel(
    split: str,
    n_roots: int,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20B1Root]:
    """Build Stage 22A `B1` panel (3 slots, 6 formal eval queries/root + train extras) under `EMFF_STAGE22_HOST_1A_V1`."""
    roots: list[S20B1Root] = []
    for idx in range(int(n_roots)):
        rng_lay = derive_s22a_rng(split, "B1", idx, "layout")
        rng_pil = derive_s22a_rng(split, "B1", idx, "pilot")
        rng_noi = derive_s22a_rng(split, "B1", idx, "noise")
        rng_pha = derive_s22a_rng(split, "B1", idx, "phase")
        rng_adr = derive_s22a_rng(split, "B1", idx, "address")
        rng_ali = derive_s22a_rng(split, "B1", idx, "alias")

        starts = sample_s22a_slot_starts(3, rng_lay)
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

        aliases = _draw_aliases_s22a(3, rng_ali)
        om_e1 = _shuffle_options(("POS", "NEG"), derive_s22a_rng(split, "B1", idx, "choice:q:0"))
        om_e2 = _shuffle_options(("POS", "NEG"), derive_s22a_rng(split, "B1", idx, "choice:q:1"))
        om_e1r = _shuffle_options(("POS", "NEG"), derive_s22a_rng(split, "B1", idx, "choice:q:2"))
        om_e2r = _shuffle_options(("POS", "NEG"), derive_s22a_rng(split, "B1", idx, "choice:q:3"))

        def _mk_sign(qid: str, ptag: str, u: int, v: int, sign_val: int, om: tuple[tuple[str, str], ...]) -> S20QuerySpec:
            lbl = "POS" if sign_val > 0 else "NEG"
            v2l = {val: ltr for ltr, val in om}
            return _build_s22a_query(
                query_id=qid,
                page_tag=ptag,
                task_type="SIGN",
                aliases=aliases,
                expr=f"SIGN {aliases[u]}>{aliases[v]}",
                option_map=om,
                truth_output=v2l[lbl],
                truth_fields={"label": lbl},
                expr_spec={"u": u, "v": v},
                meta={"u": u, "v": v, "expected_sign": sign_val},
            )

        q_base = (
            _mk_sign(f"s22a_b1_{split}_{idx:06d}_base_e1", "base", anchor, leaf1, s1, om_e1),
            _mk_sign(f"s22a_b1_{split}_{idx:06d}_base_e2", "base", anchor, leaf2, s2, om_e2),
        )
        q_f1 = (
            _mk_sign(f"s22a_b1_{split}_{idx:06d}_f1_e1", "flip_leaf1", anchor, leaf1, -s1, om_e1),
            _mk_sign(f"s22a_b1_{split}_{idx:06d}_f1_e1rev", "flip_leaf1", leaf1, anchor, +s1, om_e1r),
        )
        q_f2 = (
            _mk_sign(f"s22a_b1_{split}_{idx:06d}_f2_e2", "flip_leaf2", anchor, leaf2, -s2, om_e2),
            _mk_sign(f"s22a_b1_{split}_{idx:06d}_f2_e2rev", "flip_leaf2", leaf2, anchor, +s2, om_e2r),
        )
        train_extras = {
            "base_e1rev": _mk_sign(f"s22a_b1_{split}_{idx:06d}_tr_base_e1rev", "base", leaf1, anchor, -s1, om_e1r),
            "base_e2rev": _mk_sign(f"s22a_b1_{split}_{idx:06d}_tr_base_e2rev", "base", leaf2, anchor, -s2, om_e2r),
            "f2_e1_stable": _mk_sign(f"s22a_b1_{split}_{idx:06d}_tr_f2_e1", "flip_leaf2", anchor, leaf1, s1, om_e1),
            "f1_e2_stable": _mk_sign(f"s22a_b1_{split}_{idx:06d}_tr_f1_e2", "flip_leaf1", anchor, leaf2, s2, om_e2),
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
                root_id=f"s22a_B1_{split}_{idx:06d}",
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
                provenance=_s22a_provenance(split, "B1", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises]),
            )
        )
    return roots


def build_s22a_ab_eval_panel(
    split: str,
    n_roots: int,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20AbstRoot]:
    """Build Stage 22A `B_ABST` (`AB`) panel (3 slots, 4 C4 pages, 4 AXIS queries/root)."""
    phase_defs = (("k0", 0, "NON_ORTHO"), ("k1_pos", 1, "POS"), ("k2_pi", 2, "NON_ORTHO"), ("k3_neg", 3, "NEG"))
    roots: list[S20AbstRoot] = []
    for idx in range(int(n_roots)):
        rng_lay = derive_s22a_rng(split, "AB", idx, "layout")
        rng_pil = derive_s22a_rng(split, "AB", idx, "pilot")
        rng_noi = derive_s22a_rng(split, "AB", idx, "noise")
        rng_adr = derive_s22a_rng(split, "AB", idx, "address")
        rng_ali = derive_s22a_rng(split, "AB", idx, "alias")
        rng_ch = derive_s22a_rng(split, "AB", idx, "choice:q:0")

        starts = sample_s22a_slot_starts(3, rng_lay)
        perm_roles = [int(x) for x in rng_adr.permutation(3)]
        u_slot, v_slot, d_slot = perm_roles[0], perm_roles[1], perm_roles[2]

        if min(u_slot, v_slot) < d_slot:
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

        aliases = _draw_aliases_s22a(3, rng_ali)
        om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        queries_by_page: dict[str, tuple[S20QuerySpec, ...]] = {}
        for ptag, k_rot, lbl in phase_defs:
            q = _build_s22a_query(
                query_id=f"s22a_ab_{split}_{idx:06d}_{ptag}",
                page_tag=ptag,
                task_type="AXIS",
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
                root_id=f"s22a_AB_{split}_{idx:06d}",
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
                provenance=_s22a_provenance(split, "AB", idx, pil_bytes, [ns.tobytes() for ns in noises]),
            )
        )
    return roots


def build_s22a_b2_eval_panel(
    split: str,
    n_roots: int,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20B2Root]:
    """Build Stage 22A `B2` panel (5 jump + 2 SUM comp = 7 formal queries) + bound `CF64` (11 extra queries)."""
    roots: list[S20B2Root] = []
    for idx in range(int(n_roots)):
        rng_lay = derive_s22a_rng(split, "B2", idx, "layout")
        rng_pil = derive_s22a_rng(split, "B2", idx, "pilot")
        rng_noi = derive_s22a_rng(split, "B2", idx, "noise")
        rng_pha = derive_s22a_rng(split, "B2", idx, "phase")
        rng_adr = derive_s22a_rng(split, "B2", idx, "address")
        rng_ali = derive_s22a_rng(split, "B2", idx, "alias")
        rng_del = derive_s22a_rng(split, "B2", idx, "delta")
        rng_aug = derive_s22a_rng(split, "B2", idx, "augment")

        starts = sample_s22a_slot_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]

        phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
        pi = tuple(int(x) for x in rng_adr.permutation(4))
        aliases = _draw_aliases_s22a(4, rng_ali)
        delta1 = int(rng_del.integers(0, 2))
        delta2 = int(rng_del.integers(0, 2))

        clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
        pg_clean = _place_int16_bursts(starts, clean_iq)
        pages_by_tag: dict[str, np.ndarray] = {"CLEAN": pg_clean}
        for s_j in range(4):
            pages_by_tag[f"S{s_j}"] = rotate_page_slot_c64(pg_clean, starts[s_j], 2, half_only="h1")

        om_jump = _shuffle_options(
            ("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]),
            derive_s22a_rng(split, "B2", idx, "choice:q:0"),
        )
        v2l_j = {val: ltr for ltr, val in om_jump}
        om_c1 = _shuffle_options(("0", "1", "2", "3"), derive_s22a_rng(split, "B2", idx, "choice:q:1"))
        om_c2 = _shuffle_options(("0", "1", "2", "3"), derive_s22a_rng(split, "B2", idx, "choice:q:2"))

        e1_c1, e2_c1 = (pi[0], pi[1]), (pi[2], pi[3])
        e1_c2, e2_c2 = (pi[0], pi[2]), (pi[3], pi[2])

        q_c1 = make_s22a_sum_query(
            qid=f"s22a_b2_{split}_{idx:06d}_comp1",
            ptag="CLEAN",
            aliases=aliases,
            e1=e1_c1,
            e2=e2_c1,
            delta=delta1,
            phases=phases,
            om=om_c1,
            meta={"task": "comp", "comp_name": "comp1", "pi": list(pi)},
        )
        q_c2 = make_s22a_sum_query(
            qid=f"s22a_b2_{split}_{idx:06d}_comp2",
            ptag="CLEAN",
            aliases=aliases,
            e1=e1_c2,
            e2=e2_c2,
            delta=delta2,
            phases=phases,
            om=om_c2,
            meta={"task": "comp", "comp_name": "comp2", "pi": list(pi)},
        )

        queries_by_page: dict[str, tuple[S20QuerySpec, ...]] = {}
        for ptag in ("CLEAN", "S0", "S1", "S2", "S3"):
            lbl = "CLEAN" if ptag == "CLEAN" else aliases[int(ptag[1])]
            jq = _build_s22a_query(
                query_id=f"s22a_b2_{split}_{idx:06d}_jump_{ptag}",
                page_tag=ptag,
                task_type="JUMP",
                aliases=aliases,
                expr="JUMP",
                option_map=om_jump,
                truth_output=v2l_j[lbl],
                truth_fields={"label": lbl},
                expr_spec={},
                meta={"task": "jump", "target": ptag},
            )
            queries_by_page[ptag] = (jq, q_c1, q_c2) if ptag == "CLEAN" else (jq,)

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
        for tag, sh in (("c1_T1_p1", {pi[1]: 1}), ("c1_T2_p1", {pi[3]: 1}), ("c1_T1_p1_T2_m1", {pi[1]: 1, pi[3]: 3})):
            cf_pages[tag] = _rot_page_multi(sh)
            cf_qs.append(
                make_s22a_sum_query(
                    qid=f"s22a_b2_{split}_{idx:06d}_cf_{tag}",
                    ptag=tag,
                    aliases=aliases,
                    e1=e1_c1,
                    e2=e2_c1,
                    delta=delta1,
                    phases=_rot_phases(phases, sh),
                    om=om_c1,
                    meta={"task": "cf", "comp_name": "comp1", "cf_kind": tag},
                )
            )
        cf_qs.append(
            make_s22a_sum_query(
                qid=f"s22a_b2_{split}_{idx:06d}_cf_c1_flip_delta",
                ptag="CLEAN",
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
            make_s22a_sum_query(
                qid=f"s22a_b2_{split}_{idx:06d}_cf_c1_shift_opts",
                ptag="CLEAN",
                aliases=aliases,
                e1=e1_c1,
                e2=e2_c1,
                delta=delta1,
                phases=phases,
                om=cyclic_left_shift_option_map(om_c1),
                meta={"task": "cf", "comp_name": "comp1", "cf_kind": "c1_shift_opts"},
            )
        )
        for tag, sh in (
            ("c2_T1_p1", {pi[0]: 3}),
            ("c2_T2_p1", {pi[3]: 3}),
            ("c2_T1_p1_T2_m1", {pi[0]: 3, pi[3]: 1}),
            ("c2_shared_pi2_p1", {pi[2]: 1}),
        ):
            cf_pages[tag] = _rot_page_multi(sh)
            cf_qs.append(
                make_s22a_sum_query(
                    qid=f"s22a_b2_{split}_{idx:06d}_cf_{tag}",
                    ptag=tag,
                    aliases=aliases,
                    e1=e1_c2,
                    e2=e2_c2,
                    delta=delta2,
                    phases=_rot_phases(phases, sh),
                    om=om_c2,
                    meta={"task": "cf", "comp_name": "comp2", "cf_kind": tag},
                )
            )
        cf_qs.append(
            make_s22a_sum_query(
                qid=f"s22a_b2_{split}_{idx:06d}_cf_c2_flip_delta",
                ptag="CLEAN",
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
            make_s22a_sum_query(
                qid=f"s22a_b2_{split}_{idx:06d}_cf_c2_shift_opts",
                ptag="CLEAN",
                aliases=aliases,
                e1=e1_c2,
                e2=e2_c2,
                delta=delta2,
                phases=phases,
                om=cyclic_left_shift_option_map(om_c2),
                meta={"task": "cf", "comp_name": "comp2", "cf_kind": "c2_shift_opts"},
            )
        )
        assert len(cf_qs) == 11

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
                root_id=f"s22a_B2_{split}_{idx:06d}",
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
                provenance=_s22a_provenance(split, "B2", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises]),
            )
        )
    return roots


def build_s22a_eng8_regression(
    split: str = "eng_8_reg",
    n_roots: int = 8,
    *,
    snr_db: float = SEL_ENG_SNR_DB,
    verify_oracles: bool = True,
) -> list[S20SelEngRoot]:
    """Build Stage 22A `ENG-8` regression stress set (EXPLICITLY labeled NOT unseen blind!)."""
    even_mask = np.zeros(BURST_LEN, dtype=np.float64)
    even_mask[0::2] = 1.0
    odd_mask = np.zeros(BURST_LEN, dtype=np.float64)
    odd_mask[1::2] = 1.0
    roots: list[S20SelEngRoot] = []

    for idx in range(int(n_roots)):
        rng_lay = derive_s22a_rng(split, "ENG", idx, "layout")
        rng_pil = derive_s22a_rng(split, "ENG", idx, "pilot")
        rng_noi = derive_s22a_rng(split, "ENG", idx, "noise")
        rng_adr = derive_s22a_rng(split, "ENG", idx, "address")
        rng_ali = derive_s22a_rng(split, "ENG", idx, "alias")

        starts = sample_s22a_slot_starts(4, rng_lay)
        perm_roles = [int(x) for x in rng_adr.permutation(4)]
        u1, v1, u2, v2 = perm_roles[0], perm_roles[1], perm_roles[2], perm_roles[3]
        p1 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        p2 = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        pil_bytes = [p1.tobytes(), p2.tobytes()]
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)

        base0_iq = []
        for s in range(4):
            if s in (u1, v1):
                base0_iq.append(_synthesize_base0_quantized_burst(p1, noises[s], mask_fp64=even_mask, amp=SEL_ENG_AMP))
            else:
                base0_iq.append(_synthesize_base0_quantized_burst(p2, noises[s], mask_fp64=odd_mask, amp=SEL_ENG_AMP))

        pg_00 = _place_int16_bursts(starts, base0_iq)
        pg_pp = rotate_page_slot_c64(
            rotate_page_slot_c64(pg_00, starts[v1], 1, half_only="full"), starts[v2], 1, half_only="full"
        )
        pg_mp = rotate_page_slot_c64(pg_pp, starts[v1], 2, half_only="full")
        pg_pm = rotate_page_slot_c64(pg_pp, starts[v2], 2, half_only="full")
        pg_mm = rotate_page_slot_c64(pg_mp, starts[v2], 2, half_only="full")
        pg_unc1_k0 = rotate_page_slot_c64(pg_pp, starts[v1], 3, half_only="full")
        pg_unc1_k2 = rotate_page_slot_c64(pg_pp, starts[v1], 1, half_only="full")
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
        for pg in pages_by_tag.values():
            verify_c4_power_equal(pg_pp, pg)

        aliases = _draw_aliases_s22a(4, rng_ali)
        om_p1_sign = _shuffle_options(("POS", "NEG"), derive_s22a_rng(split, "ENG", idx, "choice:q:0"))
        om_p2_sign = _shuffle_options(("POS", "NEG"), derive_s22a_rng(split, "ENG", idx, "choice:q:1"))
        om_p1_axis = _shuffle_options(("POS", "NEG", "NON_ORTHO"), derive_s22a_rng(split, "ENG", idx, "choice:q:2"))
        om_p2_axis = _shuffle_options(("POS", "NEG", "NON_ORTHO"), derive_s22a_rng(split, "ENG", idx, "choice:q:3"))

        def _mk_s(qid: str, ptag: str, u: int, v: int, pos_bool: bool, om: tuple[tuple[str, str], ...], role: str) -> S20QuerySpec:
            lbl = "POS" if pos_bool else "NEG"
            v2l = {val: ltr for ltr, val in om}
            return _build_s22a_query(
                query_id=qid,
                page_tag=ptag,
                task_type="SIGN",
                aliases=aliases,
                expr=f"SIGN {aliases[u]}>{aliases[v]}",
                option_map=om,
                truth_output=v2l[lbl],
                truth_fields={"label": lbl},
                expr_spec={"u": u, "v": v},
                meta={"role": role, "panel_role": "REGRESSION_STRESS_SET_NOT_UNSEEN_BLIND", "is_unseen_blind": False},
            )

        def _mk_a(qid: str, ptag: str, u: int, v: int, lbl: str, om: tuple[tuple[str, str], ...], role: str) -> S20QuerySpec:
            v2l = {val: ltr for ltr, val in om}
            return _build_s22a_query(
                query_id=qid,
                page_tag=ptag,
                task_type="AXIS",
                aliases=aliases,
                expr=f"AXIS {aliases[u]}>{aliases[v]}",
                option_map=om,
                truth_output=v2l[lbl],
                truth_fields={"label": lbl},
                expr_spec={"u": u, "v": v},
                meta={"role": role, "panel_role": "REGRESSION_STRESS_SET_NOT_UNSEEN_BLIND", "is_unseen_blind": False},
            )

        queries_by_page: dict[str, tuple[S20QuerySpec, ...]] = {}
        for ptag, p1_pos, p2_pos in (("++", True, True), ("-+", False, True), ("+-", True, False), ("--", False, False)):
            queries_by_page[ptag] = (
                _mk_s(f"s22a_eng_{split}_{idx:06d}_{ptag}_p1fwd", ptag, u1, v1, p1_pos, om_p1_sign, "p1_fwd"),
                _mk_s(f"s22a_eng_{split}_{idx:06d}_{ptag}_p1rev", ptag, v1, u1, not p1_pos, om_p1_sign, "p1_rev"),
                _mk_s(f"s22a_eng_{split}_{idx:06d}_{ptag}_p2fwd", ptag, u2, v2, p2_pos, om_p2_sign, "p2_fwd"),
                _mk_s(f"s22a_eng_{split}_{idx:06d}_{ptag}_p2rev", ptag, v2, u2, not p2_pos, om_p2_sign, "p2_rev"),
            )
        for ptag in ("unc1_k0", "unc1_k2"):
            queries_by_page[ptag] = (
                _mk_a(f"s22a_eng_{split}_{idx:06d}_{ptag}_p1axis", ptag, u1, v1, "NON_ORTHO", om_p1_axis, "unc_p1_axis"),
                _mk_s(f"s22a_eng_{split}_{idx:06d}_{ptag}_p2fwd", ptag, u2, v2, True, om_p2_sign, "unc_p2_fwd"),
            )
        sel_p1_axis = {
            "++": _mk_a(f"s22a_eng_{split}_{idx:06d}_pp_p1axis", "++", u1, v1, "POS", om_p1_axis, "sel_p1_axis"),
            "-+": _mk_a(f"s22a_eng_{split}_{idx:06d}_mp_p1axis", "-+", u1, v1, "NEG", om_p1_axis, "sel_p1_axis"),
            "unc1_k0": queries_by_page["unc1_k0"][0],
            "unc1_k2": queries_by_page["unc1_k2"][0],
        }
        sel_p2_axis = {
            "++": _mk_a(f"s22a_eng_{split}_{idx:06d}_pp_p2axis", "++", u2, v2, "POS", om_p2_axis, "sel_p2_axis"),
            "+-": _mk_a(f"s22a_eng_{split}_{idx:06d}_pm_p2axis", "+-", u2, v2, "NEG", om_p2_axis, "sel_p2_axis"),
            "unc2_k0": _mk_a(f"s22a_eng_{split}_{idx:06d}_unc2k0_p2axis", "unc2_k0", u2, v2, "NON_ORTHO", om_p2_axis, "sel_p2_axis"),
            "unc2_k2": _mk_a(f"s22a_eng_{split}_{idx:06d}_unc2k2_p2axis", "unc2_k2", u2, v2, "NON_ORTHO", om_p2_axis, "sel_p2_axis"),
        }

        if verify_oracles:
            st_cache: dict[str, QuantizedOperatorState] = {}
            for ptag, qs in queries_by_page.items():
                for q in qs:
                    st_cache[ptag] = verify_dual_oracles_for_query(
                        pages_by_tag[ptag], starts, q, aliases_by_slot=aliases, precomputed_state=st_cache.get(ptag)
                    )

        roots.append(
            S20SelEngRoot(
                root_id=f"s22a_ENG_{split}_{idx:06d}",
                split=split,
                panel="ENG",
                root_index=idx,
                starts=(starts[0], starts[1], starts[2], starts[3]),
                pairwise_distances=pairwise_distances(starts),
                role_slots=(u1, v1, u2, v2),
                aliases=(aliases[0], aliases[1], aliases[2], aliases[3]),
                pages_by_tag=pages_by_tag,
                queries_by_page=queries_by_page,
                sel_p1_axis_queries=sel_p1_axis,
                sel_p2_axis_queries=sel_p2_axis,
                provenance=_s22a_provenance(
                    split,
                    "ENG",
                    idx,
                    pil_bytes,
                    [ns.tobytes() for ns in noises],
                    extra={"panel_role": "REGRESSION_STRESS_SET_NOT_UNSEEN_BLIND", "is_unseen_blind": False},
                ),
            )
        )
    return roots


# ---------------------------------------------------------------------------
# 3. Mandatory A-D0R 16-Root Recovery Manifest (From Saved A-S1 Checkpoint)
# ---------------------------------------------------------------------------

def build_s22a_d0r_manifest(
    split: str = "a_d0r_fit",
    n_roots: int = 16,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> dict[str, Any]:
    """Build `A-D0R` 16-root recovery manifest (eval panels + 4 balanced training pair pools)."""
    b1_roots = build_s22a_b1_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles)
    ab_roots = build_s22a_ab_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles)
    b2_roots = build_s22a_b2_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles)

    train_pools: dict[str, list[S22APairRoot]] = {flow: [] for flow in S22A_S2_FLOWS}

    # B1: 6 pairs/root
    for r in b1_roots:
        q_b_e1, q_b_e2 = r.queries_by_page["base"]
        q_f1_e1, q_f1_e1r = r.queries_by_page["flip_leaf1"]
        q_f2_e2, q_f2_e2r = r.queries_by_page["flip_leaf2"]
        specs = [
            ("e1_fwd", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf1"], q_b_e1, q_f1_e1),
            ("e1_rev", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf1"], r.train_extra_queries["base_e1rev"], q_f1_e1r),
            ("e1_stab", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf2"], q_b_e1, r.train_extra_queries["f2_e1_stable"]),
            ("e2_fwd", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf2"], q_b_e2, q_f2_e2),
            ("e2_rev", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf2"], r.train_extra_queries["base_e2rev"], q_f2_e2r),
            ("e2_stab", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf1"], q_b_e2, r.train_extra_queries["f1_e2_stable"]),
        ]
        for suf, pa, pb, qa, qb in specs:
            train_pools["B1"].append(
                S22APairRoot(
                    root_id=f"{r.root_id}_{suf}",
                    split=split,
                    flow_name="B1",
                    root_index=r.root_index,
                    num_slots=3,
                    starts=r.starts,
                    pairwise_distances=r.pairwise_distances,
                    aliases=r.aliases,
                    snr_db=snr_db,
                    page_a=pa,
                    page_b=pb,
                    query_a=qa,
                    query_b=qb,
                    is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                    meta={"pair_kind": f"d0r_b1_{suf}"},
                    provenance=r.provenance,
                )
            )

    # B_ABST: 6 pairs/root
    ab_specs = (("k0", "k1_pos"), ("k0", "k3_neg"), ("k2_pi", "k1_pos"), ("k2_pi", "k3_neg"), ("k1_pos", "k3_neg"), ("k0", "k2_pi"))
    for r in ab_roots:
        for pa_t, pb_t in ab_specs:
            qa = r.queries_by_page[pa_t][0]
            qb = r.queries_by_page[pb_t][0]
            train_pools["B_ABST"].append(
                S22APairRoot(
                    root_id=f"{r.root_id}_{pa_t}_vs_{pb_t}",
                    split=split,
                    flow_name="B_ABST",
                    root_index=r.root_index,
                    num_slots=3,
                    starts=r.starts,
                    pairwise_distances=r.pairwise_distances,
                    aliases=r.aliases,
                    snr_db=snr_db,
                    page_a=r.pages_by_tag[pa_t],
                    page_b=r.pages_by_tag[pb_t],
                    query_a=qa,
                    query_b=qb,
                    is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                    meta={"pair_kind": f"d0r_ab_{pa_t}_{pb_t}"},
                    provenance=r.provenance,
                )
            )

    # B2-jump (4 pairs/root) & B2-comp (4 pairs/root)
    for r in b2_roots:
        jq_clean = r.queries_by_page["CLEAN"][0]
        for j_tag in ("S0", "S1", "S2", "S3"):
            qb = r.queries_by_page[j_tag][0]
            train_pools["B2-jump"].append(
                S22APairRoot(
                    root_id=f"{r.root_id}_jump_{j_tag}",
                    split=split,
                    flow_name="B2-jump",
                    root_index=r.root_index,
                    num_slots=4,
                    starts=r.starts,
                    pairwise_distances=r.pairwise_distances,
                    aliases=r.aliases,
                    snr_db=snr_db,
                    page_a=r.pages_by_tag["CLEAN"],
                    page_b=r.pages_by_tag[j_tag],
                    query_a=jq_clean,
                    query_b=qb,
                    is_first_id_diff=(jq_clean.truth_output[0] != qb.truth_output[0]),
                    meta={"pair_kind": f"d0r_jump_{j_tag}"},
                    provenance=r.provenance,
                )
            )

        q_c1 = r.queries_by_page["CLEAN"][1]
        q_c2 = r.queries_by_page["CLEAN"][2]
        pi = r.pi
        comp_defs = [
            ("comp1", q_c1, (pi[0], pi[1]), (pi[2], pi[3]), r.deltas[0], pi[1], +1, pi[3], +1),
            ("comp2", q_c2, (pi[0], pi[2]), (pi[3], pi[2]), r.deltas[1], pi[0], -1, pi[3], -1),
        ]
        for cname, q_base, e1, e2, delta, s_t1, sign_t1, s_t2, sign_t2 in comp_defs:
            t1, t2 = r.train_comp_t[cname]
            for op_name, slot_rot, sign_rot, t_val in (("T1", s_t1, sign_t1, t1), ("T2", s_t2, sign_t2, t2)):
                k_shift = (sign_rot * t_val) % 4
                pg_cf = rotate_page_slot_c64(r.pages_by_tag["CLEAN"], r.starts[slot_rot], k_shift, half_only="full")
                ph_cf = list(r.phases_z4)
                ph_cf[slot_rot] = (ph_cf[slot_rot] + k_shift) % 4
                q_cf = make_s22a_sum_query(
                    qid=f"{r.root_id}_{cname}_{op_name}_t{t_val}",
                    ptag=f"{cname}_{op_name}",
                    aliases=r.aliases,
                    e1=e1,
                    e2=e2,
                    delta=delta,
                    phases=ph_cf,
                    om=q_base.option_map,
                    meta={"task": "d0r_comp_train", "comp_name": cname, "op": op_name, "t": t_val},
                )
                if verify_oracles:
                    verify_dual_oracles_for_query(pg_cf, r.starts, q_cf, aliases_by_slot=r.aliases)
                train_pools["B2-comp"].append(
                    S22APairRoot(
                        root_id=f"{r.root_id}_{cname}_{op_name}",
                        split=split,
                        flow_name="B2-comp",
                        root_index=r.root_index,
                        num_slots=4,
                        starts=r.starts,
                        pairwise_distances=r.pairwise_distances,
                        aliases=r.aliases,
                        snr_db=snr_db,
                        page_a=r.pages_by_tag["CLEAN"],
                        page_b=pg_cf,
                        query_a=q_base,
                        query_b=q_cf,
                        is_first_id_diff=(q_base.truth_output[0] != q_cf.truth_output[0]),
                        meta={
                            "pair_kind": f"d0r_{cname}_{op_name}",
                            "structural_class": q_base.meta["structural_class"],
                        },
                        provenance=r.provenance,
                    )
                )

    return {
        "split": split,
        "n_roots_per_panel": len(b1_roots),
        "eval_panels": {"B1": b1_roots, "B_ABST": ab_roots, "B2": b2_roots},
        "train_pools": train_pools,
    }


# ---------------------------------------------------------------------------
# 4. Mandatory A-S2 Balanced Compositional Training Pools (4 Flows x 256 Roots)
# ---------------------------------------------------------------------------

def build_s22a_s2_pools(
    split: str = "a_s2_fit",
    n_per_flow: int = 256,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> dict[str, list[S22APairRoot]]:
    """Build `A-S2` 4 balanced flows (`B1`, `B_ABST`, `B2-jump`, `B2-comp`), `n_per_flow` independent roots/flow.

    In `B2-comp`, explicitly balances all 32 combinations of `(k1, k2, d) in Z4 x Z4 x {0, 1}`
    (`8` roots per combo when `n_per_flow=256`) with zero degenerate queries and explicit
    `structural_class` tags (`four_distinct` / `shared_node`).
    """
    n = int(n_per_flow)
    if n < 1:
        raise ValueError(f"n_per_flow must be >= 1, got {n}")
    pools: dict[str, list[S22APairRoot]] = {flow: [] for flow in S22A_S2_FLOWS}

    # Flow 1: B1 (256 independent roots, 1 counterfactual pair/root)
    for idx in range(n):
        rng_lay = derive_s22a_rng(split, "S2_B1", idx, "layout")
        rng_pil = derive_s22a_rng(split, "S2_B1", idx, "pilot")
        rng_noi = derive_s22a_rng(split, "S2_B1", idx, "noise")
        rng_pha = derive_s22a_rng(split, "S2_B1", idx, "phase")
        rng_adr = derive_s22a_rng(split, "S2_B1", idx, "address")
        rng_ali = derive_s22a_rng(split, "S2_B1", idx, "alias")
        rng_ch = derive_s22a_rng(split, "S2_B1", idx, "choice:q:0")
        rng_ord = derive_s22a_rng(split, "S2_B1", idx, "order")

        starts = sample_s22a_slot_starts(3, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(3)]
        anchor = idx % 3
        leaves = [s for s in range(3) if s != anchor]
        target_leaf = leaves[(idx // 3) % 2]
        other_leaf = leaves[1] if target_leaf == leaves[0] else leaves[0]
        rev = ((idx // 6) % 2 == 1)
        s_t = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
        s_o = 1 if int(rng_pha.integers(0, 2)) == 0 else -1
        k_map = {anchor: 0, target_leaf: (1 if s_t > 0 else 3), other_leaf: (1 if s_o > 0 else 3)}
        base_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], k_map[s]) for s in range(3)]
        pg0 = _place_int16_bursts(starts, base_iq)
        # 5/6 flip target_leaf, 1/6 stability (flip other_leaf)
        is_stab = (idx % 6 == 5)
        if is_stab:
            pg1 = rotate_page_slot_c64(pg0, starts[other_leaf], 2, half_only="full")
        else:
            pg1 = rotate_page_slot_c64(pg0, starts[target_leaf], 2, half_only="full")
        qu, qv = (target_leaf, anchor) if rev else (anchor, target_leaf)
        eff0 = -s_t if rev else s_t
        lbl0 = "POS" if eff0 > 0 else "NEG"
        lbl1 = lbl0 if is_stab else ("NEG" if eff0 > 0 else "POS")
        if int(rng_ord.integers(0, 2)) == 1:
            pg0, pg1 = pg1, pg0
            lbl0, lbl1 = lbl1, lbl0
        aliases = _draw_aliases_s22a(3, rng_ali)
        om = _shuffle_options(("POS", "NEG"), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        qa = _build_s22a_query(
            query_id=f"s22a_{split}_S2_B1_{idx:06d}_a", page_tag="a", task_type="SIGN", aliases=aliases,
            expr=f"SIGN {aliases[qu]}>{aliases[qv]}", option_map=om, truth_output=v2l[lbl0],
            truth_fields={"label": lbl0}, expr_spec={"u": qu, "v": qv}, meta={"flow": "B1", "is_stab": is_stab},
        )
        qb = _build_s22a_query(
            query_id=f"s22a_{split}_S2_B1_{idx:06d}_b", page_tag="b", task_type="SIGN", aliases=aliases,
            expr=f"SIGN {aliases[qu]}>{aliases[qv]}", option_map=om, truth_output=v2l[lbl1],
            truth_fields={"label": lbl1}, expr_spec={"u": qu, "v": qv}, meta={"flow": "B1", "is_stab": is_stab},
        )
        verify_c4_power_equal(pg0, pg1)
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        pools["B1"].append(
            S22APairRoot(
                root_id=f"s22a_{split}_S2_B1_{idx:06d}", split=split, flow_name="B1", root_index=idx,
                num_slots=3, starts=starts, pairwise_distances=pairwise_distances(starts), aliases=aliases,
                snr_db=snr_db, page_a=pg0, page_b=pg1, query_a=qa, query_b=qb,
                is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                meta={"u": qu, "v": qv, "is_stab": is_stab},
                provenance=_s22a_provenance(split, "S2_B1", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises]),
            )
        )

    # Flow 2: B_ABST (256 independent roots, 1 counterfactual pair/root)
    ab_all_pairs = ABST_CROSS_PHASE_PAIRS + ((0, 2),)
    k_to_lbl = {0: "NON_ORTHO", 1: "POS", 2: "NON_ORTHO", 3: "NEG"}
    for idx in range(n):
        rng_lay = derive_s22a_rng(split, "S2_AB", idx, "layout")
        rng_pil = derive_s22a_rng(split, "S2_AB", idx, "pilot")
        rng_noi = derive_s22a_rng(split, "S2_AB", idx, "noise")
        rng_ali = derive_s22a_rng(split, "S2_AB", idx, "alias")
        rng_ch = derive_s22a_rng(split, "S2_AB", idx, "choice:q:0")
        rng_ord = derive_s22a_rng(split, "S2_AB", idx, "order")

        starts = sample_s22a_slot_starts(3, rng_lay)
        qu, qv = ORDERED_PAIRS_3_BALANCED[idx % len(ORDERED_PAIRS_3_BALANCED)]
        d_slot = next(s for s in range(3) if s not in (qu, qv))
        p_sh = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        p_dc = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        pil_bytes = [p_sh.tobytes(), p_dc.tobytes()]
        slot_pilots = [p_dc if s == d_slot else p_sh for s in range(3)]
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(slot_pilots[s], noises[s]) for s in range(3)]
        pg_k0 = _place_int16_bursts(starts, base0_iq)
        ka, kb = ab_all_pairs[idx % len(ab_all_pairs)]
        if int(rng_ord.integers(0, 2)) == 1:
            ka, kb = kb, ka
        pg0 = rotate_page_slot_c64(pg_k0, starts[qv], ka, half_only="full")
        pg1 = rotate_page_slot_c64(pg_k0, starts[qv], kb, half_only="full")
        aliases = _draw_aliases_s22a(3, rng_ali)
        om = _shuffle_options(("POS", "NEG", "NON_ORTHO"), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        lbl0, lbl1 = k_to_lbl[ka], k_to_lbl[kb]
        qa = _build_s22a_query(
            query_id=f"s22a_{split}_S2_AB_{idx:06d}_a", page_tag="a", task_type="AXIS", aliases=aliases,
            expr=f"AXIS {aliases[qu]}>{aliases[qv]}", option_map=om, truth_output=v2l[lbl0],
            truth_fields={"label": lbl0}, expr_spec={"u": qu, "v": qv}, meta={"flow": "B_ABST", "ka": ka, "kb": kb},
        )
        qb = _build_s22a_query(
            query_id=f"s22a_{split}_S2_AB_{idx:06d}_b", page_tag="b", task_type="AXIS", aliases=aliases,
            expr=f"AXIS {aliases[qu]}>{aliases[qv]}", option_map=om, truth_output=v2l[lbl1],
            truth_fields={"label": lbl1}, expr_spec={"u": qu, "v": qv}, meta={"flow": "B_ABST", "ka": ka, "kb": kb},
        )
        verify_c4_power_equal(pg0, pg1)
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        pools["B_ABST"].append(
            S22APairRoot(
                root_id=f"s22a_{split}_S2_AB_{idx:06d}", split=split, flow_name="B_ABST", root_index=idx,
                num_slots=3, starts=starts, pairwise_distances=pairwise_distances(starts), aliases=aliases,
                snr_db=snr_db, page_a=pg0, page_b=pg1, query_a=qa, query_b=qb,
                is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                meta={"u": qu, "v": qv, "ka": ka, "kb": kb},
                provenance=_s22a_provenance(split, "S2_AB", idx, pil_bytes, [ns.tobytes() for ns in noises]),
            )
        )

    # Flow 3: B2-jump (256 independent roots, 1 counterfactual pair/root, balanced S0..S3)
    for idx in range(n):
        rng_lay = derive_s22a_rng(split, "S2_B2JUMP", idx, "layout")
        rng_pil = derive_s22a_rng(split, "S2_B2JUMP", idx, "pilot")
        rng_noi = derive_s22a_rng(split, "S2_B2JUMP", idx, "noise")
        rng_pha = derive_s22a_rng(split, "S2_B2JUMP", idx, "phase")
        rng_ali = derive_s22a_rng(split, "S2_B2JUMP", idx, "alias")
        rng_ch = derive_s22a_rng(split, "S2_B2JUMP", idx, "choice:q:0")
        rng_ord = derive_s22a_rng(split, "S2_B2JUMP", idx, "order")

        starts = sample_s22a_slot_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]
        phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
        clean_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
        pg_clean = _place_int16_bursts(starts, clean_iq)
        j_slot = idx % 4
        pg_jump = rotate_page_slot_c64(pg_clean, starts[j_slot], 2, half_only="h1")
        aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=ALL_S4_PERMS[idx % 24])
        om = _shuffle_options(("CLEAN", aliases[0], aliases[1], aliases[2], aliases[3]), rng_ch)
        v2l = {val: ltr for ltr, val in om}
        lbl0, lbl1 = "CLEAN", aliases[j_slot]
        pg0, pg1 = pg_clean, pg_jump
        if int(rng_ord.integers(0, 2)) == 1:
            pg0, pg1 = pg1, pg0
            lbl0, lbl1 = lbl1, lbl0
        qa = _build_s22a_query(
            query_id=f"s22a_{split}_S2_B2JUMP_{idx:06d}_a", page_tag="a", task_type="JUMP", aliases=aliases,
            expr="JUMP", option_map=om, truth_output=v2l[lbl0], truth_fields={"label": lbl0},
            expr_spec={}, meta={"flow": "B2-jump", "jump_slot": j_slot},
        )
        qb = _build_s22a_query(
            query_id=f"s22a_{split}_S2_B2JUMP_{idx:06d}_b", page_tag="b", task_type="JUMP", aliases=aliases,
            expr="JUMP", option_map=om, truth_output=v2l[lbl1], truth_fields={"label": lbl1},
            expr_spec={}, meta={"flow": "B2-jump", "jump_slot": j_slot},
        )
        verify_c4_power_equal(pg0, pg1)
        if verify_oracles:
            verify_dual_oracles_for_query(pg0, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg1, starts, qb, aliases_by_slot=aliases)
        pools["B2-jump"].append(
            S22APairRoot(
                root_id=f"s22a_{split}_S2_B2JUMP_{idx:06d}", split=split, flow_name="B2-jump", root_index=idx,
                num_slots=4, starts=starts, pairwise_distances=pairwise_distances(starts), aliases=aliases,
                snr_db=snr_db, page_a=pg0, page_b=pg1, query_a=qa, query_b=qb,
                is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                meta={"jump_slot": j_slot},
                provenance=_s22a_provenance(split, "S2_B2JUMP", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises]),
            )
        )

    # Flow 4: B2-comp (256 independent roots, exact 32-combo (k1, k2, d) balance = 8 roots/combo!)
    all_32_combos = [(k1, k2, d) for k1 in range(4) for k2 in range(4) for d in (0, 1)]
    for idx in range(n):
        combo_idx = idx % 32
        rep_idx = idx // 32  # 0..7 when n=256
        k1, k2, delta = all_32_combos[combo_idx]

        rng_lay = derive_s22a_rng(split, "S2_B2COMP", idx, "layout")
        rng_pil = derive_s22a_rng(split, "S2_B2COMP", idx, "pilot")
        rng_noi = derive_s22a_rng(split, "S2_B2COMP", idx, "noise")
        rng_pha = derive_s22a_rng(split, "S2_B2COMP", idx, "phase")
        rng_adr = derive_s22a_rng(split, "S2_B2COMP", idx, "address")
        rng_ali = derive_s22a_rng(split, "S2_B2COMP", idx, "alias")
        rng_ch = derive_s22a_rng(split, "S2_B2COMP", idx, "choice:q:0")

        starts = sample_s22a_slot_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]

        pi = ALL_S4_PERMS[(idx * 5 + int(rng_adr.integers(0, 24))) % 24]
        aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=ALL_S4_PERMS[(idx + 11) % 24])
        om = _shuffle_options(("0", "1", "2", "3"), rng_ch)

        # Within each combo's 8 reps:
        # rep 0..3: four_distinct; rep 4..5: shared_target (comp2-style); rep 6..7: shared_source
        phases_a = [0, 0, 0, 0]
        if rep_idx % 8 < 4:
            e1 = (pi[0], pi[1])
            e2 = (pi[2], pi[3])
            p0 = int(rng_pha.integers(0, 4))
            p2 = int(rng_pha.integers(0, 4))
            phases_a[pi[0]] = p0
            phases_a[pi[1]] = (p0 + k1) % 4
            phases_a[pi[2]] = p2
            phases_a[pi[3]] = (p2 + k2) % 4
            t1_slot, t1_sign = pi[1], +1
            t2_slot, t2_sign = pi[3], +1
            topo_sub = "four_distinct_disjoint"
        elif rep_idx % 8 < 6:
            # Shared target pi[2]: (pi[0]>pi[2], pi[3]>pi[2]), unused pi[1]
            e1 = (pi[0], pi[2])
            e2 = (pi[3], pi[2])
            pw = int(rng_pha.integers(0, 4))
            phases_a[pi[2]] = pw
            phases_a[pi[0]] = (pw - k1) % 4
            phases_a[pi[3]] = (pw - k2) % 4
            phases_a[pi[1]] = int(rng_pha.integers(0, 4))
            t1_slot, t1_sign = pi[0], -1
            t2_slot, t2_sign = pi[3], -1
            topo_sub = "shared_node_target"
        else:
            # Shared source pi[0]: (pi[0]>pi[1], pi[0]>pi[2]), unused pi[3]
            e1 = (pi[0], pi[1])
            e2 = (pi[0], pi[2])
            pw = int(rng_pha.integers(0, 4))
            phases_a[pi[0]] = pw
            phases_a[pi[1]] = (pw + k1) % 4
            phases_a[pi[2]] = (pw + k2) % 4
            phases_a[pi[3]] = int(rng_pha.integers(0, 4))
            t1_slot, t1_sign = pi[1], +1
            t2_slot, t2_sign = pi[2], +1
            topo_sub = "shared_node_source"

        sclass = classify_sum_edge_structure(e1, e2)
        assert sclass in ("four_distinct", "shared_node")

        base_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases_a[s]) for s in range(4)]
        pg_a = _place_int16_bursts(starts, base_iq)

        # Balance T1 vs T2 and +1 vs -1 across the 8 reps per combo
        use_t1 = (rep_idx % 2 == 0)
        t_step = +1 if ((rep_idx // 2) % 2 == 0) else -1
        op_name = "T1" if use_t1 else "T2"
        slot_rot, sign_rot = (t1_slot, t1_sign) if use_t1 else (t2_slot, t2_sign)
        k_shift = (sign_rot * t_step) % 4
        pg_b = rotate_page_slot_c64(pg_a, starts[slot_rot], k_shift, half_only="full")
        phases_b = list(phases_a)
        phases_b[slot_rot] = (phases_b[slot_rot] + k_shift) % 4

        qa = make_s22a_sum_query(
            qid=f"s22a_{split}_S2_B2COMP_{idx:06d}_a",
            ptag="a",
            aliases=aliases,
            e1=e1,
            e2=e2,
            delta=delta,
            phases=phases_a,
            om=om,
            meta={"flow": "B2-comp", "topo_sub": topo_sub, "op": op_name, "t_step": t_step},
        )
        qb = make_s22a_sum_query(
            qid=f"s22a_{split}_S2_B2COMP_{idx:06d}_b",
            ptag="b",
            aliases=aliases,
            e1=e1,
            e2=e2,
            delta=delta,
            phases=phases_b,
            om=om,
            meta={"flow": "B2-comp", "topo_sub": topo_sub, "op": op_name, "t_step": t_step},
        )
        assert qa.truth_fields["a"] == k1 and qa.truth_fields["b"] == k2
        assert qa.user_suffix == qb.user_suffix
        verify_c4_power_equal(pg_a, pg_b)
        if verify_oracles:
            verify_dual_oracles_for_query(pg_a, starts, qa, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg_b, starts, qb, aliases_by_slot=aliases)

        pools["B2-comp"].append(
            S22APairRoot(
                root_id=f"s22a_{split}_S2_B2COMP_{idx:06d}",
                split=split,
                flow_name="B2-comp",
                root_index=idx,
                num_slots=4,
                starts=starts,
                pairwise_distances=pairwise_distances(starts),
                aliases=aliases,
                snr_db=snr_db,
                page_a=pg_a,
                page_b=pg_b,
                query_a=qa,
                query_b=qb,
                is_first_id_diff=(qa.truth_output[0] != qb.truth_output[0]),
                meta={
                    "k1": k1,
                    "k2": k2,
                    "delta": delta,
                    "structural_class": sclass,
                    "topo_sub": topo_sub,
                    "op": op_name,
                    "t_step": t_step,
                },
                provenance=_s22a_provenance(split, "S2_B2COMP", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises]),
            )
        )
    return pools


def audit_s22a_s2_balance(s2_pools: dict[str, list[S22APairRoot]]) -> dict[str, Any]:
    """Audit `A-S2` 4-flow independence and exact 32-combo `(k1, k2, d)` balance on `B2-comp`."""
    comp_roots = s2_pools["B2-comp"]
    combo_counts: Counter[tuple[int, int, int]] = Counter()
    struct_counts: Counter[str] = Counter()
    op_counts: Counter[str] = Counter()
    for r in comp_roots:
        combo_counts[(int(r.meta["k1"]), int(r.meta["k2"]), int(r.meta["delta"]))] += 1
        struct_counts[str(r.meta["structural_class"])] += 1
        op_counts[str(r.meta["op"])] += 1
    expected_32 = [(k1, k2, d) for k1 in range(4) for k2 in range(4) for d in (0, 1)]
    vals = [combo_counts[c] for c in expected_32]
    balanced_exact = (len(comp_roots) % 32 == 0) and (set(vals) == {len(comp_roots) // 32})
    return {
        "flow_counts": {k: len(v) for k, v in s2_pools.items()},
        "b2_comp_combos_present": sum(1 for v in vals if v > 0),
        "b2_comp_combo_min_count": min(vals),
        "b2_comp_combo_max_count": max(vals),
        "b2_comp_exact_32_balanced": balanced_exact,
        "b2_comp_structural_classes": dict(sorted(struct_counts.items())),
        "b2_comp_op_counts": dict(sorted(op_counts.items())),
        "passed": bool(balanced_exact and struct_counts.get("degenerate", 0) == 0),
    }


# ---------------------------------------------------------------------------
# 5. New Public Diagnostic Panel `B2_NONDEG64` (Exhaustive 4^3=64 States)
# ---------------------------------------------------------------------------

def _assign_balanced_s4_perms_for_64_states(
    states_64: Sequence[tuple[int, int, int, int]],
    rng: np.random.Generator,
) -> list[tuple[int, int, int, int]]:
    """Deterministically assign all 24 `S_4` permutations across the 64 canonical states so BOTH
    disjoint-edge matchings `q1=(pi0>pi1, pi2>pi3)` and `q2=(pi0>pi2, pi1>pi3)` hit every `(k1, k2)`
    in `Z4 x Z4` EXACTLY 4 times!
    """
    assert len(states_64) == 64
    cur = [ALL_S4_PERMS[i % 24] for i in range(64)]
    rng.shuffle(cur)

    def _cost(assign: Sequence[tuple[int, int, int, int]]) -> int:
        c1: Counter[tuple[int, int]] = Counter()
        c2: Counter[tuple[int, int]] = Counter()
        for p, pi in zip(states_64, assign):
            c1[((p[pi[1]] - p[pi[0]]) % 4, (p[pi[3]] - p[pi[2]]) % 4)] += 1
            c2[((p[pi[2]] - p[pi[0]]) % 4, (p[pi[3]] - p[pi[1]]) % 4)] += 1
        return sum((c1[k] - 4) ** 2 for k in itertools.product(range(4), repeat=2)) + sum(
            (c2[k] - 4) ** 2 for k in itertools.product(range(4), repeat=2)
        )

    cost = _cost(cur)
    for _ in range(50000):
        if cost == 0:
            break
        i = int(rng.integers(0, 64))
        j = int(rng.integers(0, 64))
        if i == j:
            continue
        cur[i], cur[j] = cur[j], cur[i]
        nc = _cost(cur)
        if nc <= cost:
            cost = nc
        else:
            cur[i], cur[j] = cur[j], cur[i]
    if cost != 0:
        raise RuntimeError(f"Failed to converge exact B2_NONDEG64 balance (cost={cost})")
    return cur


def build_s22a_b2_nondeg64_panel(
    split: str = "b2_nondeg64",
    n_roots: int = 64,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> list[S22AB2NonDegRoot]:
    """Build `B2_NONDEG64`: 64 roots exhaustively covering all `4^3 = 64` canonical `Z4^4/Z4`
    phase states (`p_0 = 0`), strictly 4 distinct slots, strictly 2 disjoint directed edges
    (`four_distinct`, Case D non-degenerate), exact balanced `(k1, k2, d)`, randomized aliases &
    option remaps, same-page late queries, zero composite-result fields!
    """
    all_states_64 = [(0, p1, p2, p3) for p1 in range(4) for p2 in range(4) for p3 in range(4)]
    rng_plan = derive_s22a_rng(split, "B2_NONDEG64", 0, "global_plan")
    order_idx = [int(x) for x in rng_plan.permutation(64)]
    ordered_states = [all_states_64[i] for i in order_idx]
    perms_64 = _assign_balanced_s4_perms_for_64_states(ordered_states, rng_plan)

    # Assign d1 and d2 so every (k1, k2, d) in Z4 x Z4 x {0, 1} occurs EXACTLY 2 times in q1 AND 2 times in q2!
    seen_q1: Counter[tuple[int, int]] = Counter()
    seen_q2: Counter[tuple[int, int]] = Counter()
    d1_list: list[int] = []
    d2_list: list[int] = []
    for p, pi in zip(ordered_states, perms_64):
        k1_1, k2_1 = (p[pi[1]] - p[pi[0]]) % 4, (p[pi[3]] - p[pi[2]]) % 4
        k1_2, k2_2 = (p[pi[2]] - p[pi[0]]) % 4, (p[pi[3]] - p[pi[1]]) % 4
        d1_list.append(seen_q1[(k1_1, k2_1)] % 2)
        seen_q1[(k1_1, k2_1)] += 1
        d2_list.append(seen_q2[(k1_2, k2_2)] % 2)
        seen_q2[(k1_2, k2_2)] += 1

    use_n = int(n_roots)
    if not (1 <= use_n <= 64):
        raise ValueError(f"B2_NONDEG64 n_roots must be in [1, 64], got {use_n}")

    roots: list[S22AB2NonDegRoot] = []
    for idx in range(use_n):
        phases = ordered_states[idx]
        pi = perms_64[idx]
        d1, d2 = d1_list[idx], d2_list[idx]

        rng_lay = derive_s22a_rng(split, "B2_NONDEG64", idx, "layout")
        rng_pil = derive_s22a_rng(split, "B2_NONDEG64", idx, "pilot")
        rng_noi = derive_s22a_rng(split, "B2_NONDEG64", idx, "noise")
        rng_ali = derive_s22a_rng(split, "B2_NONDEG64", idx, "alias")

        starts = sample_s22a_slot_starts(4, rng_lay)
        pilot = _unit_qpsk_pilot_fp64(rng_pil, BURST_LEN)
        noises = _draw_page_noise_bursts_fp64(rng_noi, starts, snr_db)
        base0_iq = [_synthesize_base0_quantized_burst(pilot, noises[s]) for s in range(4)]
        page_iq = [rot_q4_int16(base0_iq[s][0], base0_iq[s][1], phases[s]) for s in range(4)]
        pg = _place_int16_bursts(starts, page_iq)

        aliases = _draw_aliases_s22a(4, rng_ali, forced_s4_perm=ALL_S4_PERMS[(idx + 7) % 24])
        om1 = _shuffle_options(("0", "1", "2", "3"), derive_s22a_rng(split, "B2_NONDEG64", idx, "choice:q:0"))
        om2 = _shuffle_options(("0", "1", "2", "3"), derive_s22a_rng(split, "B2_NONDEG64", idx, "choice:q:1"))

        e1_q1, e2_q1 = (pi[0], pi[1]), (pi[2], pi[3])
        e1_q2, e2_q2 = (pi[0], pi[2]), (pi[1], pi[3])
        assert classify_sum_edge_structure(e1_q1, e2_q1) == "four_distinct"
        assert classify_sum_edge_structure(e1_q2, e2_q2) == "four_distinct"

        q1 = make_s22a_sum_query(
            qid=f"s22a_nondeg64_{split}_{idx:06d}_q1",
            ptag="BASE",
            aliases=aliases,
            e1=e1_q1,
            e2=e2_q1,
            delta=d1,
            phases=phases,
            om=om1,
            meta={"panel": "B2_NONDEG64", "same_page_query_idx": 0, "canonical_phases": list(phases)},
        )
        q2 = make_s22a_sum_query(
            qid=f"s22a_nondeg64_{split}_{idx:06d}_q2",
            ptag="BASE",
            aliases=aliases,
            e1=e1_q2,
            e2=e2_q2,
            delta=d2,
            phases=phases,
            om=om2,
            meta={"panel": "B2_NONDEG64", "same_page_query_idx": 1, "canonical_phases": list(phases)},
        )

        if verify_oracles:
            st = verify_dual_oracles_for_query(pg, starts, q1, aliases_by_slot=aliases)
            verify_dual_oracles_for_query(pg, starts, q2, aliases_by_slot=aliases, precomputed_state=st)

        roots.append(
            S22AB2NonDegRoot(
                root_id=f"s22a_B2_NONDEG64_{split}_{idx:06d}",
                split=split,
                panel="B2_NONDEG64",
                root_index=idx,
                starts=(starts[0], starts[1], starts[2], starts[3]),
                pairwise_distances=pairwise_distances(starts),
                canonical_phases_z4=phases,
                pi=pi,
                deltas=(d1, d2),
                aliases=(aliases[0], aliases[1], aliases[2], aliases[3]),
                snr_db=snr_db,
                page=pg,
                queries=(q1, q2),
                provenance=_s22a_provenance(split, "B2_NONDEG64", idx, [pilot.tobytes()], [ns.tobytes() for ns in noises]),
            )
        )
    return roots


def audit_b2_nondeg64_invariants(roots: Sequence[S22AB2NonDegRoot]) -> dict[str, Any]:
    """Verify every mathematical invariant of `B2_NONDEG64`."""
    expected_64_states = {(0, p1, p2, p3) for p1 in range(4) for p2 in range(4) for p3 in range(4)}
    seen_states = {r.canonical_phases_z4 for r in roots}
    p0_all_zero = all(r.canonical_phases_z4[0] == 0 for r in roots)
    all_4_distinct_slots = all(len(set(r.starts)) == 4 and list(r.starts) == sorted(r.starts) for r in roots)
    all_four_distinct_edges = True
    zero_composite_fields_in_table = True
    q1_combos: Counter[tuple[int, int, int]] = Counter()
    q2_combos: Counter[tuple[int, int, int]] = Counter()
    perms_seen: set[tuple[int, int, int, int]] = set()
    option_maps_seen: set[tuple[tuple[str, str], ...]] = set()

    for r in roots:
        perms_seen.add(r.pi)
        st = extract_s20_operator_state(r.page, mode="full")
        if st.detection_status != "OK" or st.num_detected != 4:
            all_4_distinct_slots = False
        tbl = render_s20_struct_table(st)
        if any(tok in tbl for tok in FORBIDDEN_SIGNAL_TABLE_COMPOSITE_TOKENS):
            zero_composite_fields_in_table = False
        for qi, q in enumerate(r.queries):
            if q.meta.get("structural_class") != "four_distinct":
                all_four_distinct_edges = False
            e1 = tuple(q.expr_spec["e1"])
            e2 = tuple(q.expr_spec["e2"])
            if len({e1[0], e1[1], e2[0], e2[1]}) != 4:
                all_four_distinct_edges = False
            key = (int(q.truth_fields["a"]), int(q.truth_fields["b"]), int(q.expr_spec["delta"]))
            if qi == 0:
                q1_combos[key] += 1
            else:
                q2_combos[key] += 1
            option_maps_seen.add(q.option_map)

    all_32 = [(k1, k2, d) for k1 in range(4) for k2 in range(4) for d in (0, 1)]
    q1_exact_balanced = (len(roots) == 64) and all(q1_combos[c] == 2 for c in all_32)
    q2_exact_balanced = (len(roots) == 64) and all(q2_combos[c] == 2 for c in all_32)
    all_64_covered = (len(roots) == 64) and (seen_states == expected_64_states)

    passed = bool(
        p0_all_zero
        and all_4_distinct_slots
        and all_four_distinct_edges
        and zero_composite_fields_in_table
        and (len(roots) < 64 or (all_64_covered and q1_exact_balanced and q2_exact_balanced and len(perms_seen) == 24))
    )
    return {
        "n_roots": len(roots),
        "n_queries": 2 * len(roots),
        "unique_canonical_states": len(seen_states),
        "all_64_canonical_states_exhausted": all_64_covered,
        "p0_all_zero": p0_all_zero,
        "all_4_distinct_physical_slots": all_4_distinct_slots,
        "all_queries_four_distinct_case_d": all_four_distinct_edges,
        "zero_composite_result_fields_in_signal_table": zero_composite_fields_in_table,
        "unique_s4_edge_perms": len(perms_seen),
        "q1_exact_32_combo_balanced_2x": q1_exact_balanced,
        "q2_exact_32_combo_balanced_2x": q2_exact_balanced,
        "unique_option_maps": len(option_maps_seen),
        "passed": passed,
    }


def build_s22a_dev_gate64(
    split: str = "dev_gate64",
    n_roots: int = 64,
    *,
    snr_db: float = DEFAULT_SNR_DB,
    verify_oracles: bool = True,
) -> dict[str, Any]:
    """Build matched `dev_gate64` (`B1`, `B_ABST`, `B2` with bound `CF64` and `joint_root64` pairing)."""
    return {
        "split": split,
        "n_roots": int(n_roots),
        "B1": build_s22a_b1_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles),
        "B_ABST": build_s22a_ab_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles),
        "B2": build_s22a_b2_eval_panel(split, n_roots, snr_db=snr_db, verify_oracles=verify_oracles),
    }


# ---------------------------------------------------------------------------
# 6. Deterministic Epoch-Exact Batch Builders (`A-S1`, `A-D0R`, `A-S2`)
# ---------------------------------------------------------------------------

def build_s22a_s1_step_batches(
    s1_pools: dict[str, list[S22APairRoot]],
    *,
    split: str = "a_s1_fit",
    epochs: int = 2,
    pairs_per_step: int = 8,
) -> list[list[S22APairRoot]]:
    """Build exact `A-S1` schedule: `5 x 128 x 2 / 8 = 160` steps, exact `2` epochs, every task every step!"""
    tasks = list(S22A_S1_TASKS)
    n_per_task = len(s1_pools[tasks[0]])
    for t in tasks:
        if len(s1_pools[t]) != n_per_task:
            raise ValueError(f"Unbalanced A-S1 pool sizes: { {k: len(v) for k, v in s1_pools.items()} }")
    total_pairs_epoch = len(tasks) * n_per_task
    if (total_pairs_epoch * int(epochs)) % int(pairs_per_step) != 0:
        raise ValueError(
            f"A-S1 total pair presentations ({total_pairs_epoch * int(epochs)}) not divisible by {pairs_per_step}"
        )

    # Maintain exact per-epoch shuffled queues; every step takes 1 per task + (pairs_per_step - 5) round-robin
    batches: list[list[S22APairRoot]] = []
    extra_per_step = int(pairs_per_step) - len(tasks)
    if extra_per_step < 0:
        raise ValueError(f"pairs_per_step ({pairs_per_step}) must be >= {len(tasks)}")

    # Build full 2-epoch stream per task (each epoch independently shuffled without replacement)
    streams: dict[str, list[S22APairRoot]] = {}
    for t in tasks:
        seq: list[S22APairRoot] = []
        for ep in range(int(epochs)):
            rng = derive_s22a_rng(split, f"queue_S1_{t}", ep, "shuffle")
            order = [int(x) for x in rng.permutation(n_per_task)]
            seq.extend(s1_pools[t][i] for i in order)
        streams[t] = seq

    cursors = {t: 0 for t in tasks}
    total_steps = (total_pairs_epoch * int(epochs)) // int(pairs_per_step)
    rr_cursor = 0
    for _step in range(total_steps):
        step_batch: list[S22APairRoot] = []
        for t in tasks:
            step_batch.append(streams[t][cursors[t]])
            cursors[t] += 1
        for _ in range(extra_per_step):
            t_ex = tasks[rr_cursor % len(tasks)]
            rr_cursor += 1
            step_batch.append(streams[t_ex][cursors[t_ex]])
            cursors[t_ex] += 1
        assert len(step_batch) == int(pairs_per_step)
        batches.append(step_batch)

    for t in tasks:
        assert cursors[t] == n_per_task * int(epochs), f"Cursor mismatch on {t}: {cursors[t]}"
    return batches


def build_s22a_four_flow_step_batches(
    flow_pools: dict[str, list[S22APairRoot]],
    *,
    split: str,
    stage_tag: str,
    total_steps: int,
    pairs_per_flow_per_step: int = 2,
) -> list[list[S22APairRoot]]:
    """Build deterministic 4-flow balanced batches (`2` pairs from each of `B1, B_ABST, B2-jump, B2-comp` = `8`/step)."""
    flows = list(S22A_S2_FLOWS)
    need_per_flow = int(total_steps) * int(pairs_per_flow_per_step)

    streams: dict[str, list[S22APairRoot]] = {}
    for fl in flows:
        base = flow_pools[fl]
        if not base:
            raise ValueError(f"Empty flow pool {fl!r}")
        seq: list[S22APairRoot] = []
        ep = 0
        while len(seq) < need_per_flow:
            rng = derive_s22a_rng(split, f"queue_{stage_tag}_{fl}", ep, "shuffle")
            order = [int(x) for x in rng.permutation(len(base))]
            seq.extend(base[i] for i in order)
            ep += 1
        streams[fl] = seq[:need_per_flow]

    batches: list[list[S22APairRoot]] = []
    for step_idx in range(int(total_steps)):
        off = step_idx * int(pairs_per_flow_per_step)
        step_batch: list[S22APairRoot] = []
        for fl in flows:
            step_batch.extend(streams[fl][off : off + int(pairs_per_flow_per_step)])
        assert len(step_batch) == len(flows) * int(pairs_per_flow_per_step)
        batches.append(step_batch)
    return batches


# ---------------------------------------------------------------------------
# 7. Cross-Split & Cross-Stage Disjointness Audit
# ---------------------------------------------------------------------------

def audit_s22a_isolation(
    root_groups: dict[str, Sequence[Any]],
) -> dict[str, Any]:
    """Verify zero duplicate root IDs, master/pilot/noise digests, or cross-root page byte collisions."""
    seen_ids: set[str] = set()
    master_owners: dict[str, str] = {}
    pilot_owners: dict[str, str] = {}
    noise_owners: dict[str, str] = {}
    page_owners: dict[str, str] = {}
    collisions: list[dict[str, Any]] = []
    total_roots = 0
    total_pages = 0

    for gname, roots in root_groups.items():
        for r in roots:
            total_roots += 1
            rid = r.root_id
            prov = r.provenance
            if rid in seen_ids:
                collisions.append({"kind": "duplicate_root_id", "group": gname, "root_id": rid})
            seen_ids.add(rid)
            for reg, kname in ((master_owners, "master_digest"), (pilot_owners, "pilot_sha256"), (noise_owners, "noise_sha256")):
                val = prov[kname]
                if val in reg:
                    collisions.append({"kind": kname, "a": reg[val], "b": rid, "digest": val})
                reg[val] = rid

            if isinstance(r, S22APairRoot):
                pages = [r.page_a, r.page_b]
            elif isinstance(r, S22AB2NonDegRoot):
                pages = [r.page]
            elif isinstance(r, (S20B1Root, S20AbstRoot, S20SelEngRoot)):
                pages = list(r.pages_by_tag.values())
            elif isinstance(r, S20B2Root):
                pages = list(r.pages_by_tag.values()) + list(r.cf_pages_by_tag.values())
            else:
                raise TypeError(f"Unsupported root type in isolation audit: {type(r).__name__}")

            seen_in_root: set[str] = set()
            for pg in pages:
                ph = page_sha256(pg)
                if ph in seen_in_root:
                    continue
                seen_in_root.add(ph)
                total_pages += 1
                if ph in page_owners and page_owners[ph] != rid:
                    collisions.append({"kind": "cross_root_page_bytes", "a": page_owners[ph], "b": rid, "digest": ph})
                page_owners[ph] = rid

    if collisions:
        raise IsolationAuditError(f"Stage 22A isolation failed ({len(collisions)} collisions): {collisions[:3]}")
    return {
        "domain_prefix": S22A_DOMAIN_PREFIX,
        "total_roots": total_roots,
        "total_unique_pages": total_pages,
        "collisions": [],
        "passed": True,
    }


__all__ = [
    "FORBIDDEN_SIGNAL_TABLE_COMPOSITE_TOKENS",
    "ORDERED_PAIRS_3_BALANCED",
    "ORDERED_PAIRS_4_BALANCED",
    "S22AB2NonDegRoot",
    "S22APairRoot",
    "SumStructuralClass",
    "audit_b2_nondeg64_invariants",
    "audit_s22a_isolation",
    "audit_s22a_s1_coverage",
    "audit_s22a_s2_balance",
    "build_s22a_ab_eval_panel",
    "build_s22a_b1_eval_panel",
    "build_s22a_b2_eval_panel",
    "build_s22a_b2_nondeg64_panel",
    "build_s22a_d0r_manifest",
    "build_s22a_dev_gate64",
    "build_s22a_eng8_regression",
    "build_s22a_four_flow_step_batches",
    "build_s22a_s1_pools",
    "build_s22a_s1_step_batches",
    "build_s22a_s2_pools",
    "classify_sum_edge_structure",
    "cyclic_left_shift_option_map",
    "derive_s22a_digest",
    "derive_s22a_rng",
    "derive_s22a_seed128",
    "make_s22a_seed_tag",
    "make_s22a_sum_query",
    "sample_s22a_slot_starts",
]
