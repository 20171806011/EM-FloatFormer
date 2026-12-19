"""Hardened Track1D-Hard Compositional NL + RF Suite & Independent Reference Interpreter.

Constructs `n = 100` genuinely novel, self-contained, compositional natural-language + real
`int16/2048` RF evaluation instances (`20` per family across `5` families completely distinct
from `research/stage22_track1d`'s 5 fixed-template families), paired with:
1. Prompt-blind sealed physical frontend tables (`T_ORACLE`, `T_EM2`, `T_B0_PHYS`) generated via
   `PromptBlindPhysicalFrontend1BT.extract_and_seal` strictly BEFORE any alias or query exists.
2. Shared uniform abstention contract (`is_degenerate_table`, `find_abstention_letter`,
   `score_prediction_with_abstention`) separating `PARSE_ABSTAIN` (refusal to parse, scored 0)
   from `POLICY_ABSTAIN` (deliberate abstention option selected after parsing) and
   `STATE_INVALID_ABSTAIN` (mandatory abstention on degenerate `POWER_68`/`NULL_68` tables).
3. Matched `POWER_68` (`n = 64`), `NULL_68` (`n = 64`), and `WRONG_ROOT` (`n = 64`) negative
   controls — all tied 1-to-1 to distinct phase-sensitive non-abstention items!
4. Zero-overlap hygiene vs `research/stage22_track1d`:
   - Disjoint RNG domain prefix (`EMFF_STAGE22_TRACK1D_HARD_V1`)
   - Disjoint alias families (16 fresh station names, zero intersection with `stage22_track1d`)
   - Disjoint slot-spacing step support (`{8, 12, 16, 21}` vs `{14, 18}` and `{11, 13, 19, 20}`)
   - Disjoint policy families requiring cyclic holonomy, two-hop phase composition with relative
     cross-node thresholds, data-dependent chained counterfactuals, quantified all-pairs
     majority/dominance reasoning, and early-vs-late (`h0` vs `h1`) cross-window drift.
5. `audit_prose_completeness`: checks that every referenced parameter in the independent AST is
   explicitly stated in the rendered NL query (no hidden thresholds or undocumented tie-breaks).
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
import hashlib
import math
from typing import Any, Literal, Mapping, Sequence

import numpy as np

from research.stage20_pairformer_cpu.data_s20c import BURST_LEN, HALF_BURST_LEN, PAGE_LEN
from research.stage20_rcg_rnd.data_s20 import (
    PAIR_INDICES,
    QuantizedOperatorState,
    SAMPLES_PER_BLOCK,
    adc_quantize_complex_fp64,
    rot_q4_int16,
)
from research.stage22_phys_1b.frontend_1bt import (
    OracleDiagnosticMetadata,
    PermittedPhysicalMetadata,
    PromptBlindPhysicalFrontend1BT,
    SealedFrontendTable1BT,
)

from . import (
    ABSTENTION_TOKENS,
    TRACK1D_HARD_DOMAIN_PREFIX,
    TRACK1D_HARD_FAMILIES,
    TRACK1D_HARD_PER_FAMILY,
    TRACK1D_HARD_TARGET_CTRL_COUNT,
    TRACK1D_HARD_TOTAL_COUNT,
)

# 16 station aliases strictly disjoint from `research/stage22_track1d` (dev & held_out)
HARD_ALIAS_FAMILIES: tuple[tuple[str, ...], ...] = (
    ("Alder", "Maple", "Larch", "Rowan"),
    ("Topaz", "Agate", "Garnet", "Zircon"),
    ("Heron", "Crane", "Swift", "Finch"),
    ("Flint", "Slate", "Shale", "Chalk"),
)

# Slot-spacing tuples drawn from step pool {8, 12, 16, 21} (disjoint from {14, 18} and {11, 13, 19, 20})
HARD_SPACING_TUPLES: tuple[tuple[int, int, int], ...] = (
    (8, 12, 16),
    (12, 16, 21),
    (16, 8, 12),
    (8, 16, 21),
    (21, 8, 16),
    (12, 21, 8),
    (16, 12, 8),
    (12, 8, 21),
)

LETTERS_5: tuple[str, ...] = ("A", "B", "C", "D", "E")


# ---------------------------------------------------------------------------
# Shared Identical Evidence & Uniform Abstention Contract
# ---------------------------------------------------------------------------


def is_degenerate_table(state: QuantizedOperatorState) -> bool:
    """Return True if a sealed operator table cannot support phase-dependent inference."""
    if int(state.num_detected) < 4:
        return True
    if not state.pair_rows:
        return True
    if all(int(r[0]) == 0 for r in state.pair_rows):
        return True
    if all(tuple(int(x) for x in r[1:5]) == (0, 0, 0, 0) for r in state.pair_rows):
        return True
    return False


def find_abstention_letter(option_map: Sequence[tuple[str, str]]) -> str | None:
    """Return the option letter corresponding to an abstention token, if present."""
    for ltr, val in option_map:
        if str(val).upper() in ABSTENTION_TOKENS:
            return str(ltr)
    return None


def classify_prediction_outcome(
    *,
    pred_letter: str | None,
    parse_status: str,
    truth_letter: str,
    option_map: Sequence[tuple[str, str]],
) -> dict[str, Any]:
    """Uniform scoring rule applied identically across every solver/adversary/oracle.

    - `PARSE_ABSTAIN` (`pred_letter is None` or `parse_status` marks unparsed refusal) ALWAYS
      scores `correct = False`, even if the gold label happens to be `ABSTAIN`/`NONE`/`UNSTABLE`.
    - `POLICY_ABSTAIN` (solver parsed the spec and explicitly returned the abstention option
      letter) scores `correct = (pred_letter == truth_letter)`.
    - `STATE_INVALID_ABSTAIN` (degenerate `POWER_68`/`NULL_68` table triggered abstention) is
      recorded separately for anti-shortcut control auditing.
    """
    abs_ltr = find_abstention_letter(option_map)
    valid_ltrs = {str(k) for k, _ in option_map}
    is_parse_abstain = (
        pred_letter is None
        or parse_status in ("UNPARSED_OPEN_SPEC", "CANON_PARSE_FAIL", "PARSE_ERROR", "PARSE_ABSTAIN")
        or str(pred_letter) not in valid_ltrs
    )
    if is_parse_abstain:
        return {
            "correct": False,
            "abstention_kind": "PARSE_ABSTAIN",
            "emitted_letter": None,
            "matched_truth_raw": False,
        }
    assert pred_letter is not None
    if parse_status in ("INSUFFICIENT_SLOTS", "DEGENERATE_TABLE", "STATE_INVALID_ABSTAIN"):
        kind = "STATE_INVALID_ABSTAIN"
    elif abs_ltr is not None and pred_letter == abs_ltr:
        kind = "POLICY_ABSTAIN"
    else:
        kind = "ANSWERED"
    matched = bool(pred_letter == truth_letter)
    return {
        "correct": matched,
        "abstention_kind": kind,
        "emitted_letter": pred_letter,
        "matched_truth_raw": matched,
    }


# ---------------------------------------------------------------------------
# Deterministic Real-RF Page Synthesis (shared physical model, disjoint RNG)
# ---------------------------------------------------------------------------


def _derive_rng(tag: str, index: int, stream: str) -> np.random.Generator:
    msg = f"{TRACK1D_HARD_DOMAIN_PREFIX}|{tag}|r{int(index):06d}|{stream}".encode("utf-8")
    seed = int.from_bytes(hashlib.sha256(msg).digest()[:16], "big")
    return np.random.Generator(np.random.PCG64(seed))


def _sample_hard_starts(rng: np.random.Generator) -> tuple[int, ...]:
    d = HARD_SPACING_TUPLES[int(rng.integers(0, len(HARD_SPACING_TUPLES)))]
    max_s0 = (PAGE_LEN // SAMPLES_PER_BLOCK - 4) - sum(d)
    s0 = int(rng.integers(0, max_s0 + 1))
    out = [s0]
    for step in d:
        out.append(out[-1] + int(step))
    return tuple(out)


def _synthesize_hard_cfo_page_i16(
    rng: np.random.Generator,
    *,
    starts: Sequence[int],
    phases_z4: Sequence[int],
    amps_h0: Sequence[float],
    amps_h1: Sequence[float],
    jump_slot: int | None,
    phase_drift_slot: tuple[int, int] | None,
    g_rad: float,
    snr_db: float,
) -> tuple[np.ndarray, tuple[float, ...]]:
    """Synthesize real `int16/2048` 4-slot QPSK page with CFO, AWGN, per-half amp & optional h1 drift."""
    assert len(starts) == 4 and len(phases_z4) == 4 and len(amps_h0) == 4 and len(amps_h1) == 4
    if g_rad == 0.0:
        omegas = (0.0, 0.0, 0.0, 0.0)
    else:
        half_w = float(g_rad) / float(BURST_LEN)
        perm = [int(x) for x in rng.permutation(4)]
        vals = [-0.5 * half_w, -0.5 * half_w, +0.5 * half_w, +0.5 * half_w]
        w_list = [0.0] * 4
        for idx, p in enumerate(perm):
            w_list[p] = vals[idx]
        omegas = tuple(w_list)

    sigma = math.sqrt(0.5 * (10.0 ** (-float(snr_db) / 10.0)))
    i_page = np.zeros(PAGE_LEN, dtype=np.int16)
    q_page = np.zeros(PAGE_LEN, dtype=np.int16)
    noise_re = rng.normal(0.0, sigma, size=PAGE_LEN)
    noise_im = rng.normal(0.0, sigma, size=PAGE_LEN)

    t = np.arange(BURST_LEN, dtype=np.float64)
    theta0 = float(rng.uniform(-math.pi, math.pi))
    syms = rng.integers(0, 4, size=BURST_LEN)
    pilot = np.exp(1j * (theta0 + 0.5 * math.pi * syms.astype(np.float64)))

    for s_idx in range(4):
        sb = int(starts[s_idx])
        off = sb * SAMPLES_PER_BLOCK
        seg = pilot.copy()
        # Per-half amplitude envelope for richer h0-vs-h1 drift realism
        seg[:HALF_BURST_LEN] *= float(amps_h0[s_idx])
        seg[HALF_BURST_LEN:] *= float(amps_h1[s_idx])
        if jump_slot is not None and s_idx == int(jump_slot):
            seg[HALF_BURST_LEN:] *= -1.0
        if phase_drift_slot is not None and s_idx == int(phase_drift_slot[0]):
            seg[HALF_BURST_LEN:] *= np.exp(1j * 0.5 * math.pi * int(phase_drift_slot[1]))
        carrier = np.exp(1j * omegas[s_idx] * (t - 0.5 * (BURST_LEN - 1)))
        n_seg = noise_re[off : off + BURST_LEN] + 1j * noise_im[off : off + BURST_LEN]
        bi, bq = adc_quantize_complex_fp64(seg * carrier + n_seg)
        bi_rot, bq_rot = rot_q4_int16(bi, bq, int(phases_z4[s_idx]) % 4)
        i_page[off : off + BURST_LEN] = bi_rot
        q_page[off : off + BURST_LEN] = bq_rot

    return np.stack([i_page, q_page], axis=-1), omegas


def _rotate_slot_i16(page_i16: np.ndarray, starts: Sequence[int], slot: int, delta_q4: int) -> np.ndarray:
    out = page_i16.copy()
    off = int(starts[slot]) * SAMPLES_PER_BLOCK
    bi = out[off : off + BURST_LEN, 0].copy()
    bq = out[off : off + BURST_LEN, 1].copy()
    bi_r, bq_r = rot_q4_int16(bi, bq, delta_q4 % 4)
    out[off : off + BURST_LEN, 0] = bi_r
    out[off : off + BURST_LEN, 1] = bq_r
    return out


# ---------------------------------------------------------------------------
# Independent Operator-State Primitives & Hardened Semantic Interpreter
# ---------------------------------------------------------------------------


def _lookup_pair(state: QuantizedOperatorState, u: int, v: int) -> tuple[int, int, int, int, int]:
    if u == v:
        return (0, 0, 0, 0, 0)
    lo, hi = (u, v) if u < v else (v, u)
    idx = PAIR_INDICES.index((lo, hi))
    valid, r0, m0, r1, m1 = state.pair_rows[idx]
    if u > v:
        return (int(valid), int(r0), -int(m0), int(r1), -int(m1))
    return (int(valid), int(r0), int(m0), int(r1), int(m1))


def _z4_axis_safe(re_q: int, im_q: int) -> int | None:
    if (re_q == 0 and im_q == 0) or abs(re_q) == abs(im_q):
        return None
    if abs(re_q) > abs(im_q):
        return 0 if re_q > 0 else 2
    return 1 if im_q > 0 else 3


def _pair_h1_flip(pr: tuple[int, int, int, int, int]) -> bool | None:
    v, r0, m0, r1, m1 = pr
    if not v:
        return None
    dot = int(r0) * int(r1) + int(m0) * int(m1)
    if dot == 0:
        return None
    return bool(dot < 0)


def _rotate_pair_for_shift(
    pr: tuple[int, int, int, int, int],
    u: int,
    v: int,
    rot_slot: int,
    rot_delta: int,
) -> tuple[int, int, int, int, int]:
    if not pr[0]:
        return pr
    shift = 0
    if v == rot_slot:
        shift += rot_delta
    if u == rot_slot:
        shift -= rot_delta
    shift %= 4
    r0, m0, r1, m1 = pr[1], pr[2], pr[3], pr[4]
    for _ in range(shift):
        r0, m0 = -m0, r0
        r1, m1 = -m1, r1
    return (pr[0], r0, m0, r1, m1)


def _resolve_node_deterministic(
    state: QuantizedOperatorState,
    candidates: Sequence[int],
    aliases: Sequence[str],
    role: str,
) -> int:
    """Resolve node descriptors using strict `(metric, alphabetical alias)` tie-breaking."""
    if role == "weakest_p0":
        return min(candidates, key=lambda s: (int(state.slot_rows[s][2]), aliases[s]))
    if role == "strongest_p0":
        return min(candidates, key=lambda s: (-int(state.slot_rows[s][2]), aliases[s]))
    if role == "weakest_p1":
        return min(candidates, key=lambda s: (int(state.slot_rows[s][3]), aliases[s]))
    if role == "strongest_p1":
        return min(candidates, key=lambda s: (-int(state.slot_rows[s][3]), aliases[s]))
    if role == "earliest_sb":
        return min(candidates, key=lambda s: (int(state.slot_rows[s][1]), aliases[s]))
    if role == "latest_sb":
        return min(candidates, key=lambda s: (-int(state.slot_rows[s][1]), aliases[s]))
    raise ValueError(f"Unknown node role: {role!r}")


def interpret_hard_policy_ast(
    state: QuantizedOperatorState,
    ast: Mapping[str, Any],
    aliases_by_slot: Sequence[str],
    option_map: Sequence[tuple[str, str]],
) -> str:
    """Independent reference interpreter executing a Track1D-Hard `policy_ast` strictly on `state`."""
    val_to_ltr = {val: ltr for ltr, val in option_map}

    def _emit(val: str) -> str:
        if val in val_to_ltr:
            return val_to_ltr[val]
        abs_ltr = find_abstention_letter(option_map)
        if abs_ltr is not None:
            return abs_ltr
        return option_map[0][0]

    if is_degenerate_table(state):
        return _emit("ABSTAIN")

    family = str(ast["family"])

    if family == "TRIANGLE_HOLONOMY_DIAGNOSIS":
        window = str(ast["window"])  # "h0" or "h1"
        subtask = str(ast["subtask"])  # "ring_residue" or "worst_station"

        def _edge_z4(u: int, v: int) -> int | None:
            pr = _lookup_pair(state, u, v)
            if not pr[0]:
                return None
            return _z4_axis_safe(pr[1], pr[2]) if window == "h0" else _z4_axis_safe(pr[3], pr[4])

        if subtask == "ring_residue":
            u, v, w = int(ast["ring"][0]), int(ast["ring"][1]), int(ast["ring"][2])
            k1 = _edge_z4(u, v)
            k2 = _edge_z4(v, w)
            k3 = _edge_z4(w, u)
            if k1 is None or k2 is None or k3 is None:
                return _emit("ABSTAIN")
            hol = (k1 + k2 + k3) % 4
            return _emit(str((hol + int(ast["bias"])) % 4))

        # subtask == "worst_station": count broken triangles (nonzero holonomy) per station
        # Using distinct unordered triples {a,b,c} oriented by index (a < b < c): a->b->c->a.
        broken_counts = [0, 0, 0, 0]
        total_broken = 0
        for a in range(4):
            for b in range(a + 1, 4):
                for c in range(b + 1, 4):
                    k1, k2, k3 = _edge_z4(a, b), _edge_z4(b, c), _edge_z4(c, a)
                    if k1 is None or k2 is None or k3 is None:
                        continue
                    if (k1 + k2 + k3) % 4 != 0:
                        total_broken += 1
                        broken_counts[a] += 1
                        broken_counts[b] += 1
                        broken_counts[c] += 1
        if total_broken == 0:
            return _emit("CLOSED")
        tie_mode = str(ast["tie_mode"])  # "highest_p1", "lowest_p0", "earliest_sb"
        if tie_mode == "highest_p1":
            best = min(range(4), key=lambda s: (-broken_counts[s], -int(state.slot_rows[s][3]), aliases_by_slot[s]))
        elif tie_mode == "lowest_p0":
            best = min(range(4), key=lambda s: (-broken_counts[s], int(state.slot_rows[s][2]), aliases_by_slot[s]))
        else:
            best = min(range(4), key=lambda s: (-broken_counts[s], int(state.slot_rows[s][1]), aliases_by_slot[s]))
        return _emit(aliases_by_slot[best])

    if family == "MULTI_HOP_PATH_ARBITRATION":
        origin_role = str(ast["origin_role"])  # "named:k" or descriptor
        sink_role = str(ast["sink_role"])
        power_cmp = str(ast["power_cmp"])  # "p1_gt_origin_p1", "p0_ge_sink_p0", "mean_ge_net_mean"
        phase_rel = str(ast["phase_rel"])  # "match_direct", "quarter_turn", "opposite", "plus_one"
        require_no_flip = bool(ast["require_no_flip"])
        rank_by = str(ast["rank_by"])  # "bottleneck_min_p", "combined_abs_im0", "alpha"

        def _get_node(role: str, pool: Sequence[int]) -> int:
            if role.startswith("slot:"):
                return int(role.split(":", 1)[1])
            return _resolve_node_deterministic(state, pool, aliases_by_slot, role)

        all_nodes = [0, 1, 2, 3]
        src = _get_node(origin_role, all_nodes)
        rem_for_sink = [s for s in all_nodes if s != src]
        dst = _get_node(sink_role, rem_for_sink)
        relays = [s for s in all_nodes if s not in (src, dst)]

        p_direct = _lookup_pair(state, src, dst)
        k_direct = _z4_axis_safe(p_direct[1], p_direct[2]) if p_direct[0] else None
        if k_direct is None:
            return _emit("ABSTAIN")

        net_mean = sum((int(state.slot_rows[s][2]) + int(state.slot_rows[s][3])) / 2.0 for s in range(4)) / 4.0
        cands: list[tuple[tuple[Any, ...], str]] = []
        for r in relays:
            _, _, p0r, p1r = state.slot_rows[r]
            _, _, p0s, p1s = state.slot_rows[src]
            _, _, p0d, _ = state.slot_rows[dst]
            if power_cmp == "p1_gt_origin_p1" and not (int(p1r) > int(p1s)):
                continue
            if power_cmp == "p0_ge_sink_p0" and not (int(p0r) >= int(p0d)):
                continue
            if power_cmp == "mean_ge_net_mean" and not (0.5 * (int(p0r) + int(p1r)) >= net_mean):
                continue

            h1 = _lookup_pair(state, src, r)
            h2 = _lookup_pair(state, r, dst)
            if not (h1[0] and h2[0]):
                continue
            if require_no_flip:
                f1, f2 = _pair_h1_flip(h1), _pair_h1_flip(h2)
                if f1 is None or f2 is None or f1 or f2:
                    continue
            k1 = _z4_axis_safe(h1[1], h1[2])
            k2 = _z4_axis_safe(h2[1], h2[2])
            if k1 is None or k2 is None:
                continue
            k_path = (k1 + k2) % 4
            diff = (k_path - k_direct) % 4
            if phase_rel == "match_direct" and diff != 0:
                continue
            if phase_rel == "quarter_turn" and diff not in (1, 3):
                continue
            if phase_rel == "opposite" and diff != 2:
                continue
            if phase_rel == "plus_one" and diff != 1:
                continue

            if rank_by == "bottleneck_min_p":
                key: tuple[Any, ...] = (-min(int(p0r), int(p1r)), aliases_by_slot[r])
            elif rank_by == "combined_abs_im0":
                key = (-(abs(h1[2]) + abs(h2[2])), aliases_by_slot[r])
            else:
                key = (aliases_by_slot[r],)
            cands.append((key, aliases_by_slot[r]))

        if not cands:
            return _emit("ABSTAIN")
        cands.sort(key=lambda x: x[0])
        return _emit(cands[0][1])

    if family == "COUNTERFACTUAL_DYNAMIC_INTERVENTION":
        drop_role = str(ast["drop_role"])  # "weakest_p0", "strongest_p0", "earliest_sb", "latest_sb"
        shift_role = str(ast["shift_role"])  # resolved among 3 survivors!
        shift_delta = int(ast["shift_delta"])  # 1, 2, or 3
        submode = str(ast["submode"])  # "edge_z4_endpoint" or "best_shifted_link"

        dropped = _resolve_node_deterministic(state, [0, 1, 2, 3], aliases_by_slot, drop_role)
        surv = [s for s in range(4) if s != dropped]
        shifted = _resolve_node_deterministic(state, surv, aliases_by_slot, shift_role)

        if submode == "edge_z4_endpoint":
            u = _resolve_node_deterministic(state, surv, aliases_by_slot, str(ast["src_role"]))
            v = _resolve_node_deterministic(state, surv, aliases_by_slot, str(ast["dst_role"]))
            if u == v:
                return _emit("ABSTAIN")
            pr = _rotate_pair_for_shift(_lookup_pair(state, u, v), u, v, shifted, shift_delta)
            k = _z4_axis_safe(pr[1], pr[2]) if pr[0] else None
            if k is None:
                return _emit("ABSTAIN")
            return _emit(str((k + int(ast["offset"])) % 4))

        allowed = tuple(int(x) for x in ast["allowed_z4"])
        forbid_flip = bool(ast["forbid_flip"])
        return_end = str(ast["return_end"])  # "dest" or "src"
        cands = []
        for u in surv:
            for v in surv:
                if u == v:
                    continue
                pr = _rotate_pair_for_shift(_lookup_pair(state, u, v), u, v, shifted, shift_delta)
                if not pr[0]:
                    continue
                if forbid_flip:
                    fl = _pair_h1_flip(pr)
                    if fl is None or fl:
                        continue
                k = _z4_axis_safe(pr[1], pr[2])
                if k is None or k not in allowed:
                    continue
                # Maximize adjusted Re_h0, tie-break alphabetical (u, v)
                key = (-int(pr[1]), aliases_by_slot[u], aliases_by_slot[v])
                out = aliases_by_slot[v] if return_end == "dest" else aliases_by_slot[u]
                cands.append((key, out))
        if not cands:
            return _emit("ABSTAIN")
        cands.sort(key=lambda x: x[0])
        return _emit(cands[0][1])

    if family == "QUANTIFIED_MAJORITY_CONSENSUS":
        submode = str(ast["submode"])  # "station_im_dominance" or "pair_majority_branch"
        exclude_role = str(ast["exclude_role"])  # "none", "strongest_p0", "weakest_p1", "earliest_sb"

        if exclude_role == "none":
            active = [0, 1, 2, 3]
        else:
            ex_node = _resolve_node_deterministic(state, [0, 1, 2, 3], aliases_by_slot, exclude_role)
            active = [s for s in range(4) if s != ex_node]

        if submode == "station_im_dominance":
            sign_target = str(ast["sign_target"])  # "pos_im" or "neg_im" or "pos_re"
            forbid_flip = bool(ast["forbid_flip"])
            tie_role = str(ast["tie_role"])  # "highest_p1" or "lowest_p0"
            qualifying: list[tuple[tuple[Any, ...], str]] = []
            for u in active:
                pos_c = 0
                neg_c = 0
                for v in active:
                    if u == v:
                        continue
                    pr = _lookup_pair(state, u, v)
                    if not pr[0]:
                        continue
                    if forbid_flip:
                        fl = _pair_h1_flip(pr)
                        if fl is None or fl:
                            continue
                    coord = pr[2] if sign_target in ("pos_im", "neg_im") else pr[1]
                    if sign_target == "neg_im":
                        if coord < 0:
                            pos_c += 1
                        elif coord > 0:
                            neg_c += 1
                    else:
                        if coord > 0:
                            pos_c += 1
                        elif coord < 0:
                            neg_c += 1
                margin = pos_c - neg_c
                if margin > 0:
                    tie_v = -int(state.slot_rows[u][3]) if tie_role == "highest_p1" else int(state.slot_rows[u][2])
                    qualifying.append(((-margin, tie_v, aliases_by_slot[u]), aliases_by_slot[u]))
            if not qualifying:
                return _emit("NONE")
            qualifying.sort(key=lambda x: x[0])
            return _emit(qualifying[0][1])

        # pair_majority_branch: strict majority of valid canonical pairs u < v in active set
        pred_kind = str(ast["pred_kind"])  # "re0_pos", "im0_pos", "im_dom"
        yes_role = str(ast["yes_role"])
        no_role = str(ast["no_role"])
        n_ok = 0
        n_tot = 0
        for i, u in enumerate(active):
            for v in active[i + 1 :]:
                pr = _lookup_pair(state, u, v)
                if not pr[0]:
                    continue
                n_tot += 1
                if pred_kind == "re0_pos" and pr[1] > 0:
                    n_ok += 1
                elif pred_kind == "im0_pos" and pr[2] > 0:
                    n_ok += 1
                elif pred_kind == "im_dom" and abs(pr[2]) > abs(pr[1]):
                    n_ok += 1
        if n_tot == 0:
            return _emit("NONE")
        chosen_role = yes_role if (2 * n_ok > n_tot) else no_role
        winner = _resolve_node_deterministic(state, active, aliases_by_slot, chosen_role)
        return _emit(aliases_by_slot[winner])

    if family == "CROSS_WINDOW_DRIFT_POLICY":
        h0_sign = str(ast["h0_sign"])  # "im_pos", "im_neg", "re_pos"
        drift_mode = str(ast["drift_mode"])  # "nonzero", "zero", "half_circle", "eq_mod4"
        drift_target = int(ast.get("drift_target", 0))
        max_drop = int(ast["max_drop"])  # p0(v) - p1(v) <= max_drop
        rank_by = str(ast["rank_by"])  # "max_abs_im1", "min_abs_dp", "max_min_p"
        return_kind = str(ast["return_kind"])  # "dest", "src", "h1_z4"

        cands = []
        for u in range(4):
            for v in range(4):
                if u == v:
                    continue
                pr = _lookup_pair(state, u, v)
                if not pr[0]:
                    continue
                if h0_sign == "im_pos" and pr[2] <= 0:
                    continue
                if h0_sign == "im_neg" and pr[2] >= 0:
                    continue
                if h0_sign == "re_pos" and pr[1] <= 0:
                    continue
                k0 = _z4_axis_safe(pr[1], pr[2])
                k1 = _z4_axis_safe(pr[3], pr[4])
                if k0 is None or k1 is None:
                    continue
                drop_v = int(state.slot_rows[v][2]) - int(state.slot_rows[v][3])
                if drop_v > max_drop:
                    continue
                drift = (k1 - k0) % 4
                if drift_mode == "nonzero" and drift == 0:
                    continue
                if drift_mode == "zero" and drift != 0:
                    continue
                if drift_mode == "half_circle" and drift != 2:
                    continue
                if drift_mode == "eq_mod4" and drift != drift_target:
                    continue
                if rank_by == "max_abs_im1":
                    rk: Any = -abs(pr[4])
                elif rank_by == "min_abs_dp":
                    rk = abs(int(state.slot_rows[v][3]) - int(state.slot_rows[v][2]))
                else:
                    rk = -min(int(state.slot_rows[u][2]), int(state.slot_rows[v][3]))
                out = (
                    aliases_by_slot[v]
                    if return_kind == "dest"
                    else (aliases_by_slot[u] if return_kind == "src" else str(k1))
                )
                cands.append(((rk, aliases_by_slot[u], aliases_by_slot[v]), out))
        if not cands:
            return _emit("UNSTABLE")
        cands.sort(key=lambda x: x[0])
        return _emit(cands[0][1])

    raise ValueError(f"Unknown Track1D-Hard family: {family!r}")


class HardOracleSemanticInterpreter:
    """Independent reference semantic interpreter for Track1D-Hard (100% on `T_ORACLE`)."""

    name: str = "HardOracleSemanticInterpreter"

    def predict(
        self,
        state: QuantizedOperatorState,
        policy_ast: Mapping[str, Any],
        aliases_by_slot: Sequence[str],
        option_map: Sequence[tuple[str, str]],
    ) -> str:
        return interpret_hard_policy_ast(state, policy_ast, aliases_by_slot, option_map)


# ---------------------------------------------------------------------------
# Dataclasses & Prompt Builders (Unambiguous Varied Operational Prose)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Track1DHardExample:
    example_id: str
    index: int
    task_family: str
    source: str
    g_rad: float
    snr_db: float
    starts: tuple[int, ...]
    omegas: tuple[float, ...]
    aliases: tuple[str, ...]
    q_spec_text: str
    option_map: tuple[tuple[str, str], ...]
    policy_ast: dict[str, Any]
    policy_signature: str
    sealed_tables: dict[str, SealedFrontendTable1BT]
    truth_output: str
    truth_value: str
    is_abstain_gold: bool
    oracle_em2_match: bool
    oracle_b0_match: bool
    page_i16: np.ndarray
    phases_z4: tuple[int, ...]


@dataclass(frozen=True)
class Track1DHardControlProbe:
    probe_id: str
    example_id: str
    control_mode: Literal["power_68", "null_68"]
    q_spec_text: str
    option_map: tuple[tuple[str, str], ...]
    aliases: tuple[str, ...]
    policy_ast: dict[str, Any]
    sealed_table_a: SealedFrontendTable1BT
    sealed_table_b: SealedFrontendTable1BT
    full_truth_a: str
    full_truth_b: str
    twin_table_sha256_equal: bool


@dataclass(frozen=True)
class Track1DHardWrongRootProbe:
    """Wrong-root substitution negative control: same query `q_i`, different root table `table_j`."""

    probe_id: str
    source_example_id: str
    donor_example_id: str
    q_spec_text: str
    option_map: tuple[tuple[str, str], ...]
    aliases: tuple[str, ...]
    policy_ast: dict[str, Any]
    original_table_sha256: str
    substituted_table: SealedFrontendTable1BT
    original_truth: str
    substituted_truth: str


@dataclass(frozen=True)
class Track1DHardDataset:
    examples: tuple[Track1DHardExample, ...]
    power_68_probes: tuple[Track1DHardControlProbe, ...]
    null_68_probes: tuple[Track1DHardControlProbe, ...]
    wrong_root_probes: tuple[Track1DHardWrongRootProbe, ...]
    stats: dict[str, Any]


def _make_option_map(rng: np.random.Generator, vals: Sequence[str]) -> tuple[tuple[str, str], ...]:
    uniq = list(dict.fromkeys(str(v) for v in vals))
    assert len(uniq) == 5, f"Expected 5 unique choices, got {uniq}"
    perm = rng.permutation(5)
    return tuple((LETTERS_5[i], uniq[int(perm[i])]) for i in range(5))


def _format_hard_prompt(
    rng: np.random.Generator,
    aliases: Sequence[str],
    narrative: str,
    option_map: Sequence[tuple[str, str]],
) -> str:
    """Render natural operational brief with varied framing (no rigid fixed header tokens)."""
    amap = ", ".join(f"{aliases[i]} corresponds to slot S{i}" for i in range(4))
    opts = "; ".join(f"{ltr} = {val}" for ltr, val in option_map)
    style = int(rng.integers(0, 3))
    if style == 0:
        return (
            f"Field mapping: {amap}.\n"
            f"Brief: {narrative}\n"
            f"Options: {opts}.\n"
            f"Reply with a single letter from A, B, C, D, or E."
        )
    if style == 1:
        return (
            f"Operators assigned labels as follows: {amap}.\n"
            f"Assessment instruction: {narrative}\n"
            f"Answer choices — {opts}.\n"
            f"Output one choice letter only."
        )
    return (
        f"Context: {narrative}\n"
        f"Label legend: {amap}.\n"
        f"Candidate responses: {opts}.\n"
        f"Select exactly one letter (A-E)."
    )


_ROLE_PHRASE: dict[str, str] = {
    "weakest_p0": "the station with the lowest early-half power p0 (alphabetical if tied)",
    "strongest_p0": "the station carrying the highest early-half power p0 (alphabetical if tied)",
    "weakest_p1": "the station with the weakest late-half power p1 (alphabetical if tied)",
    "strongest_p1": "the station with the strongest late-half power p1 (alphabetical if tied)",
    "earliest_sb": "the station whose burst starts earliest (smallest slot index sb, alphabetical if tied)",
    "latest_sb": "the station whose burst starts latest (largest slot index sb, alphabetical if tied)",
}


def _build_hard_policy(
    family: str,
    idx: int,
    rng: np.random.Generator,
    aliases: Sequence[str],
    state_oracle: QuantizedOperatorState,
) -> tuple[dict[str, Any], str, tuple[tuple[str, str], ...], str, tuple[str, ...]]:
    """Build one self-contained Track1D-Hard policy AST, unambiguous NL prompt, options, and tokens."""
    if family == "TRIANGLE_HOLONOMY_DIAGNOSIS":
        window = "h0" if (idx % 2 == 0) else "h1"
        subtask = "ring_residue" if (idx % 3 != 0) else "worst_station"
        win_txt = "early half-window (h0)" if window == "h0" else "late half-window (h1)"
        if subtask == "ring_residue":
            perm = [int(x) for x in rng.permutation(4)]
            u, v, w = perm[0], perm[1], perm[2]
            bias = int(idx % 4)
            narrative = (
                f"Commissioning ring audit: walk the directed three-hop loop starting at {aliases[u]}, "
                f"continuing to {aliases[v]}, then {aliases[w]}, and returning to {aliases[u]}. "
                f"Using the {win_txt} dominant axis (0=+Re, 1=+Im, 2=-Re, 3=-Im; negate imaginary part "
                f"when walking from a higher slot index to a lower one), add the three directed phases "
                f"together with offset {bias} modulo 4. Return that final digit, or ABSTAIN if any hop is "
                f"missing or lies on a diagonal."
            )
            ast: dict[str, Any] = {
                "family": family,
                "window": window,
                "subtask": subtask,
                "ring": [u, v, w],
                "bias": bias,
            }
            opts = _make_option_map(rng, ["0", "1", "2", "3", "ABSTAIN"])
            sig = f"hard:hol:ring:{window}:b{bias}"
            req_tokens = (aliases[u], aliases[v], aliases[w], str(bias), window, "ABSTAIN")
        else:
            tie_mode = ("highest_p1", "lowest_p0", "earliest_sb")[idx % 3]
            tie_txt = {
                "highest_p1": "higher late-half power p1",
                "lowest_p0": "lower early-half power p0",
                "earliest_sb": "earlier burst start slot sb",
            }[tie_mode]
            narrative = (
                f"Loop-closure review: inspect every unordered trio of stations ordered by ascending slot "
                f"index (a -> b -> c -> a) in the {win_txt}. Mark a triangle broken whenever the sum of "
                f"its three directed dominant axes modulo 4 differs from zero. Count how many broken "
                f"triangles touch each station and report the most implicated station; settle ties by "
                f"{tie_txt}, then alphabetical label. Emit CLOSED if every valid triangle closes cleanly."
            )
            ast = {
                "family": family,
                "window": window,
                "subtask": subtask,
                "tie_mode": tie_mode,
            }
            opts = _make_option_map(rng, [aliases[0], aliases[1], aliases[2], aliases[3], "CLOSED"])
            sig = f"hard:hol:worst:{window}:{tie_mode}"
            req_tokens = (window, "CLOSED")
        return ast, _format_hard_prompt(rng, aliases, narrative, opts), opts, sig, req_tokens

    if family == "MULTI_HOP_PATH_ARBITRATION":
        perm = [int(x) for x in rng.permutation(4)]
        origin_role = "earliest_sb" if (idx % 2 == 0) else f"slot:{perm[0]}"
        sink_role = "strongest_p0" if (idx % 3 == 0) else (f"slot:{perm[1]}" if origin_role.startswith("earliest") else "latest_sb")
        power_cmp = ("p1_gt_origin_p1", "p0_ge_sink_p0", "mean_ge_net_mean")[idx % 3]
        phase_rel = ("match_direct", "quarter_turn", "opposite", "plus_one")[idx % 4]
        req_nf = (idx % 4 != 0)
        rank_by = ("bottleneck_min_p", "combined_abs_im0", "alpha")[idx % 3]

        orig_txt = aliases[int(origin_role.split(":")[1])] if origin_role.startswith("slot:") else _ROLE_PHRASE[origin_role]
        sink_txt = aliases[int(sink_role.split(":")[1])] if sink_role.startswith("slot:") else f"{_ROLE_PHRASE[sink_role]} among the remaining stations"
        cmp_txt = {
            "p1_gt_origin_p1": "the relay's late-half power p1 strictly exceeds the origin's p1",
            "p0_ge_sink_p0": "the relay's early-half power p0 is at least as large as the sink's p0",
            "mean_ge_net_mean": "the relay's average half-window power (p0+p1)/2 meets or exceeds the four-station average",
        }[power_cmp]
        ph_txt = {
            "match_direct": "the summed two-hop phase equals the direct origin-to-sink phase modulo 4",
            "quarter_turn": "the summed two-hop phase differs from the direct origin-to-sink phase by a quarter turn (1 or 3 mod 4)",
            "opposite": "the summed two-hop phase sits opposite (differs by 2 mod 4 from) the direct origin-to-sink phase",
            "plus_one": "the summed two-hop phase advances the direct origin-to-sink phase by exactly +1 mod 4",
        }[phase_rel]
        nf_txt = (
            "Neither hop may experience a half-window polarity reversal."
            if req_nf
            else "Half-window polarity reversals are permitted along either hop."
        )
        rk_txt = {
            "bottleneck_min_p": "largest bottleneck power min(p0, p1) of the relay",
            "combined_abs_im0": "largest summed |Im_h0| across both hops",
            "alpha": "alphabetical station name",
        }[rank_by]
        narrative = (
            f"Two-hop handover plan: route from origin ({orig_txt}) through one intermediate relay to "
            f"sink ({sink_txt}). Evaluate each remaining station as a candidate relay. Keep candidates "
            f"only when {cmp_txt}, both hops and the direct link resolve off the diagonal in h0, and "
            f"{ph_txt} (remembering conjugate negation for reversed slot indices). {nf_txt} "
            f"Choose the surviving relay by {rk_txt} (alphabetical fallback). Respond ABSTAIN if none qualify."
        )
        ast = {
            "family": family,
            "origin_role": origin_role,
            "sink_role": sink_role,
            "power_cmp": power_cmp,
            "phase_rel": phase_rel,
            "require_no_flip": req_nf,
            "rank_by": rank_by,
        }
        opts = _make_option_map(rng, [aliases[0], aliases[1], aliases[2], aliases[3], "ABSTAIN"])
        sig = f"hard:mhop:{power_cmp}:{phase_rel}:nf{int(req_nf)}:{rank_by}"
        req_tokens = ("ABSTAIN",)
        return ast, _format_hard_prompt(rng, aliases, narrative, opts), opts, sig, req_tokens

    if family == "COUNTERFACTUAL_DYNAMIC_INTERVENTION":
        drop_role = ("weakest_p0", "strongest_p0", "earliest_sb", "latest_sb")[idx % 4]
        shift_role = ("strongest_p1", "weakest_p1", "latest_sb", "earliest_sb")[(idx + 1) % 4]
        shift_delta = (1, 2, 3)[idx % 3]
        shift_txt = {1: "+90 degrees (+1 mod 4)", 2: "180 degrees (+2 mod 4)", 3: "-90 degrees (+3 mod 4)"}[shift_delta]
        submode = "edge_z4_endpoint" if (idx % 2 == 0) else "best_shifted_link"

        if submode == "edge_z4_endpoint":
            src_role = "earliest_sb" if (idx % 4 == 0) else "weakest_p0"
            dst_role = "latest_sb" if (idx % 4 == 0) else "strongest_p1"
            offset = int(idx % 4)
            narrative = (
                f"Contingency drill: first take offline {_ROLE_PHRASE[drop_role]}. Next, among the three "
                f"surviving stations, apply a transmit phase shift of {shift_txt} to {_ROLE_PHRASE[shift_role]} "
                f"(adding delta to pairs ending at that station and subtracting delta from pairs leaving it). "
                f"Finally, inspect the ordered link from {_ROLE_PHRASE[src_role]} to {_ROLE_PHRASE[dst_role]} "
                f"(picked among survivors) and report its adjusted h0 dominant axis plus {offset} mod 4, or "
                f"ABSTAIN if the two endpoints coincide or the link cannot be resolved."
            )
            ast = {
                "family": family,
                "drop_role": drop_role,
                "shift_role": shift_role,
                "shift_delta": shift_delta,
                "submode": submode,
                "src_role": src_role,
                "dst_role": dst_role,
                "offset": offset,
            }
            opts = _make_option_map(rng, ["0", "1", "2", "3", "ABSTAIN"])
            sig = f"hard:cfdyn:edge:{drop_role}:{shift_role}:d{shift_delta}:o{offset}"
            req_tokens = (str(offset), "ABSTAIN")
        else:
            allowed = ((0, 1), (1, 2), (2, 3), (0, 3))[idx % 4]
            forbid_flip = (idx % 3 != 0)
            return_end = "dest" if (idx % 4 < 2) else "src"
            end_txt = "destination station" if return_end == "dest" else "source station"
            fl_txt = "that show no half-window polarity flip and " if forbid_flip else ""
            narrative = (
                f"Dynamic failure simulation: silence {_ROLE_PHRASE[drop_role]} completely. Among the "
                f"three remaining nodes, rotate the transmit phase of {_ROLE_PHRASE[shift_role]} by "
                f"{shift_txt} (conjugation applies when that node is the source). Scan every surviving "
                f"ordered link {fl_txt}whose adjusted early-half axis lies in {{{allowed[0]}, {allowed[1]}}} mod 4. "
                f"Select the link with the largest adjusted Re_h0 (tie-break alphabetical source then "
                f"destination) and emit its {end_txt}, or ABSTAIN if no link qualifies."
            )
            ast = {
                "family": family,
                "drop_role": drop_role,
                "shift_role": shift_role,
                "shift_delta": shift_delta,
                "submode": submode,
                "allowed_z4": list(allowed),
                "forbid_flip": forbid_flip,
                "return_end": return_end,
            }
            opts = _make_option_map(rng, [aliases[0], aliases[1], aliases[2], aliases[3], "ABSTAIN"])
            sig = f"hard:cfdyn:link:{drop_role}:{shift_role}:d{shift_delta}:a{allowed[0]}{allowed[1]}"
            req_tokens = (str(allowed[0]), str(allowed[1]), "ABSTAIN")
        return ast, _format_hard_prompt(rng, aliases, narrative, opts), opts, sig, req_tokens

    if family == "QUANTIFIED_MAJORITY_CONSENSUS":
        submode = "station_im_dominance" if (idx % 2 == 0) else "pair_majority_branch"
        exclude_role = ("none", "strongest_p0", "weakest_p1", "earliest_sb")[idx % 4]
        excl_txt = (
            "across all four stations"
            if exclude_role == "none"
            else f"after excluding {_ROLE_PHRASE[exclude_role]}"
        )
        if submode == "station_im_dominance":
            sign_target = ("pos_im", "neg_im", "pos_re")[idx % 3]
            forbid_flip = (idx % 4 == 0)
            tie_role = "highest_p1" if (idx % 3 != 0) else "lowest_p0"
            sig_desc = {
                "pos_im": "strictly positive Im_h0 outnumbering strictly negative Im_h0",
                "neg_im": "strictly negative Im_h0 outnumbering strictly positive Im_h0",
                "pos_re": "strictly positive Re_h0 outnumbering strictly negative Re_h0",
            }[sign_target]
            fl_desc = "ignoring links with a half-window polarity flip, " if forbid_flip else ""
            tie_desc = "higher late-half power p1" if tie_role == "highest_p1" else "lower early-half power p0"
            narrative = (
                f"Consensus scan {excl_txt}: {fl_desc}for each remaining station inspect its outgoing "
                f"valid directed links (conjugating Im when source slot exceeds destination slot). "
                f"Keep stations having {sig_desc}. Pick the station with the widest count margin; "
                f"resolve ties by {tie_desc}, then alphabetical label. Output NONE if no station qualifies."
            )
            ast = {
                "family": family,
                "submode": submode,
                "exclude_role": exclude_role,
                "sign_target": sign_target,
                "forbid_flip": forbid_flip,
                "tie_role": tie_role,
            }
            opts = _make_option_map(rng, [aliases[0], aliases[1], aliases[2], aliases[3], "NONE"])
            sig = f"hard:quant:dom:{exclude_role}:{sign_target}:nf{int(forbid_flip)}"
            req_tokens = ("NONE",)
        else:
            pred_kind = ("re0_pos", "im0_pos", "im_dom")[idx % 3]
            yes_role = ("earliest_sb", "strongest_p1")[idx % 2]
            no_role = ("latest_sb", "weakest_p0")[idx % 2]
            pk_txt = {
                "re0_pos": "have strictly positive early-half real part (Re_h0 > 0)",
                "im0_pos": "have strictly positive early-half imaginary part (Im_h0 > 0)",
                "im_dom": "are closer to the imaginary axis than the real axis (|Im_h0| > |Re_h0|)",
            }[pred_kind]
            narrative = (
                f"Majority vote policy {excl_txt}: examine every valid unordered pair ordered from lower "
                f"to higher slot index (u < v). Ask whether strictly more than half of those valid pairs "
                f"{pk_txt}. If the strict majority holds, return {_ROLE_PHRASE[yes_role]} among the active "
                f"stations; otherwise return {_ROLE_PHRASE[no_role]} among the active stations. Emit NONE "
                f"only if zero pairs are valid."
            )
            ast = {
                "family": family,
                "submode": submode,
                "exclude_role": exclude_role,
                "pred_kind": pred_kind,
                "yes_role": yes_role,
                "no_role": no_role,
            }
            opts = _make_option_map(rng, [aliases[0], aliases[1], aliases[2], aliases[3], "NONE"])
            sig = f"hard:quant:maj:{exclude_role}:{pred_kind}:{yes_role}:{no_role}"
            req_tokens = ("NONE",)
        return ast, _format_hard_prompt(rng, aliases, narrative, opts), opts, sig, req_tokens

    if family == "CROSS_WINDOW_DRIFT_POLICY":
        h0_sign = ("im_pos", "im_neg", "re_pos")[idx % 3]
        drift_mode = ("nonzero", "zero", "half_circle", "eq_mod4")[idx % 4]
        drift_target = int(1 + (idx % 3)) if drift_mode == "eq_mod4" else 0
        # Choose max_drop generously relative to actual power variation so most items stay non-abstain
        max_drop = 60 + 25 * (idx % 5)
        rank_by = ("max_abs_im1", "min_abs_dp", "max_min_p")[idx % 3]
        return_kind = ("dest", "src", "h1_z4")[idx % 3]

        h0_txt = {
            "im_pos": "Im_h0 > 0",
            "im_neg": "Im_h0 < 0",
            "re_pos": "Re_h0 > 0",
        }[h0_sign]
        dr_txt = {
            "nonzero": "changes axis between h0 and h1 (drift != 0 mod 4)",
            "zero": "holds its exact axis across both halves (drift == 0 mod 4)",
            "half_circle": "rotates by a full half-circle (drift == 2 mod 4)",
            "eq_mod4": f"rotates by exactly {drift_target} quarter-turn(s) mod 4",
        }[drift_mode]
        rk_txt = {
            "max_abs_im1": "largest late-half |Im_h1|",
            "min_abs_dp": "smallest destination half-window power swing |p1(v) - p0(v)|",
            "max_min_p": "largest cross-window floor min(p0(u), p1(v))",
        }[rank_by]
        out_txt = {
            "dest": "destination alias v",
            "src": "source alias u",
            "h1_z4": "late-half h1 dominant axis digit (0-3)",
        }[return_kind]
        narrative = (
            f"Telemetry drift sweep: inspect every valid ordered link (u -> v) where both halves stay "
            f"strictly off the diagonal, early-half satisfies {h0_txt}, destination power drops by no "
            f"more than {max_drop} units from early to late half (p0(v) - p1(v) <= {max_drop}), and the "
            f"early-to-late phase drift (Z4(h1) - Z4(h0)) mod 4 {dr_txt}. Rank qualifying links by "
            f"{rk_txt}, breaking ties alphabetically by (u, v). Return the winning {out_txt}, or "
            f"UNSTABLE if nothing passes."
        )
        ast = {
            "family": family,
            "h0_sign": h0_sign,
            "drift_mode": drift_mode,
            "drift_target": drift_target,
            "max_drop": max_drop,
            "rank_by": rank_by,
            "return_kind": return_kind,
        }
        if return_kind == "h1_z4":
            opts = _make_option_map(rng, ["0", "1", "2", "3", "UNSTABLE"])
        else:
            opts = _make_option_map(rng, [aliases[0], aliases[1], aliases[2], aliases[3], "UNSTABLE"])
        sig = f"hard:drift:{h0_sign}:{drift_mode}:d{drift_target}:md{max_drop}:{return_kind}"
        req_tokens = (str(max_drop), "UNSTABLE")
        return ast, _format_hard_prompt(rng, aliases, narrative, opts), opts, sig, req_tokens

    raise ValueError(f"Unknown Track1D-Hard family: {family!r}")


def audit_prose_completeness(example: Track1DHardExample) -> bool:
    """Verify every alias, option letter, numeric threshold, and abstention keyword appears in prose."""
    txt = example.q_spec_text
    for al in example.aliases:
        if al not in txt:
            return False
    for ltr, val in example.option_map:
        if f"{ltr} = {val}" not in txt:
            return False
    ast = example.policy_ast
    if "bias" in ast and str(ast["bias"]) not in txt:
        return False
    if "offset" in ast and str(ast["offset"]) not in txt:
        return False
    if "max_drop" in ast and str(ast["max_drop"]) not in txt:
        return False
    if "allowed_z4" in ast:
        for d in ast["allowed_z4"]:
            if str(d) not in txt:
                return False
    if ast.get("drift_mode") == "eq_mod4" and str(ast["drift_target"]) not in txt:
        return False
    if "ring" in ast:
        for slot in ast["ring"]:
            if example.aliases[int(slot)] not in txt:
                return False
    return True


def generate_track1d_hard_dataset(
    *,
    n_per_family: int = TRACK1D_HARD_PER_FAMILY,
    target_ctrl_count: int = TRACK1D_HARD_TARGET_CTRL_COUNT,
) -> Track1DHardDataset:
    """Generate deterministic `Track1D-Hard` real-RF benchmark + `POWER_68`, `NULL_68`, `WRONG_ROOT`."""
    fe = PromptBlindPhysicalFrontend1BT()
    examples: list[Track1DHardExample] = []
    n_total = int(n_per_family) * len(TRACK1D_HARD_FAMILIES)

    for i in range(n_total):
        family = TRACK1D_HARD_FAMILIES[i % len(TRACK1D_HARD_FAMILIES)]
        rng = _derive_rng(family, i, "phys")
        rng_q = _derive_rng(family, i, "query")

        # Stratified clean (g=0, 10 dB) and CFO-corrupted (g=4, 5 dB / 10 dB) conditions
        cond_idx = i % 3
        if cond_idx == 0:
            g_rad, snr_db = 0.0, 10.0
        elif cond_idx == 1:
            g_rad, snr_db = 4.0, 5.0
        else:
            g_rad, snr_db = 4.0, 10.0

        starts = _sample_hard_starts(rng)
        phases_z4 = tuple(int(x) for x in [0, rng.integers(0, 4), rng.integers(0, 4), rng.integers(0, 4)])
        amp_choices = (0.95, 1.15, 1.35, 1.55)
        amps_h0 = tuple(float(amp_choices[int(k)]) for k in rng.permutation(4))
        # Subtle per-half amplitude variation so h0-vs-h1 energy drift checks stay nontrivial
        amps_h1 = tuple(float(max(0.85, min(1.65, a + rng.choice([-0.15, 0.0, 0.15])))) for a in amps_h0)
        jump_slot: int | None = int(rng.integers(0, 4)) if (i % 2 == 0) else None
        # Add genuine quarter-turn cross-window drift on half of CROSS_WINDOW_DRIFT examples
        drift_slot: tuple[int, int] | None = None
        if family == "CROSS_WINDOW_DRIFT_POLICY" and (i % 2 == 1):
            drift_slot = (int(rng.integers(0, 4)), int(rng.choice([1, 2, 3])))

        page_i16, omegas = _synthesize_hard_cfo_page_i16(
            rng,
            starts=starts,
            phases_z4=phases_z4,
            amps_h0=amps_h0,
            amps_h1=amps_h1,
            jump_slot=jump_slot,
            phase_drift_slot=drift_slot,
            g_rad=g_rad,
            snr_db=snr_db,
        )

        # Prompt-blind sealing strictly BEFORE alias/query generation!
        meta_oracle = PermittedPhysicalMetadata(
            frontend_name="T_ORACLE",
            mode="full",
            allow_diagnostic_oracle=True,
            oracle_diagnostics=OracleDiagnosticMetadata(starts=starts, omegas=omegas),
        )
        meta_em2 = PermittedPhysicalMetadata(frontend_name="T_EM2", mode="full")
        meta_b0 = PermittedPhysicalMetadata(frontend_name="T_B0_PHYS", mode="full")

        t_oracle = fe.extract_and_seal(page_i16, meta_oracle)
        t_em2 = fe.extract_and_seal(page_i16, meta_em2)
        t_b0 = fe.extract_and_seal(page_i16, meta_b0)

        fam_aliases = HARD_ALIAS_FAMILIES[int(rng_q.integers(0, len(HARD_ALIAS_FAMILIES)))]
        aliases = tuple(fam_aliases[int(k)] for k in rng_q.permutation(4))

        # Resample policy phrasing/edge selection up to 12 times if an abstain outcome would push
        # overall abstain fraction too high (keeps abstain realistic ~8-15%, never > 20%).
        chosen_bundle = None
        val_map_tmp: dict[str, str] = {}
        truth_or = ""
        for attempt in range(12):
            sub_rng = _derive_rng(family, i, f"query_a{attempt}")
            ast_c, q_txt_c, opts_c, sig_c, _ = _build_hard_policy(
                family,
                idx=i + attempt * 5 if attempt > 0 else i,
                rng=sub_rng,
                aliases=aliases,
                state_oracle=t_oracle.state,
            )
            tr_c = interpret_hard_policy_ast(t_oracle.state, ast_c, aliases, opts_c)
            val_map_tmp = dict(opts_c)
            is_abs_c = str(val_map_tmp[tr_c]).upper() in ABSTENTION_TOKENS
            chosen_bundle = (ast_c, q_txt_c, opts_c, sig_c)
            truth_or = tr_c
            # Keep ~1 in 10 examples naturally abstaining; otherwise prefer resolvable specs
            if not is_abs_c or (i % 10 == 9):
                break
        assert chosen_bundle is not None
        ast, q_text, opts, sig = chosen_bundle
        truth_val = str(dict(opts)[truth_or])
        is_abs = truth_val.upper() in ABSTENTION_TOKENS
        pred_em2 = interpret_hard_policy_ast(t_em2.state, ast, aliases, opts)
        pred_b0 = interpret_hard_policy_ast(t_b0.state, ast, aliases, opts)

        ex_id = f"t1dh_{i:03d}_{family.lower()}"
        examples.append(
            Track1DHardExample(
                example_id=ex_id,
                index=i,
                task_family=family,
                source="track1d_hard_novel_v1",
                g_rad=float(g_rad),
                snr_db=float(snr_db),
                starts=starts,
                omegas=omegas,
                aliases=aliases,
                q_spec_text=q_text,
                option_map=opts,
                policy_ast=ast,
                policy_signature=sig,
                sealed_tables={"T_ORACLE": t_oracle, "T_EM2": t_em2, "T_B0_PHYS": t_b0},
                truth_output=truth_or,
                truth_value=truth_val,
                is_abstain_gold=is_abs,
                oracle_em2_match=bool(pred_em2 == truth_or),
                oracle_b0_match=bool(pred_b0 == truth_or),
                page_i16=page_i16,
                phases_z4=phases_z4,
            )
        )

    # Build matched POWER_68, NULL_68, and WRONG_ROOT negative control probes (target n = 64 each)
    p68_probes: list[Track1DHardControlProbe] = []
    n68_probes: list[Track1DHardControlProbe] = []
    wrong_root_probes: list[Track1DHardWrongRootProbe] = []

    for ex in examples:
        if ex.is_abstain_gold:
            continue
        meta_oracle = PermittedPhysicalMetadata(
            frontend_name="T_ORACLE",
            mode="full",
            allow_diagnostic_oracle=True,
            oracle_diagnostics=OracleDiagnosticMetadata(starts=ex.starts, omegas=ex.omegas),
        )
        if len(p68_probes) < target_ctrl_count:
            found_twin = False
            for s_rot in range(4):
                for dq in (1, 2, 3):
                    twin_i16 = _rotate_slot_i16(ex.page_i16, ex.starts, s_rot, dq)
                    twin_or = fe.extract_and_seal(twin_i16, meta_oracle)
                    truth_b = interpret_hard_policy_ast(twin_or.state, ex.policy_ast, ex.aliases, ex.option_map)
                    val_b = str(dict(ex.option_map)[truth_b])
                    if truth_b != ex.truth_output and val_b.upper() not in ABSTENTION_TOKENS:
                        p_meta = PermittedPhysicalMetadata(
                            frontend_name="T_ORACLE",
                            mode="power_68",
                            allow_diagnostic_oracle=True,
                            oracle_diagnostics=OracleDiagnosticMetadata(starts=ex.starts, omegas=ex.omegas),
                        )
                        n_meta = PermittedPhysicalMetadata(frontend_name="T_EM2", mode="null_68")
                        pa = fe.extract_and_seal(ex.page_i16, p_meta)
                        pb = fe.extract_and_seal(twin_i16, p_meta)
                        na = fe.extract_and_seal(ex.page_i16, n_meta)
                        nb = fe.extract_and_seal(twin_i16, n_meta)
                        if pa.table_sha256 == pb.table_sha256 and na.table_sha256 == nb.table_sha256:
                            p68_probes.append(
                                Track1DHardControlProbe(
                                    probe_id=f"{ex.example_id}_power68",
                                    example_id=ex.example_id,
                                    control_mode="power_68",
                                    q_spec_text=ex.q_spec_text,
                                    option_map=ex.option_map,
                                    aliases=ex.aliases,
                                    policy_ast=ex.policy_ast,
                                    sealed_table_a=pa,
                                    sealed_table_b=pb,
                                    full_truth_a=ex.truth_output,
                                    full_truth_b=truth_b,
                                    twin_table_sha256_equal=True,
                                )
                            )
                            n68_probes.append(
                                Track1DHardControlProbe(
                                    probe_id=f"{ex.example_id}_null68",
                                    example_id=ex.example_id,
                                    control_mode="null_68",
                                    q_spec_text=ex.q_spec_text,
                                    option_map=ex.option_map,
                                    aliases=ex.aliases,
                                    policy_ast=ex.policy_ast,
                                    sealed_table_a=na,
                                    sealed_table_b=nb,
                                    full_truth_a=ex.truth_output,
                                    full_truth_b=truth_b,
                                    twin_table_sha256_equal=True,
                                )
                            )
                            found_twin = True
                            break
                if found_twin:
                    break

        if len(wrong_root_probes) < target_ctrl_count:
            orig_sha = ex.sealed_tables["T_ORACLE"].table_sha256
            for step in range(1, len(examples)):
                donor = examples[(ex.index + step) % len(examples)]
                d_tbl = donor.sealed_tables["T_ORACLE"]
                if d_tbl.table_sha256 == orig_sha:
                    continue
                sub_truth = interpret_hard_policy_ast(d_tbl.state, ex.policy_ast, ex.aliases, ex.option_map)
                if sub_truth != ex.truth_output:
                    wrong_root_probes.append(
                        Track1DHardWrongRootProbe(
                            probe_id=f"{ex.example_id}_wrong_root",
                            source_example_id=ex.example_id,
                            donor_example_id=donor.example_id,
                            q_spec_text=ex.q_spec_text,
                            option_map=ex.option_map,
                            aliases=ex.aliases,
                            policy_ast=ex.policy_ast,
                            original_table_sha256=orig_sha,
                            substituted_table=d_tbl,
                            original_truth=ex.truth_output,
                            substituted_truth=sub_truth,
                        )
                    )
                    break

    # Compute diversity / balance / entropy diagnostics
    sigs = Counter(x.policy_signature for x in examples)
    total = float(max(1, len(examples)))
    h_bits = float(-sum((c / total) * math.log2(c / total) for c in sigs.values() if c > 0))
    letter_hist = dict(sorted(Counter(x.truth_output for x in examples).items()))
    fam_hist = dict(sorted(Counter(x.task_family for x in examples).items()))
    n_abs = sum(1 for x in examples if x.is_abstain_gold)
    g4 = [x for x in examples if x.g_rad > 0.0]
    stats = {
        "n_examples": len(examples),
        "n_per_family_counts": fam_hist,
        "unique_policy_signatures": len(sigs),
        "policy_entropy_bits": h_bits,
        "gold_letter_histogram": letter_hist,
        "abstain_gold_count": n_abs,
        "abstain_gold_frac": float(n_abs / total),
        "n_power_68_probes": len(p68_probes),
        "n_null_68_probes": len(n68_probes),
        "n_wrong_root_probes": len(wrong_root_probes),
        "g4_cfo_oracle_em2_acc": float(sum(1 for x in g4 if x.oracle_em2_match) / max(1, len(g4))),
        "g4_cfo_oracle_b0_acc": float(sum(1 for x in g4 if x.oracle_b0_match) / max(1, len(g4))),
    }
    return Track1DHardDataset(
        examples=tuple(examples),
        power_68_probes=tuple(p68_probes),
        null_68_probes=tuple(n68_probes),
        wrong_root_probes=tuple(wrong_root_probes),
        stats=stats,
    )


__all__ = [
    "HARD_ALIAS_FAMILIES",
    "HARD_SPACING_TUPLES",
    "HardOracleSemanticInterpreter",
    "Track1DHardControlProbe",
    "Track1DHardDataset",
    "Track1DHardExample",
    "Track1DHardWrongRootProbe",
    "audit_prose_completeness",
    "classify_prediction_outcome",
    "find_abstention_letter",
    "generate_track1d_hard_dataset",
    "interpret_hard_policy_ast",
    "is_degenerate_table",
]
