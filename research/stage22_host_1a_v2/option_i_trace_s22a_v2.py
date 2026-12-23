"""Opt-in Stage 22A V2 Option (i) Explicit Grounded Causal Trace Module (`option_i_trace_s22a_v2.py`).

Strictly opt-in and default-OFF (`OPTION_I_DEFAULT_ENABLED = False`).
Does NOT modify or override:
  - legacy single-token prompts, targets, parsers, or CLI defaults;
  - original `A-S1`, `A-D0R`, `A-S2`, or `Q12` gates;
  - sealed `blind64` / `blind128_v2` splits or `HOLD_Q4 / HOLD_Q5 / HOLD_E1 / HOLD_BLIND` governance.

Implements:
  1. Frozen `P2.1` Option (i) trace contracts for `SIGN` & `PHASE` plus Dot #74 frozen contracts
     for `AXIS`, `JUMP`, and `SEL` (grammar-routed to `SIGN` or `AXIS`, never leaking hidden `sel_subtask`).
  2. Strict single-line parser (`parse_option_i_output`) rejecting negative zero (`-0`, `-000`, `-00000`),
     illegal signs/widths, out-of-range values, invalid slots, duplicate/extra lines, and contradictory
     fields, while explicitly reporting `self_consistent_but_wrong` and `final_ans_right_but_trace_wrong`.
  3. Dual-oracle verification (`verify_option_i_against_dual_oracles`) against canonical `data_s20.py`
     O1 (raw FP64 I/Q) and O2 (integer `QuantizedOperatorState`) — raising fail-closed on ties, zero dots,
     non-star JUMP degrees, invalid rows, or O1/O2 divergence.
  4. Real `Qwen3.5-4B` BPE group/weight builder (zero cross-group merges) + empirical 5-task token length
     and L4 latency budget estimator (`measure_five_task_token_and_l4_budget`).
  5. Unbiased 48-unit dual-family full-`S4` (24 even + 24 odd, zero family x parity coupling) and
     independent 12-unit `S3` binding schedulers, plus full single-axis & joint counterfactual builders.
  6. Exact Dot #73 P2 gate evaluator, Dot #74 proposed 5-task dev gate evaluator, and raw-text receipt
     re-scorer (`rescore_p2_receipt_from_raw_text`).
"""
from __future__ import annotations

from collections import Counter
from itertools import permutations
import math
import re
from typing import Any, Literal, Mapping, Sequence

import numpy as np

from research.stage20_rcg_rnd.data_s20 import (
    ALL_S4_PERMS,
    PAIR_INDICES,
    PUBLIC_ALIAS_FAMILIES,
    OracleAuditError,
    QuantizedOperatorState,
    _fmt_s20_coord,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    oracle_o1_raw_solve,
    oracle_o2_state_solve,
    render_s20_struct_table,
    rotate_page_slot_c64,
)

# ---------------------------------------------------------------------------
# Opt-in Governance & Frozen P2.1 / Dot #74 Constants
# ---------------------------------------------------------------------------

OPTION_I_SPEC_ID: str = "EMFF-STAGE22-OPTION-I-V1"
OPTION_I_DEFAULT_ENABLED: bool = False
OPTION_I_UNLOCKS_DOWNSTREAM_GATES: bool = False
OPTION_I_HOLD_FLAGS: dict[str, bool] = {
    "HOLD_Q4": True,
    "HOLD_Q5": True,
    "HOLD_E1": True,
    "HOLD_BLIND": True,
}

OPTION_I_FIVE_TASKS: tuple[str, ...] = ("SIGN", "AXIS", "JUMP", "PHASE", "SEL")
OPTION_I_CORE_TRACE_TASKS: tuple[str, ...] = ("SIGN", "AXIS", "JUMP", "PHASE")

# Quantization bounds (base352 signed decimal coords in [-127, +127]; dot = re0*re1 + im0*im1 in [-32258, +32258])
COORD_ABS_MAX: int = 127
JUMP_DOT_ABS_MAX: int = 2 * COORD_ABS_MAX * COORD_ABS_MAX  # 32258

# Frozen P2.1 per-token / per-group weights (verified 100% Gate 1+2 & 2-seed 16-root P2-Confirm!)
W_UV_SLOT_DIGIT: float = 0.15
W_UV_STRUCT_TOK: float = 0.025
W_REV_STRUCT_TOK: float = 0.25 / 12.0  # 0.020833333333333332
W_REV_KEY_DIGIT: float = 0.50
W_AUX_ROW_GROUP: float = 0.25 / 4.0    # 0.0625
W_ROW_SLOT_DIGIT: float = W_AUX_ROW_GROUP / 5.0  # 0.0125
W_RAW_GROUP: float = 0.24              # Un-starved P2.1 raw field weight
W_PHASE_SEM: float = 0.95
W_SIGN_SEM: float = 0.50
W_SIGN_OPT_SEP: float = W_REV_STRUCT_TOK
W_SIGN_OPT: float = 0.45
W_AXIS_RAW_EACH: float = 0.14          # 4 raw coords x 0.14 = 0.56 total
W_AXIS_SEM: float = 0.50
W_AXIS_OPT: float = 0.45
W_JUMP_HEADER: float = 0.05
W_JUMP_DOTS_GROUP: float = 0.60        # 6 signed 5-digit dots (0.10 each)
W_JUMP_DEGS_GROUP: float = 0.40        # 4 negative-edge degrees (0.10 each)
W_JUMP_SEM: float = 0.55
W_JUMP_OPT: float = 0.45
W_EOS: float = 0.05

EXPECTED_TOTAL_WEIGHT_PHASE: float = (
    2.0 * W_UV_SLOT_DIGIT + 2.0 * W_UV_STRUCT_TOK
    + W_REV_STRUCT_TOK + W_REV_KEY_DIGIT
    + W_AUX_ROW_GROUP + 2.0 * W_RAW_GROUP
    + W_REV_STRUCT_TOK + W_PHASE_SEM + W_EOS
)  # 2.4341666666666666
EXPECTED_TOTAL_WEIGHT_SIGN: float = (
    2.0 * W_UV_SLOT_DIGIT + 2.0 * W_UV_STRUCT_TOK
    + W_REV_STRUCT_TOK + W_REV_KEY_DIGIT
    + W_AUX_ROW_GROUP + 2.0 * W_RAW_GROUP
    + W_REV_STRUCT_TOK + W_SIGN_SEM + W_SIGN_OPT_SEP + W_SIGN_OPT + W_EOS
)  # 2.4550000000000000
EXPECTED_TOTAL_WEIGHT_AXIS: float = (
    2.0 * W_UV_SLOT_DIGIT + 2.0 * W_UV_STRUCT_TOK
    + W_REV_STRUCT_TOK + W_REV_KEY_DIGIT
    + W_AUX_ROW_GROUP + 4.0 * W_AXIS_RAW_EACH
    + W_REV_STRUCT_TOK + W_AXIS_SEM + W_SIGN_OPT_SEP + W_AXIS_OPT + W_EOS
)  # 2.5350000000000000
EXPECTED_TOTAL_WEIGHT_JUMP: float = (
    W_JUMP_HEADER + W_JUMP_DOTS_GROUP + W_JUMP_DEGS_GROUP
    + W_JUMP_SEM + W_SIGN_OPT_SEP + W_JUMP_OPT + W_EOS
)  # 2.1208333333333336

RECOMMENDED_MAX_NEW_TOKENS_BY_TASK: dict[str, int] = {
    "SIGN": 36,
    "PHASE": 36,
    "AXIS": 44,
    "JUMP": 64,
    "SEL": 44,
}

ALL_S3_PERMS: tuple[tuple[int, int, int], ...] = tuple(permutations((0, 1, 2)))

_PAIR_LINE_RE = re.compile(
    r"^\s*\(S(\d+),S(\d+)\)\s*\|\s*(\d+)\s*\|\s*([+-]\d+)\s*\|\s*([+-]\d+)\s*\|\s*([+-]\d+)\s*\|\s*([+-]\d+)\s*$"
)
_NEG_ZERO_RE = re.compile(r"^-0+$")
_STRICT_COORD_RE = re.compile(r"^[+-]\d{3}$")
_STRICT_DOT5_RE = re.compile(r"^[+-]\d{5}$")

_RE_OPT_I_SIGN = re.compile(
    r"^S([0-3])>S([0-3])\|(R[01])\|\(S([0-3]),S([0-3])\)\|([+-]\d{3})\|([+-]\d{3})\|(POS|NEG)\|([AB])$"
)
_RE_OPT_I_PHASE = re.compile(
    r"^S([0-3])>S([0-3])\|(R[01])\|\(S([0-3]),S([0-3])\)\|([+-]\d{3})\|([+-]\d{3})\|([0-3])$"
)
_RE_OPT_I_AXIS = re.compile(
    r"^S([0-3])>S([0-3])\|(R[01])\|\(S([0-3]),S([0-3])\)\|([+-]\d{3})\|([+-]\d{3})\|([+-]\d{3})\|([+-]\d{3})\|(POS|NEG|NON_ORTHO)\|([ABC])$"
)
_RE_OPT_I_JUMP = re.compile(
    r"^JUMP\|([+-]\d{5}),([+-]\d{5}),([+-]\d{5}),([+-]\d{5}),([+-]\d{5}),([+-]\d{5})\|([0-3]),([0-3]),([0-3]),([0-3])\|(CLEAN|S[0-3])\|([ABCDE])$"
)

CoreTraceTask = Literal["SIGN", "PHASE", "AXIS", "JUMP"]


class OptionIGroundTruthError(ValueError):
    """Raised fail-closed on ties, zero dots, invalid rows, non-star JUMP, or O1/O2 divergence."""


# ---------------------------------------------------------------------------
# Formatting, Parsing & Binding Helpers
# ---------------------------------------------------------------------------

def format_signed_coord3(val: int) -> str:
    iv = int(val)
    if abs(iv) > COORD_ABS_MAX:
        raise OptionIGroundTruthError(f"Coordinate out of [-{COORD_ABS_MAX}, +{COORD_ABS_MAX}]: {iv}")
    if iv == 0:
        return "+000"
    return _fmt_s20_coord(iv)


def format_signed_dot5(val: int) -> str:
    iv = int(val)
    if abs(iv) > JUMP_DOT_ABS_MAX:
        raise OptionIGroundTruthError(f"JUMP dot out of [-{JUMP_DOT_ABS_MAX}, +{JUMP_DOT_ABS_MAX}]: {iv}")
    if iv == 0:
        raise OptionIGroundTruthError("JUMP dot product is exact zero (ambiguous sign; rejected fail-closed)")
    return f"+{iv:05d}" if iv > 0 else f"-{abs(iv):05d}"


def parse_base352_pair_table(table_text: str) -> dict[tuple[int, int], tuple[int, int, int, int, int]]:
    rows: dict[tuple[int, int], tuple[int, int, int, int, int]] = {}
    for ln in table_text.splitlines():
        m = _PAIR_LINE_RE.match(ln)
        if m:
            u, v = int(m.group(1)), int(m.group(2))
            rows[(u, v)] = (int(m.group(3)), int(m.group(4)), int(m.group(5)), int(m.group(6)), int(m.group(7)))
    return rows


def format_bindings_line(alias_to_slot: Mapping[str, int]) -> str:
    slot_to_alias = {int(s): str(a) for a, s in alias_to_slot.items()}
    n = len(slot_to_alias)
    if set(slot_to_alias.keys()) != set(range(n)) or n not in (3, 4):
        raise ValueError(f"Invalid binding slots: {sorted(slot_to_alias.keys())}")
    return "Bindings: " + ",".join(f"{slot_to_alias[s]}=S{s}" for s in range(n))


def format_options_line(option_map: Sequence[tuple[str, str]]) -> str:
    return ";".join(f"{ltr}={val}" for ltr, val in option_map)


def route_sel_visible_task(visible_expr: str) -> Literal["SIGN", "AXIS"]:
    """Route `SEL` strictly from the visible `Task:` expression (NEVER from hidden metadata!)."""
    toks = str(visible_expr).strip().split()
    if len(toks) != 2 or ">" not in toks[1]:
        raise ValueError(f"Invalid visible SEL expression: {visible_expr!r}")
    head = toks[0].upper()
    if head not in ("SIGN", "AXIS"):
        raise ValueError(f"Unsupported SEL visible task grammar: {head!r} (expected SIGN or AXIS)")
    return head  # type: ignore[return-value]


def _is_even_perm(perm: Sequence[int]) -> bool:
    inv = sum(1 for i in range(len(perm)) for j in range(i + 1, len(perm)) if perm[i] > perm[j])
    return (inv % 2) == 0


def build_full_s4_48_binding_block() -> list[dict[str, Any]]:
    """Dot #74 Section 3 unbiased 48-unit base block: 2 families x ALL 24 S4 permutations (12 even + 12 odd each)."""
    even_12 = [p for p in ALL_S4_PERMS if _is_even_perm(p)]
    odd_12 = [p for p in ALL_S4_PERMS if not _is_even_perm(p)]
    assert len(even_12) == 12 and len(odd_12) == 12
    units: list[dict[str, Any]] = []
    # Interleave families and parities symmetrically so every contiguous 4-unit window spans both families & both parities!
    for i in range(12):
        for fam_idx, fam in enumerate(PUBLIC_ALIAS_FAMILIES):
            pe = even_12[i]
            po = odd_12[i]
            units.append({
                "family_idx": fam_idx, "parity": "even", "perm": pe,
                "alias_to_slot": {fam[pe[s]]: s for s in range(4)},
            })
            units.append({
                "family_idx": fam_idx, "parity": "odd", "perm": po,
                "alias_to_slot": {fam[po[s]]: s for s in range(4)},
            })
    assert len(units) == 48
    return units


def build_full_s3_12_binding_block() -> list[dict[str, Any]]:
    """Dot #74 Section 3 independent 3-slot S3 block: 2 families (first 3 aliases) x ALL 6 S3 perms (never truncated S4!)."""
    units: list[dict[str, Any]] = []
    for perm in ALL_S3_PERMS:
        parity = "even" if _is_even_perm(perm) else "odd"
        for fam_idx, fam in enumerate(PUBLIC_ALIAS_FAMILIES):
            sub3 = fam[:3]
            units.append({
                "family_idx": fam_idx, "parity": parity, "perm": perm,
                "alias_to_slot": {sub3[perm[s]]: s for s in range(3)},
            })
    assert len(units) == 12
    return units


def audit_binding_block_balance(units: Sequence[Mapping[str, Any]], *, num_slots: int) -> dict[str, Any]:
    fam_parity: Counter[tuple[int, str]] = Counter()
    alias_slot: Counter[tuple[str, int]] = Counter()
    seen_bijections: set[tuple[tuple[str, int], ...]] = set()
    for u in units:
        fam_parity[(int(u["family_idx"]), str(u["parity"]))] += 1
        b = dict(u["alias_to_slot"])
        assert len(b) == num_slots and set(b.values()) == set(range(num_slots))
        seen_bijections.add(tuple(sorted(b.items())))
        for a, s in b.items():
            alias_slot[(a, int(s))] += 1
    expected_n = 48 if num_slots == 4 else 12
    expected_per_fp = 12 if num_slots == 4 else 3
    expected_per_as = 6 if num_slots == 4 else 2
    fp_exact = all(fam_parity[(f, p)] == expected_per_fp for f in (0, 1) for p in ("even", "odd"))
    as_exact = all(v == expected_per_as for v in alias_slot.values())
    return {
        "num_slots": num_slots,
        "n_units": len(units),
        "n_unique_bijections": len(seen_bijections),
        "family_parity_counts": {f"fam{k[0]}_{k[1]}": v for k, v in sorted(fam_parity.items())},
        "family_parity_exact_balanced": bool(fp_exact and len(units) == expected_n and len(seen_bijections) == expected_n),
        "alias_slot_exact_uniform": bool(as_exact),
    }


def derange_alias_map(alias_to_slot: Mapping[str, int]) -> dict[str, int]:
    """Zero-fixed-point cyclic derangement shifting alias at slot s -> (s + 1) % n."""
    slot_to_alias = {int(s): str(a) for a, s in alias_to_slot.items()}
    n = len(slot_to_alias)
    if set(slot_to_alias.keys()) != set(range(n)) or n not in (3, 4):
        raise ValueError(f"Invalid slots for derangement: {sorted(slot_to_alias.keys())}")
    out = {slot_to_alias[s]: (s + 1) % n for s in range(n)}
    for a, old_s in alias_to_slot.items():
        assert out[a] != int(old_s)
    return out


def rename_option_map_for_alias_perm(
    option_map: Sequence[tuple[str, str]],
    old_alias_to_slot: Mapping[str, int],
    new_alias_to_slot: Mapping[str, int],
) -> tuple[tuple[str, str], ...]:
    """Consistently rename alias labels inside option_map (e.g., for JUMP ALIAS_PERM) preserving physical slots."""
    new_s2a = {int(s): str(a) for a, s in new_alias_to_slot.items()}
    out: list[tuple[str, str]] = []
    for ltr, val in option_map:
        if val in old_alias_to_slot:
            phys_slot = int(old_alias_to_slot[val])
            out.append((str(ltr), new_s2a[phys_slot]))
        else:
            out.append((str(ltr), str(val)))
    return tuple(out)


def permute_option_map(
    option_map: Sequence[tuple[str, str]],
    *,
    mode: Literal["cyclic_shift", "swap_non_target"],
    target_semantic_val: str | None = None,
) -> tuple[tuple[str, str], ...]:
    """Permute letter->value mapping.

    - `cyclic_shift`: rotates every value by 1 letter (moves the correct option letter!).
    - `swap_non_target`: for >= 3 options, swaps two non-target values while KEEPING the target letter fixed!
    """
    n = len(option_map)
    if n < 2:
        raise ValueError("option_map requires >= 2 entries")
    ltrs = [str(k) for k, _ in option_map]
    vals = [str(v) for _, v in option_map]
    if mode == "cyclic_shift":
        rot = vals[1:] + vals[:1]
        return tuple(zip(ltrs, rot))
    if mode == "swap_non_target":
        if n < 3 or target_semantic_val is None:
            raise ValueError("swap_non_target requires >= 3 options and target_semantic_val")
        non_t = [i for i, v in enumerate(vals) if v != target_semantic_val]
        if len(non_t) < 2:
            raise ValueError(f"Not enough non-target entries in {option_map}")
        new_vals = list(vals)
        i0, i1 = non_t[0], non_t[1]
        new_vals[i0], new_vals[i1] = new_vals[i1], new_vals[i0]
        return tuple(zip(ltrs, new_vals))
    raise ValueError(f"Unsupported permute_option_map mode: {mode!r}")


# ---------------------------------------------------------------------------
# Independent Ground Truth Extraction (Fail-Closed, All 5 Tasks)
# ---------------------------------------------------------------------------

def extract_option_i_ground_truth(
    table_text: str,
    task: CoreTraceTask,
    alias_to_slot: Mapping[str, int],
    *,
    u_alias: str | None = None,
    v_alias: str | None = None,
    option_map: Sequence[tuple[str, str]] | None = None,
    num_slots: int | None = None,
) -> dict[str, Any]:
    """Compute exact Option (i) ground truth strictly from the rendered physical table, bindings & options."""
    rows = parse_base352_pair_table(table_text)
    inferred_n = int(num_slots) if num_slots is not None else len(alias_to_slot)
    if inferred_n not in (3, 4) or len(alias_to_slot) != inferred_n:
        raise OptionIGroundTruthError(f"Slot count mismatch: num_slots={inferred_n}, bindings={dict(alias_to_slot)}")
    if set(int(s) for s in alias_to_slot.values()) != set(range(inferred_n)):
        raise OptionIGroundTruthError(f"Bindings do not form bijection onto 0..{inferred_n-1}: {dict(alias_to_slot)}")

    if task == "JUMP":
        if inferred_n != 4:
            raise OptionIGroundTruthError(f"JUMP requires 4 slots, got {inferred_n}")
        if option_map is None or len(option_map) != 5:
            raise OptionIGroundTruthError("JUMP requires 5-entry option_map")
        s2a = {int(s): str(a) for a, s in alias_to_slot.items()}
        dots: list[int] = []
        dot_strs: list[str] = []
        deg = [0, 0, 0, 0]
        for (i, j) in PAIR_INDICES:
            if (i, j) not in rows:
                raise OptionIGroundTruthError(f"JUMP missing pair row ({i},{j})")
            valid, r0, m0, r1, m1 = rows[(i, j)]
            if valid != 1:
                raise OptionIGroundTruthError(f"JUMP invalid pair row ({i},{j}) with valid={valid}")
            dot = int(r0) * int(r1) + int(m0) * int(m1)
            if dot == 0:
                raise OptionIGroundTruthError(f"JUMP exact zero dot on ({i},{j})")
            dots.append(dot)
            dot_strs.append(format_signed_dot5(dot))
            if dot < 0:
                deg[i] += 1
                deg[j] += 1
        if sum(deg) == 0:
            sem = "CLEAN"
            opt_val = "CLEAN"
        else:
            centers = [i for i, d in enumerate(deg) if d == 3]
            if len(centers) != 1 or sorted(deg) != [1, 1, 1, 3]:
                raise OptionIGroundTruthError(f"JUMP non-star negative-edge degrees: {deg}")
            c = centers[0]
            sem = f"S{c}"
            opt_val = s2a[c]
        val_to_ltr = {str(v): str(k) for k, v in option_map}
        expected_vals = {"CLEAN", s2a[0], s2a[1], s2a[2], s2a[3]}
        if set(val_to_ltr.keys()) != expected_vals or set(val_to_ltr.values()) != {"A", "B", "C", "D", "E"}:
            raise OptionIGroundTruthError(f"JUMP option_map domain mismatch: {option_map}")
        opt_ltr = val_to_ltr[opt_val]
        dots_csv = ",".join(dot_strs)
        degs_csv = ",".join(str(d) for d in deg)
        target_str = f"JUMP|{dots_csv}|{degs_csv}|{sem}|{opt_ltr}"
        return {
            "task": "JUMP",
            "num_slots": 4,
            "alias_to_slot": dict(alias_to_slot),
            "option_map": tuple((str(k), str(v)) for k, v in option_map),
            "dots_int": dots,
            "dots_str": dot_strs,
            "neg_degrees": deg,
            "sem": sem,
            "opt_semantic_val": opt_val,
            "opt": opt_ltr,
            "final_ans": opt_ltr,
            "target_str": target_str,
        }

    # Pair-queried tasks: SIGN, PHASE, AXIS
    if u_alias is None or v_alias is None:
        raise OptionIGroundTruthError(f"{task} requires u_alias and v_alias")
    if u_alias not in alias_to_slot or v_alias not in alias_to_slot:
        raise OptionIGroundTruthError(f"Query aliases ({u_alias!r}, {v_alias!r}) missing from bindings {dict(alias_to_slot)}")
    u_slot = int(alias_to_slot[u_alias])
    v_slot = int(alias_to_slot[v_alias])
    if u_slot == v_slot or u_slot >= inferred_n or v_slot >= inferred_n:
        raise OptionIGroundTruthError(f"Invalid pair slots (S{u_slot}, S{v_slot}) for num_slots={inferred_n}")
    s_min, s_max = (u_slot, v_slot) if u_slot < v_slot else (v_slot, u_slot)
    if (s_min, s_max) not in rows:
        raise OptionIGroundTruthError(f"Missing table row (S{s_min},S{s_max})")
    valid, raw_h0_re, raw_h0_im, raw_h1_re, raw_h1_im = rows[(s_min, s_max)]
    if valid != 1:
        raise OptionIGroundTruthError(f"Requested pair (S{u_slot},S{v_slot}) has valid={valid}")
    reversed_dir = bool(u_slot > v_slot)
    rev_tag = "R1" if reversed_dir else "R0"
    uv_str = f"S{u_slot}>S{v_slot}"
    row_str = f"(S{s_min},S{s_max})"
    ori_h0_im = -raw_h0_im if reversed_dir else raw_h0_im
    ori_h1_im = -raw_h1_im if reversed_dir else raw_h1_im

    if task == "SIGN":
        if option_map is None or len(option_map) != 2:
            raise OptionIGroundTruthError("SIGN requires 2-entry option_map")
        im_sum = ori_h0_im + ori_h1_im
        if im_sum == 0:
            raise OptionIGroundTruthError(f"SIGN exact zero oriented Im sum on ({u_slot},{v_slot})")
        sem = "POS" if im_sum > 0 else "NEG"
        val_to_ltr = {str(v): str(k) for k, v in option_map}
        if set(val_to_ltr.keys()) != {"POS", "NEG"} or set(val_to_ltr.values()) != {"A", "B"}:
            raise OptionIGroundTruthError(f"SIGN option_map invalid: {option_map}")
        opt_ltr = val_to_ltr[sem]
        raw_ints = [int(raw_h0_im), int(raw_h1_im)]
        raw_strs = [format_signed_coord3(x) for x in raw_ints]
        target_str = f"{uv_str}|{rev_tag}|{row_str}|{raw_strs[0]}|{raw_strs[1]}|{sem}|{opt_ltr}"
    elif task == "PHASE":
        if abs(raw_h0_re) == abs(ori_h0_im) or (raw_h0_re == 0 and ori_h0_im == 0):
            raise OptionIGroundTruthError(f"PHASE exact Z4 tie/zero: re={raw_h0_re}, ori_im={ori_h0_im}")
        if abs(raw_h0_re) > abs(ori_h0_im):
            sem = "0" if raw_h0_re > 0 else "2"
        else:
            sem = "1" if ori_h0_im > 0 else "3"
        opt_ltr = None
        raw_ints = [int(raw_h0_re), int(raw_h0_im)]
        raw_strs = [format_signed_coord3(x) for x in raw_ints]
        target_str = f"{uv_str}|{rev_tag}|{row_str}|{raw_strs[0]}|{raw_strs[1]}|{sem}"
    elif task == "AXIS":
        if option_map is None or len(option_map) != 3:
            raise OptionIGroundTruthError("AXIS requires 3-entry option_map")
        re_sum = raw_h0_re + raw_h1_re
        im_sum = ori_h0_im + ori_h1_im
        if abs(im_sum) == abs(re_sum):
            raise OptionIGroundTruthError(f"AXIS exact boundary tie |I|==|R|: R={re_sum}, I={im_sum}")
        if abs(im_sum) > abs(re_sum):
            sem = "POS" if im_sum > 0 else "NEG"
        else:
            sem = "NON_ORTHO"
        val_to_ltr = {str(v): str(k) for k, v in option_map}
        if set(val_to_ltr.keys()) != {"POS", "NEG", "NON_ORTHO"} or set(val_to_ltr.values()) != {"A", "B", "C"}:
            raise OptionIGroundTruthError(f"AXIS option_map invalid: {option_map}")
        opt_ltr = val_to_ltr[sem]
        raw_ints = [int(raw_h0_re), int(raw_h0_im), int(raw_h1_re), int(raw_h1_im)]
        raw_strs = [format_signed_coord3(x) for x in raw_ints]
        target_str = f"{uv_str}|{rev_tag}|{row_str}|{raw_strs[0]}|{raw_strs[1]}|{raw_strs[2]}|{raw_strs[3]}|{sem}|{opt_ltr}"
    else:
        raise ValueError(f"Unsupported task: {task!r}")

    return {
        "task": task,
        "num_slots": inferred_n,
        "alias_to_slot": dict(alias_to_slot),
        "option_map": tuple((str(k), str(v)) for k, v in option_map) if option_map is not None else None,
        "u_alias": u_alias,
        "v_alias": v_alias,
        "u_slot": u_slot,
        "v_slot": v_slot,
        "uv_str": uv_str,
        "row_key": [s_min, s_max],
        "row_str": row_str,
        "reversed_dir": reversed_dir,
        "rev_tag": rev_tag,
        "raw_fields_int": raw_ints,
        "raw_fields_str": raw_strs,
        "sem": sem,
        "opt": opt_ltr,
        "final_ans": opt_ltr if opt_ltr is not None else sem,
        "target_str": target_str,
    }


def verify_option_i_against_dual_oracles(
    page: np.ndarray,
    starts: Sequence[int],
    *,
    task: CoreTraceTask,
    alias_to_slot: Mapping[str, int],
    u_alias: str | None = None,
    v_alias: str | None = None,
    option_map: Sequence[tuple[str, str]] | None = None,
) -> dict[str, Any]:
    """Cross-verify Option (i) ground truth against BOTH independent O1 (raw FP64) and O2 (QuantizedOperatorState)."""
    raw_state = extract_s20_operator_state(page, mode="full")
    st, _, _ = canonicalize_state_and_aliases(raw_state)
    tbl = render_s20_struct_table(st)
    n_slots = len(starts)
    s2a = {int(s): str(a) for a, s in alias_to_slot.items()}
    aliases_by_slot = [s2a[s] for s in range(n_slots)]
    expr_spec: dict[str, Any] = {}
    if task != "JUMP":
        assert u_alias is not None and v_alias is not None
        expr_spec = {"u": int(alias_to_slot[u_alias]), "v": int(alias_to_slot[v_alias])}
    om_seq = tuple(option_map) if option_map is not None else ()
    o1_ans, o1_meta = oracle_o1_raw_solve(
        page, starts, task_type=task, expr_spec=expr_spec, option_map=om_seq, aliases_by_slot=aliases_by_slot
    )
    o2_ans, o2_meta = oracle_o2_state_solve(
        st, task_type=task, expr_spec=expr_spec, option_map=om_seq, aliases_by_slot=aliases_by_slot
    )
    if o1_ans != o2_ans:
        raise OptionIGroundTruthError(f"O1/O2 divergence on {task}: O1={o1_ans} ({o1_meta}) vs O2={o2_ans} ({o2_meta})")
    gt = extract_option_i_ground_truth(
        tbl, task, alias_to_slot, u_alias=u_alias, v_alias=v_alias, option_map=option_map, num_slots=n_slots
    )
    if gt["final_ans"] != o1_ans or gt["final_ans"] != o2_ans:
        raise OptionIGroundTruthError(f"Option (i) answer {gt['final_ans']!r} != O1/O2 {o1_ans!r}")
    return {"table_text": tbl, "gt": gt, "o1_ans": o1_ans, "o2_ans": o2_ans, "dual_oracle_exact": True}


# ---------------------------------------------------------------------------
# Prompt Renderers (Exact P2.1 for SIGN/PHASE + Frozen Dot #74 for AXIS/JUMP/SEL)
# ---------------------------------------------------------------------------

def make_option_i_suffix(
    task: CoreTraceTask,
    alias_to_slot: Mapping[str, int],
    *,
    u_alias: str | None = None,
    v_alias: str | None = None,
    option_map: Sequence[tuple[str, str]] | None = None,
) -> str:
    b_line = format_bindings_line(alias_to_slot)
    if task == "SIGN":
        assert u_alias is not None and v_alias is not None and option_map is not None
        o_line = format_options_line(option_map)
        return (
            f"\n</iq_signal>\n{b_line}\nTask: SIGN {u_alias}>{v_alias}\n{o_line}\n"
            "Output one line only: Su>Sv|R{0|1}|(Si,Sj)|raw_h0_im|raw_h1_im|SEM|OPT\n"
            "where Su and Sv are the bound slots for the queried aliases in order, R0 if u<v else R1, "
            "(Si,Sj) is the canonical table row with i<j, raw_h0_im and raw_h1_im are its verbatim signed Im "
            "integers from the table (without negating), SEM is POS or NEG after negating both Im values when R1, "
            "and OPT is the matching option letter A or B.\nReply:"
        )
    if task == "PHASE":
        assert u_alias is not None and v_alias is not None
        return (
            f"\n</iq_signal>\n{b_line}\nTask: PHASE {u_alias}>{v_alias}\nDigit 0..3\n"
            "Output one line only: Su>Sv|R{0|1}|(Si,Sj)|raw_h0_re|raw_h0_im|SEM\n"
            "where Su and Sv are the bound slots for the queried aliases in order, R0 if u<v else R1, "
            "(Si,Sj) is the canonical table row with i<j, raw_h0_re and raw_h0_im are its verbatim signed h0 "
            "integers from the table (without negating), and SEM is one Z4 digit 0..3 after negating h0_im when R1.\nReply:"
        )
    if task == "AXIS":
        assert u_alias is not None and v_alias is not None and option_map is not None
        o_line = format_options_line(option_map)
        return (
            f"\n</iq_signal>\n{b_line}\nTask: AXIS {u_alias}>{v_alias}\n{o_line}\n"
            "Output one line only: Su>Sv|R{0|1}|(Si,Sj)|re0|im0|re1|im1|SEM|OPT\n"
            "where Su and Sv are the bound slots in order, R0 if u<v else R1, (Si,Sj) is the canonical table row "
            "with i<j, re0,im0,re1,im1 are its four verbatim signed integers from the table (without negating), "
            "SEM is POS/NEG if |I|>|R| else NON_ORTHO after negating im0 and im1 when R1, "
            "and OPT is the matching option letter A, B, or C.\nReply:"
        )
    if task == "JUMP":
        assert option_map is not None
        o_line = format_options_line(option_map)
        return (
            f"\n</iq_signal>\n{b_line}\nTask: JUMP\n{o_line}\n"
            "Output one line only: JUMP|D01,D02,D03,D12,D13,D23|d0,d1,d2,d3|SEM|OPT\n"
            "where each Dij is the exact signed 5-digit dot re0*re1+im0*im1 on canonical pair (Si,Sj), "
            "d0..d3 are negative-edge degrees (0..3) of S0..S3, SEM is CLEAN or the unique star center S0..S3, "
            "and OPT is the matching option letter A..E via current bindings.\nReply:"
        )
    raise ValueError(f"Unsupported task: {task!r}")


# ---------------------------------------------------------------------------
# Strict Single-Line Parser (Zero Oracle Backfill, Rejects -0 & Contradictions)
# ---------------------------------------------------------------------------

def _strip_deployed_eos(gen_text: str, eos_tokens: Sequence[str] = ("<|im_end|>", "<|endoftext|>")) -> str:
    txt = str(gen_text)
    for tok in eos_tokens:
        if txt.endswith(tok):
            txt = txt[: -len(tok)]
    return txt


def parse_option_i_output(
    gen_text: str,
    task: CoreTraceTask,
    gt: Mapping[str, Any],
    *,
    eos_tokens: Sequence[str] = ("<|im_end|>", "<|endoftext|>"),
    allow_trailing_newline: bool = True,
) -> dict[str, Any]:
    """Strict Option (i) parser: grades raw free-generated text with ZERO backfill or substring rescue."""
    cleaned = _strip_deployed_eos(gen_text, eos_tokens=eos_tokens)
    if allow_trailing_newline:
        cleaned = cleaned.rstrip("\r\n")
    # Reject empty, leading/trailing spaces, or multi-line outputs!
    has_extra_lines = ("\n" in cleaned) or ("\r" in cleaned)
    first_line = cleaned if not has_extra_lines else cleaned.splitlines()[0]

    def _malformed(reason: str) -> dict[str, Any]:
        return {
            "parsed_ok": False,
            "malformed_or_abstain": True,
            "reject_reason": reason,
            "first_line": first_line,
            "ordered_uv_exact": False,
            "rev_exact": False,
            "row_match_canonical": False,
            "raw_fields_exact_int": False,
            "raw_fields_exact_str": False,
            "dots_exact": False,
            "degrees_exact": False,
            "sem_exact": False,
            "opt_exact": False,
            "final_ans_exact": False,
            "trace_self_consistent": False,
            "contradictory_fields": False,
            "full_grounded_exact": False,
            "self_consistent_but_wrong": False,
            "final_ans_right_but_trace_wrong": False,
            "parsed_uv": None,
            "parsed_rev": None,
            "parsed_row": None,
            "parsed_raw_fields_int": None,
            "parsed_dots_int": None,
            "parsed_degrees": None,
            "parsed_sem": None,
            "parsed_opt": None,
            "prefix_before_opt": None,
        }

    if not cleaned or has_extra_lines:
        return _malformed("empty_or_multiline")
    if cleaned != cleaned.strip():
        return _malformed("leading_or_trailing_whitespace")

    num_slots = int(gt.get("num_slots", 4))

    if task == "JUMP":
        m = _RE_OPT_I_JUMP.match(cleaned)
        if not m:
            return _malformed("regex_mismatch_jump")
        dot_strs = [m.group(i) for i in range(1, 7)]
        deg_ints = [int(m.group(i)) for i in range(7, 11)]
        sem_s = str(m.group(11))
        opt_s = str(m.group(12))
        for ds in dot_strs:
            if _NEG_ZERO_RE.match(ds):
                return _malformed("negative_zero_dot")
        dot_ints = [int(ds) for ds in dot_strs]
        if any(abs(x) > JUMP_DOT_ABS_MAX for x in dot_ints):
            return _malformed("dot_out_of_quant_bounds")

        # Internal consistency check strictly from parsed fields + current bindings/options!
        consistent = True
        if any(x == 0 for x in dot_ints):
            consistent = False
        else:
            exp_deg = [0, 0, 0, 0]
            for (i, j), dv in zip(PAIR_INDICES, dot_ints):
                if dv < 0:
                    exp_deg[i] += 1
                    exp_deg[j] += 1
            if exp_deg != deg_ints:
                consistent = False
            elif sum(exp_deg) == 0:
                exp_sem = "CLEAN"
            else:
                ctrs = [i for i, d in enumerate(exp_deg) if d == 3]
                if len(ctrs) != 1 or sorted(exp_deg) != [1, 1, 1, 3]:
                    consistent = False
                    exp_sem = None
                else:
                    exp_sem = f"S{ctrs[0]}"
            if consistent and exp_sem != sem_s:
                consistent = False
            if consistent and gt.get("option_map") is not None and gt.get("alias_to_slot") is not None:
                s2a = {int(s): str(a) for a, s in gt["alias_to_slot"].items()}
                val_to_ltr = {str(v): str(k) for k, v in gt["option_map"]}
                exp_val = "CLEAN" if sem_s == "CLEAN" else s2a[int(sem_s[1])]
                if val_to_ltr.get(exp_val) != opt_s:
                    consistent = False

        dots_ok = (dot_ints == list(gt["dots_int"]))
        degs_ok = (deg_ints == list(gt["neg_degrees"]))
        sem_ok = (sem_s == str(gt["sem"]))
        opt_ok = (opt_s == str(gt["opt"]))
        full_ok = bool(consistent and dots_ok and degs_ok and sem_ok and opt_ok)
        prefix_before_opt = f"JUMP|{','.join(dot_strs)}|{','.join(str(d) for d in deg_ints)}|{sem_s}"
        return {
            "parsed_ok": True,
            "malformed_or_abstain": False,
            "reject_reason": None,
            "first_line": cleaned,
            "ordered_uv_exact": True,
            "rev_exact": True,
            "row_match_canonical": True,
            "raw_fields_exact_int": bool(dots_ok),
            "raw_fields_exact_str": bool(dot_strs == list(gt["dots_str"])),
            "dots_exact": bool(dots_ok),
            "degrees_exact": bool(degs_ok),
            "sem_exact": bool(sem_ok),
            "opt_exact": bool(opt_ok),
            "final_ans_exact": bool(opt_ok),
            "trace_self_consistent": bool(consistent),
            "contradictory_fields": bool(not consistent),
            "full_grounded_exact": bool(full_ok),
            "self_consistent_but_wrong": bool(consistent and not full_ok),
            "final_ans_right_but_trace_wrong": bool(opt_ok and not full_ok),
            "parsed_uv": None,
            "parsed_rev": None,
            "parsed_row": None,
            "parsed_raw_fields_int": dot_ints,
            "parsed_dots_int": dot_ints,
            "parsed_degrees": deg_ints,
            "parsed_sem": sem_s,
            "parsed_opt": opt_s,
            "prefix_before_opt": prefix_before_opt,
        }

    # Pair-queried tasks: SIGN, PHASE, AXIS
    if task == "SIGN":
        m = _RE_OPT_I_SIGN.match(cleaned)
        if not m:
            return _malformed("regex_mismatch_sign")
        pu, pv, rev_s, ru, rv = int(m.group(1)), int(m.group(2)), m.group(3), int(m.group(4)), int(m.group(5))
        raw_strs = [m.group(6), m.group(7)]
        sem_s, opt_s = str(m.group(8)), str(m.group(9))
    elif task == "PHASE":
        m = _RE_OPT_I_PHASE.match(cleaned)
        if not m:
            return _malformed("regex_mismatch_phase")
        pu, pv, rev_s, ru, rv = int(m.group(1)), int(m.group(2)), m.group(3), int(m.group(4)), int(m.group(5))
        raw_strs = [m.group(6), m.group(7)]
        sem_s, opt_s = str(m.group(8)), None
    elif task == "AXIS":
        m = _RE_OPT_I_AXIS.match(cleaned)
        if not m:
            return _malformed("regex_mismatch_axis")
        pu, pv, rev_s, ru, rv = int(m.group(1)), int(m.group(2)), m.group(3), int(m.group(4)), int(m.group(5))
        raw_strs = [m.group(6), m.group(7), m.group(8), m.group(9)]
        sem_s, opt_s = str(m.group(10)), str(m.group(11))
    else:
        raise ValueError(f"Unsupported task: {task!r}")

    # Reject negative zero & out-of-range slots/coords fail-closed!
    for rs in raw_strs:
        if _NEG_ZERO_RE.match(rs):
            return _malformed("negative_zero_coord")
    raw_ints = [int(rs) for rs in raw_strs]
    if any(abs(x) > COORD_ABS_MAX for x in raw_ints):
        return _malformed("coord_out_of_quant_bounds")
    if max(pu, pv, ru, rv) >= num_slots:
        return _malformed("invalid_slot_index_for_num_slots")

    # Internal trace self-consistency check (detects contradictory fields!)
    consistent = True
    if pu == pv or ru >= rv:
        consistent = False
    else:
        exp_rev = "R1" if pu > pv else "R0"
        exp_row = (min(pu, pv), max(pu, pv))
        if rev_s != exp_rev or (ru, rv) != exp_row:
            consistent = False
        else:
            is_rev = (rev_s == "R1")
            if task == "SIGN":
                im0 = -raw_ints[0] if is_rev else raw_ints[0]
                im1 = -raw_ints[1] if is_rev else raw_ints[1]
                s_im = im0 + im1
                if s_im == 0:
                    consistent = False
                elif ("POS" if s_im > 0 else "NEG") != sem_s:
                    consistent = False
            elif task == "PHASE":
                re0 = raw_ints[0]
                im0 = -raw_ints[1] if is_rev else raw_ints[1]
                if abs(re0) == abs(im0) or (re0 == 0 and im0 == 0):
                    consistent = False
                else:
                    exp_k = ("0" if re0 > 0 else "2") if abs(re0) > abs(im0) else ("1" if im0 > 0 else "3")
                    if exp_k != sem_s:
                        consistent = False
            elif task == "AXIS":
                re_sum = raw_ints[0] + raw_ints[2]
                im_sum = (-raw_ints[1] if is_rev else raw_ints[1]) + (-raw_ints[3] if is_rev else raw_ints[3])
                if abs(im_sum) == abs(re_sum):
                    consistent = False
                else:
                    exp_sem = ("POS" if im_sum > 0 else "NEG") if abs(im_sum) > abs(re_sum) else "NON_ORTHO"
                    if exp_sem != sem_s:
                        consistent = False
            if consistent and opt_s is not None and gt.get("option_map") is not None:
                val_to_ltr = {str(v): str(k) for k, v in gt["option_map"]}
                if val_to_ltr.get(sem_s) != opt_s:
                    consistent = False

    uv_ok = (pu == int(gt["u_slot"]) and pv == int(gt["v_slot"]))
    rev_ok = (rev_s == str(gt["rev_tag"]))
    row_ok = ((ru, rv) == tuple(gt["row_key"]))
    raw_int_ok = (raw_ints == list(gt["raw_fields_int"]))
    raw_str_ok = (raw_strs == list(gt["raw_fields_str"]))
    sem_ok = (sem_s == str(gt["sem"]))
    opt_ok = True if task == "PHASE" else (opt_s == str(gt["opt"]))
    final_ok = opt_ok if task != "PHASE" else sem_ok
    full_ok = bool(consistent and uv_ok and rev_ok and row_ok and raw_int_ok and raw_str_ok and sem_ok and opt_ok)
    prefix_before_opt = f"S{pu}>S{pv}|{rev_s}|(S{ru},S{rv})|{'|'.join(raw_strs)}|{sem_s}"
    return {
        "parsed_ok": True,
        "malformed_or_abstain": False,
        "reject_reason": None,
        "first_line": cleaned,
        "ordered_uv_exact": bool(uv_ok),
        "rev_exact": bool(rev_ok),
        "row_match_canonical": bool(row_ok),
        "raw_fields_exact_int": bool(raw_int_ok),
        "raw_fields_exact_str": bool(raw_str_ok),
        "dots_exact": False,
        "degrees_exact": False,
        "sem_exact": bool(sem_ok),
        "opt_exact": bool(opt_ok),
        "final_ans_exact": bool(final_ok),
        "trace_self_consistent": bool(consistent),
        "contradictory_fields": bool(not consistent),
        "full_grounded_exact": bool(full_ok),
        "self_consistent_but_wrong": bool(consistent and not full_ok),
        "final_ans_right_but_trace_wrong": bool(final_ok and not full_ok),
        "parsed_uv": [pu, pv],
        "parsed_rev": rev_s,
        "parsed_row": [ru, rv],
        "parsed_raw_fields_int": raw_ints,
        "parsed_dots_int": None,
        "parsed_degrees": None,
        "parsed_sem": sem_s,
        "parsed_opt": opt_s,
        "prefix_before_opt": prefix_before_opt,
    }


# ---------------------------------------------------------------------------
# BPE-Verified Target & Per-Token Weight Builder (All 5 Tasks) + Budget Audit
# ---------------------------------------------------------------------------

def build_option_i_target_and_weights(tokenizer: Any, gt: Mapping[str, Any], eos_id: int) -> dict[str, Any]:
    """Exact BPE group alignment and un-starved weights for SIGN, PHASE, AXIS, and JUMP."""
    task = str(gt["task"])
    target_str = str(gt["target_str"])
    is_mock_tok = not callable(tokenizer)

    if task == "JUMP":
        dots_csv = ",".join(str(x) for x in gt["dots_str"])
        degs_csv = ",".join(str(d) for d in gt["neg_degrees"])
        segs: list[tuple[str, str]] = [
            ("header", "JUMP"),
            ("dots", f"|{dots_csv}"),
            ("degs", f"|{degs_csv}|"),
            ("sem", str(gt["sem"])),
            ("opt", f"|{gt['opt']}"),
        ]
    else:
        raw_strs = [str(x) for x in gt["raw_fields_str"]]
        segs = [
            ("uv", str(gt["uv_str"])),
            ("rev", f"|{gt['rev_tag']}"),
            ("row", f"|{gt['row_str']}|"),
            ("raw0", raw_strs[0]),
        ]
        for r_i in range(1, len(raw_strs)):
            segs.append((f"raw{r_i}", f"|{raw_strs[r_i]}"))
        segs.append(("sem_sep", "|"))
        segs.append(("sem", str(gt["sem"])))
        if task in ("SIGN", "AXIS"):
            segs.append(("opt", f"|{gt['opt']}"))

    rebuilt = "".join(s for _, s in segs)
    if rebuilt != target_str:
        raise ValueError(f"Segment concat mismatch: {rebuilt!r} != {target_str!r}")

    spans: list[tuple[str, int, int]] = []
    cur = 0
    for gn, gtxt in segs:
        spans.append((gn, cur, cur + len(gtxt)))
        cur += len(gtxt)

    groups: dict[str, list[int]] = {gn: [] for gn, _ in segs}
    groups["eos"] = []

    if not is_mock_tok:
        enc = tokenizer(target_str, add_special_tokens=False, return_offsets_mapping=True)
        t_ids = [int(x) for x in enc["input_ids"]]
        offs = list(enc["offset_mapping"])
        for ti, (a, b) in enumerate(offs):
            matched = False
            for gn, s0, s1 in spans:
                if a >= s0 and b <= s1:
                    groups[gn].append(ti)
                    matched = True
                    break
            if not matched:
                raise RuntimeError(f"Cross-group BPE token idx={ti} ({a},{b}) in {target_str!r}")
    else:
        t_ids = []
        for gn, gtxt in segs:
            g_ids = [int(x) for x in tokenizer.encode(gtxt, add_special_tokens=False)]
            s0 = len(t_ids)
            t_ids.extend(g_ids)
            groups[gn].extend(range(s0, len(t_ids)))

    full_target_ids = list(t_ids) + [int(eos_id)]
    groups["eos"] = [len(full_target_ids) - 1]
    weights = [0.0] * len(full_target_ids)

    if task == "JUMP":
        for ti in groups["header"]:
            weights[ti] = W_JUMP_HEADER / float(len(groups["header"]))
        for ti in groups["dots"]:
            weights[ti] = W_JUMP_DOTS_GROUP / float(len(groups["dots"]))
        for ti in groups["degs"]:
            weights[ti] = W_JUMP_DEGS_GROUP / float(len(groups["degs"]))
        for ti in groups["sem"]:
            weights[ti] = W_JUMP_SEM / float(len(groups["sem"]))
        opt_key_idx = groups["opt"][-1]
        for ti in groups["opt"]:
            weights[ti] = W_JUMP_OPT if ti == opt_key_idx else (W_SIGN_OPT_SEP / float(max(1, len(groups["opt"]) - 1)))
        weights[groups["eos"][0]] = W_EOS
        expected_w = EXPECTED_TOTAL_WEIGHT_JUMP
    else:
        if (not is_mock_tok) and len(groups["uv"]) == 4:
            uv_i = groups["uv"]
            weights[uv_i[0]], weights[uv_i[1]], weights[uv_i[2]], weights[uv_i[3]] = (
                W_UV_STRUCT_TOK, W_UV_SLOT_DIGIT, W_UV_STRUCT_TOK, W_UV_SLOT_DIGIT
            )
        else:
            for ti in groups["uv"]:
                weights[ti] = (2.0 * W_UV_SLOT_DIGIT + 2.0 * W_UV_STRUCT_TOK) / float(len(groups["uv"]))

        rev_key_idx = groups["rev"][-1]
        for ti in groups["rev"]:
            weights[ti] = W_REV_KEY_DIGIT if ti == rev_key_idx else (W_REV_STRUCT_TOK / float(max(1, len(groups["rev"]) - 1)))

        if (not is_mock_tok) and len(groups["row"]) == 6:
            r_i = groups["row"]
            weights[r_i[0]] = W_ROW_SLOT_DIGIT * 0.5
            weights[r_i[1]] = W_ROW_SLOT_DIGIT * 0.5
            for ti in r_i[2:]:
                weights[ti] = W_ROW_SLOT_DIGIT
        else:
            for ti in groups["row"]:
                weights[ti] = W_AUX_ROW_GROUP / float(len(groups["row"]))

        raw_w = W_AXIS_RAW_EACH if task == "AXIS" else W_RAW_GROUP
        for gn, _ in segs:
            if gn.startswith("raw"):
                for ti in groups[gn]:
                    weights[ti] = raw_w / float(len(groups[gn]))

        for ti in groups["sem_sep"]:
            weights[ti] = W_REV_STRUCT_TOK / float(len(groups["sem_sep"]))
        sem_w = W_PHASE_SEM if task == "PHASE" else (W_AXIS_SEM if task == "AXIS" else W_SIGN_SEM)
        for ti in groups["sem"]:
            weights[ti] = sem_w / float(len(groups["sem"]))

        if task in ("SIGN", "AXIS"):
            opt_w = W_AXIS_OPT if task == "AXIS" else W_SIGN_OPT
            opt_key_idx = groups["opt"][-1]
            for ti in groups["opt"]:
                weights[ti] = opt_w if ti == opt_key_idx else (W_SIGN_OPT_SEP / float(max(1, len(groups["opt"]) - 1)))
        weights[groups["eos"][0]] = W_EOS
        expected_w = (
            EXPECTED_TOTAL_WEIGHT_PHASE if task == "PHASE"
            else (EXPECTED_TOTAL_WEIGHT_AXIS if task == "AXIS" else EXPECTED_TOTAL_WEIGHT_SIGN)
        )

    if abs(sum(weights) - expected_w) > 1e-10:
        raise AssertionError(f"Weight sum mismatch on {task}: got {sum(weights)} expected {expected_w}")

    return {
        "task": task,
        "target_str": target_str,
        "target_ids": full_target_ids,
        "n_tokens_incl_eos": len(full_target_ids),
        "groups": groups,
        "weights": weights,
        "total_weight": float(sum(weights)),
    }


def measure_five_task_token_and_l4_budget(
    tokenizer: Any,
    eos_id: int,
    *,
    sec_per_gen_token_l4_b1: float = 0.23,
) -> dict[str, Any]:
    """Empirically measure real tokenizer lengths across all 5 tasks and project L4 B=1 uncached eval budgets."""
    canonical_probes: dict[str, dict[str, Any]] = {
        "SIGN": {
            "task": "SIGN", "uv_str": "S2>S1", "rev_tag": "R1", "row_str": "(S1,S2)",
            "raw_fields_str": ["+115", "+115"], "sem": "NEG", "opt": "B",
            "target_str": "S2>S1|R1|(S1,S2)|+115|+115|NEG|B",
        },
        "PHASE": {
            "task": "PHASE", "uv_str": "S2>S1", "rev_tag": "R1", "row_str": "(S1,S2)",
            "raw_fields_str": ["+002", "-116"], "sem": "1", "opt": None,
            "target_str": "S2>S1|R1|(S1,S2)|+002|-116|1",
        },
        "AXIS_POS": {
            "task": "AXIS", "uv_str": "S2>S1", "rev_tag": "R1", "row_str": "(S1,S2)",
            "raw_fields_str": ["+003", "+115", "+002", "+116"], "sem": "NEG", "opt": "C",
            "target_str": "S2>S1|R1|(S1,S2)|+003|+115|+002|+116|NEG|C",
        },
        "AXIS_NON_ORTHO": {
            "task": "AXIS", "uv_str": "S2>S1", "rev_tag": "R1", "row_str": "(S1,S2)",
            "raw_fields_str": ["+115", "-002", "+116", "+001"], "sem": "NON_ORTHO", "opt": "A",
            "target_str": "S2>S1|R1|(S1,S2)|+115|-002|+116|+001|NON_ORTHO|A",
        },
        "JUMP_STAR": {
            "task": "JUMP",
            "dots_str": ["+26680", "-26450", "-26912", "+26215", "+26680", "-26449"],
            "neg_degrees": [3, 1, 1, 1], "sem": "S0", "opt": "D",
            "target_str": "JUMP|+26680,-26450,-26912,+26215,+26680,-26449|3,1,1,1|S0|D",
        },
        "JUMP_CLEAN": {
            "task": "JUMP",
            "dots_str": ["+26680", "+26450", "+26912", "+26215", "+26680", "+26449"],
            "neg_degrees": [0, 0, 0, 0], "sem": "CLEAN", "opt": "E",
            "target_str": "JUMP|+26680,+26450,+26912,+26215,+26680,+26449|0,0,0,0|CLEAN|E",
        },
    }
    per_probe: dict[str, Any] = {}
    for pname, gt in canonical_probes.items():
        enc = build_option_i_target_and_weights(tokenizer, gt, eos_id)
        nt = int(enc["n_tokens_incl_eos"])
        per_probe[pname] = {
            "n_tokens_incl_eos": nt,
            "total_weight": round(enc["total_weight"], 6),
            "est_l4_b1_uncached_sec_per_page": round(nt * sec_per_gen_token_l4_b1, 2),
        }
    return {
        "sec_per_gen_token_l4_b1_ref": sec_per_gen_token_l4_b1,
        "recommended_max_new_tokens": dict(RECOMMENDED_MAX_NEW_TOKENS_BY_TASK),
        "probes": per_probe,
        "zero_cross_group_merges_all_five_tasks": True,
    }


# ---------------------------------------------------------------------------
# Physical Counterfactual Perturbation Builders (JUMP & SEL)
# ---------------------------------------------------------------------------

def build_jump_physical_counterfactuals(
    pg_clean: np.ndarray,
    starts: Sequence[int],
    *,
    orig_center: int,
    new_center: int,
) -> dict[str, np.ndarray]:
    """Generate physical JUMP interventions: CLEAN <-> single-slot h1 pi reversal & center move."""
    if len(starts) != 4 or orig_center not in range(4) or new_center not in range(4) or orig_center == new_center:
        raise ValueError(f"Invalid JUMP centers: orig={orig_center}, new={new_center}")
    pg_jump_orig = rotate_page_slot_c64(pg_clean, starts[orig_center], 2, half_only="h1")
    pg_jump_moved = rotate_page_slot_c64(pg_clean, starts[new_center], 2, half_only="h1")
    return {"CLEAN": pg_clean, "JUMP_ORIG": pg_jump_orig, "JUMP_MOVED": pg_jump_moved}


def build_sel_physical_perturbations(
    page: np.ndarray,
    starts: Sequence[int],
    *,
    selected_pair: tuple[int, int],
    unselected_pair: tuple[int, int],
) -> dict[str, np.ndarray]:
    """Perturb selected vs unselected disjoint pair on a 4-slot SEL page (pi rotation on second slot of pair)."""
    if len(starts) != 4 or set(selected_pair) & set(unselected_pair):
        raise ValueError(f"SEL pairs must be disjoint 4-slot partition: {selected_pair} vs {unselected_pair}")
    return {
        "ORIG": page,
        "PERTURB_SELECTED": rotate_page_slot_c64(page, starts[selected_pair[1]], 2, half_only="full"),
        "PERTURB_UNSELECTED": rotate_page_slot_c64(page, starts[unselected_pair[1]], 2, half_only="full"),
    }


# ---------------------------------------------------------------------------
# Gate Evaluators (Dot #73 P2 & Dot #74 Proposed 5-Task Dev Gate)
# ---------------------------------------------------------------------------

def evaluate_dot73_p2_gates(ev: Mapping[str, Any]) -> dict[str, Any]:
    ps, pp = ev["primary"]["SIGN"], ev["primary"]["PHASE"]
    cf = ev["counterfactuals"]
    g1 = {
        "sign_uv_ge_7": bool(ps["both_pages_ordered_uv_exact_count"] >= 7),
        "phase_uv_ge_7": bool(pp["both_pages_ordered_uv_exact_count"] >= 7),
        "sign_rev_ge_7": bool(ps["both_pages_rev_exact_count"] >= 7),
        "phase_rev_ge_7": bool(pp["both_pages_rev_exact_count"] >= 7),
        "sign_raw_ge_7": bool(ps["both_pages_raw_fields_int_count"] >= 7),
        "phase_raw_ge_7": bool(pp["both_pages_raw_fields_int_count"] >= 7),
        "sign_ev_swap_le_1": bool(ps["evidence_swap_rev_flip_roots"] <= 1),
        "phase_ev_swap_le_1": bool(pp["evidence_swap_rev_flip_roots"] <= 1),
        "sign_qrev_4_of_4": bool(cf["qrev"]["SIGN"]["passed_count"] == 4),
        "phase_qrev_4_of_4": bool(cf["qrev"]["PHASE"]["passed_count"] == 4),
        "sign_alias_perm_4_of_4": bool(cf["alias_perm"]["SIGN"]["passed_count"] == 4),
        "phase_alias_perm_4_of_4": bool(cf["alias_perm"]["PHASE"]["passed_count"] == 4),
        "sign_opt_swap_4_of_4": bool(cf["opt_swap"]["SIGN"]["passed_count"] == 4),
    }
    g1_pass = all(g1.values())
    g2 = {
        "gate1_passed": g1_pass,
        "sign_full_ge_6": bool(ps["strict_pair_full_grounded_count"] >= 6),
        "phase_full_ge_6": bool(pp["strict_pair_full_grounded_count"] >= 6),
        "bypass_zero": bool(ev["bypass_zero"]["passed"]),
        "power68_zero": bool(all(ev["power_68"][t]["strict_pair_final_ans_count"] == 0 for t in ("SIGN", "PHASE"))),
        "null68_zero": bool(all(ev["null_68"][t]["strict_pair_final_ans_count"] == 0 for t in ("SIGN", "PHASE"))),
        "wrong_root_orig_zero": bool(all(ev["negctrl_wrong_root"][t]["orig_truth_strict_pair_full_grounded_count"] == 0 for t in ("SIGN", "PHASE"))),
        "zero_skipped_or_unscored": bool(ev["eval_pages_scored"] == 100),
    }
    return {"dot73_gate1_passed": g1_pass, "dot73_gate2_passed": all(g2.values()), "gate1": g1, "gate2": g2}


def evaluate_dot74_five_task_dev_gate_single_seed(report: Mapping[str, Any]) -> dict[str, Any]:
    """Dot #74 Section 4 proposed 5-task dev gate (per-seed, >=16 roots/task, >=7/8 per intervention, zero-veto)."""
    checks: dict[str, bool] = {}
    for task in OPTION_I_FIVE_TASKS:
        t_rep = report["tasks"][task]
        checks[f"{task}_n_roots_ge_16"] = int(t_rep["n_roots"]) >= 16
        checks[f"{task}_key_fields_ge_14"] = all(int(v) >= 14 for v in t_rep["key_field_counts"].values()) and len(t_rep["key_field_counts"]) > 0
        checks[f"{task}_full_grounded_ge_12"] = int(t_rep["full_grounded_count"]) >= 12
        checks[f"{task}_ev_flips_le_2"] = int(t_rep["ev_swap_flips"]) <= 2
        for iv_name, iv_rec in t_rep["interventions"].items():
            checks[f"{task}_iv_{iv_name}_n_ge_8"] = int(iv_rec["n_roots"]) >= 8
            checks[f"{task}_iv_{iv_name}_ge_7"] = int(iv_rec["paired_passed"]) >= 7
            checks[f"{task}_iv_{iv_name}_single_page_reported"] = "single_page_passed" in iv_rec
    # Stratum coverage requirements (Dot #74 Section 4)
    cov = report["coverage"]
    checks["axis_covers_3_and_4_slot_and_3_sems"] = bool(cov["axis_3slot_and_4slot"] and cov["axis_all_3_sems"])
    checks["jump_covers_clean_and_all_4_centers"] = bool(cov["jump_clean_and_4_centers"])
    checks["sel_covers_both_subtypes_and_pair_perturbs"] = bool(cov["sel_both_subtypes_and_perturbs"])
    # Hard zero-tolerance vetoes
    ctrl = report["controls"]
    checks["bypass_zero"] = bool(ctrl["bypass_zero"])
    checks["power68_orig_zero"] = int(ctrl["power68_orig_hits"]) == 0
    checks["null68_orig_zero"] = int(ctrl["null68_orig_hits"]) == 0
    checks["negctrl_wr_orig_zero"] = int(ctrl["negctrl_wr_orig_hits"]) == 0
    checks["zero_missing_or_duplicate_pages"] = bool(ctrl["missing_pages"] == 0 and ctrl["duplicate_pages"] == 0)
    checks["legacy_gates_unmodified"] = bool(ctrl["legacy_gates_unmodified"])
    return {"passed": all(checks.values()), "checks": checks}


# ---------------------------------------------------------------------------
# Independent Raw-Text Receipt Re-Scorer (Dot #74 Section 1 Requirement)
# ---------------------------------------------------------------------------

def _gt_from_target_str(target_str: str, task: Literal["SIGN", "PHASE"], option_map: Any = None) -> dict[str, Any]:
    m = _RE_OPT_I_SIGN.match(target_str) if task == "SIGN" else _RE_OPT_I_PHASE.match(target_str)
    if not m:
        raise ValueError(f"Invalid target_str for {task}: {target_str!r}")
    u, v, rev_s, ru, rv = int(m.group(1)), int(m.group(2)), m.group(3), int(m.group(4)), int(m.group(5))
    r1_s, r2_s = m.group(6), m.group(7)
    sem_s = m.group(8)
    opt_s = m.group(9) if task == "SIGN" else None
    return {
        "task": task, "num_slots": 4, "u_slot": u, "v_slot": v, "rev_tag": rev_s, "row_key": [ru, rv],
        "raw_fields_int": [int(r1_s), int(r2_s)], "raw_fields_str": [r1_s, r2_s],
        "sem": sem_s, "opt": opt_s, "final_ans": opt_s if task == "SIGN" else sem_s,
        "option_map": tuple((str(k), str(v)) for k, v in option_map) if option_map else None,
        "target_str": target_str,
    }


def rescore_p2_receipt_from_raw_text(receipt: Mapping[str, Any]) -> dict[str, Any]:
    """Re-parse EVERY raw free-generated output in a P2.1 or P2-Confirm receipt from scratch (zero backfill)."""
    is_confirm = "part1" in receipt and "part2" in receipt
    if is_confirm:
        primary_recs = receipt["part1"]["eval_primary"]["primary_records"]
        ev_cf = receipt["part2"]["eval_interventions"]
        tasks = ("SIGN", "PHASE")
    else:
        primary_recs = receipt["eval"]["primary_records"]
        ev_cf = receipt["eval"]
        tasks = ("SIGN", "PHASE")

    seen_page_keys: set[str] = set()
    duplicate_pages = 0
    recomputed: dict[str, Any] = {"primary": {}, "counterfactuals": {"qrev": {}, "alias_perm": {}, "opt_swap": {}}}
    if is_confirm:
        recomputed["counterfactuals"]["joint_cf"] = {}

    for task in tasks:
        p_full = p_uv = p_rev = p_raw = p_sem = p_opt = p_ev_flips = 0
        pa_parsed_by_idx: list[dict[str, Any]] = []
        for idx, rec in enumerate(primary_recs[task]):
            for side, gt_key in (("a", "gt_target_a"), ("b", "gt_target_b")):
                pk = f"prim|{task}|{rec['root_id']}|{side}"
                if pk in seen_page_keys:
                    duplicate_pages += 1
                seen_page_keys.add(pk)
            gt_a = _gt_from_target_str(rec["gt_target_a"], task, rec.get("option_map"))
            gt_b = _gt_from_target_str(rec["gt_target_b"], task, rec.get("option_map"))
            pa = parse_option_i_output(rec["page_a"]["raw_gen_text"], task, gt_a)
            pb = parse_option_i_output(rec["page_b"]["raw_gen_text"], task, gt_b)
            pa_parsed_by_idx.append(pa)
            p_full += int(pa["full_grounded_exact"] and pb["full_grounded_exact"])
            p_uv += int(pa["ordered_uv_exact"] and pb["ordered_uv_exact"])
            p_rev += int(pa["rev_exact"] and pb["rev_exact"])
            p_raw += int(pa["raw_fields_exact_int"] and pb["raw_fields_exact_int"])
            p_sem += int(pa["sem_exact"] and pb["sem_exact"])
            p_opt += int(pa["opt_exact"] and pb["opt_exact"])
            p_ev_flips += int((pa["parsed_rev"] is None) or (pb["parsed_rev"] is None) or (pa["parsed_rev"] != pb["parsed_rev"]))

        recomputed["primary"][task] = {
            "n_roots": len(primary_recs[task]),
            "strict_pair_full_grounded_count": p_full,
            "both_pages_ordered_uv_exact_count": p_uv,
            "both_pages_rev_exact_count": p_rev,
            "both_pages_raw_fields_int_count": p_raw,
            "both_pages_sem_exact_count": p_sem,
            "both_pages_opt_exact_count": p_opt,
            "evidence_swap_rev_flip_roots": p_ev_flips,
        }

        rid_to_idx = {r["root_id"]: i for i, r in enumerate(primary_recs[task])}

        # QREV
        q_pair = q_single = 0
        for rec in ev_cf["qrev_records"][task]:
            pk = f"qrev|{task}|{rec['root_id']}"
            if pk in seen_page_keys:
                duplicate_pages += 1
            seen_page_keys.add(pk)
            p_idx = rid_to_idx[rec["root_id"]]
            pr = primary_recs[task][p_idx]
            orig_pa = pa_parsed_by_idx[p_idx]
            cf_gt = _gt_from_target_str(rec["cf_gt"], task, pr.get("option_map"))
            pq = parse_option_i_output(rec["cf_page"]["raw_gen_text"], task, cf_gt)
            q_single += int(pq["full_grounded_exact"])
            q_pair += int(
                orig_pa["full_grounded_exact"] and pq["full_grounded_exact"]
                and orig_pa["parsed_uv"] == [pr["u_slot"], pr["v_slot"]]
                and pq["parsed_uv"] == [pr["v_slot"], pr["u_slot"]]
                and orig_pa["parsed_rev"] != pq["parsed_rev"]
            )
        recomputed["counterfactuals"]["qrev"][task] = {
            "n_roots": len(ev_cf["qrev_records"][task]), "passed_count": q_pair, "single_page_passed_count": q_single
        }

        # ALIAS_PERM
        a_pair = a_single = 0
        for rec in ev_cf["alias_perm_records"][task]:
            pk = f"alias_perm|{task}|{rec['root_id']}"
            if pk in seen_page_keys:
                duplicate_pages += 1
            seen_page_keys.add(pk)
            p_idx = rid_to_idx[rec["root_id"]]
            pr = primary_recs[task][p_idx]
            orig_pa = pa_parsed_by_idx[p_idx]
            ap_gt = _gt_from_target_str(pr["gt_target_a"], task, pr.get("option_map"))
            pap = parse_option_i_output(rec["cf_page"]["raw_gen_text"], task, ap_gt)
            a_single += int(pap["full_grounded_exact"])
            a_pair += int(orig_pa["full_grounded_exact"] and pap["full_grounded_exact"] and orig_pa["first_line"] == pap["first_line"])
        recomputed["counterfactuals"]["alias_perm"][task] = {
            "n_roots": len(ev_cf["alias_perm_records"][task]), "passed_count": a_pair, "single_page_passed_count": a_single
        }

        # OPT_SWAP (SIGN only)
        if task == "SIGN":
            o_pair = o_single = 0
            for rec in ev_cf["opt_swap_records"]["SIGN"]:
                pk = f"opt_swap|SIGN|{rec['root_id']}"
                if pk in seen_page_keys:
                    duplicate_pages += 1
                seen_page_keys.add(pk)
                p_idx = rid_to_idx[rec["root_id"]]
                pr = primary_recs["SIGN"][p_idx]
                orig_pa = pa_parsed_by_idx[p_idx]
                orig_om = pr.get("option_map")
                sw_om = [[orig_om[0][0], orig_om[1][1]], [orig_om[1][0], orig_om[0][1]]] if orig_om else None
                os_gt = _gt_from_target_str(rec["cf_gt"], "SIGN", sw_om)
                pos = parse_option_i_output(rec["cf_page"]["raw_gen_text"], "SIGN", os_gt)
                o_single += int(pos["full_grounded_exact"])
                o_pair += int(
                    orig_pa["full_grounded_exact"] and pos["full_grounded_exact"]
                    and orig_pa["prefix_before_opt"] == pos["prefix_before_opt"]
                    and orig_pa["parsed_opt"] != pos["parsed_opt"]
                )
            recomputed["counterfactuals"]["opt_swap"]["SIGN"] = {
                "n_roots": len(ev_cf["opt_swap_records"]["SIGN"]), "passed_count": o_pair, "single_page_passed_count": o_single
            }

        # JOINT_CF (P2-Confirm only)
        if is_confirm:
            j_pair = j_single = 0
            for rec in ev_cf["joint_cf_records"][task]:
                pk = f"joint_cf|{task}|{rec['root_id']}"
                if pk in seen_page_keys:
                    duplicate_pages += 1
                seen_page_keys.add(pk)
                p_idx = rid_to_idx[rec["root_id"]]
                pr = primary_recs[task][p_idx]
                orig_pa = pa_parsed_by_idx[p_idx]
                orig_om = pr.get("option_map")
                sw_om = ([[orig_om[0][0], orig_om[1][1]], [orig_om[1][0], orig_om[0][1]]] if (task == "SIGN" and orig_om) else None)
                j_gt = _gt_from_target_str(rec["cf_gt"], task, sw_om)
                pj = parse_option_i_output(rec["cf_page"]["raw_gen_text"], task, j_gt)
                j_single += int(pj["full_grounded_exact"])
                j_pair += int(
                    orig_pa["full_grounded_exact"] and pj["full_grounded_exact"]
                    and pj["parsed_uv"] == [pr["v_slot"], pr["u_slot"]]
                    and orig_pa["parsed_rev"] != pj["parsed_rev"]
                    and (True if task == "PHASE" else (orig_pa["parsed_sem"] != pj["parsed_sem"] and orig_pa["parsed_opt"] == pj["parsed_opt"]))
                )
            recomputed["counterfactuals"]["joint_cf"][task] = {
                "n_roots": len(ev_cf["joint_cf_records"][task]), "passed_count": j_pair, "single_page_passed_count": j_single
            }

    # Verify strict equality against archived summary counts!
    if is_confirm:
        arch = receipt["summary"]["counts"]
        matches_archived = (
            recomputed["primary"]["SIGN"]["strict_pair_full_grounded_count"] == arch["sign_primary_16"]
            and recomputed["primary"]["PHASE"]["strict_pair_full_grounded_count"] == arch["phase_primary_16"]
            and recomputed["counterfactuals"]["qrev"]["SIGN"]["passed_count"] == arch["sign_qrev_16"]
            and recomputed["counterfactuals"]["qrev"]["PHASE"]["passed_count"] == arch["phase_qrev_16"]
            and recomputed["counterfactuals"]["alias_perm"]["SIGN"]["passed_count"] == arch["sign_alias_perm_16"]
            and recomputed["counterfactuals"]["alias_perm"]["PHASE"]["passed_count"] == arch["phase_alias_perm_16"]
            and recomputed["counterfactuals"]["opt_swap"]["SIGN"]["passed_count"] == arch["sign_opt_swap_16"]
            and recomputed["counterfactuals"]["joint_cf"]["SIGN"]["passed_count"] == arch["sign_joint_3way_16"]
            and recomputed["counterfactuals"]["joint_cf"]["PHASE"]["passed_count"] == arch["phase_joint_2way_16"]
            and duplicate_pages == 0
        )
    else:
        ev_for_gates = dict(receipt["eval"])
        ev_for_gates["primary"] = recomputed["primary"]
        ev_for_gates["counterfactuals"] = recomputed["counterfactuals"]
        g = evaluate_dot73_p2_gates(ev_for_gates)
        recomputed["gates"] = g
        matches_archived = (
            g["dot73_gate1_passed"] == receipt["gates"]["dot73_gate1_passed"]
            and g["dot73_gate2_passed"] == receipt["gates"]["dot73_gate2_passed"]
            and recomputed["primary"]["SIGN"]["strict_pair_full_grounded_count"] == receipt["gates"]["counts"]["sign_full"]
            and recomputed["primary"]["PHASE"]["strict_pair_full_grounded_count"] == receipt["gates"]["counts"]["phase_full"]
            and duplicate_pages == 0
        )

    return {
        "is_confirm_receipt": is_confirm,
        "unique_primary_and_cf_pages_rescored": len(seen_page_keys),
        "duplicate_pages": duplicate_pages,
        "recomputed": recomputed,
        "matches_archived_verdict_exact": bool(matches_archived),
    }
