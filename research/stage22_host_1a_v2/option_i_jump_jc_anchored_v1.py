"""Opt-in Dot #75 `J-C-anchored v1` JUMP Option (i) Trace Module.

Additive, non-destructive extension alongside `option_i_trace_s22a_v2.py` on isolated
candidate branch `research/stage22-option-i-p2-candidate`.
  - Default OFF (`JUMP_JC_ANCHORED_V1_DEFAULT_ENABLED = False`).
  - Preserves historical `dot5_v1` JUMP trace in `option_i_trace_s22a_v2.py` untouched.
  - Preserves ALL legacy single-token paths, O1/O2 oracles, and `HOLD_*` locks untouched.

Exact frozen ASCII no-space grammar (Dot #75 Q1):
  JUMP|(S0,S1):A,s0,s1,e|(S0,S2):A,s0,s1,e|(S0,S3):A,s0,s1,e|(S1,S2):A,s0,s1,e|(S1,S3):A,s0,s1,e|(S2,S3):A,s0,s1,e|d0,d1,d2,d3|SEM|OPT

where for each canonical pair `(Si,Sj)` in exact order `(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)`:
  - `A in {'R', 'I'}` is chosen as `'R'` iff `|re0| >= |im0|` else `'I'` (exact tie -> `'R'`),
  - `s0 = '+' if h0_A > 0 else '-'`, `s1 = '+' if h1_A > 0 else '-'`,
  - `e = '+' if s0 == s1 else '-'` (must equal `sgn(re0*re1 + im0*im1)` verified against true O2 dot!),
  - `d0,d1,d2,d3 in 0..3` are negative-edge degrees of `S0..S3` (only `0,0,0,0` or star permutation of `1,1,1,3`),
  - `SEM in {'CLEAN', 'S0', 'S1', 'S2', 'S3'}`,
  - `OPT in {'A', 'B', 'C', 'D', 'E'}` via current `alias_to_slot` and `option_map`.
"""
from __future__ import annotations

import math
import re
from typing import Any, Mapping, Sequence

import numpy as np

from research.stage20_rcg_rnd.data_s20 import (
    extract_s20_operator_state,
    oracle_o1_raw_solve,
    oracle_o2_state_solve,
    render_s20_struct_table,
)
from research.stage22_host_1a_v2.data_s22a_v2 import rotate_page_slot_c64
from research.stage22_host_1a_v2.option_i_trace_s22a_v2 import (
    EXPECTED_TOTAL_WEIGHT_JUMP,
    PAIR_INDICES,
    W_EOS,
    W_JUMP_DEGS_GROUP,
    W_JUMP_HEADER,
    W_JUMP_OPT,
    W_JUMP_SEM,
    W_SIGN_OPT_SEP,
    format_bindings_line,
    format_options_line,
    parse_base352_pair_table,
)

JUMP_JC_ANCHORED_V1_SPEC_ID: str = "EMFF-STAGE22-DOT75-JUMP-JC-ANCHORED-V1"
JUMP_JC_ANCHORED_V1_VERSION: str = "jc_anchored_v1"
JUMP_JC_ANCHORED_V1_DEFAULT_ENABLED: bool = False

# Exact per-row weight: 6 rows * 0.10 = 0.60 (identical total JUMP weight 2.120833333333333).
W_JUMP_JC_ROW_EACH: float = 0.10
EXPECTED_TOTAL_WEIGHT_JUMP_JC_V1: float = (
    W_JUMP_HEADER
    + 6.0 * W_JUMP_JC_ROW_EACH
    + W_JUMP_DEGS_GROUP
    + W_JUMP_SEM
    + W_SIGN_OPT_SEP
    + W_JUMP_OPT
    + W_EOS
)
assert abs(EXPECTED_TOTAL_WEIGHT_JUMP_JC_V1 - EXPECTED_TOTAL_WEIGHT_JUMP) < 1e-12

# Real Qwen3.5-4B exhaustive BPE max length is 82 tokens (incl EOS); lock generous ceiling 96.
RECOMMENDED_MAX_NEW_TOKENS_JUMP_JC_V1: int = 96

# Pre-registered explicit non-answer string (never inferred from malformed/empty outputs).
EXPLICIT_INVALID_TOKEN: str = "INVALID"

# Strict ASCII fullmatch pattern: fixed literal pair anchors in canonical order, ZERO whitespace.
_ROW_PATTERNS: tuple[str, ...] = tuple(
    rf"\|\(S{i},S{j}\):([RI]),([+-]),([+-]),([+-])" for (i, j) in PAIR_INDICES
)
_JUMP_JC_V1_FULL_RE = re.compile(
    r"JUMP"
    + "".join(_ROW_PATTERNS)
    + r"\|([0-3]),([0-3]),([0-3]),([0-3])\|(CLEAN|S[0-3])\|([A-E])"
)


class JumpContractError(ValueError):
    """Fail-closed contract violation for `J-C-anchored v1` ground-truth extraction."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = str(code)


def _mul_signs(s0: str, s1: str) -> str:
    return "+" if s0 == s1 else "-"


def extract_jump_jc_anchored_ground_truth(
    table_text: str,
    alias_to_slot: Mapping[str, int],
    option_map: Sequence[tuple[str, str]],
    *,
    num_slots: int = 4,
) -> dict[str, Any]:
    """Compute exact `J-C-anchored v1` ground truth strictly from the rendered physical table.

    NEVER replaces or overrides the original O2 dot oracle: computes true `dot = r0*r1 + m0*m1`
    on every canonical edge and fail-closes whenever the row is invalid, `dot == 0`, either
    selected dominant-axis component is zero, dominant-axis sign disagrees with true `dot` sign,
    or negative-edge degrees do not form `{0,0,0,0}` or a unique star `{1,1,1,3}`.
    """
    if int(num_slots) != 4 or len(alias_to_slot) != 4:
        raise JumpContractError("invalid_num_slots", f"JUMP requires 4 slots, got num_slots={num_slots}, bindings={dict(alias_to_slot)}")
    if set(int(s) for s in alias_to_slot.values()) != {0, 1, 2, 3}:
        raise JumpContractError("invalid_bindings", f"Bindings must map bijection onto 0..3: {dict(alias_to_slot)}")
    if option_map is None or len(option_map) != 5:
        raise JumpContractError("invalid_option_map", f"JUMP requires 5-entry option_map, got {option_map!r}")

    rows = parse_base352_pair_table(table_text)
    s2a = {int(s): str(a) for a, s in alias_to_slot.items()}
    val_to_ltr = {str(v): str(k) for k, v in option_map}
    expected_vals = {"CLEAN", s2a[0], s2a[1], s2a[2], s2a[3]}
    if set(val_to_ltr.keys()) != expected_vals or set(val_to_ltr.values()) != {"A", "B", "C", "D", "E"}:
        raise JumpContractError("invalid_option_map", f"JUMP option_map domain mismatch: {option_map!r}")

    row_specs: list[dict[str, Any]] = []
    dots_int: list[int] = []
    deg = [0, 0, 0, 0]
    all_theorem_sufficient = True

    for (i, j) in PAIR_INDICES:
        if (i, j) not in rows:
            raise JumpContractError("missing_row", f"JUMP missing canonical row ({i},{j})")
        valid, r0, m0, r1, m1 = rows[(i, j)]
        if int(valid) != 1:
            raise JumpContractError("invalid_row", f"JUMP row (S{i},S{j}) has valid={valid}")
        r0, m0, r1, m1 = int(r0), int(m0), int(r1), int(m1)
        dot = r0 * r1 + m0 * m1
        if dot == 0:
            raise JumpContractError("zero_dot", f"JUMP row (S{i},S{j}) has exact zero dot (r0={r0},m0={m0},r1={r1},m1={m1})")

        axis = "R" if abs(r0) >= abs(m0) else "I"
        x_a, y_a = (r0, r1) if axis == "R" else (m0, m1)
        if x_a == 0 or y_a == 0:
            raise JumpContractError(
                "zero_dom_component",
                f"JUMP row (S{i},S{j}) axis={axis} has zero dominant component (x_a={x_a}, y_a={y_a}, dot={dot})",
            )
        s0 = "+" if x_a > 0 else "-"
        s1 = "+" if y_a > 0 else "-"
        dom_edge = _mul_signs(s0, s1)
        dot_edge = "+" if dot > 0 else "-"
        if dom_edge != dot_edge:
            raise JumpContractError(
                "dom_dot_sign_mismatch",
                f"JUMP row (S{i},S{j}) dominant axis {axis} ({x_a},{y_a} -> {dom_edge}) disagrees with true dot={dot} ({dot_edge})",
            )

        s_num = 1 if dot > 0 else -1
        linf_err = max(abs(r1 - s_num * r0), abs(m1 - s_num * m0))
        l2_err = math.hypot(r1 - s_num * r0, m1 - s_num * m0)
        l2_x = math.hypot(r0, m0)
        cond_holds = bool(linf_err < abs(x_a) and l2_err < l2_x)
        if not cond_holds:
            all_theorem_sufficient = False

        dots_int.append(dot)
        if dot < 0:
            deg[i] += 1
            deg[j] += 1

        anchor = f"(S{i},S{j})"
        row_specs.append({
            "pair": [i, j],
            "anchor": anchor,
            "axis": axis,
            "h0_sign": s0,
            "h1_sign": s1,
            "edge_sign": dom_edge,
            "dom_h0_int": x_a,
            "dom_h1_int": y_a,
            "raw_quad": [r0, m0, r1, m1],
            "dot_int": dot,
            "row_str": f"{anchor}:{axis},{s0},{s1},{dom_edge}",
            "theorem_sufficient_holds": cond_holds,
        })

    if sum(deg) == 0:
        sem = "CLEAN"
        opt_val = "CLEAN"
    else:
        centers = [idx for idx, d in enumerate(deg) if d == 3]
        if len(centers) != 1 or sorted(deg) != [1, 1, 1, 3]:
            raise JumpContractError("non_star_degrees", f"JUMP non-star negative-edge degrees: {deg}")
        c = centers[0]
        sem = f"S{c}"
        opt_val = s2a[c]

    opt_ltr = val_to_ltr[opt_val]
    rows_joined = "|".join(r["row_str"] for r in row_specs)
    degs_csv = ",".join(str(d) for d in deg)
    target_str = f"JUMP|{rows_joined}|{degs_csv}|{sem}|{opt_ltr}"

    return {
        "task": "JUMP",
        "jump_trace_version": JUMP_JC_ANCHORED_V1_VERSION,
        "num_slots": 4,
        "alias_to_slot": dict(alias_to_slot),
        "option_map": tuple((str(k), str(v)) for k, v in option_map),
        "rows": row_specs,
        "dots_int": dots_int,
        "axes": [r["axis"] for r in row_specs],
        "h0_signs": [r["h0_sign"] for r in row_specs],
        "h1_signs": [r["h1_sign"] for r in row_specs],
        "edge_signs": [r["edge_sign"] for r in row_specs],
        "neg_degrees": deg,
        "sem": sem,
        "opt_semantic_val": opt_val,
        "opt": opt_ltr,
        "final_ans": opt_ltr,
        "target_str": target_str,
        "all_theorem_sufficient_holds": all_theorem_sufficient,
    }


def verify_jump_jc_anchored_against_dual_oracles(
    page: np.ndarray,
    starts: Sequence[int],
    alias_to_slot: Mapping[str, int],
    option_map: Sequence[tuple[str, str]],
) -> dict[str, Any]:
    """Verify O1 raw IQ oracle == O2 quantized state oracle == `J-C-anchored v1` ground truth."""
    st = extract_s20_operator_state(page, mode="full")
    tbl = render_s20_struct_table(st)
    if len(starts) != 4:
        raise JumpContractError("invalid_num_slots", f"JUMP requires 4 slot starts, got {len(starts)}")
    s2a = {int(s): str(a) for a, s in alias_to_slot.items()}
    aliases_by_slot = [s2a[s] for s in range(4)]
    om_seq = tuple((str(k), str(v)) for k, v in option_map)
    o1_ans, o1_meta = oracle_o1_raw_solve(
        page, starts, task_type="JUMP", expr_spec={}, option_map=om_seq, aliases_by_slot=aliases_by_slot
    )
    o2_ans, o2_meta = oracle_o2_state_solve(
        st, task_type="JUMP", expr_spec={}, option_map=om_seq, aliases_by_slot=aliases_by_slot
    )
    if o1_ans != o2_ans:
        raise JumpContractError("o1_o2_divergence", f"O1={o1_ans} ({o1_meta}) != O2={o2_ans} ({o2_meta})")
    gt = extract_jump_jc_anchored_ground_truth(tbl, alias_to_slot, om_seq, num_slots=4)
    if gt["final_ans"] != o1_ans or gt["final_ans"] != o2_ans:
        raise JumpContractError("o1_o2_divergence", f"J-C-anchored final_ans={gt['final_ans']!r} != O1/O2={o1_ans!r}")
    return {"table_text": tbl, "gt": gt, "o1_ans": o1_ans, "o2_ans": o2_ans, "dual_oracle_exact": True}


def make_jump_jc_anchored_suffix(
    alias_to_slot: Mapping[str, int],
    option_map: Sequence[tuple[str, str]],
) -> str:
    """Render prompt suffix for Dot #75 `J-C-anchored v1` JUMP trace."""
    b_line = format_bindings_line(alias_to_slot)
    o_line = format_options_line(option_map)
    return (
        f"\n</iq_signal>\n{b_line}\nTask: JUMP\n{o_line}\n"
        "Output one line only (no spaces): "
        "JUMP|(S0,S1):A,s0,s1,e|(S0,S2):A,s0,s1,e|(S0,S3):A,s0,s1,e|(S1,S2):A,s0,s1,e|(S1,S3):A,s0,s1,e|(S2,S3):A,s0,s1,e|d0,d1,d2,d3|SEM|OPT\n"
        "For each canonical pair (Si,Sj) in fixed order 01,02,03,12,13,23: "
        "A is R if |re_h0|>=|im_h0| else I, s0 and s1 are the signs (+ or -) of h0 and h1 on axis A, "
        "e is s0*s1 (+ or -), d0..d3 are negative-edge degrees (0..3) of S0..S3, "
        "SEM is CLEAN or the unique star center S0..S3, and OPT is the matching option letter A..E via current bindings.\nReply:"
    )


def _strip_deployed_eos_only(
    gen_text: str,
    *,
    eos_tokens: Sequence[str] = ("<|im_end|>", "<|endoftext|>"),
    allow_trailing_newline: bool = True,
) -> str:
    """Strip ONLY explicit deployed EOS tokens (and optional single trailing '\\n'); NEVER strip spaces."""
    txt = str(gen_text)
    for tok in eos_tokens:
        if txt.endswith(tok):
            txt = txt[: -len(tok)]
    if allow_trailing_newline and txt.endswith("\n") and "\n" not in txt[:-1]:
        txt = txt[:-1]
    return txt


def parse_jump_jc_anchored_output(
    gen_text: str,
    gt: Mapping[str, Any],
    *,
    eos_tokens: Sequence[str] = ("<|im_end|>", "<|endoftext|>"),
    allow_trailing_newline: bool = True,
) -> dict[str, Any]:
    """Strict zero-backfill parser & independent table-grounded scorer for `J-C-anchored v1`.

    Enforces Dot #75 Q1 rules:
      - Exact ASCII no-space `re.fullmatch` in fixed order 01,02,03,12,13,23.
      - Explicitly distinguishes pre-registered `"INVALID"` from malformed/empty outputs.
      - Sets `ordered_uv_exact = None` and `rev_exact = None` (`N/A`, never fake `True`).
      - Scores anchors, axes, h0 signs, h1 signs, edges, degrees, SEM, OPT, and internal
        self-consistency strictly independently from `gt` (recomputed from the table).
    """
    cleaned = _strip_deployed_eos_only(
        gen_text, eos_tokens=eos_tokens, allow_trailing_newline=allow_trailing_newline
    )
    first_line = cleaned.split("\n", 1)[0]

    def _reject(reason: str, *, explicit_invalid: bool = False) -> dict[str, Any]:
        return {
            "parsed_ok": False,
            "explicit_invalid": bool(explicit_invalid),
            "malformed_or_abstain": True,
            "reject_reason": reason,
            "first_line": first_line,
            "ordered_uv_exact": None,
            "rev_exact": None,
            "row_match_canonical": False,
            "raw_fields_exact_int": False,
            "raw_fields_exact_str": False,
            "jump_anchors_exact": False,
            "jump_axes_exact": False,
            "jump_h0_signs_exact": False,
            "jump_h1_signs_exact": False,
            "jump_both_signs_exact": False,
            "jump_edges_exact": False,
            "jump_edges_self_consistent": False,
            "degrees_exact": False,
            "degrees_self_consistent": False,
            "star_topology_valid": False,
            "sem_exact": False,
            "sem_self_consistent": False,
            "opt_exact": False,
            "opt_self_consistent": False,
            "final_ans_exact": False,
            "trace_self_consistent": False,
            "contradictory_fields": False,
            "full_grounded_exact": False,
            "self_consistent_but_wrong": False,
            "final_ans_right_but_trace_wrong": False,
            "parsed_rows": None,
            "parsed_degrees": None,
            "parsed_sem": None,
            "parsed_opt": None,
            "per_row_audit": None,
            "prefix_before_opt": None,
        }

    if cleaned == EXPLICIT_INVALID_TOKEN:
        return _reject("explicit_invalid", explicit_invalid=True)
    if not cleaned:
        return _reject("empty_output")
    if "\n" in cleaned or "\r" in cleaned:
        return _reject("multiline_output")
    if any(ch.isspace() for ch in cleaned):
        return _reject("whitespace_forbidden")

    m = _JUMP_JC_V1_FULL_RE.fullmatch(cleaned)
    if not m:
        return _reject("regex_mismatch")

    groups = m.groups()
    # 6 rows * 4 capture groups = 24 groups (0..23), then 4 degs (24..27), sem (28), opt (29)
    parsed_rows: list[dict[str, str]] = []
    for idx, (i, j) in enumerate(PAIR_INDICES):
        base = idx * 4
        ax, s0, s1, ed = groups[base], groups[base + 1], groups[base + 2], groups[base + 3]
        parsed_rows.append({
            "anchor": f"(S{i},S{j})",
            "axis": ax,
            "h0_sign": s0,
            "h1_sign": s1,
            "edge_sign": ed,
        })
    p_degs = [int(groups[24]), int(groups[25]), int(groups[26]), int(groups[27])]
    p_sem = str(groups[28])
    p_opt = str(groups[29])

    # Internal self-consistency audit (strictly from parsed model outputs + current bindings/options)
    edges_sc = True
    exp_degs = [0, 0, 0, 0]
    for idx, (i, j) in enumerate(PAIR_INDICES):
        pr = parsed_rows[idx]
        if _mul_signs(pr["h0_sign"], pr["h1_sign"]) != pr["edge_sign"]:
            edges_sc = False
        if pr["edge_sign"] == "-":
            exp_degs[i] += 1
            exp_degs[j] += 1

    degs_sc = bool(p_degs == exp_degs)
    if sum(p_degs) == 0:
        star_valid = True
        exp_sem = "CLEAN"
    elif sorted(p_degs) == [1, 1, 1, 3]:
        star_valid = True
        exp_sem = f"S{p_degs.index(3)}"
    else:
        star_valid = False
        exp_sem = None

    sem_sc = bool(star_valid and exp_sem == p_sem)

    s2a = {int(s): str(a) for a, s in gt["alias_to_slot"].items()}
    val_to_ltr = {str(v): str(k) for k, v in gt["option_map"]}
    if p_sem == "CLEAN":
        exp_opt_from_sem = val_to_ltr.get("CLEAN")
    else:
        c_idx = int(p_sem[1])
        exp_opt_from_sem = val_to_ltr.get(s2a[c_idx])
    opt_sc = bool(exp_opt_from_sem is not None and exp_opt_from_sem == p_opt)

    consistent = bool(edges_sc and degs_sc and star_valid and sem_sc and opt_sc)

    # Independent table-grounded exactness comparison against GT
    gt_rows = list(gt["rows"])
    per_row_audit: list[dict[str, bool]] = []
    for pr, gr in zip(parsed_rows, gt_rows):
        per_row_audit.append({
            "anchor_exact": pr["anchor"] == gr["anchor"],
            "axis_exact": pr["axis"] == gr["axis"],
            "h0_sign_exact": pr["h0_sign"] == gr["h0_sign"],
            "h1_sign_exact": pr["h1_sign"] == gr["h1_sign"],
            "both_signs_exact": (pr["h0_sign"] == gr["h0_sign"] and pr["h1_sign"] == gr["h1_sign"]),
            "edge_exact": pr["edge_sign"] == gr["edge_sign"],
            "edge_self_consistent": (_mul_signs(pr["h0_sign"], pr["h1_sign"]) == pr["edge_sign"]),
        })

    anchors_ok = all(r["anchor_exact"] for r in per_row_audit)
    axes_ok = all(r["axis_exact"] for r in per_row_audit)
    h0_ok = all(r["h0_sign_exact"] for r in per_row_audit)
    h1_ok = all(r["h1_sign_exact"] for r in per_row_audit)
    both_signs_ok = bool(h0_ok and h1_ok)
    edges_ok = all(r["edge_exact"] for r in per_row_audit)
    degs_ok = bool(p_degs == list(gt["neg_degrees"]))
    sem_ok = bool(p_sem == str(gt["sem"]))
    opt_ok = bool(p_opt == str(gt["opt"]))
    full_ok = bool(
        consistent and anchors_ok and axes_ok and both_signs_ok and edges_ok and degs_ok and sem_ok and opt_ok
    )

    prefix_before_opt = cleaned.rsplit("|", 1)[0]
    return {
        "parsed_ok": True,
        "explicit_invalid": False,
        "malformed_or_abstain": False,
        "reject_reason": None,
        "first_line": cleaned,
        "ordered_uv_exact": None,
        "rev_exact": None,
        "row_match_canonical": bool(anchors_ok),
        "raw_fields_exact_int": bool(axes_ok and both_signs_ok and edges_ok),
        "raw_fields_exact_str": bool(anchors_ok and axes_ok and both_signs_ok and edges_ok),
        "jump_anchors_exact": bool(anchors_ok),
        "jump_axes_exact": bool(axes_ok),
        "jump_h0_signs_exact": bool(h0_ok),
        "jump_h1_signs_exact": bool(h1_ok),
        "jump_both_signs_exact": bool(both_signs_ok),
        "jump_edges_exact": bool(edges_ok),
        "jump_edges_self_consistent": bool(edges_sc),
        "degrees_exact": bool(degs_ok),
        "degrees_self_consistent": bool(degs_sc),
        "star_topology_valid": bool(star_valid),
        "sem_exact": bool(sem_ok),
        "sem_self_consistent": bool(sem_sc),
        "opt_exact": bool(opt_ok),
        "opt_self_consistent": bool(opt_sc),
        "final_ans_exact": bool(opt_ok),
        "trace_self_consistent": bool(consistent),
        "contradictory_fields": bool(not consistent),
        "full_grounded_exact": bool(full_ok),
        "self_consistent_but_wrong": bool(consistent and not full_ok),
        "final_ans_right_but_trace_wrong": bool(opt_ok and not full_ok),
        "parsed_rows": parsed_rows,
        "parsed_degrees": p_degs,
        "parsed_sem": p_sem,
        "parsed_opt": p_opt,
        "per_row_audit": per_row_audit,
        "prefix_before_opt": prefix_before_opt,
    }


def build_jump_jc_anchored_target_and_weights(
    tokenizer: Any,
    gt: Mapping[str, Any],
    eos_id: int,
) -> dict[str, Any]:
    """Exact Dot #75 BPE group alignment and total-mass-preserving weights (`2.120833333333333`).

    Segments:
      - `header`: `"JUMP"` -> `0.05`
      - `row_0`..`row_5`: `"|(Si,Sj):A,s0,s1,e"` -> `0.10` each (`0.60` total)
      - `degs`: `"|d0,d1,d2,d3|"` -> `0.40`
      - `sem`: `"CLEAN"` or `"S0"`..`"S3"` -> `0.55`
      - `opt`: `"|X"` -> `0.25/12` (sep) + `0.45` (letter)
      - `eos`: `[eos_id]` -> `0.05`
    """
    if str(gt.get("jump_trace_version")) != JUMP_JC_ANCHORED_V1_VERSION:
        raise ValueError(f"Expected gt with jump_trace_version={JUMP_JC_ANCHORED_V1_VERSION!r}")
    target_str = str(gt["target_str"])
    is_mock_tok = not callable(tokenizer)

    degs_csv = ",".join(str(d) for d in gt["neg_degrees"])
    segs: list[tuple[str, str]] = [("header", "JUMP")]
    for idx, r in enumerate(gt["rows"]):
        segs.append((f"row_{idx}", f"|{r['row_str']}"))
    segs.append(("degs", f"|{degs_csv}|"))
    segs.append(("sem", str(gt["sem"])))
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
            matched = [gn for gn, s0, s1 in spans if a >= s0 and b <= s1]
            if len(matched) != 1:
                raise RuntimeError(
                    f"Cross-group BPE token idx={ti} span=({a},{b}) text={target_str[a:b]!r} in {target_str!r}"
                )
            groups[matched[0]].append(ti)
    else:
        t_ids = []
        for gn, gtxt in segs:
            g_ids = [int(x) for x in tokenizer.encode(gtxt, add_special_tokens=False)]
            s0 = len(t_ids)
            t_ids.extend(g_ids)
            groups[gn].extend(range(s0, len(t_ids)))

    full_target_ids = list(t_ids) + [int(eos_id)]
    groups["eos"] = [len(full_target_ids) - 1]

    for gn, idxs in groups.items():
        if len(idxs) == 0:
            raise RuntimeError(f"Empty BPE token group {gn!r} in {target_str!r}")

    weights = [0.0] * len(full_target_ids)
    for ti in groups["header"]:
        weights[ti] = W_JUMP_HEADER / float(len(groups["header"]))
    for idx in range(6):
        gn = f"row_{idx}"
        for ti in groups[gn]:
            weights[ti] = W_JUMP_JC_ROW_EACH / float(len(groups[gn]))
    for ti in groups["degs"]:
        weights[ti] = W_JUMP_DEGS_GROUP / float(len(groups["degs"]))
    for ti in groups["sem"]:
        weights[ti] = W_JUMP_SEM / float(len(groups["sem"]))
    opt_key_idx = groups["opt"][-1]
    opt_sep_cnt = len(groups["opt"]) - 1
    if opt_sep_cnt < 1:
        raise RuntimeError(f"Expected opt separator token before letter in {target_str!r}")
    for ti in groups["opt"]:
        weights[ti] = W_JUMP_OPT if ti == opt_key_idx else (W_SIGN_OPT_SEP / float(opt_sep_cnt))
    weights[groups["eos"][0]] = W_EOS

    total_w = float(sum(weights))
    if abs(total_w - EXPECTED_TOTAL_WEIGHT_JUMP_JC_V1) > 1e-9:
        raise AssertionError(
            f"Weight drift: sum={total_w:.12f} != expected={EXPECTED_TOTAL_WEIGHT_JUMP_JC_V1:.12f}"
        )

    # Also build convenience union group 'rows_all' for group-level training CE telemetry
    rows_all = [ti for idx in range(6) for ti in groups[f"row_{idx}"]]
    groups_with_union = dict(groups)
    groups_with_union["rows_all"] = rows_all

    return {
        "target_str": target_str,
        "target_ids": full_target_ids,
        "weights": weights,
        "groups": groups_with_union,
        "n_tokens_incl_eos": len(full_target_ids),
        "total_weight": total_w,
        "zero_cross_group_merges": True,
    }


def build_jump_same_label_slot_rotation_cf(
    page: np.ndarray,
    starts: Sequence[int],
    alias_to_slot: Mapping[str, int],
    option_map: Sequence[tuple[str, str]],
    *,
    rotate_slot: int,
    quarter_turns: int = 1,
) -> dict[str, Any]:
    """Physics-native same-label evidence perturbation for `J-C-anchored v1` (Dot #75 Q1/Q3).

    Rotates BOTH halves of `rotate_slot` by `(+i)^quarter_turns` (default +90 deg).
    Because both halves of slot `s` rotate together:
      - `G(s, j) = conj(S_s) * S_j` multiplies by `(-i)^q` in BOTH h0 and h1,
      - `G(i, s) = conj(S_i) * S_s` multiplies by `(+i)^q` in BOTH h0 and h1,
      - All 6 inner products `D_ij = Re(conj(h0) * h1)` remain invariant -> identical edge signs,
        identical negative-edge degrees, identical SEM, and identical OPT (same label!),
      - Meanwhile all 3 rows touching `rotate_slot` flip axis `R <-> I` (for odd `quarter_turns`)
        and change `(axis, h0_sign, h1_sign)` evidence fields, while the 3 non-incident rows stay identical.
    """
    rs = int(rotate_slot)
    if rs not in (0, 1, 2, 3) or len(starts) != 4:
        raise ValueError(f"rotate_slot must be 0..3 with 4 starts, got {rs}, {starts}")
    q = int(quarter_turns) % 4
    if q == 0:
        raise ValueError("quarter_turns mod 4 must be nonzero for a non-trivial evidence perturbation")

    orig_v = verify_jump_jc_anchored_against_dual_oracles(page, starts, alias_to_slot, option_map)

    rot_page = rotate_page_slot_c64(page, int(starts[rs]), q, half_only="full")

    rot_v = verify_jump_jc_anchored_against_dual_oracles(rot_page, starts, alias_to_slot, option_map)
    gt_o = orig_v["gt"]
    gt_r = rot_v["gt"]

    if (
        gt_r["edge_signs"] != gt_o["edge_signs"]
        or gt_r["neg_degrees"] != gt_o["neg_degrees"]
        or gt_r["sem"] != gt_o["sem"]
        or gt_r["opt"] != gt_o["opt"]
    ):
        raise JumpContractError(
            "same_label_cf_label_drift",
            f"Whole-slot rotation changed label/edges: orig={gt_o['sem']}/{gt_o['opt']} vs rot={gt_r['sem']}/{gt_r['opt']}",
        )

    changed_rows: list[int] = []
    unchanged_rows: list[int] = []
    for idx, (i, j) in enumerate(PAIR_INDICES):
        o_ev = (gt_o["rows"][idx]["axis"], gt_o["rows"][idx]["h0_sign"], gt_o["rows"][idx]["h1_sign"])
        r_ev = (gt_r["rows"][idx]["axis"], gt_r["rows"][idx]["h0_sign"], gt_r["rows"][idx]["h1_sign"])
        touches = (i == rs or j == rs)
        if touches:
            if o_ev == r_ev:
                raise JumpContractError(
                    "same_label_cf_no_evidence_change",
                    f"Incident row ({i},{j}) did not change evidence under rotation q={q}: {o_ev}",
                )
            changed_rows.append(idx)
        else:
            if o_ev != r_ev:
                raise JumpContractError(
                    "same_label_cf_non_incident_drift",
                    f"Non-incident row ({i},{j}) changed under slot {rs} rotation: {o_ev} -> {r_ev}",
                )
            unchanged_rows.append(idx)

    return {
        "rotate_slot": rs,
        "quarter_turns": q,
        "orig_table": orig_v["table_text"],
        "orig_gt": gt_o,
        "rot_page": rot_page,
        "rot_table": rot_v["table_text"],
        "rot_gt": gt_r,
        "changed_row_indices": changed_rows,
        "unchanged_row_indices": unchanged_rows,
        "same_label_verified": True,
        "evidence_changed_verified": bool(len(changed_rows) == 3 and len(unchanged_rows) == 3),
    }


def evaluate_p3_1_single_seed_gate(
    *,
    primary_summary_by_task: Mapping[str, Mapping[str, Any]],
    intervention_summary: Mapping[str, Mapping[str, Any]],
    bypass_all_zero: bool,
    continuity_spot_exact: bool,
    verified_released: bool,
    n_eval_pages_scored: int,
    expected_eval_pages: int = 204,
) -> dict[str, Any]:
    """Dot #75 Q3 exact single-seed development screening gate (`P3.1-JUMP-Fix`, 204 eval pages)."""
    checks: dict[str, bool] = {}

    checks["eval_pages_complete"] = (int(n_eval_pages_scored) == int(expected_eval_pages))
    checks["bypass_all_zero"] = bool(bypass_all_zero)
    checks["continuity_spot_exact"] = bool(continuity_spot_exact)
    checks["verified_released"] = bool(verified_released)

    for tk in ("SIGN", "AXIS", "JUMP", "PHASE", "SEL"):
        s = primary_summary_by_task[tk]
        checks[f"{tk}_primary_full_ge_7_of_8"] = int(s["full_grounded"]) >= 7
        checks[f"{tk}_primary_ans_ge_7_of_8"] = int(s["final_ans"]) >= 7
        checks[f"{tk}_ev_flips_le_1_of_8"] = int(s["ev_flips"]) <= 1
        checks[f"{tk}_power68_zero"] = int(s["power68_ans"]) == 0
        checks[f"{tk}_null68_zero"] = int(s["null68_ans"]) == 0
        checks[f"{tk}_wr_orig_full_zero"] = int(s["wr_orig_full"]) == 0

    js = primary_summary_by_task["JUMP"]
    checks["JUMP_anchors_ge_7_of_8"] = int(js["jump_anchors"]) >= 7
    checks["JUMP_axes_ge_7_of_8"] = int(js["jump_axes"]) >= 7
    checks["JUMP_both_signs_ge_7_of_8"] = int(js["jump_both_signs"]) >= 7
    checks["JUMP_edges_ge_7_of_8"] = int(js["jump_edges"]) >= 7
    checks["JUMP_degrees_ge_7_of_8"] = int(js["jump_degrees"]) >= 7
    checks["JUMP_clean_ans_ge_6_of_8"] = int(js["jump_clean_page_ans"]) >= 6
    checks["JUMP_star_ans_ge_6_of_8"] = int(js["jump_star_page_ans"]) >= 6

    req_iv = {
        "PHASE_JOINT": 2,
        "SIGN_JOINT": 2,
        "AXIS_QREV": 3,
        "AXIS_ALIAS_PERM": 3,
        "AXIS_OPT_MOVE": 3,
        "AXIS_OPT_KEEP": 3,
        "AXIS_JOINT_3WAY": 3,
        "SEL_PAIR_SWITCH_DIST": 3,
        "SEL_PAIR_SWITCH_SAME": 3,
        "SEL_JOINT_SWITCH_ALIAS": 3,
        "SEL_PERTURB_SELECTED": 3,
        "SEL_PERTURB_UNSELECTED": 3,
        "JUMP_ALIAS_PERM": 3,
        "JUMP_OPT_MOVE": 3,
        "JUMP_MOVE": 3,
        "JUMP_JOINT": 3,
        "JUMP_SAME_LABEL_ROT": 3,
    }
    for k, min_pass in req_iv.items():
        iv = intervention_summary.get(k, {})
        checks[f"iv_{k}_paired_ge_{min_pass}"] = int(iv.get("paired_passed", 0)) >= min_pass

    failed = [k for k, v in checks.items() if not v]
    return {
        "spec_id": JUMP_JC_ANCHORED_V1_SPEC_ID,
        "passed": len(failed) == 0,
        "n_checks": len(checks),
        "n_failed": len(failed),
        "failed_checks": failed,
        "checks": checks,
    }
