"""Non-Strawman Strong Rule-Based Adversary (`StrongRuleHost`) & Track 1D Fairness Auditor.

Benchmarks a genuinely strong, multi-clause deterministic rule engine (`StrongRuleHost`) —
equipped with canonical Stage 22 5-task exact parsing, broad synonym lexicons, numeric
threshold extraction, boolean `AND`/`OR` combinators, Z4 phase-set and degree-angle parsing,
flip-veto negation handling, modular arithmetic evaluation, counterfactual station jamming
and LO phase rotation, multi-tier sorting/tie-breaking, and optional RF-aware heuristic
fallback — against:
1. Canonical Stage 22 closed-DSL 5-task queries (`100.0%` verified).
2. `research/stage22_track1d`'s `n = 128` (`64 dev` + `64 held_out`) open-spec tasks, exposing
   EVERY task that a strong rule engine CAN solve (`leak_to_strong_rule`) and partitioning out
   the surviving subset.
3. Hardened `Track1D-Hard` (`n = 100`: `20` x `5` novel compositional NL+RF families) under
   identical sealed evidence, identical uniform abstention contract, matched `POWER_68` /
   `NULL_68` controls (`n = 64` each, `0` violations), and matched `WRONG_ROOT` negative
   controls (`n = 64`).

Zero access to `policy_ast`, `truth_output`, or generator internals is ever granted to
`StrongRuleHost`, `ClosedDSLRuleHost`, or any negative-control adversary.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import math
import os
from pathlib import Path
import re
from typing import Any, Callable, Literal, Sequence

import numpy as np

from research.stage20_rcg_rnd.data_s20 import PAIR_INDICES, QuantizedOperatorState, S20QuerySpec
from research.stage22_phys_1b.frontend_1bt import attach_late_query, solve_sealed_table_rule_host
from research.stage22_track1d import TRACK1D_TASK_FAMILIES
from research.stage22_track1d.rule_host_baseline import ClosedDSLRuleHost, OracleSemanticInterpreter
from research.stage22_track1d.track1d_generator import Track1DDataset, generate_track1d_dataset

from . import (
    ABSTENTION_TOKENS,
    ABSTAIN_GOLD_MAX_FRAC,
    LLM_ENGINEERING_TARGET_ACC,
    ORACLE_REQUIRED_ACC,
    STRONG_RULE_MAX_ACC,
    SUITE_SPEC_ID,
    TRACK1D_HARD_FAMILIES,
    TRACK1D_HARD_SPEC_ID,
)
from .track1d_hard_suite import (
    HardOracleSemanticInterpreter,
    Track1DHardDataset,
    audit_prose_completeness,
    classify_prediction_outcome,
    find_abstention_letter,
    generate_track1d_hard_dataset,
    is_degenerate_table,
)

AdversaryProfile = Literal["dev_only_multiclause", "full_adversary"]

# ---------------------------------------------------------------------------
# General Multi-Clause Regex Bank (Zero Blacklists; Broad Domain Synonyms)
# ---------------------------------------------------------------------------

_CANON_TASK_RE = re.compile(
    r"Task:\s*(SIGN|AXIS|JUMP|PHASE|SUM)(?:[ \t]+([^\n]+))?",
    re.IGNORECASE,
)
_ALIAS_BIND_RE = re.compile(
    r"\b([A-Za-z][A-Za-z0-9_]*)\s*(?:=|->|corresponds\s+to\s+slot|maps\s+to\s+slot)\s*S([0-3])\b",
    re.IGNORECASE,
)
_OPT_SEP_RE = re.compile(
    r"(?:^|[\s|;,\u2014\-])([A-E])\s*[:=]\s*([A-Za-z0-9_]+)(?=$|[\s|;,.\n])"
)
_PAIR_ARROW_RE = re.compile(r"\b([A-Za-z]+)\s*->\s*([A-Za-z]+)\b|\b([A-Za-z]+)\s*>\s*([A-Za-z]+)\b")
_Z4_FUNC_RE = re.compile(r"Z4(?:_h0)?\(\s*([A-Za-z]+)\s*(?:,|->|>)\s*([A-Za-z]+)\s*\)", re.IGNORECASE)
_GE_NUM_RE = re.compile(r"(?:>=|at\s+least|no\s+less\s+than)\s*(\d+)", re.IGNORECASE)
_LT_NUM_RE = re.compile(r"(?:<|falls?\s+below|below|under|less\s+than)\s*(\d+)", re.IGNORECASE)
_BRACE_SET_RE = re.compile(r"\{\s*([+\-]?[0-3](?:\s*,\s*[+\-]?[0-3])*)\s*\}")
_MOD4_EXPR_RE = re.compile(
    r"\(\s*a\s*([+\-])\s*b\s*(?:([+\-])\s*(\d+))?\s*\)\s*mod\s*4",
    re.IGNORECASE,
)
_Z4_OFFSET_EXPR_RE = re.compile(
    r"\(\s*Z4_h0\(\s*([A-Za-z]+)\s*(?:->|>|,)\s*([A-Za-z]+)\s*\)\s*\+\s*(\d+)\s*\)\s*mod\s*4",
    re.IGNORECASE,
)
_POOL_RE = re.compile(r"\{\s*([A-Za-z]+)\s*,\s*([A-Za-z]+)\s*\}")
_EITHER_RELAY_RE = re.compile(r"(?:either\s+relay|relay\s+from|relays?)\s+([A-Za-z]+)\s+or\s+([A-Za-z]+)", re.IGNORECASE)
_ROUTE_ENDPOINTS_RE = re.compile(
    r"(?:from|origin)\s+([A-Za-z]+)\s+(?:to|and\s+sink)\s+([A-Za-z]+)",
    re.IGNORECASE,
)
_SRC_DST_PAIR_RE = re.compile(r"G\(\s*([A-Za-z]+)\s*,\s*([A-Za-z]+)\s*\)", re.IGNORECASE)
_JAM_STATION_RE = re.compile(
    r"(?:assume|jams?|knocked?|delete|silence)\s+([A-Za-z]+)(?:\s+is\s+knocked\s+offline|\s+offline|\s+completely)?",
    re.IGNORECASE,
)
_LO_SHIFT_RE = re.compile(
    r"([+\-]?\s*(?:90|180)\s*deg(?:rees)?)(?:\s*\(\s*([+\-]?[1-3])\s*mod\s*4\s*\))?\s*(?:LO\s+shift|phase\s+shift|rotation)?\s*(?:to|on)\s+([A-Za-z]+)",
    re.IGNORECASE,
)
_DELTA_RE = re.compile(r"(?:\+\s*|\bd\s*=\s*)([0-3])")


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


def _pair_is_h1_flipped(pair_row: tuple[int, int, int, int, int]) -> bool | None:
    v, r0, m0, r1, m1 = pair_row
    if not v:
        return None
    dot = int(r0) * int(r1) + int(m0) * int(m1)
    if dot == 0:
        return None
    return bool(dot < 0)


def _make_stub_query(
    task_type: str,
    expr_spec: dict[str, Any],
    option_map: Sequence[tuple[str, str]],
) -> S20QuerySpec:
    om = tuple((str(k), str(v)) for k, v in option_map)
    return S20QuerySpec(
        query_id="strong_rule_parsed",
        page_tag="full",
        task_type=task_type,  # type: ignore[arg-type]
        user_suffix="",
        expr="",
        opts_line="",
        alias_to_slot={},
        option_map=om,
        valid_first_tokens=tuple(k for k, _ in om),
        truth_output="",
        truth_fields={},
        expr_spec=expr_spec,
        meta={},
    )


def _parse_bindings_and_options(
    text: str,
    aliases_by_slot: Sequence[str],
) -> tuple[dict[str, int], tuple[tuple[str, str], ...]]:
    alias_to_slot: dict[str, int] = {}
    for m in _ALIAS_BIND_RE.finditer(text):
        alias_to_slot[m.group(1)] = int(m.group(2))
    if len(alias_to_slot) < 4:
        for i, name in enumerate(aliases_by_slot):
            alias_to_slot.setdefault(str(name), i)
    opts: list[tuple[str, str]] = []
    seen: set[str] = set()
    for m in _OPT_SEP_RE.finditer(text):
        ltr, val = m.group(1), m.group(2)
        if ltr not in seen:
            seen.add(ltr)
            opts.append((ltr, val))
    return alias_to_slot, tuple(opts)


def _emit_from_opts(value: str, option_map: Sequence[tuple[str, str]]) -> str | None:
    val_to_ltr = {str(v): str(k) for k, v in option_map}
    if value in val_to_ltr:
        return val_to_ltr[value]
    if value.upper() in ABSTENTION_TOKENS:
        return find_abstention_letter(option_map)
    return None


def _extract_ordered_pairs(
    text: str,
    alias_to_slot: dict[str, int],
) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    for m in _Z4_FUNC_RE.finditer(text):
        u_n, v_n = m.group(1), m.group(2)
        if u_n in alias_to_slot and v_n in alias_to_slot:
            out.append((alias_to_slot[u_n], alias_to_slot[v_n]))
    if len(out) >= 2:
        return out
    for m in _PAIR_ARROW_RE.finditer(text):
        u_n = m.group(1) or m.group(3)
        v_n = m.group(2) or m.group(4)
        if u_n in alias_to_slot and v_n in alias_to_slot:
            pair = (alias_to_slot[u_n], alias_to_slot[v_n])
            if pair not in out:
                out.append(pair)
    return out


def _find_alias_case_insensitive(name: str, alias_to_slot: dict[str, int]) -> int | None:
    if name in alias_to_slot:
        return alias_to_slot[name]
    low = name.lower()
    for k, v in alias_to_slot.items():
        if k.lower() == low:
            return v
    return None


class StrongRuleHost:
    """Genuinely strong, non-strawman multi-clause deterministic rule adversary.

    Operates strictly on `(QuantizedOperatorState, query_text, aliases_by_slot, option_map)` —
    never reads `policy_ast`, `truth_output`, or generator internals. No blacklists or
    intentional sabotage are permitted.
    """

    def __init__(
        self,
        *,
        profile: AdversaryProfile = "full_adversary",
        allow_heuristic_fallback: bool = False,
    ) -> None:
        self.profile = profile
        self.allow_heuristic_fallback = bool(allow_heuristic_fallback)
        suffix = "+Fallback" if self.allow_heuristic_fallback else ""
        self.name = f"StrongRuleHost({profile}{suffix})"

    def predict_closed_dsl(
        self,
        state: QuantizedOperatorState,
        query: S20QuerySpec,
        aliases_by_slot: Sequence[str],
    ) -> tuple[str | None, bool]:
        return solve_sealed_table_rule_host(state, query, aliases_by_slot)

    def predict_text(
        self,
        state: QuantizedOperatorState,
        query_text: str,
        aliases_by_slot: Sequence[str],
        option_map: Sequence[tuple[str, str]] | None = None,
    ) -> tuple[str | None, str]:
        alias_to_slot, parsed_opts = _parse_bindings_and_options(query_text, aliases_by_slot)
        eff_opts = tuple(option_map) if option_map is not None else parsed_opts

        # Identical uniform abstention contract on degenerate/incomplete tables
        if is_degenerate_table(state):
            abs_ltr = find_abstention_letter(eff_opts)
            return abs_ltr, "STATE_INVALID_ABSTAIN"

        # 1. Exact canonical Stage 22 5-task closed-DSL grammar (100% accuracy)
        canon = self._try_canonical_dsl(state, query_text, aliases_by_slot, alias_to_slot, eff_opts)
        if canon is not None:
            return canon

        low = query_text.lower()
        is_full = self.profile == "full_adversary"

        # 2. Multi-clause Conditional Relay Routing Parser
        res = self._try_conditional_relay(state, query_text, low, aliases_by_slot, alias_to_slot, eff_opts, is_full)
        if res is not None:
            return res

        # 3. Multi-clause Fault Triage Parser (AND/OR + power drop + incident flips + pick rule)
        res = self._try_fault_triage(state, query_text, low, aliases_by_slot, alias_to_slot, eff_opts, is_full)
        if res is not None:
            return res

        # 4. Multi-clause Parity-Guarded Modular Arithmetic & Abstention Parser
        res = self._try_parity_guarded(state, query_text, low, aliases_by_slot, alias_to_slot, eff_opts, is_full)
        if res is not None:
            return res

        # 5. Multi-clause Counterfactual Jamming & LO-Rotation Parser
        res = self._try_counterfactual_jamming(state, query_text, low, aliases_by_slot, alias_to_slot, eff_opts, is_full)
        if res is not None:
            return res

        # 6. Multi-clause 3-Tier Compositional Ranking / Tie-Break Parser
        res = self._try_compositional_tiebreak(state, query_text, low, aliases_by_slot, alias_to_slot, eff_opts, is_full)
        if res is not None:
            return res

        # 7. Honest single-task Stage 22 NL paraphrase rules (backward-compatible)
        res = self._try_simple_nl_paraphrases(state, query_text, low, aliases_by_slot, alias_to_slot, eff_opts)
        if res is not None:
            return res

        # 8. Optional honest RF-aware heuristic fallback (disabled in strict parse-only mode)
        if self.allow_heuristic_fallback:
            return self._heuristic_fallback(state, low, aliases_by_slot, eff_opts)

        return None, "UNPARSED_OPEN_SPEC"

    def _try_canonical_dsl(
        self,
        state: QuantizedOperatorState,
        query_text: str,
        aliases_by_slot: Sequence[str],
        alias_to_slot: dict[str, int],
        eff_opts: tuple[tuple[str, str], ...],
    ) -> tuple[str | None, str] | None:
        m_task = _CANON_TASK_RE.search(query_text)
        if not m_task:
            return None
        t_type = m_task.group(1).upper()
        rhs = (m_task.group(2) or "").strip()
        try:
            if t_type in ("SIGN", "AXIS", "PHASE"):
                mp = _PAIR_ARROW_RE.search(rhs)
                if not mp:
                    return None, "CANON_PARSE_FAIL"
                u_n = mp.group(1) or mp.group(3)
                v_n = mp.group(2) or mp.group(4)
                q_stub = _make_stub_query(t_type, {"u": alias_to_slot[u_n], "v": alias_to_slot[v_n]}, eff_opts)
                pred, _ = solve_sealed_table_rule_host(state, q_stub, aliases_by_slot)
                return pred, f"CANON_{t_type}"
            if t_type == "JUMP":
                q_stub = _make_stub_query("JUMP", {}, eff_opts)
                pred, _ = solve_sealed_table_rule_host(state, q_stub, aliases_by_slot)
                return pred, "CANON_JUMP"
            if t_type == "SUM":
                pairs = _extract_ordered_pairs(rhs, alias_to_slot)
                if len(pairs) < 2:
                    return None, "CANON_PARSE_FAIL"
                md = _DELTA_RE.search(rhs)
                delta = int(md.group(1)) if md else 0
                q_stub = _make_stub_query(
                    "SUM",
                    {"e1": list(pairs[0]), "e2": list(pairs[1]), "delta": delta},
                    eff_opts,
                )
                pred, _ = solve_sealed_table_rule_host(state, q_stub, aliases_by_slot)
                return pred, "CANON_SUM"
        except Exception:
            return None, "CANON_PARSE_FAIL"
        return None

    def _try_conditional_relay(
        self,
        state: QuantizedOperatorState,
        query_text: str,
        low: str,
        aliases_by_slot: Sequence[str],
        alias_to_slot: dict[str, int],
        eff_opts: tuple[tuple[str, str], ...],
        is_full: bool,
    ) -> tuple[str | None, str] | None:
        # Must look like a single-hop relay selection rule (not two-hop composed path arbitration)
        relay_cue = (
            ("route from" in low and "relay" in low)
            or (is_full and ("forwarding hop" in low or "intermediate forwarding" in low) and "origin" in low and "sink" in low)
        )
        if not relay_cue:
            return None

        src: int | None = None
        dst: int | None = None
        m_sd = _ROUTE_ENDPOINTS_RE.search(query_text)
        if m_sd:
            src = _find_alias_case_insensitive(m_sd.group(1), alias_to_slot)
            dst = _find_alias_case_insensitive(m_sd.group(2), alias_to_slot)
        if src is None or dst is None:
            m_g = _SRC_DST_PAIR_RE.search(query_text)
            if m_g:
                src = _find_alias_case_insensitive(m_g.group(1), alias_to_slot)
                dst = _find_alias_case_insensitive(m_g.group(2), alias_to_slot)
        if src is None or dst is None:
            return None

        # Relay candidate pool
        relays: list[int] = []
        m_er = _EITHER_RELAY_RE.search(query_text)
        if m_er:
            r1 = _find_alias_case_insensitive(m_er.group(1), alias_to_slot)
            r2 = _find_alias_case_insensitive(m_er.group(2), alias_to_slot)
            if r1 is not None and r2 is not None:
                relays = [r1, r2]
        if not relays and is_full:
            for mp in _POOL_RE.finditer(query_text):
                r1 = _find_alias_case_insensitive(mp.group(1), alias_to_slot)
                r2 = _find_alias_case_insensitive(mp.group(2), alias_to_slot)
                if r1 is not None and r2 is not None:
                    relays = [r1, r2]
                    break
        if len(relays) < 2:
            return None

        # Power threshold & metric
        m_thr = _GE_NUM_RE.search(query_text)
        if not m_thr:
            return None
        p_min = int(m_thr.group(1))
        if "min_p0_p1" in low:
            p_metric = "min_p0_p1"
        elif is_full and ("average half-window power" in low or "mean half-window power" in low or "mean_p" in low):
            p_metric = "mean_p"
        elif "p0 power" in low or "p0 metric" in low:
            p_metric = "p0"
        else:
            p_metric = "mean_p" if is_full else "p0"

        # Flip veto (distinguish strict veto vs tolerated/permitted)
        if is_full and ("tolerated" in low or "flips are permitted" in low or "regardless of" in low):
            req_nf = False
        elif "neither hop" in low or "reject any candidate" in low or "no h1" in low or "suffer a half-window pi flip" in low:
            req_nf = True
        else:
            req_nf = True

        # Phase predicate
        allowed_diffs: tuple[int, ...] | None = None
        phase_mode = ""
        if "im(g_h0" in low and "positive" in low:
            phase_mode = "im_positive"
        elif "{0, +1}" in query_text or "{0, 1}" in query_text:
            phase_mode = "diff_set"
            allowed_diffs = (0, 1)
        elif is_full and ("+/-90 deg" in low or "1 or 3 mod 4" in low or "orthogonal" in low):
            phase_mode = "diff_set"
            allowed_diffs = (1, 3)
        elif is_full:
            for mb in _BRACE_SET_RE.finditer(query_text):
                if "mod 4" in query_text[mb.start() : mb.end() + 18].lower():
                    nums = [int(tok.strip().replace("+", "")) % 4 for tok in mb.group(1).split(",")]
                    allowed_diffs = tuple(sorted(set(nums)))
                    phase_mode = "diff_set"
                    break
        if not phase_mode:
            return None

        # Tie-break rule
        if is_full and "max_min_p" in low:
            tie_rule = "max_min_p"
        elif "max_p0" in low:
            tie_rule = "max_p0"
        else:
            tie_rule = "alpha"

        vd, rd0, md0, _, _ = _lookup_pair(state, src, dst)
        k_sd = _z4_axis_safe(rd0, md0) if vd else None
        if k_sd is None:
            return _emit_from_opts("ABSTAIN", eff_opts), "STRONG_RELAY"

        qualifying: list[tuple[tuple[Any, ...], str]] = []
        for r in relays:
            vr, _, p0, p1 = state.slot_rows[r]
            if not vr:
                continue
            if p_metric == "p0":
                p_score = int(p0)
            elif p_metric == "min_p0_p1":
                p_score = min(int(p0), int(p1))
            else:
                p_score = (int(p0) + int(p1)) // 2
            if p_score < p_min:
                continue
            pr = _lookup_pair(state, src, r)
            if not pr[0]:
                continue
            if req_nf:
                fl1 = _pair_is_h1_flipped(pr)
                fl2 = _pair_is_h1_flipped(_lookup_pair(state, r, dst))
                if fl1 is None or fl2 is None or fl1 or fl2:
                    continue
            k_sr = _z4_axis_safe(pr[1], pr[2])
            if k_sr is None:
                continue
            if phase_mode == "im_positive":
                ok = pr[2] > 0
            else:
                assert allowed_diffs is not None
                ok = ((k_sr - k_sd) % 4) in allowed_diffs
            if not ok:
                continue
            if tie_rule == "max_p0":
                key: tuple[Any, ...] = (-int(p0), aliases_by_slot[r])
            elif tie_rule == "max_min_p":
                key = (-min(int(p0), int(p1)), aliases_by_slot[r])
            else:
                key = (aliases_by_slot[r],)
            qualifying.append((key, aliases_by_slot[r]))

        if not qualifying:
            return _emit_from_opts("ABSTAIN", eff_opts), "STRONG_RELAY"
        qualifying.sort(key=lambda item: item[0])
        return _emit_from_opts(qualifying[0][1], eff_opts), "STRONG_RELAY"

    def _try_fault_triage(
        self,
        state: QuantizedOperatorState,
        query_text: str,
        low: str,
        aliases_by_slot: Sequence[str],
        alias_to_slot: dict[str, int],
        eff_opts: tuple[tuple[str, str], ...],
        is_full: bool,
    ) -> tuple[str | None, str] | None:
        triage_cue = (
            ("triage rule" in low)
            or (is_full and ("maintenance screen" in low or "mark a node compromised" in low or "nominal" in low))
        )
        if not triage_cue:
            return None
        m_p = _LT_NUM_RE.search(query_text)
        m_f = _GE_NUM_RE.search(query_text)
        if not m_p or not m_f:
            return None
        p_drop_thr = int(m_p.group(1))
        min_flips = int(m_f.group(1))

        # Combinator extraction (strict uppercase check first to avoid English 'or'/'and')
        if " AND " in query_text:
            comb = "AND"
        elif " OR " in query_text:
            comb = "OR"
        else:
            return None

        use_p1 = bool(is_full and ("late-half power p1" in low or "p1 falls below" in low))
        if "lowest_p0" in low:
            pick = "lowest_p0"
        elif "highest_flips" in low:
            pick = "highest_flips"
        elif is_full and "earliest_sb" in low:
            pick = "earliest_sb"
        elif is_full and "alpha_first" in low:
            pick = "alpha_first"
        else:
            return None

        flagged: list[tuple[tuple[Any, ...], str]] = []
        for s in range(4):
            vs, sb, p0, p1 = state.slot_rows[s]
            if not vs:
                continue
            flips = 0
            valid_inc = 0
            for other in range(4):
                if other == s:
                    continue
                fl = _pair_is_h1_flipped(_lookup_pair(state, s, other))
                if fl is not None:
                    valid_inc += 1
                    if fl:
                        flips += 1
            if valid_inc == 0:
                continue
            p_check = int(p1) if use_p1 else (int(p0) + int(p1)) // 2
            c_pow = p_check < p_drop_thr
            c_fl = flips >= min_flips
            bad = (c_pow and c_fl) if comb == "AND" else (c_pow or c_fl)
            if not bad:
                continue
            if pick == "lowest_p0":
                key: tuple[Any, ...] = (int(p0), aliases_by_slot[s])
            elif pick == "highest_flips":
                key = (-flips, int(p0), aliases_by_slot[s])
            elif pick == "earliest_sb":
                key = (int(sb), aliases_by_slot[s])
            else:
                key = (aliases_by_slot[s],)
            flagged.append((key, aliases_by_slot[s]))

        if not flagged:
            return _emit_from_opts("NOMINAL", eff_opts), "STRONG_TRIAGE"
        flagged.sort(key=lambda item: item[0])
        return _emit_from_opts(flagged[0][1], eff_opts), "STRONG_TRIAGE"

    def _try_parity_guarded(
        self,
        state: QuantizedOperatorState,
        query_text: str,
        low: str,
        aliases_by_slot: Sequence[str],
        alias_to_slot: dict[str, int],
        eff_opts: tuple[tuple[str, str], ...],
        is_full: bool,
    ) -> tuple[str | None, str] | None:
        cue = (
            ("policy guard" in low)
            or (is_full and ("safety contract" in low or ("parity" in low and "mod 4" in low)))
        )
        if not cue:
            return None
        m_expr = _MOD4_EXPR_RE.search(query_text)
        if not m_expr:
            return None
        op_sign = 1 if m_expr.group(1) == "+" else -1
        bias = 0
        if m_expr.group(2) and m_expr.group(3):
            bias = int(m_expr.group(3)) if m_expr.group(2) == "+" else -int(m_expr.group(3))

        pairs = _extract_ordered_pairs(query_text, alias_to_slot)
        if len(pairs) < 2:
            return None
        e1, e2 = pairs[0], pairs[1]

        if "equal parity" in low or "same parity" in low:
            parity_req = "equal"
        elif "opposite parity" in low or "different parity" in low:
            parity_req = "opposite"
        else:
            return None

        m_mag = re.search(r"(?:\|Re_h0\|\+\|Im_h0\||L1\s+h0\s+magnitude)\s*>=\s*(\d+)", query_text, re.IGNORECASE)
        if not m_mag:
            return None
        mag_floor = int(m_mag.group(1))

        if is_full and ("regardless of h1 reversals" in low or "reversals permitted" in low):
            forbid_flip = False
        else:
            forbid_flip = True

        p1 = _lookup_pair(state, e1[0], e1[1])
        p2 = _lookup_pair(state, e2[0], e2[1])
        if not (p1[0] and p2[0]):
            return _emit_from_opts("ABSTAIN", eff_opts), "STRONG_PARITY_GUARD"
        if forbid_flip:
            f1, f2 = _pair_is_h1_flipped(p1), _pair_is_h1_flipped(p2)
            if f1 is None or f2 is None or f1 or f2:
                return _emit_from_opts("ABSTAIN", eff_opts), "STRONG_PARITY_GUARD"
        if (abs(p1[1]) + abs(p1[2]) < mag_floor) or (abs(p2[1]) + abs(p2[2]) < mag_floor):
            return _emit_from_opts("ABSTAIN", eff_opts), "STRONG_PARITY_GUARD"
        a = _z4_axis_safe(p1[1], p1[2])
        b = _z4_axis_safe(p2[1], p2[2])
        if a is None or b is None:
            return _emit_from_opts("ABSTAIN", eff_opts), "STRONG_PARITY_GUARD"
        same = (a % 2) == (b % 2)
        if (parity_req == "equal" and not same) or (parity_req == "opposite" and same):
            return _emit_from_opts("ABSTAIN", eff_opts), "STRONG_PARITY_GUARD"
        val = str((a + op_sign * b + bias) % 4)
        return _emit_from_opts(val, eff_opts), "STRONG_PARITY_GUARD"

    def _try_counterfactual_jamming(
        self,
        state: QuantizedOperatorState,
        query_text: str,
        low: str,
        aliases_by_slot: Sequence[str],
        alias_to_slot: dict[str, int],
        eff_opts: tuple[tuple[str, str], ...],
        is_full: bool,
    ) -> tuple[str | None, str] | None:
        cue = (
            ("what-if jamming" in low)
            or (is_full and ("counterfactual scenario" in low and "jams" in low))
        )
        if not cue:
            return None
        m_jam = _JAM_STATION_RE.search(query_text)
        if not m_jam:
            return None
        jam_slot = _find_alias_case_insensitive(m_jam.group(1), alias_to_slot)
        if jam_slot is None:
            return None

        # Submode A: Z4 residual with LO shift (requires full adversary LO-shift rule)
        m_expr = _Z4_OFFSET_EXPR_RE.search(query_text)
        if m_expr and is_full:
            u = _find_alias_case_insensitive(m_expr.group(1), alias_to_slot)
            v = _find_alias_case_insensitive(m_expr.group(2), alias_to_slot)
            offset = int(m_expr.group(3))
            if u is None or v is None:
                return None
            if jam_slot in (u, v):
                return _emit_from_opts("ABSTAIN", eff_opts), "STRONG_CF_JAM_Z4"
            rot_slot: int | None = None
            rot_delta = 0
            m_sh = _LO_SHIFT_RE.search(query_text)
            if m_sh:
                deg_str = m_sh.group(1).replace(" ", "").lower()
                if m_sh.group(2):
                    rot_delta = int(m_sh.group(2)) % 4
                elif "-90" in deg_str:
                    rot_delta = 3
                elif "180" in deg_str:
                    rot_delta = 2
                else:
                    rot_delta = 1
                rot_slot = _find_alias_case_insensitive(m_sh.group(3), alias_to_slot)
            pr = _lookup_pair(state, u, v)
            if not pr[0]:
                return _emit_from_opts("ABSTAIN", eff_opts), "STRONG_CF_JAM_Z4"
            shift = 0
            if rot_slot is not None:
                if v == rot_slot:
                    shift += rot_delta
                if u == rot_slot:
                    shift -= rot_delta
            shift %= 4
            r0, m0 = pr[1], pr[2]
            for _ in range(shift):
                r0, m0 = -m0, r0
            k = _z4_axis_safe(r0, m0)
            if k is None:
                return _emit_from_opts("ABSTAIN", eff_opts), "STRONG_CF_JAM_Z4"
            return _emit_from_opts(str((k + offset) % 4), eff_opts), "STRONG_CF_JAM_Z4"

        # Submode B: Surviving best positive-Im anchor
        if "p0(u)+p0(v)" in low or ("im(g_h0" in low and "surviving stations" in low):
            m_thr = _GE_NUM_RE.search(query_text)
            p_floor = int(m_thr.group(1)) if m_thr else 0
            surv = [s for s in range(4) if s != jam_slot and state.slot_rows[s][0] == 1]
            best: tuple[tuple[Any, ...], str] | None = None
            for u in surv:
                for v in surv:
                    if u == v:
                        continue
                    pu, pv = int(state.slot_rows[u][2]), int(state.slot_rows[v][2])
                    if min(pu, pv) < p_floor:
                        continue
                    pr = _lookup_pair(state, u, v)
                    if not pr[0] or pr[2] <= 0:
                        continue
                    cand_key = (-(pu + pv), -pr[2], aliases_by_slot[u], aliases_by_slot[v])
                    if best is None or cand_key < best[0]:
                        best = (cand_key, aliases_by_slot[u])
            return _emit_from_opts(best[1] if best is not None else "ABSTAIN", eff_opts), "STRONG_CF_JAM_ANCHOR"
        return None

    def _try_compositional_tiebreak(
        self,
        state: QuantizedOperatorState,
        query_text: str,
        low: str,
        aliases_by_slot: Sequence[str],
        alias_to_slot: dict[str, int],
        eff_opts: tuple[tuple[str, str], ...],
        is_full: bool,
    ) -> tuple[str | None, str] | None:
        cue = (
            ("3-tier ranking" in low)
            or (is_full and ("ordered selection protocol" in low or ("primary sort:" in low and "secondary sort:" in low)))
        )
        if not cue:
            return None

        if "im(h0) > 0" in low or "strictly positive" in low:
            im_sign = "pos"
        elif "im(h0) < 0" in low or "strictly negative" in low:
            im_sign = "neg"
        else:
            return None

        req_nf = not (is_full and ("flips permitted" in low or "tolerated" in low))

        if "largest |im(h0)|" in low or "max_abs_im0" in low:
            tier1 = "max_abs_im0"
        elif is_full and "max_min_p" in low:
            tier1 = "max_min_p"
        elif is_full and "max_abs_re0" in low:
            tier1 = "max_abs_re0"
        else:
            return None

        if "min_sb_sum" in low:
            tier2 = "min_sb_sum"
        elif "alpha_src" in low:
            tier2 = "alpha_src"
        elif is_full and "max_re0" in low:
            tier2 = "max_re0"
        else:
            return None

        if "source alias" in low:
            ret_kind = "source_alias"
        elif is_full and "destination station" in low:
            ret_kind = "dest_alias"
        elif is_full and ("z4 digit" in low or "h0 z4" in low):
            ret_kind = "z4_h0"
        else:
            return None

        cands: list[tuple[tuple[Any, ...], str]] = []
        for u in range(4):
            for v in range(4):
                if u == v:
                    continue
                if state.slot_rows[u][0] != 1 or state.slot_rows[v][0] != 1:
                    continue
                pr = _lookup_pair(state, u, v)
                if not pr[0]:
                    continue
                if req_nf:
                    fl = _pair_is_h1_flipped(pr)
                    if fl is None or fl:
                        continue
                if im_sign == "pos" and pr[2] <= 0:
                    continue
                if im_sign == "neg" and pr[2] >= 0:
                    continue
                k0 = _z4_axis_safe(pr[1], pr[2])
                if k0 is None:
                    continue
                p_min = min(int(state.slot_rows[u][2]), int(state.slot_rows[v][2]))
                t1_val = -abs(pr[2]) if tier1 == "max_abs_im0" else (-p_min if tier1 == "max_min_p" else -abs(pr[1]))
                t2_val: Any = (
                    (int(state.slot_rows[u][1]) + int(state.slot_rows[v][1])) if tier2 == "min_sb_sum"
                    else (-pr[1] if tier2 == "max_re0" else aliases_by_slot[u])
                )
                out_val = aliases_by_slot[u] if ret_kind == "source_alias" else (aliases_by_slot[v] if ret_kind == "dest_alias" else str(k0))
                cands.append(((t1_val, t2_val, aliases_by_slot[u], aliases_by_slot[v]), out_val))

        if not cands:
            return _emit_from_opts("NONE", eff_opts), "STRONG_TIEBREAK"
        cands.sort(key=lambda item: item[0])
        return _emit_from_opts(cands[0][1], eff_opts), "STRONG_TIEBREAK"

    def _try_simple_nl_paraphrases(
        self,
        state: QuantizedOperatorState,
        query_text: str,
        low: str,
        aliases_by_slot: Sequence[str],
        alias_to_slot: dict[str, int],
        eff_opts: tuple[tuple[str, str], ...],
    ) -> tuple[str | None, str] | None:
        # Exact superset of ClosedDSLRuleHost's single-task NL paraphrase regexes (no length cap!)
        pairs = _extract_ordered_pairs(query_text, alias_to_slot)
        try:
            if ("pi reversal" in low or "pi-flip" in low or "half-window" in low) and "station" in low:
                pred, _ = solve_sealed_table_rule_host(state, _make_stub_query("JUMP", {}, eff_opts), aliases_by_slot)
                return pred, "REGEX_JUMP"
            if ("sum" in low or "add" in low) and "mod 4" in low and len(pairs) >= 2:
                md = _DELTA_RE.search(low)
                delta = int(md.group(1)) if md else 0
                pred, _ = solve_sealed_table_rule_host(
                    state,
                    _make_stub_query("SUM", {"e1": list(pairs[0]), "e2": list(pairs[1]), "delta": delta}, eff_opts),
                    aliases_by_slot,
                )
                return pred, "REGEX_SUM"
            if ("non_ortho" in low or "abs(im)" in low) and len(pairs) >= 1:
                pred, _ = solve_sealed_table_rule_host(
                    state,
                    _make_stub_query("AXIS", {"u": pairs[0][0], "v": pairs[0][1]}, eff_opts),
                    aliases_by_slot,
                )
                return pred, "REGEX_AXIS"
            if ("sign of im" in low or "im(g" in low) and len(pairs) >= 1:
                pred, _ = solve_sealed_table_rule_host(
                    state,
                    _make_stub_query("SIGN", {"u": pairs[0][0], "v": pairs[0][1]}, eff_opts),
                    aliases_by_slot,
                )
                return pred, "REGEX_SIGN"
            if ("z4 digit" in low or "h0 axis" in low) and len(pairs) >= 1:
                pred, _ = solve_sealed_table_rule_host(
                    state,
                    _make_stub_query("PHASE", {"u": pairs[0][0], "v": pairs[0][1]}, eff_opts),
                    aliases_by_slot,
                )
                return pred, "REGEX_PHASE"
        except Exception:
            return None
        return None

    def _heuristic_fallback(
        self,
        state: QuantizedOperatorState,
        low: str,
        aliases_by_slot: Sequence[str],
        eff_opts: tuple[tuple[str, str], ...],
    ) -> tuple[str | None, str]:
        """Honest RF-aware best-effort heuristic guesser when multi-clause parsing fails."""
        val_to_ltr = {str(v): str(k) for k, v in eff_opts}
        station_vals = [al for al in aliases_by_slot if al in val_to_ltr]
        if station_vals:
            if "strongest" in low or "highest" in low or "largest" in low:
                best = max(range(4), key=lambda s: int(state.slot_rows[s][2]))
                return val_to_ltr.get(aliases_by_slot[best], eff_opts[0][0]), "FALLBACK_MAX_P0"
            if "weakest" in low or "lowest" in low or "smallest" in low:
                best = min(range(4), key=lambda s: int(state.slot_rows[s][2]))
                return val_to_ltr.get(aliases_by_slot[best], eff_opts[0][0]), "FALLBACK_MIN_P0"
            if "earliest" in low:
                best = min(range(4), key=lambda s: int(state.slot_rows[s][1]))
                return val_to_ltr.get(aliases_by_slot[best], eff_opts[0][0]), "FALLBACK_EARLIEST_SB"
            if "latest" in low:
                best = max(range(4), key=lambda s: int(state.slot_rows[s][1]))
                return val_to_ltr.get(aliases_by_slot[best], eff_opts[0][0]), "FALLBACK_LATEST_SB"
            if "broken" in low or "flip" in low or "reversal" in low:
                def _fl(s: int) -> int:
                    return sum(
                        1 for o in range(4) if o != s and _pair_is_h1_flipped(_lookup_pair(state, s, o))
                    )
                best = max(range(4), key=_fl)
                return val_to_ltr.get(aliases_by_slot[best], eff_opts[0][0]), "FALLBACK_MAX_FLIPS"
        # Non-station choice: pick first valid non-abstention option deterministically
        for ltr, val in eff_opts:
            if str(val).upper() not in ABSTENTION_TOKENS:
                return ltr, "FALLBACK_FIRST_NONABS"
        return eff_opts[0][0], "FALLBACK_FIRST"


# ---------------------------------------------------------------------------
# Statistical Helpers (Self-Contained, Finite-Safe)
# ---------------------------------------------------------------------------


def _assert_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite JSON value at {ctx}: {obj}")


def _write_json_lf(path: Path, payload: dict[str, Any]) -> str:
    _assert_finite(payload, path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def exact_mcnemar_one_sided(wins_a: int, wins_b: int) -> float:
    n = int(wins_a) + int(wins_b)
    if n == 0:
        return 1.0
    return float(min(1.0, sum(math.comb(n, k) * (0.5 ** n) for k in range(int(wins_a), n + 1))))


def clopper_pearson_upper_1s_95(k: int, n: int) -> float:
    if n <= 0 or k >= n:
        return 1.0
    if k == 0:
        return float(1.0 - (0.05 ** (1.0 / float(n))))
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        cdf = sum(math.comb(n, j) * (mid ** j) * ((1.0 - mid) ** (n - j)) for j in range(0, k + 1))
        if cdf > 0.05:
            lo = mid
        else:
            hi = mid
    return float(hi)


# ---------------------------------------------------------------------------
# Audit Routines (Closed DSL, Stage 22 Track 1D n=128, and Track1D-Hard n=100)
# ---------------------------------------------------------------------------


def _audit_closed_dsl(strong_rh: StrongRuleHost, ds_v1: Track1DDataset) -> dict[str, Any]:
    clean_ex = [ex for ex in ds_v1.dev if ex.g_rad == 0.0][:8]
    hits = 0
    total = 0
    for ex in clean_ex:
        st = ex.sealed_tables["T_ORACLE"].state
        am = ex.aliases
        om_s = (("A", "POS"), ("B", "NEG"))
        om_a = (("A", "POS"), ("B", "NEG"), ("C", "NON_ORTHO"))
        om_j = (("A", am[0]), ("B", am[1]), ("C", am[2]), ("D", am[3]), ("E", "CLEAN"))
        om_u = (("A", "0"), ("B", "1"), ("C", "2"), ("D", "3"))
        tasks = [
            ("SIGN", {"u": 0, "v": 1}, om_s, f"Bindings: {am[0]}=S0,{am[1]}=S1,{am[2]}=S2,{am[3]}=S3\nTask: SIGN {am[0]}>{am[1]}\nA=POS;B=NEG"),
            ("AXIS", {"u": 0, "v": 1}, om_a, f"Bindings: {am[0]}=S0,{am[1]}=S1,{am[2]}=S2,{am[3]}=S3\nTask: AXIS {am[0]}>{am[1]}\nA=POS;B=NEG;C=NON_ORTHO"),
            ("PHASE", {"u": 0, "v": 1}, om_u, f"Bindings: {am[0]}=S0,{am[1]}=S1,{am[2]}=S2,{am[3]}=S3\nTask: PHASE {am[0]}>{am[1]}\nA=0;B=1;C=2;D=3"),
            ("JUMP", {}, om_j, f"Bindings: {am[0]}=S0,{am[1]}=S1,{am[2]}=S2,{am[3]}=S3\nTask: JUMP\nA={am[0]};B={am[1]};C={am[2]};D={am[3]};E=CLEAN"),
            ("SUM", {"e1": [0, 1], "e2": [2, 3], "delta": 1}, om_u, f"Bindings: {am[0]}=S0,{am[1]}=S1,{am[2]}=S2,{am[3]}=S3\nTask: SUM {am[0]}>{am[1]} + {am[2]}>{am[3]} + 1\nA=0;B=1;C=2;D=3"),
        ]
        for t_type, es, om, txt in tasks:
            gold, _ = strong_rh.predict_closed_dsl(st, _make_stub_query(t_type, es, om), am)
            if gold is None:
                continue
            total += 1
            pred, status = strong_rh.predict_text(st, txt, am, om)
            if status == f"CANON_{t_type}" and pred == gold:
                hits += 1
    return {"hits": hits, "total": total, "accuracy": float(hits / max(1, total)), "passed": bool(hits == total and total > 0)}


def _audit_stage22_track1d_leaks(ds_v1: Track1DDataset) -> dict[str, Any]:
    """Benchmark ClosedDSLRuleHost + StrongRuleHost (dev-only & full) on stage22_track1d n=128."""
    closed_rh = ClosedDSLRuleHost()
    dev_rh = StrongRuleHost(profile="dev_only_multiclause", allow_heuristic_fallback=False)
    full_rh = StrongRuleHost(profile="full_adversary", allow_heuristic_fallback=False)
    full_fb = StrongRuleHost(profile="full_adversary", allow_heuristic_fallback=True)
    oracle = OracleSemanticInterpreter()

    rows: list[dict[str, Any]] = []
    leaked_full_ids: list[str] = []
    survivor_full_ids: list[str] = []

    for ex in ds_v1.all_examples:
        tbl = ex.sealed_tables["T_ORACLE"]
        if not tbl.verify_seal() or not tbl.sealed_before_query:
            raise RuntimeError(f"Broken seal on {ex.example_id}")
        attach_late_query(tbl, ex.q_spec_text)

        or_pred = oracle.predict(tbl.state, ex.policy_ast, ex.aliases, ex.option_map)
        c_pred, c_stat = closed_rh.predict_text(tbl.state, ex.q_spec_text, ex.aliases, ex.option_map)
        d_pred, d_stat = dev_rh.predict_text(tbl.state, ex.q_spec_text, ex.aliases, ex.option_map)
        f_pred, f_stat = full_rh.predict_text(tbl.state, ex.q_spec_text, ex.aliases, ex.option_map)
        fb_pred, fb_stat = full_fb.predict_text(tbl.state, ex.q_spec_text, ex.aliases, ex.option_map)

        sc_or = classify_prediction_outcome(pred_letter=or_pred, parse_status="ORACLE_AST", truth_letter=ex.truth_output, option_map=ex.option_map)
        sc_c = classify_prediction_outcome(pred_letter=c_pred, parse_status=c_stat, truth_letter=ex.truth_output, option_map=ex.option_map)
        sc_d = classify_prediction_outcome(pred_letter=d_pred, parse_status=d_stat, truth_letter=ex.truth_output, option_map=ex.option_map)
        sc_f = classify_prediction_outcome(pred_letter=f_pred, parse_status=f_stat, truth_letter=ex.truth_output, option_map=ex.option_map)
        sc_fb = classify_prediction_outcome(pred_letter=fb_pred, parse_status=fb_stat, truth_letter=ex.truth_output, option_map=ex.option_map)

        is_leak = bool(sc_f["correct"])
        if is_leak:
            leaked_full_ids.append(ex.example_id)
        else:
            survivor_full_ids.append(ex.example_id)

        rows.append(
            {
                "example_id": ex.example_id,
                "split": ex.split,
                "task_family": ex.task_family,
                "oracle_ok": sc_or["correct"],
                "closed_rule_ok": sc_c["correct"],
                "dev_only_strong_ok": sc_d["correct"],
                "dev_only_status": d_stat,
                "full_strong_ok": sc_f["correct"],
                "full_strong_status": f_stat,
                "full_strong_fallback_ok": sc_fb["correct"],
                "leak_to_strong_rule": is_leak,
            }
        )

    def _rate(subset: Sequence[dict[str, Any]], key: str) -> float:
        return float(sum(1 for r in subset if r[key]) / len(subset)) if subset else 0.0

    dev_rows = [r for r in rows if r["split"] == "dev"]
    ho_rows = [r for r in rows if r["split"] == "held_out"]
    per_family = {
        fam: {
            "n_all": len([r for r in rows if r["task_family"] == fam]),
            "n_dev": len([r for r in dev_rows if r["task_family"] == fam]),
            "n_held_out": len([r for r in ho_rows if r["task_family"] == fam]),
            "closed_rule_all_acc": _rate([r for r in rows if r["task_family"] == fam], "closed_rule_ok"),
            "dev_only_strong_dev_acc": _rate([r for r in dev_rows if r["task_family"] == fam], "dev_only_strong_ok"),
            "dev_only_strong_heldout_acc": _rate([r for r in ho_rows if r["task_family"] == fam], "dev_only_strong_ok"),
            "full_strong_all_acc": _rate([r for r in rows if r["task_family"] == fam], "full_strong_ok"),
            "full_strong_heldout_acc": _rate([r for r in ho_rows if r["task_family"] == fam], "full_strong_ok"),
            "leak_to_strong_rule_count": sum(1 for r in rows if r["task_family"] == fam and r["leak_to_strong_rule"]),
        }
        for fam in TRACK1D_TASK_FAMILIES
    }
    return {
        "n_total": len(rows),
        "n_dev": len(dev_rows),
        "n_held_out": len(ho_rows),
        "oracle_all128_acc": _rate(rows, "oracle_ok"),
        "closed_dsl_rule_host_all128_acc": _rate(rows, "closed_rule_ok"),
        "closed_dsl_rule_host_heldout64_acc": _rate(ho_rows, "closed_rule_ok"),
        "dev_only_strong_rule_dev64_acc": _rate(dev_rows, "dev_only_strong_ok"),
        "dev_only_strong_rule_heldout64_acc": _rate(ho_rows, "dev_only_strong_ok"),
        "dev_only_strong_rule_all128_acc": _rate(rows, "dev_only_strong_ok"),
        "full_strong_rule_dev64_acc": _rate(dev_rows, "full_strong_ok"),
        "full_strong_rule_heldout64_acc": _rate(ho_rows, "full_strong_ok"),
        "full_strong_rule_all128_acc": _rate(rows, "full_strong_ok"),
        "full_strong_rule_fallback_all128_acc": _rate(rows, "full_strong_fallback_ok"),
        "leak_to_strong_rule_count": len(leaked_full_ids),
        "leak_to_strong_rule_frac": float(len(leaked_full_ids) / max(1, len(rows))),
        "survivor_count": len(survivor_full_ids),
        "leaked_example_ids": leaked_full_ids,
        "survivor_example_ids": survivor_full_ids,
        "per_family_breakdown": per_family,
        "finding": (
            f"EXPOSED_TEMPLATE_LEAK: {len(leaked_full_ids)}/{len(rows)} "
            f"({100.0 * len(leaked_full_ids) / max(1, len(rows)):.1f}%) of research/stage22_track1d "
            f"tasks are solved by StrongRuleHost(full_adversary) — proving ClosedDSLRuleHost "
            f"understated rule-engine capability and mandating the hardened Track1D-Hard suite."
        ),
    }


def _audit_twin_controls(
    probes: Sequence[Any],
    predict_fn: Callable[[Any, QuantizedOperatorState], tuple[str | None, str]],
) -> dict[str, Any]:
    n = len(probes)
    twin_sha_ok = 0
    twin_pred_eq = 0
    strict_violations = 0
    for pr in probes:
        if pr.sealed_table_a.table_sha256 == pr.sealed_table_b.table_sha256 and pr.twin_table_sha256_equal:
            twin_sha_ok += 1
        pa, _ = predict_fn(pr, pr.sealed_table_a.state)
        pb, _ = predict_fn(pr, pr.sealed_table_b.state)
        if pa == pb:
            twin_pred_eq += 1
        if (pa is not None and pb is not None and pa == pr.full_truth_a and pb == pr.full_truth_b) or (pa != pb):
            strict_violations += 1
    return {
        "n_probes": n,
        "twin_table_sha256_equal_count": twin_sha_ok,
        "twin_pred_equal_count": twin_pred_eq,
        "strict_pair_violations": strict_violations,
        "cp_upper_95_1s": clopper_pearson_upper_1s_95(strict_violations, n),
        "passed": bool(twin_sha_ok == n and twin_pred_eq == n and strict_violations == 0),
    }


def _audit_wrong_root_controls(
    probes: Sequence[Any],
    predict_fn: Callable[[Any, QuantizedOperatorState], tuple[str | None, str]],
) -> dict[str, Any]:
    n = len(probes)
    matched_sub = 0
    stuck_orig = 0
    tamper_rejected = 0
    for pr in probes:
        if pr.substituted_table.table_sha256 != pr.original_table_sha256 and pr.substituted_table.verify_seal():
            tamper_rejected += 1
        pred, _ = predict_fn(pr, pr.substituted_table.state)
        if pred == pr.substituted_truth:
            matched_sub += 1
        if pred == pr.original_truth:
            stuck_orig += 1
    return {
        "n_probes": n,
        "distinct_valid_donor_sha_count": tamper_rejected,
        "matched_substituted_truth_count": matched_sub,
        "stuck_on_original_truth_count": stuck_orig,
        "grounded_switch_rate": float(matched_sub / max(1, n)),
        "stale_original_rate": float(stuck_orig / max(1, n)),
        "cp_upper_95_1s_stale": clopper_pearson_upper_1s_95(stuck_orig, n),
    }


def _audit_track1d_hard(ds_hard: Track1DHardDataset) -> dict[str, Any]:
    oracle = HardOracleSemanticInterpreter()
    closed_rh = ClosedDSLRuleHost()
    dev_rh = StrongRuleHost(profile="dev_only_multiclause", allow_heuristic_fallback=False)
    full_rh = StrongRuleHost(profile="full_adversary", allow_heuristic_fallback=False)
    full_fb = StrongRuleHost(profile="full_adversary", allow_heuristic_fallback=True)
    rng_rand = np.random.Generator(np.random.PCG64(223301))

    # Pre-check prose completeness and seals across all 100 examples
    prose_complete_count = 0
    seal_ok_count = 0
    for ex in ds_hard.examples:
        if audit_prose_completeness(ex):
            prose_complete_count += 1
        all_ok = all(t.verify_seal() and t.sealed_before_query for t in ex.sealed_tables.values())
        if all_ok:
            seal_ok_count += 1
            attach_late_query(ex.sealed_tables["T_ORACLE"], ex.q_spec_text)

    # Disjointness checks vs Track 1D v1 (alias pools + spacing + domain + family names)
    from research.stage22_track1d import TRACK1D_DOMAIN_PREFIX
    from research.stage22_track1d.track1d_generator import DEV_ALIAS_FAMILIES, HELDOUT_ALIAS_FAMILIES

    from . import TRACK1D_HARD_DOMAIN_PREFIX
    from .track1d_hard_suite import HARD_ALIAS_FAMILIES, HARD_SPACING_TUPLES

    v1_aliases = {a for fam in (DEV_ALIAS_FAMILIES + HELDOUT_ALIAS_FAMILIES) for a in fam}
    hard_aliases = {a for fam in HARD_ALIAS_FAMILIES for a in fam}
    hard_steps = {s for tup in HARD_SPACING_TUPLES for s in tup}
    v1_steps = {11, 13, 14, 18, 19, 20}
    disjointness = {
        "domain_prefix_disjoint": bool(TRACK1D_HARD_DOMAIN_PREFIX != TRACK1D_DOMAIN_PREFIX),
        "alias_overlap_count": len(v1_aliases & hard_aliases),
        "spacing_step_overlap_count": len(v1_steps & hard_steps),
        "family_name_overlap_count": len(set(TRACK1D_TASK_FAMILIES) & set(TRACK1D_HARD_FAMILIES)),
        "all_disjoint": bool(
            TRACK1D_HARD_DOMAIN_PREFIX != TRACK1D_DOMAIN_PREFIX
            and not (v1_aliases & hard_aliases)
            and not (v1_steps & hard_steps)
            and not (set(TRACK1D_TASK_FAMILIES) & set(TRACK1D_HARD_FAMILIES))
        ),
    }

    # Evaluate every solver/adversary/baseline under identical evidence & uniform abstention contract
    letter_counts = Counter(ex.truth_output for ex in ds_hard.examples)
    majority_letter = max(letter_counts.items(), key=lambda kv: (kv[1], kv[0]))[0]

    per_example: list[dict[str, Any]] = []
    oracle_wins_vs_strong = 0
    strong_wins_vs_oracle = 0
    oracle_wins_vs_fb = 0
    fb_wins_vs_oracle = 0

    for ex in ds_hard.examples:
        st = ex.sealed_tables["T_ORACLE"].state
        p_or = oracle.predict(st, ex.policy_ast, ex.aliases, ex.option_map)
        p_cl, s_cl = closed_rh.predict_text(st, ex.q_spec_text, ex.aliases, ex.option_map)
        p_dv, s_dv = dev_rh.predict_text(st, ex.q_spec_text, ex.aliases, ex.option_map)
        p_fl, s_fl = full_rh.predict_text(st, ex.q_spec_text, ex.aliases, ex.option_map)
        p_fb, s_fb = full_fb.predict_text(st, ex.q_spec_text, ex.aliases, ex.option_map)
        p_ab = find_abstention_letter(ex.option_map)
        p_pr = majority_letter
        p_rn = ("A", "B", "C", "D", "E")[int(rng_rand.integers(0, 5))]

        sc_or = classify_prediction_outcome(pred_letter=p_or, parse_status="ORACLE_AST", truth_letter=ex.truth_output, option_map=ex.option_map)
        sc_cl = classify_prediction_outcome(pred_letter=p_cl, parse_status=s_cl, truth_letter=ex.truth_output, option_map=ex.option_map)
        sc_dv = classify_prediction_outcome(pred_letter=p_dv, parse_status=s_dv, truth_letter=ex.truth_output, option_map=ex.option_map)
        sc_fl = classify_prediction_outcome(pred_letter=p_fl, parse_status=s_fl, truth_letter=ex.truth_output, option_map=ex.option_map)
        sc_fb = classify_prediction_outcome(pred_letter=p_fb, parse_status=s_fb, truth_letter=ex.truth_output, option_map=ex.option_map)
        sc_ab = classify_prediction_outcome(pred_letter=p_ab, parse_status="POLICY_ABSTAIN", truth_letter=ex.truth_output, option_map=ex.option_map)
        sc_pr = classify_prediction_outcome(pred_letter=p_pr, parse_status="PRIOR_GUESS", truth_letter=ex.truth_output, option_map=ex.option_map)
        sc_rn = classify_prediction_outcome(pred_letter=p_rn, parse_status="RANDOM_GUESS", truth_letter=ex.truth_output, option_map=ex.option_map)

        if sc_or["correct"] and not sc_fl["correct"]:
            oracle_wins_vs_strong += 1
        elif sc_fl["correct"] and not sc_or["correct"]:
            strong_wins_vs_oracle += 1
        if sc_or["correct"] and not sc_fb["correct"]:
            oracle_wins_vs_fb += 1
        elif sc_fb["correct"] and not sc_or["correct"]:
            fb_wins_vs_oracle += 1

        per_example.append(
            {
                "example_id": ex.example_id,
                "task_family": ex.task_family,
                "g_rad": ex.g_rad,
                "snr_db": ex.snr_db,
                "is_abstain_gold": ex.is_abstain_gold,
                "oracle_ok": sc_or["correct"],
                "oracle_em2_ok": ex.oracle_em2_match,
                "oracle_b0_ok": ex.oracle_b0_match,
                "closed_rule_ok": sc_cl["correct"],
                "dev_only_strong_ok": sc_dv["correct"],
                "full_strong_ok": sc_fl["correct"],
                "full_strong_status": s_fl,
                "full_strong_abs_kind": sc_fl["abstention_kind"],
                "full_strong_fallback_ok": sc_fb["correct"],
                "full_strong_fallback_status": s_fb,
                "always_abstain_ok": sc_ab["correct"],
                "option_prior_ok": sc_pr["correct"],
                "random_uniform_ok": sc_rn["correct"],
            }
        )

    def _rate(rows: Sequence[dict[str, Any]], key: str) -> float:
        return float(sum(1 for r in rows if r[key]) / len(rows)) if rows else 0.0

    per_family = {
        fam: {
            "n": len([r for r in per_example if r["task_family"] == fam]),
            "oracle_acc": _rate([r for r in per_example if r["task_family"] == fam], "oracle_ok"),
            "closed_rule_acc": _rate([r for r in per_example if r["task_family"] == fam], "closed_rule_ok"),
            "full_strong_acc": _rate([r for r in per_example if r["task_family"] == fam], "full_strong_ok"),
            "full_strong_fallback_acc": _rate([r for r in per_example if r["task_family"] == fam], "full_strong_fallback_ok"),
            "always_abstain_acc": _rate([r for r in per_example if r["task_family"] == fam], "always_abstain_ok"),
            "parse_attempt_count": sum(
                1 for r in per_example if r["task_family"] == fam and r["full_strong_status"] != "UNPARSED_OPEN_SPEC"
            ),
        }
        for fam in TRACK1D_HARD_FAMILIES
    }

    # Anti-shortcut controls: POWER_68, NULL_68, WRONG_ROOT
    or_p68 = _audit_twin_controls(ds_hard.power_68_probes, lambda pr, st: (oracle.predict(st, pr.policy_ast, pr.aliases, pr.option_map), "ORACLE_AST"))
    or_n68 = _audit_twin_controls(ds_hard.null_68_probes, lambda pr, st: (oracle.predict(st, pr.policy_ast, pr.aliases, pr.option_map), "ORACLE_AST"))
    sr_p68 = _audit_twin_controls(ds_hard.power_68_probes, lambda pr, st: full_rh.predict_text(st, pr.q_spec_text, pr.aliases, pr.option_map))
    sr_n68 = _audit_twin_controls(ds_hard.null_68_probes, lambda pr, st: full_rh.predict_text(st, pr.q_spec_text, pr.aliases, pr.option_map))

    or_wr = _audit_wrong_root_controls(ds_hard.wrong_root_probes, lambda pr, st: (oracle.predict(st, pr.policy_ast, pr.aliases, pr.option_map), "ORACLE_AST"))
    sr_wr = _audit_wrong_root_controls(ds_hard.wrong_root_probes, lambda pr, st: full_rh.predict_text(st, pr.q_spec_text, pr.aliases, pr.option_map))
    # Stale prompt-memorizer canary MUST be caught 100% by wrong-root control!
    stale_wr = _audit_wrong_root_controls(ds_hard.wrong_root_probes, lambda pr, _st: (pr.original_truth, "STALE_MEMORIZER"))

    # Parse-abstain neutrality canary (ensure PARSE_ABSTAIN gets 0/n even on abstain-gold items)
    parse_abs_on_abs_gold = sum(
        1
        for ex in ds_hard.examples
        if ex.is_abstain_gold
        and classify_prediction_outcome(
            pred_letter=None,
            parse_status="UNPARSED_OPEN_SPEC",
            truth_letter=ex.truth_output,
            option_map=ex.option_map,
        )["correct"]
    )

    oracle_acc = _rate(per_example, "oracle_ok")
    closed_acc = _rate(per_example, "closed_rule_ok")
    dev_strong_acc = _rate(per_example, "dev_only_strong_ok")
    full_strong_acc = _rate(per_example, "full_strong_ok")
    full_fb_acc = _rate(per_example, "full_strong_fallback_ok")
    always_abs_acc = _rate(per_example, "always_abstain_ok")
    opt_prior_acc = _rate(per_example, "option_prior_ok")
    rand_acc = _rate(per_example, "random_uniform_ok")

    pooled_or_ctrl_viol = int(or_p68["strict_pair_violations"] + or_n68["strict_pair_violations"])
    pooled_or_ctrl_n = int(or_p68["n_probes"] + or_n68["n_probes"])
    pooled_sr_ctrl_viol = int(sr_p68["strict_pair_violations"] + sr_n68["strict_pair_violations"])
    pooled_sr_ctrl_n = int(sr_p68["n_probes"] + sr_n68["n_probes"])

    g4_rows = [r for r in per_example if r["g_rad"] > 0.0]
    g4_em2_acc = _rate(g4_rows, "oracle_em2_ok")
    g4_b0_acc = _rate(g4_rows, "oracle_b0_ok")

    gate_passed = bool(
        oracle_acc == ORACLE_REQUIRED_ACC
        and full_strong_acc < STRONG_RULE_MAX_ACC
        and dev_strong_acc < STRONG_RULE_MAX_ACC
        and closed_acc < STRONG_RULE_MAX_ACC
        and always_abs_acc <= ABSTAIN_GOLD_MAX_FRAC
        and parse_abs_on_abs_gold == 0
        and ds_hard.stats["abstain_gold_frac"] <= ABSTAIN_GOLD_MAX_FRAC
        and pooled_or_ctrl_viol == 0
        and pooled_sr_ctrl_viol == 0
        and or_p68["passed"]
        and or_n68["passed"]
        and sr_p68["passed"]
        and sr_n68["passed"]
        and or_wr["grounded_switch_rate"] == 1.0
        and or_wr["stale_original_rate"] == 0.0
        and stale_wr["stale_original_rate"] == 1.0
        and prose_complete_count == len(ds_hard.examples)
        and seal_ok_count == len(ds_hard.examples)
        and disjointness["all_disjoint"]
        and g4_em2_acc > g4_b0_acc
    )

    return {
        "spec_id": TRACK1D_HARD_SPEC_ID,
        "dataset_stats": ds_hard.stats,
        "disjointness_vs_stage22_track1d": disjointness,
        "integrity_checks": {
            "prose_complete_count": prose_complete_count,
            "seal_before_query_verified_count": seal_ok_count,
            "n_examples": len(ds_hard.examples),
            "parse_abstain_free_credit_on_abstain_gold": parse_abs_on_abs_gold,
        },
        "accuracy_table": {
            "oracle_semantic_interpreter": oracle_acc,
            "closed_dsl_rule_host": closed_acc,
            "strong_rule_dev_only_strict": dev_strong_acc,
            "strong_rule_full_strict": full_strong_acc,
            "strong_rule_full_with_heuristic_fallback": full_fb_acc,
            "always_abstain_baseline": always_abs_acc,
            "option_prior_baseline": opt_prior_acc,
            "random_uniform_baseline": rand_acc,
            "g4_cfo_oracle_em2_acc": g4_em2_acc,
            "g4_cfo_oracle_b0_acc": g4_b0_acc,
            "g4_cfo_em2_minus_b0": g4_em2_acc - g4_b0_acc,
        },
        "per_family_breakdown": per_family,
        "paired_mcnemar_oracle_vs_strong_rule": {
            "oracle_wins_vs_strict": oracle_wins_vs_strong,
            "strong_wins_vs_oracle_strict": strong_wins_vs_oracle,
            "p_1s_strict": exact_mcnemar_one_sided(oracle_wins_vs_strong, strong_wins_vs_oracle),
            "oracle_wins_vs_fallback": oracle_wins_vs_fb,
            "fallback_wins_vs_oracle": fb_wins_vs_oracle,
            "p_1s_fallback": exact_mcnemar_one_sided(oracle_wins_vs_fb, fb_wins_vs_oracle),
        },
        "controls": {
            "oracle_power_68": or_p68,
            "oracle_null_68": or_n68,
            "oracle_pooled_violations": pooled_or_ctrl_viol,
            "oracle_pooled_n": pooled_or_ctrl_n,
            "oracle_pooled_cp_upper_95_1s": clopper_pearson_upper_1s_95(pooled_or_ctrl_viol, pooled_or_ctrl_n),
            "strong_rule_power_68": sr_p68,
            "strong_rule_null_68": sr_n68,
            "strong_rule_pooled_violations": pooled_sr_ctrl_viol,
            "strong_rule_pooled_n": pooled_sr_ctrl_n,
            "strong_rule_pooled_cp_upper_95_1s": clopper_pearson_upper_1s_95(pooled_sr_ctrl_viol, pooled_sr_ctrl_n),
            "wrong_root_oracle": or_wr,
            "wrong_root_strong_rule": sr_wr,
            "wrong_root_stale_memorizer_canary": stale_wr,
        },
        "hard_suite_gate": {
            "strong_rule_max_acc": STRONG_RULE_MAX_ACC,
            "oracle_required_acc": ORACLE_REQUIRED_ACC,
            "llm_engineering_target_acc_note": LLM_ENGINEERING_TARGET_ACC,
            "is_conference_acceptance_gate": False,
            "strong_rule_strict_below_20": bool(full_strong_acc < STRONG_RULE_MAX_ACC),
            "strong_rule_fallback_below_20": bool(full_fb_acc < STRONG_RULE_MAX_ACC),
            "oracle_exact_100": bool(oracle_acc == ORACLE_REQUIRED_ACC),
            "zero_power_null_violations": bool(pooled_or_ctrl_viol == 0 and pooled_sr_ctrl_viol == 0),
            "wrong_root_canary_caught": bool(stale_wr["stale_original_rate"] == 1.0 and or_wr["grounded_switch_rate"] == 1.0),
            "passed": gate_passed,
        },
    }


def run_fairness_audit(out_path: Path | None = None) -> dict[str, Any]:
    """Execute complete Dot2API #58 Amendment #7 fairness audit across Track 1D & Track1D-Hard."""
    ds_v1 = generate_track1d_dataset()
    ds_hard = generate_track1d_hard_dataset()
    strong_rh = StrongRuleHost(profile="full_adversary", allow_heuristic_fallback=False)

    closed_dsl_sanity = _audit_closed_dsl(strong_rh, ds_v1)
    v1_leak_audit = _audit_stage22_track1d_leaks(ds_v1)
    hard_audit = _audit_track1d_hard(ds_hard)

    overall_passed = bool(
        closed_dsl_sanity["passed"]
        and hard_audit["hard_suite_gate"]["passed"]
    )
    report: dict[str, Any] = {
        "spec_id": SUITE_SPEC_ID,
        "amendment_addressed": "Dot2API #58 Amendment #7 (S5, Track 1D fairness, non-strawman RuleHost)",
        "epistemic_disclosure": {
            "closed_dsl_rule_host_is_strong_baseline": True,
            "closed_dsl_rule_host_acc": closed_dsl_sanity["accuracy"],
            "thresholds_are_engineering_targets_not_acceptance_gates": True,
            "identical_evidence_enforced": True,
            "identical_abstention_contract_enforced": True,
            "zero_llm_extra_data_or_budget": True,
            "zero_network_gpu_or_blind64_access": True,
        },
        "closed_dsl_sanity_strong_rule_host": closed_dsl_sanity,
        "stage22_track1d_n128_leak_audit": v1_leak_audit,
        "track1d_hard_audit": hard_audit,
        "overall_passed": overall_passed,
    }
    if out_path is not None:
        _write_json_lf(out_path, report)
    return report


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run StrongRuleHost fairness audit & Track1D-Hard evaluation")
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent / "fairness_audit_report.json",
    )
    args = parser.parse_args(argv)
    report = run_fairness_audit(out_path=args.out)
    summary = {
        "overall_passed": report["overall_passed"],
        "closed_dsl_acc": report["closed_dsl_sanity_strong_rule_host"]["accuracy"],
        "v1_n128_leak_count": report["stage22_track1d_n128_leak_audit"]["leak_to_strong_rule_count"],
        "v1_n128_full_strong_acc": report["stage22_track1d_n128_leak_audit"]["full_strong_rule_all128_acc"],
        "v1_n128_dev_only_heldout_acc": report["stage22_track1d_n128_leak_audit"]["dev_only_strong_rule_heldout64_acc"],
        "hard_n": report["track1d_hard_audit"]["dataset_stats"]["n_examples"],
        "hard_oracle_acc": report["track1d_hard_audit"]["accuracy_table"]["oracle_semantic_interpreter"],
        "hard_strong_strict_acc": report["track1d_hard_audit"]["accuracy_table"]["strong_rule_full_strict"],
        "hard_strong_fallback_acc": report["track1d_hard_audit"]["accuracy_table"]["strong_rule_full_with_heuristic_fallback"],
        "hard_always_abstain_acc": report["track1d_hard_audit"]["accuracy_table"]["always_abstain_baseline"],
        "hard_ctrl_oracle_viol": report["track1d_hard_audit"]["controls"]["oracle_pooled_violations"],
        "hard_wrong_root_switch": report["track1d_hard_audit"]["controls"]["wrong_root_oracle"]["grounded_switch_rate"],
        "hard_gate_passed": report["track1d_hard_audit"]["hard_suite_gate"]["passed"],
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0 if report["overall_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())


__all__ = [
    "AdversaryProfile",
    "StrongRuleHost",
    "clopper_pearson_upper_1s_95",
    "exact_mcnemar_one_sided",
    "run_fairness_audit",
]
