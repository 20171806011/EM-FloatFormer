"""Stage 12 Pilot Locked 8-Condition + OOD Challenge Set & Train Interventions (Feature F3).

Generates and locks:
  1. ``locked_challenge_set/challenge_set.jsonl``:
       ``groups_per_primitive`` (default 32, >= 32 per OR R2) non-overlapping source
       ``record_id`` groups per primitive (``P1, P2, P3``) x 8 fixed conditions
       (``1_orig``, ``2_w_flip``, ``3_w_preserve``, ``4_coeff_flip``,
       ``5_thresh_dir_flip``, ``6_paraphrase``, ``7_symm_perm``, ``8_ood_template``).
  2. ``locked_challenge_set/shortcut_precheck_report.json``:
       Offline verification that constant-threshold ``1.23`` shortcut gets ``0/32``
       pair accuracy on ``(1) vs (5)`` for ``P1`` and ``P3``, and support-only
       equal-weight shortcut gets ``0/32`` pair accuracy on ``(1) vs (4)`` for
       ``P1``, ``P2``, and ``P3``, plus per-(primitive, condition) min margins
       and ``P3`` ``SAFE/OLD`` + opposite-window counts.
  3. ``locked_challenge_set/manifest.json``:
       SHA-256 digests, seeds, group counts, thresholds, and template registry.
  4. ``generate_train_interventions(train_rows, seed=12002)``:
       2,048 paired interventions derived strictly from ``train_atomic.jsonl``
       with ZERO dev/challenge leakage and ZERO Condition (8) OOD templates,
       OOD 3-decimal ``*`` formatting, or unseen OOD supports.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from research.stage10.common import contracts  # noqa: E402
from research.stage12_pilot import data_loader as dl  # noqa: E402

# ---------------------------------------------------------------------------
# Frozen Challenge-Set Constants & Templates
# ---------------------------------------------------------------------------

CONDITIONS: tuple[str, ...] = (
    "1_orig",
    "2_w_flip",
    "3_w_preserve",
    "4_coeff_flip",
    "5_thresh_dir_flip",
    "6_paraphrase",
    "7_symm_perm",
    "8_ood_template",
)

PARAPHRASE_TEMPLATES: dict[str, tuple[str, ...]] = {
    "P1": (
        "Inspect {p_assign} on the {win} branch: return HI/YES when normalized amplitude is at least {tau_str}, otherwise LO/NO.",
        "For waveform {p_assign}, test whether the {win} channel amplitude reaches {tau_str} or higher.",
        "Measure normalized amplitude of {p_assign} under {win} and judge if it meets threshold {tau_str}.",
    ),
    "P2": (
        "Between {a_assign} and {b_assign} on the {win} branch, choose the probe with greater normalized power.",
        "Given {a_assign} and {b_assign}, decide which waveform delivers higher power on {win}.",
        "Assess normalized power on {win} for {a_assign} versus {b_assign}; output the stronger probe.",
    ),
    "P3": (
        "Check trust status to choose SAFE if update_accepted else OLD, then test whether {p_assign} has amplitude >= {tau_str}.",
        "Select the trusted channel (SAFE when accepted, OLD on fallback) for {p_assign} and verify amplitude meets {tau_str}.",
        "Using safety-gate fallback (OLD unless update accepted -> SAFE), determine if {p_assign} achieves normalized amplitude >= {tau_str}.",
    ),
}

P2_WEAKER_DIR_FLIP_TEMPLATES: tuple[str, ...] = (
    "Compare normalized output power of {a_assign} vs {b_assign} on {win}. Pick weaker.",
    "Evaluate {a_assign} vs {b_assign} on {win} window; report the lower-power probe.",
    "On {win} channel, identify the probe with lower normalized power between {a_assign} and {b_assign}.",
)

OOD_TEMPLATES: dict[str, Any] = {
    "P1": (
        "Channel-window diagnostic ({win}): measure P={expr}; confirm if normalized amplitude >= {tau:.3f}.",
        "Branch {win} amplitude screening: waveform P={expr} against cutoff {tau:.3f} (report HI/YES if met).",
        "Diagnostic probe readout on {win} channel: P={expr}. Does normalized magnitude attain {tau:.3f}?",
    ),
    "P2_stronger": (
        "Contrast normalized output power on the {win} branch for A={a_expr} against B={b_expr}; designate the dominant probe.",
        "Branch {win} duel: A={a_expr} vs B={b_expr}. Select the probe yielding maximum normalized power.",
        "Power ranking on {win} channel between A={a_expr} and B={b_expr}: identify the stronger candidate.",
    ),
    "P2_weaker": (
        "Contrast normalized output power on the {win} branch for A={a_expr} against B={b_expr}; designate the weaker probe.",
        "Branch {win} duel: A={a_expr} vs B={b_expr}. Select the probe yielding minimum normalized power.",
        "Power ranking on {win} channel between A={a_expr} and B={b_expr}: identify the lower candidate.",
    ),
    "P3": (
        "Trust-gated amplitude audit: inspect P={expr} under SAFE when update_accepted holds, otherwise OLD; verify whether normalized amplitude >= {tau:.3f}.",
        "Safety-gate verification for P={expr}: route to SAFE if accepted else OLD, then check normalized amplitude >= {tau:.3f}.",
        "Conditional channel audit (SAFE on accepted update, fallback OLD): test P={expr} against threshold {tau:.3f}.",
    ),
}

OOD_UNSEEN_SUPPORTS: tuple[tuple[int, ...], ...] = (
    (0, 3, 6),
    (1, 4, 7),
    (2, 3, 5),
    (0, 4, 5),
    (0, 3),
    (3, 7),
    (4, 6),
    (0, 4, 7),
)

# Exact 14 2-mode supports present in train_atomic.jsonl / dev_atomic.jsonl.
# Complement in C({1..7}, 2) is the 7 missing pairs {(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7)},
# which includes 2-mode OOD supports (3,7) and (4,6).
TRAIN_SUPPORTS: tuple[tuple[int, int], ...] = (
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
    (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
    (5, 6), (5, 7), (6, 7),
)
_TRAIN_SUPPORTS_SET: frozenset[tuple[int, int]] = frozenset(TRAIN_SUPPORTS)
_TRAIN_SAFE_EXCLUDED_SUPPORTS: frozenset[tuple[int, ...]] = (
    frozenset(OOD_UNSEEN_SUPPORTS)
    | frozenset({(3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)})
)

TRAIN_INTERVENTION_PARAPHRASES: dict[str, tuple[str, ...]] = {
    "P1": (
        "Evaluate {p_assign} on {win}: report HI/YES if amp >= {tau_str}, else LO/NO.",
        "Probe {p_assign}. Check if {win} response amplitude meets or exceeds {tau_str}.",
        "{p_assign}. On {win} window, is normalized amp >= {tau_str}? Output S1 and ANS.",
    ),
    "P2": (
        "{a_assign}, {b_assign}. Report the higher-power probe on the {win} channel.",
        "{a_assign}; {b_assign}. On {win} window, which waveform has higher normalized power?",
        "Compare normalized output power of {a_assign} vs {b_assign} on {win}. Pick stronger.",
    ),
    "P3": (
        "Probe {p_assign}. Pick trusted window (SAFE if accepted, OLD on fallback); verify amp >= {tau_str}.",
        "{p_assign}. Select SAFE if update trusted else OLD; then test amp >= {tau_str} on selected window.",
        "Gate {p_assign} by trust status (SAFE/OLD) and check if selected window amp >= {tau_str}.",
    ),
}

_THRESH_CANDIDATE_GRID: tuple[float, ...] = (
    0.40, 0.55, 0.70, 0.85, 1.00, 1.45, 1.60, 1.75, 1.90, 2.10,
)
_COEFF_RATIO_PAIRS: tuple[tuple[float, float], ...] = (
    (1.25, 0.15),
    (1.18, 0.16),
    (1.32, 0.18),
    (1.40, 0.12),
)
_FLOAT_TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_])(\d+\.\d+)(?![A-Za-z0-9_])")
_RESIDUAL_THRESH_RE = re.compile(r"(?<![A-Za-z0-9_])(\d+\.\d+)(?![A-Za-z0-9_])")


# ---------------------------------------------------------------------------
# Quantized Exact Oracle Evaluator & Waveform Formatting Helpers
# ---------------------------------------------------------------------------


def _norm_power(w_diag: np.ndarray, v: np.ndarray) -> float:
    denom = float(np.vdot(v, v).real)
    if denom <= 0.0:
        return 0.0
    wv = w_diag * v
    return float(np.vdot(wv, wv).real) / denom


def _norm_amp(w_diag: np.ndarray, v: np.ndarray) -> float:
    return math.sqrt(max(0.0, _norm_power(w_diag, v)))


def _detect_window_choice(res_low: str) -> str:
    has_safe = bool(re.search(r"\bsafe\b", res_low))
    has_old = bool(re.search(r"\bold\b", res_low))
    if has_safe and not has_old:
        return "safe"
    if has_old and not has_safe:
        return "old"
    if has_safe and has_old:
        pos_safe = re.search(r"\bsafe\b", res_low).start()  # type: ignore[union-attr]
        pos_old = re.search(r"\bold\b", res_low).start()  # type: ignore[union-attr]
        return "safe" if pos_safe < pos_old else "old"
    return "old"


def evaluate_quantized_atomic(prompt: str, packet_hex: str) -> dict[str, Any]:
    """Evaluate exact ground truth & margin strictly on decoded quantized packet (QUANT_SCALE=32.0)."""
    unp = dl.unpack_packet_hex(packet_hex)
    w_old = unp["q_old"]
    w_safe = unp["q_safe"]
    trusted = bool(unp["flags"]["update_accepted"])
    waves, residual = dl.extract_named_waveforms_and_residual(prompt)
    res_low = residual.lower()
    float_tokens = _RESIDUAL_THRESH_RE.findall(residual)

    if "A" in waves and "B" in waves and "C" not in waves and len(float_tokens) == 0:
        win = _detect_window_choice(res_low)
        want_weaker = bool(re.search(r"\b(?:weaker|lower|smaller|minimum|min)\b", res_low))
        p_a_old = _norm_power(w_old, waves["A"])
        p_b_old = _norm_power(w_old, waves["B"])
        p_a_safe = _norm_power(w_safe, waves["A"])
        p_b_safe = _norm_power(w_safe, waves["B"])

        if want_weaker:
            ans_old = "A" if p_a_old <= p_b_old else "B"
            ans_safe = "A" if p_a_safe <= p_b_safe else "B"
        else:
            ans_old = "A" if p_a_old >= p_b_old else "B"
            ans_safe = "A" if p_a_safe >= p_b_safe else "B"

        pick = ans_safe if win == "safe" else ans_old
        margin = abs(p_a_safe - p_b_safe) if win == "safe" else abs(p_a_old - p_b_old)
        opp_min_margin = min(abs(p_a_old - p_b_old), abs(p_a_safe - p_b_safe))
        return {
            "primitive": "P2",
            "target": f"S1:{pick} ANS:{pick}",
            "margin": float(margin),
            "active_window": win,
            "direction": "weaker" if want_weaker else "stronger",
            "threshold": None,
            "threshold_str": None,
            "opp_window_answer": (ans_old != ans_safe),
            "opp_window_min_margin": float(opp_min_margin),
            "waves": waves,
            "residual": residual,
        }

    probe_key = "P" if "P" in waves else "A"
    v = waves[probe_key]
    thresh_str = float_tokens[-1]
    thresh = float(thresh_str)
    amp_old = _norm_amp(w_old, v)
    amp_safe = _norm_amp(w_safe, v)
    ans_old = "YES" if amp_old >= thresh else "NO"
    ans_safe = "YES" if amp_safe >= thresh else "NO"
    opp_win = (ans_old != ans_safe)
    opp_min_margin = min(abs(amp_old - thresh), abs(amp_safe - thresh))

    is_trust = bool(
        re.search(r"\b(?:trust|trusted|fallback|accepted|safety\s+gat|gate|update_accepted)\b", res_low)
        or (bool(re.search(r"\bsafe\b", res_low)) and bool(re.search(r"\bold\b", res_low)))
    )
    if is_trust:
        s1 = "SAFE" if trusted else "OLD"
        ans = ans_safe if trusted else ans_old
        margin = abs(amp_safe - thresh) if trusted else abs(amp_old - thresh)
        return {
            "primitive": "P3",
            "target": f"S1:{s1} ANS:{ans}",
            "margin": float(margin),
            "active_window": "safe" if trusted else "old",
            "direction": "ge",
            "threshold": thresh,
            "threshold_str": thresh_str,
            "opp_window_answer": opp_win,
            "opp_window_min_margin": float(opp_min_margin),
            "waves": waves,
            "residual": residual,
        }

    win = _detect_window_choice(res_low)
    amp_act = amp_safe if win == "safe" else amp_old
    out = "S1:HI ANS:YES" if amp_act >= thresh else "S1:LO ANS:NO"
    return {
        "primitive": "P1",
        "target": out,
        "margin": float(abs(amp_act - thresh)),
        "active_window": win,
        "direction": "ge",
        "threshold": thresh,
        "threshold_str": thresh_str,
        "opp_window_answer": opp_win,
        "opp_window_min_margin": float(opp_min_margin),
        "waves": waves,
        "residual": residual,
    }


def _extract_assign_spans(prompt: str) -> dict[str, tuple[int, int, str]]:
    """Return mapping name -> (full_start, full_end, expr_text) for [PABC]=... in prompt."""
    out: dict[str, tuple[int, int, str]] = {}
    pat = re.compile(
        r"\b(?P<name>[PABC])\s*=\s*"
        r"(?P<expr>[+-]?\s*\d+(?:\.\d+)?\s*\*?\s*i?\s*e[0-7]"
        r"(?:\s*[+-]\s*\d+(?:\.\d+)?\s*\*?\s*i?\s*e[0-7])*)"
    )
    for m in pat.finditer(prompt):
        out[m.group("name")] = (m.start(), m.end(), m.group("expr"))
    return out


def _format_atomic_expr(
    vec: np.ndarray,
    *,
    order: Sequence[int] | None = None,
    decimals: int = 2,
    explicit_mul: bool = False,
    leading_plus: bool = False,
) -> str:
    indices = list(order) if order is not None else [j for j in range(8) if abs(vec[j]) > 1e-12]
    parts: list[str] = []
    mul = "*" if explicit_mul else ""
    for pos, j in enumerate(indices):
        c = vec[j]
        if abs(c) <= 1e-12:
            continue
        if abs(c.imag) > abs(c.real):
            val = float(c.imag)
            unit = f"{mul}ie{j}"
        else:
            val = float(c.real)
            unit = f"{mul}e{j}"
        sign = "-" if val < 0 else ("+" if (pos > 0 or leading_plus) else "")
        parts.append(f"{sign}{abs(val):.{decimals}f}{unit}")
    return "".join(parts)


def _replace_assign_exprs(prompt: str, replacements: Mapping[str, str]) -> str:
    spans = _extract_assign_spans(prompt)
    items = sorted(spans.items(), key=lambda kv: kv[1][0])
    pieces: list[str] = []
    cursor = 0
    for name, (s0, s1, _expr) in items:
        pieces.append(prompt[cursor:s0])
        if name in replacements:
            pieces.append(f"{name}={replacements[name]}")
        else:
            pieces.append(prompt[s0:s1])
        cursor = s1
    pieces.append(prompt[cursor:])
    return "".join(pieces)


def _replace_last_threshold(prompt: str, new_thresh_str: str) -> str:
    spans = _extract_assign_spans(prompt)
    assign_ranges = [(s0, s1) for (_name, (s0, s1, _e)) in spans.items()]
    matches = []
    for m in _FLOAT_TOKEN_RE.finditer(prompt):
        inside = any(s0 <= m.start() and m.end() <= s1 for (s0, s1) in assign_ranges)
        if not inside:
            matches.append(m)
    if not matches:
        raise ValueError(f"No threshold float found outside assignments in {prompt!r}")
    last = matches[-1]
    return prompt[: last.start()] + new_thresh_str + prompt[last.end() :]


def _support_indices(vec: np.ndarray) -> tuple[int, ...]:
    return tuple(j for j in range(8) if abs(vec[j]) > 1e-12)


def _mode_powers(packet_hex: str, window: str) -> np.ndarray:
    unp = dl.unpack_packet_hex(packet_hex)
    w = unp["q_safe"] if window == "safe" else unp["q_old"]
    return (w.real * w.real + w.imag * w.imag).astype(np.float64)


def _check_prompt_hygiene(primitive: str, prompt: str) -> None:
    low = prompt.lower()
    if primitive in ("P1", "P2"):
        has_safe = bool(re.search(r"\bsafe\b", low))
        has_old = bool(re.search(r"\bold\b", low))
        if has_safe and has_old:
            raise AssertionError(f"{primitive} prompt contains BOTH 'safe' and 'old': {prompt!r}")
    if primitive == "P2":
        _, residual = dl.extract_named_waveforms_and_residual(prompt)
        extra_floats = _FLOAT_TOKEN_RE.findall(residual)
        if extra_floats:
            raise AssertionError(f"P2 prompt contains non-waveform float(s) {extra_floats}: {prompt!r}")


# ---------------------------------------------------------------------------
# Group Selection & Challenge Set Generator (F3)
# ---------------------------------------------------------------------------


def _assert_zero_train_dev_overlap(
    train_rows: Sequence[Mapping[str, Any]],
    dev_rows: Sequence[Mapping[str, Any]],
) -> None:
    tr_rec = {str(r["record_id"]) for r in train_rows}
    dv_rec = {str(r["record_id"]) for r in dev_rows}
    if tr_rec & dv_rec:
        raise ValueError(f"Train/dev record_id overlap detected: {len(tr_rec & dv_rec)}")

    tr_pkt = {str(r["packet_hex"]) for r in train_rows}
    dv_pkt = {str(r["packet_hex"]) for r in dev_rows}
    if tr_pkt & dv_pkt:
        raise ValueError(f"Train/dev packet_hex overlap detected: {len(tr_pkt & dv_pkt)}")

    tr_w = {str(r["packet_hex"])[:64] for r in train_rows}
    dv_w = {str(r["packet_hex"])[:64] for r in dev_rows}
    if tr_w & dv_w:
        raise ValueError(f"Train/dev W-bytes (0..31) overlap detected: {len(tr_w & dv_w)}")

    tr_pr = {str(r["prompt"]) for r in train_rows}
    dv_pr = {str(r["prompt"]) for r in dev_rows}
    if tr_pr & dv_pr:
        raise ValueError(f"Train/dev prompt overlap detected: {len(tr_pr & dv_pr)}")


def _select_stratified_groups(
    dev_rows: Sequence[Mapping[str, Any]],
    groups_per_primitive: int,
    rng: np.random.Generator,
) -> tuple[dict[str, list[dict[str, Any]]], list[dict[str, Any]]]:
    if groups_per_primitive < 1:
        raise ValueError(f"groups_per_primitive must be >= 1, got {groups_per_primitive}")

    # Verify uniqueness of record_id across dev_rows
    seen_rec: set[str] = set()
    for r in dev_rows:
        rid = str(r["record_id"])
        if rid in seen_rec:
            raise ValueError(f"Duplicate dev record_id: {rid}")
        seen_rec.add(rid)

    eligible: dict[str, dict[tuple[str, str], list[dict[str, Any]]]] = {
        "P1": {("old", "S1:LO ANS:NO"): [], ("safe", "S1:LO ANS:NO"): [], ("old", "S1:HI ANS:YES"): [], ("safe", "S1:HI ANS:YES"): []},
        "P2": {("old", "S1:A ANS:A"): [], ("old", "S1:B ANS:B"): [], ("safe", "S1:A ANS:A"): [], ("safe", "S1:B ANS:B"): []},
        "P3": {("old", "S1:OLD ANS:NO"): [], ("old", "S1:OLD ANS:YES"): [], ("safe", "S1:SAFE ANS:NO"): [], ("safe", "S1:SAFE ANS:YES"): []},
    }

    for r in sorted(dev_rows, key=lambda x: str(x["record_id"])):
        prim = str(r["primitive"]).upper()
        ev = evaluate_quantized_atomic(str(r["prompt"]), str(r["packet_hex"]))
        if ev["primitive"] != prim or ev["target"] != str(r["target"]):
            raise ValueError(f"Dev row {r['example_id']} quantized oracle mismatch: {ev['target']} vs {r['target']}")

        win = ev["active_window"]
        tgt = ev["target"]
        if prim in ("P1", "P3"):
            v = ev["waves"]["P"]
            supp = _support_indices(v)
            m_act = _mode_powers(str(r["packet_hex"]), win)
            a_min = math.sqrt(float(min(m_act[j] for j in supp)))
            a_max = math.sqrt(float(max(m_act[j] for j in supp)))
            tau = float(ev["threshold"])
            if not (a_min <= tau - 0.05 and a_max >= tau + 0.05):
                continue
            if prim == "P3" and win == "safe":
                if not ev["opp_window_answer"] or ev["margin"] < 0.05:
                    continue
            eligible[prim][(win, tgt)].append(dict(r))
        elif prim == "P2":
            m_act = _mode_powers(str(r["packet_hex"]), win)
            supp_a = _support_indices(ev["waves"]["A"])
            supp_b = _support_indices(ev["waves"]["B"])
            if tgt == "S1:A ANS:A":
                supp_win, supp_los = supp_a, supp_b
            else:
                supp_win, supp_los = supp_b, supp_a
            min_win = min(m_act[j] for j in supp_win)
            max_los = max(m_act[j] for j in supp_los)
            if (max_los - min_win) < 0.25:
                continue
            eligible[prim][(win, tgt)].append(dict(r))

    total_p1 = sum(len(v) for v in eligible["P1"].values())
    total_p2 = sum(len(v) for v in eligible["P2"].values())
    total_p3 = sum(len(v) for v in eligible["P3"].values())
    if groups_per_primitive > min(total_p1, total_p2, total_p3):
        raise ValueError(
            f"Requested groups_per_primitive={groups_per_primitive} exceeds feasible dev strata "
            f"(P1={total_p1}, P2={total_p2}, P3={total_p3})"
        )

    # Exact canonical quotas for groups_per_primitive == 32; proportional for others
    if groups_per_primitive == 32:
        quotas = {
            "P1": {("old", "S1:LO ANS:NO"): 5, ("safe", "S1:LO ANS:NO"): 4, ("old", "S1:HI ANS:YES"): 12, ("safe", "S1:HI ANS:YES"): 11},
            "P2": {("old", "S1:A ANS:A"): 8, ("old", "S1:B ANS:B"): 8, ("safe", "S1:A ANS:A"): 8, ("safe", "S1:B ANS:B"): 8},
            "P3": {("old", "S1:OLD ANS:NO"): 5, ("old", "S1:OLD ANS:YES"): 11, ("safe", "S1:SAFE ANS:NO"): 7, ("safe", "S1:SAFE ANS:YES"): 9},
        }
    else:
        quotas = {}
        for prim, buckets in eligible.items():
            keys = list(buckets.keys())
            avail = {k: len(buckets[k]) for k in keys}
            taken = {k: 0 for k in keys}
            # Round-robin proportional fill within available capacity
            rem = groups_per_primitive
            while rem > 0:
                progressed = False
                for k in keys:
                    if rem == 0:
                        break
                    if taken[k] < avail[k]:
                        taken[k] += 1
                        rem -= 1
                        progressed = True
                if not progressed:
                    raise ValueError(f"Insufficient eligible groups for {prim}")
            quotas[prim] = taken

    selected: dict[str, list[dict[str, Any]]] = {"P1": [], "P2": [], "P3": []}
    selected_ids: set[str] = set()
    for prim in ("P1", "P2", "P3"):
        for k, q_cnt in quotas[prim].items():
            pool = list(eligible[prim][k])
            if len(pool) < q_cnt:
                raise ValueError(f"Insufficient eligible rows in {prim} {k}: need {q_cnt}, have {len(pool)}")
            perm = rng.permutation(len(pool))
            chosen = [pool[int(idx)] for idx in perm[:q_cnt]]
            for c in chosen:
                selected[prim].append(c)
                selected_ids.add(str(c["record_id"]))
        # Deterministic interleaving order
        order = rng.permutation(len(selected[prim]))
        selected[prim] = [selected[prim][int(i)] for i in order]

    unused_dev = [dict(r) for r in sorted(dev_rows, key=lambda x: str(x["record_id"])) if str(r["record_id"]) not in selected_ids]
    return selected, unused_dev


def _pick_donor_packet(
    receiver_row: Mapping[str, Any],
    unused_pool: Sequence[Mapping[str, Any]],
    donor_counts: Counter[str],
    rng: np.random.Generator,
    *,
    want_flip: bool,
    exclude_donor_id: str | None = None,
) -> tuple[str, str, dict[str, Any]]:
    """Select an unused_dev donor replacing bytes 0..31 while preserving receiver bytes 32..33."""
    prim = str(receiver_row["primitive"]).upper()
    orig_target = str(receiver_row["target"])
    recv_prompt = str(receiver_row["prompt"])
    recv_flags_hex = str(receiver_row["packet_hex"])[64:68]
    min_margin = 0.08 if prim in ("P1", "P3") else 0.10

    candidates: list[tuple[int, float, str, str, dict[str, Any]]] = []
    for donor in unused_pool:
        did = str(donor["record_id"])
        if exclude_donor_id is not None and did == exclude_donor_id:
            continue
        cand_hex = str(donor["packet_hex"])[:64] + recv_flags_hex
        ev = evaluate_quantized_atomic(recv_prompt, cand_hex)
        flipped = (ev["target"] != orig_target)
        if flipped != want_flip:
            continue
        if ev["margin"] < min_margin:
            continue
        if prim == "P3":
            if not ev["opp_window_answer"] or ev["opp_window_min_margin"] < 0.08:
                continue
        candidates.append((donor_counts[did], float(rng.random()), did, cand_hex, ev))

    if not candidates:
        raise ValueError(
            f"No valid {'W-flip' if want_flip else 'W-preserve'} donor in unused_dev for "
            f"{receiver_row['example_id']} ({prim})"
        )
    candidates.sort(key=lambda x: (x[0], x[1]))
    _cnt, _tie, did, cand_hex, ev = candidates[0]
    donor_counts[did] += 1
    return did, cand_hex, ev


def _build_coeff_flip_prompt(
    orig_row: Mapping[str, Any],
    orig_ev: Mapping[str, Any],
    ratio_idx: int,
) -> tuple[str, dict[str, Any]]:
    prim = str(orig_row["primitive"]).upper()
    orig_prompt = str(orig_row["prompt"])
    pkt_hex = str(orig_row["packet_hex"])
    orig_target = str(orig_row["target"])
    win = str(orig_ev["active_window"])
    m_act = _mode_powers(pkt_hex, win)
    ratio_schedule = list(_COEFF_RATIO_PAIRS) + [(1.50, 0.05), (1.80, 0.02)]

    if prim in ("P1", "P3"):
        v_orig = orig_ev["waves"]["P"]
        supp = _support_indices(v_orig)
        assert len(supp) == 2
        j_lo, j_hi = (supp[0], supp[1]) if m_act[supp[0]] <= m_act[supp[1]] else (supp[1], supp[0])
        want_yes = orig_target.endswith("ANS:NO")
        dom_j, sub_j = (j_hi, j_lo) if want_yes else (j_lo, j_hi)

        for offset in range(len(ratio_schedule)):
            c_dom, c_sub = ratio_schedule[(ratio_idx + offset) % len(ratio_schedule)]
            v_new = np.zeros(8, dtype=np.complex128)
            for j, mag in ((dom_j, c_dom), (sub_j, c_sub)):
                orig_c = v_orig[j]
                if abs(orig_c.imag) > abs(orig_c.real):
                    sgn = -1.0 if orig_c.imag < 0 else 1.0
                    v_new[j] = 1j * sgn * mag
                else:
                    sgn = -1.0 if orig_c.real < 0 else 1.0
                    v_new[j] = sgn * mag
            expr = _format_atomic_expr(v_new, order=sorted(supp), decimals=2)
            cand_prompt = _replace_assign_exprs(orig_prompt, {"P": expr})
            ev = evaluate_quantized_atomic(cand_prompt, pkt_hex)
            if ev["target"] != orig_target and ev["margin"] >= 0.05:
                return cand_prompt, ev
        raise ValueError(f"Failed coeff_flip for {orig_row['example_id']}")

    # P2
    va_orig = orig_ev["waves"]["A"]
    vb_orig = orig_ev["waves"]["B"]
    supp_a = _support_indices(va_orig)
    supp_b = _support_indices(vb_orig)
    a_lo, a_hi = (supp_a[0], supp_a[1]) if m_act[supp_a[0]] <= m_act[supp_a[1]] else (supp_a[1], supp_a[0])
    b_lo, b_hi = (supp_b[0], supp_b[1]) if m_act[supp_b[0]] <= m_act[supp_b[1]] else (supp_b[1], supp_b[0])

    if orig_target == "S1:A ANS:A":
        dom_a, sub_a = a_lo, a_hi
        dom_b, sub_b = b_hi, b_lo
    else:
        dom_a, sub_a = a_hi, a_lo
        dom_b, sub_b = b_lo, b_hi

    for offset in range(len(ratio_schedule)):
        c_dom, c_sub = ratio_schedule[(ratio_idx + offset) % len(ratio_schedule)]
        va_new = np.zeros(8, dtype=np.complex128)
        vb_new = np.zeros(8, dtype=np.complex128)
        for v_src, v_dst, dj, sj in ((va_orig, va_new, dom_a, sub_a), (vb_orig, vb_new, dom_b, sub_b)):
            for j, mag in ((dj, c_dom), (sj, c_sub)):
                oc = v_src[j]
                if abs(oc.imag) > abs(oc.real):
                    v_dst[j] = 1j * (-1.0 if oc.imag < 0 else 1.0) * mag
                else:
                    v_dst[j] = (-1.0 if oc.real < 0 else 1.0) * mag
        expr_a = _format_atomic_expr(va_new, order=sorted(supp_a), decimals=2)
        expr_b = _format_atomic_expr(vb_new, order=sorted(supp_b), decimals=2)
        cand_prompt = _replace_assign_exprs(orig_prompt, {"A": expr_a, "B": expr_b})
        ev = evaluate_quantized_atomic(cand_prompt, pkt_hex)
        if ev["target"] != orig_target and ev["margin"] >= 0.10:
            return cand_prompt, ev
    raise ValueError(f"Failed P2 coeff_flip for {orig_row['example_id']}")


def _build_thresh_dir_flip_prompt(
    orig_row: Mapping[str, Any],
    orig_ev: Mapping[str, Any],
    g_idx: int,
    used_thresh_counts: Counter[str],
) -> tuple[str, dict[str, Any]]:
    prim = str(orig_row["primitive"]).upper()
    orig_prompt = str(orig_row["prompt"])
    pkt_hex = str(orig_row["packet_hex"])
    orig_target = str(orig_row["target"])

    if prim in ("P1", "P3"):
        w = dl.unpack_packet_hex(pkt_hex)["q_safe" if orig_ev["active_window"] == "safe" else "q_old"]
        amp = _norm_amp(w, orig_ev["waves"]["P"])
        want_yes = orig_target.endswith("ANS:NO")
        candidates: list[tuple[int, float, str]] = []
        for tau in _THRESH_CANDIDATE_GRID:
            if want_yes and tau <= amp - 0.12:
                candidates.append((used_thresh_counts[f"{tau:.2f}"], abs(amp - tau), f"{tau:.2f}"))
            elif (not want_yes) and tau >= amp + 0.12:
                candidates.append((used_thresh_counts[f"{tau:.2f}"], abs(amp - tau), f"{tau:.2f}"))
        if candidates:
            # Prefer shared grid values that still give crisp margin (>= 0.12)
            candidates.sort(key=lambda x: (x[0], x[1]))
            tau_str = candidates[0][2]
        else:
            tau_val = max(0.12, round(amp - 0.18, 2)) if want_yes else round(amp + 0.18, 2)
            tau_str = f"{tau_val:.2f}"
        cand_prompt = _replace_last_threshold(orig_prompt, tau_str)
        ev = evaluate_quantized_atomic(cand_prompt, pkt_hex)
        if ev["target"] == orig_target or ev["margin"] < 0.10:
            tau_val = max(0.12, round(amp - 0.20, 2)) if want_yes else round(amp + 0.20, 2)
            tau_str = f"{tau_val:.2f}"
            cand_prompt = _replace_last_threshold(orig_prompt, tau_str)
            ev = evaluate_quantized_atomic(cand_prompt, pkt_hex)
        if ev["target"] == orig_target or ev["margin"] < 0.10:
            raise ValueError(f"Failed thresh_flip for {orig_row['example_id']}")
        used_thresh_counts[tau_str] += 1
        return cand_prompt, ev

    # P2 direction flip
    spans = _extract_assign_spans(orig_prompt)
    a_assign = f"A={spans['A'][2]}"
    b_assign = f"B={spans['B'][2]}"
    tpl = P2_WEAKER_DIR_FLIP_TEMPLATES[g_idx % len(P2_WEAKER_DIR_FLIP_TEMPLATES)]
    cand_prompt = tpl.format(a_assign=a_assign, b_assign=b_assign, win=orig_ev["active_window"])
    ev = evaluate_quantized_atomic(cand_prompt, pkt_hex)
    if ev["target"] == orig_target or ev["margin"] < 0.10:
        raise ValueError(f"Failed P2 dir_flip for {orig_row['example_id']}")
    return cand_prompt, ev


def _build_paraphrase_prompt(
    orig_row: Mapping[str, Any],
    orig_ev: Mapping[str, Any],
    g_idx: int,
) -> tuple[str, dict[str, Any]]:
    prim = str(orig_row["primitive"]).upper()
    orig_prompt = str(orig_row["prompt"])
    pkt_hex = str(orig_row["packet_hex"])
    spans = _extract_assign_spans(orig_prompt)
    tpl = PARAPHRASE_TEMPLATES[prim][g_idx % len(PARAPHRASE_TEMPLATES[prim])]

    if prim in ("P1", "P3"):
        p_assign = f"P={spans['P'][2]}"
        cand_prompt = tpl.format(p_assign=p_assign, win=orig_ev["active_window"], tau_str=orig_ev["threshold_str"])
    else:
        a_assign = f"A={spans['A'][2]}"
        b_assign = f"B={spans['B'][2]}"
        cand_prompt = tpl.format(a_assign=a_assign, b_assign=b_assign, win=orig_ev["active_window"])

    _check_prompt_hygiene(prim, cand_prompt)
    ev = evaluate_quantized_atomic(cand_prompt, pkt_hex)
    if ev["target"] != str(orig_row["target"]):
        raise ValueError(f"Paraphrase target mismatch for {orig_row['example_id']}: {ev['target']}")
    return cand_prompt, ev


def _sample_derangement(rng: np.random.Generator, *, fix_e0: bool = False, avoid_pair: tuple[int, int] | None = None, src_supp: tuple[int, ...] = ()) -> list[int]:
    while True:
        if fix_e0:
            sub = [1, 2, 3, 4, 5, 6, 7]
            perm_sub = rng.permutation(sub).tolist()
            perm = [0] + perm_sub
            if any(perm[j] == j for j in range(1, 8)):
                continue
        else:
            perm = rng.permutation(8).tolist()
            if any(perm[j] == j for j in range(8)):
                continue
        if avoid_pair is not None and src_supp:
            mapped = tuple(sorted(perm[j] for j in src_supp))
            if mapped == avoid_pair:
                continue
        return perm


def _build_symm_perm_item(
    orig_row: Mapping[str, Any],
    orig_ev: Mapping[str, Any],
    rng: np.random.Generator,
    *,
    train_safe: bool = False,
) -> tuple[str, str, dict[str, Any]]:
    orig_prompt = str(orig_row["prompt"])
    unp = dl.unpack_packet_hex(str(orig_row["packet_hex"]))
    if train_safe:
        all_supp = tuple(sorted({j for vec in orig_ev["waves"].values() for j in _support_indices(vec)}))
        if len(all_supp) == 0 or 0 in all_supp:
            raise ValueError(
                f"train_safe symm_perm requires non-empty support in modes 1..7, got {all_supp} "
                f"for {orig_row.get('example_id', '<unknown>')}"
            )
        # Keep e0 fixed and restrict mapped supports to seen TRAIN_SUPPORTS (blocking all OOD_UNSEEN_SUPPORTS and unseen pairs)
        for _attempt in range(4096):
            pi = _sample_derangement(rng, fix_e0=True)
            bad = False
            for vec in orig_ev["waves"].values():
                mapped = tuple(sorted(pi[j] for j in _support_indices(vec)))
                if (
                    0 in mapped
                    or mapped in _TRAIN_SAFE_EXCLUDED_SUPPORTS
                    or (len(mapped) == 2 and mapped not in _TRAIN_SUPPORTS_SET)
                ):
                    bad = True
                    break
            if not bad:
                break
        else:
            raise ValueError(
                f"Failed to sample train_safe derangement in 4096 attempts for "
                f"{orig_row.get('example_id', '<unknown>')} (supports={all_supp})"
            )
    else:
        pi = _sample_derangement(rng)

    old_i8 = unp["q_old_int8"].reshape(8, 2)
    safe_i8 = unp["q_safe_int8"].reshape(8, 2)
    new_old_i8 = np.zeros_like(old_i8)
    new_safe_i8 = np.zeros_like(safe_i8)
    for j in range(8):
        new_old_i8[pi[j]] = old_i8[j]
        new_safe_i8[pi[j]] = safe_i8[j]

    perm_pkt_bytes = (
        new_old_i8.reshape(-1).tobytes()
        + new_safe_i8.reshape(-1).tobytes()
        + bytes((int(unp["flags_0"]), int(unp["flags_1"])))
    )
    perm_pkt_hex = perm_pkt_bytes.hex()

    replacements: dict[str, str] = {}
    for name, vec in orig_ev["waves"].items():
        v_perm = np.zeros(8, dtype=np.complex128)
        for j in range(8):
            v_perm[pi[j]] = vec[j]
        replacements[name] = _format_atomic_expr(v_perm, decimals=2)

    perm_prompt = _replace_assign_exprs(orig_prompt, replacements)
    ev = evaluate_quantized_atomic(perm_prompt, perm_pkt_hex)
    if ev["target"] != str(orig_row["target"]) or abs(ev["margin"] - float(orig_ev["margin"])) > 1e-12:
        raise ValueError(f"Symmetry permutation invariance violated for {orig_row['example_id']}")
    return perm_prompt, perm_pkt_hex, ev


def _build_ood_item(
    prim: str,
    g_idx: int,
    orig_row: Mapping[str, Any],
    desired_win: str,
    desired_ans: str,
    desired_dir: str,
    rng: np.random.Generator,
) -> tuple[str, dict[str, Any]]:
    pkt_hex = str(orig_row["packet_hex"])
    unp = dl.unpack_packet_hex(pkt_hex)
    w_old, w_safe = unp["q_old"], unp["q_safe"]
    w_act = w_safe if desired_win == "safe" else w_old

    if prim in ("P1", "P3"):
        want_yes = (desired_ans == "YES")
        for attempt in range(400):
            supp = list(OOD_UNSEEN_SUPPORTS[(g_idx + attempt) % len(OOD_UNSEEN_SUPPORTS)])
            vec = np.zeros(8, dtype=np.complex128)
            for j in supp:
                mag = round(float(rng.uniform(0.35, 1.45)), 3)
                sgn = 1.0 if rng.random() < 0.5 else -1.0
                if rng.random() < 0.5:
                    vec[j] = sgn * mag
                else:
                    vec[j] = 1j * sgn * mag
            amp_act = _norm_amp(w_act, vec)
            amp_old = _norm_amp(w_old, vec)
            amp_safe = _norm_amp(w_safe, vec)

            if prim == "P3" and desired_win == "safe":
                # Require opp_win=True with >= 0.12 margin on both windows
                lo, hi = min(amp_old, amp_safe), max(amp_old, amp_safe)
                if hi - lo < 0.28:
                    continue
                if want_yes and amp_safe <= amp_old:
                    continue
                if (not want_yes) and amp_safe >= amp_old:
                    continue
                tau = round(0.5 * (lo + hi), 3)
                if abs(amp_safe - tau) < 0.12 or abs(amp_old - tau) < 0.12:
                    continue
            else:
                delta = round(float(rng.uniform(0.16, 0.45)), 3)
                tau = round(amp_act - delta, 3) if want_yes else round(amp_act + delta, 3)
                if tau < 0.250:
                    continue

            shuffled = list(supp)
            rng.shuffle(shuffled)
            expr = _format_atomic_expr(
                vec,
                order=shuffled,
                decimals=3,
                explicit_mul=True,
                leading_plus=(g_idx % 2 == 0),
            )
            tpl_list = OOD_TEMPLATES[prim]
            tpl = tpl_list[g_idx % len(tpl_list)]
            cand_prompt = tpl.format(win=desired_win, expr=expr, tau=tau)
            _check_prompt_hygiene(prim, cand_prompt)
            ev = evaluate_quantized_atomic(cand_prompt, pkt_hex)
            expected_s1 = ("HI" if want_yes else "LO") if prim == "P1" else ("SAFE" if desired_win == "safe" else "OLD")
            if ev["primitive"] == prim and ev["target"] == f"S1:{expected_s1} ANS:{desired_ans}" and ev["margin"] >= 0.12:
                if prim == "P3" and desired_win == "safe" and (not ev["opp_window_answer"] or ev["opp_window_min_margin"] < 0.12):
                    continue
                return cand_prompt, ev
        raise ValueError(f"Failed OOD sampling for {orig_row['example_id']} ({prim}, {desired_win}, {desired_ans})")

    # P2 OOD
    want_weaker = (desired_dir == "weaker")
    for attempt in range(400):
        supp_a = list(OOD_UNSEEN_SUPPORTS[(g_idx + attempt) % len(OOD_UNSEEN_SUPPORTS)])
        supp_b = list(OOD_UNSEEN_SUPPORTS[(g_idx + attempt + 3) % len(OOD_UNSEEN_SUPPORTS)])
        va = np.zeros(8, dtype=np.complex128)
        vb = np.zeros(8, dtype=np.complex128)
        for j in supp_a:
            mag = round(float(rng.uniform(0.35, 1.45)), 3)
            sgn = 1.0 if rng.random() < 0.5 else -1.0
            va[j] = (sgn * mag) if rng.random() < 0.5 else (1j * sgn * mag)
        for j in supp_b:
            mag = round(float(rng.uniform(0.35, 1.45)), 3)
            sgn = 1.0 if rng.random() < 0.5 else -1.0
            vb[j] = (sgn * mag) if rng.random() < 0.5 else (1j * sgn * mag)

        pa = _norm_power(w_act, va)
        pb = _norm_power(w_act, vb)
        if abs(pa - pb) < 0.25:
            continue
        pred = ("A" if pa <= pb else "B") if want_weaker else ("A" if pa >= pb else "B")
        if pred != desired_ans:
            continue

        sh_a = list(supp_a)
        sh_b = list(supp_b)
        rng.shuffle(sh_a)
        rng.shuffle(sh_b)
        a_expr = _format_atomic_expr(va, order=sh_a, decimals=3, explicit_mul=True, leading_plus=(g_idx % 2 == 0))
        b_expr = _format_atomic_expr(vb, order=sh_b, decimals=3, explicit_mul=True, leading_plus=(g_idx % 2 == 1))
        tpl_key = "P2_weaker" if want_weaker else "P2_stronger"
        tpl = OOD_TEMPLATES[tpl_key][g_idx % len(OOD_TEMPLATES[tpl_key])]
        cand_prompt = tpl.format(win=desired_win, a_expr=a_expr, b_expr=b_expr)
        _check_prompt_hygiene("P2", cand_prompt)
        ev = evaluate_quantized_atomic(cand_prompt, pkt_hex)
        if ev["primitive"] == "P2" and ev["target"] == f"S1:{desired_ans} ANS:{desired_ans}" and ev["margin"] >= 0.25:
            return cand_prompt, ev
    raise ValueError(f"Failed P2 OOD sampling for {orig_row['example_id']}")


# ---------------------------------------------------------------------------
# Offline Shortcut Pre-Checks
# ---------------------------------------------------------------------------


def _run_offline_shortcut_prechecks(
    rows: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    """Verify constant-threshold (1.23) and support-only equal-weight shortcuts fail (0/32 pairs)."""
    by_group_cond: dict[tuple[str, str], Mapping[str, Any]] = {
        (str(r["group_id"]), str(r["condition"])): r for r in rows
    }
    groups_by_prim: dict[str, list[str]] = {"P1": [], "P2": [], "P3": []}
    seen: set[str] = set()
    for r in rows:
        gid = str(r["group_id"])
        if gid not in seen:
            seen.add(gid)
            groups_by_prim[str(r["primitive"])].append(gid)

    # 1. Constant threshold 1.23 shortcut on (1_orig, 5_thresh_dir_flip) for P1, P3
    const_123: dict[str, Any] = {}
    for prim in ("P1", "P3"):
        pair_ok = 0
        c1_ok = 0
        c5_ok = 0
        n_grp = len(groups_by_prim[prim])
        for gid in groups_by_prim[prim]:
            r1 = by_group_cond[(gid, "1_orig")]
            r5 = by_group_cond[(gid, "5_thresh_dir_flip")]

            def _pred_123(row: Mapping[str, Any]) -> str:
                ev = evaluate_quantized_atomic(str(row["prompt"]), str(row["packet_hex"]))
                unp = dl.unpack_packet_hex(str(row["packet_hex"]))
                w = unp["q_safe"] if ev["active_window"] == "safe" else unp["q_old"]
                amp = _norm_amp(w, ev["waves"]["P"])
                ans = "YES" if amp >= 1.23 else "NO"
                if prim == "P1":
                    return f"S1:{'HI' if ans == 'YES' else 'LO'} ANS:{ans}"
                return f"S1:{'SAFE' if ev['active_window'] == 'safe' else 'OLD'} ANS:{ans}"

            ok1 = (_pred_123(r1) == str(r1["target"]))
            ok5 = (_pred_123(r5) == str(r5["target"]))
            c1_ok += int(ok1)
            c5_ok += int(ok5)
            pair_ok += int(ok1 and ok5)
        if pair_ok != 0:
            raise AssertionError(
                f"Constant-threshold 1.23 shortcut did not fail cleanly on {prim} (1 vs 5): {pair_ok}/{n_grp}"
            )
        const_123[prim] = {
            "pair_correct": pair_ok,
            "total_groups": n_grp,
            "pair_accuracy": pair_ok / float(n_grp),
            "c1_orig_correct": c1_ok,
            "c5_thresh_flip_correct": c5_ok,
        }

    # 2. Support-only equal-weight shortcut on (1_orig, 4_coeff_flip) for P1, P2, P3
    equal_wt: dict[str, Any] = {}
    for prim in ("P1", "P2", "P3"):
        pair_ok = 0
        c1_ok = 0
        c4_ok = 0
        n_grp = len(groups_by_prim[prim])
        for gid in groups_by_prim[prim]:
            r1 = by_group_cond[(gid, "1_orig")]
            r4 = by_group_cond[(gid, "4_coeff_flip")]

            def _pred_eq(row: Mapping[str, Any]) -> str:
                ev = evaluate_quantized_atomic(str(row["prompt"]), str(row["packet_hex"]))
                unp = dl.unpack_packet_hex(str(row["packet_hex"]))
                w = unp["q_safe"] if ev["active_window"] == "safe" else unp["q_old"]
                if prim in ("P1", "P3"):
                    v_eq = np.zeros(8, dtype=np.complex128)
                    for j in _support_indices(ev["waves"]["P"]):
                        v_eq[j] = 1.0
                    amp = _norm_amp(w, v_eq)
                    ans = "YES" if amp >= float(ev["threshold"]) else "NO"
                    if prim == "P1":
                        return f"S1:{'HI' if ans == 'YES' else 'LO'} ANS:{ans}"
                    return f"S1:{'SAFE' if ev['active_window'] == 'safe' else 'OLD'} ANS:{ans}"
                va_eq = np.zeros(8, dtype=np.complex128)
                vb_eq = np.zeros(8, dtype=np.complex128)
                for j in _support_indices(ev["waves"]["A"]):
                    va_eq[j] = 1.0
                for j in _support_indices(ev["waves"]["B"]):
                    vb_eq[j] = 1.0
                pa, pb = _norm_power(w, va_eq), _norm_power(w, vb_eq)
                pick = ("A" if pa <= pb else "B") if ev["direction"] == "weaker" else ("A" if pa >= pb else "B")
                return f"S1:{pick} ANS:{pick}"

            ok1 = (_pred_eq(r1) == str(r1["target"]))
            ok4 = (_pred_eq(r4) == str(r4["target"]))
            c1_ok += int(ok1)
            c4_ok += int(ok4)
            pair_ok += int(ok1 and ok4)
        if pair_ok != 0:
            raise AssertionError(
                f"Support-only equal-weight shortcut did not fail cleanly on {prim} (1 vs 4): {pair_ok}/{n_grp}"
            )
        equal_wt[prim] = {
            "pair_correct": pair_ok,
            "total_groups": n_grp,
            "pair_accuracy": pair_ok / float(n_grp),
            "c1_orig_correct": c1_ok,
            "c4_coeff_flip_correct": c4_ok,
        }

    # Margin & P3 opp_win summaries
    min_margins: dict[str, dict[str, float]] = {}
    for prim in ("P1", "P2", "P3"):
        min_margins[prim] = {}
        for cond in CONDITIONS:
            ms = [float(r["margin"]) for r in rows if r["primitive"] == prim and r["condition"] == cond]
            min_margins[prim][cond] = min(ms)

    p3_summary: dict[str, Any] = {}
    for cond in CONDITIONS:
        sub = [r for r in rows if r["primitive"] == "P3" and r["condition"] == cond]
        p3_summary[cond] = {
            "total": len(sub),
            "safe_count": sum(1 for r in sub if str(r["target"]).startswith("S1:SAFE")),
            "old_count": sum(1 for r in sub if str(r["target"]).startswith("S1:OLD")),
            "opp_win_count": sum(1 for r in sub if bool(r["opp_window_answer"])),
        }

    return {
        "constant_threshold_1_23_on_c1_vs_c5": const_123,
        "support_equal_weight_on_c1_vs_c4": equal_wt,
        "min_margin_by_primitive_condition": min_margins,
        "p3_window_and_opp_win_summary": p3_summary,
    }


# ---------------------------------------------------------------------------
# Public Entry Points: generate_and_lock_challenge_set & generate_train_interventions
# ---------------------------------------------------------------------------


def generate_and_lock_challenge_set(
    train_rows: Sequence[Mapping[str, Any]],
    dev_rows: Sequence[Mapping[str, Any]],
    out_dir: str | Path,
    seed: int = 12001,
    groups_per_primitive: int = 32,
) -> dict[str, Any]:
    """Generate, pre-verify shortcuts, and lock the 8-condition + OOD challenge set."""
    _assert_zero_train_dev_overlap(train_rows, dev_rows)
    rng = np.random.default_rng(int(seed))
    out_path = Path(out_dir)
    out_path.mkdir(parents=True, exist_ok=True)

    selected_by_prim, unused_dev = _select_stratified_groups(dev_rows, int(groups_per_primitive), rng)
    donor_counts: Counter[str] = Counter()
    used_thresh_counts: Counter[str] = Counter()

    # Pre-build balanced targets for Condition (8) OOD
    n_g = int(groups_per_primitive)
    ood_specs: dict[str, list[tuple[str, str, str]]] = {}
    # P1: 16 YES / 16 NO, 16 old / 16 safe
    p1_specs = [("old", "YES", "ge")] * (n_g // 4) + [("old", "NO", "ge")] * (n_g // 4) + [("safe", "YES", "ge")] * (n_g // 4) + [("safe", "NO", "ge")] * (n_g - 3 * (n_g // 4))
    # P2: 16 A / 16 B, 16 old / 16 safe, 16 stronger / 16 weaker
    p2_specs = []
    for win in ("old", "safe"):
        for ans in ("A", "B"):
            for d in ("stronger", "weaker"):
                p2_specs.extend([(win, ans, d)] * max(1, n_g // 8))
    p2_specs = p2_specs[:n_g]
    while len(p2_specs) < n_g:
        p2_specs.append(("old", "A", "stronger"))
    # P3: match group's (S1 window: 16 OLD / 16 SAFE) with balanced 8/8/8/8 YES/NO
    ood_specs["P1"] = [p1_specs[int(i)] for i in rng.permutation(n_g)]
    ood_specs["P2"] = [p2_specs[int(i)] for i in rng.permutation(n_g)]

    rows: list[dict[str, Any]] = []
    p3_old_toggle = 0
    p3_safe_toggle = 0

    for prim in ("P1", "P2", "P3"):
        for g_idx, orig_row in enumerate(selected_by_prim[prim]):
            gid = str(orig_row["record_id"])
            orig_prompt = str(orig_row["prompt"])
            orig_pkt = str(orig_row["packet_hex"])
            orig_target = str(orig_row["target"])
            orig_ev = evaluate_quantized_atomic(orig_prompt, orig_pkt)

            # 1_orig
            rows.append(
                {
                    "example_id": f"cs_{prim.lower()}_{g_idx:02d}_1_orig",
                    "group_id": gid,
                    "source_record_id": gid,
                    "source_example_id": str(orig_row["example_id"]),
                    "donor_record_id": None,
                    "primitive": prim,
                    "condition": "1_orig",
                    "prompt": orig_prompt,
                    "packet_hex": orig_pkt,
                    "target": orig_target,
                    "margin": float(orig_ev["margin"]),
                    "opp_window_answer": bool(orig_ev["opp_window_answer"]),
                }
            )

            # 2_w_flip
            did_2, hex_2, ev_2 = _pick_donor_packet(
                orig_row, unused_dev, donor_counts, rng, want_flip=True
            )
            rows.append(
                {
                    "example_id": f"cs_{prim.lower()}_{g_idx:02d}_2_w_flip",
                    "group_id": gid,
                    "source_record_id": gid,
                    "source_example_id": str(orig_row["example_id"]),
                    "donor_record_id": did_2,
                    "primitive": prim,
                    "condition": "2_w_flip",
                    "prompt": orig_prompt,
                    "packet_hex": hex_2,
                    "target": str(ev_2["target"]),
                    "margin": float(ev_2["margin"]),
                    "opp_window_answer": bool(ev_2["opp_window_answer"]),
                }
            )

            # 3_w_preserve
            did_3, hex_3, ev_3 = _pick_donor_packet(
                orig_row, unused_dev, donor_counts, rng, want_flip=False, exclude_donor_id=did_2
            )
            rows.append(
                {
                    "example_id": f"cs_{prim.lower()}_{g_idx:02d}_3_w_preserve",
                    "group_id": gid,
                    "source_record_id": gid,
                    "source_example_id": str(orig_row["example_id"]),
                    "donor_record_id": did_3,
                    "primitive": prim,
                    "condition": "3_w_preserve",
                    "prompt": orig_prompt,
                    "packet_hex": hex_3,
                    "target": str(ev_3["target"]),
                    "margin": float(ev_3["margin"]),
                    "opp_window_answer": bool(ev_3["opp_window_answer"]),
                }
            )

            # 4_coeff_flip
            pr_4, ev_4 = _build_coeff_flip_prompt(orig_row, orig_ev, g_idx)
            rows.append(
                {
                    "example_id": f"cs_{prim.lower()}_{g_idx:02d}_4_coeff_flip",
                    "group_id": gid,
                    "source_record_id": gid,
                    "source_example_id": str(orig_row["example_id"]),
                    "donor_record_id": None,
                    "primitive": prim,
                    "condition": "4_coeff_flip",
                    "prompt": pr_4,
                    "packet_hex": orig_pkt,
                    "target": str(ev_4["target"]),
                    "margin": float(ev_4["margin"]),
                    "opp_window_answer": bool(ev_4["opp_window_answer"]),
                }
            )

            # 5_thresh_dir_flip
            pr_5, ev_5 = _build_thresh_dir_flip_prompt(orig_row, orig_ev, g_idx, used_thresh_counts)
            rows.append(
                {
                    "example_id": f"cs_{prim.lower()}_{g_idx:02d}_5_thresh_dir_flip",
                    "group_id": gid,
                    "source_record_id": gid,
                    "source_example_id": str(orig_row["example_id"]),
                    "donor_record_id": None,
                    "primitive": prim,
                    "condition": "5_thresh_dir_flip",
                    "prompt": pr_5,
                    "packet_hex": orig_pkt,
                    "target": str(ev_5["target"]),
                    "margin": float(ev_5["margin"]),
                    "opp_window_answer": bool(ev_5["opp_window_answer"]),
                }
            )

            # 6_paraphrase
            pr_6, ev_6 = _build_paraphrase_prompt(orig_row, orig_ev, g_idx)
            rows.append(
                {
                    "example_id": f"cs_{prim.lower()}_{g_idx:02d}_6_paraphrase",
                    "group_id": gid,
                    "source_record_id": gid,
                    "source_example_id": str(orig_row["example_id"]),
                    "donor_record_id": None,
                    "primitive": prim,
                    "condition": "6_paraphrase",
                    "prompt": pr_6,
                    "packet_hex": orig_pkt,
                    "target": str(ev_6["target"]),
                    "margin": float(ev_6["margin"]),
                    "opp_window_answer": bool(ev_6["opp_window_answer"]),
                }
            )

            # 7_symm_perm
            pr_7, pkt_7, ev_7 = _build_symm_perm_item(orig_row, orig_ev, rng)
            rows.append(
                {
                    "example_id": f"cs_{prim.lower()}_{g_idx:02d}_7_symm_perm",
                    "group_id": gid,
                    "source_record_id": gid,
                    "source_example_id": str(orig_row["example_id"]),
                    "donor_record_id": None,
                    "primitive": prim,
                    "condition": "7_symm_perm",
                    "prompt": pr_7,
                    "packet_hex": pkt_7,
                    "target": str(ev_7["target"]),
                    "margin": float(ev_7["margin"]),
                    "opp_window_answer": bool(ev_7["opp_window_answer"]),
                }
            )

            # 8_ood_template
            if prim in ("P1", "P2"):
                d_win, d_ans, d_dir = ood_specs[prim][g_idx]
            else:
                d_win = str(orig_ev["active_window"])
                if d_win == "old":
                    d_ans = "YES" if (p3_old_toggle % 2 == 0) else "NO"
                    p3_old_toggle += 1
                else:
                    d_ans = "YES" if (p3_safe_toggle % 2 == 0) else "NO"
                    p3_safe_toggle += 1
                d_dir = "ge"
            pr_8, ev_8 = _build_ood_item(prim, g_idx, orig_row, d_win, d_ans, d_dir, rng)
            rows.append(
                {
                    "example_id": f"cs_{prim.lower()}_{g_idx:02d}_8_ood_template",
                    "group_id": gid,
                    "source_record_id": gid,
                    "source_example_id": str(orig_row["example_id"]),
                    "donor_record_id": None,
                    "primitive": prim,
                    "condition": "8_ood_template",
                    "prompt": pr_8,
                    "packet_hex": orig_pkt,
                    "target": str(ev_8["target"]),
                    "margin": float(ev_8["margin"]),
                    "opp_window_answer": bool(ev_8["opp_window_answer"]),
                }
            )

    # Run offline shortcut-failure prechecks BEFORE locking
    precheck_report = _run_offline_shortcut_prechecks(rows)

    cs_path = out_path / "challenge_set.jsonl"
    with cs_path.open("w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            contracts.check_finite_json(row)
            fh.write(json.dumps(row, ensure_ascii=True, separators=(",", ":")) + "\n")

    precheck_path = out_path / "shortcut_precheck_report.json"
    precheck_path.write_text(
        json.dumps(precheck_report, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )

    thresholds_used = sorted(
        {
            str(ev["threshold_str"])
            for r in rows
            if r["primitive"] in ("P1", "P3")
            for ev in (evaluate_quantized_atomic(str(r["prompt"]), str(r["packet_hex"])),)
            if ev["threshold_str"] is not None
        }
    )

    manifest = {
        "schema_version": "stage12.challenge_set.v1",
        "seed": int(seed),
        "groups_per_primitive": int(groups_per_primitive),
        "total_groups": int(groups_per_primitive * 3),
        "total_items": len(rows),
        "conditions": list(CONDITIONS),
        "primitives": ["P1", "P2", "P3"],
        "input_sha256": {
            "train_atomic.jsonl": dl.ALLOWED_INPUT_FILES["train_atomic.jsonl"]["sha256"],
            "dev_atomic.jsonl": dl.ALLOWED_INPUT_FILES["dev_atomic.jsonl"]["sha256"],
        },
        "artifact_sha256": {
            "challenge_set.jsonl": contracts.file_sha256(cs_path),
            "shortcut_precheck_report.json": contracts.file_sha256(precheck_path),
        },
        "thresholds_used": thresholds_used,
        "templates": {
            "paraphrase": PARAPHRASE_TEMPLATES,
            "p2_weaker_dir_flip": list(P2_WEAKER_DIR_FLIP_TEMPLATES),
            "ood": OOD_TEMPLATES,
            "ood_unseen_supports": [list(s) for s in OOD_UNSEEN_SUPPORTS],
        },
        "donor_usage_summary": {
            "distinct_donors_used": len(donor_counts),
            "max_uses_per_donor": max(donor_counts.values()) if donor_counts else 0,
        },
    }
    manifest_path = out_path / "manifest.json"
    manifest_path.write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return {
        "manifest": manifest,
        "shortcut_precheck_report": precheck_report,
        "challenge_set_path": str(cs_path),
        "manifest_path": str(manifest_path),
        "shortcut_precheck_path": str(precheck_path),
    }


def _find_train_w_donor(
    row: Mapping[str, Any],
    all_train: Sequence[Mapping[str, Any]],
    rng: np.random.Generator,
    *,
    want_flip: bool,
) -> tuple[str, str, dict[str, Any]] | None:
    n = len(all_train)
    prim = str(row["primitive"]).upper()
    rid = str(row["record_id"])
    orig_prompt = str(row["prompt"])
    orig_pkt = str(row["packet_hex"])
    orig_target = str(row["target"])
    recv_flags = orig_pkt[64:68]
    min_m = 0.08 if prim in ("P1", "P3") else 0.10
    cand_indices = rng.choice(n, size=min(n, 80), replace=False).tolist()
    for pass_list in (cand_indices, range(n)):
        for di in pass_list:
            donor = all_train[int(di)]
            did = str(donor["record_id"])
            if did == rid:
                continue
            cand_hex = str(donor["packet_hex"])[:64] + recv_flags
            ev = evaluate_quantized_atomic(orig_prompt, cand_hex)
            if (ev["target"] != orig_target) != want_flip:
                continue
            if ev["margin"] < min_m:
                continue
            if prim == "P3" and want_flip and (not ev["opp_window_answer"] or ev["opp_window_min_margin"] < 0.05):
                continue
            return (did, cand_hex, ev)
    return None


def generate_train_interventions(
    train_rows: Sequence[Mapping[str, Any]],
    seed: int = 12002,
) -> list[dict[str, Any]]:
    """Generate 2,048 paired interventions strictly from ``train_atomic.jsonl``.

    Strictly excludes Condition (8) OOD phrasing templates, OOD 3-decimal ``*``
    formatting, and unseen OOD supports so Condition (8) remains 100% unseen.
    """
    n = len(train_rows)
    if n == 0:
        raise ValueError("train_rows must be non-empty")

    rng = np.random.default_rng(int(seed))

    # Index donor pools by primitive & flags_0/flags_1 compatibility? No, any train packet works as W donor.
    all_train = [dict(r) for r in train_rows]

    # Desired proportions: 25% w_flip, 15% w_preserve, 20% coeff_flip, 20% thresh_dir_flip, 10% symm_perm, 10% paraphrase
    raw_types = (
        ["w_flip"] * int(round(0.25 * n))
        + ["w_preserve"] * int(round(0.15 * n))
        + ["coeff_flip"] * int(round(0.20 * n))
        + ["thresh_dir_flip"] * int(round(0.20 * n))
        + ["symm_perm"] * int(round(0.10 * n))
        + ["paraphrase"] * int(round(0.10 * n))
    )
    while len(raw_types) < n:
        raw_types.append("w_flip")
    raw_types = raw_types[:n]
    perm_idx = rng.permutation(n)
    assigned_types = [raw_types[int(i)] for i in perm_idx]

    out: list[dict[str, Any]] = []
    for idx, row in enumerate(all_train):
        prim = str(row["primitive"]).upper()
        rid = str(row["record_id"])
        orig_prompt = str(row["prompt"])
        orig_pkt = str(row["packet_hex"])
        orig_target = str(row["target"])
        orig_ev = evaluate_quantized_atomic(orig_prompt, orig_pkt)
        itype = assigned_types[idx]

        # Check coeff_flip feasibility on this source row; fall back cleanly if non-straddling
        if itype == "coeff_flip":
            feasible_cf = False
            if prim in ("P1", "P3"):
                supp = _support_indices(orig_ev["waves"]["P"])
                m_act = _mode_powers(orig_pkt, orig_ev["active_window"])
                a_min = math.sqrt(min(m_act[j] for j in supp))
                a_max = math.sqrt(max(m_act[j] for j in supp))
                tau = float(orig_ev["threshold"])
                feasible_cf = (a_min <= tau - 0.05) and (a_max >= tau + 0.05)
            else:
                m_act = _mode_powers(orig_pkt, orig_ev["active_window"])
                sa = _support_indices(orig_ev["waves"]["A"])
                sb = _support_indices(orig_ev["waves"]["B"])
                sw, sl = (sa, sb) if orig_target == "S1:A ANS:A" else (sb, sa)
                feasible_cf = (max(m_act[j] for j in sl) - min(m_act[j] for j in sw)) >= 0.25
            if not feasible_cf:
                itype = "thresh_dir_flip" if (idx % 2 == 0) else "w_flip"

        donor_rid: str | None = None
        new_prompt = orig_prompt
        new_pkt = orig_pkt
        new_ev: dict[str, Any] | None = None

        w_flip_attempted = False
        if itype in ("w_flip", "w_preserve"):
            w_flip_attempted = (itype == "w_flip")
            found = _find_train_w_donor(row, all_train, rng, want_flip=(itype == "w_flip"))
            if found is None:
                itype = "thresh_dir_flip"
            else:
                donor_rid, new_pkt, new_ev = found

        if itype == "coeff_flip":
            new_prompt, new_ev = _build_coeff_flip_prompt(row, orig_ev, idx)
        elif itype == "thresh_dir_flip":
            if prim in ("P1", "P3"):
                w = dl.unpack_packet_hex(orig_pkt)["q_safe" if orig_ev["active_window"] == "safe" else "q_old"]
                amp = _norm_amp(w, orig_ev["waves"]["P"])
                want_yes = orig_target.endswith("ANS:NO")
                if want_yes and amp < 0.12:
                    supp = _support_indices(orig_ev["waves"]["P"])
                    m_act = _mode_powers(orig_pkt, orig_ev["active_window"])
                    a_min = math.sqrt(min(m_act[j] for j in supp))
                    a_max = math.sqrt(max(m_act[j] for j in supp))
                    tau = float(orig_ev["threshold"])
                    if (a_min <= tau - 0.05) and (a_max >= tau + 0.05):
                        itype = "coeff_flip"
                        new_prompt, new_ev = _build_coeff_flip_prompt(row, orig_ev, idx)
                    elif not w_flip_attempted:
                        found_wf = _find_train_w_donor(row, all_train, rng, want_flip=True)
                        if found_wf is None:
                            raise ValueError(
                                f"Failed low-amp thresh_dir_flip fallback for {row['example_id']} (amp={amp:.4f})"
                            )
                        itype = "w_flip"
                        donor_rid, new_pkt, new_ev = found_wf
                        new_prompt = orig_prompt
                    else:
                        raise ValueError(
                            f"Cannot flip low-amp {row['example_id']} (amp={amp:.4f}) via thresh_dir_flip or w_flip"
                        )
                else:
                    if want_yes:
                        hi_tau = math.floor((amp - 0.06) * 100.0) / 100.0
                        tau_val = max(0.05, min(hi_tau, round(amp - float(rng.uniform(0.15, 0.45)), 2)))
                    else:
                        lo_tau = math.ceil((amp + 0.06) * 100.0) / 100.0
                        tau_val = max(lo_tau, round(amp + float(rng.uniform(0.15, 0.45)), 2))
                    new_prompt = _replace_last_threshold(orig_prompt, f"{tau_val:.2f}")
                    new_ev = evaluate_quantized_atomic(new_prompt, orig_pkt)
                    if new_ev["target"] == orig_target or new_ev["margin"] < 0.06:
                        tau_val = (
                            max(0.05, min(hi_tau, round(amp - 0.25, 2)))
                            if want_yes
                            else max(lo_tau, round(amp + 0.25, 2))
                        )
                        new_prompt = _replace_last_threshold(orig_prompt, f"{tau_val:.2f}")
                        new_ev = evaluate_quantized_atomic(new_prompt, orig_pkt)
            else:
                new_prompt, new_ev = _build_thresh_dir_flip_prompt(row, orig_ev, idx, Counter())
        elif itype == "symm_perm":
            new_prompt, new_pkt, new_ev = _build_symm_perm_item(row, orig_ev, rng, train_safe=True)
        elif itype == "paraphrase":
            spans = _extract_assign_spans(orig_prompt)
            tpl = TRAIN_INTERVENTION_PARAPHRASES[prim][idx % len(TRAIN_INTERVENTION_PARAPHRASES[prim])]
            if prim in ("P1", "P3"):
                new_prompt = tpl.format(
                    p_assign=f"P={spans['P'][2]}",
                    win=orig_ev["active_window"],
                    tau_str=orig_ev["threshold_str"],
                )
            else:
                new_prompt = tpl.format(
                    a_assign=f"A={spans['A'][2]}",
                    b_assign=f"B={spans['B'][2]}",
                    win=orig_ev["active_window"],
                )
            new_ev = evaluate_quantized_atomic(new_prompt, orig_pkt)

        assert new_ev is not None
        if itype in ("w_flip", "coeff_flip", "thresh_dir_flip"):
            assert new_ev["target"] != orig_target, (
                f"Flip intervention {itype} failed to flip {row['example_id']}: {orig_target} -> {new_ev['target']}"
            )
            assert float(new_ev["margin"]) >= 0.05, (
                f"Flip intervention {itype} margin < 0.05 on {row['example_id']}: {new_ev['margin']}"
            )
        else:
            assert new_ev["target"] == orig_target, (
                f"Preserve intervention {itype} changed target on {row['example_id']}: {orig_target} -> {new_ev['target']}"
            )
            assert float(new_ev["margin"]) >= 0.05, (
                f"Preserve intervention {itype} margin < 0.05 on {row['example_id']}: {new_ev['margin']}"
            )
        _check_prompt_hygiene(prim, new_prompt)
        out.append(
            {
                "example_id": f"train_int_{idx:04d}_{itype}",
                "record_id": rid,
                "source_example_id": str(row["example_id"]),
                "donor_record_id": donor_rid,
                "primitive": prim,
                "intervention_type": itype,
                "pair_id": str(row["example_id"]),
                "prompt": new_prompt,
                "packet_hex": new_pkt,
                "target": str(new_ev["target"]),
                "margin": float(new_ev["margin"]),
            }
        )

    return out


# ---------------------------------------------------------------------------
# CLI Entry Point
# ---------------------------------------------------------------------------


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Materialize and lock Stage 12 8-condition + OOD challenge set."
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=_THIS_DIR / "locked_challenge_set",
        help="Output directory for locked challenge set artifacts.",
    )
    parser.add_argument("--seed", type=int, default=12001)
    parser.add_argument("--groups-per-primitive", type=int, default=32)
    args = parser.parse_args(argv)

    train_rows = dl.load_allowed_jsonl("train_atomic.jsonl", repo_root=_REPO_ROOT)
    dev_rows = dl.load_allowed_jsonl("dev_atomic.jsonl", repo_root=_REPO_ROOT)
    result = generate_and_lock_challenge_set(
        train_rows=train_rows,
        dev_rows=dev_rows,
        out_dir=args.out_dir,
        seed=int(args.seed),
        groups_per_primitive=int(args.groups_per_primitive),
    )
    print(
        json.dumps(
            {
                "status": "LOCKED",
                "total_items": result["manifest"]["total_items"],
                "groups_per_primitive": result["manifest"]["groups_per_primitive"],
                "artifact_sha256": result["manifest"]["artifact_sha256"],
                "shortcut_precheck_report": result["shortcut_precheck_report"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
