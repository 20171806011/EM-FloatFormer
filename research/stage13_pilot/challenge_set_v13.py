"""EM-FloatFormer Stage 13 Pilot — Self-Contained Locked Challenge Set Loader & Train Interventions.

Zero runtime imports from ``research.stage12_pilot``. Reads Stage 12's
``locked_challenge_set/`` strictly read-only after SHA-256 and shortcut verification.
"""
from __future__ import annotations

import json
import math
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from research.stage10.common import contracts  # noqa: E402
from research.stage13_pilot import data_loader_v13 as dl  # noqa: E402

LOCKED_CS_REL_DIR = "research/stage12_pilot/locked_challenge_set"
LOCKED_CS_SHA256 = "19535d5358e20128c0bf8cd8932e005654893b918ecee7ebfb282d7d15bee21c"
LOCKED_PRECHECK_SHA256 = "59680d13f960652559ccabb137c89a3f77fad2074a30357fc105c00aa45b685c"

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

P2_WEAKER_DIR_FLIP_TEMPLATES: tuple[str, ...] = (
    "Compare normalized output power of {a_assign} vs {b_assign} on {win}. Pick weaker.",
    "Evaluate {a_assign} vs {b_assign} on {win} window; report the lower-power probe.",
    "On {win} channel, identify the probe with lower normalized power between {a_assign} and {b_assign}.",
    "Between {a_assign} and {b_assign} on the {win} branch, pick whichever has smaller normalized power.",
    "Inspect {win} branch power for {a_assign} against {b_assign}; return the weaker probe.",
    "Between {a_assign} and {b_assign} on the {win} branch, choose the weaker output.",
    "Between {a_assign} and {b_assign} on the {win} branch, choose the probe with lower power.",
    "Assess normalized power on {win} for {a_assign} versus {b_assign}; output the lower-power probe.",
    "Given {a_assign} and {b_assign}, decide which waveform delivers lower power on the {win} branch.",
    "On the {win} branch, evaluate {a_assign} vs {b_assign} and pick the lower-power output.",
    "On {win} branch, compare {a_assign} vs {b_assign}. Select the weaker-power probe.",
    "Compare {a_assign} and {b_assign} on {win} channel; confirm which delivers lower normalized power.",
    "Branch {win}: compare {a_assign} vs {b_assign}; select the lower-power output.",
)

P2_MATCHED_DIR_TWIN_TEMPLATES: tuple[tuple[str, str], ...] = (
    (
        "{a_assign}, {b_assign}. Report the higher-power probe on the {win} channel.",
        "{a_assign}, {b_assign}. Report the lower-power probe on the {win} channel.",
    ),
    (
        "{a_assign}; {b_assign}. On {win} window, which waveform has higher normalized power?",
        "{a_assign}; {b_assign}. On {win} window, which waveform has lower normalized power?",
    ),
    (
        "Compare normalized output power of {a_assign} vs {b_assign} on {win}. Pick stronger.",
        "Compare normalized output power of {a_assign} vs {b_assign} on {win}. Pick weaker.",
    ),
    (
        "Evaluate {a_assign} vs {b_assign} on {win} window; report the higher-power probe.",
        "Evaluate {a_assign} vs {b_assign} on {win} window; report the lower-power probe.",
    ),
    (
        "On {win} channel, identify the probe with higher normalized power between {a_assign} and {b_assign}.",
        "On {win} channel, identify the probe with lower normalized power between {a_assign} and {b_assign}.",
    ),
    (
        "Between {a_assign} and {b_assign} on the {win} branch, pick whichever has larger normalized power.",
        "Between {a_assign} and {b_assign} on the {win} branch, pick whichever has smaller normalized power.",
    ),
    (
        "Inspect {win} branch power for {a_assign} against {b_assign}; return the stronger probe.",
        "Inspect {win} branch power for {a_assign} against {b_assign}; return the weaker probe.",
    ),
    (
        "Between {a_assign} and {b_assign} on the {win} branch, choose the stronger output.",
        "Between {a_assign} and {b_assign} on the {win} branch, choose the weaker output.",
    ),
    (
        "Between {a_assign} and {b_assign} on the {win} branch, choose the probe with higher power.",
        "Between {a_assign} and {b_assign} on the {win} branch, choose the probe with lower power.",
    ),
    (
        "Assess normalized power on {win} for {a_assign} versus {b_assign}; output the higher-power probe.",
        "Assess normalized power on {win} for {a_assign} versus {b_assign}; output the lower-power probe.",
    ),
    (
        "Given {a_assign} and {b_assign}, decide which waveform delivers more power on the {win} branch.",
        "Given {a_assign} and {b_assign}, decide which waveform delivers lower power on the {win} branch.",
    ),
    (
        "On the {win} branch, evaluate {a_assign} vs {b_assign} and pick the higher-power waveform.",
        "On the {win} branch, evaluate {a_assign} vs {b_assign} and pick the lower-power output.",
    ),
    (
        "On {win} branch, compare {a_assign} vs {b_assign}. Select the higher-power probe.",
        "On {win} branch, compare {a_assign} vs {b_assign}. Select the lower-power probe.",
    ),
    (
        "Compare {a_assign} and {b_assign} on {win} channel; confirm which delivers higher normalized power.",
        "Compare {a_assign} and {b_assign} on {win} channel; confirm which delivers lower normalized power.",
    ),
    (
        "Branch {win}: compare {a_assign} vs {b_assign}; select the higher-power output.",
        "Branch {win}: compare {a_assign} vs {b_assign}; select the lower-power output.",
    ),
)

P1_TRAIN_DIVERSE_TEMPLATES: tuple[str, ...] = (
    "Evaluate {p_assign} on {win}: report HI/YES if amp >= {tau_str}, else LO/NO.",
    "Probe {p_assign}. Check if {win} response amplitude meets or exceeds {tau_str}.",
    "{p_assign}. On {win} window, is normalized amp >= {tau_str}? Output S1 and ANS.",
    "Check {win} window amplitude for {p_assign}: HI/YES if amp >= {tau_str}, else LO/NO.",
    "Given threshold {tau_str} on {win}, classify {p_assign} as HI/YES (>=) or LO/NO (<).",
    "For the {win} channel, test whether normalized amplitude of {p_assign} is at least {tau_str}.",
    "On the {win} branch, inspect {p_assign}: return HI/YES when amp is at least {tau_str}, or else LO/NO.",
    "Measure {p_assign} on the {win} branch and output HI/YES if amplitude is not below {tau_str}, else LO/NO.",
    "Using the {win} window, determine whether {p_assign} has normalized amplitude >= {tau_str}.",
    "Test {win} channel response for {p_assign} against threshold {tau_str}; output S1:HI/LO and ANS:YES/NO.",
    "For waveform {p_assign}, test whether the {win} channel amplitude reaches {tau_str} or higher.",
    "Given waveform {p_assign}, evaluate if {win} branch normalized amplitude meets {tau_str}.",
    "Select HI/YES if {win} channel normalized amp of {p_assign} is >= {tau_str}, else LO/NO.",
    "For {p_assign} on {win} branch, confirm whether normalized amplitude >= {tau_str}.",
    "Channel {win}: confirm if {p_assign} meets threshold {tau_str}; output S1 and ANS.",
    "Branch {win}: evaluate {p_assign} and select HI/YES if amp >= {tau_str}, else LO/NO.",
)

P2_STRONGER_TRAIN_TEMPLATES: tuple[str, ...] = (
    "{a_assign}, {b_assign}. Report the higher-power probe on the {win} channel.",
    "{a_assign}; {b_assign}. On {win} window, which waveform has higher normalized power?",
    "Compare normalized output power of {a_assign} vs {b_assign} on {win}. Pick stronger.",
    "On the {win} window, pick the stronger probe between {a_assign} and {b_assign}.",
    "Between {a_assign} and {b_assign} on {win}, report which has greater normalized power.",
    "On the {win} branch, compare {a_assign} against {b_assign} and return the higher-power probe.",
    "Inspect {win} branch power for {a_assign} vs {b_assign}; return the stronger probe.",
    "Between {a_assign} and {b_assign} on the {win} branch, choose the stronger output.",
    "Between {a_assign} and {b_assign} on the {win} branch, choose the probe with higher power.",
    "Assess normalized power on {win} for {a_assign} versus {b_assign}; output the higher-power probe.",
    "Given {a_assign} and {b_assign}, decide which waveform delivers more power on the {win} branch.",
    "On the {win} branch, evaluate {a_assign} vs {b_assign} and pick the higher-power waveform.",
    "On {win} branch, compare {a_assign} vs {b_assign}. Select the stronger-power probe.",
    "Compare {a_assign} and {b_assign} on {win} channel; confirm which delivers higher normalized power.",
    "Branch {win}: compare {a_assign} vs {b_assign}; select the higher-power output.",
)

P3_TRAIN_DIVERSE_TEMPLATES: tuple[str, ...] = (
    "Probe {p_assign}. Pick trusted window (SAFE if accepted, OLD on fallback); verify amp >= {tau_str}.",
    "{p_assign}. Select SAFE if update trusted else OLD; then test amp >= {tau_str} on selected window.",
    "Gate {p_assign} by trust status (SAFE/OLD) and check if selected window amp >= {tau_str}.",
    "First choose SAFE if update trusted else OLD; then for {p_assign} check if amp >= {tau_str}.",
    "Verify trust status (SAFE/OLD) and check whether normalized amplitude of {p_assign} reaches {tau_str}.",
    "Inspect trust status (SAFE when update_accepted else OLD), then verify if {p_assign} reaches amp >= {tau_str}.",
    "Select SAFE when update_accepted is true otherwise OLD, and test if {p_assign} normalized amplitude is at least {tau_str}.",
    "Determine window trust (SAFE or OLD on fallback) and evaluate whether {p_assign} exceeds or equals {tau_str}.",
    "Using fallback gating (OLD unless update accepted -> SAFE), determine if {p_assign} achieves normalized amplitude >= {tau_str}.",
    "Using safety-gate fallback (OLD on fallback, SAFE when update accepted), test whether {p_assign} reaches amp >= {tau_str}.",
    "For waveform {p_assign}, resolve fallback window (OLD if rejected, SAFE if update accepted) and check if amp >= {tau_str}.",
    "Apply trust fallback (OLD unless update accepted -> SAFE) to {p_assign}; check whether normalized amplitude >= {tau_str}.",
    "Route {p_assign} to the SAFE channel if update_accepted else OLD channel; check amp >= {tau_str}.",
    "For {p_assign}, pick SAFE branch when accepted or OLD branch on fallback, and test normalized amp >= {tau_str}.",
    "Use SAFE channel when update trusted else OLD channel for {p_assign}; output whether amp >= {tau_str}.",
    "Evaluate {p_assign} on the SAFE branch if accepted, otherwise OLD branch; report YES if normalized amp >= {tau_str} else NO.",
)

TRAIN_INTERVENTION_PARAPHRASES: dict[str, tuple[str, ...]] = {
    "P1": (
        "Evaluate {p_assign} on {win}: report HI/YES if amp >= {tau_str}, else LO/NO.",
        "Probe {p_assign}. Check if {win} response amplitude meets or exceeds {tau_str}.",
        "{p_assign}. On {win} window, is normalized amp >= {tau_str}? Output S1 and ANS.",
        "For waveform {p_assign}, test whether the {win} channel amplitude reaches {tau_str} or higher.",
    ),
    "P2": (
        "{a_assign}, {b_assign}. Report the higher-power probe on the {win} channel.",
        "{a_assign}; {b_assign}. On {win} window, which waveform has higher normalized power?",
        "Compare normalized output power of {a_assign} vs {b_assign} on {win}. Pick stronger.",
        "Between {a_assign} and {b_assign} on the {win} branch, choose the stronger output.",
        "Assess normalized power on {win} for {a_assign} versus {b_assign}; output the higher-power probe.",
        "Given {a_assign} and {b_assign}, decide which waveform delivers more power on the {win} branch.",
    ),
    "P3": (
        "Probe {p_assign}. Pick trusted window (SAFE if accepted, OLD on fallback); verify amp >= {tau_str}.",
        "{p_assign}. Select SAFE if update trusted else OLD; then test amp >= {tau_str} on selected window.",
        "Gate {p_assign} by trust status (SAFE/OLD) and check if selected window amp >= {tau_str}.",
        "Using fallback gating (OLD unless update accepted -> SAFE), determine if {p_assign} achieves normalized amplitude >= {tau_str}.",
        "Using safety-gate fallback (OLD on fallback, SAFE when update accepted), test whether {p_assign} reaches amp >= {tau_str}.",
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

_COEFF_RATIO_PAIRS: tuple[tuple[float, float], ...] = (
    (1.25, 0.15),
    (1.18, 0.16),
    (1.32, 0.18),
    (1.40, 0.12),
)
_FLOAT_TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_])(\d+\.\d+)(?![A-Za-z0-9_])")
_RESIDUAL_THRESH_RE = re.compile(r"(?<![A-Za-z0-9_])(\d+\.\d+)(?![A-Za-z0-9_])")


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
    opp_win = ans_old != ans_safe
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
        pieces.append(f"{name}={replacements[name]}" if name in replacements else prompt[s0:s1])
        cursor = s1
    pieces.append(prompt[cursor:])
    return "".join(pieces)


def _replace_last_threshold(prompt: str, new_thresh_str: str) -> str:
    spans = _extract_assign_spans(prompt)
    assign_ranges = [(s0, s1) for (_name, (s0, s1, _e)) in spans.items()]
    matches = []
    for m in _FLOAT_TOKEN_RE.finditer(prompt):
        if not any(s0 <= m.start() and m.end() <= s1 for (s0, s1) in assign_ranges):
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
        if bool(re.search(r"\bsafe\b", low)) and bool(re.search(r"\bold\b", low)):
            raise AssertionError(f"{primitive} prompt contains BOTH 'safe' and 'old': {prompt!r}")
    if primitive == "P2":
        _, residual = dl.extract_named_waveforms_and_residual(prompt)
        extra_floats = _FLOAT_TOKEN_RE.findall(residual)
        if extra_floats:
            raise AssertionError(f"P2 prompt contains non-waveform float(s) {extra_floats}: {prompt!r}")


def run_offline_shortcut_prechecks(rows: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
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

            ok1 = _pred_123(r1) == str(r1["target"])
            ok5 = _pred_123(r5) == str(r5["target"])
            c1_ok += int(ok1)
            c5_ok += int(ok5)
            pair_ok += int(ok1 and ok5)
        if pair_ok != 0:
            raise AssertionError(
                f"Constant-threshold 1.23 shortcut did not fail cleanly on {prim}: {pair_ok}/{n_grp}"
            )
        const_123[prim] = {
            "pair_correct": pair_ok,
            "total_groups": n_grp,
            "pair_accuracy": pair_ok / float(n_grp),
            "c1_orig_correct": c1_ok,
            "c5_thresh_flip_correct": c5_ok,
        }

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

            ok1 = _pred_eq(r1) == str(r1["target"])
            ok4 = _pred_eq(r4) == str(r4["target"])
            c1_ok += int(ok1)
            c4_ok += int(ok4)
            pair_ok += int(ok1 and ok4)
        if pair_ok != 0:
            raise AssertionError(
                f"Support-only equal-weight shortcut did not fail cleanly on {prim}: {pair_ok}/{n_grp}"
            )
        equal_wt[prim] = {
            "pair_correct": pair_ok,
            "total_groups": n_grp,
            "pair_accuracy": pair_ok / float(n_grp),
            "c1_orig_correct": c1_ok,
            "c4_coeff_flip_correct": c4_ok,
        }

    return {
        "constant_threshold_1_23_on_c1_vs_c5": const_123,
        "support_equal_weight_on_c1_vs_c4": equal_wt,
    }


def load_locked_stage12_challenge_set(repo_root: Path | None = None) -> dict[str, Any]:
    """Load Stage 12 locked challenge set read-only after SHA-256 and shortcut checks."""
    root = (_REPO_ROOT if repo_root is None else Path(repo_root)).resolve()
    locked_dir = root / LOCKED_CS_REL_DIR
    dl._assert_no_symlink_components(locked_dir, stop_at=root)
    cs_path = locked_dir / "challenge_set.jsonl"
    manifest_path = locked_dir / "manifest.json"
    precheck_path = locked_dir / "shortcut_precheck_report.json"

    for p in (cs_path, manifest_path, precheck_path):
        dl._assert_no_symlink_components(p, stop_at=root)
        if not p.is_file():
            raise FileNotFoundError(f"Missing locked challenge set artifact: {p}")

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"), object_pairs_hook=dl._unique_object_hook)
    cs_sha = contracts.file_sha256(cs_path).lower()
    pre_sha = contracts.file_sha256(precheck_path).lower()
    if cs_sha != LOCKED_CS_SHA256 or manifest["artifact_sha256"]["challenge_set.jsonl"] != cs_sha:
        raise ValueError(f"Locked challenge_set.jsonl SHA-256 mismatch: {cs_sha}")
    if pre_sha != LOCKED_PRECHECK_SHA256 or manifest["artifact_sha256"]["shortcut_precheck_report.json"] != pre_sha:
        raise ValueError(f"Locked shortcut_precheck_report.json SHA-256 mismatch: {pre_sha}")

    if manifest["input_sha256"]["train_atomic.jsonl"] != dl.ALLOWED_INPUT_FILES["train_atomic.jsonl"]["sha256"]:
        raise ValueError("Locked manifest train_atomic.jsonl SHA-256 mismatch")
    if manifest["input_sha256"]["dev_atomic.jsonl"] != dl.ALLOWED_INPUT_FILES["dev_atomic.jsonl"]["sha256"]:
        raise ValueError("Locked manifest dev_atomic.jsonl SHA-256 mismatch")

    rows = dl.load_allowed_jsonl(cs_path, repo_root=root)
    if len(rows) != 768:
        raise ValueError(f"Expected 768 challenge rows, got {len(rows)}")

    precheck = run_offline_shortcut_prechecks(rows)
    c123 = precheck["constant_threshold_1_23_on_c1_vs_c5"]
    ceq = precheck["support_equal_weight_on_c1_vs_c4"]
    shortcut_pass = bool(
        c123["P1"]["pair_correct"] == 0
        and c123["P3"]["pair_correct"] == 0
        and ceq["P1"]["pair_correct"] == 0
        and ceq["P2"]["pair_correct"] == 0
        and ceq["P3"]["pair_correct"] == 0
    )
    return {
        "rows": rows,
        "manifest": manifest,
        "shortcut_precheck_report": precheck,
        "shortcut_pass": shortcut_pass,
        "groups_per_primitive": int(manifest["groups_per_primitive"]),
    }


def _wilson_ci(k: int, n: int, z: float = 1.959963984540054) -> list[float]:
    if n <= 0:
        return [0.0, 0.0]
    p = float(k) / float(n)
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return [max(0.0, center - half), min(1.0, center + half)]


def _single_cluster_boot(vals: Sequence[float], cluster_ids: Sequence[str], n_boot: int, seed: int) -> dict[str, Any]:
    d = np.asarray(vals, dtype=np.float64)
    if len(d) == 0:
        return {"n": 0, "n_clusters": 0, "point_diff": 0.0, "ci95": [0.0, 0.0], "lcb95_one_sided": 0.0}
    groups: dict[str, list[int]] = defaultdict(list)
    for idx, cid in enumerate(cluster_ids):
        groups[str(cid)].append(idx)
    g_keys = sorted(groups.keys())
    g_sums = np.array([float(np.sum(d[groups[k]])) for k in g_keys], dtype=np.float64)
    g_cnts = np.array([float(len(groups[k])) for k in g_keys], dtype=np.float64)
    rng = np.random.default_rng(int(seed))
    idx_draw = rng.integers(0, len(g_keys), size=(int(n_boot), len(g_keys)))
    boot_means = g_sums[idx_draw].sum(axis=1) / np.maximum(g_cnts[idx_draw].sum(axis=1), 1.0)
    return {
        "n": int(len(d)),
        "n_clusters": len(g_keys),
        "point_diff": float(np.mean(d)),
        "ci95": [float(np.percentile(boot_means, 2.5)), float(np.percentile(boot_means, 97.5))],
        "lcb95_one_sided": float(np.percentile(boot_means, 5.0)),
    }


def compute_challenge_breakdowns_v13(
    challenge_rows: Sequence[Mapping[str, Any]],
    scored_normal: Mapping[str, Any],
    *,
    seed: int = 12001,
) -> dict[str, Any]:
    """Compute condition breakdowns, paired flip rates, and pair-consistent symmetry metrics."""
    per_row = scored_normal["per_row"]
    assert len(per_row) == len(challenge_rows)

    by_cond: dict[str, list[dict[str, Any]]] = defaultdict(list)
    by_group: dict[tuple[str, str], dict[str, dict[str, Any]]] = defaultdict(dict)
    raw_by_group: dict[tuple[str, str], dict[str, Mapping[str, Any]]] = defaultdict(dict)

    for row, rec in zip(challenge_rows, per_row):
        cond = str(row["condition"])
        prim = str(row["primitive"]).upper()
        gid = str(row["group_id"])
        by_cond[cond].append(rec)
        by_group[(prim, gid)][cond] = rec
        raw_by_group[(prim, gid)][cond] = row

    cond_acc = {
        cond: {
            "n": len(recs),
            "exact_acc": float(sum(1 for r in recs if r["exact_ok"]) / max(1, len(recs))),
            "ans_acc": float(sum(1 for r in recs if r["ans_ok"]) / max(1, len(recs))),
            "legal_rate": float(sum(1 for r in recs if r["legal"]) / max(1, len(recs))),
            "syntax_legal_rate": float(
                sum(1 for r in recs if r.get("syntax_legal", r["legal"])) / max(1, len(recs))
            ),
            "pair_inconsistent_count": sum(
                1 for r in recs if r.get("syntax_legal", False) and not r.get("pair_consistent", True)
            ),
        }
        for cond, recs in sorted(by_cond.items())
    }

    ood_recs = by_cond.get("8_ood_template", [])
    ood_by_prim: dict[str, dict[str, Any]] = {}
    for prim in ("P1", "P2", "P3"):
        sub = [r for r in ood_recs if r["primitive"] == prim]
        ood_by_prim[prim] = {
            "n": len(sub),
            "exact_acc": float(sum(1 for r in sub if r["exact_ok"]) / max(1, len(sub))),
            "legal_rate": float(sum(1 for r in sub if r["legal"]) / max(1, len(sub))),
        }

    w_vals: list[float] = []
    w_gids: list[str] = []
    q_vals: list[float] = []
    q_gids: list[str] = []
    cf_vals: list[float] = []
    thresh_vals: list[float] = []
    thresh_p1: list[float] = []
    thresh_p3: list[float] = []
    dir_vals: list[float] = []
    symm_vals: list[float] = []
    symm_exact_vals: list[float] = []
    d_donor_hits: list[float] = []
    d_orig_hits: list[float] = []

    for (prim, gid), gmap in sorted(by_group.items()):
        r1 = gmap.get("1_orig")
        r2 = gmap.get("2_w_flip")
        r4 = gmap.get("4_coeff_flip")
        r5 = gmap.get("5_thresh_dir_flip")
        r7 = gmap.get("7_symm_perm")

        if r1 is not None and r2 is not None:
            w_vals.append(1.0 if (r1["exact_ok"] and r2["exact_ok"]) else 0.0)
            w_gids.append(f"{prim}:{gid}")
            if prim in ("P1", "P2") and r2["tgt_ans"] != r1["tgt_ans"]:
                d_donor_hits.append(1.0 if r2["ans_ok"] else 0.0)
                d_orig_hits.append(1.0 if (r2["legal"] and r2["pred_ans"] == r1["tgt_ans"]) else 0.0)

        if r1 is not None and r4 is not None:
            both_4 = 1.0 if (r1["exact_ok"] and r4["exact_ok"]) else 0.0
            cf_vals.append(both_4)
            q_vals.append(both_4)
            q_gids.append(f"{prim}:{gid}")

        if r1 is not None and r5 is not None:
            both_5 = 1.0 if (r1["exact_ok"] and r5["exact_ok"]) else 0.0
            q_vals.append(both_5)
            q_gids.append(f"{prim}:{gid}")
            if prim == "P1":
                thresh_vals.append(both_5)
                thresh_p1.append(both_5)
            elif prim == "P3":
                thresh_vals.append(both_5)
                thresh_p3.append(both_5)
            elif prim == "P2":
                dir_vals.append(both_5)

        if r1 is not None and r7 is not None:
            same_pred = bool(
                r1["legal"]
                and r7["legal"]
                and r1["pred_s1"] == r7["pred_s1"]
                and r1["pred_ans"] == r7["pred_ans"]
            )
            symm_vals.append(1.0 if same_pred else 0.0)
            symm_exact_vals.append(1.0 if (r1["exact_ok"] and r7["exact_ok"]) else 0.0)

    w_boot = _single_cluster_boot(w_vals, w_gids, n_boot=10000, seed=int(seed) + 701)
    q_boot = _single_cluster_boot(q_vals, q_gids, n_boot=10000, seed=int(seed) + 702)
    t_hits = int(sum(thresh_vals))
    d_hits = int(sum(dir_vals))

    return {
        "by_condition": cond_acc,
        "8_ood_template_by_primitive": ood_by_prim,
        "w_flip_both_acc": float(w_boot["point_diff"]),
        "w_flip_both_lcb95": float(w_boot["lcb95_one_sided"]),
        "w_flip_boot": w_boot,
        "q_flip_both_acc": float(q_boot["point_diff"]),
        "q_flip_both_lcb95": float(q_boot["lcb95_one_sided"]),
        "q_flip_boot": q_boot,
        "coeff_flip_both_acc": float(np.mean(cf_vals)) if cf_vals else 0.0,
        "thresh_flip_both_acc": float(np.mean(thresh_vals)) if thresh_vals else 0.0,
        "thresh_flip_both_n": len(thresh_vals),
        "thresh_flip_both_ci95": _wilson_ci(t_hits, len(thresh_vals)),
        "thresh_flip_P1_acc": float(np.mean(thresh_p1)) if thresh_p1 else 0.0,
        "thresh_flip_P3_acc": float(np.mean(thresh_p3)) if thresh_p3 else 0.0,
        "dir_flip_both_acc": float(np.mean(dir_vals)) if dir_vals else 0.0,
        "dir_flip_both_n": len(dir_vals),
        "dir_flip_both_ci95": _wilson_ci(d_hits, len(dir_vals)),
        "symm_perm_stability": float(np.mean(symm_vals)) if symm_vals else 0.0,
        "symm_perm_exact_acc": float(np.mean(symm_exact_vals)) if symm_exact_vals else 0.0,
        "d_subset_n": len(d_donor_hits),
        "d_donor_ans_acc": float(np.mean(d_donor_hits)) if d_donor_hits else 0.0,
        "d_orig_ans_acc": float(np.mean(d_orig_hits)) if d_orig_hits else 0.0,
    }


def _effective_gated_eval(prompt: str, packet_hex: str) -> dict[str, Any]:
    """Evaluate target & margin under physical ``apply_per_window_gating`` semantics."""
    ev = evaluate_quantized_atomic(prompt, packet_hex)
    unp = dl.unpack_packet_hex(packet_hex)
    vo = bool(unp["flags"]["valid_old"])
    vn = bool(unp["flags"]["valid_new"])
    fb = bool(unp["flags"]["fallback_used"])
    m_old_raw = (unp["q_old"].real ** 2 + unp["q_old"].imag ** 2).astype(np.float64)
    m_safe_raw = (unp["q_safe"].real ** 2 + unp["q_safe"].imag ** 2).astype(np.float64)
    m_old_eff = m_old_raw if vo else np.zeros_like(m_old_raw)
    m_safe_eff = m_safe_raw if vn else (m_old_eff if (vo and fb) else np.zeros_like(m_safe_raw))

    def _eff_pow(m_vec: np.ndarray, v: np.ndarray) -> float:
        denom = float(np.vdot(v, v).real)
        if denom <= 0.0:
            return 0.0
        v_sq = (v.real * v.real + v.imag * v.imag).astype(np.float64)
        return float(np.dot(m_vec, v_sq)) / denom

    def _eff_amp(m_vec: np.ndarray, v: np.ndarray) -> float:
        return math.sqrt(max(0.0, _eff_pow(m_vec, v)))

    prim = str(ev["primitive"]).upper()
    if prim == "P2":
        want_weaker = ev["direction"] == "weaker"
        pa_o = _eff_pow(m_old_eff, ev["waves"]["A"])
        pb_o = _eff_pow(m_old_eff, ev["waves"]["B"])
        pa_s = _eff_pow(m_safe_eff, ev["waves"]["A"])
        pb_s = _eff_pow(m_safe_eff, ev["waves"]["B"])
        ans_o = ("A" if pa_o <= pb_o else "B") if want_weaker else ("A" if pa_o >= pb_o else "B")
        ans_s = ("A" if pa_s <= pb_s else "B") if want_weaker else ("A" if pa_s >= pb_s else "B")
        win = ev["active_window"]
        pick = ans_s if win == "safe" else ans_o
        margin = abs(pa_s - pb_s) if win == "safe" else abs(pa_o - pb_o)
        opp_min = min(abs(pa_o - pb_o), abs(pa_s - pb_s))
        return {
            "target": f"S1:{pick} ANS:{pick}",
            "margin": float(margin),
            "opp_window_answer": (ans_o != ans_s),
            "opp_window_min_margin": float(opp_min),
        }

    thresh = float(ev["threshold"])
    v_p = ev["waves"]["P"]
    amp_o = _eff_amp(m_old_eff, v_p)
    amp_s = _eff_amp(m_safe_eff, v_p)
    ans_o = "YES" if amp_o >= thresh else "NO"
    ans_s = "YES" if amp_s >= thresh else "NO"
    win = ev["active_window"]
    if prim == "P3":
        trusted = bool(unp["flags"]["update_accepted"])
        s1 = "SAFE" if trusted else "OLD"
        ans = ans_s if trusted else ans_o
        margin = abs(amp_s - thresh) if trusted else abs(amp_o - thresh)
        tgt = f"S1:{s1} ANS:{ans}"
    else:
        ans = ans_s if win == "safe" else ans_o
        margin = abs(amp_s - thresh) if win == "safe" else abs(amp_o - thresh)
        tgt = f"S1:{'HI' if ans == 'YES' else 'LO'} ANS:{ans}"
    return {
        "target": tgt,
        "margin": float(margin),
        "opp_window_answer": (ans_o != ans_s),
        "opp_window_min_margin": float(min(abs(amp_o - thresh), abs(amp_s - thresh))),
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
    cand_indices = rng.choice(n, size=min(n, 160), replace=False).tolist()
    pass_specs = (
        [(cand_indices, True), (range(n), True), (cand_indices, False), (range(n), False)]
        if want_flip
        else [(cand_indices, False), (range(n), False)]
    )
    for pass_list, require_opp in pass_specs:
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
            if require_opp and (not ev["opp_window_answer"] or ev["opp_window_min_margin"] < 0.05):
                continue
            ev_eff = _effective_gated_eval(orig_prompt, cand_hex)
            if ev_eff["target"] != ev["target"] or ev_eff["margin"] < min_m:
                continue
            if require_opp and (
                not ev_eff["opp_window_answer"] or ev_eff["opp_window_min_margin"] < 0.05
            ):
                continue
            return (did, cand_hex, ev)
    return None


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


def _build_p2_dir_flip_prompt(
    orig_row: Mapping[str, Any],
    orig_ev: Mapping[str, Any],
    g_idx: int,
) -> tuple[str, dict[str, Any]]:
    orig_prompt = str(orig_row["prompt"])
    pkt_hex = str(orig_row["packet_hex"])
    orig_target = str(orig_row["target"])
    spans = _extract_assign_spans(orig_prompt)
    tpl = P2_WEAKER_DIR_FLIP_TEMPLATES[g_idx % len(P2_WEAKER_DIR_FLIP_TEMPLATES)]
    cand_prompt = tpl.format(
        a_assign=f"A={spans['A'][2]}",
        b_assign=f"B={spans['B'][2]}",
        win=orig_ev["active_window"],
    )
    ev = evaluate_quantized_atomic(cand_prompt, pkt_hex)
    if ev["target"] == orig_target or ev["margin"] < 0.10:
        raise ValueError(f"Failed P2 dir_flip for {orig_row['example_id']}")
    return cand_prompt, ev


def _build_train_symm_perm_item(
    orig_row: Mapping[str, Any],
    orig_ev: Mapping[str, Any],
    rng: np.random.Generator,
) -> tuple[str, str, dict[str, Any]]:
    orig_prompt = str(orig_row["prompt"])
    unp = dl.unpack_packet_hex(str(orig_row["packet_hex"]))
    all_supp = tuple(sorted({j for vec in orig_ev["waves"].values() for j in _support_indices(vec)}))
    if len(all_supp) == 0 or 0 in all_supp:
        raise ValueError(f"train_safe symm_perm requires modes 1..7 support, got {all_supp}")

    pi: list[int] | None = None
    for _ in range(4096):
        sub = [1, 2, 3, 4, 5, 6, 7]
        perm_sub = rng.permutation(sub).tolist()
        cand = [0] + perm_sub
        if any(cand[j] == j for j in range(1, 8)):
            continue
        bad = False
        for vec in orig_ev["waves"].values():
            mapped = tuple(sorted(cand[j] for j in _support_indices(vec)))
            if 0 in mapped or mapped in _TRAIN_SAFE_EXCLUDED_SUPPORTS or (len(mapped) == 2 and mapped not in _TRAIN_SUPPORTS_SET):
                bad = True
                break
        if not bad:
            pi = cand
            break
    if pi is None:
        raise ValueError(f"Failed train_safe derangement for {orig_row.get('example_id')}")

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


def _render_train_diverse_prompt(
    orig_row: Mapping[str, Any],
    orig_ev: Mapping[str, Any],
    rng: np.random.Generator,
    *,
    force_direction: str | None = None,
    override_tau: float | None = None,
    tau_decimals: int | None = None,
    coeff_decimals: int = 2,
    explicit_mul: bool = False,
    leading_plus: bool = False,
) -> tuple[str, dict[str, Any]]:
    """Render a train-only diverse phrasing & numeric-format prompt verified by evaluate_quantized_atomic."""
    prim = str(orig_row["primitive"]).upper()
    pkt_hex = str(orig_row["packet_hex"])
    win = str(orig_ev["active_window"])

    def _fmt_wave(name: str, vec: np.ndarray) -> str:
        expr = _format_atomic_expr(
            vec, decimals=coeff_decimals, explicit_mul=explicit_mul, leading_plus=leading_plus
        )
        return f"{name}={expr}"

    if prim in ("P1", "P3"):
        p_vec = orig_ev["waves"]["P"]
        p_assign = _fmt_wave("P", p_vec)
        tau_val = float(override_tau) if override_tau is not None else float(orig_ev["threshold"])
        t_dec = int(tau_decimals) if tau_decimals is not None else int(rng.choice([1, 2, 3], p=[0.2, 0.6, 0.2]))
        tau_str = f"{tau_val:.{t_dec}f}"
        tpl_pool = P1_TRAIN_DIVERSE_TEMPLATES if prim == "P1" else P3_TRAIN_DIVERSE_TEMPLATES
        tpl = str(tpl_pool[int(rng.integers(0, len(tpl_pool)))])
        cand_prompt = tpl.format(p_assign=p_assign, win=win, tau_str=tau_str)
    else:
        a_assign = _fmt_wave("A", orig_ev["waves"]["A"])
        b_assign = _fmt_wave("B", orig_ev["waves"]["B"])
        want_weaker = (
            (force_direction == "weaker")
            if force_direction is not None
            else (str(orig_ev.get("direction", "stronger")) == "weaker")
        )
        tpl_pool = P2_WEAKER_DIR_FLIP_TEMPLATES if want_weaker else P2_STRONGER_TRAIN_TEMPLATES
        tpl = str(tpl_pool[int(rng.integers(0, len(tpl_pool)))])
        cand_prompt = tpl.format(a_assign=a_assign, b_assign=b_assign, win=win)

    _check_prompt_hygiene(prim, cand_prompt)
    ev = evaluate_quantized_atomic(cand_prompt, pkt_hex)
    return cand_prompt, ev


def generate_train_diverse_format_rows(
    train_rows: Sequence[Mapping[str, Any]],
    seed: int = 12002,
    n_rows: int = 2048,
) -> list[dict[str, Any]]:
    """Generate diverse train-only template/numeric variants (zero OOD leak)."""
    rng = np.random.default_rng(int(seed) + 404)
    by_prim: dict[str, list[Mapping[str, Any]]] = {"P1": [], "P2": [], "P3": []}
    for r in train_rows:
        by_prim[str(r["primitive"]).upper()].append(r)

    out: list[dict[str, Any]] = []
    prims = ("P1", "P2", "P3")
    cursors = {"P1": 0, "P2": 0, "P3": 0}
    for k in range(int(n_rows)):
        prim = prims[k % 3]
        pool = by_prim[prim]
        if not pool:
            continue
        row = pool[cursors[prim] % len(pool)]
        cursors[prim] += 1
        orig_prompt = str(row["prompt"])
        orig_pkt = str(row["packet_hex"])
        orig_ev = evaluate_quantized_atomic(orig_prompt, orig_pkt)

        coeff_dec = int(rng.choice([1, 2, 3], p=[0.2, 0.55, 0.25]))
        tau_dec = int(rng.choice([1, 2, 3], p=[0.2, 0.55, 0.25]))
        emul = bool(rng.random() < 0.35)
        lplus = bool(rng.random() < 0.35)

        override_tau: float | None = None
        force_dir: str | None = None
        if prim in ("P1", "P3"):
            w = dl.unpack_packet_hex(orig_pkt)["q_safe" if orig_ev["active_window"] == "safe" else "q_old"]
            amp = _norm_amp(w, orig_ev["waves"]["P"])
            if rng.random() < 0.70:
                want_yes = (k // 3) % 2 == 0
                if want_yes and amp >= 0.16:
                    hi_t = max(0.08, amp - 0.08)
                    lo_t = max(0.08, amp - 0.85)
                    override_tau = round(float(rng.uniform(min(lo_t, hi_t), hi_t)), tau_dec)
                elif not want_yes:
                    lo_t = amp + 0.08
                    hi_t = min(2.85, amp + 0.85)
                    override_tau = round(float(rng.uniform(lo_t, max(lo_t + 0.05, hi_t))), tau_dec)
        else:
            force_dir = "weaker" if ((k // 3) % 2 == 1) else "stronger"

        cand_prompt, cand_ev = _render_train_diverse_prompt(
            row,
            orig_ev,
            rng,
            force_direction=force_dir,
            override_tau=override_tau,
            tau_decimals=tau_dec,
            coeff_decimals=coeff_dec,
            explicit_mul=emul,
            leading_plus=lplus,
        )
        if cand_ev["margin"] < 0.04:
            cand_prompt, cand_ev = _render_train_diverse_prompt(
                row,
                orig_ev,
                rng,
                force_direction=force_dir,
                override_tau=override_tau,
                tau_decimals=2,
                coeff_decimals=2,
                explicit_mul=emul,
                leading_plus=lplus,
            )
        out.append(
            {
                "example_id": f"train_div_{k:04d}_{prim}",
                "record_id": str(row.get("record_id", row["example_id"])),
                "source_example_id": str(row["example_id"]),
                "primitive": prim,
                "intervention_type": "train_diverse",
                "active_window": str(cand_ev["active_window"]),
                "direction": str(cand_ev.get("direction", "stronger")) if prim == "P2" else None,
                "prompt": cand_prompt,
                "packet_hex": orig_pkt,
                "target": str(cand_ev["target"]),
                "margin": float(cand_ev["margin"]),
            }
        )
    return out


def generate_crossed_threshold_pairs(
    train_rows: Sequence[Mapping[str, Any]],
    seed: int = 12002,
    n_pairs: int = 1024,
) -> list[tuple[dict[str, Any], dict[str, Any]]]:
    """Build linked 3-level (u_L < tau_L < u_M < tau_H < u_H) & crossed P1/P3 pairs (75% wording-matched)."""
    rng = np.random.default_rng(int(seed) + 505)
    cands_by_cell: dict[tuple[str, str], list[tuple[Mapping[str, Any], dict[str, Any], float]]] = {
        ("P1", "old"): [],
        ("P1", "safe"): [],
        ("P3", "old"): [],
        ("P3", "safe"): [],
    }
    cands: dict[str, list[tuple[Mapping[str, Any], dict[str, Any], float]]] = {"P1": [], "P3": []}
    for r in train_rows:
        prim = str(r["primitive"]).upper()
        if prim not in ("P1", "P3"):
            continue
        ev = evaluate_quantized_atomic(str(r["prompt"]), str(r["packet_hex"]))
        ev_eff = _effective_gated_eval(str(r["prompt"]), str(r["packet_hex"]))
        if ev_eff["target"] != ev["target"]:
            continue
        w = dl.unpack_packet_hex(str(r["packet_hex"]))["q_safe" if ev["active_window"] == "safe" else "q_old"]
        amp = _norm_amp(w, ev["waves"]["P"])
        if amp >= 0.22:
            item = (r, ev, amp)
            cands[prim].append(item)
            win = str(ev["active_window"])
            if (prim, win) in cands_by_cell:
                cands_by_cell[(prim, win)].append(item)

    low_amp = {p: [x for x in lst if x[2] <= 0.90] for p, lst in cands.items()}
    high_amp = {p: [x for x in lst if x[2] >= 1.50] for p, lst in cands.items()}
    low_amp_opp = {p: [x for x in lst if bool(x[1].get("opp_window_answer", False))] for p, lst in low_amp.items()}
    high_amp_opp = {p: [x for x in lst if bool(x[1].get("opp_window_answer", False))] for p, lst in high_amp.items()}
    all_amp_opp = {p: [x for x in lst if bool(x[1].get("opp_window_answer", False))] for p, lst in cands.items()}
    all_amp = cands

    def _make_row(ex_id: str, row: Mapping[str, Any], prim: str, prompt: str, ev: Mapping[str, Any], role: str) -> dict[str, Any]:
        return {
            "example_id": ex_id,
            "record_id": str(row.get("record_id", row["example_id"])),
            "primitive": prim,
            "intervention_type": "thresh_pair",
            "group_role": role,
            "prompt": prompt,
            "packet_hex": str(row["packet_hex"]),
            "target": str(ev["target"]),
            "margin": float(ev["margin"]),
        }

    def _render_matched_thresh_pair(
        row: Mapping[str, Any],
        orig_ev: Mapping[str, Any],
        prim: str,
        tau_yes: float,
        tau_no: float,
        idx_tag: int,
    ) -> tuple[dict[str, Any], dict[str, Any]] | None:
        same_wording = bool(rng.random() < 0.75)
        if same_wording:
            if rng.random() < 0.35:
                base_p = str(row["prompt"])
            else:
                base_p, _ = _render_train_diverse_prompt(
                    row, orig_ev, rng, override_tau=tau_yes, tau_decimals=2, coeff_decimals=2
                )
            p_yes = _replace_last_threshold(base_p, f"{tau_yes:.2f}")
            p_no = _replace_last_threshold(base_p, f"{tau_no:.2f}")
            ev_yes = evaluate_quantized_atomic(p_yes, str(row["packet_hex"]))
            ev_no = evaluate_quantized_atomic(p_no, str(row["packet_hex"]))
        else:
            p_yes, ev_yes = _render_train_diverse_prompt(
                row, orig_ev, rng, override_tau=tau_yes, tau_decimals=2, coeff_decimals=2
            )
            p_no, ev_no = _render_train_diverse_prompt(
                row, orig_ev, rng, override_tau=tau_no, tau_decimals=2, coeff_decimals=2
            )
        if ev_yes["target"] == ev_no["target"]:
            return None
        r_yes = _make_row(f"pair_t_{idx_tag:04d}_yes", row, prim, p_yes, ev_yes, "middle_thresh")
        r_no = _make_row(f"pair_t_{idx_tag:04d}_no", row, prim, p_no, ev_no, "middle_thresh")
        return (r_yes, r_no) if (rng.random() < 0.5) else (r_no, r_yes)

    def _pick_linked_outer_pair(
        prim: str,
        win: str,
        tau_L: float,
        tau_H: float,
        idx_tag: int,
    ) -> tuple[dict[str, Any], dict[str, Any]] | None:
        pool = cands_by_cell.get((prim, win), [])
        low_cands = [x for x in pool if x[2] <= tau_L - 0.10]
        high_cands = [x for x in pool if x[2] >= tau_H + 0.10]
        if not low_cands or not high_cands:
            return None
        row_l, ev_l, _ = low_cands[int(rng.integers(0, len(low_cands)))]
        row_h, ev_h, _ = high_cands[int(rng.integers(0, len(high_cands)))]
        tau_ctrl = tau_L if (idx_tag % 2 == 0) else tau_H
        tpl_pool = P1_TRAIN_DIVERSE_TEMPLATES if prim == "P1" else P3_TRAIN_DIVERSE_TEMPLATES
        tpl = str(tpl_pool[int(rng.integers(0, len(tpl_pool)))])
        p_l = tpl.format(
            p_assign=f"P={_format_atomic_expr(ev_l['waves']['P'], decimals=2)}",
            win=win,
            tau_str=f"{tau_ctrl:.2f}",
        )
        p_h = tpl.format(
            p_assign=f"P={_format_atomic_expr(ev_h['waves']['P'], decimals=2)}",
            win=win,
            tau_str=f"{tau_ctrl:.2f}",
        )
        _check_prompt_hygiene(prim, p_l)
        _check_prompt_hygiene(prim, p_h)
        ev_ctrl_l = evaluate_quantized_atomic(p_l, str(row_l["packet_hex"]))
        ev_ctrl_h = evaluate_quantized_atomic(p_h, str(row_h["packet_hex"]))
        if ev_ctrl_l["target"] == ev_ctrl_h["target"]:
            return None
        if prim == "P3" and ev_ctrl_l["target"].split()[0] != ev_ctrl_h["target"].split()[0]:
            return None
        r_l = _make_row(f"pair_t_{idx_tag:04d}_outL", row_l, prim, p_l, ev_ctrl_l, "outer_packet_ctrl")
        r_h = _make_row(f"pair_t_{idx_tag:04d}_outH", row_h, prim, p_h, ev_ctrl_h, "outer_packet_ctrl")
        return (r_l, r_h) if (rng.random() < 0.5) else (r_h, r_l)

    pairs: list[tuple[dict[str, Any], dict[str, Any]]] = []
    for k in range(int(n_pairs)):
        prim = "P1" if (k % 2 == 0) else "P3"
        bucket_type = (k // 2) % 3
        want_opp = bool((k // 2) % 2 == 0)
        if bucket_type == 0 and low_amp[prim]:
            pool_0 = low_amp_opp[prim] if (want_opp and low_amp_opp[prim]) else low_amp[prim]
            row, orig_ev, amp = pool_0[int(rng.integers(0, len(pool_0)))]
            lo_y, hi_y = max(0.16, amp - 0.35), max(0.16, amp - 0.10)
            tau_yes = round(float(rng.uniform(min(lo_y, hi_y), hi_y)), 2)
            lo_n, hi_n = amp + 0.10, min(0.99, amp + 0.40)
            tau_no = round(float(rng.uniform(lo_n, max(lo_n, hi_n))), 2)
        elif bucket_type == 1 and high_amp[prim]:
            pool_1 = high_amp_opp[prim] if (want_opp and high_amp_opp[prim]) else high_amp[prim]
            row, orig_ev, amp = pool_1[int(rng.integers(0, len(pool_1)))]
            lo_y, hi_y = max(1.41, amp - 0.45), max(1.41, amp - 0.10)
            tau_yes = round(float(rng.uniform(min(lo_y, hi_y), hi_y)), 2)
            lo_n, hi_n = amp + 0.10, min(2.70, amp + 0.45)
            tau_no = round(float(rng.uniform(lo_n, max(lo_n, hi_n))), 2)
        else:
            pool_2 = all_amp_opp[prim] if (want_opp and all_amp_opp[prim]) else all_amp[prim]
            row, orig_ev, amp = pool_2[int(rng.integers(0, len(pool_2)))]
            if rng.random() < 0.35:
                tau_yes = round(max(0.16, amp - float(rng.uniform(0.10, 0.22))), 2)
                tau_no = round(min(2.70, amp + float(rng.uniform(0.10, 0.22))), 2)
            else:
                orig_tau = float(orig_ev["threshold"])
                if amp >= orig_tau + 0.10:
                    tau_yes = orig_tau
                    tau_no = round(min(2.70, amp + float(rng.uniform(0.12, 0.70))), 2)
                elif amp <= orig_tau - 0.10:
                    tau_no = orig_tau
                    tau_yes = round(max(0.16, amp - float(rng.uniform(0.12, 0.70))), 2)
                else:
                    tau_yes = round(max(0.16, amp - float(rng.uniform(0.10, 0.55))), 2)
                    tau_no = round(min(2.70, amp + float(rng.uniform(0.10, 0.55))), 2)

        # Every 4th pair (25% of slots), try emitting the outer fixed-prompt packet control from the linked 3-level group
        if (k // 2) % 4 == 3:
            outer_pair = _pick_linked_outer_pair(prim, str(orig_ev["active_window"]), tau_yes, tau_no, k)
            if outer_pair is not None:
                pairs.append(outer_pair)
                continue

        mid_pair = _render_matched_thresh_pair(row, orig_ev, prim, tau_yes, tau_no, k)
        if mid_pair is not None:
            pairs.append(mid_pair)
    return pairs


def generate_p2_direction_pairs(
    train_rows: Sequence[Mapping[str, Any]],
    seed: int = 12002,
    n_pairs: int = 1024,
) -> list[tuple[dict[str, Any], dict[str, Any]]]:
    """Build source-matched P2 stronger-vs-weaker pairs balanced across A>B/B>A, 50% opp=1, 75% wording-matched."""
    rng = np.random.default_rng(int(seed) + 606)
    cells: dict[tuple[str, bool], list[tuple[Mapping[str, Any], dict[str, Any]]]] = {
        ("A", True): [],
        ("A", False): [],
        ("B", True): [],
        ("B", False): [],
    }
    p2_by_ans: dict[str, list[tuple[Mapping[str, Any], dict[str, Any]]]] = {"A": [], "B": []}
    for r in train_rows:
        if str(r["primitive"]).upper() != "P2":
            continue
        ev = evaluate_quantized_atomic(str(r["prompt"]), str(r["packet_hex"]))
        ev_eff = _effective_gated_eval(str(r["prompt"]), str(r["packet_hex"]))
        if ev_eff["target"] != ev["target"]:
            continue
        ans = "A" if str(r["target"]).strip() == "S1:A ANS:A" else "B"
        opp = bool(ev.get("opp_window_answer", False))
        cells[(ans, opp)].append((r, ev))
        p2_by_ans[ans].append((r, ev))
    assert len(p2_by_ans["A"]) > 0 and len(p2_by_ans["B"]) > 0

    cell_order = (("A", True), ("B", True), ("A", False), ("B", False))
    pairs: list[tuple[dict[str, Any], dict[str, Any]]] = []
    for k in range(int(n_pairs)):
        ans_k, opp_k = cell_order[k % 4]
        pool = cells[(ans_k, opp_k)] or p2_by_ans[ans_k]
        row, orig_ev = pool[int(rng.integers(0, len(pool)))]
        orig_pkt = str(row["packet_hex"])
        win = str(orig_ev["active_window"])

        same_wording = bool(rng.random() < 0.75)
        if same_wording:
            twin_s, twin_w = P2_MATCHED_DIR_TWIN_TEMPLATES[int(rng.integers(0, len(P2_MATCHED_DIR_TWIN_TEMPLATES)))]
            a_assign = f"A={_format_atomic_expr(orig_ev['waves']['A'], decimals=2)}"
            b_assign = f"B={_format_atomic_expr(orig_ev['waves']['B'], decimals=2)}"
            p_strong = twin_s.format(a_assign=a_assign, b_assign=b_assign, win=win)
            p_weak = twin_w.format(a_assign=a_assign, b_assign=b_assign, win=win)
            _check_prompt_hygiene("P2", p_strong)
            _check_prompt_hygiene("P2", p_weak)
            ev_strong = evaluate_quantized_atomic(p_strong, orig_pkt)
            ev_weak = evaluate_quantized_atomic(p_weak, orig_pkt)
        else:
            p_strong, ev_strong = _render_train_diverse_prompt(
                row, orig_ev, rng, force_direction="stronger", coeff_decimals=2
            )
            p_weak, ev_weak = _render_train_diverse_prompt(
                row, orig_ev, rng, force_direction="weaker", coeff_decimals=2
            )
        if ev_strong["target"] == ev_weak["target"]:
            continue
        r_s = {
            "example_id": f"pair_d_{k:04d}_s",
            "record_id": str(row.get("record_id", row["example_id"])),
            "source_id": str(row["example_id"]),
            "primitive": "P2",
            "intervention_type": "dir_pair",
            "active_window": win,
            "direction": "stronger",
            "opp_window_answer": bool(orig_ev.get("opp_window_answer", False)),
            "prompt": p_strong,
            "packet_hex": orig_pkt,
            "target": str(ev_strong["target"]),
            "margin": float(ev_strong["margin"]),
        }
        r_w = {
            "example_id": f"pair_d_{k:04d}_w",
            "record_id": str(row.get("record_id", row["example_id"])),
            "source_id": str(row["example_id"]),
            "primitive": "P2",
            "intervention_type": "dir_pair",
            "active_window": win,
            "direction": "weaker",
            "opp_window_answer": bool(orig_ev.get("opp_window_answer", False)),
            "prompt": p_weak,
            "packet_hex": orig_pkt,
            "target": str(ev_weak["target"]),
            "margin": float(ev_weak["margin"]),
        }
        if rng.random() < 0.5:
            pairs.append((r_s, r_w))
        else:
            pairs.append((r_w, r_s))
    return pairs


def generate_p2_direction_quartets(
    train_rows: Sequence[Mapping[str, Any]],
    seed: int = 12002,
    n_quartets: int = 512,
) -> list[tuple[dict[str, Any], dict[str, Any], dict[str, Any], dict[str, Any]]]:
    """Build matched (old/safe x stronger/weaker) P2 quartets from one source record.

    Each quartet ``(r_old_s, r_old_w, r_safe_s, r_safe_w)`` uses the exact same
    packet and A/B probe expressions, verified under ``_effective_gated_eval``,
    knot-tie guarded, with >=50% ``opp_window_answer=True`` and A/B balanced.
    """
    rng = np.random.default_rng(int(seed) + 609)
    cells: dict[tuple[str, bool], list[tuple[Mapping[str, Any], dict[str, Any]]]] = {
        ("A", True): [],
        ("A", False): [],
        ("B", True): [],
        ("B", False): [],
    }
    p2_by_ans: dict[str, list[tuple[Mapping[str, Any], dict[str, Any]]]] = {"A": [], "B": []}
    for r in train_rows:
        if str(r["primitive"]).upper() != "P2":
            continue
        pkt = str(r["packet_hex"])
        ev = evaluate_quantized_atomic(str(r["prompt"]), pkt)
        ev_eff = _effective_gated_eval(str(r["prompt"]), pkt)
        if ev_eff["target"] != ev["target"]:
            continue
        if float(ev_eff.get("opp_window_min_margin", 0.0)) < 0.05:
            continue
        a_expr = f"A={_format_atomic_expr(ev['waves']['A'], decimals=2)}"
        b_expr = f"B={_format_atomic_expr(ev['waves']['B'], decimals=2)}"
        waves_q, _ = dl.extract_named_waveforms_and_residual(f"{a_expr}, {b_expr}.")
        unp = dl.unpack_packet_hex(pkt)
        vo = bool(unp["flags"]["valid_old"])
        vn = bool(unp["flags"]["valid_new"])
        fb = bool(unp["flags"]["fallback_used"])
        m_old_raw = (unp["q_old"].real ** 2 + unp["q_old"].imag ** 2).astype(np.float64)
        m_safe_raw = (unp["q_safe"].real ** 2 + unp["q_safe"].imag ** 2).astype(np.float64)
        m_old_eff = m_old_raw if vo else np.zeros_like(m_old_raw)
        m_safe_eff = m_safe_raw if vn else (m_old_eff if (vo and fb) else np.zeros_like(m_safe_raw))
        va_sq = (waves_q["A"].real ** 2 + waves_q["A"].imag ** 2).astype(np.float64)
        vb_sq = (waves_q["B"].real ** 2 + waves_q["B"].imag ** 2).astype(np.float64)
        da = max(1e-12, float(np.vdot(waves_q["A"], waves_q["A"]).real))
        db = max(1e-12, float(np.vdot(waves_q["B"], waves_q["B"]).real))
        pa_o, pb_o = float(np.dot(m_old_eff, va_sq)) / da, float(np.dot(m_old_eff, vb_sq)) / db
        pa_s, pb_s = float(np.dot(m_safe_eff, va_sq)) / da, float(np.dot(m_safe_eff, vb_sq)) / db
        if min(abs(pa_o - pb_o), abs(pa_s - pb_s)) < 0.05:
            continue
        ans_old = "A" if pa_o >= pb_o else "B"
        ans_safe = "A" if pa_s >= pb_s else "B"
        opp_eff = bool(ans_old != ans_safe)
        cells[(ans_old, opp_eff)].append((r, ev))
        p2_by_ans[ans_old].append((r, ev))
    assert len(p2_by_ans["A"]) > 0 and len(p2_by_ans["B"]) > 0

    # 5/8 = 62.5% opp=True, exact 50/50 A/B balance
    cell_order = (
        ("A", True),
        ("B", True),
        ("A", False),
        ("B", False),
        ("A", True),
        ("B", True),
        ("A", True),
        ("B", False),
    )
    quartets: list[tuple[dict[str, Any], dict[str, Any], dict[str, Any], dict[str, Any]]] = []
    for k in range(int(n_quartets)):
        ans_k, opp_k = cell_order[k % len(cell_order)]
        pool = cells[(ans_k, opp_k)] or p2_by_ans[ans_k]
        cycle_idx = k // len(cell_order)
        use_twin = bool(rng.random() < 0.75)
        if use_twin:
            fam_idx = cycle_idx % len(P2_MATCHED_DIR_TWIN_TEMPLATES)
            family_id = f"twin_{fam_idx:02d}"
            twin_s, twin_w = P2_MATCHED_DIR_TWIN_TEMPLATES[fam_idx]
        else:
            s_idx = cycle_idx % len(P2_STRONGER_TRAIN_TEMPLATES)
            w_idx = (cycle_idx + k) % len(P2_WEAKER_DIR_FLIP_TEMPLATES)
            family_id = f"mix_s{s_idx:02d}_w{w_idx:02d}"
            twin_s = str(P2_STRONGER_TRAIN_TEMPLATES[s_idx])
            twin_w = str(P2_WEAKER_DIR_FLIP_TEMPLATES[w_idx])

        accepted_payload: tuple[Mapping[str, Any], str, str, str, str, str, dict[str, Any], dict[str, Any], dict[str, Any], dict[str, Any], bool] | None = None
        for _retry in range(8):
            row, orig_ev = pool[int(rng.integers(0, len(pool)))]
            orig_pkt = str(row["packet_hex"])
            a_assign = f"A={_format_atomic_expr(orig_ev['waves']['A'], decimals=2)}"
            b_assign = f"B={_format_atomic_expr(orig_ev['waves']['B'], decimals=2)}"

            p_old_s = twin_s.format(a_assign=a_assign, b_assign=b_assign, win="old")
            p_old_w = twin_w.format(a_assign=a_assign, b_assign=b_assign, win="old")
            p_safe_s = twin_s.format(a_assign=a_assign, b_assign=b_assign, win="safe")
            p_safe_w = twin_w.format(a_assign=a_assign, b_assign=b_assign, win="safe")

            for prm in (p_old_s, p_old_w, p_safe_s, p_safe_w):
                _check_prompt_hygiene("P2", prm)

            ev_os_q = evaluate_quantized_atomic(p_old_s, orig_pkt)
            ev_ow_q = evaluate_quantized_atomic(p_old_w, orig_pkt)
            ev_ss_q = evaluate_quantized_atomic(p_safe_s, orig_pkt)
            ev_sw_q = evaluate_quantized_atomic(p_safe_w, orig_pkt)

            ev_os_e = _effective_gated_eval(p_old_s, orig_pkt)
            ev_ow_e = _effective_gated_eval(p_old_w, orig_pkt)
            ev_ss_e = _effective_gated_eval(p_safe_s, orig_pkt)
            ev_sw_e = _effective_gated_eval(p_safe_w, orig_pkt)

            if (
                ev_os_q["target"] != ev_os_e["target"]
                or ev_ow_q["target"] != ev_ow_e["target"]
                or ev_ss_q["target"] != ev_ss_e["target"]
                or ev_sw_q["target"] != ev_sw_e["target"]
            ):
                continue
            if ev_os_e["target"] == ev_ow_e["target"] or ev_ss_e["target"] == ev_sw_e["target"]:
                continue
            min_m = min(
                float(ev_os_e["margin"]),
                float(ev_ow_e["margin"]),
                float(ev_ss_e["margin"]),
                float(ev_sw_e["margin"]),
            )
            if min_m < 0.05:
                continue
            is_opp = bool(ev_os_e["target"] != ev_ss_e["target"])
            accepted_payload = (
                row,
                orig_pkt,
                p_old_s,
                p_old_w,
                p_safe_s,
                p_safe_w,
                ev_os_e,
                ev_ow_e,
                ev_ss_e,
                ev_sw_e,
                is_opp,
            )
            break

        if accepted_payload is None:
            continue

        row, orig_pkt, p_old_s, p_old_w, p_safe_s, p_safe_w, ev_os_e, ev_ow_e, ev_ss_e, ev_sw_e, is_opp = accepted_payload
        rec_id = str(row.get("record_id", row["example_id"]))

        def _mk(suffix: str, prm: str, ev_e: Mapping[str, Any], win: str, direction: str) -> dict[str, Any]:
            return {
                "example_id": f"quartet_d_{k:04d}_{suffix}",
                "record_id": rec_id,
                "source_id": str(row["example_id"]),
                "source_example_id": str(row["example_id"]),
                "quartet_id": f"q_{k:04d}",
                "family_id": family_id,
                "primitive": "P2",
                "intervention_type": "dir_quartet",
                "active_window": win,
                "window": win,
                "direction": direction,
                "opp_window_answer": is_opp,
                "knot_tie_guarded": True,
                "prompt": prm,
                "packet_hex": orig_pkt,
                "target": str(ev_e["target"]),
                "margin": float(ev_e["margin"]),
            }

        quartets.append(
            (
                _mk("old_s", p_old_s, ev_os_e, "old", "stronger"),
                _mk("old_w", p_old_w, ev_ow_e, "old", "weaker"),
                _mk("safe_s", p_safe_s, ev_ss_e, "safe", "stronger"),
                _mk("safe_w", p_safe_w, ev_sw_e, "safe", "weaker"),
            )
        )
    return quartets


def generate_window_flip_pairs(
    train_rows: Sequence[Mapping[str, Any]],
    seed: int = 12002,
    n_pairs: int = 512,
) -> list[tuple[dict[str, Any], dict[str, Any]]]:
    """Build P1/P2 prompt window-flip pairs (old vs safe at fixed packet) on opp=1 rows."""
    rng = np.random.default_rng(int(seed) + 707)
    pools: dict[str, list[tuple[Mapping[str, Any], dict[str, Any]]]] = {"P1": [], "P2": []}
    for r in train_rows:
        prim = str(r["primitive"]).upper()
        if prim not in pools:
            continue
        ev = evaluate_quantized_atomic(str(r["prompt"]), str(r["packet_hex"]))
        ev_eff = _effective_gated_eval(str(r["prompt"]), str(r["packet_hex"]))
        if ev_eff["target"] != ev["target"]:
            continue
        if bool(ev_eff.get("opp_window_answer", False)) and float(ev_eff.get("opp_window_min_margin", 0.0)) >= 0.06:
            pools[prim].append((r, ev))

    if not pools["P1"] and not pools["P2"]:
        return []

    pairs: list[tuple[dict[str, Any], dict[str, Any]]] = []
    for k in range(int(n_pairs)):
        prim = "P2" if (k % 2 == 0 and pools["P2"]) or not pools["P1"] else "P1"
        row, orig_ev = pools[prim][int(rng.integers(0, len(pools[prim])))]
        pkt_hex = str(row["packet_hex"])
        if prim == "P1":
            tpl = str(P1_TRAIN_DIVERSE_TEMPLATES[int(rng.integers(0, len(P1_TRAIN_DIVERSE_TEMPLATES)))])
            p_assign = f"P={_format_atomic_expr(orig_ev['waves']['P'], decimals=2)}"
            tau_str = f"{float(orig_ev['threshold']):.2f}"
            p_old = tpl.format(p_assign=p_assign, win="old", tau_str=tau_str)
            p_safe = tpl.format(p_assign=p_assign, win="safe", tau_str=tau_str)
        else:
            use_weaker = bool(k % 4 == 2)
            tpl_pool = P2_WEAKER_DIR_FLIP_TEMPLATES if use_weaker else P2_STRONGER_TRAIN_TEMPLATES
            tpl = str(tpl_pool[int(rng.integers(0, len(tpl_pool)))])
            a_assign = f"A={_format_atomic_expr(orig_ev['waves']['A'], decimals=2)}"
            b_assign = f"B={_format_atomic_expr(orig_ev['waves']['B'], decimals=2)}"
            p_old = tpl.format(a_assign=a_assign, b_assign=b_assign, win="old")
            p_safe = tpl.format(a_assign=a_assign, b_assign=b_assign, win="safe")
        _check_prompt_hygiene(prim, p_old)
        _check_prompt_hygiene(prim, p_safe)
        ev_old = evaluate_quantized_atomic(p_old, pkt_hex)
        ev_safe = evaluate_quantized_atomic(p_safe, pkt_hex)
        if ev_old["target"] == ev_safe["target"]:
            continue
        r_old = {
            "example_id": f"pair_win_{k:04d}_old",
            "record_id": str(row.get("record_id", row["example_id"])),
            "primitive": prim,
            "intervention_type": "win_flip",
            "prompt": p_old,
            "packet_hex": pkt_hex,
            "target": str(ev_old["target"]),
            "margin": float(ev_old["margin"]),
        }
        r_safe = {
            "example_id": f"pair_win_{k:04d}_safe",
            "record_id": str(row.get("record_id", row["example_id"])),
            "primitive": prim,
            "intervention_type": "win_flip",
            "prompt": p_safe,
            "packet_hex": pkt_hex,
            "target": str(ev_safe["target"]),
            "margin": float(ev_safe["margin"]),
        }
        pairs.append((r_old, r_safe) if (rng.random() < 0.5) else (r_safe, r_old))
    return pairs


def generate_train_interventions(
    train_rows: Sequence[Mapping[str, Any]],
    seed: int = 12002,
) -> list[dict[str, Any]]:
    """Generate paired interventions strictly from ``train_atomic.jsonl`` (zero OOD leak)."""
    n = len(train_rows)
    if n == 0:
        raise ValueError("train_rows must be non-empty")

    rng = np.random.default_rng(int(seed))
    all_train = [dict(r) for r in train_rows]

    raw_types = (
        ["thresh_dir_flip"] * int(round(0.60 * n))
        + ["w_flip"] * int(round(0.12 * n))
        + ["coeff_flip"] * int(round(0.12 * n))
        + ["w_preserve"] * int(round(0.06 * n))
        + ["symm_perm"] * int(round(0.05 * n))
        + ["paraphrase"] * int(round(0.05 * n))
    )
    while len(raw_types) < n:
        raw_types.append("thresh_dir_flip")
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
            w_flip_attempted = itype == "w_flip"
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
                            raise ValueError(f"Failed low-amp thresh_dir_flip fallback for {row['example_id']}")
                        itype = "w_flip"
                        donor_rid, new_pkt, new_ev = found_wf
                        new_prompt = orig_prompt
                    else:
                        raise ValueError(f"Cannot flip low-amp {row['example_id']}")
                else:
                    if want_yes:
                        hi_tau = math.floor((amp - 0.10) * 100.0) / 100.0
                        lo_bound = min(0.25, hi_tau)
                        tau_val = max(0.05, min(hi_tau, round(float(rng.uniform(lo_bound, max(lo_bound, hi_tau))), 2)))
                    else:
                        lo_tau = math.ceil((amp + 0.10) * 100.0) / 100.0
                        hi_bound = max(lo_tau + 0.35, 2.55)
                        tau_val = max(lo_tau, round(float(rng.uniform(lo_tau, hi_bound)), 2))
                    new_prompt = _replace_last_threshold(orig_prompt, f"{tau_val:.2f}")
                    new_ev = evaluate_quantized_atomic(new_prompt, orig_pkt)
                    if new_ev["target"] == orig_target or new_ev["margin"] < 0.06:
                        hi_tau_fb = math.floor((amp - 0.06) * 100.0) / 100.0
                        lo_tau_fb = math.ceil((amp + 0.06) * 100.0) / 100.0
                        tau_val = (
                            max(0.05, min(hi_tau_fb, round(amp - 0.25, 2)))
                            if want_yes
                            else max(lo_tau_fb, round(amp + 0.25, 2))
                        )
                        new_prompt = _replace_last_threshold(orig_prompt, f"{tau_val:.2f}")
                        new_ev = evaluate_quantized_atomic(new_prompt, orig_pkt)
            else:
                new_prompt, new_ev = _build_p2_dir_flip_prompt(row, orig_ev, idx)
        elif itype == "symm_perm":
            new_prompt, new_pkt, new_ev = _build_train_symm_perm_item(row, orig_ev, rng)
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
            assert new_ev["target"] != orig_target
            assert float(new_ev["margin"]) >= 0.05
        else:
            assert new_ev["target"] == orig_target
            assert float(new_ev["margin"]) >= 0.05
        _check_prompt_hygiene(prim, new_prompt)
        out.append(
            {
                "example_id": f"train_int_{idx:04d}_{itype}",
                "record_id": rid,
                "source_example_id": str(row["example_id"]),
                "donor_record_id": donor_rid,
                "primitive": prim,
                "intervention_type": itype,
                "active_window": str(new_ev["active_window"]),
                "direction": str(new_ev.get("direction", "stronger")) if prim == "P2" else None,
                "pair_id": str(row["example_id"]),
                "prompt": new_prompt,
                "packet_hex": new_pkt,
                "target": str(new_ev["target"]),
                "margin": float(new_ev["margin"]),
            }
        )
    return out


__all__ = [
    "CONDITIONS",
    "LOCKED_CS_REL_DIR",
    "LOCKED_CS_SHA256",
    "LOCKED_PRECHECK_SHA256",
    "compute_challenge_breakdowns_v13",
    "evaluate_quantized_atomic",
    "generate_crossed_threshold_pairs",
    "generate_p2_direction_pairs",
    "generate_p2_direction_quartets",
    "generate_train_diverse_format_rows",
    "generate_train_interventions",
    "generate_window_flip_pairs",
    "load_locked_stage12_challenge_set",
    "run_offline_shortcut_prechecks",
]
