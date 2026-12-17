"""Self-contained paired statistical tests, exact binomial gates, and admission verdicts for Track 1."""
from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Any, Mapping, Sequence


def exact_binom_upper_tail(k: int, n: int, p: float) -> float:
    """Exact P(Binomial(n, p) >= k)."""
    if n < 1:
        raise ValueError(f"n must be >= 1, got {n}")
    if k <= 0:
        return 1.0
    if k > n:
        return 0.0
    return float(sum(math.comb(n, j) * (p**j) * ((1.0 - p) ** (n - j)) for j in range(k, n + 1)))


def exact_binom_lower_tail(k: int, n: int, p: float) -> float:
    """Exact P(Binomial(n, p) <= k)."""
    if n < 1:
        raise ValueError(f"n must be >= 1, got {n}")
    if k < 0:
        return 0.0
    if k >= n:
        return 1.0
    return float(sum(math.comb(n, j) * (p**j) * ((1.0 - p) ** (n - j)) for j in range(0, k + 1)))


def compute_binomial_thresholds(
    n: int,
    p: float = 0.80,
    alpha_upper: float = 0.05,
    alpha_lower: float = 0.05,
) -> tuple[int, int]:
    """Compute exact (k_pass, k_fail) thresholds for Binomial(n, p).

    Returns ``(n + 1, -1)`` safely if no k satisfies the tail bound (e.g. small smoke n).
    Anchors at p=0.80, alpha=0.05: n=32 -> (30, 21), n=64 -> (57, 45).
    """
    if n < 1:
        raise ValueError(f"n must be >= 1, got {n}")
    if not (0.0 < p < 1.0):
        raise ValueError(f"p must be in (0, 1), got {p}")
    valid_pass = [k for k in range(n + 1) if exact_binom_upper_tail(k, n, p) <= alpha_upper]
    valid_fail = [k for k in range(n + 1) if exact_binom_lower_tail(k, n, p) <= alpha_lower]
    k_pass = min(valid_pass, default=n + 1)
    k_fail = max(valid_fail, default=-1)
    return k_pass, k_fail


def exact_one_sided_95_fail_upper(k: int, n: int) -> float:
    """Exact 95% Clopper-Pearson one-sided upper bound on failure rate (1 - p) given k/n passes."""
    if n < 1:
        raise ValueError(f"n must be >= 1, got {n}")
    if not (0 <= k <= n):
        raise ValueError(f"k={k} out of range [0, {n}]")
    failures = n - k
    if failures == n:
        return 1.0
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if exact_binom_lower_tail(failures, n, mid) >= 0.05:
            lo = mid
        else:
            hi = mid
    return float(hi)


def paired_contingency_and_mcnemar(
    root_pass_a: Sequence[bool],
    root_pass_b: Sequence[bool],
    *,
    target_net_win: int = 4,
) -> dict[str, Any]:
    """Compute paired 2x2 root contingency [both_pass, n10, n01, both_fail] and exact two-sided McNemar p."""
    if len(root_pass_a) != len(root_pass_b):
        raise ValueError(f"Mismatched lengths: {len(root_pass_a)} != {len(root_pass_b)}")
    n = len(root_pass_a)
    if n < 1:
        raise ValueError("Need at least 1 paired root")

    both_pass = 0
    n10 = 0  # A pass, B fail
    n01 = 0  # A fail, B pass
    both_fail = 0
    for pa, pb in zip(root_pass_a, root_pass_b):
        a = bool(pa)
        b = bool(pb)
        if a and b:
            both_pass += 1
        elif a and not b:
            n10 += 1
        elif (not a) and b:
            n01 += 1
        else:
            both_fail += 1

    discordant = n10 + n01
    if discordant == 0:
        mcnemar_p = 1.0
    else:
        mcnemar_p = min(1.0, 2.0 * exact_binom_lower_tail(min(n10, n01), discordant, 0.5))

    k_a = both_pass + n10
    k_b = both_pass + n01
    net_win = k_b - k_a
    return {
        "n_roots": n,
        "contingency_2x2": [both_pass, n10, n01, both_fail],
        "both_pass": both_pass,
        "a_only_n10": n10,
        "b_only_n01": n01,
        "both_fail": both_fail,
        "k_a": k_a,
        "k_b": k_b,
        "net_win_b_minus_a": net_win,
        "discordant": discordant,
        "mcnemar_p_two_sided": float(mcnemar_p),
        "target_net_win": int(target_net_win),
        "meets_target_net_win": bool(net_win >= int(target_net_win)),
    }


def holm_bonferroni(p_values: Mapping[str, float]) -> dict[str, float]:
    """Return Holm-Bonferroni step-down adjusted p-values preserving dictionary keys."""
    if not p_values:
        return {}
    items = sorted(p_values.items(), key=lambda kv: (float(kv[1]), kv[0]))
    m = len(items)
    adjusted: dict[str, float] = {}
    running_max = 0.0
    for idx, (key, raw_p) in enumerate(items):
        p_val = float(raw_p)
        if not (0.0 <= p_val <= 1.0) or not math.isfinite(p_val):
            raise ValueError(f"Invalid p-value for {key!r}: {raw_p}")
        scaled = min(1.0, (m - idx) * p_val)
        running_max = max(running_max, scaled)
        adjusted[key] = float(running_max)
    return {k: adjusted[k] for k in p_values}


@dataclass(frozen=True)
class PairedStats:
    """Container for Track 1 paired comparison metrics."""

    comparison_id: str
    column_left: str
    column_right: str
    contingency: dict[str, Any]
    holm_adjusted_p: float | None = None


def evaluate_column_admission(
    *,
    gate0a_strict: int,
    gate0b_strict: int,
    raw_witness_ok: int,
    proj_witness_ok: int,
    power_clean: bool,
    n_roots: int,
    pilot_p: float = 0.80,
    host_status: str = "OK",
) -> dict[str, Any]:
    """Evaluate text + interface admission for a single frozen host column.

    Note: Gate 0d external readout bridge is segregated and NEVER enters this admission check.
    """
    k_pass, k_fail = compute_binomial_thresholds(n_roots, pilot_p)
    interface_ok = host_status == "OK" and raw_witness_ok >= k_pass and proj_witness_ok >= k_pass and bool(power_clean)
    text_direct_ok = gate0a_strict >= k_pass
    text_numeric_ok = gate0b_strict >= k_pass
    admitted = bool(interface_ok and text_direct_ok and text_numeric_ok)
    return {
        "n_roots": n_roots,
        "k_pass": k_pass,
        "k_fail": k_fail,
        "host_status": host_status,
        "interface_ok": interface_ok,
        "text_direct_ok": text_direct_ok,
        "text_numeric_ok": text_numeric_ok,
        "text_and_interface_admitted": admitted,
    }


def evaluate_track1_verdict(
    column_reports: Mapping[str, Mapping[str, Any]],
    *,
    pilot_p: float = 0.80,
    target_net_win: int = 4,
    alpha_holm: float = 0.05,
) -> dict[str, Any]:
    """Compute Track 1 paired comparisons, Holm correction, and overall admission verdict."""
    if not column_reports:
        raise ValueError("column_reports cannot be empty")

    first_rep = next(iter(column_reports.values()))
    n_roots = int(first_rep["n_roots"])
    k_pass, k_fail = compute_binomial_thresholds(n_roots, pilot_p)

    admissions: dict[str, dict[str, Any]] = {}
    for col_id, rep in column_reports.items():
        admissions[col_id] = evaluate_column_admission(
            gate0a_strict=int(rep["gate0a_strict"]),
            gate0b_strict=int(rep["gate0b_strict"]),
            raw_witness_ok=int(rep["raw_witness_ok"]),
            proj_witness_ok=int(rep["proj_witness_ok"]),
            power_clean=bool(rep["power_clean"]),
            n_roots=int(rep["n_roots"]),
            pilot_p=pilot_p,
            host_status=str(rep.get("host_status", "OK")),
        )

    comparisons: dict[str, dict[str, Any]] = {}
    raw_p_map: dict[str, float] = {}

    if "A" in column_reports and "B" in column_reports:
        comp_ab = paired_contingency_and_mcnemar(
            column_reports["A"]["primary_root_passes"],
            column_reports["B"]["primary_root_passes"],
            target_net_win=target_net_win,
        )
        comp_ab["comparison_scope"] = "in_family_scale_association_primary"
        comparisons["A_vs_B"] = comp_ab
        raw_p_map["A_vs_B"] = comp_ab["mcnemar_p_two_sided"]

    if "A" in column_reports and "C" in column_reports:
        comp_ac = paired_contingency_and_mcnemar(
            column_reports["A"]["primary_root_passes"],
            column_reports["C"]["primary_root_passes"],
            target_net_win=target_net_win,
        )
        comp_ac["comparison_scope"] = "whole_system_comparison_secondary"
        comparisons["A_vs_C"] = comp_ac
        raw_p_map["A_vs_C"] = comp_ac["mcnemar_p_two_sided"]

    if "B" in column_reports and "C" in column_reports:
        comp_bc = paired_contingency_and_mcnemar(
            column_reports["B"]["primary_root_passes"],
            column_reports["C"]["primary_root_passes"],
            target_net_win=target_net_win,
        )
        comp_bc["comparison_scope"] = "cross_family_3B_vs_4B_secondary"
        comparisons["B_vs_C"] = comp_bc
        raw_p_map["B_vs_C"] = comp_bc["mcnemar_p_two_sided"]

    holm_adj = holm_bonferroni(raw_p_map)
    for key, adj_p in holm_adj.items():
        comparisons[key]["holm_adjusted_p"] = adj_p

    # Overall verdict logic per SPEC.md §4.4
    blocked_cols = [c for c, a in admissions.items() if a["host_status"] == "BLOCKED_INTERFACE"]
    a_adm = admissions.get("A")
    bc_text_pass = any(
        admissions[c]["text_direct_ok"] and admissions[c]["text_numeric_ok"]
        for c in ("B", "C")
        if c in admissions
    )

    if blocked_cols:
        verdict = "BLOCKED_INTERFACE"
    elif a_adm is not None and (not a_adm["text_numeric_ok"]) and bc_text_pass:
        # Column A fails Gate 0b while B or C passes 0a & 0b -> cannot claim pure waveform scale gain
        verdict = "TEXT_OR_DIAGNOSTIC_CONTRAST_ONLY"
    elif any(not a["interface_ok"] or not a["text_direct_ok"] for a in admissions.values()):
        verdict = "STOP_INTERFACE_OR_TEXT_CONTROL"
    elif "A_vs_B" in comparisons:
        ab = comparisons["A_vs_B"]
        if (
            ab["meets_target_net_win"]
            and ab["holm_adjusted_p"] <= alpha_holm
            and admissions["B"]["text_and_interface_admitted"]
        ):
            verdict = "IN_FAMILY_SCALE_GAIN_CONFIRMED"
        elif any(int(rep["primary_strict"]) >= k_pass for rep in column_reports.values()):
            verdict = "SINGLE_HOST_PILOT_PASS"
        elif all(int(rep["primary_strict"]) <= k_fail for rep in column_reports.values()):
            verdict = "FROZEN_ZERO_SHOT_NO_PHASE_READOUT"
        else:
            verdict = "UNRESOLVED"
    else:
        max_k = max(int(rep["primary_strict"]) for rep in column_reports.values())
        if max_k >= k_pass:
            verdict = "SINGLE_HOST_PILOT_PASS"
        elif max_k <= k_fail:
            verdict = "FROZEN_ZERO_SHOT_NO_PHASE_READOUT"
        else:
            verdict = "UNRESOLVED"

    return {
        "verdict": verdict,
        "n_roots": n_roots,
        "pilot_p": pilot_p,
        "k_pass": k_pass,
        "k_fail": k_fail,
        "target_net_win": target_net_win,
        "alpha_holm": alpha_holm,
        "column_admissions": admissions,
        "paired_comparisons": comparisons,
        "holm_adjusted_p_values": holm_adj,
        "note": (
            "Gate 0d external readout bridge is strictly segregated (is_native_iq_score=False) "
            "and never enters native admission or scale-gain verdicts."
        ),
    }
