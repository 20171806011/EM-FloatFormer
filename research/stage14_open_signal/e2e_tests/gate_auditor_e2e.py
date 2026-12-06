"""Independent Go/No-Go gate, statistical confidence, anti-cheating, schema, and repository
integrity auditor for EM-FloatFormer Stages 14B-16 E2E verification.
"""
from __future__ import annotations

import hashlib
import json
import math
import re
import subprocess
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.stats import norm

from research.stage10.common import contracts
from scripts.ci import verify_manifests_and_hygiene as ci_hyg

REPO_ROOT = Path(__file__).resolve().parents[3]
STAGE14_DIR = REPO_ROOT / "research" / "stage14_open_signal"

STAGE9A_EXPECTED_OID = "3ea7965fe6fc6add59525401cccd5c1f39ff05e5"

IMMUTABLE_TRACKED_OIDS: dict[str, str] = {
    "research/stage9a": "3ea7965fe6fc6add59525401cccd5c1f39ff05e5",
    "research/stage10": "1da512bcc807f03970cd3fe56d194e0a710c6ab1",
    "research/stage12_pilot": "285cf000f82862165ba32b79d1a5eed2118efe67",
    "research/stage12_math": "4e70f6fa05e982982aa9dee1957f50188ed5d349",
    "research/stage13_pilot": "2f96b62674066c314e8e1e2ddb88075db9b4017f",
    ".github/workflows/stage10-lean-and-audit.yml": "36ca39d1626c548cedce4c2a76bd7d51ecb681bc",
    ".github/workflows/stage12-math-lean.yml": "9767278659b52e8f6c8fc059f3c396e65ecc3615",
    ".github/workflows/lean-and-audit.yml": "4134463ec037cf1c64eccc0cb5bd62ec82d2d67f",
}

STAGE14B_PRIMARY_FAMILIES: tuple[str, ...] = (
    "amplitude_ordering",
    "signed_frequency_offset",
    "c5_relative_phase",
)

STAGE15_ARMS: tuple[str, ...] = (
    "frozen",
    "token_only",
    "prefix_latched",
    "ungated",
)

STAGE16_PINNED_JUDGE_A = "mistralai/Mistral-7B-Instruct-v0.3"
STAGE16_PINNED_JUDGE_B = "allenai/Olmo-3-7B-Instruct"

FROZEN_ABSTENTION_REASONS: tuple[str, ...] = (
    "missing_coordinate",
    "uncalibrated_gain",
    "unreferenced_phase",
    "confounded_offset",
    "nonunique_channel",
    "coincident_sources",
    "below_resolution",
)

_NONFINITE_STRINGS: frozenset[str] = frozenset(
    {"nan", "+nan", "-nan", "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity"}
)
_SHA256_RE = re.compile(r"^[0-9a-fA-F]{64}$")


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, (int, np.integer)) and not isinstance(val, (bool, np.bool_))


def _is_real_number(val: Any) -> bool:
    return isinstance(val, (int, float, np.integer, np.floating)) and not isinstance(val, (bool, np.bool_))


def _is_strict_bool(val: Any) -> bool:
    return isinstance(val, (bool, np.bool_))


def _assert_all_finite(obj: Any, path: str = "report") -> None:
    if isinstance(obj, (bool, np.bool_)):
        return
    if isinstance(obj, (int, np.integer)):
        return
    if isinstance(obj, (float, np.floating)):
        if not math.isfinite(float(obj)):
            raise ValueError(f"Non-finite numeric value at {path}: {obj!r}")
        return
    if isinstance(obj, str):
        if obj.strip().lower() in _NONFINITE_STRINGS:
            raise ValueError(f"Non-finite string value at {path}: {obj!r}")
        return
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            _assert_all_finite(v, f"{path}.{k}")
        return
    if isinstance(obj, (list, tuple, np.ndarray)):
        seq = obj.tolist() if isinstance(obj, np.ndarray) else obj
        for idx, item in enumerate(seq):
            _assert_all_finite(item, f"{path}[{idx}]")


def _require_bool(mapping: Mapping[str, Any], key: str, ctx: str, errors: list[str]) -> bool | None:
    if key not in mapping:
        errors.append(f"{ctx}:{key}_missing")
        return None
    val = mapping[key]
    if not _is_strict_bool(val):
        errors.append(f"{ctx}:{key}_invalid_bool")
        return None
    return bool(val)


def _require_int(
    mapping: Mapping[str, Any],
    key: str,
    ctx: str,
    errors: list[str],
    *,
    min_val: int | None = None,
) -> int | None:
    if key not in mapping:
        errors.append(f"{ctx}:{key}_missing")
        return None
    val = mapping[key]
    if not _is_strict_int(val):
        errors.append(f"{ctx}:{key}_invalid_int")
        return None
    iv = int(val)
    if min_val is not None and iv < min_val:
        errors.append(f"{ctx}:{key}={iv}<{min_val}")
        return None
    return iv


def _require_real_range(
    mapping: Mapping[str, Any],
    key: str,
    ctx: str,
    errors: list[str],
    *,
    low: float | None = None,
    high: float | None = None,
    strict_gt_low: bool = False,
) -> float | None:
    if key not in mapping:
        errors.append(f"{ctx}:{key}_missing")
        return None
    val = mapping[key]
    if not _is_real_number(val):
        errors.append(f"{ctx}:{key}_invalid_number")
        return None
    fv = float(val)
    if not math.isfinite(fv):
        errors.append(f"{ctx}:{key}_nonfinite")
        return None
    if low is not None:
        if strict_gt_low and fv <= low:
            errors.append(f"{ctx}:{key}={fv}<={low}")
            return None
        if not strict_gt_low and fv < low:
            errors.append(f"{ctx}:{key}={fv}<{low}")
            return None
    if high is not None and fv > high:
        errors.append(f"{ctx}:{key}={fv}>{high}")
        return None
    return fv


def _require_prob(mapping: Mapping[str, Any], key: str, ctx: str, errors: list[str]) -> float | None:
    return _require_real_range(mapping, key, ctx, errors, low=0.0, high=1.0)


def wilson_ci(
    k: int,
    n: int,
    alpha: float = 0.05,
    one_sided: bool = True,
) -> dict[str, Any]:
    """Exact Wilson score confidence interval (one-sided or two-sided)."""
    if not _is_strict_int(n) or int(n) <= 0:
        raise ValueError(f"n must be a positive integer, got {n!r}")
    if not _is_strict_int(k) or int(k) < 0 or int(k) > int(n):
        raise ValueError(f"k must be an integer satisfying 0 <= k <= n, got k={k!r}, n={n!r}")
    if not _is_real_number(alpha) or not (0.0 < float(alpha) < 0.5):
        raise ValueError(f"alpha must be in (0, 0.5), got {alpha!r}")

    ki = int(k)
    ni = int(n)
    af = float(alpha)
    z = float(norm.ppf(1.0 - af)) if one_sided else float(norm.ppf(1.0 - af / 2.0))
    p = float(ki) / float(ni)
    z2 = z * z
    denom = 1.0 + z2 / float(ni)
    center = (p + z2 / (2.0 * float(ni))) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z2 / (4.0 * float(ni))) / float(ni))) / denom
    lcb = 0.0 if ki == 0 else max(0.0, center - half)
    ucb = 1.0 if ki == ni else min(1.0, center + half)
    return {
        "k": ki,
        "n": ni,
        "p": p,
        "alpha": af,
        "one_sided": bool(one_sided),
        "z": z,
        "center": center,
        "half_width": half,
        "lcb": lcb,
        "ucb": ucb,
    }


def exact_zero_adverse_binomial_ucb(n_groups: int, alpha: float = 0.05) -> float:
    """Exact Clopper-Pearson upper bound on P(adverse group) when 0 adverse groups occur in n_groups."""
    if not _is_strict_int(n_groups) or int(n_groups) <= 0:
        raise ValueError(f"n_groups must be a positive integer, got {n_groups!r}")
    if not _is_real_number(alpha) or not (0.0 < float(alpha) < 1.0):
        raise ValueError(f"alpha must be in (0, 1), got {alpha!r}")
    return float(1.0 - (float(alpha) ** (1.0 / float(int(n_groups)))))


def exact_concordant_break_ucb(n_items: int, alpha: float = 0.0125) -> float:
    """Conservative exact break-probability guard 1 - alpha^(1/N) for all-concordant independent pairs."""
    if not _is_strict_int(n_items) or int(n_items) <= 0:
        raise ValueError(f"n_items must be a positive integer, got {n_items!r}")
    if not _is_real_number(alpha) or not (0.0 < float(alpha) < 1.0):
        raise ValueError(f"alpha must be in (0, 1), got {alpha!r}")
    return float(1.0 - (float(alpha) ** (1.0 / float(int(n_items)))))


def tango_paired_noninferiority_ucb(
    n_00: int,
    n_01: int,
    n_10: int,
    n_11: int,
    *,
    alpha: float = 0.0125,
) -> float:
    """One-sided (1 - alpha) Tango (1998) asymptotic score upper bound for retention loss p_10 - p_01.

    Cell convention:
      - ``n_00``: wrong -> wrong
      - ``n_01``: wrong -> right (fixed)
      - ``n_10``: right -> wrong (broken)
      - ``n_11``: right -> right
    Returns UCB for ``Delta = P(broken) - P(fixed)``.
    """
    for cname, cval in (("n_00", n_00), ("n_01", n_01), ("n_10", n_10), ("n_11", n_11)):
        if not _is_strict_int(cval) or int(cval) < 0:
            raise ValueError(f"{cname} must be a non-negative integer, got {cval!r}")
    if not _is_real_number(alpha) or not (0.0 < float(alpha) < 0.5):
        raise ValueError(f"alpha must be in (0, 0.5), got {alpha!r}")

    n00, n01, n10, n11 = int(n_00), int(n_01), int(n_10), int(n_11)
    n_tot = n00 + n01 + n10 + n11
    if n_tot <= 0:
        raise ValueError("Total paired count must be > 0")

    z = float(norm.ppf(1.0 - float(alpha)))
    delta_hat = float(n10 - n01) / float(n_tot)
    if delta_hat >= 1.0 - 1e-15:
        return 1.0

    # Exact closed form when both discordant cells are zero
    if n10 == 0 and n01 == 0:
        z2 = z * z
        return float(z2 / (float(n_tot) + z2))

    def _constrained_q01(delta: float) -> float:
        if n10 + n01 == n_tot:
            return max(0.0, (1.0 - delta) * 0.5)
        a_coef = 2.0 * float(n_tot)
        b_coef = (2.0 * float(n_tot) - float(n10) + float(n01)) * delta - float(n10 + n01)
        c_coef = -float(n01) * delta * (1.0 - delta)
        disc = max(0.0, b_coef * b_coef - 4.0 * a_coef * c_coef)
        q = (-b_coef + math.sqrt(disc)) / (2.0 * a_coef)
        q_lo = max(0.0, -delta)
        q_hi = max(q_lo, (1.0 - delta) * 0.5)
        return min(q_hi, max(q_lo, q))

    def _score_plus_z(delta: float) -> float:
        q = _constrained_q01(delta)
        var = max(1e-30, float(n_tot) * (2.0 * q + delta * (1.0 - delta)))
        z_stat = (float(n10 - n01) - float(n_tot) * delta) / math.sqrt(var)
        return z_stat + z

    lo = delta_hat
    hi = 1.0 - 1e-12
    if _score_plus_z(hi) >= 0.0:
        return 1.0
    for _ in range(96):
        mid = 0.5 * (lo + hi)
        if _score_plus_z(mid) > 0.0:
            lo = mid
        else:
            hi = mid
    return float(min(1.0, max(delta_hat, 0.5 * (lo + hi))))


def grouped_paired_bootstrap(
    a_vals: Sequence[float | int | bool],
    b_vals: Sequence[float | int | bool],
    group_ids: Sequence[Any],
    *,
    n_boot: int = 2000,
    alpha: float = 0.05,
    seed: int = 14001,
    num_endpoints: int = 1,
) -> dict[str, Any]:
    """Cluster-grouped paired bootstrap over independent acquisition/scene groups.

    Computes cluster-weighted means for ``a_vals``, ``b_vals``, and paired difference ``a - b``,
    supporting both marginal one-sided 95% bounds (LCB95/UCB95) and Bonferroni multiplicity-adjusted
    simultaneous bounds over ``num_endpoints`` primary endpoints.
    """
    a_arr = np.asarray(a_vals, dtype=np.float64)
    b_arr = np.asarray(b_vals, dtype=np.float64)
    if a_arr.ndim != 1 or b_arr.ndim != 1 or a_arr.shape[0] != b_arr.shape[0]:
        raise ValueError(f"Mismatched 1D input shapes: {a_arr.shape} vs {b_arr.shape}")
    n_items = int(a_arr.shape[0])
    if n_items == 0:
        raise ValueError("Cannot run grouped_paired_bootstrap on empty inputs")
    if not isinstance(group_ids, (Sequence, np.ndarray)) or isinstance(
        group_ids, (str, bytes, bytearray, Mapping, set, frozenset)
    ):
        raise ValueError(f"group_ids must be a sequence of group identifiers, not {type(group_ids).__name__}")
    if isinstance(group_ids, np.ndarray) and group_ids.ndim != 1:
        raise ValueError(f"group_ids must be 1D, got shape {group_ids.shape}")
    if len(group_ids) != n_items:
        raise ValueError(f"group_ids length {len(group_ids)} != {n_items}")
    if not (bool(np.isfinite(a_arr).all()) and bool(np.isfinite(b_arr).all())):
        raise ValueError("Non-finite values in bootstrap inputs")
    if not _is_real_number(alpha) or not math.isfinite(float(alpha)) or not (0.0 < float(alpha) < 0.5):
        raise ValueError(f"alpha must be in (0, 0.5), got {alpha!r}")
    if not _is_strict_int(n_boot) or int(n_boot) < 100:
        raise ValueError(f"n_boot must be an integer >= 100, got {n_boot!r}")
    if not _is_strict_int(seed):
        raise ValueError(f"seed must be an integer, got {seed!r}")
    if not _is_strict_int(num_endpoints) or int(num_endpoints) < 1:
        raise ValueError(f"num_endpoints must be an integer >= 1, got {num_endpoints!r}")

    # Group by cluster in deterministic sorted order (permutation invariant)
    sorted_gids = sorted(set(group_ids), key=str)
    unique_groups: dict[Any, int] = {gid: idx for idx, gid in enumerate(sorted_gids)}
    g_indices = np.array([unique_groups[gid] for gid in group_ids], dtype=np.int64)

    n_groups = len(unique_groups)
    sum_a = np.bincount(g_indices, weights=a_arr, minlength=n_groups).astype(np.float64)
    sum_b = np.bincount(g_indices, weights=b_arr, minlength=n_groups).astype(np.float64)
    counts = np.bincount(g_indices, minlength=n_groups).astype(np.float64)

    rng = np.random.default_rng(int(seed))
    draw_idx = rng.integers(0, n_groups, size=(int(n_boot), n_groups))
    tot_counts = counts[draw_idx].sum(axis=1)
    boot_a = sum_a[draw_idx].sum(axis=1) / tot_counts
    boot_b = sum_b[draw_idx].sum(axis=1) / tot_counts
    boot_diff = boot_a - boot_b

    sim_alpha = float(alpha) / float(num_endpoints)
    q_low = 100.0 * float(alpha)
    q_high = 100.0 * (1.0 - float(alpha))
    sim_q_low = 100.0 * sim_alpha
    sim_q_high = 100.0 * (1.0 - sim_alpha)

    return {
        "n_items": n_items,
        "n_groups": n_groups,
        "n_boot": int(n_boot),
        "alpha": float(alpha),
        "num_endpoints": int(num_endpoints),
        "simultaneous_alpha": sim_alpha,
        "mean_a": float(a_arr.mean()),
        "mean_b": float(b_arr.mean()),
        "mean_diff": float((a_arr - b_arr).mean()),
        "a_lcb95": float(np.percentile(boot_a, q_low)),
        "a_ucb95": float(np.percentile(boot_a, q_high)),
        "b_lcb95": float(np.percentile(boot_b, q_low)),
        "b_ucb95": float(np.percentile(boot_b, q_high)),
        "diff_lcb95": float(np.percentile(boot_diff, q_low)),
        "diff_ucb95": float(np.percentile(boot_diff, q_high)),
        "diff_ci95_two_sided": [
            float(np.percentile(boot_diff, 100.0 * (alpha / 2.0))),
            float(np.percentile(boot_diff, 100.0 * (1.0 - alpha / 2.0))),
        ],
        "sim_a_lcb": float(np.percentile(boot_a, sim_q_low)),
        "sim_a_ucb": float(np.percentile(boot_a, sim_q_high)),
        "sim_diff_lcb": float(np.percentile(boot_diff, sim_q_low)),
        "sim_diff_ucb": float(np.percentile(boot_diff, sim_q_high)),
    }


def _coerce_binary_vector(vals: Sequence[bool | int], name: str) -> np.ndarray:
    if not isinstance(vals, (Sequence, np.ndarray)) or isinstance(
        vals, (str, bytes, bytearray, Mapping, set, frozenset)
    ):
        raise ValueError(f"{name} must be a binary sequence, not {type(vals).__name__}")
    if isinstance(vals, np.ndarray) and vals.ndim != 1:
        raise ValueError(f"{name} must be a 1D binary sequence, got shape {vals.shape}")
    if len(vals) == 0:
        raise ValueError(f"{name} must not be empty")
    out = np.empty(len(vals), dtype=np.int64)
    for i, v in enumerate(vals):
        if isinstance(v, (bool, np.bool_)):
            out[i] = int(v)
        elif isinstance(v, (int, np.integer)) and int(v) in (0, 1):
            out[i] = int(v)
        else:
            raise ValueError(f"Invalid binary outcome in {name}[{i}]: {v!r}")
    return out


def paired_four_cell(
    baseline_ok: Sequence[bool | int],
    candidate_ok: Sequence[bool | int],
) -> dict[str, Any]:
    """Compute exact 4-cell paired gain/loss contingency table."""
    b = _coerce_binary_vector(baseline_ok, "baseline_ok")
    c = _coerce_binary_vector(candidate_ok, "candidate_ok")
    if b.shape[0] != c.shape[0]:
        raise ValueError(f"Mismatched lengths: {b.shape[0]} vs {c.shape[0]}")

    n = int(b.shape[0])
    n_00 = int(np.sum((b == 0) & (c == 0)))
    n_01 = int(np.sum((b == 0) & (c == 1)))
    n_10 = int(np.sum((b == 1) & (c == 0)))
    n_11 = int(np.sum((b == 1) & (c == 1)))
    assert n_00 + n_01 + n_10 + n_11 == n

    b_acc = float(b.mean())
    c_acc = float(c.mean())
    return {
        "total": n,
        "wrong_to_wrong": n_00,
        "fixed": n_01,
        "broken": n_10,
        "right_to_right": n_11,
        "baseline_acc": b_acc,
        "candidate_acc": c_acc,
        "net_gain": float(n_01 - n_10) / float(n),
        "retention_loss": float(n_10 - n_01) / float(n),
    }


def _validate_four_cell_dict(table: Mapping[str, Any], ctx: str) -> list[str]:
    errors: list[str] = []
    req = ("wrong_to_wrong", "fixed", "broken", "right_to_right")
    if not all(k in table for k in req):
        return [f"{ctx}: missing 4-cell keys {req}"]
    if not all(_is_strict_int(table[k]) for k in req):
        return [f"{ctx}: non-integer counts in 4-cell table"]
    counts = [int(table[k]) for k in req]
    if any(v < 0 for v in counts):
        errors.append(f"{ctx}: negative counts in 4-cell table")
    total = sum(counts)
    if total <= 0:
        errors.append(f"{ctx}: total 4-cell count must be > 0")
        return errors
    if "total" in table:
        if not _is_strict_int(table["total"]):
            errors.append(f"{ctx}: 4-cell total is not an integer")
        elif int(table["total"]) != total:
            errors.append(f"{ctx}: 4-cell total mismatch {table['total']} != {total}")
    expected_loss = float(counts[2] - counts[1]) / float(total)
    if "retention_loss" in table:
        rl = table["retention_loss"]
        if not _is_real_number(rl) or not math.isfinite(float(rl)):
            errors.append(f"{ctx}: retention_loss invalid")
        elif abs(float(rl) - expected_loss) > 1e-6:
            errors.append(f"{ctx}: retention_loss mismatch {rl} != {expected_loss:.6f}")
    return errors


def evaluate_stage14b_gates(report: Mapping[str, Any]) -> dict[str, Any]:
    """Independent Go/No-Go gate evaluator for Stage 14B."""
    _assert_all_finite(report, "stage14b_report")
    if not isinstance(report, Mapping):
        raise ValueError("stage14b report must be a Mapping")
    failed: list[str] = []
    checks: dict[str, Any] = {}

    # 1. Step-5 GPU telemetry check (strict types, no bool(str) coercion)
    tel = report.get("step5_telemetry")
    tel_errs: list[str] = []
    if not isinstance(tel, Mapping):
        tel_ok = False
    else:
        saved = _require_bool(tel, "saved", "step5_telemetry", tel_errs)
        steps = _require_int(tel, "steps", "step5_telemetry", tel_errs, min_val=30)
        vram = _require_real_range(tel, "peak_vram_gb", "step5_telemetry", tel_errs, low=0.0, strict_gt_low=True)
        tps = _require_real_range(tel, "tokens_per_sec", "step5_telemetry", tel_errs, low=0.0, strict_gt_low=True)
        tel_ok = (saved is True) and (steps is not None) and (vram is not None) and (tps is not None) and len(tel_errs) == 0
    checks["step5_telemetry_ok"] = tel_ok
    if not tel_ok:
        failed.append("step5_telemetry")

    # 2. Primary family pairs >= 500, >= 70% both-correct, >= +15 pp lead over evidence swap
    fams = report.get("primary_families")
    family_results: dict[str, Any] = {}
    all_fams_ok = True
    for fam in STAGE14B_PRIMARY_FAMILIES:
        entry = fams.get(fam) if isinstance(fams, Mapping) else None
        if not isinstance(entry, Mapping):
            all_fams_ok = False
            failed.append(f"family_{fam}_missing")
            family_results[fam] = {"ok": False, "reason": "missing"}
            continue

        reasons: list[str] = []
        n_pairs = _require_int(entry, "num_pairs", fam, reasons, min_val=0)
        both_acc = _require_prob(entry, "both_correct_acc", fam, reasons)
        swap_acc = _require_prob(entry, "evidence_swap_acc", fam, reasons)

        if "opposite_binary_pairs" in entry:
            opp_flag = _require_bool(entry, "opposite_binary_pairs", fam, reasons)
        else:
            opp_flag = None

        marginal_acc = None
        if "marginal_acc" in entry and entry["marginal_acc"] is not None:
            marginal_acc = _require_prob(entry, "marginal_acc", fam, reasons)

        declared_chance = None
        if "declared_pair_chance" in entry and entry["declared_pair_chance"] is not None:
            declared_chance = _require_prob(entry, "declared_pair_chance", fam, reasons)

        if n_pairs is not None and n_pairs < 500:
            reasons.append(f"num_pairs={n_pairs}<500")
        if both_acc is not None and both_acc < 0.70:
            reasons.append(f"both_correct_acc={both_acc:.4f}<0.70")
        lead = (both_acc - swap_acc) if (both_acc is not None and swap_acc is not None) else None
        if lead is not None and lead < 0.15 - 1e-12:
            reasons.append(f"swap_lead={lead:.4f}<0.15")

        # Reject illegal 0.25 chance claims unconditionally on opposite-binary primary families
        if declared_chance is not None and declared_chance < 0.49:
            reasons.append(f"illegal_chance_claim={declared_chance}<0.50_on_opposite_binary")
        if opp_flag is False:
            reasons.append("opposite_binary_pairs_false")
        if marginal_acc is not None and both_acc == 0.0 and marginal_acc >= 0.45:
            reasons.append("trivial_always_flip_or_constant_collapse")
        if marginal_acc is not None and both_acc is not None and both_acc > marginal_acc + 1e-6:
            reasons.append("both_correct_exceeds_marginal_acc")

        fam_ok = len(reasons) == 0
        if not fam_ok:
            all_fams_ok = False
            failed.append(f"family_{fam}")
        family_results[fam] = {
            "ok": fam_ok,
            "num_pairs": n_pairs,
            "both_correct_acc": both_acc,
            "evidence_swap_acc": swap_acc,
            "lead": lead,
            "reasons": reasons,
        }
    checks["primary_families"] = family_results

    # 3. Post-training reversibility & geometry audit (strict >= 0 bounds, explicit presence)
    rev = report.get("reversibility_audit")
    rev_errs: list[str] = []
    if not isinstance(rev, Mapping):
        iso_ok = False
        nrmse_ok = False
        weak_ok = False
    else:
        iso_err = _require_real_range(rev, "isometry_max_error", "reversibility_audit", rev_errs, low=0.0)
        nrmse_pass_frac = _require_prob(rev, "bf16_nrmse_lt_2pct_frac", "reversibility_audit", rev_errs)
        silence_max = _require_real_range(rev, "silence_max_abs", "reversibility_audit", rev_errs, low=0.0)
        weak_rec = _require_prob(rev, "weak_30dbc_recovery", "reversibility_audit", rev_errs)

        iso_ok = (iso_err is not None) and (iso_err < 1e-4)
        nrmse_ok = (
            (nrmse_pass_frac is not None)
            and (nrmse_pass_frac >= 0.99)
            and (silence_max is not None)
            and (silence_max == 0.0)
        )
        weak_ok = (weak_rec is not None) and (weak_rec >= 0.95)

    geometry_passed = iso_ok and nrmse_ok and weak_ok and len(rev_errs) == 0
    if not iso_ok:
        failed.append("reversibility_isometry")
    if not nrmse_ok:
        failed.append("reversibility_bf16_nrmse")
    if not weak_ok:
        failed.append("reversibility_weak_30dbc")

    checks["geometry_passed"] = geometry_passed
    checks["frozen_alignment_passed"] = tel_ok and all_fams_ok
    passed = len(failed) == 0
    # Narrowed fallback: strictly when geometry passes AND primary-family frozen alignment fails
    fallback_allowed = bool(geometry_passed and not all_fams_ok)

    if passed:
        status = "PASSED"
    elif fallback_allowed:
        status = "FAILED_FALLBACK_ELIGIBLE"
    else:
        status = "FAILED"

    return {
        "passed": passed,
        "stage14b_status": status,
        "fallback_stage15_adapter_pilot_allowed": fallback_allowed,
        "failed_gates": failed,
        "checks": checks,
    }


def _evaluate_stage15_arm(
    arm_name: str,
    arm_data: Mapping[str, Any],
    *,
    frozen_ebq_lcb: float | None = None,
    confirmatory_default: bool = False,
) -> dict[str, Any]:
    failed: list[str] = []

    seeds = arm_data.get("seeds")
    if (
        not isinstance(seeds, Sequence)
        or isinstance(seeds, (str, bytes, bytearray))
        or not all(_is_strict_int(s) for s in seeds)
        or len({int(s) for s in seeds}) < 3
    ):
        failed.append("seeds_lt_3")

    for ep in ("signed_offset_lcb95", "timing_lcb95", "coherent_phase_lcb95"):
        ep_val = _require_prob(arm_data, ep, arm_name, failed)
        if ep_val is not None and ep_val < 0.80:
            failed.append(ep)

    ebq_lcb = _require_prob(arm_data, "ebq_unseen_trees_lcb95", arm_name, failed)
    ebq_gain = _require_real_range(arm_data, "ebq_gain_over_frozen", arm_name, failed, low=-1.0, high=1.0)
    if ebq_lcb is not None and ebq_lcb < 0.75:
        failed.append("ebq_unseen_trees_lcb95")
    if arm_name != "frozen":
        if ebq_gain is not None and ebq_gain < 0.10 - 1e-12:
            failed.append("ebq_gain_over_frozen")
        if frozen_ebq_lcb is not None and ebq_lcb is not None:
            actual_diff = ebq_lcb - frozen_ebq_lcb
            if actual_diff < 0.10 - 1e-6 and "ebq_gain_over_frozen" not in failed:
                failed.append("ebq_gain_over_frozen")
            if ebq_gain is not None and abs(ebq_gain - actual_diff) > 1e-4:
                failed.append("ebq_gain_over_frozen_inconsistent")
    else:
        if ebq_gain is not None and abs(ebq_gain) > 1e-4:
            failed.append("ebq_gain_over_frozen_inconsistent")

    f1_val = _require_prob(arm_data, "multisource_event_f1", arm_name, failed)
    if f1_val is not None and f1_val < 0.80:
        failed.append("multisource_event_f1")

    abst = _require_prob(arm_data, "unidentifiable_abstention", arm_name, failed)
    cov = _require_prob(arm_data, "answerable_coverage", arm_name, failed)
    if abst is not None and abst < 0.90:
        failed.append("unidentifiable_abstention")
    if cov is not None and cov < 0.80:
        if abst is not None and abst >= 0.90:
            failed.append("blanket_refusal_detected")
        else:
            failed.append("answerable_coverage")

    # Retention on BOTH g=0 and g=1
    ret = arm_data.get("retention")
    if not isinstance(ret, Mapping):
        failed.append("retention_missing")
    else:
        for ctx_key in ("g0_clean", "g1_irrelevant_iq"):
            ctx = ret.get(ctx_key)
            if not isinstance(ctx, Mapping):
                failed.append(f"retention_{ctx_key}_missing")
                continue
            ctx_confirmatory = False
            if "confirmatory" in ctx:
                c_val = _require_bool(ctx, "confirmatory", f"retention_{ctx_key}", failed)
                if c_val is not None:
                    ctx_confirmatory = c_val
                    if confirmatory_default and not ctx_confirmatory:
                        failed.append(f"retention_{ctx_key}_confirmatory_downgrade_not_allowed")
            is_confirmatory = bool(confirmatory_default or ctx_confirmatory)

            ucb95 = _require_real_range(ctx, "ucb95_acc_loss", f"{arm_name}.{ctx_key}", failed, low=0.0, high=1.0)
            if ucb95 is not None and ucb95 > 0.01 + 1e-12:
                failed.append(f"retention_{ctx_key}_ucb95")

            four_cell = ctx.get("four_cell")
            if not isinstance(four_cell, Mapping):
                failed.append(f"retention_{ctx_key}_four_cell_missing")
                continue

            fc_errs = _validate_four_cell_dict(four_cell, f"{arm_name}.{ctx_key}")
            if fc_errs:
                failed.extend(fc_errs)
            else:
                n00 = int(four_cell["wrong_to_wrong"])
                n01 = int(four_cell["fixed"])
                n10 = int(four_cell["broken"])
                n11 = int(four_cell["right_to_right"])
                fc_tot = n00 + n01 + n10 + n11
                fc_ret_loss = float(n10 - n01) / float(fc_tot)
                if ucb95 is not None and ucb95 < fc_ret_loss - 1e-6:
                    failed.append(f"retention_{ctx_key}_ucb95_below_4cell_loss")
                if fc_ret_loss > 0.01 + 1e-6:
                    failed.append(f"retention_{ctx_key}_4cell_loss_gt_1pp")

                if is_confirmatory:
                    if fc_tot < 5000:
                        failed.append(f"retention_{ctx_key}_confirmatory_n_lt_5000")
                    tango_ucb = tango_paired_noninferiority_ucb(n00, n01, n10, n11, alpha=0.0125)
                    if tango_ucb > 0.01 + 1e-12:
                        failed.append(f"retention_{ctx_key}_tango_ucb_gt_1pp")
                    if ucb95 is not None and ucb95 < tango_ucb - 1e-6:
                        failed.append(f"retention_{ctx_key}_ucb95_below_tango")
                    if n01 == 0 and n10 == 0:
                        exact_brk = exact_concordant_break_ucb(fc_tot, alpha=0.0125)
                        if exact_brk > 0.01 + 1e-12:
                            failed.append(f"retention_{ctx_key}_concordant_break_guard")

            max_alpha = 0.0125 if is_confirmatory else 0.05
            if "alpha" in ctx:
                alpha_boot = _require_real_range(
                    ctx,
                    "alpha",
                    f"{arm_name}.{ctx_key}",
                    failed,
                    low=0.0,
                    high=max_alpha,
                    strict_gt_low=True,
                )
            else:
                alpha_boot = max_alpha
            seed_boot = (
                _require_int(ctx, "bootstrap_seed", f"{arm_name}.{ctx_key}", failed)
                if "bootstrap_seed" in ctx
                else 14500
            )
            n_boot = (
                _require_int(ctx, "n_boot", f"{arm_name}.{ctx_key}", failed, min_val=100)
                if "n_boot" in ctx
                else 1000
            )

            # Cross-check if any raw paired/bootstrap array keys are provided
            if any(k in ctx for k in ("native_ok", "adapted_ok", "group_ids")):
                if "native_ok" not in ctx or "adapted_ok" not in ctx:
                    failed.append(f"retention_{ctx_key}_incomplete_paired_arrays")
                else:
                    try:
                        recomputed = paired_four_cell(ctx["native_ok"], ctx["adapted_ok"])
                    except (ValueError, TypeError) as exc:
                        failed.append(f"retention_{ctx_key}_invalid_paired_arrays:{exc}")
                        recomputed = None
                    if recomputed is not None and not fc_errs:
                        for k in ("wrong_to_wrong", "fixed", "broken", "right_to_right"):
                            if int(four_cell[k]) != recomputed[k]:
                                failed.append(f"retention_{ctx_key}_four_cell_mismatch_{k}")
                        if "group_ids" in ctx and seed_boot is not None and n_boot is not None:
                            alpha_eff = min(alpha_boot, max_alpha) if alpha_boot is not None else max_alpha
                            try:
                                boot = grouped_paired_bootstrap(
                                    ctx["native_ok"],
                                    ctx["adapted_ok"],
                                    ctx["group_ids"],
                                    n_boot=n_boot,
                                    alpha=alpha_eff,
                                    seed=seed_boot,
                                )
                            except (ValueError, TypeError) as exc:
                                failed.append(f"retention_{ctx_key}_invalid_bootstrap:{exc}")
                                boot = None
                            if boot is not None:
                                recomp_ucb = float(boot["diff_ucb95"])
                                if ucb95 is not None and ucb95 < recomp_ucb - 1e-6:
                                    failed.append(f"retention_{ctx_key}_ucb95_below_bootstrap")
                                if recomp_ucb > 0.01 + 1e-12:
                                    failed.append(f"retention_{ctx_key}_bootstrap_ucb95_gt_1pp")

    # Clean bypass invariant for gated arms
    if arm_name in ("frozen", "token_only", "prefix_latched"):
        cb_diff = _require_real_range(arm_data, "clean_bypass_max_abs_diff", arm_name, failed, low=0.0)
        cb_kl = _require_real_range(arm_data, "clean_bypass_kl", arm_name, failed, low=0.0)
        if cb_diff is not None and cb_diff != 0.0:
            failed.append("clean_bypass_max_abs_diff")
        if cb_kl is not None and cb_kl != 0.0:
            failed.append("clean_bypass_kl")

    return {
        "arm": arm_name,
        "passed": len(failed) == 0,
        "failed_gates": failed,
    }


def evaluate_stage15_gates(report: Mapping[str, Any]) -> dict[str, Any]:
    """Independent Go/No-Go gate evaluator for Stage 15 (4 arms x 3 seeds + empirical winner)."""
    _assert_all_finite(report, "stage15_report")
    if not isinstance(report, Mapping):
        raise ValueError("stage15 report must be a Mapping")
    failed: list[str] = []
    arms = report.get("arms")
    if not isinstance(arms, Mapping):
        return {"passed": False, "failed_gates": ["arms_missing"], "arm_results": {}, "winning_arm": None}

    if "confirmatory" in report and not _is_strict_bool(report["confirmatory"]):
        failed.append("invalid_confirmatory_flag")
    confirmatory_default = bool(report.get("confirmatory", False))

    missing_arms = [a for a in STAGE15_ARMS if a not in arms]
    if missing_arms:
        failed.append(f"missing_arms:{','.join(missing_arms)}")

    # Extract frozen EBQ baseline; invalid/omitted baseline cannot disable +10 pp cross-check
    frozen_ebq_lcb: float | None = None
    if "frozen" in arms and isinstance(arms["frozen"], Mapping):
        f_val = arms["frozen"].get("ebq_unseen_trees_lcb95")
        if _is_real_number(f_val) and math.isfinite(float(f_val)) and 0.0 <= float(f_val) <= 1.0:
            frozen_ebq_lcb = float(f_val)
        else:
            failed.append("frozen_ebq_baseline_invalid")

    arm_results: dict[str, Any] = {}
    for arm_name in STAGE15_ARMS:
        if arm_name in arms:
            arm_entry = arms[arm_name]
            if not isinstance(arm_entry, Mapping):
                failed.append(f"invalid_arm_entry:{arm_name}")
                arm_results[arm_name] = {
                    "arm": arm_name,
                    "passed": False,
                    "failed_gates": ["invalid_arm_mapping"],
                }
            else:
                arm_results[arm_name] = _evaluate_stage15_arm(
                    arm_name,
                    arm_entry,
                    frozen_ebq_lcb=frozen_ebq_lcb,
                    confirmatory_default=confirmatory_default,
                )

    for extra_name, extra_entry in arms.items():
        if extra_name not in STAGE15_ARMS and not isinstance(extra_entry, Mapping):
            failed.append(f"invalid_arm_entry:{extra_name}")

    passing_arms = [a for a, res in arm_results.items() if res["passed"]]

    # Select winning arm strictly empirically (prefer highest ebq_unseen_trees_lcb95 among passing arms)
    winning_arm: str | None = None
    if passing_arms:
        winning_arm = max(
            passing_arms,
            key=lambda a: (
                float(arms[a].get("ebq_unseen_trees_lcb95", 0.0)),
                float(arms[a].get("signed_offset_lcb95", 0.0)),
            ),
        )

    selected = report.get("selected_arm")
    reported_failed = report.get("reported_failed_gates")

    if selected is not None:
        if not isinstance(selected, str) or selected not in arm_results:
            failed.append("selected_arm_unknown")
        else:
            sel_res = arm_results[selected]
            if not sel_res["passed"]:
                failed.append(f"selected_arm_failed_gates:{selected}")
                if passing_arms:
                    failed.append("empirical_selection_mismatch")
            elif winning_arm is not None and selected != winning_arm:
                failed.append("empirical_selection_mismatch")
    else:
        if not passing_arms:
            failed.append("no_passing_arm")

    # Validate reported_failed_gates even when selected_arm is omitted
    if reported_failed is not None:
        if not isinstance(reported_failed, Sequence) or isinstance(reported_failed, (str, bytes, bytearray)):
            failed.append("hidden_or_mismatched_failed_gates")
        else:
            rep_set = set(str(x) for x in reported_failed)
            if selected is not None and isinstance(selected, str) and selected in arm_results:
                if rep_set != set(arm_results[selected]["failed_gates"]):
                    failed.append("hidden_or_mismatched_failed_gates")
            else:
                # Without selected_arm: if stage has failures or no passing arm, an empty reported_failed_gates hides failures
                all_arm_failed = {g for r in arm_results.values() for g in r["failed_gates"]}
                allowed = {frozenset(failed), frozenset(set(failed) | all_arm_failed)}
                if winning_arm is not None and len(failed) == 0:
                    allowed.add(frozenset(arm_results[winning_arm]["failed_gates"]))
                if frozenset(rep_set) not in allowed:
                    failed.append("hidden_or_mismatched_failed_gates")

    passed = len(failed) == 0 and winning_arm is not None
    return {
        "passed": passed,
        "winning_arm": winning_arm,
        "passing_arms": passing_arms,
        "failed_gates": failed,
        "arm_results": arm_results,
    }


def validate_stage16_dual_blind_ledger(adj: Mapping[str, Any]) -> list[str]:
    """Strict Astra Q2 validator for Stage 16 dual-blind 2-judge calibration & pre-unblinding ledger."""
    errors: list[str] = []
    if not isinstance(adj, Mapping):
        return ["adjudication_missing"]

    n_judges = _require_int(adj, "num_judges", "adjudication", errors)
    if n_judges is not None and n_judges != 2:
        errors.append("num_judges_not_2")

    ja = adj.get("judge_a_id")
    jb = adj.get("judge_b_id")
    if not isinstance(ja, str) or not isinstance(jb, str) or not ja.strip() or not jb.strip():
        errors.append("missing_judge_ids")
    elif ja.strip() == jb.strip():
        errors.append("duplicate_judge_id")
    elif {ja.strip(), jb.strip()} != {STAGE16_PINNED_JUDGE_A, STAGE16_PINNED_JUDGE_B}:
        errors.append("unpinned_judge_ids")

    for flag_key, err_key in (
        ("mutually_isolated", "judges_not_mutually_isolated"),
        ("identities_masked", "identities_not_masked"),
        ("reference_measurements_independent", "reference_measurements_not_independent"),
        ("disagreements_resolved_before_unblinding", "disagreements_not_resolved_pre_unblinding"),
        ("deterministic_numeric_tie_break", "missing_deterministic_numeric_tie_break"),
    ):
        fv = _require_bool(adj, flag_key, "adjudication", errors)
        if fv is False:
            errors.append(err_key)

    unres = _require_int(adj, "unresolved_disagreements", "adjudication", errors, min_val=0)
    if unres is not None and unres != 0:
        errors.append("unresolved_disagreements_nonzero")

    cal_cases = _require_int(adj, "calibration_cases", "adjudication", errors, min_val=0)
    if cal_cases is not None and cal_cases < 100:
        errors.append(f"calibration_cases={cal_cases}<100")

    rec = _require_prob(adj, "atomic_claim_recall", "adjudication", errors)
    if rec is not None and rec < 0.90:
        errors.append(f"atomic_claim_recall={rec:.4f}<0.90")

    uagr = _require_prob(adj, "unsupported_agreement", "adjudication", errors)
    if uagr is not None and uagr < 0.90:
        errors.append(f"unsupported_agreement={uagr:.4f}<0.90")

    rule = adj.get("non_numeric_support_rule")
    if rule not in ("2_of_2", "2/2"):
        errors.append("non_numeric_support_rule_not_2_of_2")

    digest = adj.get("pre_unblinding_ledger_sha256")
    if not isinstance(digest, str) or not _SHA256_RE.match(digest):
        errors.append("invalid_pre_unblinding_ledger_sha256")

    return errors


def evaluate_stage16_gates(report: Mapping[str, Any]) -> dict[str, Any]:
    """Independent Go/No-Go gate evaluator for Stage 16 locked field & dual-blind evaluation."""
    _assert_all_finite(report, "stage16_report")
    if not isinstance(report, Mapping):
        raise ValueError("stage16 report must be a Mapping")
    failed: list[str] = []

    lock = report.get("lock_policy")
    if not isinstance(lock, Mapping):
        failed.append("lock_policy_incomplete")
    else:
        lock_errs: list[str] = []
        lock_ok = all(
            _require_bool(lock, k, "lock_policy", lock_errs) is True
            for k in ("checkpoint_frozen", "frontend_frozen", "prompt_policy_frozen", "decoding_policy_frozen")
        )
        if not lock_ok or lock_errs:
            failed.append("lock_policy_incomplete")

    sources = report.get("sources")
    qualifying_sources: list[str] = []
    source_results: dict[str, Any] = {}

    if not isinstance(sources, Mapping) or not sources:
        failed.append("sources_missing")
    else:
        for s_name, s_data in sources.items():
            if not isinstance(s_data, Mapping):
                source_results[s_name] = {
                    "qualifying": False,
                    "is_case_study": False,
                    "reasons": ["invalid_source_mapping"],
                }
                failed.append(f"source_{s_name}_invalid")
                continue

            if "is_case_study" in s_data:
                if not _is_strict_bool(s_data["is_case_study"]):
                    source_results[s_name] = {
                        "qualifying": False,
                        "is_case_study": False,
                        "reasons": ["invalid_is_case_study_bool"],
                    }
                    failed.append(f"source_{s_name}")
                    continue
                if bool(s_data["is_case_study"]):
                    source_results[s_name] = {"qualifying": False, "is_case_study": True, "reasons": []}
                    continue

            reasons: list[str] = []
            n_groups = _require_int(s_data, "acquisition_groups", f"source_{s_name}", reasons, min_val=0)
            n_cases = _require_int(s_data, "scored_cases", f"source_{s_name}", reasons, min_val=0)
            lcb95 = _require_prob(s_data, "primary_lcb95", f"source_{s_name}", reasons)
            prim_acc = _require_prob(s_data, "primary_acc", f"source_{s_name}", reasons)
            ctrl_acc = _require_prob(s_data, "control_acc", f"source_{s_name}", reasons)
            sep_flag = _require_bool(s_data, "natural_and_digital_scored_separately", f"source_{s_name}", reasons)

            if n_groups is not None and n_groups < 20:
                reasons.append(f"acquisition_groups={n_groups}<20")
            if n_cases is not None and n_cases < 100:
                reasons.append(f"scored_cases={n_cases}<100")
            if n_groups is not None and n_cases is not None and n_groups > n_cases:
                reasons.append(f"acquisition_groups={n_groups}>scored_cases={n_cases}")
            if lcb95 is not None and lcb95 < 0.70:
                reasons.append(f"primary_lcb95={lcb95:.4f}<0.70")
            if prim_acc is not None and ctrl_acc is not None:
                lead = prim_acc - ctrl_acc
                if lead < 0.15 - 1e-12:
                    reasons.append(f"control_lead={lead:.4f}<0.15")
                if lcb95 is not None and lcb95 > prim_acc + 1e-6:
                    reasons.append("primary_lcb95_exceeds_primary_acc")
            if sep_flag is False:
                reasons.append("natural_vs_digital_not_separated")

            raw_keys = ("case_ok", "control_ok", "group_ids")
            has_any_raw = any(k in s_data for k in raw_keys)
            has_all_raw = all(k in s_data for k in raw_keys)
            if has_any_raw and not has_all_raw:
                reasons.append("incomplete_raw_bootstrap_arrays")
            elif has_all_raw:
                case_bin: np.ndarray | None = None
                ctrl_bin: np.ndarray | None = None
                try:
                    case_bin = _coerce_binary_vector(s_data["case_ok"], "case_ok")
                    ctrl_bin = _coerce_binary_vector(s_data["control_ok"], "control_ok")
                except (ValueError, TypeError) as exc:
                    reasons.append(f"invalid_bootstrap_inputs:{exc}")
                seed_boot = (
                    _require_int(s_data, "bootstrap_seed", f"source_{s_name}", reasons)
                    if "bootstrap_seed" in s_data
                    else 14600
                )
                n_boot = (
                    _require_int(s_data, "n_boot", f"source_{s_name}", reasons, min_val=100)
                    if "n_boot" in s_data
                    else 1000
                )
                boot: dict[str, Any] | None = None
                if case_bin is not None and ctrl_bin is not None and seed_boot is not None and n_boot is not None:
                    try:
                        boot = grouped_paired_bootstrap(
                            case_bin,
                            ctrl_bin,
                            s_data["group_ids"],
                            n_boot=n_boot,
                            seed=seed_boot,
                        )
                    except (ValueError, TypeError) as exc:
                        reasons.append(f"invalid_bootstrap_inputs:{exc}")
                        boot = None
                if boot is not None:
                    if int(boot["n_groups"]) < 20:
                        reasons.append(f"recomputed_groups={boot['n_groups']}<20")
                    if n_groups is not None and int(boot["n_groups"]) != n_groups:
                        reasons.append(f"recomputed_groups_mismatch={boot['n_groups']}!={n_groups}")
                    if int(boot["n_items"]) < 100:
                        reasons.append(f"recomputed_items={boot['n_items']}<100")
                    if n_cases is not None and int(boot["n_items"]) != n_cases:
                        reasons.append(f"recomputed_items_mismatch={boot['n_items']}!={n_cases}")
                    if float(boot["a_lcb95"]) < 0.70:
                        reasons.append(f"recomputed_lcb95={boot['a_lcb95']:.4f}<0.70")
                    if float(boot["mean_a"]) - float(boot["mean_b"]) < 0.15 - 1e-12:
                        reasons.append("recomputed_control_lead_lt_0.15")
                    if prim_acc is not None and abs(float(boot["mean_a"]) - prim_acc) > 1e-5:
                        reasons.append("recomputed_primary_acc_mismatch")
                    if ctrl_acc is not None and abs(float(boot["mean_b"]) - ctrl_acc) > 1e-5:
                        reasons.append("recomputed_control_acc_mismatch")
                    lcb_tol = 1e-5 if "bootstrap_seed" in s_data else 0.015
                    if lcb95 is not None and abs(float(boot["a_lcb95"]) - lcb95) > lcb_tol:
                        reasons.append("recomputed_primary_lcb95_mismatch")

            ok = len(reasons) == 0
            source_results[s_name] = {"qualifying": ok, "is_case_study": False, "reasons": reasons}
            if ok:
                qualifying_sources.append(s_name)
            else:
                failed.append(f"source_{s_name}")

    if len(qualifying_sources) < 2:
        failed.append(f"qualifying_sources={len(qualifying_sources)}<2")

    adj = report.get("adjudication")
    adj_reasons: list[str] = []
    if not isinstance(adj, Mapping):
        adj_reasons.append("adjudication_missing")
    else:
        n_judges = _require_int(adj, "num_judges", "adjudication", adj_reasons)
        if n_judges is not None and n_judges != 2:
            adj_reasons.append("num_judges_not_2")

        enforce_pinned = False
        if "enforce_pinned_judges" in adj:
            ep_val = _require_bool(adj, "enforce_pinned_judges", "adjudication", adj_reasons)
            if ep_val is not None:
                enforce_pinned = ep_val

        ja = adj.get("judge_a_id")
        jb = adj.get("judge_b_id")
        if not isinstance(ja, str) or not isinstance(jb, str) or not ja.strip() or not jb.strip():
            adj_reasons.append("missing_judge_ids")
        elif ja.strip() == jb.strip():
            adj_reasons.append("duplicate_judge_id")
        elif enforce_pinned and {ja.strip(), jb.strip()} != {
            STAGE16_PINNED_JUDGE_A,
            STAGE16_PINNED_JUDGE_B,
        }:
            adj_reasons.append("unpinned_judge_ids")

        for flag_key, err_key in (
            ("mutually_isolated", "judges_not_mutually_isolated"),
            ("identities_masked", "identities_not_masked"),
            ("reference_measurements_independent", "reference_measurements_not_independent"),
            ("disagreements_resolved_before_unblinding", "disagreements_not_resolved_pre_unblinding"),
        ):
            fv = _require_bool(adj, flag_key, "adjudication", adj_reasons)
            if fv is False:
                adj_reasons.append(err_key)

        unres = _require_int(adj, "unresolved_disagreements", "adjudication", adj_reasons, min_val=0)
        if unres is not None and unres != 0:
            adj_reasons.append("unresolved_disagreements_nonzero")

        sup_lcb = _require_prob(adj, "supported_claims_lcb95", "adjudication", adj_reasons)
        unsup_ucb = _require_prob(adj, "unsupported_claims_ucb95", "adjudication", adj_reasons)
        if sup_lcb is not None and sup_lcb < 0.80:
            adj_reasons.append(f"supported_claims_lcb95={sup_lcb:.4f}<0.80")
        if unsup_ucb is not None and unsup_ucb > 0.10 + 1e-12:
            adj_reasons.append(f"unsupported_claims_ucb95={unsup_ucb:.4f}>0.10")
        if "answerable_coverage" in adj:
            ans_cov = _require_prob(adj, "answerable_coverage", "adjudication", adj_reasons)
            if ans_cov is not None and ans_cov < 0.80:
                adj_reasons.append(f"answerable_coverage={ans_cov:.4f}<0.80")

        if "supported_k" in adj or "supported_n" in adj:
            sk = _require_int(adj, "supported_k", "adjudication", adj_reasons, min_val=0)
            sn = _require_int(adj, "supported_n", "adjudication", adj_reasons, min_val=1)
            if sk is not None and sn is not None:
                if sk > sn:
                    adj_reasons.append("supported_k_gt_supported_n")
                else:
                    w_sup = wilson_ci(sk, sn, alpha=0.05, one_sided=True)
                    if w_sup["lcb"] < 0.80:
                        adj_reasons.append(f"recomputed_supported_lcb95={w_sup['lcb']:.4f}<0.80")
                    if sup_lcb is not None and sup_lcb > w_sup["lcb"] + 1e-6:
                        adj_reasons.append("supported_lcb95_exceeds_wilson")

        if "unsupported_k" in adj or "unsupported_n" in adj:
            uk = _require_int(adj, "unsupported_k", "adjudication", adj_reasons, min_val=0)
            un = _require_int(adj, "unsupported_n", "adjudication", adj_reasons, min_val=1)
            if uk is not None and un is not None:
                if uk > un:
                    adj_reasons.append("unsupported_k_gt_unsupported_n")
                else:
                    w_uns = wilson_ci(uk, un, alpha=0.05, one_sided=True)
                    if w_uns["ucb"] > 0.10 + 1e-12:
                        adj_reasons.append(f"recomputed_unsupported_ucb95={w_uns['ucb']:.4f}>0.10")
                    if unsup_ucb is not None and unsup_ucb < w_uns["ucb"] - 1e-6:
                        adj_reasons.append("unsupported_ucb95_below_wilson")

        # Astra Q2 all-zero adverse group binomial bound
        adv_groups = adj.get("adverse_groups")
        if "adverse_groups" in adj:
            if not _is_strict_int(adv_groups) or int(adv_groups) < 0:
                adj_reasons.append("invalid_adverse_groups")
        if "enforce_zero_adverse_binomial" in adj:
            _require_bool(adj, "enforce_zero_adverse_binomial", "adjudication", adj_reasons)

        min_src_groups = min(
            (
                int(sources[s]["acquisition_groups"])
                for s in qualifying_sources
                if isinstance(sources, Mapping) and _is_strict_int(sources[s].get("acquisition_groups"))
            ),
            default=0,
        )
        ng_ov: int | None = None
        if "adverse_num_groups" in adj:
            ng_ov = _require_int(adj, "adverse_num_groups", "adjudication", adj_reasons, min_val=1)
            if ng_ov is not None and qualifying_sources and min_src_groups > 0 and ng_ov > min_src_groups:
                adj_reasons.append("adverse_num_groups_exceeds_qualifying_source_groups")

        alpha_adj = (
            _require_real_range(
                adj, "alpha_adj", "adjudication", adj_reasons, low=0.0, high=0.05, strict_gt_low=True
            )
            if "alpha_adj" in adj
            else 0.05
        )
        adv_is_zero = _is_strict_int(adv_groups) and int(adv_groups) == 0
        unsup_is_zero = _is_strict_int(adj.get("unsupported_k")) and int(adj["unsupported_k"]) == 0
        if adv_is_zero and _is_strict_int(adj.get("unsupported_k")) and int(adj["unsupported_k"]) > 0:
            adj_reasons.append("adverse_groups_zero_with_nonzero_unsupported_k")
        if _is_strict_int(adv_groups) and int(adv_groups) > 0 and unsup_is_zero:
            adj_reasons.append("nonzero_adverse_groups_with_zero_unsupported_k")
        check_zero_binom = adv_is_zero or unsup_is_zero
        if check_zero_binom:
            if "adverse_num_groups" in adj:
                if ng_ov is None:
                    n_grp_eval = 0
                elif qualifying_sources and min_src_groups > 0:
                    n_grp_eval = min(ng_ov, min_src_groups)
                else:
                    n_grp_eval = ng_ov
            else:
                n_grp_eval = min_src_groups
            if n_grp_eval <= 0:
                adj_reasons.append("zero_adverse_binomial_missing_groups")
            elif alpha_adj is not None:
                alpha_eff = min(alpha_adj, 0.05)
                zero_ub = exact_zero_adverse_binomial_ucb(n_grp_eval, alpha=alpha_eff)
                if zero_ub > 0.10 + 1e-12:
                    adj_reasons.append(f"zero_adverse_binomial_ucb={zero_ub:.4f}>0.10")

        # Optional Astra Q2 calibration / ledger fields validated strictly whenever present
        ledger_keys = {
            "calibration_cases",
            "atomic_claim_recall",
            "unsupported_agreement",
            "non_numeric_support_rule",
            "deterministic_numeric_tie_break",
            "pre_unblinding_ledger_sha256",
        }
        if any(k in adj for k in ledger_keys):
            for l_err in validate_stage16_dual_blind_ledger(adj):
                if l_err not in adj_reasons:
                    adj_reasons.append(l_err)

    if adj_reasons:
        failed.append("dual_blind_adjudication")

    return {
        "passed": len(failed) == 0,
        "qualifying_sources": qualifying_sources,
        "source_results": source_results,
        "adjudication_reasons": adj_reasons,
        "failed_gates": failed,
    }


def validate_structured_json_v1(raw_text: str, required_slots: Sequence[str]) -> dict[str, Any]:
    """Strict Astra Q6 one-decode, no-repair structured JSON v1 validator.

    Rejects duplicate keys, unknown keys, nonfinite constants (NaN/Infinity), trailing prose or
    markdown wrappers, missing/extra/reordered slots, invalid half-open intervals, and un-frozen
    abstention reasons.
    """
    if not isinstance(raw_text, str):
        raise ValueError("Structured output must be a str")
    stripped = raw_text.strip()
    if not (stripped.startswith("{") and stripped.endswith("}")):
        raise ValueError("Structured output must be a single raw JSON object without wrappers or trailing prose")

    def _no_dup_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        obj: dict[str, Any] = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"Duplicate JSON key: {k!r}")
            obj[k] = v
        return obj

    def _reject_const(token: str) -> Any:
        raise ValueError(f"Non-finite JSON constant rejected: {token!r}")

    parsed = json.loads(
        stripped,
        object_pairs_hook=_no_dup_hook,
        parse_constant=_reject_const,
    )
    if not isinstance(parsed, dict):
        raise ValueError("Top-level JSON value must be an object")

    allowed_top = {"v", "items", "evidence", "explanation"}
    unknown_top = set(parsed.keys()) - allowed_top
    if unknown_top:
        raise ValueError(f"Unknown top-level JSON keys: {sorted(unknown_top)}")
    for req_top in ("v", "items", "evidence"):
        if req_top not in parsed:
            raise ValueError(f"Missing required top-level key: {req_top!r}")

    if not _is_strict_int(parsed["v"]) or int(parsed["v"]) != 1:
        raise ValueError(f"Expected integer schema version v=1, got {parsed['v']!r}")

    if "explanation" in parsed and parsed["explanation"] is not None and not isinstance(parsed["explanation"], str):
        raise ValueError("explanation must be a str or null")

    evidence = parsed["evidence"]
    if not isinstance(evidence, list):
        raise ValueError("evidence must be a list of half-open intervals")
    for idx, iv in enumerate(evidence):
        if isinstance(iv, list):
            if len(iv) != 2 or not (_is_strict_int(iv[0]) and _is_strict_int(iv[1])):
                raise ValueError(f"Invalid evidence interval at [{idx}]: {iv!r}")
            s0, s1 = int(iv[0]), int(iv[1])
        elif isinstance(iv, dict):
            if set(iv.keys()) != {"start_sample", "end_sample"}:
                raise ValueError(f"Invalid evidence object keys at [{idx}]: {sorted(iv.keys())}")
            if not (_is_strict_int(iv["start_sample"]) and _is_strict_int(iv["end_sample"])):
                raise ValueError(f"Non-integer evidence bounds at [{idx}]")
            s0, s1 = int(iv["start_sample"]), int(iv["end_sample"])
        else:
            raise ValueError(f"Unsupported evidence interval type at [{idx}]")
        if s0 < 0 or s1 <= s0:
            raise ValueError(f"Invalid half-open evidence interval [{s0}, {s1}) at [{idx}]")

    items = parsed["items"]
    if not isinstance(items, list):
        raise ValueError("items must be a list")

    req_list = list(required_slots)
    if len(req_list) != len(set(req_list)):
        raise ValueError("required_slots must be unique")

    seen_slots: list[str] = []
    for idx, item in enumerate(items):
        if not isinstance(item, dict):
            raise ValueError(f"items[{idx}] must be an object")
        slot = item.get("slot")
        kind = item.get("kind")
        if not isinstance(slot, str) or not slot:
            raise ValueError(f"items[{idx}] missing valid slot name")
        if not isinstance(kind, str):
            raise ValueError(f"items[{idx}] missing valid kind")
        seen_slots.append(slot)

        if kind == "scalar":
            if set(item.keys()) != {"slot", "kind", "value", "unit"}:
                raise ValueError(f"items[{idx}] invalid scalar keys: {sorted(item.keys())}")
            if not _is_real_number(item["value"]) or not math.isfinite(float(item["value"])):
                raise ValueError(f"items[{idx}] scalar value must be finite real")
            if not isinstance(item["unit"], str) or not item["unit"].strip():
                raise ValueError(f"items[{idx}] scalar unit must be non-empty str")
        elif kind == "choice":
            if set(item.keys()) != {"slot", "kind", "value"}:
                raise ValueError(f"items[{idx}] invalid choice keys: {sorted(item.keys())}")
            if not isinstance(item["value"], str) or not item["value"].strip():
                raise ValueError(f"items[{idx}] choice value must be non-empty str")
        elif kind == "count":
            if set(item.keys()) != {"slot", "kind", "value"}:
                raise ValueError(f"items[{idx}] invalid count keys: {sorted(item.keys())}")
            if not _is_strict_int(item["value"]) or int(item["value"]) < 0:
                raise ValueError(f"items[{idx}] count value must be non-negative int")
        elif kind == "events":
            if set(item.keys()) != {"slot", "kind", "value"}:
                raise ValueError(f"items[{idx}] invalid events keys: {sorted(item.keys())}")
            evs = item["value"]
            if not isinstance(evs, list):
                raise ValueError(f"items[{idx}] events value must be a list")
            for e_idx, ev in enumerate(evs):
                if not isinstance(ev, dict) or set(ev.keys()) != {"id", "on_sample", "off_sample", "offset_hz"}:
                    raise ValueError(f"items[{idx}].value[{e_idx}] invalid event schema")
                if not isinstance(ev["id"], str) or not ev["id"].strip():
                    raise ValueError(f"items[{idx}].value[{e_idx}] invalid event id")
                if not (_is_strict_int(ev["on_sample"]) and _is_strict_int(ev["off_sample"])):
                    raise ValueError(f"items[{idx}].value[{e_idx}] non-integer event bounds")
                if int(ev["on_sample"]) < 0 or int(ev["off_sample"]) <= int(ev["on_sample"]):
                    raise ValueError(f"items[{idx}].value[{e_idx}] invalid half-open event span")
                if not _is_real_number(ev["offset_hz"]) or not math.isfinite(float(ev["offset_hz"])):
                    raise ValueError(f"items[{idx}].value[{e_idx}] non-finite offset_hz")
        elif kind == "abstain":
            if set(item.keys()) != {"slot", "kind", "reason"}:
                raise ValueError(f"items[{idx}] invalid abstain keys: {sorted(item.keys())}")
            if item["reason"] not in FROZEN_ABSTENTION_REASONS:
                raise ValueError(
                    f"items[{idx}] invalid abstention reason {item['reason']!r}; "
                    f"expected one of {FROZEN_ABSTENTION_REASONS}"
                )
        else:
            raise ValueError(f"items[{idx}] unknown kind {kind!r}")

    if seen_slots != req_list:
        raise ValueError(f"Slot order/membership mismatch: got {seen_slots}, expected {req_list}")

    return parsed


def _parse_mixture_events(events: Sequence[Mapping[str, Any]], label: str) -> list[tuple[int, int, float]]:
    parsed: list[tuple[int, int, float]] = []
    for idx, ev in enumerate(events):
        if not isinstance(ev, Mapping):
            raise ValueError(f"{label}[{idx}] must be a Mapping")
        for key in ("on_sample", "off_sample", "offset_hz"):
            if key not in ev:
                raise ValueError(f"{label}[{idx}] missing key {key!r}")
        on_val = ev["on_sample"]
        off_val = ev["off_sample"]
        hz_val = ev["offset_hz"]
        if not (_is_strict_int(on_val) and _is_strict_int(off_val)):
            raise ValueError(f"{label}[{idx}] on_sample/off_sample must be strict integers")
        s0, s1 = int(on_val), int(off_val)
        if s0 < 0 or s1 <= s0:
            raise ValueError(f"Invalid {label}[{idx}] span [{s0}, {s1})")
        if not _is_real_number(hz_val) or not math.isfinite(float(hz_val)):
            raise ValueError(f"{label}[{idx}] offset_hz must be finite real, got {hz_val!r}")
        parsed.append((s0, s1, float(hz_val)))
    return parsed


def match_mixture_events_hungarian(
    pred_events: Sequence[Mapping[str, Any]],
    ref_events: Sequence[Mapping[str, Any]],
    f_tol_hz: float,
) -> dict[str, Any]:
    """Exact Astra Q6 one-to-one Hungarian matching for multi-source mixture events.

    Eligibility: time IoU >= 0.50 and |pred_offset_hz - ref_offset_hz| <= f_tol_hz.
    Objective: maximize cardinality first, then minimize sum((1 - IoU) + |df| / f_tol_hz).
    """
    if not _is_real_number(f_tol_hz) or not math.isfinite(float(f_tol_hz)) or float(f_tol_hz) <= 0.0:
        raise ValueError(f"f_tol_hz must be finite and > 0, got {f_tol_hz!r}")
    tol = float(f_tol_hz)
    parsed_pred = _parse_mixture_events(pred_events, "pred_events")
    parsed_ref = _parse_mixture_events(ref_events, "ref_events")
    n_p = len(parsed_pred)
    n_r = len(parsed_ref)

    if n_p == 0 and n_r == 0:
        return {"tp": 0, "fp": 0, "fn": 0, "precision": 1.0, "recall": 1.0, "f1": 1.0, "matches": [], "total_cost": 0.0}
    if n_p == 0 or n_r == 0:
        return {
            "tp": 0,
            "fp": n_p,
            "fn": n_r,
            "precision": 0.0,
            "recall": 0.0,
            "f1": 0.0,
            "matches": [],
            "total_cost": 0.0,
        }

    # Unmatched penalty strictly dominates maximum possible sum of real edge costs (< 1.5 * min(n_p, n_r))
    scale = float(max(1, min(n_p, n_r)))
    dummy_cost = 100.0 * scale
    infeasible_cost = 1.0e6 * scale
    cost_mat = np.full((n_p, n_r + n_p), infeasible_cost, dtype=np.float64)
    iou_mat = np.zeros((n_p, n_r), dtype=np.float64)
    df_mat = np.zeros((n_p, n_r), dtype=np.float64)
    eligible = np.zeros((n_p, n_r), dtype=bool)

    for i, (p0, p1, pf) in enumerate(parsed_pred):
        cost_mat[i, n_r + i] = dummy_cost
        for j, (r0, r1, rf) in enumerate(parsed_ref):
            inter = max(0, min(p1, r1) - max(p0, r0))
            union = (p1 - p0) + (r1 - r0) - inter
            iou = float(inter) / float(union) if union > 0 else 0.0
            df = abs(pf - rf)
            iou_mat[i, j] = iou
            df_mat[i, j] = df
            if iou >= 0.50 - 1e-12 and df <= tol + 1e-12:
                eligible[i, j] = True
                # Canonical tie-breaker negligible compared to physical costs
                tie_eps = (i * (n_r + 1) + j) * 1e-12
                cost_mat[i, j] = (1.0 - iou) + (df / tol) + tie_eps

    row_ind, col_ind = linear_sum_assignment(cost_mat)
    matches: list[dict[str, Any]] = []
    total_cost = 0.0
    for r_i, c_j in zip(row_ind.tolist(), col_ind.tolist()):
        if c_j < n_r and eligible[r_i, c_j]:
            iou = float(iou_mat[r_i, c_j])
            df = float(df_mat[r_i, c_j])
            edge_cost = (1.0 - iou) + (df / tol)
            total_cost += edge_cost
            matches.append(
                {
                    "pred_index": r_i,
                    "ref_index": c_j,
                    "iou": iou,
                    "abs_df_hz": df,
                    "cost": edge_cost,
                }
            )

    tp = len(matches)
    fp = n_p - tp
    fn = n_r - tp
    precision = float(tp) / float(n_p) if n_p > 0 else 0.0
    recall = float(tp) / float(n_r) if n_r > 0 else 0.0
    f1 = (2.0 * float(tp)) / float(2 * tp + fp + fn) if (2 * tp + fp + fn) > 0 else 0.0
    return {
        "tp": tp,
        "fp": fp,
        "fn": fn,
        "precision": precision,
        "recall": recall,
        "f1": f1,
        "matches": matches,
        "total_cost": total_cost,
    }


def collect_stage14_scan_files(stage14_dir: Path | None = None) -> list[Path]:
    """Collect non-cache/non-binary files under stage14_open_signal for hygiene checks."""
    sdir = (stage14_dir or STAGE14_DIR).resolve()
    ignored_parts = {"__pycache__", ".pytest_cache"}
    ignored_suffixes = {".pyc", ".pyo", ".pt", ".pth", ".ckpt", ".log"}
    return [
        p
        for p in sorted(sdir.rglob("*"))
        if p.is_file()
        and not any(part in ignored_parts for part in p.parts)
        and p.suffix.lower() not in ignored_suffixes
    ]


def snapshot_dir_sha256(target_dir: Path) -> dict[str, str]:
    """Hash all non-cache files in a directory for untracked immutability verification."""
    out: dict[str, str] = {}
    if not target_dir.is_dir():
        return out
    ignored_parts = {"__pycache__", ".pytest_cache"}
    for p in sorted(target_dir.rglob("*")):
        if not p.is_file() or any(part in ignored_parts for part in p.parts):
            continue
        h = hashlib.sha256()
        with p.open("rb") as fh:
            for chunk in iter(lambda: fh.read(65536), b""):
                h.update(chunk)
        out[p.relative_to(target_dir).as_posix()] = h.hexdigest()
    return out


def _git_stdout(repo_root: Path, args: Sequence[str]) -> tuple[int, str]:
    proc = subprocess.run(
        ["git", *args],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    return proc.returncode, proc.stdout.strip()


def audit_repo_hygiene_and_immutability(repo_root: Path | None = None) -> dict[str, Any]:
    """Run full hygiene, markdown link, legacy manifest, and git OID immutability audit."""
    rr = (repo_root or REPO_ROOT).resolve()
    s14 = rr / "research" / "stage14_open_signal"
    scan_files = collect_stage14_scan_files(s14)

    hyg_res = contracts.check_hygiene(scan_files, repo_root=rr)
    ci_errors: list[str] = []
    for fpath in scan_files:
        rel = fpath.relative_to(rr).as_posix()
        try:
            ci_hyg.scan_file_hygiene(rr, rel)
        except Exception as exc:
            ci_errors.append(f"{rel}: {exc}")

    # Legacy manifest checks (independent of untracked stage11_pilot)
    manifest_ok = True
    manifest_errors: list[str] = []
    try:
        ci_hyg.verify_stage9a_with_windows_collation(rr)
        ci_hyg.verify_stage8_manifest(rr, "research/stage8_math_optimal/MANIFEST.sha256")
        ci_hyg.verify_stage8_manifest(rr, "research/stage8_experiments/MANIFEST.sha256")
        ci_hyg.verify_sha256sums_manifest(rr, rr / "research" / "stage9b_4b_dissection" / "SHA256SUMS")
        ci_hyg.verify_sha256sums_manifest(rr, rr / "research" / "stage9b_sdr_soft_routing" / "SHA256SUMS")
    except Exception as exc:
        manifest_ok = False
        manifest_errors.append(str(exc))

    # Stage 9A frozen check
    stage9a_frozen = contracts.verify_stage9a_frozen(rr)

    # Exact HEAD:<path> OID + clean git status check for tracked immutable paths
    oid_results: dict[str, Any] = {}
    all_oids_ok = True
    for rel_path, expected_oid in IMMUTABLE_TRACKED_OIDS.items():
        rc_oid, actual_oid = _git_stdout(rr, ["rev-parse", f"HEAD:{rel_path}"])
        rc_st, st_out = _git_stdout(rr, ["status", "--porcelain", "--", rel_path])
        ok = (rc_oid == 0) and (actual_oid == expected_oid) and (rc_st == 0) and (st_out == "")
        if not ok:
            all_oids_ok = False
        oid_results[rel_path] = {
            "expected_oid": expected_oid,
            "actual_oid": actual_oid,
            "status": st_out,
            "ok": ok,
        }

    # Untracked stage11_pilot check
    _, ls_11 = _git_stdout(rr, ["ls-files", "research/stage11_pilot"])
    _, cached_11 = _git_stdout(rr, ["diff", "--cached", "--name-only", "--", "research/stage11_pilot"])
    stage11_untracked_ok = (ls_11 == "") and (cached_11 == "")

    passed = (
        hyg_res["hygiene_hits"] == 0
        and len(ci_errors) == 0
        and manifest_ok
        and bool(stage9a_frozen.get("ok", False))
        and all_oids_ok
        and stage11_untracked_ok
    )
    return {
        "passed": passed,
        "files_scanned": len(scan_files),
        "hygiene_hits": int(hyg_res["hygiene_hits"]),
        "hygiene_details": hyg_res["hits"],
        "ci_scan_errors": ci_errors,
        "manifests_ok": manifest_ok,
        "manifest_errors": manifest_errors,
        "stage9a_frozen": stage9a_frozen,
        "immutable_oids": oid_results,
        "all_oids_ok": all_oids_ok,
        "stage11_untracked_ok": stage11_untracked_ok,
    }
