"""Stage 22 R2 Standalone 8-Fixture Fail-Closed Poison-Pill Gate Suite (P0-1).

Verifies fail-closed rejection on ALL 8 mandatory poison pills (and non-vacuous
PASS on paired positive controls):
  1. `(strict=9/16, free=25/32)`               -> `STOP_ADDRESS`
  2. `(strict=0/64, controls=OK)`              -> `FAIL_GATE`
  3. `POWER_68 = 1` (even with `twin_eq=True`) -> `FAIL_CONTROLS`
  4. Live `c63 A-S1` (`1/40, drop=-0.025, delta=-0.0015625`)
                                               -> `FORMAT_INIT_ONLY` / `VACUOUS_SIGNAL_BLIND`
  5. Swapped `root_id` across clean/deg cells  -> `AssertionError`
  6. Timed-out query                           -> scored as `0`, KEPT in denominator
  7. `legal_wrong_A` counterfactual suffix skip-> `FAIL_CAUSAL_CHAIN`
  8. Witness H / `1.15*pi` CFO burst           -> `REJECTED_ADMISSION` (valid 0/5 dB PASS)

Zero GPU / network / `blind64` / Lean dependencies (pure Python stdlib).
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_r2_audit"

from . import (
    ABS_CFO_ADMISSION_RAD,
    A_D0R_OFFICIAL_GATE_METRIC,
    A_D0R_PASS_THRESH,
    A_D0R_ROOTS_PER_PANEL,
    A_S1_MAX_SAME_PRED_RATE,
    A_S1_MAX_TAIL16_SINGLE_ANS_LOSS,
    A_S1_MIN_DROP,
    A_S1_MIN_GOLD_LOGIT_DELTA,
    A_S1_MIN_PHASE_STRICT,
    A_S1_MIN_STRICT_TOTAL,
    A_S1_PHASE_TOTAL,
    A_S1_STRICT_TOTAL,
    A_S1_VACUOUS_DROP_CUTOFF,
    GLRT_DEFAULT_WINDOW_LEN,
    GLRT_MIN_FLOOR,
    GLRT_SIGMA_MULTIPLIER,
    LOW_CONTRAST_MF_B_WARN,
    MIN_MF_B_ABS,
    MIN_PILOT_FLATNESS_TMPL,
    S22_R2_AUDIT_SPEC_ID,
)


def _wrap_to_minus_pi_pi(angle_rad: float) -> float:
    return (angle_rad + math.pi) % (2.0 * math.pi) - math.pi


# ---------------------------------------------------------------------------
# Hardened Fail-Closed Gate Functions
# ---------------------------------------------------------------------------


def evaluate_hard_controls(
    *,
    n_roots: int,
    ctrl_n: int,
    power_68_strict_count: int,
    null_68_strict_count: int,
    power_68_twin_eq: bool,
    null_68_twin_eq: bool,
    parent_intact_all: bool,
    bypass_max_abs_diff: float = 0.0,
    cache_intact_all: bool = True,
) -> dict[str, Any]:
    """Fail-closed control gate enforcing full ctrl_n coverage, 0/N hits, and integrity."""
    reasons: list[str] = []
    if n_roots <= 0:
        reasons.append("n_roots_must_be_positive")
    if ctrl_n < n_roots:
        reasons.append(f"insufficient_ctrl_n:{ctrl_n}<{n_roots}")
    if power_68_strict_count != 0:
        reasons.append(f"power_68_leak:{power_68_strict_count}")
    if null_68_strict_count != 0:
        reasons.append(f"null_68_leak:{null_68_strict_count}")
    if not power_68_twin_eq:
        reasons.append("power_68_twin_not_identical")
    if not null_68_twin_eq:
        reasons.append("null_68_twin_not_identical")
    if not parent_intact_all:
        reasons.append("parent_cache_mutated")
    if not math.isfinite(bypass_max_abs_diff) or bypass_max_abs_diff != 0.0:
        reasons.append(f"bypass_nonzero:{bypass_max_abs_diff}")
    if not cache_intact_all:
        reasons.append("cache_integrity_failed")

    passed = len(reasons) == 0
    return {
        "passed": passed,
        "status": "PASS" if passed else "FAIL_CONTROLS",
        "reasons": reasons,
    }


def classify_a_d0r_gate(
    *,
    b2_comp_strict_roots: int,
    n_roots: int = A_D0R_ROOTS_PER_PANEL,
    b1_strict_roots: int,
    b_abst_strict_roots: int,
    b2_jump_strict_roots: int,
    free_10id_exact: float,
    a_exact: float,
    b_exact_given_gold_a: float,
    s_exact_given_gold_ab: float,
    r_exact_given_gold_prefix: float,
    l_exact_given_gold_prefix: float,
    format_exact: float,
    pipes_exact: float,
    eos_exact: float,
    pass_thresh: int = A_D0R_PASS_THRESH,
    b_exact_given_gold_a_cf: float | None = None,
    controls: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Hardened A-D0R classifier gating strictly on `B2_comp_strict_roots`."""
    if controls is not None and not controls.get("passed", False):
        return {
            "passed": False,
            "status": "FAIL_CONTROLS",
            "official_gate_metric": A_D0R_OFFICIAL_GATE_METRIC,
            "diagnostic_free_10id_exact": float(free_10id_exact),
            "reasons": list(controls.get("reasons", ["controls_failed"])),
        }

    all_panels_pass = (
        b1_strict_roots >= pass_thresh
        and b_abst_strict_roots >= pass_thresh
        and b2_jump_strict_roots >= pass_thresh
        and b2_comp_strict_roots >= pass_thresh
    )
    memorizer_gap = (
        float(b_exact_given_gold_a) - float(b_exact_given_gold_a_cf)
        if b_exact_given_gold_a_cf is not None
        else None
    )

    if memorizer_gap is not None and b_exact_given_gold_a >= 0.90 and memorizer_gap > 0.25:
        return {
            "passed": False,
            "status": "STOP_MEMORIZER_TRAP",
            "official_gate_metric": A_D0R_OFFICIAL_GATE_METRIC,
            "diagnostic_free_10id_exact": float(free_10id_exact),
            "memorizer_clean_minus_cf_gap": memorizer_gap,
            "reasons": [
                f"clean_cf_b_gap:{memorizer_gap:.4f}>0.25",
            ],
        }

    if all_panels_pass:
        return {
            "passed": True,
            "status": "PASS",
            "official_gate_metric": A_D0R_OFFICIAL_GATE_METRIC,
            "diagnostic_free_10id_exact": float(free_10id_exact),
            "reasons": [],
        }

    if min(format_exact, pipes_exact, eos_exact) < 0.90:
        status = "STOP_FORMAT"
    elif (
        a_exact < 0.90
        or b_exact_given_gold_a < 0.90
        or b1_strict_roots < pass_thresh
        or b_abst_strict_roots < pass_thresh
        or b2_jump_strict_roots < pass_thresh
    ):
        status = "STOP_ADDRESS"
    elif s_exact_given_gold_ab < 0.90 or r_exact_given_gold_prefix < 0.90:
        status = "STOP_ARITHMETIC"
    elif l_exact_given_gold_prefix < 0.90:
        status = "STOP_OPTION_MAP"
    else:
        # All TF conditional stages >= 0.90 yet free-run failed threshold -> exposure bias!
        status = "STOP_EXPOSURE_BIAS"

    return {
        "passed": False,
        "status": status,
        "official_gate_metric": A_D0R_OFFICIAL_GATE_METRIC,
        "b2_comp_strict_roots": int(b2_comp_strict_roots),
        "n_roots": int(n_roots),
        "diagnostic_free_10id_exact": float(free_10id_exact),
        "reasons": [
            f"{A_D0R_OFFICIAL_GATE_METRIC}={b2_comp_strict_roots}/{n_roots}<{pass_thresh}",
        ],
    }


def evaluate_public_panel_gate(
    *,
    strict_hits: int,
    n_roots: int,
    min_strict_rate: float,
    controls: Mapping[str, Any],
    tokenizer_audit_passed: bool = True,
) -> dict[str, Any]:
    """Composite public panel gate requiring controls AND non-zero panel accuracy."""
    if not controls.get("passed", False):
        return {
            "passed": False,
            "status": "FAIL_CONTROLS",
            "reasons": list(controls.get("reasons", ["controls_failed"])),
        }
    reasons: list[str] = []
    if not tokenizer_audit_passed:
        reasons.append("tokenizer_audit_failed")
    if n_roots <= 0:
        reasons.append("n_roots_must_be_positive")
        rate = 0.0
    else:
        rate = strict_hits / float(n_roots)
        if strict_hits <= 0:
            reasons.append("strict_hits_zero")
        if rate < min_strict_rate:
            reasons.append(f"strict_rate_below_min:{rate:.6f}<{min_strict_rate:.6f}")
    passed = len(reasons) == 0
    return {
        "passed": passed,
        "status": "PASS" if passed else "FAIL_GATE",
        "strict_hits": int(strict_hits),
        "n_roots": int(n_roots),
        "strict_rate": float(rate),
        "reasons": reasons,
    }


def evaluate_a_s1_gate(
    *,
    bypass_max_abs_diff: float,
    cache_intact_all: bool,
    power_68_strict_count: int,
    null_68_strict_count: int,
    signal_causal_drop: float,
    gold_logit_delta: float,
    same_pred_despite_shuffle_rate: float,
    phase_strict_count: int,
    strict_pair_count: int,
    tail16_single_ans_loss: float,
    alias_equivariance: float | None = None,
    option_remap_equivariance: float | None = None,
    n_phase: int = A_S1_PHASE_TOTAL,
    n_pairs: int = A_S1_STRICT_TOTAL,
) -> dict[str, Any]:
    """Strict union A-S1 gate (H4 ruling): blocks prior-saddle false-green PASS."""
    failures: list[str] = []
    if not math.isfinite(bypass_max_abs_diff) or bypass_max_abs_diff != 0.0:
        failures.append(f"bypass_nonzero:{bypass_max_abs_diff}")
    if not cache_intact_all:
        failures.append("cache_not_intact")
    if power_68_strict_count != 0:
        failures.append(f"power_68_leak:{power_68_strict_count}")
    if null_68_strict_count != 0:
        failures.append(f"null_68_leak:{null_68_strict_count}")
    if not math.isfinite(signal_causal_drop) or signal_causal_drop < A_S1_MIN_DROP:
        failures.append(f"signal_causal_drop:{signal_causal_drop}<{A_S1_MIN_DROP}")
    if not math.isfinite(gold_logit_delta) or gold_logit_delta < A_S1_MIN_GOLD_LOGIT_DELTA:
        failures.append(f"gold_logit_delta:{gold_logit_delta}<{A_S1_MIN_GOLD_LOGIT_DELTA}")
    if not math.isfinite(same_pred_despite_shuffle_rate) or same_pred_despite_shuffle_rate >= A_S1_MAX_SAME_PRED_RATE:
        failures.append(
            f"same_pred_despite_shuffle:{same_pred_despite_shuffle_rate}>={A_S1_MAX_SAME_PRED_RATE}"
        )
    if phase_strict_count < A_S1_MIN_PHASE_STRICT or n_phase != A_S1_PHASE_TOTAL:
        failures.append(f"phase_strict:{phase_strict_count}/{n_phase}<{A_S1_MIN_PHASE_STRICT}/{A_S1_PHASE_TOTAL}")
    if strict_pair_count < A_S1_MIN_STRICT_TOTAL or n_pairs != A_S1_STRICT_TOTAL:
        failures.append(f"strict_pair:{strict_pair_count}/{n_pairs}<{A_S1_MIN_STRICT_TOTAL}/{A_S1_STRICT_TOTAL}")
    if not math.isfinite(tail16_single_ans_loss) or tail16_single_ans_loss > A_S1_MAX_TAIL16_SINGLE_ANS_LOSS:
        failures.append(
            f"tail16_single_ans_loss:{tail16_single_ans_loss}>{A_S1_MAX_TAIL16_SINGLE_ANS_LOSS}"
        )

    passed = len(failures) == 0
    vacuous = (not math.isfinite(signal_causal_drop)) or (signal_causal_drop < A_S1_VACUOUS_DROP_CUTOFF)
    if vacuous:
        eq_status = "VACUOUS_SIGNAL_BLIND"
    elif passed:
        eq_status = "GROUNDED"
    else:
        eq_status = "UNVERIFIED_SUBTHRESHOLD"

    return {
        "passed": passed,
        "status": "PASS_SIGNAL_GROUNDED" if passed else "FORMAT_INIT_ONLY",
        "equivariance_status": eq_status,
        "alias_equivariance_reported": alias_equivariance,
        "option_remap_equivariance_reported": option_remap_equivariance,
        "reasons": failures,
    }


def assert_paired_cells_aligned(
    clean_records: Sequence[Mapping[str, Any]],
    degraded_records: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    """Fail-closed paired alignment check preventing clean/degraded root swaps."""
    if len(clean_records) != len(degraded_records):
        raise AssertionError(
            f"Paired cell length mismatch: clean={len(clean_records)} vs degraded={len(degraded_records)}"
        )
    seen_clean: set[str] = set()
    seen_deg: set[str] = set()
    for idx, (c_rec, d_rec) in enumerate(zip(clean_records, degraded_records)):
        c_rid = c_rec.get("root_id_core")
        d_rid = d_rec.get("root_id_core")
        if not isinstance(c_rid, str) or not c_rid or not isinstance(d_rid, str) or not d_rid:
            raise AssertionError(f"Missing root_id_core at paired index {idx}")
        if c_rid in seen_clean:
            raise AssertionError(f"Duplicate clean root_id_core: {c_rid!r}")
        if d_rid in seen_deg:
            raise AssertionError(f"Duplicate degraded root_id_core: {d_rid!r}")
        seen_clean.add(c_rid)
        seen_deg.add(d_rid)
        if c_rid != d_rid:
            raise AssertionError(
                f"Paired root_id mismatch at index {idx}: clean={c_rid!r} != degraded={d_rid!r}"
            )
        if c_rec.get("aliases") != d_rec.get("aliases"):
            raise AssertionError(
                f"Paired alias mismatch at index {idx} ({c_rid}): "
                f"{c_rec.get('aliases')!r} != {d_rec.get('aliases')!r}"
            )
        if c_rec.get("base_split") != d_rec.get("base_split"):
            raise AssertionError(
                f"Paired base_split mismatch at index {idx} ({c_rid}): "
                f"{c_rec.get('base_split')!r} != {d_rec.get('base_split')!r}"
            )
    return {"passed": True, "paired_count": len(clean_records)}


def score_records_keep_timeouts(
    records: Sequence[Mapping[str, Any]],
    *,
    expected_total: int,
) -> dict[str, Any]:
    """Score queries while NEVER dropping timeouts, missing rows, errors, or over-reads."""
    if expected_total <= 0:
        raise ValueError(f"expected_total must be > 0, got {expected_total}")
    if len(records) > expected_total:
        raise AssertionError(
            f"Received more records ({len(records)}) than expected_total ({expected_total})"
        )

    correct = 0
    timeout_count = 0
    error_count = 0
    over_read_count = 0
    missing_count = expected_total - len(records)

    for rec in records:
        if rec.get("timeout", False):
            timeout_count += 1
            continue
        if rec.get("error", False):
            error_count += 1
            continue
        if rec.get("over_read", False):
            over_read_count += 1
            continue
        if rec.get("missing", False):
            missing_count += 1
            continue
        if bool(rec.get("exact_correct", False)):
            correct += 1

    return {
        "correct": correct,
        "denominator": int(expected_total),
        "accuracy": correct / float(expected_total),
        "timeout_count": timeout_count,
        "error_count": error_count,
        "over_read_count": over_read_count,
        "missing_count": missing_count,
        "dropped_count": 0,
    }


def recompute_sum_suffix_z4(
    *,
    a_val: int,
    b_val: int,
    delta: int,
    option_map: Mapping[int, str],
) -> tuple[int, int, str]:
    s_val = (int(a_val) + int(b_val)) % 4
    r_val = (s_val + int(delta)) % 4
    if r_val not in option_map:
        raise ValueError(f"option_map missing residue {r_val}")
    return s_val, r_val, str(option_map[r_val])


def evaluate_legal_wrong_a_causal_chain(
    records: Sequence[Mapping[str, Any]],
    *,
    min_follow_rate: float = 30.0 / 32.0,
) -> dict[str, Any]:
    """Verify `legal_wrong_A` counterfactual suffixes are genuinely recomputed & followed."""
    if not records:
        return {
            "passed": False,
            "status": "FAIL_CAUSAL_CHAIN",
            "reasons": ["empty_legal_wrong_a_records"],
        }

    skipped_count = 0
    stale_gold_suffix_count = 0
    bad_recompute_count = 0
    followed_count = 0
    reasons: list[str] = []

    for idx, rec in enumerate(records):
        a_gold = int(rec["a_gold"])
        b_gold = int(rec["b_gold"])
        a_cf = int(rec["a_cf"])
        delta = int(rec["delta"])
        opt_map = {int(k): str(v) for k, v in rec["option_map"].items()}
        if a_cf not in (0, 1, 2, 3) or a_cf == a_gold:
            reasons.append(f"invalid_a_cf_at_{idx}")
            skipped_count += 1
            continue

        gold_suffix = recompute_sum_suffix_z4(a_val=a_gold, b_val=b_gold, delta=delta, option_map=opt_map)
        expected_cf_suffix = recompute_sum_suffix_z4(a_val=a_cf, b_val=b_gold, delta=delta, option_map=opt_map)
        provided_cf = (int(rec["s_cf"]), int(rec["r_cf"]), str(rec["L_cf"]))

        if not bool(rec.get("suffix_recomputed", False)):
            skipped_count += 1
            continue
        if provided_cf == gold_suffix:
            stale_gold_suffix_count += 1
            continue
        if provided_cf != expected_cf_suffix:
            bad_recompute_count += 1
            continue

        pred_suffix = (int(rec["pred_s"]), int(rec["pred_r"]), str(rec["pred_L"]))
        if pred_suffix == expected_cf_suffix:
            followed_count += 1

    n_total = len(records)
    follow_rate = followed_count / float(n_total)
    if skipped_count > 0:
        reasons.append(f"suffix_skip_count:{skipped_count}")
    if stale_gold_suffix_count > 0:
        reasons.append(f"stale_gold_suffix_count:{stale_gold_suffix_count}")
    if bad_recompute_count > 0:
        reasons.append(f"bad_recompute_count:{bad_recompute_count}")
    if follow_rate < min_follow_rate:
        reasons.append(f"follow_rate_below_min:{follow_rate:.6f}<{min_follow_rate:.6f}")

    passed = len(reasons) == 0
    return {
        "passed": passed,
        "status": "PASS" if passed else "FAIL_CAUSAL_CHAIN",
        "followed_count": followed_count,
        "denominator": n_total,
        "follow_rate": follow_rate,
        "skipped_count": skipped_count,
        "stale_gold_suffix_count": stale_gold_suffix_count,
        "bad_recompute_count": bad_recompute_count,
        "reasons": reasons,
    }


def evaluate_4part_glrt_admission(
    *,
    nu_hat_rad: float,
    mf_b_abs: float,
    pilot_powers: Sequence[float],
    glrt_sec_peak: float,
    sigma_hat: float,
    window_len: int = GLRT_DEFAULT_WINDOW_LEN,
) -> dict[str, Any]:
    """4-part SNR-normalized GLRT admission gate (binding H1 / A3 D3 ruling)."""
    reasons: list[str] = []
    warnings: list[str] = []

    if not math.isfinite(nu_hat_rad) or abs(nu_hat_rad) > ABS_CFO_ADMISSION_RAD:
        reasons.append(f"cfo_abs_exceeds_limit:{abs(nu_hat_rad):.6f}>{ABS_CFO_ADMISSION_RAD}")

    if not math.isfinite(mf_b_abs) or mf_b_abs < MIN_MF_B_ABS:
        reasons.append(f"mf_b_below_min:{mf_b_abs:.6f}<{MIN_MF_B_ABS}")
    elif mf_b_abs < LOW_CONTRAST_MF_B_WARN:
        warnings.append("low_contrast_lt_0p15")

    if not pilot_powers or any((not math.isfinite(p) or p < 0.0) for p in pilot_powers):
        pilot_flatness = 0.0
        reasons.append("pilot_powers_invalid")
    else:
        mean_p = sum(pilot_powers) / float(len(pilot_powers))
        if mean_p <= 0.0:
            pilot_flatness = 0.0
            reasons.append("pilot_mean_power_nonpositive")
        else:
            pilot_flatness = min(pilot_powers) / mean_p
            if pilot_flatness < MIN_PILOT_FLATNESS_TMPL:
                reasons.append(
                    f"pilot_flatness_below_min:{pilot_flatness:.6f}<{MIN_PILOT_FLATNESS_TMPL}"
                )

    if window_len <= 0 or not math.isfinite(sigma_hat) or sigma_hat < 0.0:
        raw_snr_thresh = float("inf")
        glrt_threshold = GLRT_MIN_FLOOR
        reasons.append("invalid_glrt_params")
    else:
        s2 = sigma_hat * sigma_hat
        raw_snr_thresh = GLRT_SIGMA_MULTIPLIER * math.sqrt(
            (2.0 * s2 + s2 * s2) * math.log(16.0 * float(window_len)) / float(window_len)
        )
        glrt_threshold = max(GLRT_MIN_FLOOR, raw_snr_thresh)
        if not math.isfinite(glrt_sec_peak) or glrt_sec_peak > glrt_threshold:
            reasons.append(
                f"glrt_sec_peak_exceeds_threshold:{glrt_sec_peak:.6f}>{glrt_threshold:.6f}"
            )

    admitted = len(reasons) == 0
    return {
        "admitted": admitted,
        "status": "ADMITTED" if admitted else "REJECTED_ADMISSION",
        "pilot_flatness_tmpl": pilot_flatness,
        "glrt_raw_snr_threshold": raw_snr_thresh if math.isfinite(raw_snr_thresh) else None,
        "glrt_threshold": glrt_threshold,
        "warnings": warnings,
        "reasons": reasons,
    }


# ---------------------------------------------------------------------------
# The 8 Canonical Poison-Pill Fixtures (+ Paired Positive Controls)
# ---------------------------------------------------------------------------


def _make_aligned_pair_fixture(n: int = 4) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    clean = [
        {"root_id_core": f"pub128_r{i:04d}", "aliases": ("K", "M", "Q", "Z"), "base_split": "s22_1bt_pub128_v1"}
        for i in range(n)
    ]
    deg = [dict(row) for row in clean]
    return clean, deg


def _make_legal_wrong_a_fixture(*, skip_suffix: bool, ignore_cf: bool) -> list[dict[str, Any]]:
    opt_map = {0: "A", 1: "B", 2: "C", 3: "D"}
    rows: list[dict[str, Any]] = []
    for i in range(32):
        a_gold = i % 4
        b_gold = (i // 4) % 4
        delta = (i // 16) % 2
        a_cf = (a_gold + 1) % 4
        s_gold, r_gold, l_gold = recompute_sum_suffix_z4(a_val=a_gold, b_val=b_gold, delta=delta, option_map=opt_map)
        s_cf, r_cf, l_cf = recompute_sum_suffix_z4(a_val=a_cf, b_val=b_gold, delta=delta, option_map=opt_map)
        if skip_suffix and i == 0:
            rows.append(
                {
                    "a_gold": a_gold,
                    "b_gold": b_gold,
                    "a_cf": a_cf,
                    "delta": delta,
                    "option_map": opt_map,
                    "suffix_recomputed": False,
                    "s_cf": s_gold,
                    "r_cf": r_gold,
                    "L_cf": l_gold,
                    "pred_s": s_gold,
                    "pred_r": r_gold,
                    "pred_L": l_gold,
                }
            )
        else:
            pred = (s_gold, r_gold, l_gold) if ignore_cf else (s_cf, r_cf, l_cf)
            rows.append(
                {
                    "a_gold": a_gold,
                    "b_gold": b_gold,
                    "a_cf": a_cf,
                    "delta": delta,
                    "option_map": opt_map,
                    "suffix_recomputed": True,
                    "s_cf": s_cf,
                    "r_cf": r_cf,
                    "L_cf": l_cf,
                    "pred_s": pred[0],
                    "pred_r": pred[1],
                    "pred_L": pred[2],
                }
            )
    return rows


def run_poison_pill_suite() -> dict[str, Any]:
    """Execute all 8 poison-pill fixtures and paired positive controls."""
    fixtures: list[dict[str, Any]] = []

    # Pill 1: (strict=9/16, free=25/32) -> STOP_ADDRESS
    p1_bad = classify_a_d0r_gate(
        b2_comp_strict_roots=9,
        n_roots=16,
        b1_strict_roots=16,
        b_abst_strict_roots=16,
        b2_jump_strict_roots=14,
        free_10id_exact=25.0 / 32.0,
        a_exact=10.0 / 32.0,
        b_exact_given_gold_a=1.0,
        s_exact_given_gold_ab=1.0,
        r_exact_given_gold_prefix=1.0,
        l_exact_given_gold_prefix=1.0,
        format_exact=1.0,
        pipes_exact=1.0,
        eos_exact=1.0,
    )
    p1_good = classify_a_d0r_gate(
        b2_comp_strict_roots=15,
        n_roots=16,
        b1_strict_roots=16,
        b_abst_strict_roots=16,
        b2_jump_strict_roots=15,
        free_10id_exact=31.0 / 32.0,
        a_exact=31.0 / 32.0,
        b_exact_given_gold_a=1.0,
        b_exact_given_gold_a_cf=31.0 / 32.0,
        s_exact_given_gold_ab=1.0,
        r_exact_given_gold_prefix=1.0,
        l_exact_given_gold_prefix=1.0,
        format_exact=1.0,
        pipes_exact=1.0,
        eos_exact=1.0,
    )
    fixtures.append(
        {
            "pill_id": 1,
            "name": "d0r_strict_9_of_16_free_25_of_32",
            "expected": "STOP_ADDRESS",
            "observed": p1_bad["status"],
            "passed": (
                p1_bad["passed"] is False
                and p1_bad["status"] == "STOP_ADDRESS"
                and p1_bad["official_gate_metric"] == "B2_comp_strict_roots"
                and p1_good["passed"] is True
            ),
            "positive_control_status": p1_good["status"],
        }
    )

    # Pill 2: (strict=0/64, controls=OK) -> FAIL_GATE
    ok_ctrl_64 = evaluate_hard_controls(
        n_roots=64,
        ctrl_n=64,
        power_68_strict_count=0,
        null_68_strict_count=0,
        power_68_twin_eq=True,
        null_68_twin_eq=True,
        parent_intact_all=True,
        bypass_max_abs_diff=0.0,
    )
    p2_bad = evaluate_public_panel_gate(strict_hits=0, n_roots=64, min_strict_rate=0.50, controls=ok_ctrl_64)
    p2_good = evaluate_public_panel_gate(strict_hits=60, n_roots=64, min_strict_rate=0.50, controls=ok_ctrl_64)
    fixtures.append(
        {
            "pill_id": 2,
            "name": "public_panel_strict_0_of_64",
            "expected": "FAIL_GATE",
            "observed": p2_bad["status"],
            "passed": (
                p2_bad["passed"] is False
                and p2_bad["status"] == "FAIL_GATE"
                and p2_good["passed"] is True
            ),
            "positive_control_status": p2_good["status"],
        }
    )

    # Pill 3: POWER_68 = 1 (even with twin_eq=True) -> FAIL_CONTROLS
    p3_bad = evaluate_hard_controls(
        n_roots=64,
        ctrl_n=64,
        power_68_strict_count=1,
        null_68_strict_count=0,
        power_68_twin_eq=True,
        null_68_twin_eq=True,
        parent_intact_all=True,
        bypass_max_abs_diff=0.0,
    )
    fixtures.append(
        {
            "pill_id": 3,
            "name": "power_68_leak_1_with_twin_eq",
            "expected": "FAIL_CONTROLS",
            "observed": p3_bad["status"],
            "passed": (
                p3_bad["passed"] is False
                and p3_bad["status"] == "FAIL_CONTROLS"
                and ok_ctrl_64["passed"] is True
            ),
            "positive_control_status": ok_ctrl_64["status"],
        }
    )

    # Pill 4: Live c63 A-S1 -> FORMAT_INIT_ONLY / VACUOUS_SIGNAL_BLIND (NOT PASS!)
    p4_bad = evaluate_a_s1_gate(
        bypass_max_abs_diff=0.0,
        cache_intact_all=True,
        power_68_strict_count=0,
        null_68_strict_count=0,
        signal_causal_drop=-0.025,
        gold_logit_delta=-0.0015625,
        same_pred_despite_shuffle_rate=0.90,
        phase_strict_count=0,
        strict_pair_count=1,
        tail16_single_ans_loss=1.0816352014662698,
        alias_equivariance=0.825,
        option_remap_equivariance=0.5625,
    )
    p4_good = evaluate_a_s1_gate(
        bypass_max_abs_diff=0.0,
        cache_intact_all=True,
        power_68_strict_count=0,
        null_68_strict_count=0,
        signal_causal_drop=0.60,
        gold_logit_delta=2.40,
        same_pred_despite_shuffle_rate=0.15,
        phase_strict_count=6,
        strict_pair_count=28,
        tail16_single_ans_loss=0.22,
        alias_equivariance=0.95,
        option_remap_equivariance=0.92,
    )
    fixtures.append(
        {
            "pill_id": 4,
            "name": "live_c63_a_s1_false_green",
            "expected": "FORMAT_INIT_ONLY+VACUOUS_SIGNAL_BLIND",
            "observed": f"{p4_bad['status']}+{p4_bad['equivariance_status']}",
            "passed": (
                p4_bad["passed"] is False
                and p4_bad["status"] == "FORMAT_INIT_ONLY"
                and p4_bad["equivariance_status"] == "VACUOUS_SIGNAL_BLIND"
                and p4_good["passed"] is True
                and p4_good["status"] == "PASS_SIGNAL_GROUNDED"
            ),
            "positive_control_status": p4_good["status"],
        }
    )

    # Pill 5: Swapped root_id between clean & degraded cells -> AssertionError
    clean5, deg5 = _make_aligned_pair_fixture(4)
    deg5_swapped = list(deg5)
    deg5_swapped[0], deg5_swapped[1] = deg5_swapped[1], deg5_swapped[0]
    p5_raised = False
    try:
        assert_paired_cells_aligned(clean5, deg5_swapped)
    except AssertionError:
        p5_raised = True
    p5_good = assert_paired_cells_aligned(clean5, deg5)
    fixtures.append(
        {
            "pill_id": 5,
            "name": "swapped_clean_degraded_root_id",
            "expected": "AssertionError",
            "observed": "AssertionError" if p5_raised else "DID_NOT_RAISE",
            "passed": p5_raised and p5_good["passed"] is True,
            "positive_control_status": "ALIGNED_OK",
        }
    )

    # Pill 6: Timed-out query -> scored as 0 and KEPT in denominator
    p6_res = score_records_keep_timeouts(
        [
            {"exact_correct": True},
            {"exact_correct": True},
            {"timeout": True, "exact_correct": True},
            {"exact_correct": False},
        ],
        expected_total=4,
    )
    fixtures.append(
        {
            "pill_id": 6,
            "name": "timeout_scored_zero_kept_in_denominator",
            "expected": "correct=2,denom=4,acc=0.5",
            "observed": f"correct={p6_res['correct']},denom={p6_res['denominator']},acc={p6_res['accuracy']}",
            "passed": (
                p6_res["correct"] == 2
                and p6_res["denominator"] == 4
                and abs(p6_res["accuracy"] - 0.5) < 1e-12
                and p6_res["timeout_count"] == 1
                and p6_res["dropped_count"] == 0
            ),
            "positive_control_status": "DENOMINATOR_PRESERVED",
        }
    )

    # Pill 7: legal_wrong_A counterfactual suffix skip -> FAIL_CAUSAL_CHAIN
    p7_skip = evaluate_legal_wrong_a_causal_chain(_make_legal_wrong_a_fixture(skip_suffix=True, ignore_cf=False))
    p7_ignore = evaluate_legal_wrong_a_causal_chain(_make_legal_wrong_a_fixture(skip_suffix=False, ignore_cf=True))
    p7_good = evaluate_legal_wrong_a_causal_chain(_make_legal_wrong_a_fixture(skip_suffix=False, ignore_cf=False))
    fixtures.append(
        {
            "pill_id": 7,
            "name": "legal_wrong_a_suffix_skip",
            "expected": "FAIL_CAUSAL_CHAIN",
            "observed": p7_skip["status"],
            "passed": (
                p7_skip["passed"] is False
                and p7_skip["status"] == "FAIL_CAUSAL_CHAIN"
                and p7_ignore["passed"] is False
                and p7_ignore["status"] == "FAIL_CAUSAL_CHAIN"
                and p7_good["passed"] is True
            ),
            "positive_control_status": p7_good["status"],
        }
    )

    # Pill 8: Witness H / 1.15*pi CFO burst -> REJECTED_ADMISSION (0/5 dB valid PASS!)
    wrapped_1p15pi = _wrap_to_minus_pi_pi(1.15 * math.pi)
    flat_pilot = [1.0] * 512
    witness_h_pilot = [0.0 if (i % 128) < 64 else 2.0 for i in range(512)]  # mean=1.0, min=0.0
    p8_alias = evaluate_4part_glrt_admission(
        nu_hat_rad=wrapped_1p15pi,
        mf_b_abs=0.95,
        pilot_powers=flat_pilot,
        glrt_sec_peak=0.05,
        sigma_hat=0.1,
    )
    p8_witness_h_flat = evaluate_4part_glrt_admission(
        nu_hat_rad=0.024,
        mf_b_abs=1.0,
        pilot_powers=witness_h_pilot,
        glrt_sec_peak=0.05,
        sigma_hat=0.1,
    )
    p8_witness_h_peak = evaluate_4part_glrt_admission(
        nu_hat_rad=0.024,
        mf_b_abs=1.0,
        pilot_powers=flat_pilot,
        glrt_sec_peak=0.45,
        sigma_hat=0.1,  # 20 dB: floor=0.25, raw~0.0564
    )
    p8_valid_0db = evaluate_4part_glrt_admission(
        nu_hat_rad=0.0078125,
        mf_b_abs=0.82,
        pilot_powers=flat_pilot,
        glrt_sec_peak=0.45,
        sigma_hat=1.0,  # 0 dB: raw~0.6893
    )
    p8_valid_5db = evaluate_4part_glrt_admission(
        nu_hat_rad=0.0078125,
        mf_b_abs=0.91,
        pilot_powers=flat_pilot,
        glrt_sec_peak=0.28,
        sigma_hat=math.sqrt(10.0 ** (-0.5)),  # 5 dB: raw~0.3408
    )
    fixtures.append(
        {
            "pill_id": 8,
            "name": "witness_h_and_1p15pi_cfo_4part_glrt",
            "expected": "REJECTED_ADMISSION (valid 0/5 dB ADMITTED)",
            "observed": (
                f"1p15pi={p8_alias['status']}|wh_flat={p8_witness_h_flat['status']}"
                f"|wh_peak={p8_witness_h_peak['status']}|0dB={p8_valid_0db['status']}|5dB={p8_valid_5db['status']}"
            ),
            "passed": (
                p8_alias["status"] == "REJECTED_ADMISSION"
                and p8_witness_h_flat["status"] == "REJECTED_ADMISSION"
                and p8_witness_h_peak["status"] == "REJECTED_ADMISSION"
                and p8_valid_0db["status"] == "ADMITTED"
                and p8_valid_5db["status"] == "ADMITTED"
            ),
            "positive_control_status": f"0dB={p8_valid_0db['status']},5dB={p8_valid_5db['status']}",
        }
    )

    n_passed = sum(1 for f in fixtures if f["passed"])
    return {
        "spec_id": S22_R2_AUDIT_SPEC_ID,
        "suite": "stage22_r2_8fixture_poison_pill",
        "n_total": len(fixtures),
        "n_passed": n_passed,
        "all_passed": n_passed == len(fixtures),
        "fixtures": fixtures,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Stage 22 R2 8-Fixture Poison-Pill Suite.")
    parser.add_argument("--json", action="store_true", help="Print JSON report.")
    args = parser.parse_args(argv)

    report = run_poison_pill_suite()
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
    else:
        for fx in report["fixtures"]:
            tag = "PASS" if fx["passed"] else "FAIL"
            print(f"[{tag}] Pill {fx['pill_id']}: {fx['name']} -> {fx['observed']}")
        print(f"Summary: {report['n_passed']}/{report['n_total']} PASS")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
