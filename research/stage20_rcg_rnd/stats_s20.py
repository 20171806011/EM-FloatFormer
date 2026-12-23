"""Stage 20 Integer-Arithmetic 30-Slot Bonferroni Gate Engine (`alpha_slot = 1/600`).

Implements Section 5 of `EMFF-S20-21-A63-v1` using exact Python `int`, `math.comb`, and
`fractions.Fraction` for ALL significance decisions (ZERO floating-point rounding in gate logic!):
- 12 Absolute one-sided exact binomial slots: `{A, B} x {B1, AB, B2} x {upper, lower}` at `n=64, p0=4/5`:
    * `x >= 61 -> PASS` (`600 * sum_{j=61..64} C(64,j) 4^j <= 5^64`)
    * `41 <= x <= 60 -> INCONCLUSIVE`
    * `0 <= x <= 40 -> FAIL` (`600 * sum_{j=0..40} C(64,j) 4^j <= 5^64`)
  Also reports exact rational p-values, descriptive 95% Clopper-Pearson CIs, simultaneous `1/600`-per-tail
  `BetaInv` bounds, and exact power at `p=0.90` (`0.1062911825286087`) and `p=0.95` (`0.6014092648516122`).
- 9 Paired exact two-sided McNemar slots: `{A:A0, B:B0_ref, B:A} x {B1, AB, B2}` joined strictly by
  `root_id` key (64 unique identical keys), reporting `[n00, n01, n10, n11]`, exact integer `p2 <= 1/600`
  AND `|w - l| >= 8` (exact minority `0..19` threshold table verified).
- 2 One-sided `DIR-64` slots: `{A, B} x DIR` (`64 - Yinv >= 60`, `f = Y2 + Yrev >= 48`, `Y2 - Yrev >= 16`,
  exact integer conditional binomial `600 * sum_{i=Y2..f} C(f,i) <= 2^f`, exact `f=48..64` threshold table).
- 7 Permanent `RESERVED_1..7` slots (`p = 1/1 = 1.0`, never reallocated).
- Full-arm PASS iff all 3 absolute PASS + `CF >= 61/64` + `DIR` PASS + `ENG` 8/8 (all 5 sub-metrics)
  + all hard controls & audits PASS.
"""
from __future__ import annotations

from fractions import Fraction
import math
from typing import Any, Mapping, Sequence

from . import (
    S20_ALPHA_SLOT,
    S20_ALPHA_SLOT_FRAC,
    S20_BLIND_N_ROOTS,
    S20_ENG_N_ROOTS,
    S20_MIN_MCNEMAR_ADVANTAGE,
    S20_SPEC_ID,
    S20_TARGET_P0,
    S20_TARGET_P0_FRAC,
    S20_TOTAL_BONFERRONI_SLOTS,
)

PANELS_S20: tuple[str, ...] = ("B1", "AB", "B2")
ALPHA_DEN: int = 600  # alpha_slot = 1 / 600


# ---------------------------------------------------------------------------
# Exact Integer / Rational Tail & Power Functions
# ---------------------------------------------------------------------------

def exact_binom_upper_fraction(k: int, n: int, p0: Fraction = S20_TARGET_P0_FRAC) -> Fraction:
    """Exact rational `Pr[Bin(n, p0) >= k]`."""
    if k <= 0:
        return Fraction(1, 1)
    if k > n:
        return Fraction(0, 1)
    a, b = p0.numerator, p0.denominator
    q_num = b - a
    num = sum(math.comb(n, j) * (a**j) * (q_num ** (n - j)) for j in range(k, n + 1))
    return Fraction(num, b**n)


def exact_binom_lower_fraction(k: int, n: int, p0: Fraction = S20_TARGET_P0_FRAC) -> Fraction:
    """Exact rational `Pr[Bin(n, p0) <= k]`."""
    if k < 0:
        return Fraction(0, 1)
    if k >= n:
        return Fraction(1, 1)
    a, b = p0.numerator, p0.denominator
    q_num = b - a
    num = sum(math.comb(n, j) * (a**j) * (q_num ** (n - j)) for j in range(0, k + 1))
    return Fraction(num, b**n)


def is_binom_upper_sig_int(x: int, n: int = S20_BLIND_N_ROOTS) -> bool:
    """Exact integer decision for `H_+: p <= 4/5` at `alpha = 1/600` (denominator `5^n`)."""
    if x <= 0:
        return False
    if x > n:
        return True
    num = sum(math.comb(n, j) * (4**j) for j in range(x, n + 1))
    return (ALPHA_DEN * num) <= (5**n)


def is_binom_lower_sig_int(x: int, n: int = S20_BLIND_N_ROOTS) -> bool:
    """Exact integer decision for `H_-: p >= 4/5` at `alpha = 1/600` (denominator `5^n`)."""
    if x < 0:
        return True
    if x >= n:
        return False
    num = sum(math.comb(n, j) * (4**j) for j in range(0, x + 1))
    return (ALPHA_DEN * num) <= (5**n)


def exact_binomial_power(n: int = 64, k_thresh: int = 61, p_true: Fraction = Fraction(9, 10)) -> float:
    """Exact `Pr[Bin(n, p_true) >= k_thresh]` evaluated in exact rationals before final float conversion."""
    return float(exact_binom_upper_fraction(int(k_thresh), int(n), p_true))


def _binom_upper_float(k: int, n: int, p: float) -> float:
    if k <= 0:
        return 1.0
    if k > n:
        return 0.0
    q = 1.0 - p
    return sum(math.comb(n, j) * (p**j) * (q ** (n - j)) for j in range(k, n + 1))


def _binom_lower_float(k: int, n: int, p: float) -> float:
    if k < 0:
        return 0.0
    if k >= n:
        return 1.0
    q = 1.0 - p
    return sum(math.comb(n, j) * (p**j) * (q ** (n - j)) for j in range(0, k + 1))


def exact_clopper_pearson_bounds(x: int, n: int, *, alpha_per_tail: float) -> tuple[float, float]:
    """Exact two-sided BetaInv confidence bounds at `alpha_per_tail` on each tail.

    Uses the exact Beta-Binomial identity:
      `BetaInv(alpha; x, n - x + 1)` solves `Pr[Bin(n, p) >= x] = alpha` (0.0 when x == 0),
      `BetaInv(1 - alpha; x + 1, n - x)` solves `Pr[Bin(n, p) <= x] = alpha` (1.0 when x == n).
    """
    if n <= 0:
        return (0.0, 1.0)
    if x <= 0:
        lo = 0.0
    else:
        a, b = 0.0, 1.0
        for _ in range(100):
            m = 0.5 * (a + b)
            if _binom_upper_float(x, n, m) < alpha_per_tail:
                a = m
            else:
                b = m
        lo = 0.5 * (a + b)

    if x >= n:
        hi = 1.0
    else:
        a, b = 0.0, 1.0
        for _ in range(100):
            m = 0.5 * (a + b)
            if _binom_lower_float(x, n, m) < alpha_per_tail:
                b = m
            else:
                a = m
        hi = 0.5 * (a + b)
    return (lo, hi)


def clopper_pearson_ci95(x: int, n: int) -> tuple[float, float]:
    return exact_clopper_pearson_bounds(x, n, alpha_per_tail=0.025)


def simultaneous_bonferroni_ci(x: int, n: int) -> tuple[float, float]:
    """Section 5 simultaneous bounds at `alpha = 1/600` per tail."""
    return exact_clopper_pearson_bounds(x, n, alpha_per_tail=S20_ALPHA_SLOT)


# ---------------------------------------------------------------------------
# Exact Boundary Tables (Section 5 Certificates)
# ---------------------------------------------------------------------------

def mcnemar_min_majority_table(n: int = S20_BLIND_N_ROOTS) -> list[int]:
    """Compute exact minimum majority wins for minority `m = 0..19` under `p2 <= 1/600` and `maj - m >= 8`."""
    out: list[int] = []
    for minor in range(20):
        found: int | None = None
        for major in range(minor + S20_MIN_MCNEMAR_ADVANTAGE, n - minor + 1):
            d = major + minor
            tail_num = sum(math.comb(d, i) for i in range(0, minor + 1))
            p2_num = min(1 << d, 2 * tail_num)
            if ALPHA_DEN * p2_num <= (1 << d):
                found = major
                break
        if found is None:
            raise RuntimeError(f"No McNemar majority solution for minor={minor}, n={n}")
        out.append(found)
    return out


def dir_min_y2_table() -> dict[int, int]:
    """Compute exact minimum `Y2` for `f = 48..64` under `Y2 - (f - Y2) >= 16` and `P(Bin(f, 0.5) >= Y2) <= 1/600`."""
    table: dict[int, int] = {}
    for f in range(48, 65):
        found: int | None = None
        for y2 in range(0, f + 1):
            yrev = f - y2
            if (y2 - yrev) < 16:
                continue
            num = sum(math.comb(f, i) for i in range(y2, f + 1))
            if ALPHA_DEN * num <= (1 << f):
                found = y2
                break
        if found is None:
            raise RuntimeError(f"No DIR threshold for f={f}")
        table[f] = found
    return table


# ---------------------------------------------------------------------------
# Slot Evaluators: Absolute (12), Paired McNemar (9), DIR (2), Reserved (7)
# ---------------------------------------------------------------------------

def evaluate_absolute_s20(
    endpoint: str,
    root_passes_by_id: Mapping[str, bool] | None,
    *,
    hard_controls_ok: bool = True,
    audits_ok: bool = True,
    expected_n: int = S20_BLIND_N_ROOTS,
    not_run_status: str = "NOT_RUN",
) -> dict[str, Any]:
    """Evaluate one absolute panel endpoint under exact integer `n=64, p0=4/5, alpha=1/600`."""
    if root_passes_by_id is None:
        return {
            "endpoint": endpoint,
            "status": not_run_status,
            "verdict": not_run_status,
            "n_roots": 0,
            "x_pass": None,
            "strict_rate": None,
            "p_upper": 1.0,
            "p_lower": 1.0,
            "p_upper_fraction": "1/1",
            "p_lower_fraction": "1/1",
            "alpha_slot": S20_ALPHA_SLOT,
            "alpha_slot_fraction": "1/600",
            "ci_95_descriptive": None,
            "ci_simultaneous_1_600": None,
            "power_at_p090": exact_binomial_power(expected_n, 61, Fraction(9, 10)),
            "power_at_p095": exact_binomial_power(expected_n, 61, Fraction(19, 20)),
            "hard_controls_ok": bool(hard_controls_ok),
            "audits_ok": bool(audits_ok),
        }

    n = len(root_passes_by_id)
    if n != int(expected_n):
        raise ValueError(f"Absolute endpoint {endpoint} requires n={expected_n}, got {n}")
    x = sum(1 for v in root_passes_by_id.values() if bool(v))
    p_up_f = exact_binom_upper_fraction(x, n, S20_TARGET_P0_FRAC)
    p_lo_f = exact_binom_lower_fraction(x, n, S20_TARGET_P0_FRAC)
    up_sig = is_binom_upper_sig_int(x, n)
    lo_sig = is_binom_lower_sig_int(x, n)

    # Exact consistency assert between integer helper and Fraction comparison
    assert up_sig == (p_up_f <= S20_ALPHA_SLOT_FRAC)
    assert lo_sig == (p_lo_f <= S20_ALPHA_SLOT_FRAC)

    if not (hard_controls_ok and audits_ok):
        verdict = "INVALID/NO_CLAIM"
    elif up_sig:
        verdict = "PASS"
    elif lo_sig:
        verdict = "FAIL"
    else:
        verdict = "INCONCLUSIVE"

    pass_k = next((j for j in range(n + 1) if is_binom_upper_sig_int(j, n)), n + 1)
    fail_k = max((j for j in range(n + 1) if is_binom_lower_sig_int(j, n)), default=-1)
    ci95 = clopper_pearson_ci95(x, n)
    ci_sim = simultaneous_bonferroni_ci(x, n)

    return {
        "endpoint": endpoint,
        "status": "EVALUATED",
        "verdict": verdict,
        "n_roots": n,
        "x_pass": x,
        "strict_rate": x / float(n),
        "p0": S20_TARGET_P0,
        "p0_fraction": "4/5",
        "alpha_slot": S20_ALPHA_SLOT,
        "alpha_slot_fraction": "1/600",
        "threshold_pass_k": pass_k,
        "threshold_fail_k": fail_k,
        "p_upper": float(p_up_f),
        "p_lower": float(p_lo_f),
        "p_upper_fraction": f"{p_up_f.numerator}/{p_up_f.denominator}",
        "p_lower_fraction": f"{p_lo_f.numerator}/{p_lo_f.denominator}",
        "upper_sig": up_sig,
        "lower_sig": lo_sig,
        "ci_95_descriptive": [ci95[0], ci95[1]],
        "ci_simultaneous_1_600": [ci_sim[0], ci_sim[1]],
        "power_at_p090": exact_binomial_power(n, pass_k, Fraction(9, 10)),
        "power_at_p095": exact_binomial_power(n, pass_k, Fraction(19, 20)),
        "hard_controls_ok": bool(hard_controls_ok),
        "audits_ok": bool(audits_ok),
    }


def exact_mcnemar_s20(
    contrast: str,
    left_name: str,
    right_name: str,
    left_passes_by_id: Mapping[str, bool] | None,
    right_passes_by_id: Mapping[str, bool] | None,
    *,
    left_valid: bool = True,
    right_valid: bool = True,
    expected_n: int = S20_BLIND_N_ROOTS,
    not_run_status: str = "NOT_RUN",
) -> dict[str, Any]:
    """Section 5 paired exact two-sided McNemar test joined strictly by `root_id` key.

    Reports `[n00, n01, n10, n11]` where `w = n10` (left only) and `l = n01` (right only).
    Significant iff exact integer `600 * p2_num <= 2^d` AND `|w - l| >= 8`.
    """
    if left_passes_by_id is None or right_passes_by_id is None:
        return {
            "contrast": contrast,
            "left_arm": left_name,
            "right_arm": right_name,
            "status": not_run_status,
            "n_roots": 0,
            "contingency_00_01_10_11": None,
            "w_left_only": None,
            "l_right_only": None,
            "net_left_minus_right": None,
            "net_rate_diff": None,
            "p_two_sided": 1.0,
            "p_two_sided_fraction": "1/1",
            "alpha_slot": S20_ALPHA_SLOT,
            "alpha_slot_fraction": "1/600",
            "min_advantage_roots": S20_MIN_MCNEMAR_ADVANTAGE,
            "bonferroni_significant_and_material": False,
            "superior_arm": None,
            "valid_comparison": False,
        }

    left_keys = set(left_passes_by_id.keys())
    right_keys = set(right_passes_by_id.keys())
    if len(left_keys) != int(expected_n) or len(right_keys) != int(expected_n) or left_keys != right_keys:
        raise ValueError(
            f"McNemar join key mismatch for {contrast}: "
            f"left={len(left_keys)}, right={len(right_keys)}, expected={expected_n}, "
            f"sym_diff={len(left_keys ^ right_keys)}"
        )

    n00 = n01 = n10 = n11 = 0
    for rk in sorted(left_keys):
        lv = bool(left_passes_by_id[rk])
        rv = bool(right_passes_by_id[rk])
        if (not lv) and (not rv):
            n00 += 1
        elif (not lv) and rv:
            n01 += 1
        elif lv and (not rv):
            n10 += 1
        else:
            n11 += 1

    w = n10  # left-only wins
    l = n01  # right-only wins
    d = w + l
    if d == 0:
        p2_f = Fraction(1, 1)
        p_sig_int = False
    else:
        m = min(w, l)
        tail_num = sum(math.comb(d, i) for i in range(0, m + 1))
        p2_num = min(1 << d, 2 * tail_num)
        p2_f = Fraction(p2_num, 1 << d)
        p_sig_int = (ALPHA_DEN * p2_num) <= (1 << d)
        assert p_sig_int == (p2_f <= S20_ALPHA_SLOT_FRAC)

    net = w - l
    both_valid = bool(left_valid and right_valid)
    sig = bool(both_valid and p_sig_int and abs(net) >= S20_MIN_MCNEMAR_ADVANTAGE)
    superior = (left_name if net > 0 else right_name) if sig else None

    return {
        "contrast": contrast,
        "left_arm": left_name,
        "right_arm": right_name,
        "status": "EVALUATED",
        "n_roots": int(expected_n),
        "contingency_00_01_10_11": [n00, n01, n10, n11],
        "w_left_only": w,
        "l_right_only": l,
        "discordant": d,
        "net_left_minus_right": net,
        "net_rate_diff": net / float(expected_n),
        "p_two_sided": float(p2_f),
        "p_two_sided_fraction": f"{p2_f.numerator}/{p2_f.denominator}",
        "alpha_slot": S20_ALPHA_SLOT,
        "alpha_slot_fraction": "1/600",
        "min_advantage_roots": S20_MIN_MCNEMAR_ADVANTAGE,
        "p_sig_integer": p_sig_int,
        "material_diff_ge_8": abs(net) >= S20_MIN_MCNEMAR_ADVANTAGE,
        "valid_comparison": both_valid,
        "bonferroni_significant_and_material": sig,
        "superior_arm": superior,
    }


def evaluate_dir64_s20(
    arm_name: str,
    twin_outcomes: Sequence[dict[str, Any]] | None,
    *,
    hard_controls_ok: bool = True,
    audits_ok: bool = True,
    expected_n: int = S20_BLIND_N_ROOTS,
    not_run_status: str = "NOT_RUN",
) -> dict[str, Any]:
    """Section 5 exact integer one-sided `DIR-64` gate."""
    if twin_outcomes is None:
        return {
            "arm": arm_name,
            "status": not_run_status,
            "verdict": not_run_status,
            "n_roots": 0,
            "Y2": None,
            "Yrev": None,
            "Ysame": None,
            "Yinv": None,
            "p_one_sided_direction": 1.0,
            "p_one_sided_fraction": "1/1",
            "alpha_slot": S20_ALPHA_SLOT,
            "alpha_slot_fraction": "1/600",
        }

    n = len(twin_outcomes)
    if n != int(expected_n):
        raise ValueError(f"DIR-64 for {arm_name} requires n={expected_n}, got {n}")
    y2 = yrev = ysame = yinv = 0
    for item in twin_outcomes:
        if not (bool(item["pos_legal"]) and bool(item["neg_legal"])):
            yinv += 1
        elif bool(item["pos_correct"]) and bool(item["neg_correct"]):
            y2 += 1
        elif (not bool(item["pos_correct"])) and (not bool(item["neg_correct"])):
            yrev += 1
        else:
            ysame += 1

    assert y2 + yrev + ysame + yinv == n
    both_legal = n - yinv
    f = y2 + yrev
    net_dir = y2 - yrev
    if f == 0:
        p_f = Fraction(1, 1)
        binom_sig = False
    else:
        num = sum(math.comb(f, i) for i in range(y2, f + 1))
        p_f = Fraction(num, 1 << f)
        binom_sig = (ALPHA_DEN * num) <= (1 << f)
        assert binom_sig == (p_f <= S20_ALPHA_SLOT_FRAC)

    criteria = {
        "both_legal_ge_60": both_legal >= 60,
        "legal_flips_ge_48": f >= 48,
        "net_direction_ge_16": net_dir >= 16,
        "cond_binom_int_le_1_600": binom_sig,
        "hard_controls_ok": bool(hard_controls_ok),
        "audits_ok": bool(audits_ok),
    }
    if not (hard_controls_ok and audits_ok):
        verdict = "INVALID/NO_CLAIM"
    elif all(criteria.values()):
        verdict = "PASS"
    else:
        verdict = "FAIL"

    return {
        "arm": arm_name,
        "status": "EVALUATED",
        "verdict": verdict,
        "n_roots": n,
        "Y2": y2,
        "Yrev": yrev,
        "Ysame": ysame,
        "Yinv": yinv,
        "both_legal": both_legal,
        "legal_flips_f": f,
        "net_direction": net_dir,
        "p_one_sided_direction": float(p_f),
        "p_one_sided_fraction": f"{p_f.numerator}/{p_f.denominator}",
        "alpha_slot": S20_ALPHA_SLOT,
        "alpha_slot_fraction": "1/600",
        "criteria": criteria,
    }


def _eng8_all_5_passed(eng_data: Mapping[str, Any] | None) -> bool:
    if not eng_data:
        return False
    req = ("core16", "perm_equal", "perm_correct", "recalc4", "joint20_plus_perm")
    return all(int(eng_data.get(k, -1)) == S20_ENG_N_ROOTS for k in req) and bool(eng_data.get("cache_intact_all", False))


def evaluate_s20_30slot_report(
    *,
    arm_a: dict[str, Any] | None = None,
    arm_a0: dict[str, Any] | None = None,
    arm_b: dict[str, Any] | None = None,
    arm_b0_ref: dict[str, Any] | None = None,
    expected_n: int = S20_BLIND_N_ROOTS,
) -> dict[str, Any]:
    """Assemble the complete locked 30-slot (`12 + 9 + 2 + 7`) Bonferroni confirmatory report (Section 5).

    Each arm dict (when evaluated) provides:
      - `root_passes`: `{"B1": {rid: bool}, "AB": {rid: bool}, "B2": {rid: bool}}`
      - `cf64_pass_count`: int (out of `expected_n`, veto gate `>= 61/64`)
      - `dir_64_outcomes`: list of 64 twin outcome dicts
      - `eng_8`: dict with `core16, perm_equal, perm_correct, recalc4, joint20_plus_perm, cache_intact_all`
      - `hard_controls_ok`: bool
      - `audits_ok`: bool
    """
    a_h_ok = bool(arm_a.get("hard_controls_ok", False)) if arm_a is not None else False
    a_au_ok = bool(arm_a.get("audits_ok", False)) if arm_a is not None else False
    b_h_ok = bool(arm_b.get("hard_controls_ok", False)) if arm_b is not None else False
    b_au_ok = bool(arm_b.get("audits_ok", False)) if arm_b is not None else False
    a0_valid = bool(arm_a0.get("hard_controls_ok", False) and arm_a0.get("audits_ok", False)) if arm_a0 is not None else False
    b0_valid = bool(arm_b0_ref.get("hard_controls_ok", False) and arm_b0_ref.get("audits_ok", False)) if arm_b0_ref is not None else False

    # 1. 12 Absolute slots: {A, B} x {B1, AB, B2} x {upper, lower}
    abs_panels: dict[str, dict[str, Any]] = {}
    abs_12_slots: list[dict[str, Any]] = []
    for arm_lbl, arm_obj, h_ok, au_ok in (("A", arm_a, a_h_ok, a_au_ok), ("B", arm_b, b_h_ok, b_au_ok)):
        for p_name in PANELS_S20:
            ep = f"{arm_lbl}_{p_name}"
            rp = (arm_obj or {}).get("root_passes", {}).get(p_name) if arm_obj is not None else None
            ev = evaluate_absolute_s20(
                ep, rp, hard_controls_ok=h_ok, audits_ok=au_ok, expected_n=expected_n
            )
            abs_panels[ep] = ev
            abs_12_slots.append(
                {
                    "slot_id": f"{ep}_upper",
                    "slot_type": "absolute_upper",
                    "endpoint": ep,
                    "status": ev["status"],
                    "verdict": ev["verdict"],
                    "p_value": ev["p_upper"],
                    "p_fraction": ev["p_upper_fraction"],
                    "alpha_slot_fraction": "1/600",
                }
            )
            abs_12_slots.append(
                {
                    "slot_id": f"{ep}_lower",
                    "slot_type": "absolute_lower",
                    "endpoint": ep,
                    "status": ev["status"],
                    "verdict": ev["verdict"],
                    "p_value": ev["p_lower"],
                    "p_fraction": ev["p_lower_fraction"],
                    "alpha_slot_fraction": "1/600",
                }
            )

    # 2. 9 Paired McNemar slots: {A:A0, B:B0_ref, B:A} x {B1, AB, B2}
    paired_9_slots: list[dict[str, Any]] = []
    paired_by_id: dict[str, dict[str, Any]] = {}
    for p_name in PANELS_S20:
        rp_a = (arm_a or {}).get("root_passes", {}).get(p_name) if arm_a is not None else None
        rp_a0 = (arm_a0 or {}).get("root_passes", {}).get(p_name) if arm_a0 is not None else None
        rp_b = (arm_b or {}).get("root_passes", {}).get(p_name) if arm_b is not None else None
        rp_b0 = (arm_b0_ref or {}).get("root_passes", {}).get(p_name) if arm_b0_ref is not None else None

        contrasts = [
            (f"A_vs_A0_{p_name}", "A", "A0", rp_a, rp_a0, a_h_ok and a_au_ok, a0_valid),
            (f"B_vs_B0_ref_{p_name}", "B", "B0_ref", rp_b, rp_b0, b_h_ok and b_au_ok, b0_valid),
            (f"B_vs_A_{p_name}", "B", "A", rp_b, rp_a, b_h_ok and b_au_ok, a_h_ok and a_au_ok),
        ]
        for cid, ln, rn, lrp, rrp, lv, rv in contrasts:
            res = exact_mcnemar_s20(
                cid, ln, rn, lrp, rrp, left_valid=lv, right_valid=rv, expected_n=expected_n
            )
            paired_by_id[cid] = res
            paired_9_slots.append({"slot_id": cid, "slot_type": "paired_mcnemar", **res})

    # 3. 2 One-sided DIR-64 slots: {A, B} x DIR
    dir_a = evaluate_dir64_s20(
        "A_DIR_64",
        (arm_a or {}).get("dir_64_outcomes") if arm_a is not None else None,
        hard_controls_ok=a_h_ok,
        audits_ok=a_au_ok,
        expected_n=expected_n,
    )
    dir_b = evaluate_dir64_s20(
        "B_DIR_64",
        (arm_b or {}).get("dir_64_outcomes") if arm_b is not None else None,
        hard_controls_ok=b_h_ok,
        audits_ok=b_au_ok,
        expected_n=expected_n,
    )
    dir_2_slots = [
        {"slot_id": "A_DIR_64", "slot_type": "direction_one_sided", **dir_a},
        {"slot_id": "B_DIR_64", "slot_type": "direction_one_sided", **dir_b},
    ]

    # 4. 7 Permanent RESERVED_1..7 slots (p = 1.0 forever)
    reserved_7_slots = [
        {
            "slot_id": f"RESERVED_{i}",
            "slot_type": "reserved",
            "status": "RESERVED",
            "p_value": 1.0,
            "p_fraction": "1/1",
            "alpha_slot_fraction": "1/600",
        }
        for i in range(1, 8)
    ]

    all_30_slots = abs_12_slots + paired_9_slots + dir_2_slots + reserved_7_slots
    assert len(all_30_slots) == S20_TOTAL_BONFERRONI_SLOTS

    # Full-arm PASS gate (Section 5 line 205)
    def _arm_decision(
        arm_lbl: str,
        arm_obj: dict[str, Any] | None,
        dir_res: dict[str, Any],
        h_ok: bool,
        au_ok: bool,
    ) -> dict[str, Any]:
        if arm_obj is None:
            return {
                "status": "NOT_RUN",
                "full_arm_pass": False,
                "verdict": "NOT_RUN",
            }
        abs_all_pass = all(abs_panels[f"{arm_lbl}_{p}"]["verdict"] == "PASS" for p in PANELS_S20)
        cf_k = int(arm_obj.get("cf64_pass_count", 0))
        cf_thresh = 61 if expected_n == 64 else max(1, expected_n)
        cf_ok = cf_k >= cf_thresh
        dir_ok = dir_res.get("verdict") == "PASS"
        eng_ok = _eng8_all_5_passed(arm_obj.get("eng_8"))
        valid = bool(h_ok and au_ok)
        full_pass = bool(valid and abs_all_pass and cf_ok and dir_ok and eng_ok)
        verdict = "PASS" if full_pass else ("INVALID/NO_CLAIM" if not valid else "NO_PASS")
        return {
            "status": "EVALUATED",
            "verdict": verdict,
            "full_arm_pass": full_pass,
            "all_3_absolute_pass": abs_all_pass,
            "cf64_pass_count": cf_k,
            "cf64_threshold": cf_thresh,
            "cf64_veto_pass": cf_ok,
            "dir_64_pass": dir_ok,
            "eng_8_pass": eng_ok,
            "hard_controls_ok": h_ok,
            "audits_ok": au_ok,
        }

    return {
        "spec_id": S20_SPEC_ID,
        "total_bonferroni_slots": S20_TOTAL_BONFERRONI_SLOTS,
        "slot_breakdown": {"absolute": 12, "paired_mcnemar": 9, "direction": 2, "reserved": 7},
        "alpha_slot": S20_ALPHA_SLOT,
        "alpha_slot_fraction": "1/600",
        "p0": S20_TARGET_P0,
        "p0_fraction": "4/5",
        "min_mcnemar_advantage": S20_MIN_MCNEMAR_ADVANTAGE,
        "exact_power_n64_k61": {
            "p_0_90": exact_binomial_power(64, 61, Fraction(9, 10)),
            "p_0_95": exact_binomial_power(64, 61, Fraction(19, 20)),
        },
        "absolute_panels": abs_panels,
        "paired_mcnemar_by_id": paired_by_id,
        "direction_by_arm": {"A": dir_a, "B": dir_b},
        "slots_30": all_30_slots,
        "arm_decisions": {
            "A": _arm_decision("A", arm_a, dir_a, a_h_ok, a_au_ok),
            "B": _arm_decision("B", arm_b, dir_b, b_h_ok, b_au_ok),
        },
    }


__all__ = [
    "ALPHA_DEN",
    "PANELS_S20",
    "clopper_pearson_ci95",
    "dir_min_y2_table",
    "evaluate_absolute_s20",
    "evaluate_dir64_s20",
    "evaluate_s20_30slot_report",
    "exact_binom_lower_fraction",
    "exact_binom_upper_fraction",
    "exact_binomial_power",
    "exact_clopper_pearson_bounds",
    "exact_mcnemar_s20",
    "is_binom_lower_sig_int",
    "is_binom_upper_sig_int",
    "mcnemar_min_majority_table",
    "simultaneous_bonferroni_ci",
]
