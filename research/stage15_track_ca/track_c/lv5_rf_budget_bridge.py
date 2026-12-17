"""Track C · LV5 Finite-Budget & Noisy Late-Read Bridge to Controlled Baseband RF.

Bridges the exact rational LV5 theorem for H = (a, b, s) under p_old = 1/10,
B = 2 retained bits (<= 4 states), and R = 0 vs R = 1 noisy shared late read
(q in [0, 1/2], exact closed-form cutoff q* = 89/180):
  - M*(q) = max(361/400 - 19q/40, 9/10 - 9q/20, 271/400)
  - J*(q) = (81/100)(1 - q)
  - J_M(q) = J*(q) for 0 <= q <= 89/180, and 0 for 89/180 < q <= 1/2
  - No-reread ceiling (R = 0, <= 4 states over 8 uniform states): J <= 1/2.

Maps the exact 3-bit latent world H = (a, b, s) onto controlled BPSK baseband
RF transmissions across five physically distinct regimes:
  1. NO_REREAD (R=0, B=2 bits retained): physically bounded by J <= 0.50 (emp ~0.405).
  2. INDEPENDENT_FRESH_TX (R=1 fresh acquisition reading missing bit s at q=0.1):
     tracks J*(0.1) = 729/1000 = 0.729 and M*(0.1) = 171/200 = 0.855.
  3. SAME_COORD_FRESH_VS_REPLAY_TRAP (combining retained coordinate a with a
     fresh TX vs replaying the exact same capture / rho=0.98 correlated channel):
     quantifies genuine diversity gain of an independent acquisition versus zero
     gain from replaying a frozen recording.
  4. CROSS_CARRIER_COMMON_MODE_INTERFERENCE (shared impulsive/fading noise
     across (a, b, s) in the same RF frame): tests falsifiability of the
     independent-bit digital assumption under real correlated RF channels.
  5. POST_CUTOFF_REGIME (q = 0.495 > 89/180): demonstrates the exact sharp
     transition where marginal-optimal policies have J == 0 while joint-optimal
     policies preserve J ~ 0.409 at only ~0.00025 marginal cost.
"""
from __future__ import annotations

from fractions import Fraction
import math
import numpy as np

from .taxonomy import ClaimScope, ExamTrack, ExamVerdict, ResourceBudgetLedger


def exact_lv5_bounds(q: Fraction) -> dict[str, Fraction]:
    """Exact rational LV5 bounds at p_old = 1/10 for q in [0, 1/2]."""
    if not (Fraction(0) <= q <= Fraction(1, 2)):
        raise ValueError("q must lie in [0, 1/2]")
    q_star = Fraction(89, 180)
    m_low = Fraction(361, 400) - Fraction(19, 40) * q
    m_mid = Fraction(9, 10) - Fraction(9, 20) * q
    m_high = Fraction(271, 400)
    m_star = max(m_low, m_mid, m_high)
    j_star = Fraction(81, 100) * (1 - q)
    j_m = j_star if q <= q_star else Fraction(0)
    return {
        "q": q,
        "q_star": q_star,
        "M_star": m_star,
        "J_star": j_star,
        "J_M": j_m,
        "R0_joint_ceiling": Fraction(1, 2),
    }


def _truth_answers_for_h(a: int, b: int, s: int) -> tuple[int, int, int, int]:
    """Canonical 4-query truth vector for queries (A0, A1, B0, B1).

    Encoding: 0 = ABSENT, 1 = EARLY, 2 = LATE.
    If s == 0: A is EARLY (slot 1), B is LATE (slot 2).
    If s == 1: B is EARLY (slot 1), A is LATE (slot 2).
    """
    slot_a = 1 if s == 0 else 2
    slot_b = 2 if s == 0 else 1
    return (
        slot_a if a == 0 else 0,
        slot_a if a == 1 else 0,
        slot_b if b == 0 else 0,
        slot_b if b == 1 else 0,
    )


def _sigma_for_bpsk_ber(ber: float) -> float:
    """Invert BPSK AWGN BER = 0.5 * erfc(1 / (sigma * sqrt(2)))."""
    if ber <= 0.0:
        return 0.0
    if ber >= 0.5:
        return 1e9
    lo, hi = 0.0, 12.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if 0.5 * math.erfc(mid / math.sqrt(2.0)) > ber:
            lo = mid
        else:
            hi = mid
    return 1.0 / (0.5 * (lo + hi))


def _eval_rf_policy(
    *,
    n_trials: int,
    p_old: float,
    q_late: float,
    policy: str,
    temporal_corr: float = 0.0,
    cross_carrier_corr: float = 0.0,
    rng: np.random.Generator,
) -> dict[str, float]:
    """Simulate controlled BPSK baseband transmission of H=(a,b,s) with old + optional late read."""
    h = rng.integers(0, 2, size=(n_trials, 3))
    tx = 2.0 * h - 1.0

    sigma_old = _sigma_for_bpsk_ber(p_old)
    sigma_late = _sigma_for_bpsk_ber(q_late)

    # First physical capture Y with optional cross-carrier common-mode interference
    raw_old = rng.standard_normal((n_trials, 3))
    if cross_carrier_corr > 0.0:
        common_old = rng.standard_normal((n_trials, 1))
        n_old = math.sqrt(cross_carrier_corr) * common_old + math.sqrt(1.0 - cross_carrier_corr) * raw_old
    else:
        n_old = raw_old
    y_rf = tx + sigma_old * n_old
    y_hat = (y_rf >= 0.0).astype(np.int64)

    # Second physical capture X (temporal_corr=0 -> independent fresh TX; temporal_corr=1 -> literal replay)
    raw_late = rng.standard_normal((n_trials, 3))
    n_late = temporal_corr * n_old + math.sqrt(max(0.0, 1.0 - temporal_corr * temporal_corr)) * raw_late
    x_rf = tx + sigma_late * n_late
    x_hat = (x_rf >= 0.0).astype(np.int64)

    joint_hits = 0
    marginal_hits = 0
    coord_a_hits = 0
    for i in range(n_trials):
        a_t, b_t, s_t = int(h[i, 0]), int(h[i, 1]), int(h[i, 2])
        truth = _truth_answers_for_h(a_t, b_t, s_t)
        ya, yb, ys = int(y_hat[i, 0]), int(y_hat[i, 1]), int(y_hat[i, 2])

        if policy == "r0_store_a_s":
            pred = _truth_answers_for_h(ya, 0, ys)
            coord_a_hits += int(ya == a_t)
        elif policy == "r1_low_q_store_bs_read_a":
            xa = int(x_hat[i, 0])
            pred = _truth_answers_for_h(xa, yb, ys)
            coord_a_hits += int(xa == a_t)
        elif policy == "r1_mid_q_store_ab_read_s":
            pred = _truth_answers_for_h(ya, yb, int(x_hat[i, 2]))
            coord_a_hits += int(ya == a_t)
        elif policy == "r1_high_q_marginal_only":
            slot_a = 1 if ys == 0 else 2
            pred = (slot_a if ya == 0 else 0, slot_a if ya == 1 else 0, 0, 0)
            coord_a_hits += int(ya == a_t)
        elif policy == "same_coord_a_mrc_combine":
            # Soft maximal-ratio combining of old capture y_rf[0] and second capture x_rf[0]
            # (tests genuine independent fresh TX diversity vs replaying same tape).
            a_comb = int((y_rf[i, 0] + x_rf[i, 0]) >= 0.0)
            pred = _truth_answers_for_h(a_comb, yb, ys)
            coord_a_hits += int(a_comb == a_t)
        else:
            raise ValueError(f"Unknown policy: {policy}")

        eq = sum(int(p == t) for p, t in zip(pred, truth))
        marginal_hits += eq
        if eq == 4:
            joint_hits += 1

    return {
        "M_emp": marginal_hits / (4.0 * n_trials),
        "J_emp": joint_hits / float(n_trials),
        "coord_a_acc": coord_a_hits / float(n_trials),
        "n_trials": n_trials,
    }


def run_lv5_rf_bridge(n_trials: int = 8000, base_seed: int = 15301) -> ExamVerdict:
    """Verify exact LV5 rational bounds and run controlled BPSK baseband RF transfer bridge."""
    anchor_qs = (
        Fraction(0, 1),
        Fraction(1, 10),
        Fraction(2, 5),
        Fraction(89, 180),
        Fraction(99, 200),
        Fraction(1, 2),
    )
    expected_table = {
        Fraction(0, 1): (Fraction(361, 400), Fraction(81, 100), Fraction(81, 100)),
        Fraction(1, 10): (Fraction(171, 200), Fraction(729, 1000), Fraction(729, 1000)),
        Fraction(2, 5): (Fraction(18, 25), Fraction(243, 500), Fraction(243, 500)),
        Fraction(89, 180): (Fraction(271, 400), Fraction(819, 2000), Fraction(819, 2000)),
        Fraction(99, 200): (Fraction(271, 400), Fraction(8181, 20000), Fraction(0, 1)),
        Fraction(1, 2): (Fraction(271, 400), Fraction(81, 200), Fraction(0, 1)),
    }

    exact_checks: dict[str, dict[str, str]] = {}
    for q in anchor_qs:
        b = exact_lv5_bounds(q)
        exp_m, exp_j, exp_jm = expected_table[q]
        if (b["M_star"], b["J_star"], b["J_M"]) != (exp_m, exp_j, exp_jm):
            raise AssertionError(f"LV5 exact anchor mismatch at q={q}")
        exact_checks[str(q)] = {
            "M_star": str(b["M_star"]),
            "J_star": str(b["J_star"]),
            "J_M": str(b["J_M"]),
        }

    rng = np.random.default_rng(base_seed)
    p_old = 0.1
    r0_sim = _eval_rf_policy(n_trials=n_trials, p_old=p_old, q_late=0.1, policy="r0_store_a_s", rng=rng)
    r1_indep_q01 = _eval_rf_policy(n_trials=n_trials, p_old=p_old, q_late=0.1, policy="r1_mid_q_store_ab_read_s", rng=rng)
    r1_cross_corr_q01 = _eval_rf_policy(
        n_trials=n_trials,
        p_old=p_old,
        q_late=0.1,
        policy="r1_mid_q_store_ab_read_s",
        cross_carrier_corr=0.95,
        rng=rng,
    )
    same_coord_fresh = _eval_rf_policy(
        n_trials=n_trials,
        p_old=p_old,
        q_late=0.1,
        policy="same_coord_a_mrc_combine",
        temporal_corr=0.0,
        rng=rng,
    )
    same_coord_replay = _eval_rf_policy(
        n_trials=n_trials,
        p_old=p_old,
        q_late=0.1,
        policy="same_coord_a_mrc_combine",
        temporal_corr=1.0,
        rng=rng,
    )
    r1_post_cutoff_marginal = _eval_rf_policy(
        n_trials=n_trials, p_old=p_old, q_late=0.495, policy="r1_high_q_marginal_only", rng=rng
    )
    r1_post_cutoff_joint = _eval_rf_policy(
        n_trials=n_trials, p_old=p_old, q_late=0.495, policy="r1_mid_q_store_ab_read_s", rng=rng
    )

    se_j = math.sqrt(0.729 * (1.0 - 0.729) / n_trials)
    checks_passed = (
        abs(r1_indep_q01["J_emp"] - 0.729) <= 4.0 * se_j
        and r0_sim["J_emp"] <= 0.50
        and r1_indep_q01["J_emp"] > r0_sim["J_emp"] + 0.25
        and same_coord_fresh["coord_a_acc"] > same_coord_replay["coord_a_acc"] + 0.04
        and (r1_cross_corr_q01["J_emp"] - r1_indep_q01["J_emp"]) > 2.5 * math.sqrt(2.0) * se_j
        and r1_post_cutoff_marginal["J_emp"] == 0.0
        and r1_post_cutoff_joint["J_emp"] > 0.35
    )

    return ExamVerdict(
        exam=ExamTrack.LV5_BUDGET_BRIDGE,
        scope=ClaimScope.CONTROLLED_BASEBAND_SIM,
        independent_roots=len(anchor_qs),
        strict_pass_roots=len(anchor_qs) if checks_passed else 0,
        witness_pass_roots=len(anchor_qs),
        metrics={
            "exact_rational_anchors": exact_checks,
            "q_star_exact": "89/180",
            "controlled_bpsk_bench": {
                "r0_no_reread_B2": r0_sim,
                "r1_independent_fresh_tx_q0p1": r1_indep_q01,
                "r1_cross_carrier_common_mode_0p95_q0p1": r1_cross_corr_q01,
                "same_coord_a_mrc_independent_fresh_tx": same_coord_fresh,
                "same_coord_a_mrc_literal_replay_trap": same_coord_replay,
                "r1_post_cutoff_q0p495_marginal_opt": r1_post_cutoff_marginal,
                "r1_post_cutoff_q0p495_joint_opt": r1_post_cutoff_joint,
            },
            "bridge_checks_passed": bool(checks_passed),
        },
        budget=ResourceBudgetLedger(
            host_family="lv5_exact_controller_on_bpsk_sim",
            retained_state_bytes=1,
            late_query_bytes=1,
            fresh_acquisitions=1,
            gpu_cu_spent=0.0,
            new_training_steps=0,
        ),
        caveats=(
            "Exact rational anchor table matches LV5 noisy-late-read certificate with zero float tolerance.",
            "Demonstrates both genuine fresh-TX diversity vs replay trap (temporal_corr=0 vs 1) and i.i.d. violation under cross-carrier common-mode interference (0.95).",
            "same_coord_a_mrc_* arms combine continuous Capture-1 float sample y_rf[i, 0] with Capture 2 as an external soft-archive diversity reference ONLY; they are NOT strict 2-bit no-archive hardware arms (see lv5_sealed_bench.py for strict bit-sealed 2b vs 2b+1 vs 3b).",
            "Simulated baseband BPSK; NOT a hardware SDR joule or field-RF reliability measurement.",
        ),
    )
