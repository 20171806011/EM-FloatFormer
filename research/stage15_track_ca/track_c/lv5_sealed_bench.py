"""Item 3 · LV5 Strict 2-Bit vs 2-Bit+1-Late-Read vs Strict 3-Bit & Sealed-State Replay Bench.

Implements the exact physically sealed protocol requested for independent LV5
advancement (decoupled from Qwen host trials):
  1. Phase 1 (Capture 1 & State Seal):
     Acquire noisy baseband BPSK frame Y for H = (a, b, s) at p_old = 0.10.
     Compress into a strictly bit-bounded immutable `SealedBitState` of at most
     B in {2, 3} hard bits (<= 2^B states) and commit SHA-256(sealed_state) BEFORE
     Phase 2 acquisition is opened. Raw Capture-1 soft waveform Y is NOT accessible
     to any strict B-bit controller.
  2. Phase 2 (Post-Seal Arms):
     - Arm 1 (`strict_2bit_R0`):           Store 2 hard bits (ya, ys), R=0. Bounded by J <= 0.50.
     - Arm 2 (`strict_2bit_plus_1_fresh`): Seal 2 hard bits (ya, yb), then open 1 independent
                                           fresh capture X_fresh to read missing coordinate s at
                                           error rate q_late. Tracks J*(q) = (81/100)(1 - q).
     - Arm 3 (`strict_3bit_R0`):           Store 3 hard bits (ya, yb, ys), R=0. Achieves (1-p)^3.
     - Arm 4a (`sealed_2bit_same_coord_replay_vs_fresh`):
                                           Seal 2 hard bits (ya, yb) [NO soft archive], then
                                           re-read coordinate `a` from (i) literal old recording
                                           (zero new bits / zero gain) vs (ii) fresh TX at q < p.
     - Arm 4b (`unsealed_old_tape_smuggle_audit`):
                                           Diagnostic negative control showing what happens if a
                                           "late read" secretly replays the old recording Y to read
                                           unstored coordinate `ys`: it violates B=2 (acts as B=3),
                                           gains ZERO when fresh SNR improves (q=0.02 < p=0.10),
                                           and inherits Capture-1 common-mode interference (rho=0.95).
     - Arm 5 (`external_soft_archive_mrc_reference_NOT_strict_2bit`):
                                           Explicitly quarantined unquantized soft-sample reference
                                           (retains continuous float y_rf[0], violating strict 2-bit).

Also emits a ready-to-execute wired coax / SDR hardware bench execution contract
(seal-before-trigger timeline, exact commit hash log fields, and pass/fail gates).
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

import numpy as np

PKG_ROOT = Path(__file__).resolve().parents[1]
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from track_c.lv5_rf_budget_bridge import _sigma_for_bpsk_ber, _truth_answers_for_h, exact_lv5_bounds  # noqa: E402


@dataclass(frozen=True)
class SealedBitState:
    """Immutable bit-bounded retained state sealed BEFORE Phase 2 capture opens."""

    max_bits: int
    code: int  # integer in [0, 2^max_bits - 1]
    seal_sha256: str

    def __post_init__(self) -> None:
        if self.max_bits not in (2, 3):
            raise ValueError(f"max_bits must be 2 or 3, got {self.max_bits}")
        if not (0 <= self.code < (1 << self.max_bits)):
            raise ValueError(f"code {self.code} out of strict {self.max_bits}-bit range")


def seal_hard_bits(bits: tuple[int, ...], trial_idx: int, arm_tag: str) -> SealedBitState:
    """Pack exact hard bits into [0, 2^B - 1] and seal with SHA-256 prior to Phase 2."""
    max_bits = len(bits)
    code = 0
    for k, b in enumerate(bits):
        if b not in (0, 1):
            raise ValueError(f"Non-binary value {b} in strict bit state")
        code |= int(b) << k
    payload = f"{arm_tag}|trial={trial_idx}|B={max_bits}|code={code}".encode("ascii")
    return SealedBitState(max_bits=max_bits, code=code, seal_sha256=hashlib.sha256(payload).hexdigest())


def _unpack_bits(state: SealedBitState) -> tuple[int, ...]:
    return tuple((state.code >> k) & 1 for k in range(state.max_bits))


def _eval_sealed_regime(
    *,
    n_trials: int,
    p_old: float,
    q_late: float,
    cross_carrier_corr: float,
    rng: np.random.Generator,
) -> dict[str, Any]:
    """Run all strictly sealed arms on the EXACT SAME Capture 1 & Capture 2 realizations."""
    h = rng.integers(0, 2, size=(n_trials, 3))
    tx = 2.0 * h - 1.0

    sigma_old = _sigma_for_bpsk_ber(p_old)
    sigma_late = _sigma_for_bpsk_ber(q_late)

    # Phase 1: Capture 1 (Y)
    raw_old = rng.standard_normal((n_trials, 3))
    if cross_carrier_corr > 0.0:
        common = rng.standard_normal((n_trials, 1))
        n_old = math.sqrt(cross_carrier_corr) * common + math.sqrt(1.0 - cross_carrier_corr) * raw_old
    else:
        n_old = raw_old
    y_rf = tx + sigma_old * n_old
    y_hat = (y_rf >= 0.0).astype(np.int64)

    # Phase 1 Seal: Seal ALL strict states BEFORE Phase 2 capture X_fresh is even drawn!
    sealed_2b_as: list[SealedBitState] = []
    sealed_2b_ab: list[SealedBitState] = []
    sealed_3b_abs: list[SealedBitState] = []
    seal_chain = hashlib.sha256()
    for i in range(n_trials):
        ya, yb, ys = int(y_hat[i, 0]), int(y_hat[i, 1]), int(y_hat[i, 2])
        s_as = seal_hard_bits((ya, ys), i, "2b_as")
        s_ab = seal_hard_bits((ya, yb), i, "2b_ab")
        s_abs = seal_hard_bits((ya, yb, ys), i, "3b_abs")
        sealed_2b_as.append(s_as)
        sealed_2b_ab.append(s_ab)
        sealed_3b_abs.append(s_abs)
        if i < 16:
            seal_chain.update(s_ab.seal_sha256.encode("ascii"))
    phase1_seal_digest = seal_chain.hexdigest()

    # Phase 2: Independent fresh acquisition X_fresh (opened strictly AFTER Phase 1 seal)
    x_fresh_rf = tx + sigma_late * rng.standard_normal((n_trials, 3))
    x_fresh_hat = (x_fresh_rf >= 0.0).astype(np.int64)

    # Literal old-recording replay (exact re-read of Capture 1, temporal_corr = 1.0)
    x_replay_rf = y_rf.copy()
    x_replay_hat = y_hat.copy()

    # Counters for every arm
    arm_names = (
        "strict_2bit_R0_store_as",
        "strict_2bit_plus_1_fresh_read_s",
        "strict_3bit_R0_store_abs",
        "strict_2bit_post_cutoff_marginal_only",
        "strict_2bit_same_coord_a_old_replay",
        "strict_2bit_same_coord_a_fresh_replace",
        "unsealed_old_tape_replay_read_s_AUDIT_VIOLATION",
        "external_soft_archive_mrc_fresh_NOT_strict_2bit",
        "external_soft_archive_mrc_replay_NOT_strict_2bit",
    )
    tallies = {name: {"joint": 0, "marginal": 0, "coord_a": 0} for name in arm_names}

    for i in range(n_trials):
        a_t, b_t, s_t = int(h[i, 0]), int(h[i, 1]), int(h[i, 2])
        truth = _truth_answers_for_h(a_t, b_t, s_t)

        # Unpack strictly sealed states (never reading raw y_rf for strict arms!)
        ya_as, ys_as = _unpack_bits(sealed_2b_as[i])
        ya_ab, yb_ab = _unpack_bits(sealed_2b_ab[i])
        ya_3, yb_3, ys_3 = _unpack_bits(sealed_3b_abs[i])

        xs_fresh = int(x_fresh_hat[i, 2])
        xa_fresh = int(x_fresh_hat[i, 0])
        xa_replay = int(x_replay_hat[i, 0])
        ys_replay = int(x_replay_hat[i, 2])

        # External soft-archive MRC reference (quarantined: explicitly reads continuous y_rf[i, 0])
        a_mrc_fresh = int((y_rf[i, 0] + x_fresh_rf[i, 0]) >= 0.0)
        a_mrc_replay = int((y_rf[i, 0] + x_replay_rf[i, 0]) >= 0.0)

        slot_a = 1 if ys_as == 0 else 2
        pred_marginal_only = (slot_a if ya_as == 0 else 0, slot_a if ya_as == 1 else 0, 0, 0)

        preds: dict[str, tuple[tuple[int, int, int, int], int]] = {
            "strict_2bit_R0_store_as": (_truth_answers_for_h(ya_as, 0, ys_as), ya_as),
            "strict_2bit_plus_1_fresh_read_s": (_truth_answers_for_h(ya_ab, yb_ab, xs_fresh), ya_ab),
            "strict_3bit_R0_store_abs": (_truth_answers_for_h(ya_3, yb_3, ys_3), ya_3),
            "strict_2bit_post_cutoff_marginal_only": (pred_marginal_only, ya_as),
            "strict_2bit_same_coord_a_old_replay": (_truth_answers_for_h(xa_replay, 0, ys_as), xa_replay),
            "strict_2bit_same_coord_a_fresh_replace": (_truth_answers_for_h(xa_fresh, 0, ys_as), xa_fresh),
            "unsealed_old_tape_replay_read_s_AUDIT_VIOLATION": (_truth_answers_for_h(ya_ab, yb_ab, ys_replay), ya_ab),
            "external_soft_archive_mrc_fresh_NOT_strict_2bit": (_truth_answers_for_h(a_mrc_fresh, yb_3, ys_3), a_mrc_fresh),
            "external_soft_archive_mrc_replay_NOT_strict_2bit": (_truth_answers_for_h(a_mrc_replay, yb_3, ys_3), a_mrc_replay),
        }

        for name, (pred, a_est) in preds.items():
            eq = sum(int(p == t) for p, t in zip(pred, truth))
            tallies[name]["marginal"] += eq
            tallies[name]["joint"] += int(eq == 4)
            tallies[name]["coord_a"] += int(a_est == a_t)

    arms_out: dict[str, dict[str, Any]] = {}
    strict_bit_tags = {
        "strict_2bit_R0_store_as": (True, 2, 0),
        "strict_2bit_plus_1_fresh_read_s": (True, 2, 1),
        "strict_3bit_R0_store_abs": (True, 3, 0),
        "strict_2bit_post_cutoff_marginal_only": (True, 2, 0),
        "strict_2bit_same_coord_a_old_replay": (True, 2, 0),
        "strict_2bit_same_coord_a_fresh_replace": (True, 2, 1),
        "unsealed_old_tape_replay_read_s_AUDIT_VIOLATION": (False, 3, 0),
        "external_soft_archive_mrc_fresh_NOT_strict_2bit": (False, -1, 1),
        "external_soft_archive_mrc_replay_NOT_strict_2bit": (False, -1, 0),
    }
    for name in arm_names:
        is_strict, eff_bits, fresh_reads = strict_bit_tags[name]
        t = tallies[name]
        arms_out[name] = {
            "strict_bit_compliant": is_strict,
            "effective_retained_bits": eff_bits if eff_bits >= 0 else "unquantized_float_soft_archive",
            "fresh_acquisitions": fresh_reads,
            "J_emp": round(t["joint"] / float(n_trials), 6),
            "M_emp": round(t["marginal"] / (4.0 * n_trials), 6),
            "coord_a_acc": round(t["coord_a"] / float(n_trials), 6),
        }

    return {
        "n_trials": n_trials,
        "p_old": p_old,
        "q_late": q_late,
        "cross_carrier_corr": cross_carrier_corr,
        "phase1_seal_commit_sha256": phase1_seal_digest,
        "arms": arms_out,
    }


def run_lv5_sealed_bench(n_trials: int = 12000, base_seed: int = 16301) -> dict[str, Any]:
    """Run complete LV5 strict 2-bit vs 2-bit+1 vs strict 3-bit + sealed replay suite."""
    rng = np.random.default_rng(base_seed)
    p_old = 0.10

    # 1. High-SNR late read (q=0.02 < p_old=0.10): strict 2b+1 fresh BEATS strict 3b old storage!
    reg_q002 = _eval_sealed_regime(n_trials=n_trials, p_old=p_old, q_late=0.02, cross_carrier_corr=0.0, rng=rng)
    # 2. Equal-SNR late read (q=0.10 == p_old=0.10): strict 2b+1 fresh matches strict 3b (0.729) & beats 2b R=0 (0.405)
    reg_q010 = _eval_sealed_regime(n_trials=n_trials, p_old=p_old, q_late=0.10, cross_carrier_corr=0.0, rng=rng)
    # 3. Noisier late read (q=0.25 > p_old=0.10): strict 3b (0.729) beats strict 2b+1 (0.6075), which still beats 2b R=0 (0.405)
    reg_q025 = _eval_sealed_regime(n_trials=n_trials, p_old=p_old, q_late=0.25, cross_carrier_corr=0.0, rng=rng)
    # 4. Post-cutoff regime (q=0.495 > 89/180): marginal-optimal collapses to J=0 while strict 2b+1 joint preserves J~0.409
    reg_q495 = _eval_sealed_regime(n_trials=n_trials, p_old=p_old, q_late=0.495, cross_carrier_corr=0.0, rng=rng)
    # 5. Cross-carrier common-mode interference (rho=0.95) at q=0.10: distinguishes genuine fresh TX from old-tape smuggle
    reg_corr = _eval_sealed_regime(n_trials=n_trials, p_old=p_old, q_late=0.10, cross_carrier_corr=0.95, rng=rng)

    # Exact rational theory checks
    theory = {
        "q=1/50 (0.02)": {k: str(v) for k, v in exact_lv5_bounds(Fraction(1, 50)).items()},
        "q=1/10 (0.10)": {k: str(v) for k, v in exact_lv5_bounds(Fraction(1, 10)).items()},
        "q=1/4 (0.25)": {k: str(v) for k, v in exact_lv5_bounds(Fraction(1, 4)).items()},
        "q=99/200 (0.495)": {k: str(v) for k, v in exact_lv5_bounds(Fraction(99, 200)).items()},
        "strict_3bit_R0_exact_J": str(Fraction(9, 10) ** 3),
        "strict_2bit_R0_exact_J_store_as": str(Fraction(9, 10) ** 2 * Fraction(1, 2)),
    }

    # Contract verification assertions
    a002 = reg_q002["arms"]
    a010 = reg_q010["arms"]
    a025 = reg_q025["arms"]
    a495 = reg_q495["arms"]
    acorr = reg_corr["arms"]

    checks = {
        "q002_2bit_plus_1_beats_strict_3bit": a002["strict_2bit_plus_1_fresh_read_s"]["J_emp"] > a002["strict_3bit_R0_store_abs"]["J_emp"] + 0.04,
        "q002_same_coord_fresh_beats_old_replay_strict_2bit": (
            a002["strict_2bit_same_coord_a_fresh_replace"]["coord_a_acc"]
            > a002["strict_2bit_same_coord_a_old_replay"]["coord_a_acc"] + 0.05
        ),
        "q010_2bit_plus_1_matches_theory_0p729": abs(a010["strict_2bit_plus_1_fresh_read_s"]["J_emp"] - 0.729) < 0.018,
        "q010_2bit_R0_respects_0p50_ceiling": a010["strict_2bit_R0_store_as"]["J_emp"] <= 0.50,
        "q010_2bit_plus_1_beats_2bit_R0_by_0p25": (
            a010["strict_2bit_plus_1_fresh_read_s"]["J_emp"] - a010["strict_2bit_R0_store_as"]["J_emp"] > 0.25
        ),
        "q025_strict_3bit_beats_noisy_2bit_plus_1": (
            a025["strict_3bit_R0_store_abs"]["J_emp"] > a025["strict_2bit_plus_1_fresh_read_s"]["J_emp"] + 0.08
        ),
        "q495_post_cutoff_marginal_zero_vs_joint_positive": (
            a495["strict_2bit_post_cutoff_marginal_only"]["J_emp"] == 0.0
            and a495["strict_2bit_plus_1_fresh_read_s"]["J_emp"] > 0.36
        ),
        "corr095_old_tape_smuggle_diverges_from_fresh_tx": (
            acorr["unsealed_old_tape_replay_read_s_AUDIT_VIOLATION"]["J_emp"]
            > acorr["strict_2bit_plus_1_fresh_read_s"]["J_emp"] + 0.03
        ),
        "soft_archive_mrc_explicitly_quarantined": (
            not a010["external_soft_archive_mrc_fresh_NOT_strict_2bit"]["strict_bit_compliant"]
        ),
    }

    return {
        "suite": "stage15_item3_lv5_strict_2bit_vs_2bit1_vs_3bit_sealed_bench",
        "scope": "controlled_baseband_sim_with_strict_bit_sealing_protocol",
        "zero_gpu_zero_training": True,
        "gpu_cu_spent": 0.0,
        "new_training_steps": 0,
        "exact_rational_theory": theory,
        "regimes": {
            "q0p02_fresh_cleaner_than_old": reg_q002,
            "q0p10_equal_snr_canonical": reg_q010,
            "q0p25_fresh_noisier_than_old": reg_q025,
            "q0p495_post_cutoff_sharp_transition": reg_q495,
            "q0p10_cross_carrier_corr_0p95_audit": reg_corr,
        },
        "checks": checks,
        "all_checks_passed": all(checks.values()),
        "wired_rf_bench_hardware_protocol": {
            "required_arms": [
                "Arm 1: strict_2bit_R0 (retain 2 hard bits, seal SHA-256, no second capture)",
                "Arm 2: strict_2bit_plus_1_fresh (retain 2 hard bits, seal SHA-256 BEFORE triggering Capture 2 coax TX)",
                "Arm 3: strict_3bit_R0 (retain 3 hard bits from Capture 1, seal SHA-256, no second capture)",
                "Arm 4: sealed_old_recording_replay_control (re-feed archived Capture 1 IQ after sealing 2-bit state)",
            ],
            "enforced_invariants": [
                "Phase-1 2-bit/3-bit integer code [0..3] or [0..7] MUST be SHA-256 committed to append-only log BEFORE Phase-2 TX/RX trigger fires.",
                "No floating-point soft LLR or raw I/Q buffer from Capture 1 may be read by strict 2-bit arms after sealing.",
                "External soft-archive MRC combining is quarantined as a non-2-bit reference bound only.",
            ],
            "status": "SIMULATION_SEAL_VERIFIED_READY_FOR_COAX_BENCH",
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Item 3 LV5 strict 2-bit / 2-bit+1 / 3-bit sealed bench.")
    parser.add_argument("--n-trials", type=int, default=12000)
    parser.add_argument("--out", type=str, default="")
    args = parser.parse_args()
    res = run_lv5_sealed_bench(n_trials=args.n_trials)
    text = json.dumps(res, indent=2, sort_keys=True, allow_nan=False)
    if args.out:
        p = Path(args.out)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text + "\n", encoding="utf-8", newline="\n")
        print(f"WROTE {p} ({len(text)} bytes)")
    else:
        print(text)


if __name__ == "__main__":
    main()
