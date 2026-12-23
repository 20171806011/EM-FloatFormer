"""Paper B v2 (PB-v2) Real-RF Replay Engine fixing all Stage 21-O audit defects.

Fixes implemented strictly inside research/stage21_realrf_v2/ (leaving immutable
research/stage21_realrf_archive/ completely untouched):
  (a) loop_matched_preseal=True: removes lv5_identifiability_and_frechet.py:1014's
      3-loop (+4.7712 dB) EARLY_PILOT pre-seal averaging confound vs 1-loop LATE_PILOT,
      and explicitly tags legacy L996 RAM y_new=-y_new negation as audit-only.
  (b) Pluto L2 real-axis zero-crossing ablation: runs literal sec. 8.2, real-DC-only
      (isolating sqrt(P) - Re(dc0) < 0 sign flips), and phase-pure
      (dc=False, hdr=False, ucfo=True) with and without unit_barker timing, verifying
      ZERO_PHASE == 0.500000, uniq == 1, cov == 1.000 and RAND_PHASE 95% CI covers 0.5.
  (c) Full 102/102 Pluto 20-column batch serialization + 1,024 WOR draws
      (exact order:replay:j public streams) + paired 102-cluster Wilcoxon signed-rank
      tests and exact (c + 1) / (n_draws + 1) MC permutation tail p-values.
  (d) 2x2 estimator x binning matrix:
        {r, r_mag, r_phi, b4_r_phi, Moose, Fitz, Kay, soft_LLR, dd_evm}
      x {fixed SEC83_R_BIN_EDGES, adaptive 8-quantile Jeffreys Beta(1/2, 1/2)},
      reporting tie-aware AUROC, 10-bin equal-width ECE, adaptive 8-quantile ECE,
      Brier score, and max bin occupancy fraction.
  (e) Nested 5-fold batch-CV Pareto VoI(r) with pre-registered w_ser=0.5 plus the
      full w_ser in [0, 1] curve; automatic downgrade to SER_TAIL_ONLY if FER does
      not beat RANDOM_WOR_1024 at p < 0.05 (paired cluster Wilcoxon + MC tail).
  (f) Explicit provenance flags (ZERO_FABRICATED_JOULES=True,
      FRESH_SHIELDED_OTA_8_4_8_PENDING=True) and honest upfront disclosure of
      r == r_mag (dd_unit CP0 collapse), Pluto dd_evm Brier tradeoff (-20.71%),
      Pluto WILSON_REPLAY FER tradeoff (+3.02 pp), r_phi bin-0 ECE trap, L1014,
      L996, and r27 world_H / weak-signal MODEL_UNKNOWN records.

Auto-detects EMFF_DATA_CACHE (or local repo data_cache/) when present and provides
a deterministic synthetic/replay audit mode so unit tests run cleanly everywhere.
"""
from __future__ import annotations

import math
import os
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np
from numpy.lib.stride_tricks import sliding_window_view
from scipy.stats import wilcoxon

# Ensure sibling read-only archive package is importable in every invocation mode
_RESEARCH_DIR = Path(__file__).resolve().parent.parent
if str(_RESEARCH_DIR) not in sys.path:
    sys.path.insert(0, str(_RESEARCH_DIR))

from stage21_realrf_archive import archive_intake as _intake  # noqa: E402
from stage21_realrf_archive import lv5_identifiability_and_frechet as _lv5  # noqa: E402
from stage21_realrf_archive import o_reproduction_and_corrected as _o_arch  # noqa: E402

from . import (  # noqa: E402
    EVAL_MODE,
    FRESH_BENCH_STATUS,
    FRESH_SHIELDED_OTA_8_4_8_PENDING,
    LEGACY_SPEC_ID,
    PROVENANCE,
    SPEC_ID,
    STAGE21_GATE_STATUS,
    ZERO_FABRICATED_JOULES,
)

# Re-exported locked archive parameters (read-only)
PLUTO_SPS: int = _intake.PLUTO_SPS
PLUTO_N_SYM: int = _intake.PLUTO_N_SYM
PLUTO_PERIOD: int = _intake.PLUTO_PERIOD
PLUTO_RX_LEN: int = _intake.PLUTO_RX_LEN
PLUTO_HDR26: np.ndarray = _intake.PLUTO_HDR26
PLUTO_BATCH_SIZE: int = _o_arch.PLUTO_BATCH_SIZE
PLUTO_FIT_COLS: tuple[int, int] = _o_arch.PLUTO_FIT_COLS
PLUTO_CALIB_COLS: tuple[int, int] = _o_arch.PLUTO_CALIB_COLS
PLUTO_TEST_COLS: tuple[int, int] = _o_arch.PLUTO_TEST_COLS
PLUTO_STRESS_SPECS = _o_arch.PLUTO_STRESS_SPECS
SEC83_R_BIN_EDGES: tuple[float, ...] = _o_arch.SEC83_R_BIN_EDGES

ESTIMATOR_NAMES: tuple[str, ...] = (
    "r",
    "r_mag",
    "r_phi",
    "b4_r_phi",
    "Moose",
    "Fitz",
    "Kay",
    "soft_LLR",
    "dd_evm",
)

VOI_W_SER_PREREG: float = 0.5
VOI_W_SER_GRID: tuple[float, ...] = tuple(round(0.1 * i, 1) for i in range(11))

_PLUTO_HDR0: np.ndarray = PLUTO_HDR26 - np.mean(PLUTO_HDR26)
_PLUTO_HDR0_CONJ: np.ndarray = _PLUTO_HDR0.conj()
_PLUTO_HDR0_NORM: float = math.sqrt(float(np.sum(_PLUTO_HDR0.real ** 2 + _PLUTO_HDR0.imag ** 2)))
_PLUTO_RRC_KERNEL: np.ndarray = _o_arch.build_rrc_noise_filter()


# ---------------------------------------------------------------------------
# Honest Upfront Disclosures (Exact Archived Stage 21-O Numbers)
# ---------------------------------------------------------------------------

def build_honest_disclosures() -> dict[str, Any]:
    """Explicit upfront disclosure block documenting all Stage 21-O limitations."""
    return {
        "ZERO_FABRICATED_JOULES": ZERO_FABRICATED_JOULES,
        "FRESH_SHIELDED_OTA_8_4_8_PENDING": FRESH_SHIELDED_OTA_8_4_8_PENDING,
        "PROVENANCE": PROVENANCE,
        "EVAL_MODE": EVAL_MODE,
        "STAGE21_GATE_STATUS": STAGE21_GATE_STATUS,
        "legacy_spec_id": LEGACY_SPEC_ID,
        "cp0_dd_unit_collapse": {
            "mechanism": (
                "Hard-slicing single-antenna QPSK (dd_unit) projects onto CP^0: "
                "Phi_c == 0 identically, global CFO is a unitary Bargmann isometry, "
                "centered diff-CFO yields real Dirichlet kernels (Phi_c in {0, pi}), "
                "and residual noise r_phi carries O(1/L) energy share (0.003%-0.13%)."
            ),
            "cttc_r_minus_r_mag_ser05": 0.0,
            "cttc_discordant_pairs_ser05": "0/1033595",
            "cttc_discordant_pairs_fer": "+3/1126163",
            "cttc_r_ece_eq_r_mag_ece": 0.017781205412856996,
            "cttc_r_brier_eq_r_mag_brier": 0.015908678151473055,
            "pluto_stress_r_minus_r_mag_ser05": -3.1025100340e-6,
            "pluto_stress_discordant_pairs_ser05": "-3/966959",
            "verdict": "SINGLE_ANT_QPSK_R_EQUALS_R_MAG_PHASE_NEEDS_UNSLICED_3BLK_WITNESS",
        },
        "pluto_dd_evm_brier_tradeoff": {
            "r_brier_ser05": 0.08713489154780546,
            "dd_evm_brier_ser05": 0.06909306118692911,
            "dd_evm_brier_reduction_pct": -20.705630106021365,
            "r_brier_relative_increase_vs_dd_evm_pct": 26.11236207807937,
            "honest_note": "dd_evm achieves 20.71% lower Brier score than r on Pluto stress.",
        },
        "pluto_wilson_replay_fer_tradeoff": {
            "wilson_replay_ser": 0.16681372549019607,
            "random_wor_1024_ser_mean": 0.18183756031709558,
            "ser_delta_pp": -1.5023834826899506,
            "wilson_replay_fer": 0.7578431372549019,
            "random_wor_1024_fer_mean": 0.7276175704656862,
            "fer_delta_pp": 3.0225566789215666,
            "honest_note": (
                "Legacy fixed-q80 WILSON_REPLAY improves Pluto SER by -1.50 pp but "
                "worsens FER by +3.02 pp vs RANDOM_WOR_1024; PB-v2 gates FER claims "
                "via nested 5-fold CV Pareto VoI with automatic SER_TAIL_ONLY downgrade."
            ),
        },
        "cttc_r_phi_ece_bin0_trap": {
            "f433_snr0_ece_fixed_sec83": 0.8272838011538577,
            "pooled_r_phi_ece_fixed_sec83": 0.23861272874519754,
            "pooled_b4_r_phi_ece_fixed_sec83": 0.024604940096158136,
            "root_cause": (
                "SEC83_R_BIN_EDGES[0]=[0, 0.05) traps ~99% of CTTC packets "
                "(|Phi_c| <= 0.011 rad) in bin 0; b4_r_phi rescales phase variance 16x. "
                "Adaptive 8-quantile bins remove the prevalence-shift bin-0 trap."
            ),
        },
        "stage21_o_defects_fixed_in_pb_v2": {
            "l1014_3loop_preseal_confound": {
                "legacy_early_loops": 3,
                "legacy_late_loops": 1,
                "legacy_snr_advantage_db": 10.0 * math.log10(3.0),
                "legacy_f433_snr0_gap_pp": 4.478236607142856,
                "pb_v2_fix": "loop_matched_preseal=True (exact 1-loop vs 1-loop parity)",
            },
            "l996_ram_flip_audit_only": {
                "legacy_operation": "y_new = -y_new in host RAM",
                "pb_v2_status": "RAM_FLIP_AUDIT_ONLY_NOT_HARDWARE_TX_RESET",
                "hardware_fix": "LV5-ANG-v1 Block B real TX waveform 180 deg / +90 deg flip",
            },
            "pluto_batch_truncation_fixed": "10/102 sampled -> 102/102 full batch ledger + 1024 WOR draws",
            "pluto_l2_zero_crossing_fixed": (
                "Removed complex/real DC subtraction (sqrt(P)-Re(dc0)<0 sign flip) and "
                "amplitude-sensitive header gate; unit_barker eliminates envelope timing leakage."
            ),
        },
        "r27_archive_disclosure": {
            "real_usrp_2v3_world_H_d50": {
                "status": "IDENTIFIED",
                "d_true": 0.5,
                "d_hat": 0.6386186632792258,
                "B_third_moment": -0.0025944456018518513,
            },
            "real_usrp_weak_signal_matched_snr": {
                "status": "MODEL_UNKNOWN",
                "rejected": True,
                "rejection_reason": "NON_POSITIVE_OR_NEAR_DEGENERATE_COVARIANCE",
                "c13": -0.004898500000000012,
                "B_third_moment": 0.0018029124999999974,
                "agreement_3way": 0.2765,
            },
        },
    }


# ---------------------------------------------------------------------------
# Auto-Detection of Real-RF Archive Cache (Zero Hardcoded Host Paths)
# ---------------------------------------------------------------------------

def detect_real_rf_archive(
    data_cache: Path | str | None = None,
    stage9a_dir: Path | str | None = None,
    repo_root: Path | str | None = None,
) -> dict[str, Any]:
    """Auto-detect EMFF_DATA_CACHE or repo-local real-RF .mat/.dat archives (read-only)."""
    cache_candidates: list[Path] = []
    if data_cache is not None:
        cache_candidates.append(Path(data_cache))
    env_cache = os.environ.get("EMFF_DATA_CACHE", "").strip()
    if env_cache:
        cache_candidates.append(Path(env_cache))
    if repo_root is not None:
        cache_candidates.append(Path(repo_root) / "data_cache")
    repo_guess = _RESEARCH_DIR.parent
    cache_candidates.append(repo_guess / "data_cache")

    found_cache: Path | None = None
    for cand in cache_candidates:
        try:
            r = cand.expanduser().resolve()
        except OSError:
            continue
        if (r / "pluto" / "QPSKlink.mat").is_file() and (
            r / "cttc" / "work" / "sources" / "source_QPSK.dat"
        ).is_file():
            found_cache = r
            break

    found_s9a: Path | None = None
    try:
        found_s9a = _intake.resolve_stage9a_dir(stage9a_dir, repo_root or repo_guess)
    except _intake.BlockedIntakeError:
        found_s9a = None

    available = found_cache is not None and found_s9a is not None
    return {
        "real_archive_available": available,
        "data_cache_found": found_cache is not None,
        "stage9a_manifests_found": found_s9a is not None,
        "resolved_data_cache": found_cache,
        "resolved_stage9a_dir": found_s9a,
        "env_emff_data_cache_set": bool(env_cache),
    }


# ---------------------------------------------------------------------------
# Textbook DSP Estimators (Moose 1994, Fitz 1994, Kay 1989, Soft-LLR)
# ---------------------------------------------------------------------------

def moose_cfo_rad_per_sym(z: np.ndarray) -> float:
    """Moose (1994) split-half autocorrelation CFO estimator (rad/sym) on de-modulated symbols."""
    arr = np.asarray(z, dtype=np.complex128).ravel()
    n2 = len(arr) // 2
    if n2 < 1:
        return 0.0
    corr = np.vdot(arr[:n2], arr[n2 : 2 * n2])
    if abs(corr) <= 1e-15:
        return 0.0
    return float(math.atan2(corr.imag, corr.real) / float(n2))


def fitz_cfo_rad_per_sym(z: np.ndarray, max_lag: int = 8) -> float:
    """Fitz (1994) Eq. (11) multi-lag phase CFO estimator (rad/sym) on de-modulated symbols."""
    arr = np.asarray(z, dtype=np.complex128).ravel()
    n = len(arr)
    m_max = min(int(max_lag), n // 2)
    if m_max < 1:
        return 0.0
    angle_sum = 0.0
    for m in range(1, m_max + 1):
        r_m = np.vdot(arr[:-m], arr[m:])
        if abs(r_m) <= 1e-15:
            continue
        angle_sum += math.atan2(r_m.imag, r_m.real)
    denom = 0.5 * m_max * (m_max + 1)
    return float(angle_sum / denom)


def kay_cfo_rad_per_sym(z: np.ndarray) -> float:
    """Kay (1989) optimal parabolic-weighted phase-difference CFO estimator (rad/sym)."""
    arr = np.asarray(z, dtype=np.complex128).ravel()
    n = len(arr)
    if n < 2:
        return 0.0
    idx = np.arange(1, n, dtype=np.float64)
    weights = (6.0 * idx * (n - idx)) / (float(n) * float(n * n - 1))
    dphi = np.angle(arr[1:] * np.conj(arr[:-1]))
    return float(np.sum(weights * dphi))


def qpsk_soft_llr_ser_risk(eq_pay: np.ndarray, dd_evm: float) -> float:
    """Mean packet QPSK soft-LLR symbol error probability proxy in [0, 1]."""
    arr = np.asarray(eq_pay, dtype=np.complex128).ravel()
    if len(arr) == 0:
        return 1.0
    # s in {(+/-1 +/- j)/sqrt(2)}, per-dim noise var = 0.5 * dd_evm
    sigma2_dim = max(0.5 * float(dd_evm), 1e-6)
    llr_scale = math.sqrt(2.0) / sigma2_dim
    l_re = np.clip(np.abs(arr.real) * llr_scale, 0.0, 40.0)
    l_im = np.clip(np.abs(arr.imag) * llr_scale, 0.0, 40.0)
    p_err_re = 1.0 / (1.0 + np.exp(l_re))
    p_err_im = 1.0 / (1.0 + np.exp(l_im))
    p_sym_err = 1.0 - (1.0 - p_err_re) * (1.0 - p_err_im)
    return float(np.clip(np.mean(p_sym_err), 0.0, 1.0))


def compute_packet_estimators(
    res: dict[str, Any],
    *,
    payload_len: int = 100,
) -> dict[str, float]:
    """Extract all 9 PB-v2 risk estimators from a single packet receiver result dict."""
    if res.get("erased", False) or res.get("eq_payload") is None or res.get("s_hat") is None:
        return {
            "r": 2.0,
            "r_mag": 1.0,
            "r_phi": 2.0,
            "b4_r_phi": 2.0,
            "Moose": math.pi,
            "Fitz": math.pi,
            "Kay": math.pi,
            "soft_LLR": 1.0,
            "dd_evm": 2.0,
        }
    y_tilde = np.asarray(res["y_tilde"], dtype=np.complex128)
    eq_pay = np.asarray(res["eq_payload"], dtype=np.complex128)
    s_hat = np.asarray(res["s_hat"], dtype=np.complex128)
    l_pay = len(eq_pay)
    l_hdr = len(y_tilde) - l_pay
    y_pay = y_tilde[l_hdr:]
    s_pay = s_hat[l_hdr:]
    dd_unit = _o_arch.unit_project(y_pay) * np.conj(s_pay)
    dd_evm = float(res["dd_evm"])
    # Standardize r_phi convention (D6): |1 - W_p| = 2 sin(|Phi|/2) in [0, 2]
    r_phi_chord = float(res["r_phi"])
    return {
        "r": float(res["r"]),
        "r_mag": float(res["r_mag"]),
        "r_phi": r_phi_chord,
        "b4_r_phi": float(res["b4_r_phi"]),
        "Moose": float(abs(moose_cfo_rad_per_sym(dd_unit))),
        "Fitz": float(abs(fitz_cfo_rad_per_sym(dd_unit, max_lag=min(8, max(1, l_pay // 4))))),
        "Kay": float(abs(kay_cfo_rad_per_sym(dd_unit))),
        "soft_LLR": qpsk_soft_llr_ser_risk(eq_pay, dd_evm),
        "dd_evm": dd_evm,
    }


# ---------------------------------------------------------------------------
# Adaptive 8-Quantile ECE & 2x2 Estimator x Binning Matrix
# ---------------------------------------------------------------------------

def fit_adaptive_quantile_calibrator(
    scores_fit: np.ndarray,
    y_fit: np.ndarray,
    *,
    n_bins: int = 8,
) -> dict[str, Any]:
    """Fit adaptive equal-frequency quantile Beta(1/2, 1/2) calibrator strictly on fit split."""
    s = np.asarray(scores_fit, dtype=np.float64).ravel()
    y = np.asarray(y_fit, dtype=np.int64).ravel()
    qs = np.linspace(0.0, 1.0, n_bins + 1)
    raw_edges = np.quantile(s, qs, method="linear")
    interior_unique = sorted({float(v) for v in raw_edges[1:-1]})
    interior = np.array(interior_unique, dtype=np.float64)
    actual_bins = len(interior_unique) + 1
    edges = [float(raw_edges[0]), *interior_unique, float(raw_edges[-1])]
    bidx = np.searchsorted(interior, s, side="right")

    probs: list[float] = []
    counts: list[int] = []
    positives: list[int] = []
    for b in range(actual_bins):
        mask = bidx == b
        cnt = int(np.sum(mask))
        pos = int(np.sum(y[mask] == 1))
        probs.append(float((pos + 0.5) / (cnt + 1.0)))
        counts.append(cnt)
        positives.append(pos)

    return {
        "binning": "adaptive_8quantile",
        "requested_bins": int(n_bins),
        "n_bins": int(actual_bins),
        "edges": edges,
        "interior_thresholds": interior.tolist(),
        "bin_posterior_means": probs,
        "bin_fit_counts": counts,
        "bin_fit_positives": positives,
    }


def apply_calibrator_with_bins(calibrator: dict[str, Any], scores: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Return (calibrated_probs, bin_indices) from either fixed SEC83 or adaptive calibrator."""
    s = np.asarray(scores, dtype=np.float64).ravel()
    interior = np.array(calibrator["interior_thresholds"], dtype=np.float64)
    if calibrator.get("bounded_r_bins", False):
        bidx = np.searchsorted(interior, np.clip(s, 0.0, 2.0), side="right")
    else:
        bidx = np.searchsorted(interior, s, side="right")
    table = np.array(calibrator["bin_posterior_means"], dtype=np.float64)
    return table[bidx], bidx


def compute_adaptive_quantile_ece(
    probs: np.ndarray,
    y_true: np.ndarray,
    *,
    n_bins: int = 8,
) -> float:
    """Adaptive equal-frequency quantile Expected Calibration Error on [0, 1]."""
    p = np.asarray(probs, dtype=np.float64).ravel()
    y = np.asarray(y_true, dtype=np.float64).ravel()
    n = len(y)
    if n == 0:
        return 0.0
    if float(np.min(p)) == float(np.max(p)):
        return float(abs(float(np.mean(p)) - float(np.mean(y))))
    order = np.argsort(p, kind="mergesort")
    chunks = np.array_split(order, min(n_bins, n))
    ece = 0.0
    for ch in chunks:
        if len(ch) == 0:
            continue
        ece += (len(ch) / float(n)) * abs(float(np.mean(p[ch])) - float(np.mean(y[ch])))
    return float(ece)


def evaluate_2x2_estimator_binning_matrix(
    fit_records: list[dict[str, Any]],
    test_records: list[dict[str, Any]],
    *,
    y_key: str = "y05_p1",
    fer_key: str = "fer_p1",
) -> dict[str, Any]:
    """Evaluate all 9 estimators x {fixed_sec83_bins, adaptive_8quantile} calibrators."""
    y_fit = np.array([r[y_key] for r in fit_records], dtype=np.int64)
    y_te = np.array([r[y_key] for r in test_records], dtype=np.int64)
    fer_te = np.array([r[fer_key] for r in test_records], dtype=np.int64)
    n_te = len(test_records)

    matrix: dict[str, dict[str, Any]] = {}
    for est in ESTIMATOR_NAMES:
        s_fit = np.array([float(r[est]) for r in fit_records], dtype=np.float64)
        s_te = np.array([float(r[est]) for r in test_records], dtype=np.float64)
        auroc_y05 = _o_arch.compute_auroc_tie_aware(y_te, s_te)
        auroc_fer = _o_arch.compute_auroc_tie_aware(fer_te, s_te)

        # Binning regime 1: Fixed SEC83_R_BIN_EDGES
        cal_fixed = _o_arch.fit_beta_half_calibrator(s_fit, y_fit, bounded_r_bins=True)
        p_fixed, b_fixed = apply_calibrator_with_bins(cal_fixed, s_te)
        occ_fixed = np.bincount(b_fixed, minlength=cal_fixed["n_bins"]) / float(max(n_te, 1))

        # Binning regime 2: Adaptive 8-quantile Jeffreys Beta(1/2, 1/2)
        cal_adapt = fit_adaptive_quantile_calibrator(s_fit, y_fit, n_bins=8)
        p_adapt, b_adapt = apply_calibrator_with_bins(cal_adapt, s_te)
        occ_adapt = np.bincount(b_adapt, minlength=cal_adapt["n_bins"]) / float(max(n_te, 1))

        matrix[est] = {
            "auroc_ser_ge_0p05": auroc_y05,
            "auroc_fer": auroc_fer,
            "fixed_sec83_bins": {
                "n_bins": int(cal_fixed["n_bins"]),
                "ece_10bin_eqwidth": _o_arch.compute_ece_10bin(p_fixed, y_te),
                "ece_8quantile_adaptive": compute_adaptive_quantile_ece(p_fixed, y_te, n_bins=8),
                "brier": _o_arch.compute_brier(p_fixed, y_te),
                "max_test_bin_occupancy": float(np.max(occ_fixed)),
            },
            "adaptive_8quantile_bins": {
                "n_bins": int(cal_adapt["n_bins"]),
                "ece_10bin_eqwidth": _o_arch.compute_ece_10bin(p_adapt, y_te),
                "ece_8quantile_adaptive": compute_adaptive_quantile_ece(p_adapt, y_te, n_bins=8),
                "brier": _o_arch.compute_brier(p_adapt, y_te),
                "max_test_bin_occupancy": float(np.max(occ_adapt)),
            },
        }
    return {
        "estimators": list(ESTIMATOR_NAMES),
        "binning_regimes": ["fixed_sec83_bins", "adaptive_8quantile_bins"],
        "r_phi_convention": "2*sin(|Phi|/2) in [0, 2] (Arbiter D6)",
        "n_fit": len(fit_records),
        "n_test": n_te,
        "cells": matrix,
    }


# ---------------------------------------------------------------------------
# Defect (a) Fix: Loop-Matched Pre-Seal Early/Late Replay (L1014 & L996)
# ---------------------------------------------------------------------------

def _unit_decode_1loop(
    rx: np.ndarray,
    tx_pre: np.ndarray,
    cfo_prior: float,
) -> tuple[np.ndarray, float]:
    y_u = _o_arch.unit_project(rx)
    om, pmr = _o_arch.sec82_cfo_estimate_with_pmr(y_u, unit_modulus_z4=True)
    use_om = om if (pmr >= 12.0 and abs(om) <= 0.03) else float(cfo_prior)
    y_derot = y_u * np.exp(-1j * use_om * np.arange(len(y_u), dtype=np.float64))
    p_len = len(tx_pre)
    h_hat = np.vdot(tx_pre, y_derot[:p_len])
    phi_hat = math.atan2(h_hat.imag, h_hat.real) if abs(h_hat) > 1e-15 else 0.0
    return y_derot, phi_hat


def run_loop_matched_early_late_replay(
    packets: list[dict[str, Any]],
    *,
    reset_prob_d: float,
    loop_matched_preseal: bool = True,
    preseal_loop_idx: int = 1,
    tx_flip_mode: str = "ram_negate_audit_only",
    rng: np.random.Generator | None = None,
) -> dict[str, Any]:
    """Run Early/Late reversal with loop_matched_preseal=True fixing Stage 21-O L1014.

    Stage 21-O defect (lv5_identifiability_and_frechet.py:1014):
      EARLY_PILOT averaged 3 loops (+4.7712 dB SNR advantage) before sealing,
      whereas LATE_PILOT used 1 loop (aligned_old[1], L1018).
    When loop_matched_preseal=True (default), BOTH EARLY_PILOT pre-seal and
    LATE_PILOT use the exact same single loop index `preseal_loop_idx` (1-loop parity).
    """
    if tx_flip_mode not in ("ram_negate_audit_only", "pre_generated_tx_rotated"):
        raise ValueError(f"Unsupported tx_flip_mode: {tx_flip_mode}")
    if rng is None:
        rng = _intake.derive_public_rng("pb_v2_replay", "EARLY_LATE", int(round(reset_prob_d * 100)), "order")

    e_early: list[float] = []
    e_late: list[float] = []
    total_sealed_bits = 0
    n_flips_applied = 0

    for pkt in packets:
        tx_p = np.asarray(pkt["tx_pkt"], dtype=np.complex128)
        rxs = [np.asarray(r, dtype=np.complex128) for r in pkt["rxs"]]
        cfo_p = float(pkt.get("cfo_prior", 0.0))
        if preseal_loop_idx >= len(rxs):
            raise ValueError(f"preseal_loop_idx={preseal_loop_idx} out of range for {len(rxs)} loops")
        half = len(tx_p) // 2
        p_len = int(pkt.get("preamble_len", 16))
        tx_old, tx_new = tx_p[:half], tx_p[half:]
        gt0 = _lv5._qpsk_hard_2bit(tx_old[p_len:half])
        gt1 = _lv5._qpsk_hard_2bit(tx_new[p_len:half])

        do_flip = reset_prob_d > 0.0 and float(rng.random()) < reset_prob_d
        if do_flip:
            n_flips_applied += 1

        if tx_flip_mode == "pre_generated_tx_rotated" and "rxs_flipped" in pkt and do_flip:
            rx_ep = np.asarray(pkt["rxs_flipped"][0], dtype=np.complex128)
            y_derot, _ = _unit_decode_1loop(rx_ep, tx_old[:p_len], cfo_p)
            y_old, y_new = y_derot[:half].copy(), y_derot[half:].copy()
        else:
            y_derot, _ = _unit_decode_1loop(rxs[0], tx_old[:p_len], cfo_p)
            y_old, y_new = y_derot[:half].copy(), y_derot[half:].copy()
            if do_flip:
                y_new = -y_new

        he = np.vdot(tx_old[:p_len], y_old[:p_len])
        phi_e = math.atan2(he.imag, he.real) if abs(he) > 1e-15 else 0.0
        hl = np.vdot(tx_new[:p_len], y_new[:p_len])
        phi_l = math.atan2(hl.imag, hl.real) if abs(hl) > 1e-15 else 0.0

        aligned_old: list[np.ndarray] = []
        for r_lp in rxs:
            yd_l, ph_l = _unit_decode_1loop(r_lp[:half], tx_old[:p_len], cfo_p)
            aligned_old.append(yd_l[p_len:half] * np.exp(-1j * ph_l))

        ch = _lv5.SealedMemoryChannel(bits_per_slot=2)
        if loop_matched_preseal:
            # Fixed L1014 confound: exact 1-loop pre-seal matching LATE_PILOT's 1-loop read
            preseal_vec = aligned_old[preseal_loop_idx]
        else:
            # Legacy Stage 21-O L1014 behavior (3-loop +4.77 dB advantage, audit-only)
            preseal_vec = np.mean(aligned_old, axis=0)
        ch.seal(_lv5._qpsk_hard_2bit(preseal_vec))
        total_sealed_bits += ch.total_bits_sealed
        c0_sealed = ch.unseal()
        c0_late = _lv5._qpsk_hard_2bit(aligned_old[preseal_loop_idx])
        c1_early = _lv5._qpsk_hard_2bit(y_new[p_len:half] * np.exp(-1j * phi_e))
        c1_late = _lv5._qpsk_hard_2bit(y_new[p_len:half] * np.exp(-1j * phi_l))

        e_early.append(0.5 * float(np.mean(c0_sealed != gt0)) + 0.5 * float(np.mean(c1_early != gt1)))
        e_late.append(0.5 * float(np.mean(c0_late != gt0)) + 0.5 * float(np.mean(c1_late != gt1)))

    me = float(np.mean(e_early)) if e_early else 0.0
    ml = float(np.mean(e_late)) if e_late else 0.0
    early_loops_used = 1 if loop_matched_preseal else len(packets[0]["rxs"]) if packets else 0
    snr_adv_db = 10.0 * math.log10(float(max(early_loops_used, 1)))
    return {
        "loop_matched_preseal": bool(loop_matched_preseal),
        "early_preseal_loops_used": int(early_loops_used),
        "late_old_loops_used": 1,
        "early_snr_advantage_db": float(snr_adv_db),
        "preseal_loop_idx": int(preseal_loop_idx),
        "tx_flip_mode": tx_flip_mode,
        "ram_flip_audit_only": bool(tx_flip_mode == "ram_negate_audit_only"),
        "reset_prob_d": float(reset_prob_d),
        "n_episodes": len(packets),
        "n_flips_applied": int(n_flips_applied),
        "sealed_bits_2bit_channel": int(total_sealed_bits),
        "zero_stale_soft_sample_reuse": True,
        "early_arm_ser": me,
        "late_arm_ser": ml,
        "late_minus_early_pp": float((ml - me) * 100.0),
        "winner": "EARLY_PILOT" if me < ml else ("LATE_PILOT" if ml < me else "TIE"),
    }


# ---------------------------------------------------------------------------
# Defect (b) Fix: Pluto L2 Real-Axis Zero-Crossing Ablation
# ---------------------------------------------------------------------------

def pluto_unit_barker_timing(rx_col_slice: np.ndarray) -> tuple[int, float]:
    """Unit-modulus Barker-26 timing search stripping amplitude before correlation.

    On real non-negative ZERO_PHASE = sqrt(P) + 0i, unit_project maps every nonzero
    sample to 1+0j (constant), giving den == 0 and deterministic start == 0 with
    zero envelope-dip timing side-channel.
    """
    x_u = _o_arch.unit_project(rx_col_slice)
    if len(x_u) < (PLUTO_N_SYM + 26) * PLUTO_SPS or not np.all(np.isfinite(x_u)):
        return -1, 0.0
    return _o_arch.pluto_sec82_barker_timing(x_u)


def diagnose_real_axis_zero_crossings(raw_col: np.ndarray, tx_hdr: np.ndarray) -> dict[str, float | int]:
    """Quantify sqrt(P) - Re(dc0) < 0 real-axis zero-crossing sign flips on ZERO_PHASE."""
    z0 = _o_arch.make_zero_phase(raw_col)
    st, _ = _o_arch.pluto_sec82_barker_timing(z0)
    if st < 0:
        return {"n_neg_after_re_dc": 0, "n_neg_after_mean": 0, "min_val_after_re_dc": 0.0, "im_dc0": 0.0}
    sym_idx = np.arange(PLUTO_N_SYM, dtype=np.int64)
    y_sym = z0[st + PLUTO_SPS * sym_idx]
    A = np.column_stack([tx_hdr, np.ones(len(tx_hdr), dtype=np.complex128)])
    _, dc0 = np.linalg.lstsq(A, y_sym[: len(tx_hdr)], rcond=None)[0]
    shifted_re = y_sym.real - float(np.real(dc0))
    shifted_mean = y_sym.real - float(np.mean(y_sym.real))
    return {
        "n_neg_after_re_dc": int(np.sum(shifted_re < 0.0)),
        "n_neg_after_mean": int(np.sum(shifted_mean < 0.0)),
        "min_val_after_re_dc": float(np.min(shifted_re)),
        "min_val_after_mean": float(np.min(shifted_mean)),
        "im_dc0": float(np.imag(dc0)),
    }


def run_pluto_l2_ablation(
    test_records: list[dict[str, Any]],
    *,
    n_boot: int = 10_000,
    configs: tuple[tuple[str, bool, bool, bool, bool], ...] = (
        ("literal_sec82_dcT_hdrT_ucfoF_stdBarker", True, True, False, False),
        ("ablation_dcT_hdrF_ucfoT_stdBarker", True, False, True, False),
        ("ablation_dcF_hdrF_ucfoT_stdBarker", False, False, True, False),
        ("fixed_dcF_hdrF_ucfoT_unitBarker", False, False, True, True),
    ),
) -> dict[str, Any]:
    """Run Pluto Level-2 real-axis zero-crossing ablation across 4 receiver configs.

    Configs tuple: (name, use_coarse_dc, use_header_corr_gate, unit_modulus_cfo, use_unit_barker).
    Asserts ZERO_PHASE == 0.500000, uniq == 1, cov == 1.000 and RAND_PHASE 95% CI covers 0.5
    for the phase-pure fix (`dc=False, hdr=False, ucfo=True +/- unit_barker`).
    """
    n = len(test_records)
    y05 = np.array([int(r["y05_p1"]) for r in test_records], dtype=np.int64)
    yfer = np.array([int(r["fer_p1"]) for r in test_records], dtype=np.int64)
    bids = np.array([str(r["batch_id"]) for r in test_records], dtype=object)
    sym_idx = np.arange(PLUTO_N_SYM, dtype=np.int64)

    # Pre-build canonical-P ZERO_PHASE and RAND_PHASE raw columns once
    raw_z0_list = [_o_arch.make_zero_phase(r["_raw_col"]) for r in test_records]
    raw_zr_list = [_o_arch.make_rand_phase_canonical_p(r["_raw_col"]) for r in test_records]

    # Collect zero-crossing diagnostic on first 200 columns (fast & representative)
    n_zc_neg_dc = 0
    n_zc_neg_mean = 0
    min_zc_re_dc = 0.0
    for rec in test_records[: min(200, n)]:
        zc = diagnose_real_axis_zero_crossings(rec["_raw_col"], rec["_tx_hdr"])
        n_zc_neg_dc += int(zc["n_neg_after_re_dc"])
        n_zc_neg_mean += int(zc["n_neg_after_mean"])
        min_zc_re_dc = min(min_zc_re_dc, float(zc["min_val_after_re_dc"]))

    # Memoize timing lookups per use_unit_barker flag (pure function of raw_z0 / raw_zr)
    timing_cache: dict[bool, tuple[list[tuple[int, float]], list[tuple[int, float]]]] = {}
    for _, _, _, _, use_ub in configs:
        if use_ub not in timing_cache:
            tfn = pluto_unit_barker_timing if use_ub else _o_arch.pluto_sec82_barker_timing
            timing_cache[use_ub] = (
                [tfn(rz) for rz in raw_z0_list],
                [tfn(rr) for rr in raw_zr_list],
            )

    results: dict[str, Any] = {}
    for cfg_name, use_dc, use_hdr, use_ucfo, use_ub in configs:
        t_z_list, t_r_list = timing_cache[use_ub]
        z_r = np.empty(n, dtype=np.float64)
        z_er = np.zeros(n, dtype=bool)
        r_r = np.empty(n, dtype=np.float64)
        r_er = np.zeros(n, dtype=bool)
        prev_bid: str | None = None
        pz: tuple[float | None, int] = (None, 0)
        pr: tuple[float | None, int] = (None, 0)

        for i, rec in enumerate(test_records):
            bid = str(rec["batch_id"])
            if bid != prev_bid:
                pz = (None, 0)
                pr = (None, 0)
                prev_bid = bid
            tx_hdr = rec["_tx_hdr"]

            raw_z0 = raw_z0_list[i]
            st_z, hc_z = t_z_list[i]
            y_z = raw_z0[st_z + PLUTO_SPS * sym_idx] if st_z >= 0 else np.zeros(PLUTO_N_SYM, dtype=np.complex128)
            rz, pz = _o_arch.sec82_process_packet(
                y_z,
                tx_hdr,
                pz,
                header_corr_override=(hc_z if st_z >= 0 else 0.0),
                use_coarse_dc=use_dc,
                use_header_corr_gate=use_hdr,
                unit_modulus_cfo=use_ucfo,
            )
            z_r[i] = float(rz["r"])
            z_er[i] = bool(rz["erased"])

            raw_zr = raw_zr_list[i]
            st_r, hc_r = t_r_list[i]
            y_r = raw_zr[st_r + PLUTO_SPS * sym_idx] if st_r >= 0 else np.zeros(PLUTO_N_SYM, dtype=np.complex128)
            rr, pr = _o_arch.sec82_process_packet(
                y_r,
                tx_hdr,
                pr,
                header_corr_override=(hc_r if st_r >= 0 else 0.0),
                use_coarse_dc=use_dc,
                use_header_corr_gate=use_hdr,
                unit_modulus_cfo=use_ucfo,
            )
            r_r[i] = float(rr["r"])
            r_er[i] = bool(rr["erased"])

        z_uniq = int(len(np.unique(np.round(z_r, decimals=12))))
        z_cov = float(1.0 - np.mean(z_er))
        r_cov = float(1.0 - np.mean(r_er))

        z_ci_y05 = _o_arch.cluster_bootstrap_auroc_ci(
            y05, z_r, bids, n_boot=n_boot,
            rng=_intake.derive_public_rng("pb_v2_l2", f"{cfg_name}_Z_Y05", 0, "order:cluster"),
        )
        r_ci_y05 = _o_arch.cluster_bootstrap_auroc_ci(
            y05, r_r, bids, n_boot=n_boot,
            rng=_intake.derive_public_rng("pb_v2_l2", f"{cfg_name}_R_Y05", 0, "order:cluster"),
        )
        z_ci_fer = _o_arch.cluster_bootstrap_auroc_ci(
            yfer, z_r, bids, n_boot=n_boot,
            rng=_intake.derive_public_rng("pb_v2_l2", f"{cfg_name}_Z_FER", 1, "order:cluster"),
        )
        r_ci_fer = _o_arch.cluster_bootstrap_auroc_ci(
            yfer, r_r, bids, n_boot=n_boot,
            rng=_intake.derive_public_rng("pb_v2_l2", f"{cfg_name}_R_FER", 1, "order:cluster"),
        )

        z_ok = (
            z_ci_y05["auroc"] == 0.5
            and z_ci_fer["auroc"] == 0.5
            and z_uniq == 1
            and abs(z_cov - 1.0) <= 1e-12
        )
        r_ok = bool(
            r_ci_y05["status"] == "ESTIMATED"
            and r_ci_y05["covers_0p5"]
            and r_ci_fer["status"] == "ESTIMATED"
            and r_ci_fer["covers_0p5"]
        )
        results[cfg_name] = {
            "flags": {
                "use_coarse_dc": use_dc,
                "use_header_corr_gate": use_hdr,
                "unit_modulus_cfo": use_ucfo,
                "use_unit_barker": use_ub,
            },
            "zero_phase_uniq_scores": z_uniq,
            "zero_phase_effective_coverage": z_cov,
            "zero_phase_ser05": z_ci_y05,
            "zero_phase_fer": z_ci_fer,
            "rand_phase_effective_coverage": r_cov,
            "rand_phase_ser05": r_ci_y05,
            "rand_phase_fer": r_ci_fer,
            "zero_phase_strict_pass": bool(z_ok),
            "rand_phase_ci_covers_0p5": bool(r_ok),
            "config_pass": bool(z_ok and r_ok),
        }

    return {
        "n_test_columns": n,
        "n_clusters": int(len(set(bids.tolist()))),
        "n_boot": int(n_boot),
        "real_axis_zero_crossing_diagnostic_first200": {
            "n_samples_neg_after_re_dc0": int(n_zc_neg_dc),
            "n_samples_neg_after_mean_sub": int(n_zc_neg_mean),
            "min_val_after_re_dc0": float(min_zc_re_dc),
        },
        "ablations": results,
    }


# ---------------------------------------------------------------------------
# Defect (c) Fix: Full 102/102 Batch Serialization + 1,024 WOR + Wilcoxon
# ---------------------------------------------------------------------------

def _safe_wilcoxon_1s_less(diffs: np.ndarray) -> dict[str, float | str]:
    """One-sided paired Wilcoxon signed-rank test H1: median(diffs) < 0."""
    d = np.asarray(diffs, dtype=np.float64).ravel()
    nz = d[np.abs(d) > 1e-15]
    if len(nz) == 0:
        return {"statistic": 0.0, "p_one_sided_less": 1.0, "n_nonzero": 0, "n_total": int(len(d))}
    res = wilcoxon(nz, alternative="less", zero_method="wilcox")
    return {
        "statistic": float(res.statistic),
        "p_one_sided_less": float(res.pvalue),
        "n_nonzero": int(len(nz)),
        "n_total": int(len(d)),
    }


def evaluate_full_matched_k_wor_and_wilcoxon(
    group_ids: list[str],
    scores: np.ndarray,
    thresholds_per_item: np.ndarray,
    ser_p1: np.ndarray,
    ser_mrc: np.ndarray,
    fer_p1: np.ndarray,
    fer_mrc: np.ndarray,
    y05_p1: np.ndarray,
    y05_mrc: np.ndarray,
    *,
    rng_split: str,
    n_random_draws: int = 1024,
    include_raw_wor_draws: bool = True,
) -> dict[str, Any]:
    """Full group ledger (102/102, zero truncation), 1,024 WOR draws & paired cluster Wilcoxon."""
    n_total = len(group_ids)
    uniq_groups = list(dict.fromkeys(group_ids))
    g_arr = np.array(group_ids, dtype=object)

    w_mask = scores >= thresholds_per_item
    fixed_mask = np.zeros(n_total, dtype=bool)
    hindsight_ser_mask = np.zeros(n_total, dtype=bool)
    hindsight_fer_mask = np.zeros(n_total, dtype=bool)
    hindsight_y05_mask = np.zeros(n_total, dtype=bool)

    rand_draw_ser_sum = np.zeros(n_random_draws, dtype=np.float64)
    rand_draw_fer_sum = np.zeros(n_random_draws, dtype=np.float64)
    rand_draw_y05_sum = np.zeros(n_random_draws, dtype=np.float64)
    rand_draw_k_sum = np.zeros(n_random_draws, dtype=np.int64)

    per_group_ledger: list[dict[str, Any]] = []
    grp_ser_diffs: list[float] = []
    grp_fer_diffs: list[float] = []
    grp_y05_diffs: list[float] = []

    for g_idx, gid in enumerate(uniq_groups):
        idx = np.where(g_arr == gid)[0]
        n_g = len(idx)
        w_g = w_mask[idx]
        k_g = int(np.sum(w_g))
        if k_g > 0:
            fixed_mask[idx[:k_g]] = True
            hindsight_ser_mask[idx[np.argsort(-(ser_p1[idx] - ser_mrc[idx]), kind="mergesort")[:k_g]]] = True
            hindsight_fer_mask[
                idx[np.argsort(-(fer_p1[idx].astype(np.float64) - fer_mrc[idx].astype(np.float64)), kind="mergesort")[:k_g]]
            ] = True
            hindsight_y05_mask[
                idx[np.argsort(-(y05_p1[idx].astype(np.float64) - y05_mrc[idx].astype(np.float64)), kind="mergesort")[:k_g]]
            ] = True

        g_ser_p1, g_ser_mrc = ser_p1[idx], ser_mrc[idx]
        g_fer_p1, g_fer_mrc = fer_p1[idx].astype(np.float64), fer_mrc[idx].astype(np.float64)
        g_y05_p1, g_y05_mrc = y05_p1[idx].astype(np.float64), y05_mrc[idx].astype(np.float64)
        g_gs, g_gf, g_gy = g_ser_p1 - g_ser_mrc, g_fer_p1 - g_fer_mrc, g_y05_p1 - g_y05_mrc
        bs, bf, by = float(np.sum(g_ser_p1)), float(np.sum(g_fer_p1)), float(np.sum(g_y05_p1))

        if k_g == 0:
            g_rs = np.full(n_random_draws, bs / n_g, dtype=np.float64)
            g_rf = np.full(n_random_draws, bf / n_g, dtype=np.float64)
            g_ry = np.full(n_random_draws, by / n_g, dtype=np.float64)
            rand_draw_ser_sum += bs
            rand_draw_fer_sum += bf
            rand_draw_y05_sum += by
        elif k_g == n_g:
            sa, fa, ya = float(np.sum(g_ser_mrc)), float(np.sum(g_fer_mrc)), float(np.sum(g_y05_mrc))
            g_rs = np.full(n_random_draws, sa / n_g, dtype=np.float64)
            g_rf = np.full(n_random_draws, fa / n_g, dtype=np.float64)
            g_ry = np.full(n_random_draws, ya / n_g, dtype=np.float64)
            rand_draw_ser_sum += sa
            rand_draw_fer_sum += fa
            rand_draw_y05_sum += ya
            rand_draw_k_sum += k_g
        else:
            g_rs = np.empty(n_random_draws, dtype=np.float64)
            g_rf = np.empty(n_random_draws, dtype=np.float64)
            g_ry = np.empty(n_random_draws, dtype=np.float64)
            for j in range(n_random_draws):
                rng_j = _intake.derive_public_rng(rng_split, str(gid), g_idx, f"order:replay:{j}")
                chosen = rng_j.permutation(n_g)[:k_g]
                ss = bs - float(np.sum(g_gs[chosen]))
                fs = bf - float(np.sum(g_gf[chosen]))
                ys = by - float(np.sum(g_gy[chosen]))
                g_rs[j] = ss / n_g
                g_rf[j] = fs / n_g
                g_ry[j] = ys / n_g
                rand_draw_ser_sum[j] += ss
                rand_draw_fer_sum[j] += fs
                rand_draw_y05_sum[j] += ys
            rand_draw_k_sum += k_g

        w_ser_g = float(np.mean(np.where(w_g, g_ser_mrc, g_ser_p1)))
        w_fer_g = float(np.mean(np.where(w_g, g_fer_mrc, g_fer_p1)))
        w_y05_g = float(np.mean(np.where(w_g, g_y05_mrc, g_y05_p1)))
        r_ser_g = float(np.mean(g_rs))
        r_fer_g = float(np.mean(g_rf))
        r_y05_g = float(np.mean(g_ry))

        grp_ser_diffs.append(w_ser_g - r_ser_g)
        grp_fer_diffs.append(w_fer_g - r_fer_g)
        grp_y05_diffs.append(w_y05_g - r_y05_g)

        per_group_ledger.append({
            "group_id": str(gid),
            "n_items": n_g,
            "actual_k_billed": k_g,
            "actual_trigger_rate": float(k_g / float(n_g)),
            "no_read_ser": float(np.mean(g_ser_p1)),
            "policy_ser": w_ser_g,
            "fixed_first_k_ser": float(np.mean(np.where(fixed_mask[idx], g_ser_mrc, g_ser_p1))),
            "random_wor_ser_mean": r_ser_g,
            "hindsight_ser": float(np.mean(np.where(hindsight_ser_mask[idx], g_ser_mrc, g_ser_p1))),
            "no_read_fer": float(np.mean(g_fer_p1)),
            "policy_fer": w_fer_g,
            "random_wor_fer_mean": r_fer_g,
            "hindsight_fer": float(np.mean(np.where(hindsight_fer_mask[idx], g_fer_mrc, g_fer_p1))),
            "no_read_y05": float(np.mean(g_y05_p1)),
            "policy_y05": w_y05_g,
            "random_wor_y05_mean": r_y05_g,
            "hindsight_y05": float(np.mean(np.where(hindsight_y05_mask[idx], g_y05_mrc, g_y05_p1))),
            "policy_minus_wor_ser": float(w_ser_g - r_ser_g),
            "policy_minus_wor_fer": float(w_fer_g - r_fer_g),
        })

    total_k = int(np.sum(w_mask))
    assert int(np.sum(fixed_mask)) == total_k
    assert bool(np.all(rand_draw_k_sum == total_k))

    rand_ser_arr = rand_draw_ser_sum / float(n_total)
    rand_fer_arr = rand_draw_fer_sum / float(n_total)
    rand_y05_arr = rand_draw_y05_sum / float(n_total)

    pol_ser = float(np.mean(np.where(w_mask, ser_mrc, ser_p1)))
    pol_fer = float(np.mean(np.where(w_mask, fer_mrc, fer_p1)))
    pol_y05 = float(np.mean(np.where(w_mask, y05_mrc, y05_p1)))

    # Exact (c + 1) / (n_draws + 1) Monte Carlo one-sided tail p-values (policy <= random)
    mc_p_ser = float((int(np.sum(rand_ser_arr <= pol_ser)) + 1) / float(n_random_draws + 1))
    mc_p_fer = float((int(np.sum(rand_fer_arr <= pol_fer)) + 1) / float(n_random_draws + 1))
    mc_p_y05 = float((int(np.sum(rand_y05_arr <= pol_y05)) + 1) / float(n_random_draws + 1))

    out: dict[str, Any] = {
        "eval_mode": EVAL_MODE,
        "exact_k_matched_across_all_controls": True,
        "full_ledger_serialized": True,
        "n_groups": len(uniq_groups),
        "n_total_items": n_total,
        "total_billed_reads_k": total_k,
        "overall_trigger_rate": float(total_k / float(n_total)),
        "n_wor_draws": int(n_random_draws),
        "arms": {
            "NO_READ": {
                "total_billed_reads": 0,
                "ser": float(np.mean(ser_p1)),
                "fer": float(np.mean(fer_p1)),
                "y_ser_ge_0p05": float(np.mean(y05_p1)),
            },
            "POLICY_REPLAY": {
                "total_billed_reads": total_k,
                "trigger_rate": float(total_k / float(n_total)),
                "ser": pol_ser,
                "fer": pol_fer,
                "y_ser_ge_0p05": pol_y05,
            },
            "FIXED_FIRST_K": {
                "total_billed_reads": total_k,
                "ser": float(np.mean(np.where(fixed_mask, ser_mrc, ser_p1))),
                "fer": float(np.mean(np.where(fixed_mask, fer_mrc, fer_p1))),
                "y_ser_ge_0p05": float(np.mean(np.where(fixed_mask, y05_mrc, y05_p1))),
            },
            "RANDOM_WOR": {
                "n_draws": int(n_random_draws),
                "total_billed_reads": total_k,
                "ser_mean": float(np.mean(rand_ser_arr)),
                "ser_std": float(np.std(rand_ser_arr)),
                "ser_q025_q975": [float(v) for v in np.quantile(rand_ser_arr, [0.025, 0.975], method="linear")],
                "fer_mean": float(np.mean(rand_fer_arr)),
                "fer_std": float(np.std(rand_fer_arr)),
                "fer_q025_q975": [float(v) for v in np.quantile(rand_fer_arr, [0.025, 0.975], method="linear")],
                "y05_mean": float(np.mean(rand_y05_arr)),
                "y05_q025_q975": [float(v) for v in np.quantile(rand_y05_arr, [0.025, 0.975], method="linear")],
            },
            "HINDSIGHT_TRUE_GAIN_UPPER_BOUND": {
                "total_billed_reads": total_k,
                "ser_upper_bound": float(np.mean(np.where(hindsight_ser_mask, ser_mrc, ser_p1))),
                "fer_upper_bound": float(np.mean(np.where(hindsight_fer_mask, fer_mrc, fer_p1))),
                "y05_upper_bound": float(np.mean(np.where(hindsight_y05_mask, y05_mrc, y05_p1))),
            },
        },
        "paired_cluster_tests_vs_random_wor": {
            "ser_delta": float(pol_ser - float(np.mean(rand_ser_arr))),
            "fer_delta": float(pol_fer - float(np.mean(rand_fer_arr))),
            "y05_delta": float(pol_y05 - float(np.mean(rand_y05_arr))),
            "ser_mc_tail_p_1s": mc_p_ser,
            "fer_mc_tail_p_1s": mc_p_fer,
            "y05_mc_tail_p_1s": mc_p_y05,
            "ser_wilcoxon_1s_less": _safe_wilcoxon_1s_less(np.array(grp_ser_diffs)),
            "fer_wilcoxon_1s_less": _safe_wilcoxon_1s_less(np.array(grp_fer_diffs)),
            "y05_wilcoxon_1s_less": _safe_wilcoxon_1s_less(np.array(grp_y05_diffs)),
        },
        "per_group_matched_k_ledger": per_group_ledger,
    }
    if include_raw_wor_draws:
        out["wor_draws"] = {
            "ser": [float(v) for v in rand_ser_arr],
            "fer": [float(v) for v in rand_fer_arr],
            "y05": [float(v) for v in rand_y05_arr],
        }
    return out


# ---------------------------------------------------------------------------
# Defect (e) Fix: Nested 5-Fold Batch-CV Pareto VoI(r) + Auto-Downgrade
# ---------------------------------------------------------------------------

def _fit_voi_bin_model(
    scores: np.ndarray,
    gain_ser: np.ndarray,
    gain_fer: np.ndarray,
    *,
    n_bins: int = 8,
    prior_strength: float = 2.0,
) -> dict[str, Any]:
    """Fit adaptive quantile binned expected-gain VoI model strictly on training batches."""
    s = np.asarray(scores, dtype=np.float64).ravel()
    gs = np.asarray(gain_ser, dtype=np.float64).ravel()
    gf = np.asarray(gain_fer, dtype=np.float64).ravel()
    qs = np.linspace(0.0, 1.0, n_bins + 1)
    raw_edges = np.quantile(s, qs, method="linear")
    interior = np.array(sorted({float(v) for v in raw_edges[1:-1]}), dtype=np.float64)
    k_bins = len(interior) + 1
    bidx = np.searchsorted(interior, s, side="right")

    global_gs = float(np.mean(gs))
    global_gf = float(np.mean(gf))
    scale_ser = max(float(np.std(gs)), 1e-6)
    scale_fer = max(float(np.std(gf)), 1e-6)

    bin_gs: list[float] = []
    bin_gf: list[float] = []
    for b in range(k_bins):
        mask = bidx == b
        cnt = int(np.sum(mask))
        # Empirical-Bayes shrinkage toward global train mean prevents empty/noisy bin blowup
        b_s = (float(np.sum(gs[mask])) + prior_strength * global_gs) / (cnt + prior_strength)
        b_f = (float(np.sum(gf[mask])) + prior_strength * global_gf) / (cnt + prior_strength)
        bin_gs.append(float(b_s))
        bin_gf.append(float(b_f))

    return {
        "interior_thresholds": interior.tolist(),
        "bin_gain_ser": bin_gs,
        "bin_gain_fer": bin_gf,
        "scale_ser": scale_ser,
        "scale_fer": scale_fer,
    }


def _predict_voi_score(model: dict[str, Any], scores: np.ndarray, w_ser: float) -> np.ndarray:
    s = np.asarray(scores, dtype=np.float64).ravel()
    interior = np.array(model["interior_thresholds"], dtype=np.float64)
    bidx = np.searchsorted(interior, s, side="right")
    g_s = np.array(model["bin_gain_ser"], dtype=np.float64)[bidx]
    g_f = np.array(model["bin_gain_fer"], dtype=np.float64)[bidx]
    return float(w_ser) * (g_s / float(model["scale_ser"])) + (1.0 - float(w_ser)) * (g_f / float(model["scale_fer"]))


def run_nested_5fold_pareto_voi(
    records: list[dict[str, Any]],
    *,
    score_key: str = "r",
    w_ser_prereg: float = VOI_W_SER_PREREG,
    w_ser_grid: tuple[float, ...] = VOI_W_SER_GRID,
    target_budget_quantile: float = 0.80,
    n_folds: int = 5,
    n_wor_draws: int = 1024,
    alpha: float = 0.05,
) -> dict[str, Any]:
    """Nested 5-fold batch-CV Pareto VoI(r) with automatic SER_TAIL_ONLY downgrade gate."""
    group_ids = [str(r["batch_id"]) for r in records]
    uniq_groups = list(dict.fromkeys(group_ids))
    n_groups = len(uniq_groups)
    if n_groups < n_folds:
        raise ValueError(f"Need at least {n_folds} batches for nested CV, got {n_groups}")

    scores = np.array([float(r[score_key]) for r in records], dtype=np.float64)
    ser_p1 = np.array([float(r["ser_p1"]) for r in records], dtype=np.float64)
    ser_mrc = np.array([float(r["ser_mrc"]) for r in records], dtype=np.float64)
    fer_p1 = np.array([int(r["fer_p1"]) for r in records], dtype=np.int64)
    fer_mrc = np.array([int(r["fer_mrc"]) for r in records], dtype=np.int64)
    y05_p1 = np.array([int(r["y05_p1"]) for r in records], dtype=np.int64)
    y05_mrc = np.array([int(r["y05_mrc"]) for r in records], dtype=np.int64)
    gain_ser = ser_p1 - ser_mrc
    gain_fer = fer_p1.astype(np.float64) - fer_mrc.astype(np.float64)

    g_to_fold = {gid: gi % n_folds for gi, gid in enumerate(uniq_groups)}
    item_fold = np.array([g_to_fold[gid] for gid in group_ids], dtype=np.int64)

    # Candidate budget quantiles screened strictly in inner 4-fold CV
    cand_q_grid = (0.70, 0.75, 0.80, 0.85)
    # Use small deterministic cost penalty so inner CV chooses meaningful trigger rates around budget
    curve_rows: list[dict[str, Any]] = []
    prereg_full_eval: dict[str, Any] | None = None

    for w_ser in w_ser_grid:
        oof_voi = np.zeros(len(records), dtype=np.float64)
        oof_tau = np.zeros(len(records), dtype=np.float64)

        for outer_f in range(n_folds):
            tr_mask = item_fold != outer_f
            te_mask = item_fold == outer_f
            tr_groups = [g for g in uniq_groups if g_to_fold[g] != outer_f]
            inner_folds = [g_to_fold[g] for g in tr_groups]
            inner_map = {g: f for g, f in zip(tr_groups, inner_folds)}

            # Inner CV selects best threshold quantile around target_budget_quantile
            # maximizing realized net Pareto utility at matched trigger fraction <= (1 - 0.70)
            best_q = target_budget_quantile
            best_util = -1e18
            for q_cand in cand_q_grid:
                if abs(q_cand - target_budget_quantile) > 0.11:
                    continue
                inner_gains: list[float] = []
                for in_f in sorted(set(inner_folds)):
                    in_tr = tr_mask & np.array([inner_map.get(gid, -1) != in_f for gid in group_ids], dtype=bool)
                    in_va = tr_mask & np.array([inner_map.get(gid, -1) == in_f for gid in group_ids], dtype=bool)
                    in_model = _fit_voi_bin_model(scores[in_tr], gain_ser[in_tr], gain_fer[in_tr])
                    v_tr = _predict_voi_score(in_model, scores[in_tr], w_ser)
                    v_va = _predict_voi_score(in_model, scores[in_va], w_ser)
                    tau_in = float(np.quantile(v_tr, q_cand, method="linear"))
                    trig_va = v_va >= tau_in
                    if np.any(trig_va):
                        u_ser = float(np.mean(gain_ser[in_va][trig_va])) / float(in_model["scale_ser"])
                        u_fer = float(np.mean(gain_fer[in_va][trig_va])) / float(in_model["scale_fer"])
                        # Mild budget anchor penalizing deviation from target_budget_quantile
                        pen = 0.05 * abs(q_cand - target_budget_quantile)
                        inner_gains.append(w_ser * u_ser + (1.0 - w_ser) * u_fer - pen)
                mean_u = float(np.mean(inner_gains)) if inner_gains else -1e18
                if mean_u > best_util:
                    best_util = mean_u
                    best_q = q_cand

            # Refit VoI model on full outer-train (4/5 batches) and predict strictly out-of-fold
            outer_model = _fit_voi_bin_model(scores[tr_mask], gain_ser[tr_mask], gain_fer[tr_mask])
            v_tr_full = _predict_voi_score(outer_model, scores[tr_mask], w_ser)
            v_te = _predict_voi_score(outer_model, scores[te_mask], w_ser)
            tau_out = float(np.quantile(v_tr_full, best_q, method="linear"))
            # Add deterministic tiny tie-break from raw score so exact flat bins keep rank order
            s_std = max(float(np.std(scores[tr_mask])), 1e-12)
            oof_voi[te_mask] = v_te + 1e-6 * (scores[te_mask] / s_std)
            oof_tau[te_mask] = tau_out

        # For full curve points other than pre-reg, run fast group-matched WOR draws (full 1024 on pre-reg)
        is_prereg = abs(w_ser - w_ser_prereg) <= 1e-9
        draws_here = n_wor_draws if is_prereg else min(256, n_wor_draws)
        eval_w = evaluate_full_matched_k_wor_and_wilcoxon(
            group_ids,
            oof_voi,
            oof_tau,
            ser_p1,
            ser_mrc,
            fer_p1,
            fer_mrc,
            y05_p1,
            y05_mrc,
            rng_split=f"pb_v2_voi_w{int(round(w_ser * 100)):03d}",
            n_random_draws=draws_here,
            include_raw_wor_draws=is_prereg,
        )
        pt = eval_w["paired_cluster_tests_vs_random_wor"]
        row = {
            "w_ser": float(w_ser),
            "is_preregistered": bool(is_prereg),
            "trigger_rate": float(eval_w["overall_trigger_rate"]),
            "policy_ser": float(eval_w["arms"]["POLICY_REPLAY"]["ser"]),
            "policy_fer": float(eval_w["arms"]["POLICY_REPLAY"]["fer"]),
            "policy_y05": float(eval_w["arms"]["POLICY_REPLAY"]["y_ser_ge_0p05"]),
            "ser_delta_vs_wor": float(pt["ser_delta"]),
            "fer_delta_vs_wor": float(pt["fer_delta"]),
            "y05_delta_vs_wor": float(pt["y05_delta"]),
            "ser_wilcoxon_p_1s": float(pt["ser_wilcoxon_1s_less"]["p_one_sided_less"]),
            "fer_wilcoxon_p_1s": float(pt["fer_wilcoxon_1s_less"]["p_one_sided_less"]),
            "ser_mc_tail_p_1s": float(pt["ser_mc_tail_p_1s"]),
            "fer_mc_tail_p_1s": float(pt["fer_mc_tail_p_1s"]),
        }
        curve_rows.append(row)
        if is_prereg:
            prereg_full_eval = eval_w

    assert prereg_full_eval is not None, "w_ser_prereg must appear in w_ser_grid"
    pr_row = next(r for r in curve_rows if r["is_preregistered"])
    ser_beats = (
        pr_row["ser_delta_vs_wor"] < 0.0
        and pr_row["ser_wilcoxon_p_1s"] < alpha
        and pr_row["ser_mc_tail_p_1s"] < alpha
    )
    fer_beats = (
        pr_row["fer_delta_vs_wor"] < 0.0
        and pr_row["fer_wilcoxon_p_1s"] < alpha
        and pr_row["fer_mc_tail_p_1s"] < alpha
    )
    if ser_beats and fer_beats:
        claim_status = "SER_AND_FER_VERIFIED"
        downgraded = False
    else:
        claim_status = "SER_TAIL_ONLY"
        downgraded = True

    return {
        "score_key": score_key,
        "n_folds_outer": int(n_folds),
        "n_batches": n_groups,
        "w_ser_preregistered": float(w_ser_prereg),
        "alpha": float(alpha),
        "ser_beats_random_wor_at_alpha": bool(ser_beats),
        "fer_beats_random_wor_at_alpha": bool(fer_beats),
        "auto_downgraded_to_ser_tail_only": bool(downgraded),
        "claim_status": claim_status,
        "prereg_w05_summary": pr_row,
        "prereg_w05_full_evaluation": prereg_full_eval,
        "pareto_curve": curve_rows,
    }


# ---------------------------------------------------------------------------
# Deterministic Synthetic/Replay Audit Generator (No Raw SDR Files Needed)
# ---------------------------------------------------------------------------

def synthesize_pluto_audit_dataset(
    *,
    n_fit_batches: int = 20,
    n_calib_batches: int = 10,
    n_test_batches: int = 102,
    batch_size: int = PLUTO_BATCH_SIZE,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]]]:
    """Generate deterministic oversampled 20-sps Pluto-format frames for offline PB-v2 audit.

    Produces faithful multi-stress batches (SNR/CFO/midframe-jump) carrying raw 7,560-sample
    complex128 waveforms so L2 real-axis zero-crossing ablation, all 9 estimators,
    102/102 batch serialization, 1,024 WOR draws, and nested 5-fold CV run identically
    without requiring the external 4 GB SDR archive cache.
    """
    rng_tx = _intake.derive_public_rng("pb_v2_synth", "PLUTO_TX", 0, "tx")
    qpsk_pts = np.array([1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j], dtype=np.complex128) / math.sqrt(2.0)

    def _build_split(split_name: str, n_batches: int, col_offset: int) -> list[dict[str, Any]]:
        recs: list[dict[str, Any]] = []
        sym_idx = np.arange(PLUTO_N_SYM, dtype=np.int64)
        for bi in range(n_batches):
            b_start = col_offset + bi * batch_size
            batch_id = f"batch_{b_start:04d}_{b_start + batch_size:04d}"
            prior_p1: tuple[float | None, int] = (None, 0)
            prior_p2: tuple[float | None, int] = (None, 0)
            for off in range(batch_size):
                col = b_start + off
                rng_c = _intake.derive_public_rng("pb_v2_synth", split_name, col, "noise")
                tx_pay = qpsk_pts[rng_tx.integers(0, 4, size=PLUTO_N_SYM - 26)]
                tx_full = np.concatenate([PLUTO_HDR26, tx_pay])
                tx_hdr = PLUTO_HDR26
                # Place frame at deterministic start offset with 3 periodic copies
                st_true = 40 + (col % 7) * 5
                sig_one = np.zeros(PLUTO_PERIOD, dtype=np.complex128)
                # Smooth pulse footprint over 20 sps so envelope has real Barker-26 transitions
                for s_i, sym in enumerate(tx_full):
                    pos = s_i * PLUTO_SPS
                    sig_one[pos : pos + PLUTO_SPS] = sym
                raw_3 = np.tile(sig_one, 3)
                raw_col = np.roll(raw_3, st_true)
                # Apply realistic small carrier phase + tiny CFO + DC bias
                phi0 = float(rng_c.uniform(-math.pi, math.pi))
                raw_col = raw_col * np.exp(1j * phi0) + (0.04 + 0.03j)

                # Apply exact 7-condition stress schedule
                cond_name, snr_db, cfo_sym, jump_rad = PLUTO_STRESS_SPECS[off % len(PLUTO_STRESS_SPECS)]
                n_idx = np.arange(PLUTO_RX_LEN, dtype=np.float64)
                if abs(cfo_sym) > 0.0:
                    sgn = 1.0 if int(rng_c.integers(0, 2)) == 0 else -1.0
                    raw_col = raw_col * np.exp(1j * (sgn * cfo_sym / float(PLUTO_SPS)) * n_idx)
                if abs(jump_rad) > 0.0:
                    jpos = st_true + 70 * PLUTO_SPS
                    raw_col[jpos : st_true + PLUTO_PERIOD] *= np.exp(1j * jump_rad)
                if snr_db is not None:
                    sig_pow = float(np.mean(raw_col.real ** 2 + raw_col.imag ** 2))
                    noise_var = sig_pow / (10.0 ** (snr_db / 10.0))
                    sigma = math.sqrt(0.5 * noise_var)
                    # Add light symbol-bandwidth noise (fast, preserves real-world L2 properties)
                    w = rng_c.normal(0.0, sigma, size=PLUTO_RX_LEN) + 1j * rng_c.normal(0.0, sigma, size=PLUTO_RX_LEN)
                    raw_col = raw_col + w

                # Fast exact extraction at known frame offset (Copy 1 & Copy 2)
                y1 = raw_col[st_true + PLUTO_SPS * sym_idx]
                y2 = raw_col[st_true + PLUTO_PERIOD + PLUTO_SPS * sym_idx]
                res1, prior_p1 = _o_arch.sec82_process_packet(y1, tx_hdr, prior_p1)
                res2, prior_p2 = _o_arch.sec82_process_packet(y2, tx_hdr, prior_p2)
                if res1["erased"]:
                    ser1, fer1 = 1.0, 1
                else:
                    ser1, fer1 = _o_arch.qpsk_ser_fer(res1["eq_payload"], tx_pay)
                ser_mrc, fer_mrc = _o_arch.combine_mrc_with_erasures(res1, res2, tx_pay)
                ests = compute_packet_estimators(res1, payload_len=len(tx_pay))
                rec: dict[str, Any] = {
                    "col_idx": int(col),
                    "batch_id": batch_id,
                    "condition": cond_name,
                    "erased_p1": bool(res1["erased"]),
                    "erased_p2": bool(res2["erased"]),
                    "ser_p1": float(ser1),
                    "fer_p1": int(fer1),
                    "y05_p1": int(ser1 >= 0.05),
                    "ser_mrc": float(ser_mrc),
                    "fer_mrc": int(fer_mrc),
                    "y05_mrc": int(ser_mrc >= 0.05),
                    **ests,
                }
                if split_name == "test":
                    rec["_raw_col"] = raw_col
                    rec["_tx_hdr"] = tx_hdr
                recs.append(rec)
        return recs

    fit_recs = _build_split("fit", n_fit_batches, 0)
    cal_recs = _build_split("calib", n_calib_batches, 4020)
    te_recs = _build_split("test", n_test_batches, 5040)
    return fit_recs, cal_recs, te_recs


def synthesize_cttc_early_late_packets(
    *,
    n_episodes: int = 160,
    snr_db: float = 0.0,
    n_loops: int = 3,
    pkt_len: int = 256,
    preamble_len: int = 16,
) -> list[dict[str, Any]]:
    """Synthesize coherent 3-loop CTTC-format episodes for loop_matched_preseal audit."""
    rng = _intake.derive_public_rng("pb_v2_synth", f"CTTC_EL_{int(snr_db)}dB", 0, "noise")
    qpsk = np.array([1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j], dtype=np.complex128) / math.sqrt(2.0)
    sigma = math.sqrt(0.5 * (10.0 ** (-snr_db / 10.0)))
    packets: list[dict[str, Any]] = []
    for _ in range(n_episodes):
        tx_pkt = qpsk[rng.integers(0, 4, size=pkt_len)]
        h_phase = float(rng.uniform(-math.pi, math.pi))
        ch_gain = np.exp(1j * h_phase)
        rxs = []
        rxs_flipped = []
        for lp in range(n_loops):
            w = rng.normal(0.0, sigma, size=pkt_len) + 1j * rng.normal(0.0, sigma, size=pkt_len)
            rxs.append(ch_gain * tx_pkt + w)
            if lp == 0:
                tx_fl = tx_pkt.copy()
                tx_fl[pkt_len // 2 :] *= -1.0
                rxs_flipped.append(ch_gain * tx_fl + w)
        packets.append({
            "tx_pkt": tx_pkt,
            "rxs": rxs,
            "rxs_flipped": rxs_flipped,
            "cfo_prior": 0.0,
            "preamble_len": preamble_len,
        })
    return packets


# ---------------------------------------------------------------------------
# Full Real-Archive PB-v2 Execution (When EMFF_DATA_CACHE Is Available)
# ---------------------------------------------------------------------------

def _enrich_pluto_records_with_estimators(
    pluto_rx: np.ndarray,
    pluto_tx: np.ndarray,
    col_range: tuple[int, int],
    *,
    collect_raw: bool = False,
) -> list[dict[str, Any]]:
    """Process real Pluto QPSKlink.mat split extracting all 9 PB-v2 estimators."""
    lo, hi = col_range
    sym_idx = np.arange(PLUTO_N_SYM, dtype=np.int64)
    records: list[dict[str, Any]] = []
    for b_start in range(lo, hi, PLUTO_BATCH_SIZE):
        batch_id = f"batch_{b_start:04d}_{b_start + PLUTO_BATCH_SIZE:04d}"
        prior_p1: tuple[float | None, int] = (None, 0)
        prior_p2: tuple[float | None, int] = (None, 0)
        for off in range(PLUTO_BATCH_SIZE):
            col = b_start + off
            tx_col = np.asarray(pluto_tx[:, col], dtype=np.complex128)
            tx_hdr, tx_pay = tx_col[:26], tx_col[26:]
            cond_spec = PLUTO_STRESS_SPECS[off % len(PLUTO_STRESS_SPECS)]
            raw_col = _o_arch._apply_pluto_stress_to_column(pluto_rx[:, col], col, cond_spec)
            st1, hc1 = _o_arch.pluto_sec82_barker_timing(raw_col)
            st2_rel, hc2 = _o_arch.pluto_sec82_barker_timing(raw_col[PLUTO_PERIOD:])
            if st1 >= 0:
                y1 = raw_col[st1 + PLUTO_SPS * sym_idx]
                res1, prior_p1 = _o_arch.sec82_process_packet(y1, tx_hdr, prior_p1, header_corr_override=hc1)
            else:
                res1, prior_p1 = _o_arch.sec82_process_packet(
                    np.zeros(PLUTO_N_SYM, dtype=np.complex128), tx_hdr, prior_p1, header_corr_override=0.0
                )
            if st2_rel >= 0:
                y2 = raw_col[PLUTO_PERIOD + st2_rel + PLUTO_SPS * sym_idx]
                res2, prior_p2 = _o_arch.sec82_process_packet(y2, tx_hdr, prior_p2, header_corr_override=hc2)
            else:
                res2, prior_p2 = _o_arch.sec82_process_packet(
                    np.zeros(PLUTO_N_SYM, dtype=np.complex128), tx_hdr, prior_p2, header_corr_override=0.0
                )
            if res1["erased"]:
                ser1, fer1 = 1.0, 1
            else:
                ser1, fer1 = _o_arch.qpsk_ser_fer(res1["eq_payload"], tx_pay)
            ser_mrc, fer_mrc = _o_arch.combine_mrc_with_erasures(res1, res2, tx_pay)
            ests = compute_packet_estimators(res1, payload_len=len(tx_pay))
            rec: dict[str, Any] = {
                "col_idx": int(col),
                "batch_id": batch_id,
                "condition": cond_spec[0],
                "erased_p1": bool(res1["erased"]),
                "erased_p2": bool(res2["erased"]),
                "ser_p1": float(ser1),
                "fer_p1": int(fer1),
                "y05_p1": int(ser1 >= 0.05),
                "ser_mrc": float(ser_mrc),
                "fer_mrc": int(fer_mrc),
                "y05_mrc": int(ser_mrc >= 0.05),
                **ests,
            }
            if collect_raw:
                rec["_raw_col"] = raw_col
                rec["_tx_hdr"] = tx_hdr
            records.append(rec)
    return records


def run_pb_v2_replay(
    *,
    mode: str = "auto",
    data_cache: Path | str | None = None,
    stage9a_dir: Path | str | None = None,
    repo_root: Path | str | None = None,
    n_wor_draws: int = 1024,
    n_boot: int = 10_000,
    n_test_batches_synth: int = 102,
    include_raw_wor_draws: bool = True,
) -> dict[str, Any]:
    """Execute complete PB-v2 replay (auto-detects real SDR archive, else synthetic audit)."""
    t0 = time.perf_counter()
    det = detect_real_rf_archive(data_cache=data_cache, stage9a_dir=stage9a_dir, repo_root=repo_root)
    if mode == "real" and not det["real_archive_available"]:
        raise _intake.BlockedIntakeError(
            "BLOCKED_INTAKE: --mode real requested but EMFF_DATA_CACHE / stage9a manifests not found."
        )
    use_real = (mode == "real") or (mode == "auto" and det["real_archive_available"])

    if use_real:
        s9a_dir = det["resolved_stage9a_dir"]
        cache_dir = det["resolved_data_cache"]
        intake_rep, pluto_rx, pluto_tx, ordered_anchors, syms_even, syms_odd = _intake.run_archive_intake(
            s9a_dir, cache_dir, verify_all_hashes=True
        )
        fit_recs = _enrich_pluto_records_with_estimators(pluto_rx, pluto_tx, PLUTO_FIT_COLS, collect_raw=False)
        cal_recs = _enrich_pluto_records_with_estimators(pluto_rx, pluto_tx, PLUTO_CALIB_COLS, collect_raw=False)
        te_recs = _enrich_pluto_records_with_estimators(pluto_rx, pluto_tx, PLUTO_TEST_COLS, collect_raw=True)
        # Extract CTTC f433_snr0 3-loop packets for loop_matched_preseal comparison
        cttc_work = cache_dir / "cttc" / "work"
        anchor = next(a for a in ordered_anchors if a["capture_id"] == "f433_snr0_QPSK")
        y2 = np.memmap(cttc_work / "data" / "f433_snr0_QPSK" / "file_2.dat", dtype="<c8", mode="r")
        syms_ref = syms_odd if int(anchor["bit_alignment"]) == 1 else syms_even
        base, sps_eff, n_loops = _intake.cttc_capture_layout(anchor, len(y2))
        cfo_prior = _lv5._estimate_causal_cfo_prior_loop0(y2, base, sps_eff, syms_ref)
        half_lp = n_loops // 2
        lps3 = [half_lp, half_lp + 1, half_lp + 2]
        sts = np.arange(_o_arch.CTTC_TEST_SLICE[0] + 64, _o_arch.CTTC_TEST_SLICE[1] - 512, 480, dtype=np.int64)[:160]
        el_pkts: list[dict[str, Any]] = []
        for st in sts:
            tx_pkt = syms_ref[int(st) : int(st) + _intake.CTTC_PKT_LEN]
            rxs = [
                _intake.extract_cttc_fractional_symbols(y2, base, sps_eff, lp, int(st), length=_intake.CTTC_PKT_LEN)
                for lp in lps3
            ]
            el_pkts.append({"tx_pkt": tx_pkt, "rxs": rxs, "cfo_prior": cfo_prior, "preamble_len": _intake.CTTC_PREAMBLE_LEN})
        del y2
        data_source = "REAL_SDR_ARCHIVE_EMFF_DATA_CACHE"
        real_rf_verified = True
        intake_summary: dict[str, Any] = {
            "status": intake_rep["status"],
            "verified_file_count": intake_rep["manifest_sha256_verification"]["verified_file_count"],
        }
    else:
        fit_recs, cal_recs, te_recs = synthesize_pluto_audit_dataset(
            n_fit_batches=20,
            n_calib_batches=10,
            n_test_batches=n_test_batches_synth,
        )
        el_pkts = synthesize_cttc_early_late_packets(n_episodes=160, snr_db=0.0, n_loops=3)
        data_source = "SYNTHETIC_REPLAY_AUDIT_NO_RAW_SDR_CACHE"
        real_rf_verified = False
        intake_summary = {
            "status": "SYNTHETIC_AUDIT_MODE",
            "reason": "EMFF_DATA_CACHE not configured locally; ran deterministic replay audit.",
            "env_emff_data_cache_set": det["env_emff_data_cache_set"],
        }

    # (a) Loop-matched pre-seal Early/Late comparison (loop_matched_preseal=True vs legacy False)
    el_results = {
        "loop_matched_d0p00": run_loop_matched_early_late_replay(
            el_pkts, reset_prob_d=0.00, loop_matched_preseal=True, preseal_loop_idx=1,
            tx_flip_mode="pre_generated_tx_rotated" if not use_real else "ram_negate_audit_only",
        ),
        "loop_matched_d0p15": run_loop_matched_early_late_replay(
            el_pkts, reset_prob_d=0.15, loop_matched_preseal=True, preseal_loop_idx=1,
            tx_flip_mode="pre_generated_tx_rotated" if not use_real else "ram_negate_audit_only",
        ),
        "loop_matched_d0p50": run_loop_matched_early_late_replay(
            el_pkts, reset_prob_d=0.50, loop_matched_preseal=True, preseal_loop_idx=1,
            tx_flip_mode="pre_generated_tx_rotated" if not use_real else "ram_negate_audit_only",
        ),
        "legacy_3loop_confound_d0p00_audit": run_loop_matched_early_late_replay(
            el_pkts, reset_prob_d=0.00, loop_matched_preseal=False, preseal_loop_idx=1,
            tx_flip_mode="ram_negate_audit_only",
        ),
    }

    # (b) Pluto L2 real-axis zero-crossing ablation
    l2_ablation = run_pluto_l2_ablation(te_recs, n_boot=n_boot)

    # (c) Full 102/102 batch ledger + 1,024 WOR + paired 102-cluster Wilcoxon (fixed q80 baseline)
    r_cal = np.array([float(r["r"]) for r in cal_recs], dtype=np.float64)
    tau_q80 = float(np.quantile(r_cal, 0.80, method="linear"))
    matched_k_full = evaluate_full_matched_k_wor_and_wilcoxon(
        [str(r["batch_id"]) for r in te_recs],
        np.array([float(r["r"]) for r in te_recs], dtype=np.float64),
        np.full(len(te_recs), tau_q80, dtype=np.float64),
        np.array([float(r["ser_p1"]) for r in te_recs], dtype=np.float64),
        np.array([float(r["ser_mrc"]) for r in te_recs], dtype=np.float64),
        np.array([int(r["fer_p1"]) for r in te_recs], dtype=np.int64),
        np.array([int(r["fer_mrc"]) for r in te_recs], dtype=np.int64),
        np.array([int(r["y05_p1"]) for r in te_recs], dtype=np.int64),
        np.array([int(r["y05_mrc"]) for r in te_recs], dtype=np.int64),
        rng_split="pb_v2_pluto_q80",
        n_random_draws=n_wor_draws,
        include_raw_wor_draws=include_raw_wor_draws,
    )

    # (d) 2x2 estimator x binning matrix
    est_matrix = evaluate_2x2_estimator_binning_matrix(fit_recs, te_recs)

    # (e) Nested 5-fold CV Pareto VoI(r) with auto-downgrade gate
    voi_result = run_nested_5fold_pareto_voi(
        te_recs,
        score_key="r",
        w_ser_prereg=VOI_W_SER_PREREG,
        w_ser_grid=VOI_W_SER_GRID,
        n_folds=5,
        n_wor_draws=n_wor_draws,
    )

    elapsed = time.perf_counter() - t0
    return _intake.sanitize_finite({
        "spec_id": SPEC_ID,
        "legacy_spec_id": LEGACY_SPEC_ID,
        "package": "research/stage21_realrf_v2",
        "DATA_SOURCE": data_source,
        "REAL_RF_VERIFIED": real_rf_verified,
        "PROVENANCE": PROVENANCE,
        "EVAL_MODE": EVAL_MODE,
        "FRESH_BENCH_STATUS": FRESH_BENCH_STATUS,
        "FRESH_SHIELDED_OTA_8_4_8_PENDING": FRESH_SHIELDED_OTA_8_4_8_PENDING,
        "STAGE21_GATE_STATUS": STAGE21_GATE_STATUS,
        "ZERO_FABRICATED_JOULES": ZERO_FABRICATED_JOULES,
        "elapsed_sec": float(elapsed),
        "intake_summary": intake_summary,
        "honest_disclosures": build_honest_disclosures(),
        "fix_a_loop_matched_preseal_early_late": el_results,
        "fix_b_pluto_l2_zero_crossing_ablation": l2_ablation,
        "fix_c_pluto_full_batch_ledger_wor_wilcoxon": matched_k_full,
        "fix_d_estimator_binning_2x2_matrix": est_matrix,
        "fix_e_nested_5fold_pareto_voi": voi_result,
    })
