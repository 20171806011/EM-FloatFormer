"""Independent Statistical & Numerical Re-Verification Engine for Paper B.

Reads ONLY archived verified repository artifacts:
  - research/stage9a/inputs.json
  - research/stage21_realrf_archive/results/stage21_o_results.json
  - research/stage20_pairformer_cpu/results/stage20c_results.json

Recomputes, cross-checks, and emits verified_paper_b_tables.json with strict
Domain 1 (real-hardware offline archive replay) vs Domain 2 (synthetic physical
operator grid) separation, exact statistical-unit accounting, matched-k
significance & archive-limitation diagnostics, exact mathematical certificates,
and 100% finite JSON output.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
from scipy.stats import binomtest, chi2_contingency, fisher_exact, norm, t as student_t, wilcoxon

SPEC_ID = "EMFF-S22-PAPER-B-v1"
UPSTREAM_CONTRACT_ID = "EMFF-S20-21-A63-v1"


def sanitize_finite(obj: Any) -> Any:
    """Recursively convert numpy types and enforce strict finiteness (no NaN/Infinity)."""
    if isinstance(obj, dict):
        return {str(k): sanitize_finite(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [sanitize_finite(v) for v in obj]
    if isinstance(obj, (np.bool_, bool)):
        return bool(obj)
    if isinstance(obj, (np.integer, int)):
        return int(obj)
    if isinstance(obj, (np.floating, float)):
        val = float(obj)
        if not math.isfinite(val):
            raise ValueError(f"Non-finite floating-point value encountered: {val!r}")
        return val
    if isinstance(obj, np.ndarray):
        return sanitize_finite(obj.tolist())
    return obj


def resolve_repo_root(repo_root: Path | str | None = None) -> Path:
    """Resolve repository root relative to this module without hardcoded host paths."""
    if repo_root is not None:
        root = Path(repo_root).resolve()
    else:
        root = Path(__file__).resolve().parents[2]
    required = [
        root / "research" / "stage9a" / "inputs.json",
        root / "research" / "stage21_realrf_archive" / "results" / "stage21_o_results.json",
        root / "research" / "stage20_pairformer_cpu" / "results" / "stage20c_results.json",
    ]
    for path in required:
        if not path.is_file():
            raise FileNotFoundError(f"Required archived artifact not found: {path.name}")
    return root


def sha256_file(path: Path) -> str:
    raw = path.read_bytes()
    if path.suffix.lower() not in {".png", ".npz", ".npy", ".pt", ".pth", ".pdf", ".gz"}:
        raw = raw.replace(b"\r\n", b"\n")
    return hashlib.sha256(raw).hexdigest()


def _phi_cdf(x: float) -> float:
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def _r22_recompute(A: float, d: float) -> dict[str, float]:
    p = _phi_cdf(-A)
    q = _phi_cdf(-4.0 * A)
    e = p + q - 2.0 * p * q
    b = 2.0 * q * (1.0 - q)
    g = 1.0 - 2.0 * e
    a_early = 0.5 * (b + e + g * d)
    b_late = e
    delta = abs(a_early - b_late)
    q_max = min(a_early + b_late, 2.0 - a_early - b_late)
    d_star = (e - b) / g
    return {
        "A": A,
        "d": d,
        "p": p,
        "q": q,
        "e": e,
        "b": b,
        "g": g,
        "a_early_risk": a_early,
        "b_late_risk": b_late,
        "delta": delta,
        "Q_frechet_max": q_max,
        "d_star_crossing": d_star,
    }


def _bh_certificate(N: int, a: float, b_prime: float, alpha: float, ceil_mstar: bool = False) -> dict[str, Any]:
    delta = abs(a - b_prime)
    q_max = min(a + b_prime, 2.0 - a - b_prime)
    L = math.log(20.0)
    raw_m = N * q_max + math.sqrt(N * L / 2.0)
    m_star = min(float(N), float(math.ceil(raw_m)) if ceil_mstar else raw_m)
    lhs = N * delta - math.sqrt(2.0 * N * q_max * L) - 4.0 * L / 3.0
    rhs = math.sqrt(2.0 * m_star * math.log(1.0 / alpha))
    return {
        "N": int(N),
        "alpha": float(alpha),
        "ceil_mstar": bool(ceil_mstar),
        "m_star": float(m_star),
        "lhs": float(lhs),
        "rhs": float(rhs),
        "margin": float(lhs - rhs),
        "certified_sufficient": bool(lhs > rhs),
    }


def verify_domain1_real_hardware(
    inputs_manifest: dict[str, Any],
    s21: dict[str, Any],
) -> dict[str, Any]:
    """Independently re-verify all Stage 21-O Real-Hardware Offline Archive statistics."""
    # ------------------------------------------------------------------
    # 1. Provenance & Gate Guardrails
    # ------------------------------------------------------------------
    assert s21["PROVENANCE"] == "HISTORICAL_OFFLINE_ARCHIVE"
    assert s21["EVAL_MODE"] == "ARCHIVE_REPLAY"
    assert s21["FRESH_BENCH_STATUS"] == "FRESH_SHIELDED_OTA_8_4_8_PENDING"
    assert s21["STAGE21_GATE_STATUS"] == "BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS"
    assert s21["ZERO_FABRICATED_JOULES"] is True

    part1 = s21["part1_archive_intake_sec7"]
    m_ver = part1["manifest_sha256_verification"]
    fix = part1["fixture_checks"]
    assert part1["status"] == "INTAKE_PASSED"
    assert m_ver["all_30_files_verified"] is True
    assert fix["all_passed"] is True
    assert fix["zero_ofdm_contamination"] is True

    # Cross-check 30/30 files between stage9a/inputs.json and stage21_o_results.json
    manifest_files = {str(f["name"]): f for f in inputs_manifest["files"]}
    verified_files = {str(f["relative_path"]): f for f in m_ver["files"]}
    assert len(manifest_files) == 30
    assert set(manifest_files.keys()) == set(verified_files.keys())

    recomputed_bytes = 0
    cttc_file1_bytes = 0
    cttc_file2_bytes = 0
    cttc_config_bytes = 0
    cttc_source_bytes = 0
    pluto_bytes = 0
    ofdm_excluded_bytes = 0

    for rel, m_entry in manifest_files.items():
        v_entry = verified_files[rel]
        assert int(m_entry["bytes"]) == int(v_entry["bytes"]), f"Byte mismatch on {rel}"
        assert str(m_entry["sha256"]) == str(v_entry["sha256"]), f"SHA-256 mismatch on {rel}"
        assert v_entry["sha256_verified"] is True
        assert v_entry["manifest_match"] is True
        b = int(m_entry["bytes"])
        recomputed_bytes += b
        if rel.endswith("file_1.dat"):
            cttc_file1_bytes += b
        elif rel.endswith("file_2.dat"):
            cttc_file2_bytes += b
        elif rel.endswith("config.txt"):
            cttc_config_bytes += b
        elif rel == "cttc/work/sources/source_QPSK.dat":
            cttc_source_bytes += b
        elif rel == "pluto/QPSKlink.mat":
            pluto_bytes += b
        elif rel.startswith("ofdm/"):
            ofdm_excluded_bytes += b

    assert recomputed_bytes == int(m_ver["total_verified_bytes"]) == 4_019_724_575

    # Complex entry count exact recomputation
    # CTTC: each file_1.dat and file_2.dat is <c8 (8 bytes/complex entry)
    assert cttc_file1_bytes % 8 == 0 and cttc_file2_bytes % 8 == 0
    cttc_f1_entries = cttc_file1_bytes // 8
    cttc_f2_entries = cttc_file2_bytes // 8
    cttc_total_entries = cttc_f1_entries + cttc_f2_entries
    pluto_shape = fix["pluto_archive_fixture"]["rx_shape"]
    pluto_entries = int(pluto_shape[0]) * int(pluto_shape[1])
    combined_entries = pluto_entries + cttc_total_entries

    archived_counts = fix["exact_complex_entry_counts"]
    assert pluto_entries == archived_counts["pluto_complex128_entries"] == 53_645_760
    assert cttc_f1_entries == archived_counts["cttc_file1_complex64_entries"] == 198_017_172
    assert cttc_f2_entries == archived_counts["cttc_file2_complex64_entries"] == 198_017_172
    assert cttc_total_entries == archived_counts["cttc_total_complex64_entries"] == 396_034_344
    assert combined_entries == archived_counts["combined_total_complex_entries"] == 449_680_104

    manifest_and_units = {
        "provenance": s21["PROVENANCE"],
        "eval_mode": s21["EVAL_MODE"],
        "is_blind": False,
        "fresh_bench_status": s21["FRESH_BENCH_STATUS"],
        "stage21_gate_status": s21["STAGE21_GATE_STATUS"],
        "zero_fabricated_joules": s21["ZERO_FABRICATED_JOULES"],
        "manifest_file_count_verified": 30,
        "manifest_total_bytes_exact": recomputed_bytes,
        "byte_breakdown": {
            "cttc_file1_bytes": cttc_file1_bytes,
            "cttc_file2_bytes": cttc_file2_bytes,
            "cttc_config_bytes": cttc_config_bytes,
            "cttc_source_bytes": cttc_source_bytes,
            "pluto_mat_bytes": pluto_bytes,
            "ofdm_verified_but_excluded_bytes": ofdm_excluded_bytes,
        },
        "summary_rounding_reconciliation_note": (
            "Exact sum of all 30 manifest files in research/stage9a/inputs.json and "
            "stage21_o_results.json is 4,019,724,575 bytes; an informal summary table "
            "rounded this figure to 4,019,724,800 bytes (+225 bytes). Paper B reports "
            "the exact cryptographic manifest sum 4,019,724,575 bytes."
        ),
        "zero_ofdm_contamination": True,
        "sources": m_ver["sources"],
        "complex_entry_counts": {
            "pluto_rx_shape": pluto_shape,
            "pluto_rx_dtype": fix["pluto_archive_fixture"]["rx_dtype"],
            "pluto_rx_not_assumed_raw_adc": True,
            "pluto_complex128_entries": pluto_entries,
            "cttc_file1_complex64_entries": cttc_f1_entries,
            "cttc_file2_complex64_entries": cttc_f2_entries,
            "cttc_total_complex64_entries": cttc_total_entries,
            "combined_total_complex_entries": combined_entries,
            "why_not_independent_samples": [
                "CTTC duplicates each recording into pre-RRC file_1.dat (198,017,172 entries) and post-RRC file_2.dat (198,017,172 entries) at 4 sps with root-raised-cosine inter-symbol correlation and shared per-capture carrier/LO environment across only 9 hardware captures.",
                "Pluto QPSKlink.mat stores [7560 x 7096] complex128 entries at 20 sps over 3 periodic frame repetitions (lag-2520 correlation >= 0.9986) organized in 20-column AD9363 hardware batches, and is pre-filtered complex128 rather than raw ADC integers.",
                "Therefore 449,680,104 is an archive inventory count of oversampled/filtered complex entries, NEVER an effective statistical sample size N.",
            ],
        },
        "effective_statistical_units": {
            "cttc_capture_clusters": 9,
            "cttc_test_pairs": 2124,
            "cttc_pairs_per_capture": 236,
            "cttc_non_reused_loop_pairs_per_capture": 4,
            "cttc_disjoint_tx_windows_per_loop_pair": 59,
            "cttc_payload_symbols_per_packet": 240,
            "cttc_offline_reference_symbols_per_packet": 16,
            "pluto_test_batches_20col": 102,
            "pluto_test_columns": 2040,
            "pluto_fit_batches_20col": 200,
            "pluto_calib_batches_20col": 50,
            "pluto_payload_symbols_per_column": 100,
            "pluto_barker_header_symbols": 26,
        },
        "format_fixtures": {
            "all_passed": True,
            "pluto_axis0_lag2520_corr_min": fix["pluto_archive_fixture"]["axis0_periodic_lag2520_corr_min"],
            "pluto_fixture_16col_min_barker_corr": fix["pluto_archive_fixture"]["fixture_16col_min_barker_corr"],
            "pluto_fixture_16col_max_payload_ser": fix["pluto_archive_fixture"]["fixture_16col_max_payload_ser"],
            "cttc_odd_bit_alignment_captures": [
                c["capture_id"] for c in fix["cttc_archive_fixtures"] if c["is_odd_alignment"]
            ],
            "cttc_min_declared_to_flipped_align_ratio": min(
                c["declared_align_cfo_inv_match"] / c["flipped_align_cfo_inv_match"]
                for c in fix["cttc_archive_fixtures"]
            ),
            "cttc_max_declared_to_flipped_align_ratio": max(
                c["declared_align_cfo_inv_match"] / c["flipped_align_cfo_inv_match"]
                for c in fix["cttc_archive_fixtures"]
            ),
        },
    }

    # ------------------------------------------------------------------
    # 2. CTTC 9-Fold Cyclic LOCO (O-reproduction vs O-corrected)
    # ------------------------------------------------------------------
    part2 = s21["part2_o_tables_and_antishortcut_sec7_sec82"]
    o_repro = part2["o_reproduction_m2_ledger"]
    cttc_corr = part2["o_corrected_sec7"]["cttc_x310_9fold_cyclic_loco"]
    assert o_repro["IS_BLIND"] is False
    assert cttc_corr["IS_BLIND"] is False

    folds = cttc_corr["per_fold_9capture_loco"]
    assert len(folds) == 9
    n_test_sum = sum(int(f["n_test"]) for f in folds)
    assert n_test_sum == int(cttc_corr["protocol_geometry"]["n_test_packets_total"]) == 2124

    # Independently recompute pooled quantities from per-fold rows
    recomp_cov = sum(f["n_test"] * f["test_effective_coverage_p1"] for f in folds) / n_test_sum
    recomp_ser_p1 = sum(f["n_test"] * f["test_ser_p1"] for f in folds) / n_test_sum
    recomp_fer_p1 = sum(f["n_test"] * f["test_fer_p1"] for f in folds) / n_test_sum
    recomp_y05_p1 = sum(f["n_test"] * f["test_y_ser_ge_0p05_rate"] for f in folds) / n_test_sum
    recomp_k_total = sum(int(f["test_actual_k_triggered"]) for f in folds)
    recomp_trig_rate = recomp_k_total / n_test_sum

    cttc_mk = cttc_corr["matched_k_billing_controls"]
    assert abs(recomp_cov - cttc_corr["protocol_geometry"]["effective_coverage_p1"]) < 1e-12
    assert abs(recomp_ser_p1 - cttc_mk["arms"]["NO_READ"]["ser"]) < 1e-12
    assert abs(recomp_fer_p1 - cttc_mk["arms"]["NO_READ"]["fer"]) < 1e-12
    assert abs(recomp_y05_p1 - cttc_mk["arms"]["NO_READ"]["y_ser_ge_0p05"]) < 1e-12
    assert recomp_k_total == int(cttc_mk["total_billed_reads_k"]) == 1416
    assert abs(recomp_trig_rate - cttc_mk["overall_trigger_rate"]) < 1e-12

    # Independently verify pooled matched-k SER from the 9 per-group rows
    cttc_groups = cttc_mk["per_group_matched_k_ledger"]
    assert len(cttc_groups) == 9
    recomp_wilson_ser = sum(g["n_items"] * g["wilson_replay_ser"] for g in cttc_groups) / n_test_sum
    assert abs(recomp_wilson_ser - cttc_mk["arms"]["WILSON_REPLAY"]["ser"]) < 1e-12

    pooled = cttc_corr["pooled_and_per_freq_metrics"]
    ece_ratio_cttc = pooled["dd_evm"]["overall_ece_10bin_ser_ge_0p05"] / pooled["r"]["overall_ece_10bin_ser_ge_0p05"]
    brier_ratio_cttc = pooled["dd_evm"]["overall_brier_ser_ge_0p05"] / pooled["r"]["overall_brier_ser_ge_0p05"]

    fold4 = folds[4]
    assert fold4["test_capture_id"] == "f708_snr10_QPSK"
    f708_fer_r = float(fold4["scores"]["r"]["auroc_fer"])
    f708_fer_evm = float(fold4["scores"]["dd_evm"]["auroc_fer"])
    f708_fer_gain_pp = (f708_fer_r - f708_fer_evm) * 100.0
    f708_y05_r = float(fold4["scores"]["r"]["auroc_ser_ge_0p05"])
    f708_y05_evm = float(fold4["scores"]["dd_evm"]["auroc_ser_ge_0p05"])
    f708_y05_gain_pp = (f708_y05_r - f708_y05_evm) * 100.0

    cttc_saturated_100pct_folds = [f["test_capture_id"] for f in folds if f["test_actual_k_triggered"] == f["n_test"]]
    cttc_saturated_0pct_folds = [f["test_capture_id"] for f in folds if f["test_actual_k_triggered"] == 0]
    assert len(cttc_saturated_100pct_folds) == 6
    assert len(cttc_saturated_0pct_folds) == 3

    o_repro_caveats = [
        (
            f"{c[:-1]} (M2 original reported k=297; Stage 21-O O-reproduction triggers k=294 vs nominal random k=292)."
            if "k=297" in c and c.endswith(".")
            else (
                f"{c} (M2 original reported k=297; Stage 21-O O-reproduction triggers k=294 vs nominal random k=292)"
                if "k=297" in c
                else c
            )
        )
        for c in o_repro["historical_replay_caveats"]
    ]

    cttc_summary = {
        "o_reproduction_m2": {
            "n_test_packets": int(o_repro["cttc_m2_replay"]["n_test_packets"]),
            "pooled_ser_p1": float(o_repro["cttc_m2_replay"]["pooled_ser_p1"]),
            "pooled_fer_p1": float(o_repro["cttc_m2_replay"]["pooled_fer_p1"]),
            "auroc_ser_ge_0p05_dd_unit": float(o_repro["cttc_m2_replay"]["ser_ge_5pct_auroc_dd_unit"]),
            "auroc_ser_ge_0p05_dd_evm": float(o_repro["cttc_m2_replay"]["ser_ge_5pct_auroc_dd_evm"]),
            "auroc_fer_dd_unit": float(o_repro["cttc_m2_replay"]["fer_auroc_dd_unit"]),
            "f708_snr10_fer_dd_unit": float(o_repro["cttc_m2_replay"]["f708_snr10_within_capture_fer_auroc_dd_unit"]),
            "f708_snr10_fer_dd_evm": float(o_repro["cttc_m2_replay"]["f708_snr10_within_capture_fer_auroc_dd_evm"]),
            "pow0_b4_amp_shortcut_fer": float(o_repro["cttc_m2_replay"]["fer_auroc_pow0_b4_amp_shortcut"]),
            "pow0_b4_unit_control_fer": float(o_repro["cttc_m2_replay"]["fer_auroc_pow0_b4_unit_control"]),
            "powr_b4_unit_control_fer": float(o_repro["cttc_m2_replay"]["fer_auroc_powr_b4_unit_control"]),
            "nominal_20pct_actual_k": int(o_repro["cttc_m2_replay"]["nominal_20pct_m2_replay_ledger"]["actual_k_triggered"]),
            "nominal_20pct_random_k": int(o_repro["cttc_m2_replay"]["nominal_20pct_m2_replay_ledger"]["m2_random_nominal_k"]),
            "caveats": o_repro_caveats,
        },
        "o_corrected_9fold_loco": {
            "n_test_pairs": n_test_sum,
            "n_capture_clusters": 9,
            "effective_coverage_p1": recomp_cov,
            "pooled_ser_p1_no_read": recomp_ser_p1,
            "pooled_fer_p1_no_read": recomp_fer_p1,
            "pooled_y05_p1_no_read": recomp_y05_p1,
            "wilson_identity_max_err": float(cttc_corr["protocol_geometry"]["wilson_identity_max_err"]),
            "pooled_scores": pooled,
            "ece_ratio_dd_evm_over_r": ece_ratio_cttc,
            "brier_ratio_dd_evm_over_r": brier_ratio_cttc,
            "f708_snr10_within_capture_beat_spur": {
                "capture_id": "f708_snr10_QPSK",
                "fold_index": 4,
                "n_test": int(fold4["n_test"]),
                "test_ser_p1": float(fold4["test_ser_p1"]),
                "test_fer_p1": float(fold4["test_fer_p1"]),
                "test_y05_rate": float(fold4["test_y_ser_ge_0p05_rate"]),
                "r_auroc_fer": f708_fer_r,
                "dd_evm_auroc_fer": f708_fer_evm,
                "fer_auroc_gain_pp": f708_fer_gain_pp,
                "r_auroc_ser_ge_0p05": f708_y05_r,
                "dd_evm_auroc_ser_ge_0p05": f708_y05_evm,
                "ser_ge_0p05_auroc_gain_pp": f708_y05_gain_pp,
                "all_scores": fold4["scores"],
            },
            "per_fold_table": [
                {
                    "fold_index": int(f["fold_index"]),
                    "test_capture_id": str(f["test_capture_id"]),
                    "calib_capture_id": str(f["calib_capture_id"]),
                    "n_test": int(f["n_test"]),
                    "calib_q80_threshold_r": float(f["calib_q80_threshold_r"]),
                    "actual_k_triggered": int(f["test_actual_k_triggered"]),
                    "trigger_rate": float(f["test_actual_k_triggered"] / f["n_test"]),
                    "effective_coverage_p1": float(f["test_effective_coverage_p1"]),
                    "test_ser_p1": float(f["test_ser_p1"]),
                    "test_fer_p1": float(f["test_fer_p1"]),
                    "test_y05_rate": float(f["test_y_ser_ge_0p05_rate"]),
                    "r_auroc_ser05": f["scores"]["r"]["auroc_ser_ge_0p05"],
                    "r_auroc_fer": f["scores"]["r"]["auroc_fer"],
                    "dd_evm_auroc_fer": f["scores"]["dd_evm"]["auroc_fer"],
                    "r_ece_10bin": float(f["scores"]["r"]["ece_10bin_ser_ge_0p05"]),
                    "dd_evm_ece_10bin": float(f["scores"]["dd_evm"]["ece_10bin_ser_ge_0p05"]),
                }
                for f in folds
            ],
            "cross_capture_calibration_saturation_audit": {
                "total_billed_reads_k": recomp_k_total,
                "overall_trigger_rate": recomp_trig_rate,
                "folds_at_100pct_trigger": cttc_saturated_100pct_folds,
                "folds_at_0pct_trigger": cttc_saturated_0pct_folds,
                "all_matched_k_arms_identical": bool(
                    abs(cttc_mk["arms"]["WILSON_REPLAY"]["ser"] - cttc_mk["arms"]["FIXED_FIRST_K"]["ser"]) < 1e-12
                    and abs(cttc_mk["arms"]["WILSON_REPLAY"]["ser"] - cttc_mk["arms"]["RANDOM_WOR_1024"]["ser_mean"]) < 1e-12
                    and abs(cttc_mk["arms"]["WILSON_REPLAY"]["ser"] - cttc_mk["arms"]["HINDSIGHT_TRUE_GAIN_UPPER_BOUND"]["ser_upper_bound"]) < 1e-12
                ),
                "no_read_ser": float(cttc_mk["arms"]["NO_READ"]["ser"]),
                "saturated_matched_k_ser": float(cttc_mk["arms"]["WILSON_REPLAY"]["ser"]),
                "no_read_fer": float(cttc_mk["arms"]["NO_READ"]["fer"]),
                "saturated_matched_k_fer": float(cttc_mk["arms"]["WILSON_REPLAY"]["fer"]),
                "diagnosis": (
                    "Under single-capture cyclic calibration calib=(c+1)%9 ordered by (freq_asc, snr_asc), "
                    "every snr0/snr10 capture is calibrated against a higher-SNR capture (yielding tau_c << test r "
                    "and k=236/236=100% triggers), while every snr20 capture is calibrated against a lower-SNR snr0 "
                    "capture (yielding tau_c >> test r and k=0/236=0% triggers). Thus matched-k replay saturates at "
                    "66.67% total reads with zero within-capture selection contrast—confirming that cross-SNR ranking "
                    "must never be conflated with within-session calibrated trigger utility."
                ),
            },
        },
    }

    # ------------------------------------------------------------------
    # 3. PlutoSDR Natural vs Calibrated Stress + Deep Matched-k Audit
    # ------------------------------------------------------------------
    pluto_corr = part2["o_corrected_sec7"]["pluto_850_20col_clustered"]
    pluto_nat = pluto_corr["natural_unmodified_table"]
    pluto_str = pluto_corr["calibrated_stress_table"]
    assert pluto_nat["test_auroc_ser_ge_0p05"] == "NA"
    assert pluto_nat["test_auroc_fer"] == "NA"
    assert pluto_str["strictly_separated_from_natural"] is True

    p_scores = pluto_str["scores"]
    ece_ratio_pluto = p_scores["dd_evm"]["ece_10bin_ser_ge_0p05"] / p_scores["r"]["ece_10bin_ser_ge_0p05"]
    pmk = pluto_str["matched_k_billing_controls"]
    arms = pmk["arms"]

    ser_nr = float(arms["NO_READ"]["ser"])
    ser_w = float(arms["WILSON_REPLAY"]["ser"])
    ser_fix = float(arms["FIXED_FIRST_K"]["ser"])
    ser_wor_mean = float(arms["RANDOM_WOR_1024"]["ser_mean"])
    ser_wor_std = float(arms["RANDOM_WOR_1024"]["ser_std"])
    ser_wor_lo, ser_wor_hi = [float(x) for x in arms["RANDOM_WOR_1024"]["ser_q025_q975"]]
    ser_hind = float(arms["HINDSIGHT_TRUE_GAIN_UPPER_BOUND"]["ser_upper_bound"])

    fer_nr = float(arms["NO_READ"]["fer"])
    fer_w = float(arms["WILSON_REPLAY"]["fer"])
    fer_fix = float(arms["FIXED_FIRST_K"]["fer"])
    fer_wor_mean = float(arms["RANDOM_WOR_1024"]["fer_mean"])
    fer_wor_lo, fer_wor_hi = [float(x) for x in arms["RANDOM_WOR_1024"]["fer_q025_q975"]]
    fer_hind = float(arms["HINDSIGHT_TRUE_GAIN_UPPER_BOUND"]["fer_upper_bound"])

    y05_nr = float(arms["NO_READ"]["y_ser_ge_0p05"])
    y05_w = float(arms["WILSON_REPLAY"]["y_ser_ge_0p05"])
    y05_fix = float(arms["FIXED_FIRST_K"]["y_ser_ge_0p05"])
    y05_wor_mean = float(arms["RANDOM_WOR_1024"]["y_ser_ge_0p05_mean"])
    y05_wor_lo, y05_wor_hi = [float(x) for x in arms["RANDOM_WOR_1024"]["y_ser_ge_0p05_q025_q975"]]
    y05_hind = float(arms["HINDSIGHT_TRUE_GAIN_UPPER_BOUND"]["y_ser_ge_0p05_upper_bound"])

    diff_wor_vs_w_pp = (ser_wor_mean - ser_w) * 100.0
    diff_fix_vs_w_pp = (ser_fix - ser_w) * 100.0
    diff_nr_vs_w_pp = (ser_nr - ser_w) * 100.0
    diff_nr_vs_hind_pp = (ser_nr - ser_hind) * 100.0
    hindsight_gain_capture_wilson_pct = 100.0 * (ser_nr - ser_w) / (ser_nr - ser_hind)
    hindsight_gain_capture_wor_pct = 100.0 * (ser_nr - ser_wor_mean) / (ser_nr - ser_hind)

    # Exact aggregate significance bounds from archived RANDOM_WOR_1024 moments
    z_wor = (ser_w - ser_wor_mean) / ser_wor_std  # negative => WILSON SER lower than WOR
    cantelli_one_sided_upper_p = 1.0 / (1.0 + z_wor * z_wor)
    sigma_below_q025 = (ser_wor_lo - ser_w) / ser_wor_std
    # Parametric normal-CLT approximation to sum of 102 independent hypergeometric batch averages
    normal_clt_one_sided_p = float(norm.cdf(z_wor))
    normal_clt_two_sided_p = float(2.0 * norm.cdf(z_wor))
    mc_1024_min_empirical_p = 1.0 / (int(arms["RANDOM_WOR_1024"]["n_draws"]) + 1)

    # Exact cluster-level statistics on the 10 archived boundary 20-column batches
    sample_batches = pmk["per_group_matched_k_ledger_sample"]
    n_sample_batches = len(sample_batches)
    assert n_sample_batches == 10
    assert int(pmk["per_group_matched_k_ledger_count"]) == 102

    deltas_wor_minus_w = np.array(
        [float(b["random_wor_1024_ser_mean"]) - float(b["wilson_replay_ser"]) for b in sample_batches],
        dtype=np.float64,
    )
    deltas_fix_minus_w = np.array(
        [float(b["fixed_first_k_ser"]) - float(b["wilson_replay_ser"]) for b in sample_batches],
        dtype=np.float64,
    )
    wins_vs_wor = int(np.sum(deltas_wor_minus_w > 0.0))
    wins_vs_fix = int(np.sum(deltas_fix_minus_w > 0.0))

    sign_p_wor_2s = float(binomtest(wins_vs_wor, n_sample_batches, 0.5, alternative="two-sided").pvalue)
    sign_p_wor_1s = float(binomtest(wins_vs_wor, n_sample_batches, 0.5, alternative="greater").pvalue)
    wilcox_wor = wilcoxon(deltas_wor_minus_w, alternative="two-sided", method="exact")
    wilcox_wor_1s = wilcoxon(deltas_wor_minus_w, alternative="greater", method="exact")

    mean_d_wor = float(np.mean(deltas_wor_minus_w))
    sd_d_wor = float(np.std(deltas_wor_minus_w, ddof=1))
    se_d_wor = sd_d_wor / math.sqrt(n_sample_batches)
    t_stat_wor = mean_d_wor / se_d_wor
    t_p_wor_2s = float(2.0 * student_t.sf(abs(t_stat_wor), df=n_sample_batches - 1))
    t_crit_95 = float(student_t.ppf(0.975, df=n_sample_batches - 1))
    ci95_d_wor = [mean_d_wor - t_crit_95 * se_d_wor, mean_d_wor + t_crit_95 * se_d_wor]

    sign_p_fix_2s = float(binomtest(wins_vs_fix, n_sample_batches, 0.5, alternative="two-sided").pvalue)
    wilcox_fix = wilcoxon(deltas_fix_minus_w, alternative="two-sided", method="exact")
    mean_d_fix = float(np.mean(deltas_fix_minus_w))
    sd_d_fix = float(np.std(deltas_fix_minus_w, ddof=1))
    se_d_fix = sd_d_fix / math.sqrt(n_sample_batches)
    t_stat_fix = mean_d_fix / se_d_fix
    t_p_fix_2s = float(2.0 * student_t.sf(abs(t_stat_fix), df=n_sample_batches - 1))

    pluto_summary = {
        "natural_unmodified": {
            "n_test_columns": int(pluto_nat["n_test"]),
            "n_test_batches": int(pluto_nat["splits_0based_20col_batches"]["test"][2]),
            "effective_coverage_p1": float(pluto_nat["test_effective_coverage_p1"]),
            "ser_p1": float(pluto_nat["test_ser_p1"]),
            "fer_p1": float(pluto_nat["test_fer_p1"]),
            "auroc_ser_ge_0p05": pluto_nat["test_auroc_ser_ge_0p05"],
            "auroc_fer": pluto_nat["test_auroc_fer"],
            "top25pct_evm_diagnostic_auroc": float(pluto_nat["test_top25pct_evm_diagnostic_auroc"]),
        },
        "calibrated_stress": {
            "n_fit": int(pluto_str["n_fit"]),
            "n_calib": int(pluto_str["n_calib"]),
            "n_test_columns": int(pluto_str["n_test"]),
            "n_test_batches": int(pluto_str["n_test_20col_batches"]),
            "calib_q80_threshold_r": float(pluto_str["calib_q80_threshold_r"]),
            "effective_coverage_p1": float(pluto_str["test_effective_coverage_p1"]),
            "test_ser_p1": float(pluto_str["test_ser_p1"]),
            "test_fer_p1": float(pluto_str["test_fer_p1"]),
            "test_y05_rate": float(pluto_str["test_y_ser_ge_0p05_rate"]),
            "scores": p_scores,
            "ece_ratio_dd_evm_over_r": ece_ratio_pluto,
        },
        "matched_k_significance_audit": {
            "n_groups_total": int(pmk["n_groups"]),
            "n_total_columns": int(pmk["n_total_items"]),
            "total_billed_reads_k": int(pmk["total_billed_reads_k"]),
            "overall_trigger_rate": float(pmk["overall_trigger_rate"]),
            "exact_k_matched_across_all_controls": bool(pmk["exact_k_matched_across_all_controls"]),
            "arms_summary": {
                "NO_READ": {"ser": ser_nr, "fer": fer_nr, "y_ser_ge_0p05": y05_nr},
                "WILSON_REPLAY": {"ser": ser_w, "fer": fer_w, "y_ser_ge_0p05": y05_w},
                "FIXED_FIRST_K": {"ser": ser_fix, "fer": fer_fix, "y_ser_ge_0p05": y05_fix},
                "RANDOM_WOR_1024": {
                    "n_draws": int(arms["RANDOM_WOR_1024"]["n_draws"]),
                    "ser_mean": ser_wor_mean,
                    "ser_std": ser_wor_std,
                    "ser_q025_q975": [ser_wor_lo, ser_wor_hi],
                    "fer_mean": fer_wor_mean,
                    "fer_q025_q975": [fer_wor_lo, fer_wor_hi],
                    "y_ser_ge_0p05_mean": y05_wor_mean,
                    "y_ser_ge_0p05_q025_q975": [y05_wor_lo, y05_wor_hi],
                },
                "HINDSIGHT_TRUE_GAIN_UPPER_BOUND": {
                    "ser_upper_bound": ser_hind,
                    "fer_upper_bound": fer_hind,
                    "y_ser_ge_0p05_upper_bound": y05_hind,
                },
            },
            "ser_point_contrasts_pp": {
                "random_wor_minus_wilson_pp": diff_wor_vs_w_pp,
                "fixed_first_k_minus_wilson_pp": diff_fix_vs_w_pp,
                "no_read_minus_wilson_pp": diff_nr_vs_w_pp,
                "no_read_minus_hindsight_pp": diff_nr_vs_hind_pp,
                "wilson_minus_hindsight_gap_pp": (ser_w - ser_hind) * 100.0,
                "hindsight_ser_gain_captured_by_wilson_pct": hindsight_gain_capture_wilson_pct,
                "hindsight_ser_gain_captured_by_random_wor_pct": hindsight_gain_capture_wor_pct,
            },
            "aggregate_102batch_wor_significance": {
                "z_score_vs_wor_null": z_wor,
                "abs_z_score": abs(z_wor),
                "sigma_below_wor_q025": sigma_below_q025,
                "cantelli_distribution_free_one_sided_p_upper_bound": cantelli_one_sided_upper_p,
                "normal_clt_one_sided_p_approx": normal_clt_one_sided_p,
                "normal_clt_two_sided_p_approx": normal_clt_two_sided_p,
                "mc_1024_discrete_resolution_floor": mc_1024_min_empirical_p,
                "below_archived_q025": bool(ser_w < ser_wor_lo),
            },
            "archived_10batch_boundary_cluster_tests": {
                "n_archived_batches": n_sample_batches,
                "batch_ids": [str(b["group_id"]) for b in sample_batches],
                "vs_random_wor_1024": {
                    "wilson_wins_count": wins_vs_wor,
                    "mean_ser_reduction_pp": mean_d_wor * 100.0,
                    "sd_ser_reduction_pp": sd_d_wor * 100.0,
                    "ci95_ser_reduction_pp": [ci95_d_wor[0] * 100.0, ci95_d_wor[1] * 100.0],
                    "min_batch_reduction_pp": float(np.min(deltas_wor_minus_w)) * 100.0,
                    "max_batch_reduction_pp": float(np.max(deltas_wor_minus_w)) * 100.0,
                    "exact_sign_test_two_sided_p": sign_p_wor_2s,
                    "exact_sign_test_one_sided_p": sign_p_wor_1s,
                    "exact_wilcoxon_stat": float(wilcox_wor.statistic),
                    "exact_wilcoxon_two_sided_p": float(wilcox_wor.pvalue),
                    "exact_wilcoxon_one_sided_p": float(wilcox_wor_1s.pvalue),
                    "paired_t_stat_df9": t_stat_wor,
                    "paired_t_two_sided_p": t_p_wor_2s,
                },
                "vs_fixed_first_k": {
                    "wilson_wins_count": wins_vs_fix,
                    "mean_ser_reduction_pp": mean_d_fix * 100.0,
                    "sd_ser_reduction_pp": sd_d_fix * 100.0,
                    "exact_sign_test_two_sided_p": sign_p_fix_2s,
                    "exact_wilcoxon_stat": float(wilcox_fix.statistic),
                    "exact_wilcoxon_two_sided_p": float(wilcox_fix.pvalue),
                    "paired_t_stat_df9": t_stat_fix,
                    "paired_t_two_sided_p": t_p_fix_2s,
                },
            },
            "honest_ser_vs_fer_triage_finding": {
                "wilson_minus_wor_fer_pp": (fer_w - fer_wor_mean) * 100.0,
                "wilson_minus_wor_y05_pp": (y05_w - y05_wor_mean) * 100.0,
                "wilson_beats_wor_on_ser": bool(ser_w < ser_wor_mean),
                "wilson_beats_wor_on_fer": bool(fer_w < fer_wor_mean),
                "wilson_beats_wor_on_y05": bool(y05_w < y05_wor_mean),
                "mechanistic_explanation": (
                    "Highest-risk tail triggering (top-q80 Wilson r) concentrates k=474 reads on the "
                    "severest frames (e.g. -2 dB AWGN), maximizing continuous symbol-error recovery "
                    "(-1.5024 pp SER vs RANDOM_WOR_1024, capturing 59.93% of hindsight SER gain) while "
                    "leaving those heavily degraded frames above binary SER>=0.05 / FER=1 after 2-copy MRC. "
                    "Random WOR distributes reads across moderate-SNR borderline frames where a 3 dB MRC "
                    "gain flips binary FER=1->0. Optimizing binary FER/threshold utility therefore requires "
                    "marginal-gain (uplift) targeting rather than monotone risk-tail ordering."
                ),
            },
            "archive_support_and_limitations": {
                "supported_directly_from_archive": [
                    "Exact matched-k aggregate SER/FER/y05 across all 102 test batches (2,040 columns, k=474) for all 5 arms.",
                    "Distribution-free Cantelli one-sided upper bound (p <= 0.005739) and normal-CLT z=-13.163 from archived RANDOM_WOR_1024 moments (mean=0.181838, std=0.001141, q025=0.179533).",
                    "Exact non-parametric sign test (10/10, p=0.001953), exact Wilcoxon signed-rank test (p=0.001953), and paired t-test across the 10 archived boundary 20-column batches (first 5 + last 5).",
                ],
                "limited_by_archive_compact_serialization": [
                    "The raw 1,024-element RANDOM_WOR draw array was summarized into (mean, std, q025, q975) rather than serialized verbatim, so exact empirical tail rank counting (c+1)/1025 cannot be verified solely from JSON (only c <= 25 from q025 and Cantelli upper bound <= 0.00574).",
                    "Only 10 of 102 per-batch ledger rows (first 5 and last 5 batches) were serialized in per_group_matched_k_ledger_sample; a full 102-cluster paired Wilcoxon/t-test requires either local re-execution on the 4 GB SDR archive or archiving all 102 rows.",
                ],
            },
        },
    }

    # ------------------------------------------------------------------
    # 4. Two-Level Anti-Shortcut Audit (Headline Methodological Contribution)
    # ------------------------------------------------------------------
    anti = part2["two_level_anti_shortcut_audit_sec82"]
    anti_rows: list[dict[str, Any]] = []
    for corpus_key, corpus_label in (("cttc_x310", "CTTC_X310"), ("pluto_850_stress", "PLUTO_850_STRESS")):
        cblk = anti[corpus_key]
        for tkey, tlabel in (("ser_ge_0p05", "SER>=0.05"), ("fer", "FER")):
            tblk = cblk[tkey]
            l1 = tblk["level1_fixed_window_operator_entry"]
            l2 = tblk["level2_raw_iq_full_sec82_receiver"]
            l2d = tblk.get("level2_diagnostic_phase_pure_receiver")
            assert l1["level1_pass"] is True
            assert l1["zero_phase_dd_unit"]["auroc"] == 0.5
            assert l1["zero_phase_b4_unit_auroc"] == 0.5
            assert l2["level2_pass"] is False
            assert tblk["two_level_literal_sec82_certified"] is False
            row = {
                "corpus": corpus_label,
                "target": tlabel,
                "n_clusters": int(l1["zero_phase_dd_unit"]["n_clusters"]),
                "n_pos": int(l1["zero_phase_dd_unit"]["n_pos"]),
                "n_neg": int(l1["zero_phase_dd_unit"]["n_neg"]),
                "n_boot": int(l1["zero_phase_dd_unit"]["n_boot"]),
                "level1_zero_phase_dd_auroc": float(l1["zero_phase_dd_unit"]["auroc"]),
                "level1_zero_phase_b4_auroc": float(l1["zero_phase_b4_unit_auroc"]),
                "level1_amp_shortcut_positive_check_auroc": float(l1["zero_phase_amp_shortcut_positive_check_auroc"]),
                "level1_rand_phase_dd_auroc": float(l1["rand_phase_dd_unit"]["auroc"]),
                "level1_rand_phase_dd_ci95": [
                    float(l1["rand_phase_dd_unit"]["ci95_lo"]),
                    float(l1["rand_phase_dd_unit"]["ci95_hi"]),
                ],
                "level1_pass": bool(l1["level1_pass"]),
                "level2_literal_zero_phase_dd_auroc": float(l2["zero_phase_dd_unit"]["auroc"]),
                "level2_literal_zero_phase_dd_ci95": [
                    float(l2["zero_phase_dd_unit"]["ci95_lo"]),
                    float(l2["zero_phase_dd_unit"]["ci95_hi"]),
                ],
                "level2_literal_zero_phase_covers_0p5": bool(l2["zero_phase_dd_unit"]["covers_0p5"]),
                "level2_literal_zero_phase_coverage": float(l2["zero_phase_effective_coverage"]),
                "level2_literal_rand_phase_dd_auroc": float(l2["rand_phase_dd_unit"]["auroc"]),
                "level2_literal_rand_phase_coverage": float(l2["rand_phase_effective_coverage"]),
                "level2_literal_pass": bool(l2["level2_pass"]),
                "fail_closed_root_cause": str(l2["fail_closed_root_cause_note"]),
                "level2_phase_pure_zero_phase_dd_auroc": (
                    float(l2d["zero_phase_dd_unit"]["auroc"]) if l2d is not None else None
                ),
                "level2_phase_pure_zero_phase_b4_auroc": (
                    float(l2d["zero_phase_b4_unit_auroc"]) if l2d is not None else None
                ),
                "level2_phase_pure_zero_phase_coverage": (
                    float(l2d["zero_phase_effective_coverage"]) if l2d is not None else None
                ),
                "level2_phase_pure_pass": (
                    bool(l2d["diagnostic_phase_pure_pass"]) if l2d is not None else None
                ),
            }
            if l2d is not None:
                assert row["level2_phase_pure_zero_phase_dd_auroc"] == 0.5
                assert row["level2_phase_pure_zero_phase_b4_auroc"] == 0.5
                assert row["level2_phase_pure_zero_phase_coverage"] == 1.0
                assert row["level2_phase_pure_pass"] is True
            anti_rows.append(row)

    c4_anti = anti["digital_c4_twins_and_5page_stars"]
    assert c4_anti["cttc_f2450_snr20_c4_twins_and_stars"]["all_digital_c4_gates_passed"] is True
    assert c4_anti["pluto_copy1_copy2_c4_twins_and_stars"]["all_digital_c4_gates_passed"] is True

    # ------------------------------------------------------------------
    # 5. Real USRP X310 LV5 Verification (R22 / R26 / R27)
    # ------------------------------------------------------------------
    part3 = s21["part3_lv5_identifiability_and_frechet_sec91_sec92"]
    s91 = part3["sec_9_1_r22_r26_exact"]
    s92 = part3["sec_9_2_r27_and_falsification_exact"]
    usrp = part3["real_usrp_x310_lv5_verification"]

    # Independent recomputation of R22 explicit risks & R26 BH certificates
    for key, A_val, d_val in (("A0p8_d0p15", 0.8, 0.15), ("A0p8_d0p50", 0.8, 0.50), ("A1p0_d0p04_reference", 1.0, 0.04)):
        rec = _r22_recompute(A_val, d_val)
        arch = s91["r22_operating_points"][key]
        for field in ("a_early_risk", "b_late_risk", "delta", "Q_frechet_max", "d_star_crossing"):
            assert abs(rec[field] - float(arch[field])) < 1e-12, f"R22 mismatch on {key}.{field}"

    bh_checks: dict[str, Any] = {}
    for a_key, a_val, n_low, n_hi in (("alpha_0p025", 0.025, 2703, 8689), ("alpha_1_over_600", 1.0 / 600.0, 3630, 11746)):
        pt_l = _r22_recompute(0.8, 0.15)
        pt_h = _r22_recompute(0.8, 0.50)
        c_l = _bh_certificate(n_low, pt_l["a_early_risk"], pt_l["b_late_risk"], a_val, ceil_mstar=False)
        c_h = _bh_certificate(n_hi, pt_h["a_early_risk"], pt_h["b_late_risk"], a_val, ceil_mstar=False)
        assert c_l["certified_sufficient"] is True
        assert c_h["certified_sufficient"] is True
        arch_l = s91["r26_frechet_and_bh_certificates"][a_key]["d_0p15"]
        arch_h = s91["r26_frechet_and_bh_certificates"][a_key]["d_0p50"]
        assert abs(c_l["margin"] - float(arch_l["bh_cert_at_contract_N_continuous"]["margin"])) < 1e-12
        assert abs(c_h["margin"] - float(arch_h["bh_cert_at_contract_N_continuous"]["margin"])) < 1e-12
        bh_checks[a_key] = {
            "d_0p15": {
                "contract_N": n_low,
                "bh_margin_continuous": c_l["margin"],
                "exact_frechet_infimum_power": float(arch_l["exact_frechet_infimum_power_at_contract_N"]["infimum_power_over_frechet_interval"]),
                "min_N_exact_frechet_mcnemar_90pct": int(arch_l["min_N_exact_frechet_mcnemar_90pct"]),
            },
            "d_0p50": {
                "contract_N": n_hi,
                "bh_margin_continuous": c_h["margin"],
                "exact_frechet_infimum_power": float(arch_h["exact_frechet_infimum_power_at_contract_N"]["infimum_power_over_frechet_interval"]),
                "min_N_exact_frechet_mcnemar_90pct": int(arch_h["min_N_exact_frechet_mcnemar_90pct"]),
            },
        }

    # Independent rational verification of R27 2-witness counterexample & 3-witness B_L
    m_f, C_f = Fraction(2, 5), Fraction(51, 1600)
    d_L, a_L, k_L = Fraction(3, 20), Fraction(13, 40), Fraction(1, 2)
    assert a_L + d_L * k_L == m_f
    assert d_L * (1 - d_L) * k_L * k_L == C_f
    p11_f = m_f * m_f + C_f
    assert [p11_f * 1600, (m_f - p11_f) * 1600, (m_f - p11_f) * 1600, (1 - 2 * m_f + p11_f) * 1600] == [307, 333, 333, 627]
    B_L_f = d_L * (1 - d_L) * (1 - 2 * d_L) * (k_L ** 3)
    assert B_L_f == Fraction(357, 32000)

    # Independently recompute real USRP R27 chi2 & Fisher p-values from archived contingency counts!
    r27_u = usrp["r27_real_usrp_matched_2w_vs_3w"]
    c2_L = r27_u["world_L_d15"]["counts_2w"]
    c2_H = r27_u["world_H_d50"]["counts_2w"]
    c3_L = r27_u["world_L_d15"]["counts_3w"]
    c3_H = r27_u["world_H_d50"]["counts_3w"]
    assert sum(c2_L) == sum(c2_H) == sum(c3_L) == sum(c3_H) == 2400

    chi2_2w_recomp, p_2w_recomp, _, _ = chi2_contingency(np.array([c2_L, c2_H]))
    chi2_3w_recomp, p_3w_recomp, _, _ = chi2_contingency(np.array([c3_L, c3_H]))
    _, fisher_p11_recomp = fisher_exact(np.array([[c2_L[0], 2400 - c2_L[0]], [c2_H[0], 2400 - c2_H[0]]]))
    assert abs(p_2w_recomp - float(r27_u["two_witness_chi2_p"])) < 1e-12
    assert abs(p_3w_recomp - float(r27_u["three_witness_chi2_p"])) < 1e-12
    assert abs(fisher_p11_recomp - float(r27_u["two_witness_fisher_p11"])) < 1e-12

    # Independently verify R26 real USRP 9/9 Fréchet bounds
    r26_u = usrp["r26_real_usrp_paired_error_frechet_audit"]
    assert len(r26_u["per_capture"]) == 9
    for cap in r26_u["per_capture"]:
        ma, mb = float(cap["marginal_a"]), float(cap["marginal_b"])
        delta_c = abs(ma - mb)
        qmax_c = min(ma + mb, 2.0 - ma - mb)
        qemp_c = float(cap["q_emp"])
        assert abs(delta_c - float(cap["delta"])) < 1e-12
        assert abs(qmax_c - float(cap["Q_frechet_max"])) < 1e-12
        assert delta_c - 1e-12 <= qemp_c <= qmax_c + 1e-12
        assert cap["frechet_bounds_satisfied"] is True
    assert r26_u["unit_modulus_zero_phase_auroc"] == 0.5

    # Independently verify R22 within-coherence reversal rows
    r22_u = usrp["r22_real_usrp_within_coherence_early_late_reversal"]
    assert len(r22_u) == 5
    for row in r22_u:
        assert int(row["n_episodes"]) == 160
        assert int(row["sealed_bits_2bit_channel"]) == 160 * 112 * 2 == 35840
        assert row["zero_stale_soft_sample_reuse"] is True
        diff_pp = (float(row["late_arm_ser"]) - float(row["early_arm_ser"])) * 100.0
        assert abs(diff_pp - float(row["late_minus_early_pp"])) < 1e-12

    lv5_summary = {
        "r22_exact_operating_points": s91["r22_operating_points"],
        "r26_bh_and_frechet_certificates": bh_checks,
        "eight_blind_sessions_512_sufficient_for_r22": bool(s91["eight_blind_sessions_64_roots_512_sufficient_for_r22"]),
        "r27_exact_theory": {
            "common_2w_law_1600_num": [307, 333, 333, 627],
            "max_2w_law_diff": float(s92["two_witness_nonidentifiability"]["max_2w_law_diff"]),
            "world_L_B_exact": "357/32000",
            "world_L_recovered_d": float(s92["three_witness_z_inversion"]["world_L_recovered_d"]),
            "world_H_recovered_d": float(s92["three_witness_z_inversion"]["world_H_recovered_d"]),
            "all_16_boolean_f_max_tv": float(s92["f_w1_w2_postprocessing_invariance"]["max_tv_distance_world_L_vs_H"]),
            "wilson_non_collinear_equals_1_plus_1i": bool(s92["wilson_loop_algebraic_witnesses"]["non_collinear_equals_1_plus_1i"]),
            "common_fault_3copy_agreement": float(s92["common_fault_3copy_falsification"]["three_copy_agreement_rate"]),
            "common_fault_true_d": float(s92["common_fault_3copy_falsification"]["true_reset_rate_d"]),
            "common_fault_naive_d_hat_diagnostic": float(s92["common_fault_3copy_falsification"]["verdict_fail_closed"]["naive_unadmitted_d_hat_diagnostic"]),
            "common_fault_rejected_despite_100pct_agreement": bool(s92["common_fault_3copy_falsification"]["rejected_despite_100pct_agreement"]),
            "independent_3chain_positive_control_status": str(s92["independent_3chain_admissibility_positive_control"]["verdict"]["status"]),
            "independent_3chain_d_hat": float(s92["independent_3chain_admissibility_positive_control"]["verdict"]["d_hat"]),
        },
        "real_usrp_x310_verification": {
            "r27_matched_2w_vs_3w": {
                "clean_capture_D0": r27_u["clean_capture_D0"],
                "spur_capture_D1": r27_u["spur_capture_D1"],
                "n_episodes_per_world": 2400,
                "world_L_counts_2w": c2_L,
                "world_H_counts_2w": c2_H,
                "world_L_counts_3w": c3_L,
                "world_H_counts_3w": c3_H,
                "world_L_d_hat": float(r27_u["world_L_d15"]["inversion"]["d_hat"]),
                "world_H_d_hat": float(r27_u["world_H_d50"]["inversion"]["d_hat"]),
                "two_witness_chi2_stat": float(chi2_2w_recomp),
                "two_witness_chi2_p": float(p_2w_recomp),
                "two_witness_fisher_p11": float(fisher_p11_recomp),
                "three_witness_chi2_stat": float(chi2_3w_recomp),
                "three_witness_chi2_p": float(p_3w_recomp),
            },
            "r27_weak_signal_matched_snr": usrp["r27_real_usrp_weak_signal_matched_snr_honest_check"],
            "r26_paired_error_frechet_9captures": {
                "captures_satisfying_frechet_bounds": 9,
                "total_captures": 9,
                "pooled": r26_u["pooled_9captures"],
                "unit_modulus_zero_phase_auroc": float(r26_u["unit_modulus_zero_phase_auroc"]),
                "per_capture": r26_u["per_capture"],
            },
            "r22_within_coherence_early_late_reversal": r22_u,
        },
    }

    return {
        "domain_id": "DOMAIN_1_REAL_HARDWARE_OFFLINE_ARCHIVE",
        "manifest_and_statistical_units": manifest_and_units,
        "cttc_x310_loco_and_reproduction": cttc_summary,
        "pluto_850_natural_stress_and_matched_k": pluto_summary,
        "two_level_anti_shortcut_audit": {
            "table": anti_rows,
            "digital_c4_twins_and_5page_stars": c4_anti,
        },
        "usrp_lv5_verification": lv5_summary,
    }


def verify_domain2_synthetic_stage20c(s20: dict[str, Any]) -> dict[str, Any]:
    """Independently re-verify all Stage 20C synthetic physical operator grid statistics."""
    assert s20["domain_prefix"] == "EMFF_STAGE20_PAIR_CPU_V1"
    assert s20["verdict"] == "C_READY"
    assert all(bool(v) for v in s20["gate_checks"].values())
    assert float(s20["runtime_environment"]["gpu_cu_consumed"]) == 0.0

    cells = s20["grid_cells"]
    assert len(cells) == 18

    # Exact two-sided McNemar binomial p-value for 64 discordant pairs all in one direction: 2 * 0.5^64 = 2^-63
    exact_mcnemar_64_0_p = float(binomtest(64, 64, 0.5, alternative="two-sided").pvalue)
    assert abs(exact_mcnemar_64_0_p - 2.0 ** (-63)) < 1e-30

    grid_rows: list[dict[str, Any]] = []
    total_roots = 0
    em2_min_loc = 64
    em2_min_joint = 64
    em2_min_c2_cf = 64
    ceiling_ties_vs_singer = 0
    ceiling_ties_vs_edge = 0
    controls_zero_checked = 0
    raw_c2_g4_collapsed = 0
    lag1_c1_c2_zero = 0
    q4_c1_c2_0db_zero = 0
    b0_0db_collapsed = 0
    b0_c2_g4_collapsed = 0

    for cell in cells:
        g_rad = float(cell["g_rad"])
        snr_db = float(cell["snr_db"])
        n_per_panel = int(cell["n_roots_per_panel"])
        assert n_per_panel == 64
        total_roots += 3 * n_per_panel

        panel_row: dict[str, Any] = {
            "g_rad": g_rad,
            "snr_db": snr_db,
            "panels": {},
        }
        for pname in ("C1", "CAB", "C2"):
            p = cell["panels"][pname]
            F = p["F"]
            K = p["K"]
            refs = p["references"]
            ctrl = p["controls_end_to_end_F_MF"]
            pm = p["paired_mcnemar"]

            assert ctrl["all_strict_zero"] is True
            assert int(ctrl["power0_twin_inputs_bit_identical_roots"]) == 64
            assert int(ctrl["powerr_twin_inputs_bit_identical_roots"]) == 64
            for ck in ("NULL", "POWER0", "POWERR"):
                for ak in ("EDGE", "EM2", "LOOP_ONLY", "SINGER"):
                    val = ctrl["strict_root_pass"][ck][ak]
                    if isinstance(val, dict):
                        for sub_k, sub_v in val.items():
                            assert int(sub_v) == 0, f"Non-zero control {ck}/{ak}/{sub_k}={sub_v}"
                            controls_zero_checked += 1
                    else:
                        assert int(val) == 0, f"Non-zero control {ck}/{ak}={val}"
                        controls_zero_checked += 1

            em2_j = int(F["MF/EM2"]["joint_strict"])
            em2_loc = int(F["MF/EM2"]["loc_strict"])
            sng_j = int(F["MF/SINGER"]["joint_strict"])
            edg_j = int(F["MF/EDGE"]["joint_strict"])
            loop_j = int(F["MF/LOOP_ONLY"]["joint_strict"])
            raw_j = int(F["RAW/EM2"]["joint_strict"])
            lag1_j = int(F["LAG1/EM2"]["joint_strict"])
            q4_j = int(F["Q4/EM2"]["joint_strict"])
            k_em2_j = int(K["MF/EM2"]["joint_strict"])
            b0_j = int(refs["B0_phys_F_joint_strict"])
            ora_j = int(refs["oracle_exact_timing_cfo_strict"])

            assert em2_j == 64 and sng_j == 64 and edg_j == 64 and k_em2_j == 64 and ora_j == 64
            assert loop_j == 0
            em2_min_loc = min(em2_min_loc, em2_loc)
            em2_min_joint = min(em2_min_joint, em2_j)

            # Check ceiling tie classification vs SINGER & EDGE
            sng_key = "F_MF_EM2_vs_SINGER_disc" if pname == "C2" else "F_MF_EM2_vs_SINGER"
            edg_key = "F_MF_EM2_vs_EDGE_disc" if pname == "C2" else "F_MF_EM2_vs_EDGE"
            assert pm[sng_key]["direction"] == "ceiling_tie"
            assert pm[edg_key]["direction"] == "ceiling_tie"
            assert float(pm[sng_key]["exact_mcnemar_p"]) == 1.0
            assert float(pm[edg_key]["exact_mcnemar_p"]) == 1.0
            if pname == "C2":
                for extra_k in (
                    "F_MF_EM2_vs_SINGER_cont",
                    "F_MF_EM2_vs_SINGER_cf",
                    "F_MF_EM2_vs_EDGE_cont",
                    "F_MF_EM2_vs_EDGE_cf",
                ):
                    assert pm[extra_k]["direction"] == "ceiling_tie"
                    assert float(pm[extra_k]["exact_mcnemar_p"]) == 1.0
            ceiling_ties_vs_singer += 1
            ceiling_ties_vs_edge += 1

            if pname in ("C1", "C2") and lag1_j == 0:
                lag1_c1_c2_zero += 1
            if pname in ("C1", "C2") and snr_db == 0.0 and q4_j == 0:
                q4_c1_c2_0db_zero += 1
            if snr_db == 0.0 and b0_j == 0:
                b0_0db_collapsed += 1
                assert abs(float(pm["F_MF_EM2_vs_B0_phys"]["exact_mcnemar_p"]) - exact_mcnemar_64_0_p) < 1e-30

            p_entry: dict[str, Any] = {
                "F_MF_EM2": em2_j,
                "F_MF_SINGER": sng_j,
                "F_MF_EDGE": edg_j,
                "F_MF_LOOP_ONLY": loop_j,
                "F_RAW_EM2": raw_j,
                "F_LAG1_EM2": lag1_j,
                "F_Q4_EM2": q4_j,
                "K_MF_EM2": k_em2_j,
                "B0_phys": b0_j,
                "Oracle": ora_j,
                "p_vs_RAW": float(pm["F_MF_EM2_vs_RAW_EM2"]["exact_mcnemar_p"]),
                "p_vs_LAG1": float(pm["F_MF_EM2_vs_LAG1_EM2"]["exact_mcnemar_p"]),
                "p_vs_Q4": float(pm["F_MF_EM2_vs_Q4_EM2"]["exact_mcnemar_p"]),
                "p_vs_B0": float(pm["F_MF_EM2_vs_B0_phys"]["exact_mcnemar_p"]),
            }

            if pname == "C2":
                cf_em2 = int(F["MF/EM2"]["cf_joint_strict"])
                cf_sng = int(F["MF/SINGER"]["cf_joint_strict"])
                cf_edg = int(F["MF/EDGE"]["cf_joint_strict"])
                assert cf_em2 == 64 and cf_sng == 64 and cf_edg == 64
                em2_min_c2_cf = min(em2_min_c2_cf, cf_em2)
                p_entry["C2_CF_EM2"] = cf_em2
                p_entry["C2_CF_SINGER"] = cf_sng
                p_entry["C2_CF_EDGE"] = cf_edg

                ee = p["edge_errors_F"]
                mf_err = ee["MF|g"]["phase_dir_err_rad"]["mean"] if ee["MF|g"]["phase_dir_err_rad"]["count"] else ee["MF|zero"]["phase_dir_err_rad"]["mean"]
                raw_err = ee["RAW|g"]["phase_dir_err_rad"]["mean"] if ee["RAW|g"]["phase_dir_err_rad"]["count"] else ee["RAW|zero"]["phase_dir_err_rad"]["mean"]
                p_entry["mf_h0_phase_err_rad_mean"] = float(mf_err)
                p_entry["raw_h0_phase_err_rad_mean"] = float(raw_err)

                if g_rad == 4.0:
                    assert raw_j == 0
                    assert abs(p_entry["p_vs_RAW"] - exact_mcnemar_64_0_p) < 1e-30
                    raw_c2_g4_collapsed += 1
                    assert b0_j == 0
                    assert abs(p_entry["p_vs_B0"] - exact_mcnemar_64_0_p) < 1e-30
                    b0_c2_g4_collapsed += 1

            panel_row["panels"][pname] = p_entry
        grid_rows.append(panel_row)

    assert total_roots == 3456 == int(s20["summary"]["total_roots_evaluated"])
    assert ceiling_ties_vs_singer == 54
    assert ceiling_ties_vs_edge == 54
    assert controls_zero_checked == 18 * (2 * 3 * 4 + 3 * 4 * 3)
    assert raw_c2_g4_collapsed == 3
    assert lag1_c1_c2_zero == 36
    assert q4_c1_c2_0db_zero == 12
    assert b0_0db_collapsed == 18
    assert b0_c2_g4_collapsed == 3

    neg = s20["negatives_stress_invariance_and_host_audit"]
    assert neg["all_mandatory_negatives_and_audits_passed"] is True

    return {
        "domain_id": "DOMAIN_2_SYNTHETIC_PHYSICAL_OPERATOR_GRID",
        "domain_prefix": s20["domain_prefix"],
        "verdict": s20["verdict"],
        "strict_domain_separation_statement": (
            "Stage 20C (EMFF_STAGE20_PAIR_CPU_V1) is a strictly synthetic CPU/FP64 physical operator "
            "stress test (3,456 roots, 0.0 GPU CU). It is NEVER conflated with Domain 1 real hardware "
            "archives and does NOT constitute end-to-end hardware EM-Pairformer or LLM validation."
        ),
        "honesty_ceiling_tie_statement": (
            "Across all 54 (grid x panel) cells and all 18 C2 CF cells, F/MF/EM2, F/MF/SINGER, and "
            "F/MF/EDGE all achieve 64/64 (54/54 exact ceiling_tie, net_diff=0, p=1.0). Zero superiority "
            "of EM2 over SINGER or EDGE is claimed."
        ),
        "aggregate_verification": {
            "total_grid_cells": 18,
            "total_cell_panel_combinations": 54,
            "total_roots_evaluated": total_roots,
            "gpu_cu_consumed": float(s20["runtime_environment"]["gpu_cu_consumed"]),
            "primary_F_MF_EM2_min_loc_strict": em2_min_loc,
            "primary_F_MF_EM2_min_joint_strict": em2_min_joint,
            "primary_F_MF_EM2_min_c2_cf_strict": em2_min_c2_cf,
            "ceiling_ties_vs_singer": ceiling_ties_vs_singer,
            "ceiling_ties_vs_edge": ceiling_ties_vs_edge,
            "controls_zero_checks_passed": controls_zero_checked,
            "exact_mcnemar_64_vs_0_p": exact_mcnemar_64_0_p,
            "raw_c2_g4_collapsed_cells": raw_c2_g4_collapsed,
            "lag1_c1_c2_zero_cells": lag1_c1_c2_zero,
            "q4_c1_c2_0db_zero_cells": q4_c1_c2_0db_zero,
            "b0_phys_0db_zero_cells": b0_0db_collapsed,
            "b0_phys_c2_g4_zero_cells": b0_c2_g4_collapsed,
            "single_thread_latency_ms": s20["runtime_environment"]["single_thread_latency"],
            "total_wall_sec": float(s20["runtime_environment"]["total_wall_sec"]),
            "tracemalloc_peak_mib": float(s20["runtime_environment"]["tracemalloc_peak_mib"]),
        },
        "grid_18_table": grid_rows,
        "negatives_and_stress_suites": {
            "suite1_algebra_gauge": neg["suite1_algebra_gauge"],
            "suite2_edge_defect_01i": neg["suite2_edge_defect_01i"],
            "suite3_abstention": neg["suite3_abstention"],
            "suite4_cfo_alias_clock_twin": neg["suite4_cfo_alias_clock_twin"],
            "suite5_stress_map_no_gate": neg["suite5_stress_map_no_gate"],
            "numerical_invariance_and_autograd": neg["numerical_invariance_and_autograd"],
            "host_adapter_tensor_audit": neg["host_adapter_tensor_audit"],
            "independent_power_scramble_diagnostic": s20["independent_power_scramble_diagnostic"],
        },
    }


def build_verified_paper_b_tables(repo_root: Path | str | None = None) -> dict[str, Any]:
    """Run full independent re-verification across archived Domain 1 & Domain 2 JSONs."""
    root = resolve_repo_root(repo_root)
    p_s9a = root / "research" / "stage9a" / "inputs.json"
    p_s21 = root / "research" / "stage21_realrf_archive" / "results" / "stage21_o_results.json"
    p_s20 = root / "research" / "stage20_pairformer_cpu" / "results" / "stage20c_results.json"

    inputs_manifest = json.loads(p_s9a.read_text(encoding="utf-8"))
    s21 = json.loads(p_s21.read_text(encoding="utf-8"))
    s20 = json.loads(p_s20.read_text(encoding="utf-8"))

    domain1 = verify_domain1_real_hardware(inputs_manifest, s21)
    domain2 = verify_domain2_synthetic_stage20c(s20)

    output = {
        "spec_id": SPEC_ID,
        "upstream_contract_id": UPSTREAM_CONTRACT_ID,
        "source_artifacts_repo_relative": {
            "stage9a_inputs_json": {
                "path": "research/stage9a/inputs.json",
                "sha256": sha256_file(p_s9a),
            },
            "stage21_o_results_json": {
                "path": "research/stage21_realrf_archive/results/stage21_o_results.json",
                "sha256": sha256_file(p_s21),
            },
            "stage20c_results_json": {
                "path": "research/stage20_pairformer_cpu/results/stage20c_results.json",
                "sha256": sha256_file(p_s20),
            },
        },
        "domain_separation_contract": {
            "domain1_is_real_hardware_offline_archive_only": True,
            "domain1_fresh_shielded_ota_claimed": False,
            "domain1_is_blind": False,
            "domain2_is_synthetic_physical_operator_only": True,
            "domain2_claims_superiority_over_singer_or_edge": False,
            "conflates_domain1_and_domain2_as_hardware_pairformer_or_llm": False,
            "zero_fabricated_joules": True,
        },
        "domain1_real_hardware_offline_archive": domain1,
        "domain2_synthetic_stage20c_operator": domain2,
    }
    return sanitize_finite(output)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Re-verify Paper B statistics from archived repo JSONs.")
    parser.add_argument("--repo-root", type=str, default=None, help="Optional repository root path.")
    parser.add_argument(
        "--out",
        type=str,
        default=str(Path(__file__).resolve().parent / "verified_paper_b_tables.json"),
        help="Output path for verified_paper_b_tables.json.",
    )
    args = parser.parse_args(argv)
    tables = build_verified_paper_b_tables(repo_root=args.repo_root)
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(tables, indent=2, sort_keys=True, allow_nan=False) + "\n"
    with out_path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    print(f"Wrote {out_path.name} ({len(text.encode('utf-8'))} bytes, 100% verified & finite)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
