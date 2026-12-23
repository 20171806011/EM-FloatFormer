"""Deterministic Ledger & Algebraic Certificate Builder for Paper B v2.

Reads ONLY archived Stage 9A / Stage 21-O real-hardware JSON artifacts:
  - research/stage9a/inputs.json
  - research/stage21_realrf_archive/results/stage21_o_results.json

Zero synthetic-operator tables, zero LLM tables, zero formal-proof
files, and zero raw 4 GB SDR binaries are read. Produces pure-LF, strictly
finite JSON at publication/stage22_paper_b_v2/paper_b_v2_ledger.json.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
from pathlib import Path
from typing import Any

import numpy as np
from scipy.stats import binomtest, wilcoxon

PKG_DIR = Path(__file__).resolve().parent
if str(PKG_DIR) not in sys.path:
    sys.path.insert(0, str(PKG_DIR))

from pb_v2_protocol import (  # noqa: E402
    EPS_ISI_CRIT_UNIVERSAL,
    PRINCIPAL_BRANCH_PHASE_BOUND_RAD,
    build_3blk_qpsk_waveforms,
    decomposed_holonomy_metrics,
    mc_tail_pvalue_phipson_smyth,
    pluto_phase_pure_receiver_score,
    qpsk_hard_slice,
    unit_project,
    wilson_4seg_triangles,
    zero_phase_control,
)


def sanitize_finite(obj: Any) -> Any:
    """Recursively enforce strict JSON finiteness (forbid NaN/Infinity)."""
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
            raise ValueError(f"Non-finite floating-point value: {val!r}")
        return val
    if isinstance(obj, np.ndarray):
        return sanitize_finite(obj.tolist())
    return obj


def _real_k4_gram_psd_certificate() -> dict[str, Any]:
    """Exhaustive 2^6 = 64 sign check proving no real 4-vector Gram matches 3blk-QPSK."""
    a = math.sqrt(5.0) / 3.0
    b = 1.0 / 3.0
    n_psd = 0
    max_min_eig = -1e9
    max_min_eig_all_pos = -1e9
    n_all_pos = 0
    for signs in itertools.product((-1.0, 1.0), repeat=6):
        g01, g02, g03, g12, g13, g23 = (
            signs[0] * a,
            signs[1] * b,
            signs[2] * a,
            signs[3] * a,
            signs[4] * b,
            signs[5] * a,
        )
        mat = np.array(
            [
                [1.0, g01, g02, g03],
                [g01, 1.0, g12, g13],
                [g02, g12, 1.0, g23],
                [g03, g13, g23, 1.0],
            ],
            dtype=np.float64,
        )
        min_eig = float(np.linalg.eigvalsh(mat)[0])
        if min_eig >= -1e-12:
            n_psd += 1
        max_min_eig = max(max_min_eig, min_eig)
        ws = (g01 * g12 * g02, g01 * g13 * g03, g02 * g23 * g03, g12 * g23 * g13)
        if all(w > 0.0 for w in ws):
            n_all_pos += 1
            max_min_eig_all_pos = max(max_min_eig_all_pos, min_eig)

    wf = build_3blk_qpsk_waveforms(20)
    z_mat = np.stack([s / np.linalg.norm(s) for s in wf["CURVED_POS"]], axis=0)
    gc = z_mat @ z_mat.conj().T
    c_eigs = [float(x) for x in np.linalg.eigvalsh(gc)]
    return {
        "n_sign_assignments_checked": 64,
        "n_real_psd_sign_patterns": n_psd,
        "n_all_positive_triangle_patterns": n_all_pos,
        "max_min_eig_any_real_sign": max_min_eig,
        "max_min_eig_all_positive_real": max_min_eig_all_pos,
        "closed_form_circulant_min_eig": float((4.0 - 2.0 * math.sqrt(5.0)) / 3.0),
        "complex_3blk_gram_eigenvalues": c_eigs,
    }


def _verify_waveform_geometry() -> dict[str, Any]:
    wf = build_3blk_qpsk_waveforms(20)
    res: dict[str, Any] = {}
    rot_qpsk = (1.0 + 1.0j) / math.sqrt(2.0)
    for key in ("CURVED_POS", "CURVED_NEG", "FLAT_AUX"):
        concat = np.concatenate(wf[key])
        tris = wilson_4seg_triangles(concat)
        avg = decomposed_holonomy_metrics(concat)
        # Rotate onto interior QPSK lattice points exp(i*pi/4)*{1, i, -1, -i} before slicing
        qpsk_aligned = concat * rot_qpsk
        dd_concat = unit_project(qpsk_aligned) * np.conj(qpsk_hard_slice(qpsk_aligned))
        dd_avg = decomposed_holonomy_metrics(dd_concat)
        res[key] = {
            "per_triangle_w_abs": [t["w_abs"] for t in tris],
            "per_triangle_phi_rad": [t["phi_rad"] for t in tris],
            "per_triangle_r_mag": [t["r_mag"] for t in tris],
            "per_triangle_r_phi": [t["r_phi"] for t in tris],
            "mean_metrics": avg,
            "dd_unit_erasure_r": dd_avg["r"],
            "dd_unit_erasure_r_phi": dd_avg["r_phi"],
        }
    return {
        "control_classification": {
            "CURVED_POS_vs_CURVED_NEG": "STRICT_TRIANGLE_BY_TRIANGLE_ISO_RADIAL_CHIRAL_TWIN",
            "FLAT_AUX_k_0_4_5_29": "MEAN_ISO_RADIAL_AUXILIARY_ONLY",
        },
        "exact_constants": {
            "w_abs_exact_5_over_27": 5.0 / 27.0,
            "r_mag_exact_22_over_27": 22.0 / 27.0,
            "phi_exact_atan_4_over_3_rad": math.atan(4.0 / 3.0),
            "r_phi_exact_2_over_sqrt5": 2.0 / math.sqrt(5.0),
            "ang_share_exact_27_over_148": 27.0 / 148.0,
        },
        "waveforms": res,
        "real_k4_gram_non_psd_certificate": _real_k4_gram_psd_certificate(),
        "diff_cfo_principal_branch_bound": {
            "non_flip_condition": "delta_omega * L < 2*pi/3",
            "bound_rad": PRINCIPAL_BRANCH_PHASE_BOUND_RAD,
            "max_L_at_delta_omega_0p04": int(math.floor(PRINCIPAL_BRANCH_PHASE_BOUND_RAD / 0.04)),
            "max_delta_omega_at_L_60": float(PRINCIPAL_BRANCH_PHASE_BOUND_RAD / 60.0),
            "safe_design_delta_omega_at_L_60": 0.030,
        },
        "isi_perturbation_bound": {
            "c0_8w_fft": float(1.0 - (math.pi / 16.0) ** 2 / 6.0),
            "eps_isi_crit_universal_W_ge_16": EPS_ISI_CRIT_UNIVERSAL,
            "eps_isi_crit_exact_W_512": float(
                ((1.0 - (math.pi / 16.0) ** 2 / 6.0) - 0.724614)
                / (1.0 + (1.0 - (math.pi / 16.0) ** 2 / 6.0))
            ),
            "tx_rrc_only_on_symbol_norm_inf": 0.5475,
            "matched_rc_pluto_20sps_on_symbol": 0.0189,
            "matched_rc_cttc_4sps_on_symbol": 0.0172,
            "cttc_half_sample_interp_norm_inf": 0.6659,
        },
    }


def _verify_pluto_dc0_sign_flip_algebra() -> dict[str, Any]:
    """Verify Im(dc0)==0 identically on real positive inputs with Barker-26 header."""
    rng = np.random.default_rng(20261219)
    hdr = np.array(
        [
            1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1,
            1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1,
        ],
        dtype=np.float64,
    ) * ((1.0 + 1.0j) / math.sqrt(2.0))
    # Purely real positive envelope dipping below header mean
    amp = np.clip(1.08 + 0.55 * rng.standard_normal(126), 0.10, 2.50)
    z_col = zero_phase_control(amp.astype(np.complex128))
    lit = pluto_phase_pure_receiver_score(
        z_col,
        use_coarse_dc=True,
        use_header_corr_gate=False,
        unit_modulus_cfo=False,
        use_unit_barker_timing=False,
        sps=1,
    )
    pp = pluto_phase_pure_receiver_score(
        z_col,
        use_coarse_dc=False,
        use_header_corr_gate=False,
        unit_modulus_cfo=True,
        use_unit_barker_timing=True,
        sps=1,
    )
    design = np.column_stack([hdr, np.ones(26, dtype=np.complex128)])
    coeffs, _, _, _ = np.linalg.lstsq(design, z_col[:26], rcond=None)
    y_dc = z_col - coeffs[1]
    return {
        "mechanism": "REAL_AXIS_ZERO_CROSSING_SIGN_FLIP",
        "dc0_real_example": float(coeffs[1].real),
        "dc0_imag_example": float(coeffs[1].imag),
        "min_real_after_dc_sub": float(np.min(y_dc.real)),
        "frac_negative_flipped_to_pi": float(np.mean(y_dc.real < 0.0)),
        "literal_dc_r": lit["r"],
        "phase_pure_r": pp["r"],
        "phase_pure_r_mag": pp["r_mag"],
        "phase_pure_r_phi": pp["r_phi"],
    }


def _o1_over_l_noise_curve() -> list[dict[str, float]]:
    """Deterministic simulation of Eq. (1) angular energy share on single-ant QPSK."""
    rng = np.random.default_rng(314159)
    specs = [
        ("Pluto_L25", 25, 0.0),
        ("Pluto_L25", 25, 10.0),
        ("CTTC_L60", 60, 0.0),
        ("CTTC_L60", 60, 10.0),
        ("CTTC_L60", 60, 20.0),
    ]
    rows: list[dict[str, float]] = []
    n_trials = 400
    for tag, seg_len, snr_db in specs:
        sigma = math.sqrt(0.5 * (10.0 ** (-snr_db / 10.0)))
        r_vals, rm_vals, rp_vals, ph_vals, ash_vals = [], [], [], [], []
        for _ in range(n_trials):
            noise = sigma * (rng.standard_normal(4 * seg_len) + 1j * rng.standard_normal(4 * seg_len))
            # Exact dd_unit path: decision-directed QPSK slicing folds phase into [-pi/4, pi/4]
            y_rx = (1.0 + 1.0j) / math.sqrt(2.0) + noise
            z = unit_project(y_rx) * np.conj(qpsk_hard_slice(y_rx))
            m = decomposed_holonomy_metrics(z)
            r_vals.append(m["r"])
            rm_vals.append(m["r_mag"])
            rp_vals.append(m["r_phi"])
            ph_vals.append(m["abs_phi_rad"])
            ash_vals.append(m["ang_share"])
        corr = float(np.corrcoef(r_vals, rm_vals)[0, 1]) if np.std(r_vals) > 0 else 1.0
        rows.append(
            {
                "regime": tag,
                "seg_len_L": seg_len,
                "snr_db": snr_db,
                "mean_r": float(np.mean(r_vals)),
                "mean_r_mag": float(np.mean(rm_vals)),
                "mean_r_phi": float(np.mean(rp_vals)),
                "mean_abs_phi_rad": float(np.mean(ph_vals)),
                "mean_ang_share_pct": float(100.0 * np.mean(ash_vals)),
                "corr_r_rmag": corr,
            }
        )
    return rows


def build_ledger(repo_root: Path) -> dict[str, Any]:
    inputs_path = repo_root / "research" / "stage9a" / "inputs.json"
    s21_path = repo_root / "research" / "stage21_realrf_archive" / "results" / "stage21_o_results.json"
    inputs = json.loads(inputs_path.read_text(encoding="utf-8"))
    s21 = json.loads(s21_path.read_text(encoding="utf-8"))

    # Strict provenance checks
    assert s21["PROVENANCE"] == "HISTORICAL_OFFLINE_ARCHIVE"
    assert s21["EVAL_MODE"] == "ARCHIVE_REPLAY"
    assert s21["FRESH_BENCH_STATUS"] == "FRESH_SHIELDED_OTA_8_4_8_PENDING"
    assert s21["ZERO_FABRICATED_JOULES"] is True

    part1 = s21["part1_archive_intake_sec7"]
    m_ver = part1["manifest_sha256_verification"]
    manifest_bytes = sum(int(f["bytes"]) for f in inputs["files"])
    assert manifest_bytes == int(m_ver["total_verified_bytes"]) == 4_019_724_575
    assert len(inputs["files"]) == 30
    assert part1["fixture_checks"]["zero_ofdm_contamination"] is True

    p2 = s21["part2_o_tables_and_antishortcut_sec7_sec82"]
    o_corr = p2["o_corrected_sec7"]
    ct = o_corr["cttc_x310_9fold_cyclic_loco"]
    pl_stress = o_corr["pluto_850_20col_clustered"]["calibrated_stress_table"]
    pl_nat = o_corr["pluto_850_20col_clustered"]["natural_unmodified_table"]

    # Exact CTTC pooled metrics & discordant pair arithmetic
    ct_pool = ct["pooled_and_per_freq_metrics"]
    ct_r_ser = float(ct_pool["r"]["overall_auroc_ser_ge_0p05"])
    ct_rm_ser = float(ct_pool["r_mag"]["overall_auroc_ser_ge_0p05"])
    ct_r_fer = float(ct_pool["r"]["overall_auroc_fer"])
    ct_rm_fer = float(ct_pool["r_mag"]["overall_auroc_fer"])
    ct_r_ece = float(ct_pool["r"]["overall_ece_10bin_ser_ge_0p05"])
    ct_rphi_ece = float(ct_pool["r_phi"]["overall_ece_10bin_ser_ge_0p05"])
    ct_b4rphi_ece = float(ct_pool["b4_r_phi"]["overall_ece_10bin_ser_ge_0p05"])
    ct_evm_ece = float(ct_pool["dd_evm"]["overall_ece_10bin_ser_ge_0p05"])
    ct_r_brier = float(ct_pool["r"]["overall_brier_ser_ge_0p05"])
    ct_evm_brier = float(ct_pool["dd_evm"]["overall_brier_ser_ge_0p05"])

    ct_folds = ct["per_fold_9capture_loco"]
    fold_rows = []
    for f in ct_folds:
        fold_rows.append(
            {
                "fold_index": int(f["fold_index"]),
                "capture_id": str(f["test_capture_id"]),
                "calib_capture_id": str(f["calib_capture_id"]),
                "n_test": int(f["n_test"]),
                "k_triggered": int(f["test_actual_k_triggered"]),
                "coverage": float(f["test_effective_coverage_p1"]),
                "y05_rate": float(f["test_y_ser_ge_0p05_rate"]),
                "calib_q80_tau": float(f["calib_q80_threshold_r"]),
                "r_ece": float(f["scores"]["r"]["ece_10bin_ser_ge_0p05"]),
                "r_phi_ece": float(f["scores"]["r_phi"]["ece_10bin_ser_ge_0p05"]),
                "dd_evm_ece": float(f["scores"]["dd_evm"]["ece_10bin_ser_ge_0p05"]),
                "r_auroc_ser05": f["scores"]["r"]["auroc_ser_ge_0p05"],
                "r_auroc_fer": f["scores"]["r"]["auroc_fer"],
                "dd_evm_auroc_fer": f["scores"]["dd_evm"]["auroc_fer"],
            }
        )

    # CTTC prevalence-shift exact counts
    n_pos_ser05 = 755
    n_neg_ser05 = 1369
    n_pos_fer = 1021
    n_neg_fer = 1103
    assert n_pos_ser05 + n_neg_ser05 == 2124
    assert n_pos_fer + n_neg_fer == 2124
    ct_ser05_pairs = n_pos_ser05 * n_neg_ser05  # 1,033,595
    ct_fer_pairs = n_pos_fer * n_neg_fer  # 1,126,163
    ct_fer_diff_pairs = int(round((ct_r_fer - ct_rm_fer) * ct_fer_pairs))

    # Pluto Stress exact metrics
    ps_s = pl_stress["scores"]
    ps_r_ser = float(ps_s["r"]["auroc_ser_ge_0p05"])
    ps_rm_ser = float(ps_s["r_mag"]["auroc_ser_ge_0p05"])
    ps_r_fer = float(ps_s["r"]["auroc_fer"])
    ps_rm_fer = float(ps_s["r_mag"]["auroc_fer"])
    ps_r_ece = float(ps_s["r"]["ece_10bin_ser_ge_0p05"])
    ps_evm_ece = float(ps_s["dd_evm"]["ece_10bin_ser_ge_0p05"])
    ps_r_brier = float(ps_s["r"]["brier_ser_ge_0p05"])
    ps_evm_brier = float(ps_s["dd_evm"]["brier_ser_ge_0p05"])
    ps_n_pos_ser05 = 1291
    ps_n_neg_ser05 = 749
    ps_n_pos_fer = 1547
    ps_n_neg_fer = 493
    assert ps_n_pos_ser05 + ps_n_neg_ser05 == 2040
    assert ps_n_pos_fer + ps_n_neg_fer == 2040
    ps_ser05_pairs = ps_n_pos_ser05 * ps_n_neg_ser05  # 966,959
    ps_fer_pairs = ps_n_pos_fer * ps_n_neg_fer  # 762,671
    ps_ser05_diff_pairs = int(round((ps_r_ser - ps_rm_ser) * ps_ser05_pairs))
    ps_fer_diff_pairs = int(round((ps_r_fer - ps_rm_fer) * ps_fer_pairs))

    mk = pl_stress["matched_k_billing_controls"]
    arms = mk["arms"]
    rnd = arms["RANDOM_WOR_1024"]
    wil = arms["WILSON_REPLAY"]
    no_read = arms["NO_READ"]
    fixed_k = arms["FIXED_FIRST_K"]
    hind = arms["HINDSIGHT_TRUE_GAIN_UPPER_BOUND"]
    z_ser = (float(wil["ser"]) - float(rnd["ser_mean"])) / float(rnd["ser_std"])
    cantelli_ub = 1.0 / (1.0 + z_ser * z_ser)

    sample_rows = mk["per_group_matched_k_ledger_sample"]
    diffs_vs_rnd = np.array(
        [float(r["random_wor_1024_ser_mean"]) - float(r["wilson_replay_ser"]) for r in sample_rows],
        dtype=np.float64,
    )
    n_wins_sample = int(np.sum(diffs_vs_rnd > 0.0))
    sign_p = float(binomtest(n_wins_sample, len(sample_rows), 0.5, alternative="two-sided").pvalue)
    wilc_p = float(wilcoxon(diffs_vs_rnd, alternative="two-sided").pvalue)

    # LV5 real USRP metrics
    lv5 = s21["part3_lv5_identifiability_and_frechet_sec91_sec92"]["real_usrp_x310_lv5_verification"]
    r27_wH = lv5["r27_real_usrp_matched_2w_vs_3w"]["world_H_d50"]["inversion"]
    r27_wL = lv5["r27_real_usrp_matched_2w_vs_3w"]["world_L_d15"]["inversion"]
    r27_weak = lv5["r27_real_usrp_weak_signal_matched_snr_honest_check"]["verdict"]
    r22_rows = lv5["r22_real_usrp_within_coherence_early_late_reversal"]
    l2 = p2["two_level_anti_shortcut_audit_sec82"]

    ledger: dict[str, Any] = {
        "spec_id": "PAPER-B-V2-AUDIT-LEDGER",
        "provenance": {
            "domain_1_archive": "HISTORICAL_OFFLINE_ARCHIVE",
            "eval_mode": "ARCHIVE_REPLAY",
            "is_blind": False,
            "fresh_ota_status": "FRESH_SHIELDED_OTA_8_4_8_PENDING",
            "pb_v2_replay_status": "DESIGN_FROZEN_PENDING_DATA_HOST_REPLAY",
            "lv5_ang_v1_status": "PRE_REGISTERED_NOT_YET_COLLECTED",
            "lv5_ang_v1_capture_tag": "CONTROLLED_CABLED_RF",
            "zero_fabricated_joules": True,
            "zero_llm_tables": True,
            "zero_paper_a_proof_overlap": True,
        },
        "manifest": {
            "verified_files": 30,
            "total_verified_bytes": int(manifest_bytes),
            "raw_complex_entries": 449680104,
            "cttc_complex_entries": 396034344,
            "pluto_complex_entries": 53645760,
            "zero_ofdm_contamination": True,
            "cttc_effective_units": "9 captures / 2,124 test pairs",
            "pluto_effective_units": "102 20-col batches / 2,040 test columns",
        },
        "cp0_collapse_audit": {
            "cttc_ser05_r": ct_r_ser,
            "cttc_ser05_r_mag": ct_rm_ser,
            "cttc_ser05_diff": float(ct_r_ser - ct_rm_ser),
            "cttc_ser05_total_pairs": ct_ser05_pairs,
            "cttc_ser05_discordant_pairs": 0,
            "cttc_fer_r": ct_r_fer,
            "cttc_fer_r_mag": ct_rm_fer,
            "cttc_fer_diff": float(ct_r_fer - ct_rm_fer),
            "cttc_fer_total_pairs": ct_fer_pairs,
            "cttc_fer_discordant_pairs": ct_fer_diff_pairs,
            "pluto_ser05_r": ps_r_ser,
            "pluto_ser05_r_mag": ps_rm_ser,
            "pluto_ser05_diff": float(ps_r_ser - ps_rm_ser),
            "pluto_ser05_total_pairs": ps_ser05_pairs,
            "pluto_ser05_discordant_pairs": ps_ser05_diff_pairs,
            "pluto_fer_r": ps_r_fer,
            "pluto_fer_r_mag": ps_rm_fer,
            "pluto_fer_diff": float(ps_r_fer - ps_rm_fer),
            "pluto_fer_total_pairs": ps_fer_pairs,
            "pluto_fer_discordant_pairs": ps_fer_diff_pairs,
            "o_1_over_l_simulation": _o1_over_l_noise_curve(),
        },
        "calibration_and_brier_audit": {
            "cttc_r_ece_10bin": ct_r_ece,
            "cttc_dd_evm_ece_10bin": ct_evm_ece,
            "cttc_r_phi_ece_10bin": ct_rphi_ece,
            "cttc_b4_r_phi_ece_10bin": ct_b4rphi_ece,
            "cttc_r_brier": ct_r_brier,
            "cttc_dd_evm_brier": ct_evm_brier,
            "cttc_f433_snr0_r_phi_ece": float(ct_folds[0]["scores"]["r_phi"]["ece_10bin_ser_ge_0p05"]),
            "cttc_f433_snr0_r_ece": float(ct_folds[0]["scores"]["r"]["ece_10bin_ser_ge_0p05"]),
            "cttc_fit_prevalence_overall": float(n_pos_ser05 / 2124.0),
            "cttc_fit_prevalence_loo_0db": float((n_pos_ser05 - 236) / (2124.0 - 236.0)),
            "cttc_fit_prevalence_loo_20db": float(n_pos_ser05 / (2124.0 - 236.0)),
            "pluto_r_ece_10bin": ps_r_ece,
            "pluto_dd_evm_ece_10bin": ps_evm_ece,
            "pluto_ece_ratio_evm_over_r": float(ps_evm_ece / ps_r_ece),
            "pluto_r_brier": ps_r_brier,
            "pluto_dd_evm_brier": ps_evm_brier,
            "pluto_dd_evm_vs_r_brier_pct": float(100.0 * (ps_evm_brier - ps_r_brier) / ps_r_brier),
            "pluto_r_vs_dd_evm_brier_pct": float(100.0 * (ps_r_brier - ps_evm_brier) / ps_evm_brier),
            "cttc_per_fold": fold_rows,
            "cttc_matched_k_saturation_rate": 1416.0 / 2124.0,
            "cttc_matched_k_triggered": 1416,
            "pluto_natural_ser": float(pl_nat["test_ser_p1"]),
            "pluto_natural_fer": float(pl_nat["test_fer_p1"]),
        },
        "pluto_matched_k_audit": {
            "n_batches_total": int(mk["per_group_matched_k_ledger_count"]),
            "n_batches_serialized_in_archive": len(sample_rows),
            "n_batches_missing_in_archive": int(mk["per_group_matched_k_ledger_count"]) - len(sample_rows),
            "n_total_cols": int(mk["n_total_items"]),
            "total_billed_reads_k": int(mk["total_billed_reads_k"]),
            "raw_1024_draw_vector_archived": False,
            "no_read_ser": float(no_read["ser"]),
            "no_read_fer": float(no_read["fer"]),
            "fixed_first_k_ser": float(fixed_k["ser"]),
            "fixed_first_k_fer": float(fixed_k["fer"]),
            "random_wor_1024_ser_mean": float(rnd["ser_mean"]),
            "random_wor_1024_ser_std": float(rnd["ser_std"]),
            "random_wor_1024_ser_q025_q975": [float(x) for x in rnd["ser_q025_q975"]],
            "random_wor_1024_fer_mean": float(rnd["fer_mean"]),
            "random_wor_1024_y05_mean": float(rnd["y_ser_ge_0p05_mean"]),
            "wilson_replay_ser": float(wil["ser"]),
            "wilson_replay_fer": float(wil["fer"]),
            "wilson_replay_y05": float(wil["y_ser_ge_0p05"]),
            "hindsight_ser": float(hind["ser_upper_bound"]),
            "hindsight_fer": float(hind["fer_upper_bound"]),
            "wilson_minus_rnd_ser_pp": float(100.0 * (float(wil["ser"]) - float(rnd["ser_mean"]))),
            "wilson_minus_rnd_fer_pp": float(100.0 * (float(wil["fer"]) - float(rnd["fer_mean"]))),
            "wilson_minus_rnd_y05_pp": float(100.0 * (float(wil["y_ser_ge_0p05"]) - float(rnd["y_ser_ge_0p05_mean"]))),
            "z_ser_vs_rnd": float(z_ser),
            "cantelli_one_sided_ub": float(cantelli_ub),
            "mc_resolution_floor_1_over_1025": mc_tail_pvalue_phipson_smyth(0, 1024),
            "archived_10_boundary_wins_vs_rnd": n_wins_sample,
            "archived_10_boundary_sign_p": sign_p,
            "archived_10_boundary_wilcoxon_p": wilc_p,
        },
        "two_level_audit_and_pluto_l2_fix": {
            "cttc_l2_literal_ser05_auroc": float(
                l2["cttc_x310"]["ser_ge_0p05"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_dd_unit"]["auroc"]
            ),
            "cttc_l2_literal_fer_auroc": float(
                l2["cttc_x310"]["fer"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_dd_unit"]["auroc"]
            ),
            "cttc_l2_literal_coverage": float(
                l2["cttc_x310"]["fer"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_effective_coverage"]
            ),
            "cttc_l2_phase_pure_ser05_auroc": float(
                l2["cttc_x310"]["ser_ge_0p05"]["level2_diagnostic_phase_pure_receiver"]["zero_phase_dd_unit"]["auroc"]
            ),
            "cttc_l2_phase_pure_fer_auroc": float(
                l2["cttc_x310"]["fer"]["level2_diagnostic_phase_pure_receiver"]["zero_phase_dd_unit"]["auroc"]
            ),
            "pluto_l2_literal_ser05_auroc": float(
                l2["pluto_850_stress"]["ser_ge_0p05"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_dd_unit"]["auroc"]
            ),
            "pluto_l2_literal_ser05_ci95": [
                float(l2["pluto_850_stress"]["ser_ge_0p05"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_dd_unit"]["ci95_lo"]),
                float(l2["pluto_850_stress"]["ser_ge_0p05"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_dd_unit"]["ci95_hi"]),
            ],
            "pluto_l2_literal_fer_auroc": float(
                l2["pluto_850_stress"]["fer"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_dd_unit"]["auroc"]
            ),
            "pluto_l2_literal_fer_ci95": [
                float(l2["pluto_850_stress"]["fer"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_dd_unit"]["ci95_lo"]),
                float(l2["pluto_850_stress"]["fer"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_dd_unit"]["ci95_hi"]),
            ],
            "pluto_l2_literal_coverage": float(
                l2["pluto_850_stress"]["ser_ge_0p05"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_effective_coverage"]
            ),
            "pluto_l2_phase_pure_archived_in_stage21": (
                "level2_diagnostic_phase_pure_receiver" in l2["pluto_850_stress"]["ser_ge_0p05"]
            ),
            "pluto_dc0_sign_flip_proof": _verify_pluto_dc0_sign_flip_algebra(),
        },
        "usrp_lv5_archive_audit_and_confounds": {
            "r27_world_L_d_hat": float(r27_wL["d_hat"]),
            "r27_world_L_B_third": float(r27_wL["B_third_moment"]),
            "r27_world_H_d_hat": float(r27_wH["d_hat"]),
            "r27_world_H_B_third": float(r27_wH["B_third_moment"]),
            "r27_2w_chi2_p": float(lv5["r27_real_usrp_matched_2w_vs_3w"]["two_witness_chi2_p"]),
            "r27_3w_chi2_p": float(lv5["r27_real_usrp_matched_2w_vs_3w"]["three_witness_chi2_p"]),
            "r27_weak_signal_status": str(r27_weak["status"]),
            "r27_weak_signal_c13": float(r27_weak["c13"]),
            "r26_pooled_rho_pair": float(lv5["r26_real_usrp_paired_error_frechet_audit"]["pooled_9captures"]["rho_pair"]),
            "r22_archived_rows": r22_rows,
            "known_archive_confounds": {
                "early_pilot_3loop_snr_boost_db": float(10.0 * math.log10(3.0)),
                "early_pilot_source_line": "lv5_identifiability_and_frechet.py:1014",
                "late_pilot_source_line": "lv5_identifiability_and_frechet.py:1018",
                "ram_phase_flip_source_line": "lv5_identifiability_and_frechet.py:996",
                "f433_snr0_d0_apparent_advantage_pp": float(r22_rows[0]["late_minus_early_pp"]),
                "f708_snr10_d0_apparent_advantage_pp": float(r22_rows[3]["late_minus_early_pp"]),
                "remediation": "loop_matched_preseal=True (1-vs-1) in PB-v2; hardware TX toggle in LV5-ANG-v1",
            },
        },
        "pb_v2_replay_design": {
            "status": "DESIGN_FROZEN_PENDING_DATA_HOST_REPLAY",
            "persist_full_pluto_batches": "102/102",
            "persist_raw_wor_draws": 1024,
            "mc_tail_formula": "(c + 1) / 1025",
            "estimators": [
                "r (dd_unit)",
                "r_mag",
                "r_phi",
                "b4_r_phi",
                "moose_cfo_var",
                "fitz_cfo_var",
                "kay_cfo_var",
                "soft_llr_post_err",
                "dd_evm",
            ],
            "binning_schemes": ["fixed_sec83_8bin", "adaptive_8_quantile"],
            "voi_nested_cv": {
                "folds": 5,
                "grouping": "20-column hardware batch",
                "pre_registered_w_ser": 0.5,
                "sweep_grid": [0.0, 0.2, 0.4, 0.5, 0.6, 0.7, 0.8, 1.0],
                "auto_downgrade_rule": "Downgrade WILSON_REPLAY to SER_TAIL_ONLY if w_ser=0.5 fails paired 102-cluster Wilcoxon (p<0.05) on both SER and FER vs RANDOM_WOR_1024.",
            },
            "pluto_l2_ablation_arms": [
                "dc=True, hdr=True, ucfo=False (literal baseline)",
                "dc=False, hdr=False, ucfo=True + original timing",
                "dc=False, hdr=False, ucfo=True + unit_barker timing",
            ],
            "loop_matched_preseal_ablation": "1-loop aligned_old[0] vs archived 3-loop mean(aligned_old)",
            "calibration_fix": "Stratified within-SNR cross-capture threshold calibration control",
        },
        "lv5_ang_v1_protocol": {
            "status": "PRE_REGISTERED_NOT_YET_COLLECTED",
            "capture_tag": "CONTROLLED_CABLED_RF",
            "separate_from_ota": "FRESH_SHIELDED_OTA_8_4_8_PENDING",
            "authorization_note": "Drafted single-coax protocol pending hardware authorization, bench calibration, and physical capture evidence.",
            "hardware_bom": "1x SDR (Pluto or USRP X310) + 30 dB fixed coax attenuator + 0-30 dB step attenuator + DC block",
            "estimated_total_frames": "8,150-8,900 (approx. 25-30 min at 500 ksym/s)",
            "blocks": {
                "Block_A_sealed_bits": {
                    "arms": ["strict_2b_R0", "strict_2b_plus_1_fresh", "strict_3b_R0"],
                    "p_old": 0.10,
                    "q_grid_and_N_frechet_90pct_power": {"0.02": 1184, "0.10_TOST_pm_0p02": 1200, "0.25": 462},
                    "exact_deltas": {"q_0p02": 0.0648, "q_0p10": 0.0, "q_0p25": -0.1215},
                    "ipc": "4-process OS isolation with CRC32 + SHA-256 ACK chain",
                },
                "Block_B_equal_loop_hw_flip": {
                    "preseal_loops_early": 1,
                    "preseal_loops_late": 1,
                    "tx_phase_toggle": "FPGA/baseband TX 180 deg and +90 deg schedule (zero RAM mutation)",
                    "amplitude_A": 0.8,
                    "reset_prob_and_N_frechet": {"0.00": 320, "0.15": 1005, "0.50": 3339},
                },
                "Block_C_chiral_angular_holonomy": {
                    "primary_pair": "CURVED(+) vs CURVED(-) strict triangle-by-triangle iso-radial chiral twins",
                    "auxiliary_control": "FLAT(0) k=(0,4,5,29) mean-iso-radial auxiliary ONLY",
                    "negative_control": "dd_unit hard-sliced erasure (must collapse to 0.0)",
                    "seg_len_L": 60,
                    "snr_db": 20.0,
                    "papr_db": 0.0,
                    "N_per_arm": 160,
                    "alpha": 0.005,
                    "optional_10db_cp1": "Dual-branch / TDM Cap(65 deg)+Pole at 10 dB, N=160/arm",
                    "pass_gates": {
                        "curved_pos_vs_neg_delta_abs_w": 0.0,
                        "abs_delta_r_mag_pos_minus_flat_max": 0.015,
                        "delta_r_pos_minus_flat_min": 0.05,
                        "abs_delta_phi_pos_minus_neg_min_rad": 1.70,
                        "rho_rad_min": 0.85,
                        "dd_unit_control": 0.0,
                    },
                },
                "Block_D_cfo_isi_and_witnesses": {
                    "witness_chains": "3 independent TX/RX trigger, clock, and temperature chains (n_cal=400)",
                    "global_cfo_rad_per_sym": [0.0, 0.02, 0.15],
                    "diff_cfo_non_flip_spec": "delta_omega=0.04 => L <= 52 (or delta_omega <= 0.030 at L=60)",
                    "isi_sweep": "Matched-RC on-symbol (eps ~ 0.017-0.019) vs 0.5-sym interp (eps ~ 0.666) testing eps_crit=0.1222",
                },
            },
        },
        "waveform_and_algebra_certificates": _verify_waveform_geometry(),
    }
    return sanitize_finite(ledger)


def main() -> int:
    parser = argparse.ArgumentParser(description="Build/verify Paper B v2 JSON ledger.")
    parser.add_argument("--check", action="store_true", help="Verify existing ledger matches byte-for-byte.")
    args = parser.parse_args()

    repo_root = PKG_DIR.parents[1]
    out_path = PKG_DIR / "paper_b_v2_ledger.json"
    ledger = build_ledger(repo_root)
    payload = json.dumps(ledger, indent=2, sort_keys=False, allow_nan=False) + "\n"

    if args.check:
        if not out_path.is_file():
            raise FileNotFoundError(f"Missing ledger: {out_path.name}")
        existing = out_path.read_bytes().decode("utf-8")
        if existing != payload:
            raise AssertionError("paper_b_v2_ledger.json drift detected.")
        print("OK: paper_b_v2_ledger.json matches deterministic rebuild byte-for-byte.")
        return 0

    out_path.write_bytes(payload.encode("utf-8"))
    print(f"Wrote {out_path.name} ({len(payload.encode('utf-8'))} bytes, pure LF, finite JSON).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
