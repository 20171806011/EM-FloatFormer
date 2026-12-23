"""Unit & contract verification tests for `research/stage22_glrt_calib`.

Covers:
1. CFO safe half-width exact `2*pi/Delta_t` complex period, strict `< pi/256` open interval,
   IEEE-754 `[-pi, pi)` principal branch, antipodal collision at `+-pi/256`, and legacy `0.05`
   rejection.
2. Non-silent Q4 `+-pi` / `+-pi/2` rejection, Q4-alone uncertified fail-closed gate,
   block-128 aligned-start blinding detection, and cross-check mismatch rejection.
3. Strictly separated provenance certificates for algebraic `CRT(256, 255)` existence vs.
   empirical noisy `>= 30 dB` coverage (including exact analytical z-margin check).
4. GLRT calibrator conventions, exact `max(0.25, 3*sqrt(...))` values, quadratic plug-in
   `sigma2_hat`, product-noise kurtosis theory vs. empirical, `UNCERTIFIED` poison pills,
   and full verification of `glrt_calibration_table.json`.
5. Package hygiene: pure LF, UTF-8 no BOM, zero host paths/usernames/emails, finite JSON.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import re
import unittest

import numpy as np

try:
    import torch

    torch.set_num_threads(1)
except ImportError:  # pragma: no cover
    pass

from research.stage22_glrt_calib.cfo_safe_halfwidth import (
    admit_two_half_cfo,
    build_cfo_provenance_bundle,
    build_crt_algebraic_certificate,
    build_crt_noisy_coverage_certificate,
    build_dyadic_noisy_coverage_certificate,
    build_two_half_geometry_contract,
    cfo_safe_halfwidth,
    clopper_pearson_one_sided_lower,
    q4_alias_class,
    q4_naive_fold_estimate,
    reject_q4_silent_alias,
    two_half_complex_period,
    two_half_safe_halfwidth,
    unwrap_branch_aware_dyadic_ladder,
    wrap_principal_neg_pi_to_pi,
)
from research.stage22_glrt_calib.glrt_calibrator import (
    MIN_PRIMARY_AMP,
    REGIME_NAMES,
    SNR_GRID_DB,
    SNR_GRID_DB_W,
    W_CALIBRATION_GRID,
    _assert_finite_json,
    _theoretical_product_noise_excess_kurtosis,
    bernstein_subexp_threshold,
    calibrated_glrt_threshold,
    candidate_threshold,
    classify_regime_certification,
    clopper_pearson_one_sided_upper,
    estimate_effective_sigma2,
    load_glrt_calibration_table_w,
    pre_glrt_pa_clip_and_flatness_gate,
    pilot_flatness_metric,
    plugin_sigma2_from_residual_power,
    run_glrt_calibration,
)

PKG_DIR = Path(__file__).resolve().parents[1]
TABLE_PATH = PKG_DIR / "glrt_calibration_table.json"


class TestCFOSafeHalfWidth(unittest.TestCase):
    def test_exact_period_and_safe_halfwidth(self) -> None:
        period = two_half_complex_period(256.0)
        hw = two_half_safe_halfwidth(256.0)
        self.assertAlmostEqual(period, math.pi / 128.0, places=15)
        self.assertAlmostEqual(hw, math.pi / 256.0, places=15)
        self.assertAlmostEqual(hw, 0.5 * period, places=15)

        geom = build_two_half_geometry_contract(512)
        self.assertEqual(geom["delta_t_samples"], 256.0)
        self.assertEqual(geom["time_unit"], "discrete_baseband_samples")
        self.assertEqual(geom["principal_branch"], "[-pi, pi)")
        self.assertFalse(geom["is_legacy_0p05_alias_free"])
        self.assertGreater(geom["legacy_0p05_periods_spanned"], 2.0)
        self.assertAlmostEqual(geom["legacy_0p05_ratio_to_safe_halfwidth"], 0.05 / (math.pi / 256.0), places=12)
        self.assertTrue(geom["antipodal_boundary_check"]["collides_on_circle"])
        self.assertAlmostEqual(
            geom["two_half_vs_full_mf_crb_variance_ratio"],
            (4.0 / 3.0) * (1.0 - 1.0 / (512.0 ** 2)),
            places=15,
        )

    def test_principal_branch_edge_cases(self) -> None:
        angles = [0.0, -0.0, math.pi, -math.pi, math.pi - 1e-16, -math.pi - 1e-16, 17.3, -29.7]
        for ang in angles:
            w = wrap_principal_neg_pi_to_pi(ang)
            self.assertGreaterEqual(w, -math.pi)
            self.assertLess(w, math.pi)
        self.assertEqual(wrap_principal_neg_pi_to_pi(math.pi), -math.pi)
        self.assertEqual(wrap_principal_neg_pi_to_pi(-math.pi), -math.pi)
        self.assertEqual(wrap_principal_neg_pi_to_pi(-0.0), 0.0)
        with self.assertRaises(ValueError):
            wrap_principal_neg_pi_to_pi(float("nan"))
        with self.assertRaises(ValueError):
            wrap_principal_neg_pi_to_pi(float("inf"))

    def test_two_half_admission_strict_open_interval(self) -> None:
        hw = math.pi / 256.0
        # Strictly inside succeeds
        ok = admit_two_half_cfo(0.010, delta_t_samples=256.0)
        self.assertTrue(ok["admitted"])
        self.assertEqual(ok["status"], "CERTIFIED_SAFE_HALFWIDTH")

        # Exact boundaries +-pi/256 MUST be rejected (strict open interval)
        for edge in (+hw, -hw, math.pi / 128.0, 0.05, -0.05, float("nan")):
            res = admit_two_half_cfo(edge, delta_t_samples=256.0)
            self.assertFalse(res["admitted"], f"Should reject {edge}")

        # Error margin shrinks effective half-width
        marg = admit_two_half_cfo(0.011, delta_t_samples=256.0, error_margin_rad=0.002)
        self.assertFalse(marg["admitted"])
        self.assertEqual(marg["reason"], "REJECT_EXCEEDS_SAFE_HALFWIDTH")

        # Wrong time unit rejected fail-closed
        bad_unit = admit_two_half_cfo(0.001, delta_t_samples=256.0, time_unit="seconds")
        self.assertFalse(bad_unit["admitted"])
        self.assertEqual(bad_unit["reason"], "REJECT_TIME_UNIT_MISMATCH")

        # Expected true range outside safe half-width rejected
        bad_rng = admit_two_half_cfo(0.001, delta_t_samples=256.0, expected_true_max_abs_nu=0.05)
        self.assertFalse(bad_rng["admitted"])
        self.assertEqual(bad_rng["reason"], "REJECT_TRUE_RANGE_EXCEEDS_SAFE_HALFWIDTH")


class TestQ4NonSilentRejection(unittest.TestCase):
    def test_q4_pi_and_half_pi_never_silently_mapped_to_zero(self) -> None:
        # Confirm legacy F^4 silently folds +-pi and +-pi/2 to 0.0
        for bad in (+math.pi, -math.pi, 0.5 * math.pi, -0.5 * math.pi):
            self.assertAlmostEqual(q4_naive_fold_estimate(bad), 0.0, places=15)
            verdict = reject_q4_silent_alias(bad)
            self.assertFalse(verdict["admitted"])
            self.assertTrue(verdict["silent_zero_remap_forbidden"])
            self.assertIn("REJECT_Q4_", verdict["reason"])

        # Congruence class of +pi and -pi matches identically
        self.assertEqual(q4_alias_class(+math.pi), q4_alias_class(-math.pi))
        self.assertEqual(len(q4_alias_class(0.02)), 4)

        # Out-of-branch 0.35*pi rejected
        out_br = reject_q4_silent_alias(0.35 * math.pi)
        self.assertFalse(out_br["admitted"])
        self.assertEqual(out_br["reason"], "REJECT_Q4_OUT_OF_PRINCIPAL_BRANCH")

        # Q4 alone without external range or cross-check cannot certify absence of +-pi alias
        alone = reject_q4_silent_alias(None, q4_omega_hat_rad=0.0)
        self.assertFalse(alone["admitted"])
        self.assertEqual(alone["reason"], "REJECT_Q4_ALONE_CANNOT_CERTIFY_NO_PI_ALIAS")

        # Block-128 aligned starts blind mod-4 shifts
        aligned = reject_q4_silent_alias(0.02, start_samples=(512, 2048, 3584, 5632))
        self.assertFalse(aligned["admitted"])
        self.assertTrue(aligned["aligned_start_mod4_blind"])

        # Cross-check mismatch catches k*pi/2 alias
        mismatch = reject_q4_silent_alias(
            None,
            q4_omega_hat_rad=0.0,
            cross_check_omega_rad=0.5 * math.pi,
            start_samples=(512, 2049, 3586, 5635),
        )
        self.assertFalse(mismatch["admitted"])
        self.assertEqual(mismatch["detected_k_mod4_alias"], 1)

        # Clean shifted-start in-branch verified estimate passes
        clean = reject_q4_silent_alias(
            0.02,
            cross_check_omega_rad=0.02,
            start_samples=(512, 2049, 3586, 5635),
        )
        self.assertTrue(clean["admitted"])
        self.assertFalse(clean["aligned_start_mod4_blind"])


class TestCRTSeparatedCertificates(unittest.TestCase):
    def test_algebraic_crt_certificate_strictly_separate(self) -> None:
        alg = build_crt_algebraic_certificate(256, 255)
        self.assertEqual(alg["gcd"], 1)
        self.assertEqual(alg["bezout_u"], 1)
        self.assertEqual(alg["bezout_v"], -1)
        self.assertTrue(alg["algebraic_existence_verified"])
        self.assertLess(alg["max_noiseless_reconstruction_err_rad"], 1e-12)
        self.assertFalse(alg["certifies_noisy_coverage"])
        self.assertIsNone(alg["min_snr_db_certified"])
        self.assertFalse(alg["depends_on_noisy_certificate"])

        with self.assertRaises(ValueError):
            build_crt_algebraic_certificate(256, 254)

    def test_noisy_crt_coverage_requires_high_snr(self) -> None:
        noisy = build_crt_noisy_coverage_certificate(
            256,
            255,
            snr_grid_db=(0.0, 10.0, 20.0, 30.0),
            n_trials=512,
        )
        self.assertFalse(noisy["derived_from_algebraic_crt"])
        self.assertFalse(noisy["certifies_algebraic_uniqueness"])
        self.assertFalse(noisy["certifies_below_30db"])
        self.assertEqual(noisy["minimum_certified_snr_db"], 30.0)

        by_snr = {row["snr_db"]: row for row in noisy["snr_coverage_table"]}
        # Verify exact analytical z-margin: pi/16 = 0.19635 at 0 dB, 0.6209 at 10 dB, 1.9635 at 20 dB, 6.209 at 30 dB
        self.assertAlmostEqual(by_snr[0.0]["independent_lag_model"]["z_margin_sigma"], math.pi / 16.0, places=4)
        self.assertAlmostEqual(by_snr[10.0]["independent_lag_model"]["z_margin_sigma"], (math.pi / 16.0) * math.sqrt(10.0), places=4)
        self.assertAlmostEqual(by_snr[20.0]["independent_lag_model"]["z_margin_sigma"], (math.pi / 16.0) * 10.0, places=4)
        self.assertAlmostEqual(by_snr[30.0]["independent_lag_model"]["z_margin_sigma"], (math.pi / 16.0) * (10.0 ** 1.5), places=4)

        self.assertEqual(by_snr[0.0]["coverage_status"], "UNCERTIFIED_CYCLE_SLIP_RISK")
        self.assertEqual(by_snr[10.0]["coverage_status"], "UNCERTIFIED_CYCLE_SLIP_RISK")
        self.assertEqual(by_snr[20.0]["coverage_status"], "UNCERTIFIED_CYCLE_SLIP_RISK")
        self.assertEqual(by_snr[30.0]["coverage_status"], "CERTIFIED_HIGH_SNR_ONLY")

        # Exact Clopper-Pearson identity check: 0/64 upper bound ~ 0.0457
        self.assertAlmostEqual(clopper_pearson_one_sided_upper(0, 64, 0.05), 1.0 - 0.05 ** (1.0 / 64.0), places=12)
        self.assertAlmostEqual(clopper_pearson_one_sided_lower(64, 64, 0.05), 0.05 ** (1.0 / 64.0), places=12)

        bundle = build_cfo_provenance_bundle(crt_n_trials=256)
        self.assertTrue(bundle["crt_certificates_strictly_separated"]["provenance_disjoint"])


class TestGLRTCalibrator(unittest.TestCase):
    def test_exact_candidate_threshold_formula_and_plugin_inverse(self) -> None:
        w = 512
        ln_term = math.log(16.0 * w) / w
        self.assertAlmostEqual(candidate_threshold(1.0, w), 3.0 * math.sqrt(3.0 * ln_term), places=12)
        self.assertAlmostEqual(candidate_threshold(10.0 ** (-0.5), w), 3.0 * math.sqrt((2.0 * 10.0 ** (-0.5) + 0.1) * ln_term), places=12)
        # 10 dB and 20 dB are clamped up to 0.25 floor
        self.assertEqual(candidate_threshold(0.1, w), 0.25)
        self.assertEqual(candidate_threshold(0.01, w), 0.25)
        self.assertGreater(bernstein_subexp_threshold(1.0, w), 0.25)

        # Quadratic plug-in roundtrip
        s2_vals = np.array([0.01, 0.1, 0.316227766, 1.0])
        p_res = (2.0 * s2_vals + s2_vals * s2_vals) * (510.0 / 512.0)
        np.testing.assert_allclose(plugin_sigma2_from_residual_power(p_res, 512), s2_vals, rtol=1e-12, atol=1e-12)

        # Theoretical excess kurtosis at 0 dB (sigma^2 = 1) equals exact 5/3
        self.assertAlmostEqual(_theoretical_product_noise_excess_kurtosis(1.0), 5.0 / 3.0, places=12)
        self.assertEqual(pilot_flatness_metric(np.ones(512)), 1.0)
        comb = np.zeros(512)
        comb[::128] = math.sqrt(128.0)
        self.assertEqual(pilot_flatness_metric(comb), 0.0)

    def test_out_of_envelope_tagged_uncertified(self) -> None:
        cases = [
            {"snr_db": -5.0, "regime": "valid_single_peak", "pilot_flatness_tmpl": 1.0, "nu_rad_per_sample": 0.0},
            {"snr_db": 15.0, "regime": "valid_single_peak", "pilot_flatness_tmpl": 1.0, "nu_rad_per_sample": 0.0},
            {"snr_db": 10.0, "regime": "unknown_regime", "pilot_flatness_tmpl": 1.0, "nu_rad_per_sample": 0.0},
            {"snr_db": 20.0, "regime": "witness_H", "pilot_flatness_tmpl": 0.0, "nu_rad_per_sample": 0.0},
            {"snr_db": 20.0, "regime": "valid_single_peak", "pilot_flatness_tmpl": 1.0, "nu_rad_per_sample": math.pi / 256.0},
            {"snr_db": 20.0, "regime": "valid_single_peak", "pilot_flatness_tmpl": 1.0, "nu_rad_per_sample": 0.05},
            {"snr_db": 20.0, "regime": "colored_noise", "pilot_flatness_tmpl": 1.0, "nu_rad_per_sample": 0.0},
            {"snr_db": 20.0, "regime": "aliased_pi_128", "pilot_flatness_tmpl": 1.0, "nu_rad_per_sample": 0.0},
            {"snr_db": 20.0, "regime": "valid_single_peak", "pilot_flatness_tmpl": 1.0, "nu_rad_per_sample": float("nan")},
        ]
        for kw in cases:
            res = classify_regime_certification(**kw)
            self.assertEqual(res["certification_status"], "UNCERTIFIED", f"Expected UNCERTIFIED for {kw}")

    def test_fast_deterministic_calibration_run(self) -> None:
        r1 = run_glrt_calibration(snr_grid_db=(0.0, 20.0), n_cal=64, n_eval=64, include_cfo_bundle=False)
        r2 = run_glrt_calibration(snr_grid_db=(0.0, 20.0), n_cal=64, n_eval=64, include_cfo_bundle=False)
        _assert_finite_json(r1)
        self.assertEqual(
            r1["regime_matrix"]["0dB"]["valid_single_peak"]["sec_peak_post_peak1_stats"]["mean"],
            r2["regime_matrix"]["0dB"]["valid_single_peak"]["sec_peak_post_peak1_stats"]["mean"],
        )

    def test_committed_calibration_table_contract(self) -> None:
        self.assertTrue(TABLE_PATH.exists(), f"Missing {TABLE_PATH}")
        data = json.loads(TABLE_PATH.read_text(encoding="utf-8"))
        _assert_finite_json(data)

        # All 4 SNRs x 7 regimes present
        self.assertEqual(data["simulation_config"]["snr_grid_db"], list(SNR_GRID_DB))
        self.assertEqual(data["simulation_config"]["regimes"], list(REGIME_NAMES))
        self.assertEqual(data["summary_findings"]["total_cells"], 28)
        self.assertGreater(data["summary_findings"]["uncertified_cell_count"], 0)

        # Expected R^2 at 0 dB = 0.250
        self.assertAlmostEqual(data["calibration_by_snr"]["0dB"]["expected_single_tone_R2"], 0.25, places=12)

        # All core Dot2API #58 Amendment #4 mechanisms empirically confirmed
        mech = data["summary_findings"]["key_dot58_mechanisms_verified"]
        for name, flag in mech.items():
            self.assertTrue(flag, f"Expected mechanism verified: {name}")

        # Out-of-envelope colored_noise and aliased_pi_128 tagged UNCERTIFIED at every SNR
        for snr_db in SNR_GRID_DB:
            sk = f"{snr_db:.0f}dB"
            self.assertEqual(data["regime_matrix"][sk]["colored_noise"]["certification_status"], "UNCERTIFIED")
            self.assertEqual(data["regime_matrix"][sk]["aliased_pi_128"]["certification_status"], "UNCERTIFIED")
            self.assertEqual(data["regime_matrix"][sk]["valid_single_peak"]["certification_status"], "CERTIFIED_IN_ENVELOPE")

        # Separate CRT provenance certificates embedded and verified disjoint
        crt = data["cfo_safe_halfwidth_bundle"]["crt_certificates_strictly_separated"]
        self.assertTrue(crt["provenance_disjoint"])
        self.assertFalse(crt["algebraic_existence_certificate"]["certifies_noisy_coverage"])
        self.assertFalse(crt["noisy_coverage_certificate"]["derived_from_algebraic_crt"])
        self.assertEqual(crt["noisy_coverage_certificate"]["minimum_certified_snr_db"], 30.0)


class TestGLRTv21WAndDyadicLadder(unittest.TestCase):
    def test_estimate_effective_sigma2_scale_invariance_contiguous_and_lltf(self) -> None:
        rng = np.random.Generator(np.random.PCG64(22031))
        sigma0_sq = 0.10  # 10 dB
        sigma_iq = math.sqrt(0.5 * sigma0_sq)
        w = 512
        quiet_unit = rng.normal(0.0, sigma_iq, size=4096) + 1j * rng.normal(0.0, sigma_iq, size=4096)
        p_res_unit = (2.0 * sigma0_sq + sigma0_sq * sigma0_sq) * (float(w - 2) / float(w))
        h_ltf = np.exp(1j * rng.uniform(-math.pi, math.pi, size=52))
        l1_unit = h_ltf + rng.normal(0.0, sigma_iq, size=52) + 1j * rng.normal(0.0, sigma_iq, size=52)
        l2_unit = h_ltf + rng.normal(0.0, sigma_iq, size=52) + 1j * rng.normal(0.0, sigma_iq, size=52)

        q_vals_eff: list[float] = []
        contig_vals_eff: list[float] = []
        ltf_vals_eff: list[float] = []
        for p_sig in (0.05, 1.0, 10.0):
            amp = math.sqrt(p_sig)
            s2_q, src_q = estimate_effective_sigma2(amp * quiet_unit, p_sig * p_sig * p_res_unit, p_sig, w)
            self.assertEqual(src_q, "off_burst_quiet_scaled")
            q_vals_eff.append(s2_q)

            s2_c, src_c = estimate_effective_sigma2(np.empty(0, dtype=np.complex128), p_sig * p_sig * p_res_unit, p_sig, w)
            self.assertEqual(src_c, "residual_power_plugin_scaled")
            self.assertGreater(s2_c, 0.0)
            self.assertAlmostEqual(s2_c, 0.100, delta=0.005)
            contig_vals_eff.append(s2_c)

            s2_l, src_l = estimate_effective_sigma2(None, 0.0, p_sig, 52, lltf_pair=(amp * l1_unit, amp * l2_unit))
            self.assertEqual(src_l, "paired_lltf")
            ltf_vals_eff.append(s2_l)

        for seq in (q_vals_eff, contig_vals_eff, ltf_vals_eff):
            self.assertLess(max(seq) - min(seq), 1e-12)

        # Verify exact ||L1 - L2||_2^2 / (2 * 52) at unit power
        expected_ltf = float(np.sum(np.abs(l1_unit - l2_unit) ** 2) / (2.0 * 52.0))
        self.assertAlmostEqual(ltf_vals_eff[1], expected_ltf, places=12)

    def test_pre_glrt_pa_clip_and_flatness_gate(self) -> None:
        rng = np.random.Generator(np.random.PCG64(22032))
        # Clean constant-modulus QPSK must PASS without false clipping trigger
        qpsk = np.exp(1j * (0.25 * math.pi + 0.5 * math.pi * rng.integers(0, 4, size=512)))
        ok_cm, reasons_cm = pre_glrt_pa_clip_and_flatness_gate(qpsk)
        self.assertTrue(ok_cm, reasons_cm)
        self.assertEqual(reasons_cm, [])

        # Hard polar PA-clipped 16QAM must emit CLIPPED_PA_NONLINEAR_OOD
        qam_levels = np.array([-3.0, -1.0, 1.0, 3.0]) / math.sqrt(10.0)
        iq_16qam = rng.choice(qam_levels, size=1024) + 1j * rng.choice(qam_levels, size=1024)
        ok_16, reasons_16 = pre_glrt_pa_clip_and_flatness_gate(iq_16qam)
        self.assertFalse(ok_16)
        self.assertIn("HIGH_PAPR_NON_CM", reasons_16)

        # Clip polar magnitude at 0.90 (forces >10% samples onto ceiling rail even if PAPR drops)
        mag = np.abs(iq_16qam)
        clipped_polar = np.where(mag > 0.90, iq_16qam * (0.90 / np.maximum(mag, 1e-12)), iq_16qam)
        ok_clip, reasons_clip = pre_glrt_pa_clip_and_flatness_gate(clipped_polar)
        self.assertFalse(ok_clip)
        self.assertIn("CLIPPED_PA_NONLINEAR_OOD", reasons_clip)

        # Cartesian I/Q rail clipping must also emit CLIPPED_PA_NONLINEAR_OOD
        noisy_iq = qpsk + 0.3 * (rng.normal(size=512) + 1j * rng.normal(size=512))
        rail_clipped = np.clip(noisy_iq.real, -0.85, 0.85) + 1j * np.clip(noisy_iq.imag, -0.85, 0.85)
        ok_rail, reasons_rail = pre_glrt_pa_clip_and_flatness_gate(rail_clipped)
        self.assertFalse(ok_rail)
        self.assertIn("CLIPPED_PA_NONLINEAR_OOD", reasons_rail)

    def test_glrt_calibration_table_w_and_w52_q99_lt_0p35(self) -> None:
        tbl_w = load_glrt_calibration_table_w()
        _assert_finite_json(tbl_w, "glrt_calibration_table_w")
        self.assertEqual(tbl_w["schema_version"], "stage22_glrt_calibration_table_w_v2_1")
        self.assertEqual(tuple(tbl_w["w_grid"]), W_CALIBRATION_GRID)
        self.assertEqual(tuple(tbl_w["snr_grid_db"]), SNR_GRID_DB_W)
        self.assertEqual(MIN_PRIMARY_AMP, 0.35)

        # W = 52 (802.11a L-LTF) conformal_99 < 0.35 across WiFi operating SNRs (>= 10 dB)
        for snr_db in (10.0, 15.0, 20.0, 25.0, 30.0):
            s2 = 10.0 ** (-snr_db / 10.0)
            thr, tag = calibrated_glrt_threshold(s2, window_len=52, level="conformal_99")
            self.assertEqual(tag, "CALIBRATED_CONFORMAL_TABLE_W")
            self.assertLess(thr, 0.35, f"Expected W=52 q99 < 0.35 at {snr_db} dB, got {thr}")

        # Monotonicity across s2_eff for every tabulated W
        for w in W_CALIBRATION_GRID:
            prev = 0.0
            for snr_db in (30.0, 20.0, 10.0, 5.0, 0.0, -10.0):
                s2 = 10.0 ** (-snr_db / 10.0)
                t_val, tag = calibrated_glrt_threshold(s2, window_len=w, level="conformal_99")
                self.assertEqual(tag, "CALIBRATED_CONFORMAL_TABLE_W")
                self.assertGreater(t_val, prev)
                prev = t_val

        # Extrapolation, non-grid window scaling, and colored real RF tags
        t_hi, tag_hi = calibrated_glrt_threshold(1e-4, window_len=512, level="conformal_99")
        self.assertEqual(tag_hi, "BERNSTEIN_EXTRAPOLATED")
        self.assertGreater(t_hi, 0.0)
        t_sc, tag_sc = calibrated_glrt_threshold(0.1, window_len=128, level="conformal_99")
        self.assertEqual(tag_sc, "UNCERTIFIED_WINDOW_SCALED")
        self.assertGreater(t_sc, 0.0)
        _, tag_rf = calibrated_glrt_threshold(0.1, window_len=52, level="conformal_99", colored_real_rf=True)
        self.assertEqual(tag_rf, "UNCERTIFIED_COLORED_REAL_RF")

    def test_parameterized_cfo_safe_halfwidth_and_dyadic_ladder(self) -> None:
        self.assertAlmostEqual(cfo_safe_halfwidth(256), math.pi / 256.0, places=15)
        self.assertAlmostEqual(cfo_safe_halfwidth(64), math.pi / 64.0, places=15)
        self.assertAlmostEqual(cfo_safe_halfwidth(16), math.pi / 16.0, places=15)
        with self.assertRaises(ValueError):
            cfo_safe_halfwidth(0)

        # Verify P2-E dyadic ladder recovers q=-1 and large CFO at 0 dB across W=512 and W=1024
        for w, nu_true in ((512, 0.025), (1024, 0.0225)):
            tau = np.arange(w, dtype=np.float64) - 0.5 * float(w - 1)
            rng = np.random.Generator(np.random.PCG64(22035 + w))
            sigma_iq = math.sqrt(0.5 * 1.0)  # 0 dB
            pilot = np.exp(1j * 0.5 * math.pi * rng.integers(0, 4, size=w))
            fu = pilot + rng.normal(0.0, sigma_iq, size=w) + 1j * rng.normal(0.0, sigma_iq, size=w)
            sv = pilot * np.exp(1j * (0.7 + nu_true * tau))
            sv[w // 2 :] = -sv[w // 2 :]
            fv = sv + rng.normal(0.0, sigma_iq, size=w) + 1j * rng.normal(0.0, sigma_iq, size=w)
            nu_hat, q_hat, diag = unwrap_branch_aware_dyadic_ladder(np.conj(fu) * fv, window_len=w)
            self.assertEqual(q_hat, -1)
            self.assertLess(abs(nu_hat - nu_true), math.pi / float(w))
            self.assertEqual(max(diag["lags"]), w // 2)

        cert = build_dyadic_noisy_coverage_certificate(
            window_len=512, snr_grid_db=(0.0, 10.0), n_trials=64, true_nu_rad=0.025, true_q=-1, min_reliability_cp95_lb=0.90
        )
        self.assertFalse(cert["derived_from_algebraic_crt"])
        self.assertEqual(cert["snr_coverage_table"][0]["ok_count"], 64)


class TestPackageHygiene(unittest.TestCase):
    def test_pure_lf_no_bom_no_host_paths_or_emails_and_finite_json(self) -> None:
        # Build forbidden markers dynamically so this test file contains zero literal leaks
        email_re = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
        win_user_re = re.compile(r"[A-Za-z]:" + chr(92) * 2 + "Users" + chr(92) * 2, re.IGNORECASE)
        posix_home_re = re.compile(r"/(?:home|Users)/[A-Za-z0-9_.-]+/")

        for path in sorted(PKG_DIR.rglob("*")):
            if not path.is_file():
                continue
            self.assertNotIn("__pycache__", path.parts, f"Unexpected __pycache__ file: {path}")
            raw = path.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM forbidden: {path}")
            self.assertNotIn(b"\r\n", raw, f"CRLF forbidden: {path}")
            text = raw.decode("utf-8")
            self.assertIsNone(win_user_re.search(text), f"Windows host path leak in {path}")
            self.assertIsNone(posix_home_re.search(text), f"POSIX home path leak in {path}")
            self.assertIsNone(email_re.search(text), f"Email leak in {path}")
            if path.suffix == ".json":
                obj = json.loads(text)
                _assert_finite_json(obj, str(path.name))


if __name__ == "__main__":
    unittest.main()
