"""Fast Pure-CPU Unit Tests for Paper B v2 Package."""

from __future__ import annotations

import json
import math
import unittest
from pathlib import Path

import numpy as np

from publication.stage22_paper_b_v2 import check_paper_b_v2
from publication.stage22_paper_b_v2.pb_v2_protocol import (
    BARKER26_SEQ,
    EPS_ISI_CRIT_UNIVERSAL,
    PRINCIPAL_BRANCH_PHASE_BOUND_RAD,
    build_3blk_qpsk_waveforms,
    canonical_power,
    decomposed_holonomy_metrics,
    ece_10bin,
    fit_apply_jeffreys_bin_calibrator,
    fitz_cfo_est,
    kay_cfo_est,
    mc_tail_pvalue_phipson_smyth,
    moose_cfo_est,
    nested_5fold_voi_trigger,
    pluto_phase_pure_receiver_score,
    qpsk_hard_slice,
    qpsk_soft_llr_post_err,
    tie_aware_auroc,
    unit_project,
    wilson_4seg_triangles,
    zero_phase_control,
)

PKG_DIR = Path(__file__).resolve().parents[1]


class TestPaperBV2Protocol(unittest.TestCase):
    def test_3blk_qpsk_exact_geometry_and_flat_aux(self) -> None:
        wf = build_3blk_qpsk_waveforms(20)
        cp = decomposed_holonomy_metrics(np.concatenate(wf["CURVED_POS"]))
        cn = decomposed_holonomy_metrics(np.concatenate(wf["CURVED_NEG"]))
        fl = decomposed_holonomy_metrics(np.concatenate(wf["FLAT_AUX"]))
        fl_tris = wilson_4seg_triangles(np.concatenate(wf["FLAT_AUX"]))

        self.assertAlmostEqual(cp["w_abs_mean"], 5.0 / 27.0, places=12)
        self.assertAlmostEqual(cp["r_mag"], 22.0 / 27.0, places=12)
        self.assertAlmostEqual(cp["phi_rad"], math.atan(4.0 / 3.0), places=12)
        self.assertAlmostEqual(cp["r_phi"], 2.0 / math.sqrt(5.0), places=12)
        self.assertAlmostEqual(cp["ang_share"], 27.0 / 148.0, places=12)
        self.assertAlmostEqual(cp["w_abs_std"], 0.0, places=12)

        self.assertAlmostEqual(cn["phi_rad"], -math.atan(4.0 / 3.0), places=12)
        self.assertAlmostEqual(cn["r_mag"], cp["r_mag"], places=12)
        self.assertAlmostEqual(cn["r_phi"], cp["r_phi"], places=12)

        # FLAT(0) matches mean |W_c| = 5/27 while remaining heterogeneous across triangles
        self.assertAlmostEqual(fl["w_abs_mean"], 5.0 / 27.0, places=12)
        self.assertAlmostEqual(fl["r_phi"], 0.0, places=12)
        self.assertGreater(fl["w_abs_std"], 0.29)
        self.assertAlmostEqual(fl_tris[0]["w_abs"], 0.698148148148148, places=6)
        self.assertAlmostEqual(fl_tris[1]["w_abs"], 0.004814814814815, places=6)

        # Global CFO is an exact unitary isometry of W_c
        t = np.arange(240, dtype=np.float64)
        for omega in (0.0, 0.02, 0.15):
            shifted = np.concatenate(wf["CURVED_POS"]) * np.exp(1j * omega * t)
            ms = decomposed_holonomy_metrics(shifted)
            self.assertAlmostEqual(ms["phi_rad"], math.atan(4.0 / 3.0), places=11)
            self.assertAlmostEqual(ms["r_mag"], 22.0 / 27.0, places=11)

        # DD-slicing on interior QPSK lattice erases angular holonomy to machine zero
        rot = (1.0 + 1.0j) / math.sqrt(2.0)
        aligned = np.concatenate(wf["CURVED_POS"]) * rot
        dd = unit_project(aligned) * np.conj(qpsk_hard_slice(aligned))
        md = decomposed_holonomy_metrics(dd)
        self.assertLess(md["r"], 1e-14)
        self.assertLess(md["r_phi"], 1e-14)

    def test_classical_cfo_estimators_and_soft_llr(self) -> None:
        n = 128
        omega_true = 0.012
        tone = np.exp(1j * omega_true * np.arange(n, dtype=np.float64))
        self.assertAlmostEqual(moose_cfo_est(tone), omega_true, places=10)
        self.assertAlmostEqual(fitz_cfo_est(tone, max_lag=16), omega_true, places=10)
        self.assertAlmostEqual(kay_cfo_est(tone), omega_true, places=10)

        clean_qpsk = np.full(100, (1.0 + 1.0j) / math.sqrt(2.0), dtype=np.complex128)
        noisy_qpsk = clean_qpsk + 0.45 * np.array(
            [(-1) ** i + 1j * ((-1) ** (i // 2)) for i in range(100)], dtype=np.complex128
        )
        self.assertLess(qpsk_soft_llr_post_err(clean_qpsk, sigma2=0.05), 0.01)
        self.assertGreater(
            qpsk_soft_llr_post_err(noisy_qpsk, sigma2=0.50),
            qpsk_soft_llr_post_err(clean_qpsk, sigma2=0.05),
        )

    def test_adaptive_quantile_calibration_fixes_bin0_collapse(self) -> None:
        rng = np.random.default_rng(123)
        # Train split mimics 7-capture LOCO (~27.5% positive) with all r_phi inside [0, 0.05)
        s_tr_neg = np.clip(0.002 + 0.001 * rng.standard_normal(580), 1e-5, 0.008)
        s_tr_pos = np.clip(0.014 + 0.002 * rng.standard_normal(220), 0.009, 0.03)
        s_tr = np.concatenate([s_tr_neg, s_tr_pos])
        y_tr = np.concatenate([np.zeros(580), np.ones(220)])
        # Held-out 0 dB capture mimics f433_snr0 (~99.2% positive, scores in [0.009, 0.03])
        s_te = np.clip(0.014 + 0.002 * rng.standard_normal(236), 0.009, 0.03)
        y_te = np.ones(236)
        y_te[:2] = 0.0
        p_fix = fit_apply_jeffreys_bin_calibrator(s_tr, y_tr, s_te, mode="fixed_sec83")
        p_adp = fit_apply_jeffreys_bin_calibrator(s_tr, y_tr, s_te, mode="adaptive_quantile", n_bins=8)
        ece_fix = ece_10bin(p_fix, y_te)
        ece_adp = ece_10bin(p_adp, y_te)
        self.assertGreater(ece_fix, 0.70)
        self.assertLess(ece_adp, 0.06)
        self.assertLess(ece_adp, 0.10 * ece_fix)

    def test_nested_5fold_pareto_voi_beats_tail_on_fer(self) -> None:
        rng = np.random.default_rng(99)
        n_batches = 25
        per_batch = 20
        batch_ids = np.repeat(np.arange(n_batches), per_batch)
        # Scores represent SNR regime proxy: low (<0.2) useless, mid (0.2-0.6) high dFER, high (>0.6) doomed
        scores = rng.uniform(0.0, 1.0, size=n_batches * per_batch)
        delta_ser = np.where(scores < 0.2, 0.0, np.where(scores < 0.6, 0.05, 0.14))
        delta_fer = np.where(scores < 0.2, 0.0, np.where(scores < 0.6, 0.45, 0.0))
        k_map = {b: 5 for b in range(n_batches)}
        res_tail = nested_5fold_voi_trigger(scores, batch_ids, delta_ser, delta_fer, k_map, w_ser=1.0)
        res_blend = nested_5fold_voi_trigger(scores, batch_ids, delta_ser, delta_fer, k_map, w_ser=0.5)
        self.assertEqual(res_blend["total_selected"], n_batches * 5)
        self.assertGreater(res_blend["mean_delta_fer_gain"], res_tail["mean_delta_fer_gain"] + 0.05)

    def test_pluto_phase_pure_l2_zero_phase_exact_constant(self) -> None:
        rng = np.random.default_rng(2026)
        hdr = BARKER26_SEQ * ((1.0 + 1.0j) / math.sqrt(2.0))
        rs = []
        for _ in range(20):
            amp = np.clip(1.0 + 0.4 * rng.standard_normal(126), 0.15, 2.5)
            z = zero_phase_control(amp.astype(np.complex128))
            m_pp = pluto_phase_pure_receiver_score(
                z,
                use_coarse_dc=False,
                use_header_corr_gate=False,
                unit_modulus_cfo=True,
                use_unit_barker_timing=True,
                sps=1,
            )
            rs.append(m_pp["r"])
            self.assertEqual(m_pp["erased"], 0.0)
        self.assertEqual(len(set(round(v, 12) for v in rs)), 1)
        self.assertAlmostEqual(rs[0], 0.0, places=12)

        # Verify Im(dc0)==0 on real positive inputs with Barker-26 header
        amp_test = np.clip(1.08 + 0.55 * rng.standard_normal(126), 0.10, 2.5)
        z_test = zero_phase_control(amp_test.astype(np.complex128))
        m_lit = pluto_phase_pure_receiver_score(
            z_test,
            use_coarse_dc=True,
            use_header_corr_gate=False,
            unit_modulus_cfo=False,
            use_unit_barker_timing=False,
            sps=1,
        )
        self.assertAlmostEqual(m_lit["dc0_imag"], 0.0, places=13)

        # Canonical power is bitwise C4 invariant
        x = np.array([1.2 - 0.7j, -0.3 + 2.1j, 0.0 + 0.0j], dtype=np.complex128)
        p0 = canonical_power(x)
        for k in range(4):
            np.testing.assert_array_equal(canonical_power((1j ** k) * x), p0)

    def test_bounds_and_self_audit(self) -> None:
        self.assertAlmostEqual(EPS_ISI_CRIT_UNIVERSAL, 0.12217977266305664, places=12)
        self.assertEqual(int(math.floor(PRINCIPAL_BRANCH_PHASE_BOUND_RAD / 0.04)), 52)
        self.assertAlmostEqual(mc_tail_pvalue_phipson_smyth(0, 1024), 1.0 / 1025.0, places=15)
        self.assertAlmostEqual(tie_aware_auroc(np.ones(10), np.array([0] * 5 + [1] * 5)), 0.5, places=12)

        # Verify ledger certificate matches exhaustive 0/64 real Gram non-PSD check
        ledger = json.loads((PKG_DIR / "paper_b_v2_ledger.json").read_text(encoding="utf-8"))
        cert = ledger["waveform_and_algebra_certificates"]["real_k4_gram_non_psd_certificate"]
        self.assertEqual(cert["n_sign_assignments_checked"], 64)
        self.assertEqual(cert["n_real_psd_sign_patterns"], 0)
        self.assertLess(cert["max_min_eig_any_real_sign"], -0.15)

        # Full self-audit must pass cleanly including SHA256SUMS
        res = check_paper_b_v2.check_all(PKG_DIR, check_checksums=True)
        self.assertTrue(res["passed"], msg=f"Self-audit failed: {res['errors']}")


if __name__ == "__main__":
    unittest.main()
