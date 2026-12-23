#!/usr/bin/env python3
"""Comprehensive unit, mathematical-certificate, results-artifact, and hygiene tests for Stage 21-O.

Runs standalone without requiring the external 4 GB SDR binary cache (so CI passes directly),
while verifying:
  1. Fail-closed BLOCKED_INTAKE on missing/corrupted manifest files & exact synthetic format fixtures.
  2. Exact sec. 2.1 public RNG determinism, canonical pointwise power C4 invariance, and canonical-P
     RAND_PHASE byte-identity across C4 twins.
  3. Exact tie-aware AUROC (ties=0.5, missing class="NA"), exact cluster-bootstrap matrix speedup
     agreement with brute-force concatenation, 8-bin Beta(1/2, 1/2) posterior calibration, and
     exact matched-k billing controls (WILSON / FIXED_FIRST_K / RANDOM_WOR / NO_READ / HINDSIGHT).
  4. Exact sec. 9.1 R22 A=0.8 d=0.15/0.50 risks, exact integer Pascal c_m critical values,
     exact Frechet interval infimum power, and 2,703/8,689 (alpha=0.025) & 3,630/11,746 (alpha=1/600).
  5. Exact sec. 9.2 R27 (307,333,333,627)/1600 non-identifiability, 3-witness z-inversion (0.15/0.50),
     exhaustive 16-function F(W1,W2) invariance, non-collinear 1+1i Wilson loop, SealedMemoryChannel
     runtime barrier, and common-fault 3-copy rejection even at 100% agreement.
  6. Full verification of results/stage21_o_results.json (finite JSON, strict provenance tags,
     30/30 SHA-256 intake, 449,680,104 entries, O-reproduction, O-corrected, two-level anti-shortcut).
  7. Zero repository hygiene violations (UTF-8, pure LF, zero BOM, zero drive paths, zero private
     directories, zero usernames, zero emails) across every file in stage21_realrf_archive/.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np

PKG_DIR = Path(__file__).resolve().parent.parent
if str(PKG_DIR.parent) not in sys.path:
    sys.path.insert(0, str(PKG_DIR.parent))

from stage21_realrf_archive import archive_intake as intake  # noqa: E402
from stage21_realrf_archive import lv5_identifiability_and_frechet as lv5  # noqa: E402
from stage21_realrf_archive import o_reproduction_and_corrected as o_mod  # noqa: E402

RESULTS_JSON = PKG_DIR / "results" / "stage21_o_results.json"

# Exact mirror of scripts/ci/verify_manifests_and_hygiene.py regex rules
HYGIENE_PATTERNS: dict[str, re.Pattern[str]] = {
    "drive path": re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/"),
    "private directory": re.compile(r"(?i)/(?:users|home|private/var|mnt/data|windows/temp)/"),
    "network share": re.compile(r"(?m)(?:^|[\s'\"])//[a-zA-Z0-9._-]+/"),
    "email": re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}"),
    "credential": re.compile(r"(?:gh[pousr]_|github_pat_|sk-proj-)[A-Za-z0-9_]{16,}"),
    "chat archive": re.compile(r"<(?:USER_REQUEST|conversation_history)>"),
}


def _assert_all_finite(obj: object, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_all_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            _assert_all_finite(v, f"{ctx}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise AssertionError(f"Non-finite float at {ctx}: {obj!r}")


class TestStage21OArchivePackage(unittest.TestCase):
    def test_01_intake_fail_closed_and_synthetic_fixtures(self) -> None:
        # Synthetic endianness, Gray, Barker-13, odd-offset, transpose checks
        synth = intake.run_synthetic_format_fixtures()
        self.assertTrue(synth["all_passed"])
        self.assertTrue(synth["endianness_le_exact"])
        self.assertTrue(synth["gray_qpsk_adjacent_hamming_1_opposite_2"])
        self.assertTrue(synth["barker13_sidelobe_le_1"])
        self.assertTrue(synth["odd_bit_offset_fixture_ok"])
        self.assertTrue(synth["transpose_axis_fixture_ok"])

        # Fail-closed BLOCKED_INTAKE on SHA-256 mismatch
        with tempfile.TemporaryDirectory() as tmp:
            troot = Path(tmp)
            s9a = troot / "stage9a"
            cache = troot / "cache"
            s9a.mkdir()
            (cache / "pluto").mkdir(parents=True)
            dummy = cache / "pluto" / "QPSKlink.mat"
            dummy.write_bytes(b"corrupted-payload")
            bad_manifest = {
                "sources": {},
                "files": [
                    {"name": f"f{i}.dat", "bytes": 17, "sha256": "0" * 64}
                    for i in range(30)
                ],
            }
            bad_manifest["files"][0]["name"] = "pluto/QPSKlink.mat"
            (s9a / "inputs.json").write_text(json.dumps(bad_manifest), encoding="utf-8")
            (s9a / "routing_anchors.json").write_text("[]", encoding="utf-8")
            with self.assertRaises(intake.BlockedIntakeError) as ctx:
                intake.verify_stage9a_manifest_sha256(s9a, cache, verify_all_hashes=True)
            self.assertIn("BLOCKED_INTAKE", str(ctx.exception))

        # Verify capture ordering rule (freq_asc, nominal_snr_asc) 0..8
        fake_anchors = [
            {"capture_id": f"f{f}_snr{s}_QPSK"}
            for f in (2450, 433, 708)
            for s in (20, 0, 10)
        ]
        ordered = intake.order_cttc_anchors(fake_anchors)
        self.assertEqual(
            [a["capture_id"] for a in ordered],
            [
                "f433_snr0_QPSK",
                "f433_snr10_QPSK",
                "f433_snr20_QPSK",
                "f708_snr0_QPSK",
                "f708_snr10_QPSK",
                "f708_snr20_QPSK",
                "f2450_snr0_QPSK",
                "f2450_snr10_QPSK",
                "f2450_snr20_QPSK",
            ],
        )

    def test_02_canonical_power_c4_and_rand_phase_byte_identity(self) -> None:
        rng = intake.derive_public_rng("unit_test", "C4_POWER", 0, "pilot")
        x = (rng.standard_normal(128) + 1j * rng.standard_normal(128)).astype(np.complex64)
        p0 = o_mod.canonical_pointwise_power(x)
        z0_ref = o_mod.make_zero_phase(x)
        zr_ref = o_mod.make_rand_phase_canonical_p(x, control_tag="unit_c4")
        for k in range(4):
            xk = o_mod.exact_c4_rotate(x, k)
            self.assertEqual(o_mod.canonical_pointwise_power(xk).tobytes(), p0.tobytes())
            self.assertEqual(o_mod.make_zero_phase(xk).tobytes(), z0_ref.tobytes())
            self.assertEqual(o_mod.make_rand_phase_canonical_p(xk, control_tag="unit_c4").tobytes(), zr_ref.tobytes())
        # Verify Wilson identity |1 - Wc|^2 = (1 - |Wc|)^2 + 2|Wc|(1 - cos Phi)
        w = o_mod.wilson_4seg_metrics(o_mod.unit_project(x.astype(np.complex128)))
        self.assertLess(w["identity_max_err"], 1e-12)
        # ZERO_PHASE unit-projected gives exact r = 0.0
        w0 = o_mod.wilson_4seg_metrics(o_mod.unit_project(z0_ref))
        self.assertEqual(w0["r"], 0.0)

    def test_03_auroc_ties_na_cluster_bootstrap_and_matched_k(self) -> None:
        # Missing class -> strictly "NA"
        self.assertEqual(o_mod.compute_auroc_tie_aware(np.zeros(10), np.arange(10)), "NA")
        self.assertEqual(o_mod.compute_auroc_tie_aware(np.ones(10), np.arange(10)), "NA")
        # Constant score -> exact 0.5
        self.assertEqual(o_mod.compute_auroc_tie_aware(np.array([0, 0, 1, 1]), np.array([0.0, 0.0, 0.0, 0.0])), 0.5)
        # Verify fast exact cluster-bootstrap matrix matches brute-force concatenation
        rng = intake.derive_public_rng("unit_test", "BOOT_CHECK", 0, "order:cluster")
        cids = np.repeat(np.arange(6), 15)
        y = rng.integers(0, 2, size=len(cids))
        # Include intentional ties to test exact tie handling
        s = rng.choice([0.0, 0.1, 0.25, 0.5, 1.0], size=len(cids))
        M, npos_c, nneg_c, uniq = o_mod._precompute_cluster_u_matrix(y, s, cids)
        for _ in range(25):
            drawn = rng.integers(0, len(uniq), size=len(uniq))
            y_cat = np.concatenate([y[cids == uniq[c]] for c in drawn])
            s_cat = np.concatenate([s[cids == uniq[c]] for c in drawn])
            brute = o_mod.compute_auroc_tie_aware(y_cat, s_cat)
            w = np.bincount(drawn, minlength=len(uniq)).astype(np.float64)
            if brute == "NA":
                self.assertEqual((w @ npos_c) * (w @ nneg_c), 0.0)
            else:
                fast = float((w @ M @ w) / ((w @ npos_c) * (w @ nneg_c)))
                self.assertAlmostEqual(fast, float(brute), places=13)

        # 8-bin Beta(1/2, 1/2) posterior calibration on exact sec. 8.3 bin edges
        cal = o_mod.fit_beta_half_calibrator(np.array([0.01, 0.02, 1.8]), np.array([0, 0, 1]), bounded_r_bins=True)
        self.assertEqual(cal["n_bins"], 8)
        self.assertAlmostEqual(cal["bin_posterior_means"][0], (0 + 0.5) / (2 + 1.0), places=12)
        self.assertAlmostEqual(cal["bin_posterior_means"][7], (1 + 0.5) / (1 + 1.0), places=12)
        self.assertAlmostEqual(cal["bin_posterior_means"][3], 0.5, places=12)  # empty bin -> Beta(1/2,1/2) prior mean 0.5

        # Exact matched-k billing controls test
        gids = ["g0"] * 10 + ["g1"] * 10
        r_sc = np.linspace(0.0, 1.9, 20)
        thrs = np.full(20, 1.0)
        ser1 = np.linspace(0.0, 0.4, 20)
        ser2 = ser1 * 0.5
        fer1 = (ser1 > 0.05).astype(np.int64)
        fer2 = (ser2 > 0.05).astype(np.int64)
        mk = o_mod.evaluate_matched_k_controls_by_group(
            gids, r_sc, thrs, ser1, ser2, fer1, fer2, fer1, fer2, rng_split="unit_mk", n_random_draws=64
        )
        self.assertTrue(mk["exact_k_matched_across_all_controls"])
        k_exp = int(np.sum(r_sc >= thrs))
        self.assertEqual(mk["total_billed_reads_k"], k_exp)
        self.assertEqual(mk["arms"]["WILSON_REPLAY"]["total_billed_reads"], k_exp)
        self.assertEqual(mk["arms"]["FIXED_FIRST_K"]["total_billed_reads"], k_exp)
        self.assertEqual(mk["arms"]["RANDOM_WOR_1024"]["total_billed_reads"], k_exp)
        self.assertEqual(mk["arms"]["HINDSIGHT_TRUE_GAIN_UPPER_BOUND"]["total_billed_reads"], k_exp)
        self.assertEqual(mk["arms"]["NO_READ"]["total_billed_reads"], 0)
        self.assertLessEqual(
            mk["arms"]["HINDSIGHT_TRUE_GAIN_UPPER_BOUND"]["ser_upper_bound"],
            mk["arms"]["WILSON_REPLAY"]["ser"] + 1e-12,
        )

    def test_04_sec91_r22_r26_exact_frechet_and_certificates(self) -> None:
        # Cross-check exact integer Pascal critical table against direct math.comb sums for m <= 60
        for anum, aden in ((1, 40), (1, 600)):
            tbl = lv5.exact_fair_coin_critical_table(60, anum, aden)
            for m in range(1, 61):
                c = int(tbl[m])
                rhs = anum * (1 << m)
                if c <= m:
                    tail_c = sum(math.comb(m, j) for j in range(c, m + 1))
                    self.assertLessEqual(tail_c * aden, rhs)
                if c - 1 >= 0:
                    tail_prev = sum(math.comb(m, j) for j in range(c - 1, m + 1))
                    self.assertGreater(tail_prev * aden, rhs)

        sec91 = lv5.run_sec91_r22_r26_exact_verification()
        low = sec91["r22_operating_points"]["A0p8_d0p15"]
        hi = sec91["r22_operating_points"]["A0p8_d0p50"]
        self.assertAlmostEqual(low["a_early_risk"], 0.149974651845, places=10)
        self.assertAlmostEqual(low["b_late_risk"], 0.212251388758, places=10)
        self.assertAlmostEqual(low["delta"], 0.062276736913, places=10)
        self.assertAlmostEqual(low["Q_frechet_max"], 0.362226040603, places=10)
        self.assertAlmostEqual(hi["a_early_risk"], 0.250686665779, places=10)
        self.assertAlmostEqual(hi["delta"], 0.038435277021, places=10)
        self.assertAlmostEqual(hi["Q_frechet_max"], 0.462938054537, places=10)

        # Verify exact contract certificates: 2703/8689 at alpha=0.025 and 3630/11746 at alpha=1/600
        a025 = sec91["r26_frechet_and_bh_certificates"]["alpha_0p025"]
        self.assertEqual(a025["d_0p15"]["min_N_bh_ceil_mstar"], 2703)
        self.assertEqual(a025["d_0p50"]["min_N_bh_ceil_mstar"], 8689)
        self.assertTrue(a025["d_0p15"]["bh_cert_at_contract_N_continuous"]["certified_sufficient"])
        self.assertTrue(a025["d_0p50"]["bh_cert_at_contract_N_continuous"]["certified_sufficient"])
        self.assertGreaterEqual(a025["d_0p15"]["exact_frechet_infimum_power_at_contract_N"]["infimum_power_over_frechet_interval"], 0.90)
        self.assertGreaterEqual(a025["d_0p50"]["exact_frechet_infimum_power_at_contract_N"]["infimum_power_over_frechet_interval"], 0.90)

        a600 = sec91["r26_frechet_and_bh_certificates"]["alpha_1_over_600"]
        self.assertEqual(a600["d_0p15"]["min_N_bh_continuous_mstar"], 3630)
        self.assertEqual(a600["d_0p50"]["min_N_bh_continuous_mstar"], 11746)
        self.assertTrue(a600["d_0p15"]["bh_cert_at_contract_N_continuous"]["certified_sufficient"])
        self.assertTrue(a600["d_0p50"]["bh_cert_at_contract_N_continuous"]["certified_sufficient"])
        self.assertGreaterEqual(a600["d_0p15"]["exact_frechet_infimum_power_at_contract_N"]["infimum_power_over_frechet_interval"], 0.90)
        self.assertGreaterEqual(a600["d_0p50"]["exact_frechet_infimum_power_at_contract_N"]["infimum_power_over_frechet_interval"], 0.90)

    def test_05_sec92_r27_falsification_and_sealed_channel(self) -> None:
        sec92 = lv5.run_sec92_r27_and_falsification_checks()
        tw = sec92["two_witness_nonidentifiability"]
        self.assertEqual(tw["common_2w_law_1600_num"], [307, 333, 333, 627])
        self.assertLess(tw["max_2w_law_diff"], 1e-15)
        self.assertTrue(tw["world_L"]["both_errors_lt_0p5"])
        self.assertTrue(tw["world_H"]["both_errors_lt_0p5"])
        self.assertAlmostEqual(tw["world_L"]["stable_state_calibrated_d"], 0.15, places=12)
        self.assertAlmostEqual(tw["world_H"]["stable_state_calibrated_d"], 0.50, places=12)

        w3 = sec92["three_witness_z_inversion"]
        self.assertEqual(w3["world_L_B_exact_frac"], "357/32000")
        self.assertAlmostEqual(w3["world_L_recovered_d"], 0.15, places=12)
        self.assertAlmostEqual(w3["world_H_recovered_d"], 0.50, places=12)

        self.assertTrue(sec92["f_w1_w2_postprocessing_invariance"]["strictly_invariant"])

        wl = sec92["wilson_loop_algebraic_witnesses"]
        self.assertTrue(wl["non_collinear_equals_1_plus_1i"])
        self.assertLess(wl["non_collinear_local_u1_gauge_max_err"], 1e-14)
        self.assertLess(wl["four_seg_local_c4_gauge_max_r_err"], 1e-14)
        self.assertTrue(wl["rank1_collinear_wp_equals_1"])
        self.assertEqual(wl["tree_status"], "NO_CYCLE")

        cf = sec92["common_fault_3copy_falsification"]
        self.assertEqual(cf["three_copy_agreement_rate"], 1.0)
        self.assertTrue(cf["rejected_despite_100pct_agreement"])
        self.assertEqual(cf["verdict_fail_closed"]["status"], "MODEL_UNKNOWN")
        self.assertEqual(cf["verdict_even_if_external_cert_falsely_claimed"]["status"], "MODEL_UNKNOWN")
        self.assertEqual(sec92["independent_3chain_admissibility_positive_control"]["verdict"]["status"], "IDENTIFIED")

        # SealedMemoryChannel barrier tests
        ch = lv5.SealedMemoryChannel(2)
        ch.seal([0, 1, 2, 3])
        self.assertEqual(ch.total_bits_sealed, 8)
        with self.assertRaises(TypeError):
            ch.seal(np.array([0.5, 1.0], dtype=np.float64))
        with self.assertRaises(TypeError):
            ch.seal(np.array([1.0 + 0j], dtype=np.complex128))
        with self.assertRaises(ValueError):
            ch.seal([0, 4])

    def test_06_results_json_artifact_completeness_and_invariants(self) -> None:
        self.assertTrue(RESULTS_JSON.is_file(), "Missing results/stage21_o_results.json")
        raw = RESULTS_JSON.read_text(encoding="utf-8")
        data = json.loads(raw)
        _assert_all_finite(data)

        self.assertEqual(data["spec_id"], "EMFF-S20-21-A63-v1")
        self.assertEqual(data["PROVENANCE"], "HISTORICAL_OFFLINE_ARCHIVE")
        self.assertEqual(data["EVAL_MODE"], "ARCHIVE_REPLAY")
        self.assertEqual(data["FRESH_BENCH_STATUS"], "FRESH_SHIELDED_OTA_8_4_8_PENDING")
        self.assertTrue(data["ZERO_FABRICATED_JOULES"])
        self.assertNotIn("millijoule", raw.lower())
        self.assertNotIn("microjoule", raw.lower())

        # Intake 30/30 files & exact 449,680,104 entries
        p1 = data["part1_archive_intake_sec7"]
        self.assertEqual(p1["status"], "INTAKE_PASSED")
        self.assertTrue(p1["manifest_sha256_verification"]["all_30_files_verified"])
        self.assertEqual(p1["manifest_sha256_verification"]["verified_file_count"], 30)
        counts = p1["fixture_checks"]["exact_complex_entry_counts"]
        self.assertEqual(counts["pluto_complex128_entries"], 53_645_760)
        self.assertEqual(counts["cttc_total_complex64_entries"], 396_034_344)
        self.assertEqual(counts["combined_total_complex_entries"], 449_680_104)
        self.assertTrue(p1["fixture_checks"]["zero_ofdm_contamination"])
        self.assertTrue(p1["fixture_checks"]["all_passed"])

        # O-reproduction & O-corrected checks
        p2 = data["part2_o_tables_and_antishortcut_sec7_sec82"]
        repro = p2["o_reproduction_m2_ledger"]
        self.assertEqual(repro["PROVENANCE"], "HISTORICAL_OFFLINE_ARCHIVE")
        self.assertEqual(repro["EVAL_MODE"], "ARCHIVE_REPLAY")
        self.assertEqual(repro["cttc_m2_replay"]["n_test_packets"], 1458)
        self.assertEqual(repro["cttc_m2_replay"]["fer_auroc_pow0_b4_unit_control"], 0.5)
        self.assertEqual(repro["pluto_m2_natural_unmodified"]["fer_discrimination_auroc"], "NA")

        cttc_o = p2["o_corrected_sec7"]["cttc_x310_9fold_cyclic_loco"]
        self.assertEqual(cttc_o["EVAL_MODE"], "ARCHIVE_REPLAY")
        self.assertFalse(cttc_o["IS_BLIND"])
        self.assertEqual(len(cttc_o["per_fold_9capture_loco"]), 9)
        self.assertTrue(cttc_o["matched_k_billing_controls"]["exact_k_matched_across_all_controls"])
        self.assertEqual(cttc_o["matched_k_billing_controls"]["arms"]["RANDOM_WOR_1024"]["n_draws"], 1024)

        pluto_o = p2["o_corrected_sec7"]["pluto_850_20col_clustered"]
        self.assertEqual(pluto_o["natural_unmodified_table"]["test_auroc_ser_ge_0p05"], "NA")
        self.assertEqual(pluto_o["natural_unmodified_table"]["test_auroc_fer"], "NA")
        self.assertTrue(pluto_o["calibrated_stress_table"]["strictly_separated_from_natural"])
        self.assertTrue(pluto_o["calibrated_stress_table"]["matched_k_billing_controls"]["exact_k_matched_across_all_controls"])

        # Two-Level Anti-Shortcut Audit checks (Level 1 exact 0.500000 + digital C4 exact 0/N & 0.500000)
        anti = p2["two_level_anti_shortcut_audit_sec82"]
        for tgt in ("ser_ge_0p05", "fer"):
            l1_c = anti["cttc_x310"][tgt]["level1_fixed_window_operator_entry"]
            self.assertTrue(l1_c["level1_pass"])
            self.assertEqual(l1_c["zero_phase_dd_unit"]["auroc"], 0.5)
            self.assertEqual(l1_c["zero_phase_b4_unit_auroc"], 0.5)
            dp_c = anti["cttc_x310"][tgt]["level2_diagnostic_phase_pure_receiver"]
            self.assertTrue(dp_c["diagnostic_phase_pure_pass"])
            self.assertEqual(dp_c["zero_phase_dd_unit"]["auroc"], 0.5)
            self.assertEqual(dp_c["zero_phase_b4_unit_auroc"], 0.5)
            l1_p = anti["pluto_850_stress"][tgt]["level1_fixed_window_operator_entry"]
            self.assertTrue(l1_p["level1_pass"])
            self.assertEqual(l1_p["zero_phase_dd_unit"]["auroc"], 0.5)
            self.assertEqual(l1_p["zero_phase_b4_unit_auroc"], 0.5)
        self.assertTrue(anti["digital_c4_twins_and_5page_stars"]["cttc_f2450_snr20_c4_twins_and_stars"]["all_digital_c4_gates_passed"])
        self.assertTrue(anti["digital_c4_twins_and_5page_stars"]["pluto_copy1_copy2_c4_twins_and_stars"]["all_digital_c4_gates_passed"])

        # Real USRP LV5 verification checks
        p3 = data["part3_lv5_identifiability_and_frechet_sec91_sec92"]
        real_lv5 = p3["real_usrp_x310_lv5_verification"]
        self.assertEqual(real_lv5["r26_real_usrp_paired_error_frechet_audit"]["unit_modulus_zero_phase_auroc"], 0.5)
        self.assertTrue(real_lv5["r26_real_usrp_paired_error_frechet_audit"]["pooled_9captures"]["frechet_bounds_satisfied"])
        for row in real_lv5["r26_real_usrp_paired_error_frechet_audit"]["per_capture"]:
            self.assertTrue(row["frechet_bounds_satisfied"])
        rev = {r["operating_point"]: r for r in real_lv5["r22_real_usrp_within_coherence_early_late_reversal"]}
        self.assertEqual(rev["f433_snr0_coherent_d0p00"]["winner"], "EARLY_PILOT")
        self.assertEqual(rev["f433_snr0_coherent_d0p50"]["winner"], "LATE_PILOT")
        self.assertEqual(rev["f708_snr10_spur_d0p00"]["winner"], "EARLY_PILOT")
        self.assertEqual(rev["f708_snr10_spur_d0p50"]["winner"], "LATE_PILOT")

    def test_07_zero_hygiene_violations_and_lf_bom(self) -> None:
        local_user = os.environ.get("USERNAME", "")
        files = sorted(p for p in PKG_DIR.rglob("*") if p.is_file() and "__pycache__" not in p.parts)
        self.assertGreater(len(files), 0)
        for path in files:
            self.assertFalse(path.is_symlink(), f"Symlink forbidden: {path.name}")
            raw = path.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM found in {path.relative_to(PKG_DIR)}")
            self.assertNotIn(b"\r\n", raw, f"CRLF found in {path.relative_to(PKG_DIR)}")
            text = raw.decode("utf-8")
            normalized = text.replace("\\", "/")
            rel = path.relative_to(PKG_DIR).as_posix()
            for label, pat in HYGIENE_PATTERNS.items():
                self.assertIsNone(pat.search(normalized), f"Hygiene violation ({label}) in {rel}")
            if len(local_user) >= 4 or (local_user and not local_user.isascii()):
                self.assertIsNone(
                    re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", text, re.I),
                    f"Machine username found in {rel}",
                )
            if rel.endswith(".json"):
                _assert_all_finite(json.loads(text), rel)
            elif rel.endswith(".md"):
                for target in re.findall(r"\[[^\]\n]+\]\(([^()\s]+)\)", text):
                    if target.startswith(("https://", "http://", "#")):
                        continue
                    tpath = target.partition("#")[0]
                    if tpath:
                        self.assertTrue((path.parent / tpath).resolve().exists(), f"Broken link {target} in {rel}")

    def test_08_sha256sums_manifest_exact_match(self) -> None:
        manifest_path = PKG_DIR / "SHA256SUMS"
        self.assertTrue(manifest_path.is_file(), "Missing SHA256SUMS manifest")
        expected: dict[str, str] = {}
        for line in manifest_path.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            digest, rel = line.split("  ", 1)
            expected[rel] = digest
        actual_rels = {
            p.relative_to(PKG_DIR).as_posix()
            for p in PKG_DIR.rglob("*")
            if p.is_file() and p.name != "SHA256SUMS" and "__pycache__" not in p.parts
        }
        self.assertEqual(actual_rels, set(expected))
        for rel, exp_sha in expected.items():
            got = hashlib.sha256((PKG_DIR / rel).read_bytes()).hexdigest()
            self.assertEqual(got, exp_sha, f"SHA256SUMS mismatch for {rel}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
