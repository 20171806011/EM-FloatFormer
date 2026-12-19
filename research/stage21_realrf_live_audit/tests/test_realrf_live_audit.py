#!/usr/bin/env python3
"""Unit, forensic-tamper, mock-live-branch, and hygiene tests for stage21_realrf_live_audit.

Pure CPU NumPy/SciPy (no PyTorch needed, zero GPU/network/Lean/blind64 access).
Runs cleanly without EMFF_DATA_CACHE and verifies both:
  - Honest CACHE_ABSENT_ARCHIVE_FORENSICS_ONLY manifest generation & parity;
  - Real-cache LIVE_PB_V2_REPLAY_VERIFIED orchestration wiring (via mock, zero fabricated RF data).
"""
from __future__ import annotations

import copy
import hashlib
import json
import math
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

PKG_DIR = Path(__file__).resolve().parent.parent
RESEARCH_DIR = PKG_DIR.parent
if str(RESEARCH_DIR) not in sys.path:
    sys.path.insert(0, str(RESEARCH_DIR))

from stage21_realrf_live_audit import (  # noqa: E402
    CACHE_ABSENT_STATUS,
    FRESH_SHIELDED_OTA_8_4_8_PENDING,
    LIVE_REPLAY_STATUS,
    PROVENANCE,
    SPEC_ID,
    STAGE21_GATE_STATUS,
    ZERO_FABRICATED_JOULES,
    ZERO_FABRICATED_RF_DATA,
)
from stage21_realrf_live_audit import audit_realrf_archive_and_cache as aud  # noqa: E402


class TestRealRFLiveAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.s9a_dir = RESEARCH_DIR / "stage9a"
        cls.arch_dir = RESEARCH_DIR / "stage21_realrf_archive"
        cls.v2_dir = RESEARCH_DIR / "stage21_realrf_v2"
        cls.inputs_data = json.loads((cls.s9a_dir / "inputs.json").read_text(encoding="utf-8"))
        cls.anchors_data = json.loads((cls.s9a_dir / "routing_anchors.json").read_text(encoding="utf-8"))
        cls.arch_data = json.loads((cls.arch_dir / "results" / "stage21_o_results.json").read_text(encoding="utf-8"))
        cls.lv5_src = (cls.arch_dir / "lv5_identifiability_and_frechet.py").read_text(encoding="utf-8")
        cls.arch_readme = (cls.arch_dir / "README.md").read_text(encoding="utf-8")

    def test_01_provenance_constants(self) -> None:
        self.assertEqual(SPEC_ID, "EMFF-S22-Q26-REALRF-LIVE-AUDIT-v1")
        self.assertEqual(PROVENANCE, "HISTORICAL_OFFLINE_ARCHIVE")
        self.assertEqual(CACHE_ABSENT_STATUS, "CACHE_ABSENT_ARCHIVE_FORENSICS_ONLY")
        self.assertEqual(LIVE_REPLAY_STATUS, "LIVE_PB_V2_REPLAY_VERIFIED")
        self.assertEqual(STAGE21_GATE_STATUS, "BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS")
        self.assertTrue(FRESH_SHIELDED_OTA_8_4_8_PENDING)
        self.assertTrue(ZERO_FABRICATED_JOULES)
        self.assertTrue(ZERO_FABRICATED_RF_DATA)

    def test_02_cache_discovery_absent_and_present_without_path_leaks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            rep_empty, det_empty = aud.discover_local_sdr_cache(
                extra_scan_roots=[("temp_empty", tmp_path, 2)],
                skip_default_host_scans=True,
                repo_root=RESEARCH_DIR.parent,
            )
            self.assertFalse(rep_empty["raw_sdr_files_present_locally"])
            self.assertFalse(det_empty["data_cache_found"])
            self.assertEqual(rep_empty["total_raw_sdr_hits"], 0)
            self.assertEqual(aud.scan_text_hygiene(json.dumps(rep_empty)), [])

            # Create a dummy .iq file (NOT real RF data) solely to verify detector triggers
            iq_file = tmp_path / "probe_sample.iq"
            iq_file.write_bytes(b"\x00" * 16)
            rep_hit, _ = aud.discover_local_sdr_cache(
                extra_scan_roots=[("temp_probe", tmp_path, 2)],
                skip_default_host_scans=True,
                repo_root=RESEARCH_DIR.parent,
            )
            self.assertTrue(rep_hit["raw_sdr_files_present_locally"])
            self.assertFalse(rep_hit["full_30file_archive_ready"])
            self.assertEqual(rep_hit["total_raw_sdr_hits"], 1)
            self.assertEqual(rep_hit["logical_root_scans"][0]["matches"][0]["basename"], "probe_sample.iq")
            self.assertEqual(aud.scan_text_hygiene(json.dumps(rep_hit)), [])

    def test_03_sibling_packages_sha256sums_intact(self) -> None:
        arch_sums = aud.verify_package_sha256sums(self.arch_dir, "research/stage21_realrf_archive")
        v2_sums = aud.verify_package_sha256sums(self.v2_dir, "research/stage21_realrf_v2")
        self.assertTrue(arch_sums["all_digests_verified"], msg=str(arch_sums))
        self.assertFalse(arch_sums["posix_sorted"])  # Historical manifest uses case-insensitive order
        self.assertEqual(arch_sums["lf_normalized_match_count"], 9)
        self.assertTrue(v2_sums["all_verified"], msg=str(v2_sums))
        self.assertEqual(v2_sums["lf_normalized_match_count"], 7)

    def test_04_required_30file_manifest(self) -> None:
        req = aud.build_required_files_manifest(self.inputs_data, self.anchors_data)
        self.assertEqual(req["total_required_files"], 30)
        self.assertEqual(req["total_required_bytes"], 4_019_724_575)
        self.assertEqual(req["counts_by_role"]["pluto_qpsk_mat"], 1)
        self.assertEqual(req["counts_by_role"]["cttc_source_bits"], 1)
        self.assertEqual(req["counts_by_role"]["cttc_capture_config"], 9)
        self.assertEqual(req["counts_by_role"]["cttc_iq_file1_pre_rrc"], 9)
        self.assertEqual(req["counts_by_role"]["cttc_iq_file2_post_rrc"], 9)
        self.assertEqual(req["counts_by_role"]["ofdm_excluded_from_qpsk"], 1)
        self.assertEqual(req["expected_complex_entries"]["combined_total_complex_entries"], 449_680_104)
        aligned_rows = [r for r in req["files"] if r["role"] == "cttc_iq_file2_post_rrc"]
        self.assertEqual(len(aligned_rows), 9)
        self.assertTrue(all("bit_alignment" in r for r in aligned_rows))
        odd = sorted(r["relative_path"].split("/")[3] for r in aligned_rows if r["bit_alignment"] == 1)
        self.assertEqual(odd, ["f433_snr0_QPSK", "f433_snr20_QPSK"])

    def test_05_stage21_o_deep_forensics_all_checks_pass(self) -> None:
        res = aud.audit_stage21_o_results_forensics(
            self.arch_data, self.inputs_data, self.anchors_data, self.lv5_src, self.arch_readme
        )
        self.assertTrue(res["all_passed"], msg=f"Failed checks: {res['failed_names']}")
        kf = res["key_forensic_findings"]
        self.assertEqual(kf["cttc_r_minus_r_mag_ser05"], 0.0)
        self.assertEqual(kf["cttc_discordant_ser05"], "0/1033595")
        self.assertEqual(kf["cttc_discordant_fer"], "+3/1126163")
        self.assertEqual(kf["pluto_discordant_ser05"], "-3/966959")
        self.assertEqual(kf["pluto_discordant_fer"], "+4/762671")
        self.assertAlmostEqual(kf["pluto_dd_evm_brier_reduction_pct"], -20.705632428517948, places=9)
        self.assertAlmostEqual(kf["pluto_r_brier_increase_vs_dd_evm_pct"], 26.112362154666652, places=9)
        self.assertGreater(abs(kf["pb_v2_dd_evm_reduction_pct_literal_minus_exact"]), 2e-6)
        self.assertLess(abs(kf["pb_v2_dd_evm_reduction_pct_literal_minus_exact"]), 3e-6)
        self.assertAlmostEqual(kf["pluto_wilson_replay_ser_delta_pp"], -1.5023834826899506, places=6)
        self.assertAlmostEqual(kf["pluto_wilson_replay_fer_delta_pp"], 3.0225566789215666, places=6)
        self.assertAlmostEqual(kf["pluto_wilson_replay_y05_delta_pp"], 3.363683363970593, places=6)
        self.assertAlmostEqual(kf["cttc_f433_snr0_r_phi_ece_fixed_sec83"], 0.8272838011538577, places=6)
        self.assertAlmostEqual(kf["cttc_pooled_r_phi_ece_fixed_sec83"], 0.23861272874519754, places=6)
        self.assertAlmostEqual(kf["cttc_pooled_b4_r_phi_ece_fixed_sec83"], 0.024604940096158136, places=6)
        self.assertAlmostEqual(kf["l1014_legacy_early_snr_advantage_db"], 10.0 * math.log10(3.0), places=9)
        self.assertAlmostEqual(kf["l1014_f433_snr0_d0_gap_pp"], 4.478236607142856, places=6)
        self.assertTrue(kf["l996_ram_negate_confirmed"])
        self.assertEqual(kf["pluto_archive_batches_omitted"], 92)
        self.assertFalse(kf["pluto_archive_wor_draws_serialized"])
        self.assertFalse(kf["pluto_archive_phase_pure_l2_present"])
        self.assertTrue(kf["archive_readme_byte_count_typo_present"])
        self.assertEqual(kf["archive_readme_byte_count_typo_delta"], 225)

    def test_06_forensic_audit_fails_closed_on_tampering(self) -> None:
        # Tamper 1: perturb CTTC r_mag AUROC by 1e-6 -> exact r == r_mag check MUST fail
        bad1 = copy.deepcopy(self.arch_data)
        bad1["part2_o_tables_and_antishortcut_sec7_sec82"]["o_corrected_sec7"][
            "cttc_x310_9fold_cyclic_loco"
        ]["pooled_and_per_freq_metrics"]["r_mag"]["overall_auroc_ser_ge_0p05"] = 0.9990
        r1 = aud.audit_stage21_o_results_forensics(
            bad1, self.inputs_data, self.anchors_data, self.lv5_src, self.arch_readme
        )
        self.assertFalse(r1["all_passed"])
        self.assertIn("part2b_cttc_r_equals_r_mag_exact", r1["failed_names"])

        # Tamper 2: mutate Pluto dd_evm Brier -> Brier tradeoff & cross-audit MUST fail
        bad2 = copy.deepcopy(self.arch_data)
        bad2["part2_o_tables_and_antishortcut_sec7_sec82"]["o_corrected_sec7"][
            "pluto_850_20col_clustered"
        ]["calibrated_stress_table"]["scores"]["dd_evm"]["brier_ser_ge_0p05"] = 0.080
        r2 = aud.audit_stage21_o_results_forensics(
            bad2, self.inputs_data, self.anchors_data, self.lv5_src, self.arch_readme
        )
        self.assertFalse(r2["all_passed"])
        self.assertIn("part2c_pluto_dd_evm_brier_tradeoff", r2["failed_names"])
        self.assertIn("pb_v2_honest_disclosures_exact_match_archive_json", r2["failed_names"])

        # Tamper 3: strip L1014 line from source -> confound audit MUST fail
        bad_src = self.lv5_src.replace("np.mean(aligned_old, axis=0)", "aligned_old[1]")
        r3 = aud.audit_stage21_o_results_forensics(
            self.arch_data, self.inputs_data, self.anchors_data, bad_src, self.arch_readme
        )
        self.assertFalse(r3["all_passed"])
        self.assertIn("source_audit_l996_l1014_l1018_confirmed", r3["failed_names"])

    def test_07_pb_v2_synthetic_parity_and_mock_live_branch(self) -> None:
        v2_synth = self.v2_dir / "results" / "stage21_o_v2_synthetic_audit.json"
        syn = aud.verify_pb_v2_synthetic_parity(v2_synth, run_live_fast_parity=False)
        self.assertTrue(syn["all_passed"], msg=f"Failed checks: {syn['failed_names']}")
        self.assertFalse(syn["REAL_RF_VERIFIED"])
        self.assertEqual(syn["label"], "SYNTHETIC_PARITY_CHECK_ONLY_ZERO_FABRICATED_RF_DATA")

        # Test real-branch output filename/wiring via mock without fabricating any RF data
        fake_det = {
            "real_archive_available": True,
            "data_cache_found": True,
            "stage9a_manifests_found": True,
            "resolved_data_cache": Path("."),
            "resolved_stage9a_dir": self.s9a_dir,
            "env_emff_data_cache_set": True,
        }
        fake_rep = {
            "env_flags": {"EMFF_DATA_CACHE_set": True, "EMFF_STAGE9A_DIR_set": False, "EMFF_REPO_ROOT_set": False},
            "raw_sdr_files_present_locally": True,
            "full_30file_archive_ready": True,
            "total_raw_sdr_hits": 30,
        }
        with tempfile.TemporaryDirectory() as tmp:
            with (
                mock.patch.object(aud, "discover_local_sdr_cache", return_value=(fake_rep, fake_det)),
                mock.patch.object(aud._pbv2, "run_pb_v2_replay", return_value={"REAL_RF_VERIFIED": True, "mock_wire_test": True}) as m_pb,
                mock.patch.object(aud._lv5ang, "run_lv5_ang_v1_verification", return_value={"all_lv5_ang_v1_checks_passed": True}),
            ):
                payload, out_path = aud.run_live_realrf_audit(
                    out_dir=Path(tmp),
                    run_live_fast_parity=False,
                    skip_default_host_scans=True,
                )
            self.assertEqual(m_pb.call_count, 1)
            self.assertEqual(m_pb.call_args.kwargs["mode"], "real")
            self.assertEqual(out_path.name, "live_pb_v2_receipt.json")
            self.assertEqual(payload["status"], LIVE_REPLAY_STATUS)
            self.assertTrue(payload["REAL_RF_VERIFIED"])
            self.assertTrue(out_path.is_file())

    def test_08_committed_manifest_hygiene_and_sha256sums(self) -> None:
        manifest_path = PKG_DIR / "results" / "cache_absent_archive_forensics_manifest.json"
        self.assertTrue(manifest_path.is_file(), msg="Run audit_realrf_archive_and_cache.py first")
        raw = manifest_path.read_bytes()
        self.assertNotIn(b"\r\n", raw)
        self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
        data = json.loads(raw.decode("utf-8"))
        aud.assert_all_finite(data)
        self.assertEqual(data["status"], CACHE_ABSENT_STATUS)
        self.assertFalse(data["REAL_RF_VERIFIED"])
        self.assertTrue(data["ZERO_FABRICATED_RF_DATA"])
        self.assertTrue(data["ZERO_FABRICATED_JOULES"])
        self.assertTrue(data["FRESH_SHIELDED_OTA_8_4_8_PENDING"])
        self.assertTrue(data["stage21_o_forensic_audit"]["all_passed"])
        self.assertTrue(data["pb_v2_synthetic_parity_verification"]["all_passed"])
        self.assertTrue(data["pb_v2_synthetic_parity_verification"]["live_fast_parity_check"]["fix_a_bit_exact_match_committed"])

        # Full package hygiene & zero __pycache__ check
        for fpath in sorted(PKG_DIR.rglob("*")):
            if "__pycache__" in fpath.parts or fpath.suffix == ".pyc":
                self.fail(f"Forbidden cache artifact present: {fpath.name}")
            if not fpath.is_file():
                continue
            b = fpath.read_bytes()
            self.assertNotIn(b"\r\n", b, msg=f"CRLF in {fpath.name}")
            self.assertFalse(b.startswith(b"\xef\xbb\xbf"), msg=f"BOM in {fpath.name}")
            txt = b.decode("utf-8")
            issues = aud.scan_text_hygiene(txt)
            self.assertEqual(issues, [], msg=f"Hygiene issues in {fpath.name}: {issues}")
            if fpath.suffix == ".json":
                aud.assert_all_finite(json.loads(txt), fpath.name)

        # Verify own SHA256SUMS covers every file (excluding SHA256SUMS) in POSIX sort order
        sums_path = PKG_DIR / "SHA256SUMS"
        if sums_path.is_file():
            own = aud.verify_package_sha256sums(PKG_DIR, "research/stage21_realrf_live_audit", require_raw_lf=True)
            self.assertTrue(own["all_verified"], msg=str(own))
            expected_files = sorted(
                p.relative_to(PKG_DIR).as_posix()
                for p in PKG_DIR.rglob("*")
                if p.is_file() and p.name != "SHA256SUMS" and "__pycache__" not in p.parts and p.suffix != ".pyc"
            )
            listed_files = [
                ln.split("  ", 1)[1]
                for ln in sums_path.read_text(encoding="utf-8").splitlines()
                if ln.strip()
            ]
            self.assertEqual(listed_files, expected_files)


if __name__ == "__main__":
    unittest.main()
