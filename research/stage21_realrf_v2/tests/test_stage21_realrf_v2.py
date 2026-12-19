#!/usr/bin/env python3
"""Comprehensive unit, numerical-invariant, CLI, and hygiene tests for research/stage21_realrf_v2/.

Verifies without requiring external 4 GB SDR archives:
  1. Provenance flags & honest upfront disclosures (ZERO_FABRICATED_JOULES=True,
     FRESH_SHIELDED_OTA_8_4_8_PENDING=True, r==r_mag, dd_evm Brier, Pluto FER +3.02 pp).
  2. Fix (a): loop_matched_preseal=True (1-loop vs 1-loop parity, removing legacy 3-loop
     +4.7712 dB advantage) and RAM-flip audit-only labeling.
  3. Fix (b): Pluto L2 real-axis zero-crossing ablation (dc=False, hdr=False, ucfo=True
     +/- unit_barker) asserting ZERO_PHASE == 0.500000, uniq == 1, cov == 1.000 and
     RAND_PHASE 95% cluster bootstrap CI covers 0.5.
  4. Fix (c): Full 102/102 Pluto batch serialization + 1,024 WOR draws + paired
     102-cluster Wilcoxon signed-rank tests.
  5. Fix (d): Moose (1994), Fitz (1994), Kay (1989), soft_LLR accuracy & exact
     2x2 {9 estimators} x {fixed SEC83, adaptive 8-quantile} matrix with adaptive
     8-quantile ECE < 0.05.
  6. Fix (e): Nested 5-fold CV Pareto VoI(r) with w_ser=0.5 pre-registered + [0,1] curve
     and automatic downgrade to SER_TAIL_ONLY when FER does not beat RANDOM_WOR_1024 at p < 0.05.
  7. LV5-ANG-v1 Blocks A-D: IPC CRC32/SHA-256 chains, strict 2b/2b+1/3b (N<=1200),
     real-TX flip forbidding RAM -y_new (N<=3339), 3blk-QPSK CURVED(+)/(-) + FLAT(0)
     numerical invariants (noiseless & 20 dB AWGN), L=52 vs L=53/60 Dirichlet guard,
     and matched-RC vs 0.5-sym ISI around eps_crit=0.122180.
  8. CLI runner end-to-end JSON generation & full package hygiene (pure LF, no BOM,
     strictly finite JSON, zero host paths/usernames/emails).
"""
from __future__ import annotations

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

from stage21_realrf_v2 import (  # noqa: E402
    COAX_PROTOCOL_MODE,
    EVAL_MODE,
    FRESH_SHIELDED_OTA_8_4_8_PENDING,
    PROVENANCE,
    SPEC_ID,
    STAGE21_GATE_STATUS,
    ZERO_FABRICATED_JOULES,
)
from stage21_realrf_v2 import lv5_ang_v1_spec as lv5ang  # noqa: E402
from stage21_realrf_v2 import pb_v2_replay as pbv2  # noqa: E402
from stage21_realrf_v2 import run_stage21_o_v2 as runner  # noqa: E402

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
        for i, v in enumerate(obj):
            _assert_all_finite(v, f"{ctx}[{i}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise AssertionError(f"Non-finite float at {ctx}: {obj!r}")


class TestStage21RealRFV2(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.fit_recs, cls.cal_recs, cls.te_recs = pbv2.synthesize_pluto_audit_dataset(
            n_fit_batches=20,
            n_calib_batches=10,
            n_test_batches=102,
        )
        cls.el_pkts = pbv2.synthesize_cttc_early_late_packets(n_episodes=160, snr_db=0.0, n_loops=3)

    def test_01_provenance_and_honest_disclosures(self) -> None:
        self.assertTrue(ZERO_FABRICATED_JOULES)
        self.assertTrue(FRESH_SHIELDED_OTA_8_4_8_PENDING)
        self.assertEqual(PROVENANCE, "HISTORICAL_OFFLINE_ARCHIVE")
        self.assertEqual(EVAL_MODE, "ARCHIVE_REPLAY")
        self.assertEqual(COAX_PROTOCOL_MODE, "CONTROLLED_CABLED_RF")
        self.assertEqual(STAGE21_GATE_STATUS, "BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS")
        disc = pbv2.build_honest_disclosures()
        self.assertTrue(disc["ZERO_FABRICATED_JOULES"])
        self.assertTrue(disc["FRESH_SHIELDED_OTA_8_4_8_PENDING"])
        self.assertEqual(disc["cp0_dd_unit_collapse"]["cttc_r_minus_r_mag_ser05"], 0.0)
        self.assertAlmostEqual(disc["pluto_dd_evm_brier_tradeoff"]["dd_evm_brier_reduction_pct"], -20.7056, places=3)
        self.assertGreater(disc["pluto_wilson_replay_fer_tradeoff"]["fer_delta_pp"], 3.0)
        self.assertAlmostEqual(
            disc["stage21_o_defects_fixed_in_pb_v2"]["l1014_3loop_preseal_confound"]["legacy_snr_advantage_db"],
            10.0 * math.log10(3.0),
            places=9,
        )
        self.assertEqual(
            disc["r27_archive_disclosure"]["real_usrp_weak_signal_matched_snr"]["status"],
            "MODEL_UNKNOWN",
        )
        self.assertAlmostEqual(
            disc["r27_archive_disclosure"]["real_usrp_2v3_world_H_d50"]["d_hat"],
            0.6386186632792258,
            places=9,
        )

    def test_02_loop_matched_preseal_fix(self) -> None:
        res_fixed_d0 = pbv2.run_loop_matched_early_late_replay(
            self.el_pkts, reset_prob_d=0.0, loop_matched_preseal=True, preseal_loop_idx=1
        )
        res_fixed_d50 = pbv2.run_loop_matched_early_late_replay(
            self.el_pkts, reset_prob_d=0.5, loop_matched_preseal=True, preseal_loop_idx=1,
            tx_flip_mode="pre_generated_tx_rotated",
        )
        res_legacy_d0 = pbv2.run_loop_matched_early_late_replay(
            self.el_pkts, reset_prob_d=0.0, loop_matched_preseal=False, preseal_loop_idx=1
        )
        # Strict 1-loop parity eliminates the +4.77 dB pre-seal advantage
        self.assertTrue(res_fixed_d0["loop_matched_preseal"])
        self.assertEqual(res_fixed_d0["early_preseal_loops_used"], 1)
        self.assertEqual(res_fixed_d0["late_old_loops_used"], 1)
        self.assertAlmostEqual(res_fixed_d0["early_snr_advantage_db"], 0.0, places=12)
        self.assertTrue(res_fixed_d0["zero_stale_soft_sample_reuse"])
        # At d=0 with identical 1-loop pre-seal, only independent phi_e vs phi_l 0 dB pilot noise differs
        self.assertLess(abs(res_fixed_d0["early_arm_ser"] - res_fixed_d0["late_arm_ser"]), 0.02)
        # Verify the loop-matched gap is strictly smaller than the legacy 3-loop +4.77 dB bias
        self.assertLess(
            abs(res_fixed_d0["early_arm_ser"] - res_fixed_d0["late_arm_ser"]),
            abs(res_legacy_d0["early_arm_ser"] - res_legacy_d0["late_arm_ser"]),
        )
        # At d=0.50 with pre-generated TX rotation, LATE_PILOT dominates cleanly
        self.assertFalse(res_fixed_d50["ram_flip_audit_only"])
        self.assertEqual(res_fixed_d50["winner"], "LATE_PILOT")
        self.assertGreater(res_fixed_d50["early_arm_ser"] - res_fixed_d50["late_arm_ser"], 0.10)
        # Legacy 3-loop mode exposes exact +4.7712 dB confound and beats 1-loop LATE at d=0
        self.assertEqual(res_legacy_d0["early_preseal_loops_used"], 3)
        self.assertAlmostEqual(res_legacy_d0["early_snr_advantage_db"], 10.0 * math.log10(3.0), places=9)
        self.assertLess(res_legacy_d0["early_arm_ser"], res_legacy_d0["late_arm_ser"])
        self.assertTrue(res_legacy_d0["ram_flip_audit_only"])

    def test_03_pluto_l2_zero_crossing_ablation(self) -> None:
        # Verify real-axis zero-crossing sign-flip diagnostic directly
        zc = pbv2.diagnose_real_axis_zero_crossings(self.te_recs[0]["_raw_col"], self.te_recs[0]["_tx_hdr"])
        self.assertGreater(zc["n_neg_after_mean"], 0)

        # Full 102-batch (2,040 columns) ablation across dc/hdr/ucfo/unit_barker
        l2 = pbv2.run_pluto_l2_ablation(self.te_recs, n_boot=2000)
        self.assertEqual(l2["n_test_columns"], 2040)
        self.assertEqual(l2["n_clusters"], 102)
        ab = l2["ablations"]
        # Both phase-pure configs (std Barker & unit Barker) must achieve exact ZERO_PHASE invariants
        for key in ("ablation_dcF_hdrF_ucfoT_stdBarker", "fixed_dcF_hdrF_ucfoT_unitBarker"):
            cfg = ab[key]
            self.assertEqual(cfg["zero_phase_ser05"]["auroc"], 0.5, msg=key)
            self.assertEqual(cfg["zero_phase_fer"]["auroc"], 0.5, msg=key)
            self.assertEqual(cfg["zero_phase_uniq_scores"], 1, msg=key)
            self.assertAlmostEqual(cfg["zero_phase_effective_coverage"], 1.0, places=12, msg=key)
            self.assertTrue(cfg["rand_phase_ser05"]["covers_0p5"], msg=key)
            self.assertTrue(cfg["rand_phase_fer"]["covers_0p5"], msg=key)
            self.assertTrue(cfg["config_pass"], msg=key)
        # Unit-barker strips amplitude timing completely (start=0 on ZERO_PHASE)
        z0 = pbv2._o_arch.make_zero_phase(self.te_recs[0]["_raw_col"])
        st_u, hc_u = pbv2.pluto_unit_barker_timing(z0)
        self.assertEqual(st_u, 0)
        self.assertEqual(hc_u, 0.0)

    def test_04_full_102_batch_ledger_wor_1024_and_wilcoxon(self) -> None:
        r_cal = np.array([float(r["r"]) for r in self.cal_recs], dtype=np.float64)
        tau = float(np.quantile(r_cal, 0.80, method="linear"))
        mk = pbv2.evaluate_full_matched_k_wor_and_wilcoxon(
            [str(r["batch_id"]) for r in self.te_recs],
            np.array([float(r["r"]) for r in self.te_recs], dtype=np.float64),
            np.full(len(self.te_recs), tau, dtype=np.float64),
            np.array([float(r["ser_p1"]) for r in self.te_recs], dtype=np.float64),
            np.array([float(r["ser_mrc"]) for r in self.te_recs], dtype=np.float64),
            np.array([int(r["fer_p1"]) for r in self.te_recs], dtype=np.int64),
            np.array([int(r["fer_mrc"]) for r in self.te_recs], dtype=np.int64),
            np.array([int(r["y05_p1"]) for r in self.te_recs], dtype=np.int64),
            np.array([int(r["y05_mrc"]) for r in self.te_recs], dtype=np.int64),
            rng_split="test_pb_v2_102",
            n_random_draws=1024,
            include_raw_wor_draws=True,
        )
        self.assertTrue(mk["full_ledger_serialized"])
        self.assertEqual(mk["n_groups"], 102)
        self.assertEqual(len(mk["per_group_matched_k_ledger"]), 102)
        self.assertEqual(mk["n_wor_draws"], 1024)
        self.assertEqual(len(mk["wor_draws"]["ser"]), 1024)
        self.assertEqual(len(mk["wor_draws"]["fer"]), 1024)
        self.assertEqual(mk["paired_cluster_tests_vs_random_wor"]["ser_wilcoxon_1s_less"]["n_total"], 102)
        self.assertEqual(mk["paired_cluster_tests_vs_random_wor"]["fer_wilcoxon_1s_less"]["n_total"], 102)
        self.assertGreater(mk["paired_cluster_tests_vs_random_wor"]["ser_mc_tail_p_1s"], 0.0)
        self.assertLessEqual(mk["paired_cluster_tests_vs_random_wor"]["ser_mc_tail_p_1s"], 1.0)

    def test_05_dsp_estimators_and_2x2_adaptive_ece(self) -> None:
        # Exact noiseless CFO recovery for Moose (1994), Fitz (1994), Kay (1989)
        omega_true = 0.015
        n = 128
        z = np.exp(1j * omega_true * np.arange(n, dtype=np.float64))
        self.assertAlmostEqual(pbv2.moose_cfo_rad_per_sym(z), omega_true, places=10)
        self.assertAlmostEqual(pbv2.fitz_cfo_rad_per_sym(z, max_lag=8), omega_true, places=10)
        self.assertAlmostEqual(pbv2.kay_cfo_rad_per_sym(z), omega_true, places=10)

        # soft_LLR monotonicity: clean symbols < noisy symbols
        clean_q = np.full(64, (1.0 + 1.0j) / math.sqrt(2.0), dtype=np.complex128)
        noisy_q = np.full(64, (0.1 + 0.1j) / math.sqrt(2.0), dtype=np.complex128)
        self.assertLess(pbv2.qpsk_soft_llr_ser_risk(clean_q, 0.01), pbv2.qpsk_soft_llr_ser_risk(noisy_q, 0.5))

        # Full 9-estimator x 2-binning matrix
        mat = pbv2.evaluate_2x2_estimator_binning_matrix(self.fit_recs, self.te_recs)
        self.assertEqual(set(mat["estimators"]), set(pbv2.ESTIMATOR_NAMES))
        self.assertEqual(len(mat["cells"]), 9)
        for est in ("r", "r_mag", "soft_LLR", "dd_evm"):
            ece_ad = mat["cells"][est]["adaptive_8quantile_bins"]["ece_8quantile_adaptive"]
            self.assertLess(ece_ad, 0.05, msg=f"Adaptive 8-quantile ECE too high for {est}: {ece_ad}")
        # Under fixed SEC83 bins, small-scale estimators (Moose/Fitz/Kay/r_phi) trap mass in bin 0
        self.assertGreater(mat["cells"]["Kay"]["fixed_sec83_bins"]["max_test_bin_occupancy"], 0.80)
        self.assertLess(mat["cells"]["Kay"]["adaptive_8quantile_bins"]["max_test_bin_occupancy"], 0.25)

    def test_06_nested_5fold_voi_and_ser_tail_only_downgrade(self) -> None:
        # Case A1: SER-tail signal with NULL FER gain -> beats SER, fails FER -> SER_TAIL_ONLY
        rng = np.random.default_rng(20261219)
        recs_ser_only: list[dict[str, object]] = []
        for bi in range(40):
            bid = f"batch_{bi:03d}"
            for j in range(20):
                high_r = j < 5
                r_val = float(0.8 + 0.1 * rng.random()) if high_r else float(0.05 + 0.05 * rng.random())
                ser_p1 = 0.30 if high_r else 0.02
                ser_mrc = 0.05 if high_r else 0.02
                recs_ser_only.append({
                    "batch_id": bid,
                    "r": r_val,
                    "ser_p1": ser_p1,
                    "ser_mrc": ser_mrc,
                    "fer_p1": 1,
                    "fer_mrc": 1,
                    "y05_p1": int(ser_p1 >= 0.05),
                    "y05_mrc": int(ser_mrc >= 0.05),
                })
        voi_dg = pbv2.run_nested_5fold_pareto_voi(
            recs_ser_only, n_folds=5, n_wor_draws=256, w_ser_prereg=0.5
        )
        self.assertEqual(len(voi_dg["pareto_curve"]), 11)
        self.assertTrue(voi_dg["ser_beats_random_wor_at_alpha"])
        self.assertFalse(voi_dg["fer_beats_random_wor_at_alpha"])
        self.assertTrue(voi_dg["auto_downgraded_to_ser_tail_only"])
        self.assertEqual(voi_dg["claim_status"], "SER_TAIL_ONLY")

        # Case A2: Anti-correlated SER vs FER tradeoff -> Pareto VoI still downgrades safely
        recs_tradeoff: list[dict[str, object]] = []
        for bi in range(40):
            bid = f"batch_{bi:03d}"
            for j in range(20):
                high_r = j < 6
                r_val = float(0.8 + 0.1 * rng.random()) if high_r else float(0.05 + 0.05 * rng.random())
                ser_p1 = 0.30 if high_r else 0.05
                ser_mrc = 0.05 if high_r else 0.04
                fer_p1 = 1
                fer_mrc = 1 if high_r else 0
                recs_tradeoff.append({
                    "batch_id": bid,
                    "r": r_val,
                    "ser_p1": ser_p1,
                    "ser_mrc": ser_mrc,
                    "fer_p1": fer_p1,
                    "fer_mrc": fer_mrc,
                    "y05_p1": int(ser_p1 >= 0.05),
                    "y05_mrc": int(ser_mrc >= 0.05),
                })
        voi_tr = pbv2.run_nested_5fold_pareto_voi(
            recs_tradeoff, n_folds=5, n_wor_draws=256, w_ser_prereg=0.5
        )
        self.assertTrue(voi_tr["auto_downgraded_to_ser_tail_only"])
        self.assertEqual(voi_tr["claim_status"], "SER_TAIL_ONLY")

        # Case B: Synthetic records where high-r helps BOTH SER and FER
        recs_both: list[dict[str, object]] = []
        for bi in range(40):
            bid = f"batch_{bi:03d}"
            for j in range(20):
                high_r = j < 5
                r_val = float(0.9 + 0.1 * rng.random()) if high_r else float(0.05 + 0.05 * rng.random())
                ser_p1 = 0.30 if high_r else 0.02
                ser_mrc = 0.01 if high_r else 0.02
                fer_p1 = 1 if high_r else 0
                fer_mrc = 0
                recs_both.append({
                    "batch_id": bid,
                    "r": r_val,
                    "ser_p1": ser_p1,
                    "ser_mrc": ser_mrc,
                    "fer_p1": fer_p1,
                    "fer_mrc": fer_mrc,
                    "y05_p1": int(ser_p1 >= 0.05),
                    "y05_mrc": int(ser_mrc >= 0.05),
                })
        voi_ok = pbv2.run_nested_5fold_pareto_voi(
            recs_both, n_folds=5, n_wor_draws=256, w_ser_prereg=0.5
        )
        self.assertTrue(voi_ok["ser_beats_random_wor_at_alpha"])
        self.assertTrue(voi_ok["fer_beats_random_wor_at_alpha"])
        self.assertFalse(voi_ok["auto_downgraded_to_ser_tail_only"])
        self.assertEqual(voi_ok["claim_status"], "SER_AND_FER_VERIFIED")

    def test_07_lv5_ang_v1_blocks_a_b_c_d(self) -> None:
        manifest = lv5ang.get_protocol_manifest()
        self.assertEqual(manifest["protocol_mode"], "CONTROLLED_CABLED_RF")
        self.assertTrue(manifest["FRESH_SHIELDED_OTA_8_4_8_PENDING"])
        self.assertTrue(manifest["ZERO_FABRICATED_JOULES"])
        self.assertTrue(manifest["frame_budget"]["within_target_8150_8900"])
        self.assertLessEqual(manifest["block_a"]["max_N_per_point"], 1200)
        self.assertLessEqual(manifest["block_b"]["max_N_per_point"], 3339)

        # Block B must reject RAM -y_new negation explicitly
        with self.assertRaises(ValueError) as ctx:
            lv5ang.run_block_b_real_tx_phase_flip(ram_flip=True)
        self.assertIn("RAM_NEGATE_FORBIDDEN_IN_BLOCK_B", str(ctx.exception))

        res = lv5ang.run_lv5_ang_v1_verification()
        self.assertTrue(res["all_lv5_ang_v1_checks_passed"], msg=json.dumps(res["block_c_3blk_qpsk_chirality"]["gates"]))

        # Exact Block C numerical invariants (noiseless & 20 dB AWGN)
        bc = res["block_c_3blk_qpsk_chirality"]
        nl = bc["noiseless"]
        self.assertAlmostEqual(nl["delta_abs_wc_curved_pm_max_tri"], 0.0, places=12)
        self.assertAlmostEqual(nl["per_arm"]["CURVED(+)"]["mean_abs_wc"], 5.0 / 27.0, places=12)
        self.assertAlmostEqual(nl["per_arm"]["FLAT(0)"]["mean_abs_wc"], 5.0 / 27.0, places=12)
        self.assertAlmostEqual(nl["per_arm"]["CURVED(+)"]["signed_phi_rad"], math.atan2(4.0, 3.0), places=12)
        self.assertAlmostEqual(nl["per_arm"]["CURVED(-)"]["signed_phi_rad"], -math.atan2(4.0, 3.0), places=12)
        self.assertLessEqual(abs(nl["delta_rmag_plus_minus_flat0"]), 0.015)
        self.assertGreaterEqual(nl["delta_r_plus_minus_flat0"], 0.05)
        self.assertGreaterEqual(nl["abs_delta_phi_pm_rad"], 1.70)
        self.assertEqual(nl["dd_unit_neg_ctrl_max_r"], 0.0)

        aw = bc["awgn_20db"]
        self.assertLessEqual(abs(aw["delta_rmag_plus_minus_flat0"]), 0.015)
        self.assertGreaterEqual(aw["delta_r_plus_minus_flat0"], 0.05)
        self.assertGreaterEqual(aw["abs_delta_phi_pm_rad"], 1.70)
        self.assertGreaterEqual(aw["rho_rad"], 0.85)
        self.assertEqual(aw["dd_unit_neg_ctrl_max_r"], 0.0)

        # Exact Block D numerical checks
        bd = res["block_d_cfo_and_isi"]
        self.assertFalse(bd["diff_cfo_dirichlet_guard"]["safe_L52_dw0p04"]["pi_flipped"])
        self.assertTrue(bd["diff_cfo_dirichlet_guard"]["boundary_flip_L53_dw0p04"]["pi_flipped"])
        self.assertTrue(bd["diff_cfo_dirichlet_guard"]["unsafe_L60_dw0p04"]["pi_flipped"])
        self.assertTrue(bd["isi_branch_margin_test"]["matched_rc_passes_eps_crit"])
        self.assertTrue(bd["isi_branch_margin_test"]["frac_0p5_sym_exceeds_eps_crit"])
        self.assertTrue(bd["witness_3chain_calibration"]["common_fault_3copy_rejected"])

    def test_08_cli_runner_and_package_hygiene(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_json = Path(tmp) / "out.json"
            rc = runner.main([
                "--mode", "synthetic",
                "--n-wor-draws", "128",
                "--n-boot", "1000",
                "--n-test-batches-synth", "15",
                "--out-json", str(out_json),
            ])
            self.assertEqual(rc, 0)
            raw = out_json.read_bytes()
            self.assertNotIn(b"\r\n", raw)
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
            data = json.loads(raw.decode("utf-8"))
            _assert_all_finite(data)
            self.assertEqual(data["spec_id"], SPEC_ID)
            self.assertFalse(data["REAL_RF_VERIFIED"])
            self.assertTrue(data["ZERO_FABRICATED_JOULES"])
            self.assertTrue(data["FRESH_SHIELDED_OTA_8_4_8_PENDING"])
            self.assertTrue(data["lv5_ang_v1_protocol_verification"]["all_lv5_ang_v1_checks_passed"])

        # Hygiene scan across every committed text file under research/stage21_realrf_v2/
        local_user = os.environ.get("USERNAME", "")
        for fpath in sorted(PKG_DIR.rglob("*")):
            if not fpath.is_file() or "__pycache__" in fpath.parts or fpath.suffix == ".pyc":
                continue
            raw = fpath.read_bytes()
            self.assertNotIn(b"\r\n", raw, msg=f"CRLF found in {fpath.name}")
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), msg=f"BOM found in {fpath.name}")
            text = raw.decode("utf-8")
            norm = text.replace("\\", "/")
            for label, pat in HYGIENE_PATTERNS.items():
                self.assertIsNone(pat.search(norm), msg=f"{label} found in {fpath.name}")
            if len(local_user) >= 4 or (local_user and not local_user.isascii()):
                self.assertIsNone(
                    re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", text, re.I),
                    msg=f"local user identifier found in {fpath.name}",
                )
            if fpath.suffix == ".json":
                _assert_all_finite(json.loads(text), str(fpath.name))


if __name__ == "__main__":
    unittest.main()
