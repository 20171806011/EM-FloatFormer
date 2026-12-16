"""Offline CPU unit tests for Track 3: LV5 4-process OS-isolated bench & hardware protocol."""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import unittest

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage16_three_tracks.track3_lv5_isolated.fault_injection_audit import (  # noqa: E402
    run_all_fault_injection_audits,
)
from research.stage16_three_tracks.track3_lv5_isolated.hw_bench_protocol import (  # noqa: E402
    holm_bonferroni,
    paired_directional_test,
    paired_tost_equivalence_test,
    run_calibration_pilot,
    validate_primary_q_grid,
)
from research.stage16_three_tracks.track3_lv5_isolated.ipc_contracts import (  # noqa: E402
    AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE,
    AUDIT_FAIL_OUT_OF_ORDER_ACK,
    EXPECTED_EVENTS_R0,
    EXPECTED_EVENTS_R1,
    GENESIS_ACK_SHA256,
    AckRecord,
    AuditViolationError,
    validate_ack_chain,
)
from research.stage16_three_tracks.track3_lv5_isolated.orchestrator import (  # noqa: E402
    run_isolated_regime,
)
from research.stage16_three_tracks.track3_lv5_isolated.sdr_driver import (  # noqa: E402
    STATUS_NO_HARDWARE_SDR_ATTACHED,
    PlutoSDRDriver,
    SDRHardwareDriver,
    SimulatedCoaxSDRDriver,
    USRPSDRDriver,
    assert_controlled_capture_provenance,
)


class TestTrack3LV5Isolated(unittest.TestCase):
    def test_ack_chains_split_by_r0_and_r1(self) -> None:
        # R=0 chain: cap1_done -> seal_ack -> decision_done
        r0_recs: list[AckRecord] = []
        prev_sha = GENESIS_ACK_SHA256
        for idx, ev in enumerate(EXPECTED_EVENTS_R0, start=1):
            rec = AckRecord.create(
                root_id=7,
                arm="strict_2b_R0",
                event=ev,
                seq_no=idx,
                timebase_ns=10_000 + idx * 500,
                state_sha256="a" * 64,
                prev_ack_sha256=prev_sha,
                buffer_digest="b" * 64,
            )
            r0_recs.append(rec)
            prev_sha = rec.ack_sha256()
        res0 = validate_ack_chain(r0_recs, arm="strict_2b_R0", rereads=0)
        self.assertEqual(tuple(res0["events"]), EXPECTED_EVENTS_R0)

        # R=0 injecting tx2_trigger must fail closed
        bad_r0 = AckRecord.create(
            root_id=7,
            arm="strict_2b_R0",
            event="tx2_trigger",
            seq_no=3,
            timebase_ns=12_000,
            state_sha256="a" * 64,
            prev_ack_sha256=r0_recs[1].ack_sha256(),
            buffer_digest="b" * 64,
        )
        with self.assertRaises(AuditViolationError) as ctx:
            validate_ack_chain([r0_recs[0], r0_recs[1], bad_r0], arm="strict_2b_R0", rereads=0)
        self.assertEqual(ctx.exception.code, AUDIT_FAIL_OUT_OF_ORDER_ACK)

        # R=1 chain: cap1_done -> seal_ack -> tx2_trigger -> adc2_receipt -> decision_done
        r1_recs: list[AckRecord] = []
        prev_sha = GENESIS_ACK_SHA256
        for idx, ev in enumerate(EXPECTED_EVENTS_R1, start=1):
            buf = ("c" * 64) if ev in ("adc2_receipt", "decision_done") else ("b" * 64)
            rec = AckRecord.create(
                root_id=7,
                arm="strict_2b_plus_1_fresh",
                event=ev,
                seq_no=idx,
                timebase_ns=20_000 + idx * 500,
                state_sha256="d" * 64,
                prev_ack_sha256=prev_sha,
                buffer_digest=buf,
            )
            r1_recs.append(rec)
            prev_sha = rec.ack_sha256()
        res1 = validate_ack_chain(r1_recs, arm="strict_2b_plus_1_fresh", rereads=1)
        self.assertEqual(tuple(res1["events"]), EXPECTED_EVENTS_R1)

        # Reusing cap1 buffer digest in adc2_receipt must raise BUFFER_LINEAGE_SMUGGLE
        smuggle_recs = list(r1_recs[:3])
        smuggled_adc2 = AckRecord.create(
            root_id=7,
            arm="strict_2b_plus_1_fresh",
            event="adc2_receipt",
            seq_no=4,
            timebase_ns=22_000,
            state_sha256="d" * 64,
            prev_ack_sha256=smuggle_recs[-1].ack_sha256(),
            buffer_digest="b" * 64,
        )
        with self.assertRaises(AuditViolationError) as ctx_sm:
            validate_ack_chain(smuggle_recs + [smuggled_adc2], arm="strict_2b_plus_1_fresh", rereads=1)
        self.assertEqual(ctx_sm.exception.code, AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE)

    def test_4proc_os_isolated_subprocess_pipeline(self) -> None:
        rep = run_isolated_regime(n_roots=40, p_old=0.10, q_late=0.10, seed=16311)
        self.assertEqual(rep["status"], "AUDIT_PASS")
        self.assertTrue(rep["all_ack_chains_verified"])
        self.assertEqual(rep["n_started_roots"], 40)
        meta = rep["os_isolation_metadata"]
        self.assertEqual(meta["execution_mode"], "4_process_os_subprocess_isolated")
        self.assertTrue(meta["all_subprocesses_zero_exit"])
        self.assertTrue(meta["per_arm_scoped_workdir_enforced"])
        self.assertEqual(meta["subprocess_invocations"], 7)

        arms = rep["arms"]
        self.assertEqual(set(arms.keys()), {"strict_2b_R0", "strict_2b_plus_1_fresh", "strict_3b_R0"})
        self.assertLessEqual(arms["strict_2b_R0"]["J_emp"], 0.65)
        self.assertTrue(arms["strict_2b_R0"]["strict_bit_compliant"])
        self.assertTrue(arms["strict_2b_plus_1_fresh"]["strict_bit_compliant"])
        self.assertTrue(arms["strict_3b_R0"]["strict_bit_compliant"])

        q_arms = rep["quarantined_arms"]
        self.assertTrue(q_arms["sealed_old_recording_replay"]["quarantined"])
        self.assertEqual(q_arms["sealed_old_recording_replay"]["fresh_acquisitions"], 0)
        self.assertFalse(q_arms["external_soft_archive_mrc"]["strict_bit_compliant"])
        self.assertTrue(q_arms["external_soft_archive_mrc"]["quarantined"])

    def test_all_6_fault_injection_modes_fail_closed(self) -> None:
        audit = run_all_fault_injection_audits()
        self.assertEqual(audit["fault_modes_tested"], 6)
        self.assertTrue(audit["all_6_fault_modes_passed"], msg=str(audit))
        for mode in (
            "missing_or_late_seal_ack",
            "bit_budget_overrun",
            "frame_crc_or_drop",
            "duplicate_root_retrigger",
            "old_tape_smuggle",
            "unauthorized_path_access",
        ):
            self.assertTrue(audit["modes"][mode]["rejected_fail_closed"], msg=mode)

    def test_sdr_driver_no_hardware_guard_and_provenance(self) -> None:
        pluto = PlutoSDRDriver()
        usrp = USRPSDRDriver()
        self.assertIsInstance(pluto, SDRHardwareDriver)
        self.assertIsInstance(usrp, SDRHardwareDriver)
        p_st = pluto.probe()
        u_st = usrp.probe()
        self.assertEqual(p_st.status, STATUS_NO_HARDWARE_SDR_ATTACHED)
        self.assertEqual(u_st.status, STATUS_NO_HARDWARE_SDR_ATTACHED)
        self.assertFalse(p_st.attached)
        self.assertFalse(u_st.attached)
        with self.assertRaises(RuntimeError):
            pluto.capture_phase1((0, 1, 0))
        pluto.close()
        usrp.close()

        sim = SimulatedCoaxSDRDriver(p_old=0.10, q_late=0.10, seed=42)
        self.assertIsInstance(sim, SDRHardwareDriver)
        sim.configure(1_000_000.0, 915_000_000.0, 20.0)
        cap1 = sim.capture_phase1((1, 0, 1), root_id=0)
        self.assertFalse(cap1.is_hardware_rf)
        self.assertIsNone(cap1.rf_energy_joules)
        with self.assertRaises(AuditViolationError):
            sim.trigger_and_capture_phase2("bad_ack", (1, 0, 1), root_id=0)
        cap2 = sim.trigger_and_capture_phase2("a" * 64, (1, 0, 1), root_id=0)
        self.assertNotEqual(cap1.buffer_digest, cap2.buffer_digest)
        self.assertIsNone(cap2.rf_energy_joules)
        sim.close()

        for bad_tag in ("pluto_public_capture", "cttc_rf_dataset", "historical_tape_replay"):
            with self.assertRaises(ValueError):
                assert_controlled_capture_provenance(bad_tag)

    def test_primary_q_grid_rejects_q0495_and_calibration_neff(self) -> None:
        with self.assertRaises(ValueError):
            validate_primary_q_grid((0.02, 0.10, 0.495))
        with self.assertRaises(ValueError):
            run_calibration_pilot(n_calib=100)

        calib = run_calibration_pilot(n_calib=300, seed=16601)
        self.assertEqual(calib["n_calib"], 300)
        self.assertGreaterEqual(calib["locked_formal_n_raw"], 4000)
        self.assertIn("q=0.10", calib["regimes"])
        r010 = calib["regimes"]["q=0.10"]
        self.assertGreater(r010["cluster_diagnostics"]["n_eff"], 100.0)
        self.assertIn("empirical_Delta_2bp1_minus_3b", r010["empirical_error_law"])

    def test_paired_tost_and_holm_directional_tests(self) -> None:
        # True equivalence at large N with near-zero mean difference
        rng = np.random.default_rng(123)
        a = rng.integers(0, 2, size=4000)
        b = a.copy()
        flips = rng.choice(4000, size=200, replace=False)
        b[flips[:100]] = 1 - b[flips[:100]]
        b[flips[100:]] = 1 - b[flips[100:]]
        tost_pass = paired_tost_equivalence_test(a, b, margin=0.02)
        self.assertTrue(tost_pass["equivalent_declared"])
        self.assertLess(tost_pass["p_tost"], 0.05)

        # Underpowered tiny sample (N=12, half_width > 0.02) must NOT declare equivalence
        tost_underpowered = paired_tost_equivalence_test(
            [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
            [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
            margin=0.02,
        )
        self.assertFalse(tost_underpowered["equivalent_declared"])

        # Directional + Holm correction
        x_high = np.array([1] * 80 + [0] * 20)
        x_low = np.array([1] * 60 + [0] * 40)
        dt1 = paired_directional_test(x_high, x_low, alternative="greater")
        dt2 = paired_directional_test(x_low, x_high, alternative="less")
        adj = holm_bonferroni({"t1": dt1["p_value_one_sided"], "t2": dt2["p_value_one_sided"]})
        self.assertLess(adj["t1"], 0.01)
        self.assertLess(adj["t2"], 0.01)

    def test_cluster_neff_after_torch_no_omp_abort(self) -> None:
        """Regression: _estimate_cluster_neff must not trigger OpenMP DLL collision after torch ops."""
        code = (
            "import torch, numpy as np; "
            "_ = torch.linalg.qr(torch.randn(32, 8)); "
            "from research.stage16_three_tracks.track3_lv5_isolated.hw_bench_protocol import _estimate_cluster_neff; "
            "res = _estimate_cluster_neff(np.sin(np.arange(300.0))); "
            "assert res['n_eff'] > 0"
        )
        proc = subprocess.run(
            [sys.executable, "-B", "-c", code],
            cwd=str(REPO_ROOT),
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=30,
            check=False,
        )
        self.assertEqual(
            proc.returncode,
            0,
            msg=f"Regression failed (rc={proc.returncode}): stdout={proc.stdout!r}, stderr={proc.stderr!r}",
        )


if __name__ == "__main__":
    unittest.main()
