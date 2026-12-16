"""Unit and contract tests for Track A (Reduced A: Zero-Training 4-Arm + 3-Stage + Algebra)."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

PKG_ROOT = Path(__file__).resolve().parents[1]
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from track_a.comparator_4arm import (  # noqa: E402
    evaluate_frozen_checkpoint_adapter,
    run_baseband_192sym_4arm_diagnostic,
    run_engineered_calibration,
)
from track_a.grad_and_algebra_checks import run_all_grad_and_algebra_checks  # noqa: E402
from track_a.host_3stage_decoupler import (  # noqa: E402
    Host3StageSample,
    archived_v41_v48_3stage_ledger,
    diagnose_host_3stage,
)


class TestTrackA(unittest.TestCase):
    def test_engineered_4arm_calibration_isolation(self) -> None:
        res = run_engineered_calibration()
        self.assertTrue(res["calibration_assertions_passed"])
        s = res["scenarios"]
        self.assertEqual(s["gain_only"]["A_raw"]["strict_core"], 0)
        self.assertEqual(s["gain_only"]["B_gain"]["strict_core"], 4)
        self.assertEqual(s["blocks_only"]["B_gain"]["strict_core"], 0)
        self.assertEqual(s["blocks_only"]["C_gain_blocks"]["strict_core"], 4)
        self.assertEqual(s["phase_only"]["C_gain_blocks"]["strict_core"], 0)
        self.assertEqual(s["phase_only"]["D_gain_blocks_phase"]["strict_core"], 4)

    def test_upstream_192sym_4arm_20db_vs_8db_separation(self) -> None:
        res = run_baseband_192sym_4arm_diagnostic(roots_per_snr=4, snrs_db=(20.0, 8.0), base_seed=22401)
        d20 = res["by_snr"]["snr_20db"]["arms"]
        self.assertEqual(d20["A_raw"]["strict_core_roots"][0], 0)
        self.assertEqual(d20["C_gain_blocks"]["strict_core_roots"][0], 0)
        self.assertEqual(d20["D_gain_blocks_phase"]["strict_core_roots"], [4, 4])
        self.assertTrue(d20["D_gain_blocks_phase"]["mean_mse_common_separable"])
        d8 = res["by_snr"]["snr_8db"]["arms"]["D_gain_blocks_phase"]
        self.assertEqual(d8["iid_foil_rejected_at_tau_iid"], [24, 24])

    def test_private_checkpoint_adapter_refuses_cold_substitution(self) -> None:
        out = evaluate_frozen_checkpoint_adapter(None, None)
        self.assertEqual(out["status"], "BLOCKED_NO_PRIVATE_CHECKPOINT")
        self.assertEqual(out["new_training_steps"], 0)

    def test_host_3stage_classifier_modes(self) -> None:
        # 1. Single-slot collapse (like V47 clean-symbol oracle: P=100%, Q=0%)
        single_slot = [
            Host3StageSample("r0", True, "P", "TRUE", "R14", True, "YES", 3.0, True, "P", True, False),
            Host3StageSample("r0", True, "Q", "TRUE", "R40", True, "NO", -2.0, True, "ABSENT", True, False),
            Host3StageSample("r0", False, "ABSENT", "NEAR_EDIT2", "NONE", True, "NO", -3.0, True, "ABSENT", True, True),
        ]
        self.assertEqual(diagnose_host_3stage(single_slot)["primary_failure_diagnosis"], "SINGLE_SLOT_COLLAPSE")

        # 2. Grammar OK but binding/near-foil failed (like V48 all-NO collapse)
        binding_fail = [
            Host3StageSample("r0", True, "P", "TRUE", "R14", True, "NO", -1.0, True, "ABSENT", True, False),
            Host3StageSample("r0", True, "Q", "TRUE", "R40", True, "NO", -1.0, True, "ABSENT", True, False),
            Host3StageSample("r0", False, "ABSENT", "NEAR_EDIT2", "NONE", True, "NO", -1.0, True, "ABSENT", True, True),
        ]
        self.assertEqual(
            diagnose_host_3stage(binding_fail)["primary_failure_diagnosis"],
            "SUBSTANTIVE_BINDING_OR_NEAR_FOIL_FAILURE",
        )

        # 3. Semantic odds separate cleanly, but grammar collapsed
        format_fail = [
            Host3StageSample("r0", True, "P", "TRUE", "R14", False, "INVALID", 4.0, False, "INVALID", False, False),
            Host3StageSample("r0", True, "Q", "TRUE", "R40", False, "INVALID", 3.5, False, "INVALID", False, False),
            Host3StageSample("r0", False, "ABSENT", "NEAR_EDIT2", "NONE", False, "INVALID", -4.0, False, "INVALID", False, False),
        ]
        self.assertEqual(
            diagnose_host_3stage(format_fail)["primary_failure_diagnosis"],
            "OUTPUT_GRAMMAR_OR_ADDRESS_INTERFACE_FAILURE",
        )

        ledger = archived_v41_v48_3stage_ledger()
        self.assertEqual(ledger["rounds"]["V47_ft345_0p5b_clean_symbol_and_dual_table"]["privileged_clean_symbols_root1"]["Q"], [0, 6])

    def test_grad_and_algebra_checks_pass(self) -> None:
        res = run_all_grad_and_algebra_checks()
        self.assertLess(res["V49_jacobian"]["max_gradient_residual"], 2e-6)
        self.assertTrue(res["V50_jacobian"]["masked_bias_grad_exact_zero"])
        self.assertTrue(res["balanced_loss_origin"]["origin_c0_is_1d_minimum"])
        self.assertEqual(res["algebraic_obstructions"]["global_vs_per_block_c4"]["global_c4_min_edit"], 2)
        self.assertEqual(res["algebraic_obstructions"]["aperiodic_autocorrelation_collision"]["c4_orbit_min_hamming_dist"], 2)


if __name__ == "__main__":
    unittest.main()
