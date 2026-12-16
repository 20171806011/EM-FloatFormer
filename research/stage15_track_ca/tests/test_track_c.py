"""Unit and contract tests for Track C (Dual-Exam Segregation + LV5 RF Bridge)."""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
import unittest

PKG_ROOT = Path(__file__).resolve().parents[1]
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from track_c.exam1_codeword_stress import run_exam1_benchmark  # noqa: E402
from track_c.exam2_physical_inference import run_exam2_benchmark  # noqa: E402
from track_c.lv5_rf_budget_bridge import exact_lv5_bounds, run_lv5_rf_bridge  # noqa: E402
from track_c.taxonomy import (  # noqa: E402
    ClaimScope,
    ExamTrack,
    ExamVerdict,
    ResourceBudgetLedger,
    assert_no_cross_exam_conflation,
)


class TestTrackC(unittest.TestCase):
    def test_cross_exam_segregation_rejects_duplicates(self) -> None:
        b = ResourceBudgetLedger("test_host", 1024, 256, 1, 0.0, 0)
        v1 = ExamVerdict(ExamTrack.EXAM1_CODEWORD_STRESS, ClaimScope.SYNTHETIC_CALIBRATION, 4, 0, 4, {}, b, ())
        v2 = ExamVerdict(ExamTrack.EXAM1_CODEWORD_STRESS, ClaimScope.SYNTHETIC_CALIBRATION, 4, 0, 4, {}, b, ())
        with self.assertRaises(ValueError):
            assert_no_cross_exam_conflation([v1, v2])

    def test_exam1_witness_passes_all_conditions(self) -> None:
        v = run_exam1_benchmark(roots_per_condition=1, base_seed=21001)
        self.assertEqual(v.independent_roots, 6)
        self.assertEqual(v.witness_pass_roots, 6)
        self.assertEqual(v.strict_pass_roots, 0)
        self.assertFalse(v.metrics["learned_host_evaluated"])
        c = v.metrics["witness_counts"]
        self.assertEqual(c["near_foil_rejected"], c["near_foil_n"])
        self.assertEqual(c["iid_foil_rejected"], c["iid_foil_n"])
        self.assertEqual(c["translation_exact_13bin_correct"], c["translation_pairs_n"])

    def test_exam2_physical_counterfactuals_and_c5_power_collision(self) -> None:
        v = run_exam2_benchmark(n_roots=8, snr_db=15.0, base_seed=21201)
        self.assertEqual(v.witness_pass_roots, 8)
        self.assertEqual(v.metrics["c5_coherent_phase_flip_ok"], [8, 8])
        self.assertEqual(v.metrics["c5_power_only_exact_collisions"], [8, 8])
        self.assertEqual(v.metrics["identifiability_abstain_oracle"], [3, 3])
        self.assertEqual(v.metrics["identifiability_solvable_oracle"], [4, 4])

    def test_lv5_exact_rational_cutoff_and_rf_bridge(self) -> None:
        at_cut = exact_lv5_bounds(Fraction(89, 180))
        past_cut = exact_lv5_bounds(Fraction(99, 200))
        self.assertEqual(at_cut["M_star"], Fraction(271, 400))
        self.assertEqual(at_cut["J_M"], Fraction(819, 2000))
        self.assertEqual(past_cut["M_star"], Fraction(271, 400))
        self.assertEqual(past_cut["J_M"], Fraction(0, 1))
        v = run_lv5_rf_bridge(n_trials=6000, base_seed=21301)
        self.assertTrue(v.metrics["bridge_checks_passed"])
        self.assertEqual(v.strict_pass_roots, 6)


if __name__ == "__main__":
    unittest.main()
