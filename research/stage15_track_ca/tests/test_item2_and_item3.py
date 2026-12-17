"""Unit tests for Item 2 (same-input 8 dB comparison) and Item 3 (LV5 strict bit-sealed bench)."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

PKG_ROOT = Path(__file__).resolve().parents[1]
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from track_c.lv5_sealed_bench import SealedBitState, run_lv5_sealed_bench, seal_hard_bits  # noqa: E402
from track_c.same_input_8db_comparison import run_same_input_8db_comparison  # noqa: E402


class TestItem2AndItem3(unittest.TestCase):
    def test_item2_same_input_8db_comparison_contract(self) -> None:
        res = run_same_input_8db_comparison(n_roots=6, base_seed=26201)
        pa = res["panels"]["panel_A_sample8db_sps4_matched_gain"]
        pc = res["panels"]["panel_C_symbol8db_sps1_hard_noise"]
        # Shared input hash must be 64-char hex SHA-256
        self.assertEqual(len(pa["shared_input_batch_sha256"]), 64)
        self.assertEqual(len(pc["shared_input_batch_sha256"]), 64)
        # At sps=4 (14 dB sym SNR), non-Bayesian Hard-Hamming and Top-2 Sparse MSE both achieve AUROC == 1.0
        self.assertEqual(pa["comparators"]["hard_hamming_c4"]["exact_auroc_pos_vs_edit2_near"], 1.0)
        self.assertEqual(pa["comparators"]["top2_sparse_mse_c4"]["exact_auroc_pos_vs_edit2_near"], 1.0)
        self.assertEqual(pa["comparators"]["coherent_c4_likelihood"]["exact_auroc_pos_vs_edit2_near"], 1.0)
        # At true 8 dB symbol SNR (sps=1), coherent likelihood outperforms both mean MSE and hard Hamming
        self.assertGreater(
            pc["comparators"]["coherent_c4_likelihood"]["exact_auroc_pos_vs_edit2_near"],
            pc["comparators"]["mean_mse_c4"]["exact_auroc_pos_vs_edit2_near"] + 0.15,
        )
        self.assertGreater(
            pc["comparators"]["coherent_c4_likelihood"]["exact_auroc_pos_vs_edit2_near"],
            pc["comparators"]["hard_hamming_c4"]["exact_auroc_pos_vs_edit2_near"] + 0.15,
        )

    def test_item3_lv5_strict_bit_sealing_and_bench(self) -> None:
        s2 = seal_hard_bits((1, 0), 0, "unit")
        self.assertEqual(s2.max_bits, 2)
        self.assertEqual(s2.code, 1)
        self.assertEqual(len(s2.seal_sha256), 64)
        with self.assertRaises(ValueError):
            SealedBitState(max_bits=2, code=4, seal_sha256="0" * 64)

        res = run_lv5_sealed_bench(n_trials=6000, base_seed=26301)
        self.assertTrue(res["all_checks_passed"])
        a010 = res["regimes"]["q0p10_equal_snr_canonical"]["arms"]
        self.assertTrue(a010["strict_2bit_plus_1_fresh_read_s"]["strict_bit_compliant"])
        self.assertTrue(a010["strict_3bit_R0_store_abs"]["strict_bit_compliant"])
        self.assertFalse(a010["external_soft_archive_mrc_fresh_NOT_strict_2bit"]["strict_bit_compliant"])
        self.assertFalse(a010["unsealed_old_tape_replay_read_s_AUDIT_VIOLATION"]["strict_bit_compliant"])


if __name__ == "__main__":
    unittest.main()
