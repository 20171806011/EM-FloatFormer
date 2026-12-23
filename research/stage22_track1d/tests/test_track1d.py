"""CPU Unit Tests for Stage 22 Track 1D (Open-Spec NL + RF vs Row-0 RuleHost)."""
from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

import torch

from research.stage22_track1d import (
    TRACK1D_DEV_COUNT,
    TRACK1D_HELDOUT_COUNT,
    TRACK1D_TASK_FAMILIES,
    TRACK1D_TOTAL_COUNT,
)
from research.stage22_track1d.eval_track1d import evaluate_track1d
from research.stage22_track1d.rule_host_baseline import ClosedDSLRuleHost, OracleSemanticInterpreter
from research.stage22_track1d.track1d_generator import (
    Track1DDataset,
    generate_track1d_dataset,
)

torch.set_num_threads(1)


class TestTrack1D(unittest.TestCase):
    ds: Track1DDataset

    @classmethod
    def setUpClass(cls) -> None:
        cls.ds = generate_track1d_dataset()

    def test_dataset_size_disjointness_and_entropy(self) -> None:
        self.assertEqual(len(self.ds.dev), TRACK1D_DEV_COUNT)
        self.assertEqual(len(self.ds.held_out), TRACK1D_HELDOUT_COUNT)
        self.assertEqual(len(self.ds.all_examples), TRACK1D_TOTAL_COUNT)

        stats = self.ds.entropy_stats
        self.assertTrue(stats["zero_policy_leakage"])
        self.assertEqual(stats["dev_held_out_signature_overlap"], 0)
        self.assertEqual(stats["unseen_held_out_signature_frac"], 1.0)
        self.assertGreater(stats["h_q_spec_given_s_train_bits"], 2.0)

        # Verify disjoint alias pools between dev and held_out
        dev_aliases = {a for ex in self.ds.dev for a in ex.aliases}
        ho_aliases = {a for ex in self.ds.held_out for a in ex.aliases}
        self.assertEqual(dev_aliases & ho_aliases, set())

        # Verify all 5 task families populated in both splits
        dev_fams = {ex.task_family for ex in self.ds.dev}
        ho_fams = {ex.task_family for ex in self.ds.held_out}
        self.assertEqual(dev_fams, set(TRACK1D_TASK_FAMILIES))
        self.assertEqual(ho_fams, set(TRACK1D_TASK_FAMILIES))

    def test_determinism_and_seal_before_query(self) -> None:
        ds2 = generate_track1d_dataset(n_dev=10, n_held_out=10, target_ctrl_per_split=4)
        for i in range(10):
            self.assertEqual(ds2.dev[i].q_spec_text, self.ds.dev[i].q_spec_text)
            self.assertEqual(
                ds2.dev[i].sealed_tables["T_ORACLE"].table_sha256,
                self.ds.dev[i].sealed_tables["T_ORACLE"].table_sha256,
            )
            self.assertTrue(self.ds.dev[i].sealed_tables["T_ORACLE"].sealed_before_query)
            self.assertTrue(self.ds.dev[i].sealed_tables["T_EM2"].verify_seal())
            self.assertTrue(self.ds.dev[i].sealed_tables["T_B0_PHYS"].verify_seal())

    def test_controls_are_phase_sensitive_and_byte_identical(self) -> None:
        self.assertGreaterEqual(len(self.ds.power_68_probes), 16)
        self.assertEqual(len(self.ds.power_68_probes), len(self.ds.null_68_probes))
        for pr in self.ds.power_68_probes:
            self.assertTrue(pr.twin_table_sha256_equal)
            self.assertEqual(pr.sealed_table_a.table_sha256, pr.sealed_table_b.table_sha256)
            self.assertNotEqual(pr.full_truth_a, pr.full_truth_b)
        for pr in self.ds.null_68_probes:
            self.assertTrue(pr.twin_table_sha256_equal)
            self.assertEqual(pr.sealed_table_a.table_sha256, pr.sealed_table_b.table_sha256)

    def test_oracle_100_vs_rule_host_below_20_and_cfo_gap(self) -> None:
        oracle = OracleSemanticInterpreter()
        rh = ClosedDSLRuleHost()
        or_hits = 0
        rh_hits = 0
        for ex in self.ds.all_examples:
            st = ex.sealed_tables["T_ORACLE"].state
            self.assertEqual(oracle.predict(st, ex.policy_ast, ex.aliases, ex.option_map), ex.truth_output)
            or_hits += 1
            pred_rh, _ = rh.predict_text(st, ex.q_spec_text, ex.aliases, ex.option_map)
            if pred_rh == ex.truth_output:
                rh_hits += 1
        self.assertEqual(or_hits, TRACK1D_TOTAL_COUNT)
        self.assertLess(rh_hits / TRACK1D_TOTAL_COUNT, 0.20)

        # Verify CFO frontend physics: T_EM2 beats T_B0_PHYS on g=4 stratum
        g4 = [ex for ex in self.ds.all_examples if ex.g_rad > 0.0]
        em2_acc = sum(1 for ex in g4 if ex.oracle_em2_match) / len(g4)
        b0_acc = sum(1 for ex in g4 if ex.oracle_b0_match) / len(g4)
        self.assertGreater(em2_acc, b0_acc)

    def test_eval_pass_and_fail_gates_and_finite_lf_receipt(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_or = Path(td) / "oracle_receipt.json"
            rec_or = evaluate_track1d(dataset=self.ds, mock_mode="oracle_mock", out_path=out_or)
            self.assertTrue(rec_or["gate"]["passed"])
            self.assertEqual(rec_or["gate"]["llm_heldout64_acc"], 1.0)
            self.assertLess(rec_or["gate"]["rule_host_heldout64_acc"], 0.20)
            self.assertEqual(rec_or["controls"]["total_ctrl_violations"], 0)
            self.assertTrue(rec_or["closed_dsl_rule_host_sanity"]["passed"])
            self.assertEqual(rec_or["closed_dsl_rule_host_sanity"]["accuracy"], 1.0)
            raw = out_or.read_bytes()
            self.assertNotIn(b"\r\n", raw)
            parsed = json.loads(raw.decode("utf-8"))
            self.assertEqual(len(parsed["per_example_predictions"]), TRACK1D_TOTAL_COUNT)

            rec_85 = evaluate_track1d(dataset=self.ds, mock_mode="synthetic_llm_85")
            self.assertTrue(rec_85["gate"]["passed"])
            self.assertGreaterEqual(rec_85["gate"]["llm_heldout64_acc"], 0.80)
            self.assertEqual(rec_85["controls"]["total_ctrl_violations"], 0)

            rec_rh = evaluate_track1d(dataset=self.ds, mock_mode="rule_only_mock")
            self.assertFalse(rec_rh["gate"]["passed"])
            self.assertLess(rec_rh["gate"]["llm_heldout64_acc"], 0.20)

            rec_rand = evaluate_track1d(dataset=self.ds, mock_mode="random_mock")
            self.assertFalse(rec_rand["gate"]["passed"])


if __name__ == "__main__":
    unittest.main()
