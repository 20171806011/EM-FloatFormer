"""Fast CPU unit tests for Stage 22 Track 1D hardened fairness & StrongRuleHost suite."""
from __future__ import annotations

import json
from pathlib import Path
import unittest

import torch

from research.stage22_phys_1b.frontend_1bt import PromptBlindIsolationError, SealedFrontendTable1BT, attach_late_query
from research.stage22_track1d import TRACK1D_DOMAIN_PREFIX, TRACK1D_TASK_FAMILIES
from research.stage22_track1d.rule_host_baseline import ClosedDSLRuleHost
from research.stage22_track1d.track1d_generator import (
    DEV_ALIAS_FAMILIES,
    HELDOUT_ALIAS_FAMILIES,
    Track1DDataset,
    generate_track1d_dataset,
)
from research.stage22_track1d_eval_suite import (
    ABSTAIN_GOLD_MAX_FRAC,
    STRONG_RULE_MAX_ACC,
    TRACK1D_HARD_DOMAIN_PREFIX,
    TRACK1D_HARD_FAMILIES,
    TRACK1D_HARD_PER_FAMILY,
    TRACK1D_HARD_TOTAL_COUNT,
)
from research.stage22_track1d_eval_suite.strong_rule_host_adversary import (
    StrongRuleHost,
    _audit_closed_dsl,
    _audit_stage22_track1d_leaks,
    _audit_track1d_hard,
)
from research.stage22_track1d_eval_suite.track1d_hard_suite import (
    HARD_ALIAS_FAMILIES,
    HARD_SPACING_TUPLES,
    HardOracleSemanticInterpreter,
    Track1DHardDataset,
    audit_prose_completeness,
    classify_prediction_outcome,
    find_abstention_letter,
    generate_track1d_hard_dataset,
    is_degenerate_table,
)

torch.set_num_threads(1)


class TestTrack1DHardenedSuite(unittest.TestCase):
    ds_v1: Track1DDataset
    ds_hard: Track1DHardDataset

    @classmethod
    def setUpClass(cls) -> None:
        cls.ds_v1 = generate_track1d_dataset()
        cls.ds_hard = generate_track1d_hard_dataset()

    def test_strong_rule_host_closed_dsl_100_percent(self) -> None:
        strong_rh = StrongRuleHost(profile="full_adversary", allow_heuristic_fallback=False)
        res = _audit_closed_dsl(strong_rh, self.ds_v1)
        self.assertTrue(res["passed"])
        self.assertEqual(res["accuracy"], 1.0)
        self.assertGreaterEqual(res["total"], 30)

    def test_exposes_stage22_track1d_n128_leaks(self) -> None:
        audit = _audit_stage22_track1d_leaks(self.ds_v1)
        self.assertEqual(audit["n_total"], 128)
        self.assertEqual(audit["oracle_all128_acc"], 1.0)
        self.assertEqual(audit["dev_only_strong_rule_dev64_acc"], 1.0)
        self.assertEqual(audit["full_strong_rule_all128_acc"], 1.0)
        self.assertEqual(audit["leak_to_strong_rule_count"], 128)
        self.assertEqual(audit["survivor_count"], 0)
        self.assertIn("EXPOSED_TEMPLATE_LEAK", audit["finding"])

    def test_track1d_hard_size_disjointness_determinism_and_prose(self) -> None:
        self.assertEqual(len(self.ds_hard.examples), TRACK1D_HARD_TOTAL_COUNT)
        self.assertEqual(
            self.ds_hard.stats["n_per_family_counts"],
            {fam: TRACK1D_HARD_PER_FAMILY for fam in TRACK1D_HARD_FAMILIES},
        )
        self.assertNotEqual(TRACK1D_HARD_DOMAIN_PREFIX, TRACK1D_DOMAIN_PREFIX)
        self.assertEqual(set(TRACK1D_TASK_FAMILIES) & set(TRACK1D_HARD_FAMILIES), set())

        v1_aliases = {a for fam in (DEV_ALIAS_FAMILIES + HELDOUT_ALIAS_FAMILIES) for a in fam}
        hard_aliases = {a for fam in HARD_ALIAS_FAMILIES for a in fam}
        self.assertEqual(v1_aliases & hard_aliases, set())

        hard_steps = {s for tup in HARD_SPACING_TUPLES for s in tup}
        self.assertEqual(hard_steps & {11, 13, 14, 18, 19, 20}, set())

        for ex in self.ds_hard.examples:
            self.assertTrue(audit_prose_completeness(ex), f"Incomplete prose on {ex.example_id}")
            for fn, tbl in ex.sealed_tables.items():
                self.assertTrue(tbl.verify_seal(), f"Seal broken on {ex.example_id}:{fn}")
                self.assertTrue(tbl.sealed_before_query)

        # Determinism check on first 5 examples (1 per family)
        ds_small = generate_track1d_hard_dataset(n_per_family=1, target_ctrl_count=2)
        for i, ex_s in enumerate(ds_small.examples):
            self.assertEqual(ex_s.q_spec_text, self.ds_hard.examples[i].q_spec_text)
            self.assertEqual(
                ex_s.sealed_tables["T_ORACLE"].table_sha256,
                self.ds_hard.examples[i].sealed_tables["T_ORACLE"].table_sha256,
            )

    def test_abstention_contract_and_tamper_rejection(self) -> None:
        self.assertLessEqual(self.ds_hard.stats["abstain_gold_frac"], ABSTAIN_GOLD_MAX_FRAC)

        # PARSE_ABSTAIN must NEVER receive credit on gold abstention items
        abs_examples = [ex for ex in self.ds_hard.examples if ex.is_abstain_gold]
        self.assertGreater(len(abs_examples), 0)
        for ex in abs_examples:
            sc_parse = classify_prediction_outcome(
                pred_letter=None,
                parse_status="UNPARSED_OPEN_SPEC",
                truth_letter=ex.truth_output,
                option_map=ex.option_map,
            )
            self.assertFalse(sc_parse["correct"])
            self.assertEqual(sc_parse["abstention_kind"], "PARSE_ABSTAIN")

            abs_ltr = find_abstention_letter(ex.option_map)
            sc_pol = classify_prediction_outcome(
                pred_letter=abs_ltr,
                parse_status="ORACLE_AST",
                truth_letter=ex.truth_output,
                option_map=ex.option_map,
            )
            self.assertTrue(sc_pol["correct"])
            self.assertEqual(sc_pol["abstention_kind"], "POLICY_ABSTAIN")

        # POWER_68 / NULL_68 tables trigger uniform degenerate-table abstention
        self.assertTrue(is_degenerate_table(self.ds_hard.power_68_probes[0].sealed_table_a.state))
        self.assertTrue(is_degenerate_table(self.ds_hard.null_68_probes[0].sealed_table_a.state))

        # Tampered table_sha256 must fail closed on attach_late_query
        orig = self.ds_hard.examples[0].sealed_tables["T_ORACLE"]
        tampered = SealedFrontendTable1BT(
            frontend_name=orig.frontend_name,
            mode=orig.mode,
            is_deployable=orig.is_deployable,
            state=orig.state,
            table_text=orig.table_text + " ",
            table_sha256=orig.table_sha256,
            state_sha256=orig.state_sha256,
            input_iq_sha256=orig.input_iq_sha256,
            sealed_before_query=True,
            seal_sequence_id=orig.seal_sequence_id,
            diagnostics=dict(orig.diagnostics),
        )
        with self.assertRaises(PromptBlindIsolationError):
            attach_late_query(tampered, self.ds_hard.examples[0].q_spec_text)

    def test_strong_rule_is_superset_of_closed_dsl_and_hard_suite_passes(self) -> None:
        closed_rh = ClosedDSLRuleHost()
        strong_rh = StrongRuleHost(profile="full_adversary", allow_heuristic_fallback=False)
        for ex in self.ds_hard.examples:
            st = ex.sealed_tables["T_ORACLE"].state
            c_pred, c_stat = closed_rh.predict_text(st, ex.q_spec_text, ex.aliases, ex.option_map)
            s_pred, s_stat = strong_rh.predict_text(st, ex.q_spec_text, ex.aliases, ex.option_map)
            if c_pred is not None and c_stat.startswith("REGEX_"):
                self.assertIsNotNone(s_pred, f"StrongRuleHost missed {c_stat} on {ex.example_id}")
                self.assertEqual(s_pred, c_pred)
                self.assertEqual(s_stat, c_stat)

        audit = _audit_track1d_hard(self.ds_hard)
        self.assertTrue(audit["hard_suite_gate"]["passed"])
        self.assertEqual(audit["accuracy_table"]["oracle_semantic_interpreter"], 1.0)
        self.assertLess(audit["accuracy_table"]["strong_rule_full_strict"], STRONG_RULE_MAX_ACC)
        self.assertLess(audit["accuracy_table"]["strong_rule_full_with_heuristic_fallback"], STRONG_RULE_MAX_ACC)
        self.assertLess(audit["accuracy_table"]["closed_dsl_rule_host"], STRONG_RULE_MAX_ACC)
        self.assertLessEqual(audit["accuracy_table"]["always_abstain_baseline"], ABSTAIN_GOLD_MAX_FRAC)
        self.assertGreater(
            audit["accuracy_table"]["g4_cfo_oracle_em2_acc"],
            audit["accuracy_table"]["g4_cfo_oracle_b0_acc"],
        )

        # POWER_68 / NULL_68 == 0 violations
        self.assertGreaterEqual(audit["controls"]["oracle_power_68"]["n_probes"], 60)
        self.assertGreaterEqual(audit["controls"]["oracle_null_68"]["n_probes"], 60)
        self.assertEqual(audit["controls"]["oracle_pooled_violations"], 0)
        self.assertEqual(audit["controls"]["strong_rule_pooled_violations"], 0)

        # WRONG_ROOT negative control catches stale memorizer 100% while grounded oracle switches 100%
        self.assertEqual(audit["controls"]["wrong_root_oracle"]["n_probes"], 64)
        self.assertEqual(audit["controls"]["wrong_root_oracle"]["grounded_switch_rate"], 1.0)
        self.assertEqual(audit["controls"]["wrong_root_oracle"]["stale_original_rate"], 0.0)
        self.assertEqual(audit["controls"]["wrong_root_stale_memorizer_canary"]["stale_original_rate"], 1.0)

        # Direct oracle consistency spot-check on POWER_68 twin flips
        oracle = HardOracleSemanticInterpreter()
        pr = self.ds_hard.power_68_probes[0]
        self.assertNotEqual(pr.full_truth_a, pr.full_truth_b)
        self.assertEqual(pr.sealed_table_a.table_sha256, pr.sealed_table_b.table_sha256)
        self.assertEqual(
            oracle.predict(pr.sealed_table_a.state, pr.policy_ast, pr.aliases, pr.option_map),
            find_abstention_letter(pr.option_map),
        )

    def test_fairness_audit_report_json_hygiene(self) -> None:
        report_path = Path(__file__).resolve().parent.parent / "fairness_audit_report.json"
        raw = report_path.read_bytes()
        self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
        self.assertNotIn(b"\r\n", raw)
        self.assertNotIn(b"\r", raw)

        def _reject_nonfinite(tok: str) -> None:
            raise ValueError(f"Non-finite JSON token: {tok}")

        data = json.loads(raw.decode("utf-8"), parse_constant=_reject_nonfinite)
        self.assertTrue(data["overall_passed"])
        self.assertEqual(data["stage22_track1d_n128_leak_audit"]["leak_to_strong_rule_count"], 128)
        self.assertEqual(data["track1d_hard_audit"]["dataset_stats"]["n_examples"], TRACK1D_HARD_TOTAL_COUNT)
        self.assertEqual(data["track1d_hard_audit"]["accuracy_table"]["oracle_semantic_interpreter"], 1.0)
        self.assertLess(
            data["track1d_hard_audit"]["accuracy_table"]["strong_rule_full_strict"],
            STRONG_RULE_MAX_ACC,
        )
        self.assertLess(
            data["track1d_hard_audit"]["accuracy_table"]["strong_rule_full_with_heuristic_fallback"],
            STRONG_RULE_MAX_ACC,
        )
        self.assertEqual(data["track1d_hard_audit"]["controls"]["oracle_pooled_violations"], 0)
        self.assertEqual(data["track1d_hard_audit"]["controls"]["wrong_root_oracle"]["grounded_switch_rate"], 1.0)


if __name__ == "__main__":
    unittest.main()
