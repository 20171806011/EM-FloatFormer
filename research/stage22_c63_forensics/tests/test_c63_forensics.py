"""Fast pure-CPU unit tests for `research.stage22_c63_forensics` (Dot2API #58 Amendment #1)."""
from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
import re
import unittest

os.environ.setdefault("OMP_NUM_THREADS", "1")

import torch

torch.set_num_threads(1)

from research.stage22_c63_forensics import (
    C63_FIXTURE_SCHEMA,
    C63_FORENSICS_SCHEMA,
    C63_FORENSICS_SPEC_ID,
    INTERVENTION_CONDITIONS,
    STRUCTURAL_CLASSES,
)
from research.stage22_c63_forensics.c63_baseline_decomposition import (
    _build_baseline_prediction_map,
    _extract_d0r_four_condition_rows,
    build_matched_root_intervention_fixture,
    compute_b2_comp_baselines_and_entropies,
    compute_non_comp_flow_baselines,
    evaluate_fixture_against_predictions,
)
from research.stage22_host_1a.data_s22a import build_s22a_d0r_manifest

PKG_DIR = Path(__file__).resolve().parents[1]
REPORT_PATH = PKG_DIR / "c63_forensics_report.json"
FIXTURE_PATH = PKG_DIR / "c63_matched_root_fixture.json"
SHA_PATH = PKG_DIR / "SHA256SUMS"

# Guard against host path / username / email leaks inside any packaged artifact.
FORBIDDEN_TEXT_PATTERNS = (
    re.compile(r"[A-Za-z]:" + r"\\" + r"Users" + r"\\", re.IGNORECASE),
    re.compile("/" + "Users" + r"/[^/\s]+"),
    re.compile("/" + "home" + r"/[^/\s]+"),
    re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}"),
)


def _reject_json_constant(val: str) -> None:
    raise AssertionError(f"Non-finite JSON constant forbidden: {val!r}")


def _assert_all_numbers_finite(obj: object, path: str = "$") -> None:
    if isinstance(obj, bool) or obj is None or isinstance(obj, (int, str)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise AssertionError(f"Non-finite float at {path}: {obj!r}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_all_numbers_finite(v, f"{path}.{k}")
        return
    if isinstance(obj, list):
        for i, v in enumerate(obj):
            _assert_all_numbers_finite(v, f"{path}[{i}]")
        return
    raise AssertionError(f"Unexpected JSON value type at {path}: {type(obj).__name__}")


class TestC63Forensics(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = json.loads(REPORT_PATH.read_text(encoding="utf-8"), parse_constant=_reject_json_constant)
        cls.fixture = json.loads(FIXTURE_PATH.read_text(encoding="utf-8"), parse_constant=_reject_json_constant)
        cls.d0r_man = build_s22a_d0r_manifest("a_d0r_fit", n_roots=16, verify_oracles=False)
        cls.train_rows, cls.eval_rows = _extract_d0r_four_condition_rows(cls.d0r_man, strict_answer_change_t12=False)

    def test_01_schemas_and_epistemic_flags(self) -> None:
        self.assertEqual(self.report["schema"], C63_FORENSICS_SCHEMA)
        self.assertEqual(self.report["spec_id"], C63_FORENSICS_SPEC_ID)
        self.assertEqual(self.fixture["schema"], C63_FIXTURE_SCHEMA)
        self.assertEqual(self.fixture["spec_id"], C63_FORENSICS_SPEC_ID)
        ev = self.report["epistemic_verdicts"]
        self.assertTrue(ev["clean_b_given_gold_a_32_of_32_refutes_diagnostic_sufficiency"])
        self.assertTrue(ev["clean_32_of_32_achievable_without_signal_table"])
        self.assertFalse(ev["aggregate_clean_plus_ols_alone_proves_exact_3to1_mechanism"])
        self.assertTrue(ev["requires_live_checkpoint_matched_root_free_suffix_intervention"])
        self.assertFalse(ev["permanent_alpha_encoding_invalidation_claimed"])
        priv = self.report["privacy_and_hygiene"]
        self.assertFalse(priv["blind64_touched"])
        self.assertFalse(priv["gpu_used"])
        self.assertFalse(priv["lean_used"])

    def test_02_exact_closed_form_entropies_and_structural_symmetry(self) -> None:
        recomputed = compute_b2_comp_baselines_and_entropies(self.train_rows, self.eval_rows)
        h_3to1 = -0.75 * math.log(0.75) - 0.25 * math.log(0.25)
        h_b_ga = 0.75 * (-(2.0 / 3.0) * math.log(2.0 / 3.0) - (1.0 / 3.0) * math.log(1.0 / 3.0))
        h_ab = h_3to1 + h_b_ga
        mi_ab = h_3to1 - h_b_ga

        strat = recomputed["exact_conditional_entropies_by_structural_class"]
        for sc in ("pooled", *STRUCTURAL_CLASSES):
            tw = strat[sc]["train_weighted_2clean_1t1_1t2"]
            self.assertAlmostEqual(tw["H_a_given_prompt"]["nats"], h_3to1, places=7)
            self.assertAlmostEqual(tw["H_b_given_prompt"]["nats"], h_3to1, places=7)
            self.assertAlmostEqual(tw["H_b_given_gold_a_prompt"]["nats"], h_b_ga, places=7)
            self.assertAlmostEqual(tw["H_ab_given_prompt"]["nats"], h_ab, places=7)
            self.assertAlmostEqual(tw["I_a_b_given_prompt"]["nats"], mi_ab, places=7)
            self.assertAlmostEqual(tw["H_a_given_prompt"]["bits"], h_3to1 / math.log(2.0), places=7)
            self.assertAlmostEqual(tw["H_b_given_gold_a_prompt"]["bits"], h_b_ga / math.log(2.0), places=7)
            # T12 hits exact zero-support events under train posterior (reported finite via Laplace eps)
            t12_nll = strat[sc]["by_condition"]["T12"]["train_posterior_ce_b_given_gold_a"]
            self.assertEqual(t12_nll["exact_zero_prob_count"], strat[sc]["by_condition"]["T12"]["n"])
            self.assertTrue(t12_nll["surprisal_is_unbounded"])
            self.assertTrue(math.isfinite(t12_nll["laplace_eps_1e6_mean_nll_nats"]))

        # Verify saved report matches live recomputation exactly
        saved_strat = self.report["b2_comp_decomposition"]["exact_conditional_entropies_by_structural_class"]
        self.assertEqual(saved_strat, strat)

    def test_03_exact_32_of_32_baseline_decomposition(self) -> None:
        decomp = self.report["b2_comp_decomposition"]["clean_32_of_32_decomposition_by_condition"]
        # CLEAN: freq=13.0 + prompt_inc=19.0 = 32.0 (0 signal required), unique argmax on all 32/32!
        clean_bga = decomp["CLEAN"]["b_given_gold_a"]
        self.assertAlmostEqual(clean_bga["global_freq_only_expected_hits"], 13.0)
        self.assertEqual(clean_bga["global_freq_only_smallest_tie_hits"], 12)
        self.assertAlmostEqual(clean_bga["visible_prompt_increment_over_freq_hits"], 19.0)
        self.assertAlmostEqual(clean_bga["visible_prompt_total_hits"], 32.0)
        self.assertEqual(clean_bga["visible_prompt_unique_argmax_count"], 32)
        self.assertAlmostEqual(clean_bga["signal_table_required_beyond_prompt_hits"], 0.0)
        # T1: also 32/32 zero-signal on b|gold_a, 0/32 on position-0 a
        self.assertAlmostEqual(decomp["T1"]["b_given_gold_a"]["visible_prompt_total_hits"], 32.0)
        self.assertAlmostEqual(decomp["T1"]["a_position0"]["visible_prompt_total_hits"], 0.0)
        # T2 and T12: 0/32 zero-signal prompt-only on b|gold_a (full 32/32 signal required!)
        for cond in ("T2", "T12"):
            c_bga = decomp[cond]["b_given_gold_a"]
            self.assertAlmostEqual(c_bga["visible_prompt_total_hits"], 0.0)
            self.assertAlmostEqual(c_bga["signal_table_required_beyond_prompt_hits"], 32.0)
            self.assertAlmostEqual(c_bga["signal_table_required_fraction"], 1.0)

        # Canonical (e1, e2, delta) alone (28 unique keys) suffices for 32/32 CLEAN b|gold_a
        hl = self.report["b2_comp_decomposition"]["headline_clean_b_given_gold_a_proof"]
        self.assertAlmostEqual(hl["edges_and_delta_only_acc"], 1.0)
        self.assertFalse(hl["signal_table_needed_for_clean_32_of_32"])

    def test_04_non_comp_baselines_match_live_c63(self) -> None:
        nc = compute_non_comp_flow_baselines(self.d0r_man)
        self.assertEqual(nc, self.report["non_comp_flow_baselines"])
        self.assertAlmostEqual(nc["flows"]["B1"]["freq_semantic_eval_acc"], 50.0 / 96.0, places=7)
        self.assertAlmostEqual(nc["flows"]["B1"]["freq_letter_eval_acc"], 50.0 / 96.0, places=7)
        self.assertAlmostEqual(nc["flows"]["B_ABST"]["freq_semantic_eval_acc"], 0.5, places=7)
        self.assertAlmostEqual(nc["flows"]["B_ABST"]["freq_letter_eval_acc"], 23.0 / 64.0, places=7)
        self.assertAlmostEqual(nc["flows"]["B2-jump"]["freq_semantic_eval_acc"], 0.2, places=7)
        self.assertEqual(nc["flows"]["B2-jump"]["freq_letter_mode_tied_winners"], ["B", "C"])
        # Exact theoretical single_ans mean prior entropy = (H_B1 + H_AB + H_jump)/3 ~ 1.03943 nats
        self.assertAlmostEqual(nc["equal_weighted_single_ans_prior_entropy"]["nats"], 1.03943134, places=7)

    def test_05_reference_benchmarks_as2_and_nondeg64(self) -> None:
        ref = self.report["reference_benchmark_entropies"]
        s2 = ref["a_s2_fit_b2_comp"]
        self.assertEqual(s2["t12_count"], 0)
        self.assertEqual(s2["op_counts"], {"T1": 128, "T2": 128})
        self.assertAlmostEqual(
            s2["by_structural_class"]["pooled"]["by_root_index"]["H_a_given_root"]["nats"],
            0.5 * math.log(2.0),
            places=7,
        )
        self.assertAlmostEqual(
            s2["by_structural_class"]["pooled"]["by_root_index"]["H_b_given_gold_a_root"]["nats"],
            0.5 * math.log(2.0),
            places=7,
        )
        nd = ref["b2_nondeg64"]
        self.assertEqual(nd["n_roots"], 64)
        self.assertEqual(nd["n_queries"], 128)
        self.assertAlmostEqual(nd["H_a_marginal"]["nats"], math.log(4.0), places=7)
        self.assertAlmostEqual(nd["H_b_given_gold_a_marginal"]["nats"], math.log(4.0), places=7)

    def test_06_matched_root_fixture_invariants_and_scorers(self) -> None:
        # Regenerate with full C4-power & O1/O2 dual-oracle waveform verification
        fresh_fixture = build_matched_root_intervention_fixture(self.d0r_man, verify_waveforms=True)
        self.assertEqual(fresh_fixture, self.fixture)

        for pname in ("d0r_exact_matched_t", "strict_answer_change_t12"):
            panel = self.fixture["panels"][pname]
            self.assertEqual(panel["n_records"], 128)
            self.assertEqual(panel["verification"]["c4_power_equal_verified"], 128)
            self.assertEqual(panel["verification"]["dual_oracle_o1_o2_verified"], 128)
            self.assertEqual(panel["verification"]["clean_t1_t2_exact_d0r_waveform_matches"], 96)

            # Group by base query (root_index, comp_name) and check free-suffix matching
            groups: dict[tuple[int, str], list[dict[str, object]]] = {}
            for rec in panel["records"]:
                groups.setdefault((int(rec["root_index"]), str(rec["comp_name"])), []).append(rec)
            self.assertEqual(len(groups), 32)
            for grp in groups.values():
                self.assertEqual(sorted(str(r["condition"]) for r in grp), sorted(INTERVENTION_CONDITIONS))
                self.assertEqual(len({str(r["user_suffix"]) for r in grp}), 1)
                self.assertEqual(len({str(r["user_suffix_sha256"]) for r in grp}), 1)
                self.assertEqual(len({tuple(r["starts"]) for r in grp}), 1)
                self.assertEqual(len({tuple(r["aliases"]) for r in grp}), 1)
                self.assertEqual(len({str(r["state_sha256"]) for r in grp}), 4)
                self.assertEqual(len({str(r["page_sha256"]) for r in grp}), 4)

            # Verify replay scorers separate oracle vs prompt-only memorizer vs global frequency
            s_oracle = evaluate_fixture_against_predictions(panel, _build_baseline_prediction_map(panel, "oracle_signal"))
            self.assertEqual(s_oracle["min_condition_b_given_gold_a_rate"], 1.0)
            self.assertEqual(s_oracle["memorizer_gap_clean_minus_t12_b_given_gold_a"], 0.0)

            s_mem = evaluate_fixture_against_predictions(panel, _build_baseline_prediction_map(panel, "prompt_only_memorizer"))
            self.assertEqual(s_mem["by_condition"]["CLEAN"]["pooled"]["b_given_gold_a_rate"], 1.0)
            self.assertEqual(s_mem["by_condition"]["T1"]["pooled"]["b_given_gold_a_rate"], 1.0)
            self.assertEqual(s_mem["by_condition"]["T2"]["pooled"]["b_given_gold_a_rate"], 0.0)
            self.assertEqual(s_mem["by_condition"]["T12"]["pooled"]["b_given_gold_a_rate"], 0.0)
            self.assertEqual(s_mem["by_condition"]["T1"]["pooled"]["free_exact_rate"], 0.0)
            self.assertEqual(s_mem["memorizer_gap_clean_minus_t2_b_given_gold_a"], 1.0)
            self.assertEqual(s_mem["memorizer_gap_clean_minus_t12_b_given_gold_a"], 1.0)

            s_freq = evaluate_fixture_against_predictions(panel, _build_baseline_prediction_map(panel, "global_freq_only"))
            self.assertEqual(s_freq["by_condition"]["CLEAN"]["pooled"]["a_exact_hits"], 8)
            self.assertEqual(s_freq["by_condition"]["CLEAN"]["pooled"]["b_given_gold_a_hits"], 12)
            self.assertEqual(s_freq["by_condition"]["CLEAN"]["pooled"]["free_exact_hits"], 2)

        # Exact T12 field-change checks
        self.assertEqual(self.fixture["panels"]["d0r_exact_matched_t"]["verification"]["t12_changes_vs_clean"]["a_changed"], 32)
        self.assertEqual(self.fixture["panels"]["d0r_exact_matched_t"]["verification"]["t12_changes_vs_clean"]["b_changed"], 32)
        self.assertEqual(self.fixture["panels"]["d0r_exact_matched_t"]["verification"]["t12_changes_vs_clean"]["s_changed"], 18)
        self.assertEqual(
            self.fixture["panels"]["strict_answer_change_t12"]["verification"]["t12_changes_vs_clean"]["all_5_fields_changed"],
            32,
        )

    def test_07_live_telemetry_forensics_consistency(self) -> None:
        live = self.report["live_receipt_telemetry_forensics"]
        if "c63_a_d0r" in live:
            c63 = live["c63_a_d0r"]
            self.assertEqual(c63["checks"]["256"]["B1_strict_roots"], 0)
            self.assertEqual(c63["checks"]["256"]["B_ABST_strict_roots"], 0)
            self.assertEqual(c63["checks"]["256"]["B2_jump_strict_roots"], 0)
            self.assertEqual(c63["checks"]["256"]["B2_comp_strict_roots"], 1)
            self.assertEqual(c63["checks"]["256"]["b2_comp_counts"]["A_exact"], 10)
            self.assertEqual(c63["checks"]["256"]["b2_comp_counts"]["B_exact_given_gold_A"], 32)
            # Non-zero exact binomial p-values must remain strictly > 0.0 and finite
            p_b = c63["checks"]["256"]["exact_tests"]["b_given_gold_a_vs_uniform_0p25_binom_1s_p"]
            self.assertGreater(p_b, 0.0)
            self.assertLess(p_b, 1e-18)
            p_bg = c63["checks"]["256"]["exact_tests"]["b_given_gold_a_vs_global_freq_0p40625_binom_1s_p"]
            self.assertGreater(p_bg, 0.0)
            self.assertLess(p_bg, 1e-12)
            # Fixture sha256 recorded in report matches actual file
            actual_fix_sha = hashlib.sha256(FIXTURE_PATH.read_bytes()).hexdigest()
            self.assertEqual(self.report["matched_root_fixture_artifact"]["sha256"], actual_fix_sha)

    def test_08_hygiene_lf_no_bom_finite_json_no_leaks_and_sha256sums(self) -> None:
        _assert_all_numbers_finite(self.report)
        _assert_all_numbers_finite(self.fixture)

        all_files = sorted(
            (
                p for p in PKG_DIR.rglob("*")
                if p.is_file() and "__pycache__" not in p.parts and p.name != "SHA256SUMS"
            ),
            key=lambda p: p.relative_to(PKG_DIR).as_posix(),
        )
        self.assertGreaterEqual(len(all_files), 6)
        self.assertFalse(any("__pycache__" in p.parts for p in PKG_DIR.rglob("*")))

        expected_lines: list[str] = []
        for fp in all_files:
            raw = fp.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM found in {fp.name}")
            self.assertNotIn(b"\r", raw, f"CR byte found in {fp.name}")
            text = raw.decode("utf-8")
            for pat in FORBIDDEN_TEXT_PATTERNS:
                self.assertIsNone(pat.search(text), f"Forbidden leak pattern {pat.pattern!r} matched in {fp.relative_to(PKG_DIR)}")
            rel_posix = fp.relative_to(PKG_DIR).as_posix()
            expected_lines.append(f"{hashlib.sha256(raw).hexdigest()}  {rel_posix}")

        if SHA_PATH.is_file():
            sha_raw = SHA_PATH.read_bytes()
            self.assertFalse(sha_raw.startswith(b"\xef\xbb\xbf"))
            self.assertNotIn(b"\r", sha_raw)
            actual_lines = sha_raw.decode("utf-8").splitlines()
            self.assertEqual(actual_lines, expected_lines)


if __name__ == "__main__":
    unittest.main()
