"""Comprehensive CPU Unit & Contract Tests for Stage 18 (B0 Physical Operator x Host Capability)."""
from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

import numpy as np

from research.stage16_three_tracks.track2_stage3b_bridge.stage3b_trainer_eval import load_host_bundle
from research.stage17_route_ab.route_b_operator import (
    PAIR_INDICES,
    extract_prompt_blind_operator_state,
    solve_b1_edge_rule,
)
from research.stage18_operator_host.panels_s18 import (
    audit_s18_panels_cpu,
    build_s18_abst_panel,
    build_s18_b1_panel,
    build_s18_b2_panel,
    build_s18_direction_panel,
    build_s18_selective_eng_panel,
    mask_slot_and_incident_pairs,
    permute_operator_state,
    render_s18_struct_table,
    rot_q4,
    verify_b2_comp_zero_parity_leak,
)
from research.stage18_operator_host.stage18_runner import main as s18_main
from research.stage18_operator_host.stats_30slot import (
    ALPHA_SLOT,
    evaluate_absolute_30slot,
    evaluate_direction_panel_30slot,
    exact_mcnemar_30slot,
)
from research.stage18_operator_host.thinking_reader import (
    validate_strict_raw_token_output,
)


class _DummyTokenizer:
    def __init__(self) -> None:
        self.id_to_str = {
            1: "A",
            2: "B",
            3: "C",
            4: " ",
            5: "\n",
            6: "step1",
            7: "bad",
            98: "<think>",
            99: "</think>",
            100: "<|im_end|>",
            101: "<|special|>",
        }

    def decode(self, ids, skip_special_tokens=False):
        return "".join(self.id_to_str.get(int(i), "?") for i in ids)


class TestStage18Contracts(unittest.TestCase):
    def test_30slot_bonferroni_exact_thresholds_and_direction_gate(self) -> None:
        self.assertAlmostEqual(ALPHA_SLOT, 0.05 / 30.0, places=12)
        # Absolute n=64, p0=0.80: 61 PASS, 60 INCONCLUSIVE, 40 FAIL, 41 INCONCLUSIVE
        r61 = evaluate_absolute_30slot("B_B1", [True] * 61 + [False] * 3)
        r60 = evaluate_absolute_30slot("B_B1", [True] * 60 + [False] * 4)
        r41 = evaluate_absolute_30slot("B_B1", [True] * 41 + [False] * 23)
        r40 = evaluate_absolute_30slot("B_B1", [True] * 40 + [False] * 24)
        self.assertEqual(r61["verdict"], "PASS")
        self.assertEqual(r60["verdict"], "INCONCLUSIVE")
        self.assertEqual(r41["verdict"], "INCONCLUSIVE")
        self.assertEqual(r40["verdict"], "FAIL")

        # Paired McNemar: 11:0 PASS, 10:0 NOT significant (p=0.001953 > 0.001667)
        m11 = exact_mcnemar_30slot("M11", [False] * 64, [True] * 11 + [False] * 53)
        m10 = exact_mcnemar_30slot("M10", [False] * 64, [True] * 10 + [False] * 54)
        self.assertTrue(m11["bonferroni_significant_and_material"])
        self.assertFalse(m10["bonferroni_significant_and_material"])

        # Direction Panel (n=64): Y2=48, Yrev=12, Ysame=4, Yinv=0 -> both_legal=64>=60, flips=60>=48, net=36>=16, p<<alpha -> PASS
        good_dir = (
            [{"pos_legal": True, "neg_legal": True, "pos_correct": True, "neg_correct": True}] * 48
            + [{"pos_legal": True, "neg_legal": True, "pos_correct": False, "neg_correct": False}] * 12
            + [{"pos_legal": True, "neg_legal": True, "pos_correct": True, "neg_correct": False}] * 4
        )
        d_pass = evaluate_direction_panel_30slot("B_DIR", good_dir)
        self.assertEqual(d_pass["verdict"], "PASS")
        self.assertEqual((d_pass["Y2"], d_pass["Yrev"], d_pass["Ysame"], d_pass["Yinv"]), (48, 12, 4, 0))

        # Linear flip trap (like Stage 17 A1: Y2=13, Yrev=11, Ysame=40) -> MUST FAIL!
        trap_dir = (
            [{"pos_legal": True, "neg_legal": True, "pos_correct": True, "neg_correct": True}] * 13
            + [{"pos_legal": True, "neg_legal": True, "pos_correct": False, "neg_correct": False}] * 11
            + [{"pos_legal": True, "neg_legal": True, "pos_correct": True, "neg_correct": False}] * 40
        )
        d_fail = evaluate_direction_panel_30slot("TRAP_DIR", trap_dir)
        self.assertEqual(d_fail["verdict"], "FAIL")

    def test_zero_parity_leak_b2_and_exact_power_rotation(self) -> None:
        enum = verify_b2_comp_zero_parity_leak()
        self.assertTrue(enum["passed"])
        self.assertEqual(enum["min_cell"], 16)
        self.assertEqual(enum["max_cell"], 16)

        rng = np.random.default_rng(18001)
        x = (rng.standard_normal(512) + 1j * rng.standard_normal(512)).astype(np.complex64)
        p0 = (x.real**2 + x.imag**2).tobytes()
        for k in (1, 2, 3):
            xk = rot_q4(x, k)
            pk = (xk.real**2 + xk.imag**2).tobytes()
            self.assertEqual(p0, pk)

    def test_panels_disjoint_dual_oracle_selective_eng_and_struct_parity(self) -> None:
        b1_fit = build_s18_b1_panel("fit", 8)
        b1_bl = build_s18_b1_panel("blind", 8)
        ab_bl = build_s18_abst_panel("blind", 8)
        b2_fit = build_s18_b2_panel("fit", 8)
        b2_bl = build_s18_b2_panel("blind", 8)
        dir_bl = build_s18_direction_panel(8)
        eng_8 = build_s18_selective_eng_panel(8)

        # Disjoint pairwise spacings
        self.assertTrue(
            {d for r in b1_fit for d in r.pairwise_distances}.isdisjoint(
                {d for r in b1_bl for d in r.pairwise_distances}
            )
        )
        self.assertTrue(
            {d for r in b2_fit for d in r.pairwise_distances}.isdisjoint(
                {d for r in b2_bl for d in r.pairwise_distances}
            )
        )

        # Dual oracle + cross-pair zero Gram + POWER_68 identical
        aud = audit_s18_panels_cpu(b1_bl, ab_bl, b2_bl, dir_bl, eng_8)
        self.assertTrue(aud["all_passed"], f"Audit failed: {aud}")
        self.assertEqual(aud["ENG"]["max_cross_gram"], 0.0)

        # B-Struct header must NOT expose detector metadata absent from B-Cont
        st = extract_prompt_blind_operator_state(eng_8[0].pages_2x2["p1_pos_p2_pos"], mode="full")
        tbl = render_s18_struct_table(st)
        self.assertNotIn("detected=", tbl)
        self.assertNotIn("status=", tbl)

        # Permutation invariance & conformal incident-pair mask
        st_perm = permute_operator_state(st, (2, 3, 0, 1))
        self.assertEqual(solve_b1_edge_rule(st_perm, 2, 3), "pos")
        self.assertEqual(solve_b1_edge_rule(st_perm, 3, 2), "neg")
        st_mask = mask_slot_and_incident_pairs(st, 0)
        self.assertEqual(st_mask.slot_rows[0][0], 0)
        for p_idx, (i, j) in enumerate(PAIR_INDICES):
            if 0 in (i, j):
                self.assertEqual(st_mask.pair_rows[p_idx], (0, 0, 0, 0, 0))

    def test_strict_raw_token_thinking_and_nothink_parser(self) -> None:
        tok = _DummyTokenizer()
        eos = frozenset({100})
        spec = frozenset({98, 99, 100, 101})

        # Valid thinking=True: 2 think tokens + </think> + " A" + EOS
        ok_th = validate_strict_raw_token_output(
            [6, 6, 99, 4, 1, 100], tokenizer=tok, valid_choices=("A", "B"),
            enable_thinking=True, eos_ids=eos, think_open_id=98, think_close_id=99, special_ids=spec,
        )
        self.assertTrue(ok_th["legal"])
        self.assertEqual(ok_th["parsed"], "A")
        self.assertEqual(ok_th["n_think_tokens"], 2)

        # Invalid: EOS before </think>
        bad1 = validate_strict_raw_token_output(
            [6, 6, 100], tokenizer=tok, valid_choices=("A", "B"),
            enable_thinking=True, eos_ids=eos, think_open_id=98, think_close_id=99, special_ids=spec,
        )
        self.assertFalse(bad1["legal"])
        self.assertEqual(bad1["invalid_reason"], "EOS_BEFORE_THINK_CLOSE")

        # Invalid: >128 thinking tokens without close
        bad2 = validate_strict_raw_token_output(
            [6] * 129 + [99, 1, 100], tokenizer=tok, valid_choices=("A", "B"),
            enable_thinking=True, eos_ids=eos, think_open_id=98, think_close_id=99, special_ids=spec,
        )
        self.assertFalse(bad2["legal"])
        self.assertEqual(bad2["invalid_reason"], "EXCEEDED_MAX_THINK_TOKENS")

        # Invalid: missing EOS after answer
        bad3 = validate_strict_raw_token_output(
            [6, 99, 1], tokenizer=tok, valid_choices=("A", "B"),
            enable_thinking=True, eos_ids=eos, think_open_id=98, think_close_id=99, special_ids=spec,
        )
        self.assertFalse(bad3["legal"])
        self.assertEqual(bad3["invalid_reason"], "MISSING_EOS_AFTER_ANSWER")

        # Invalid: reopened <think>
        bad4 = validate_strict_raw_token_output(
            [6, 98, 99, 1, 100], tokenizer=tok, valid_choices=("A", "B"),
            enable_thinking=True, eos_ids=eos, think_open_id=98, think_close_id=99, special_ids=spec,
        )
        self.assertFalse(bad4["legal"])
        self.assertEqual(bad4["invalid_reason"], "REOPENED_THINK_TAG")

        # Valid nothink: "B" + EOS
        ok_nt = validate_strict_raw_token_output(
            [2, 100], tokenizer=tok, valid_choices=("A", "B"),
            enable_thinking=False, eos_ids=eos, think_open_id=98, think_close_id=99, special_ids=spec,
        )
        self.assertTrue(ok_nt["legal"])
        self.assertEqual(ok_nt["parsed"], "B")

        # Invalid nothink: <think> leaked
        bad_nt = validate_strict_raw_token_output(
            [98, 2, 100], tokenizer=tok, valid_choices=("A", "B"),
            enable_thinking=False, eos_ids=eos, think_open_id=98, think_close_id=99, special_ids=spec,
        )
        self.assertFalse(bad_nt["legal"])
        self.assertEqual(bad_nt["invalid_reason"], "THINK_TOKEN_LEAKED_IN_NOTHINK")

    def test_cpu_precheck_and_mock_bf16_smoke_cli(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p_pre = Path(td) / "pre.json"
            rc = s18_main(["--mode", "cpu_precheck", "--n-blind", "8", "--out", str(p_pre)])
            self.assertEqual(rc, 0)
            pre = json.loads(p_pre.read_text(encoding="utf-8"))
            self.assertTrue(pre["all_cpu_prechecks_passed"])

            p_sm = Path(td) / "smoke.json"
            rc2 = s18_main(["--mode", "bf16_smoke", "--device", "cpu", "--dtype", "float32", "--mock", "--out", str(p_sm)])
            self.assertEqual(rc2, 0)
            sm = json.loads(p_sm.read_text(encoding="utf-8"))
            self.assertTrue(sm["all_smoke_checks_passed"])

            p_as = Path(td) / "a_smoke.json"
            rc3 = s18_main(["--mode", "route_a_smoke", "--n-smoke", "1", "--device", "cpu", "--dtype", "float32", "--mock", "--out", str(p_as)])
            self.assertEqual(rc3, 0)
            a_sm = json.loads(p_as.read_text(encoding="utf-8"))
            self.assertTrue(a_sm["weights_byte_unchanged"])
            self.assertIn("single_row_quadrant_ok", a_sm["micro_diagnostics"]["nothink"])


if __name__ == "__main__":
    unittest.main()
