"""Comprehensive CPU unit, boundary, BPE, and raw-text re-scoring regression suite for Option (i) (`option_i_trace_s22a_v2.py`).

Covers every Dot #74 Section 1–4 CPU gate requirement:
  1. Strict opt-in default-OFF governance, HOLD flags intact, and bit-for-bit SHA256SUMS preservation
     of all 6 frozen legacy `stage22_host_1a_v2` files (zero regression to single-token/A-S1/Q12/data paths).
  2. Dual-oracle O1 (raw FP64 I/Q) & O2 (integer state) parity across ALL 5 tasks (`SIGN`, `PHASE`,
     `AXIS` 3-slot & 4-slot, `JUMP` CLEAN & all 4 star centers, and `SEL` grammar-routed `SIGN`/`AXIS`).
  3. Fail-closed rejections of ties (`im_sum==0`, `|re|==|im|`, `|I|==|R|`), zero JUMP dot, non-star JUMP,
     invalid rows/slots, negative zero (`-000`, `-00000`), out-of-range coords/dots, malformed syntax,
     multi-line/substring garbage, and contradictory internal fields.
  4. Explicit diagnostic reporting of `self_consistent_but_wrong` and `final_ans_right_but_trace_wrong`.
  5. Unbiased 48-unit full-`S4` (zero family x parity bias) & independent 12-unit `S3` balance audits,
     plus physical `JUMP` (CLEAN <-> star, center move) and `SEL` (selected vs unselected pair) perturbations.
  6. Exact pass AND miss-by-1 boundary tests on Dot #73 P2 gates and Dot #74 proposed 5-task dev gates.
  7. BPE zero-cross-group-merge weight & `JUMP` token-length budget verification (mock + real Qwen3.5 if cached).
  8. End-to-end raw-text re-scoring of archived `P2-r1`, `P2.1-r2`, `P2-Confirm s22101`, and `P2-Confirm s22102`
     ledgers reproducing every archived verdict with zero duplicate/missing pages and exact billing ledger parity.
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import unittest

import numpy as np
import torch

torch.set_num_threads(1)

from research.stage20_rcg_rnd.data_s20 import (
    IsolationAuditError,
    PAIR_INDICES,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    render_s20_struct_table,
)
from research.stage20_rcg_rnd.lora_cache_s20 import load_s20_host_bundle, resolve_primary_eos_id
from research.stage22_host_1a_v2.data_s22a_v2 import audit_s22a_v2_isolation, build_s22a_v2_s1_pools
from research.stage22_host_1a_v2.option_i_trace_s22a_v2 import (
    OPTION_I_DEFAULT_ENABLED,
    OPTION_I_FIVE_TASKS,
    OPTION_I_HOLD_FLAGS,
    OPTION_I_UNLOCKS_DOWNSTREAM_GATES,
    RECOMMENDED_MAX_NEW_TOKENS_BY_TASK,
    OptionIGroundTruthError,
    audit_binding_block_balance,
    build_full_s3_12_binding_block,
    build_full_s4_48_binding_block,
    build_jump_physical_counterfactuals,
    build_option_i_target_and_weights,
    build_sel_physical_perturbations,
    derange_alias_map,
    evaluate_dot73_p2_gates,
    evaluate_dot74_five_task_dev_gate_single_seed,
    extract_option_i_ground_truth,
    make_option_i_suffix,
    measure_five_task_token_and_l4_budget,
    parse_option_i_output,
    permute_option_map,
    rename_option_map_for_alias_perm,
    rescore_p2_receipt_from_raw_text,
    route_sel_visible_task,
    verify_option_i_against_dual_oracles,
)

PKG_DIR = Path(__file__).resolve().parent.parent
EVIDENCE_DIR = PKG_DIR / "evidence_option_i_p2"


class TestOptionIGovernanceAndLegacyPreservation(unittest.TestCase):
    def test_opt_in_default_off_and_hold_flags_intact(self) -> None:
        self.assertFalse(OPTION_I_DEFAULT_ENABLED)
        self.assertFalse(OPTION_I_UNLOCKS_DOWNSTREAM_GATES)
        self.assertEqual(
            OPTION_I_HOLD_FLAGS,
            {"HOLD_Q4": True, "HOLD_Q5": True, "HOLD_E1": True, "HOLD_BLIND": True},
        )
        cfg = json.loads((PKG_DIR / "option_i_p2_candidate_config.json").read_text(encoding="utf-8"))
        self.assertFalse(cfg["default_enabled"])
        self.assertFalse(cfg["unlocks_downstream_gates"])
        self.assertEqual(cfg["hold_flags"], OPTION_I_HOLD_FLAGS)

    def test_frozen_legacy_sha256sums_bit_exact_unchanged(self) -> None:
        """All 6 legacy `stage22_host_1a_v2` files in SHA256SUMS remain bit-for-bit untouched."""
        sums_path = PKG_DIR / "SHA256SUMS"
        self.assertTrue(sums_path.is_file())
        lines = [ln.strip() for ln in sums_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
        self.assertEqual(len(lines), 6)
        for ln in lines:
            expected_hex, rel_file = ln.split(None, 1)
            target = PKG_DIR / rel_file.strip()
            actual_hex = hashlib.sha256(target.read_bytes()).hexdigest()
            self.assertEqual(actual_hex, expected_hex, f"Legacy file modified unexpectedly: {rel_file}")


class TestOptionIFiveTaskOraclesAndParser(unittest.TestCase):
    def test_dual_oracle_o1_o2_parity_all_five_tasks_including_3slot_and_4slot(self) -> None:
        pools = build_s22a_v2_s1_pools("smoke", n_per_task=8, verify_oracles=True)
        seen_axis_slots: set[int] = set()
        seen_axis_sems: set[str] = set()
        seen_jump_sems: set[str] = set()
        seen_sel_routes: set[str] = set()

        for task in OPTION_I_FIVE_TASKS:
            for pr in pools[task]:
                for pg, q in ((pr.page_a, pr.query_a), (pr.page_b, pr.query_b)):
                    alias_map = dict(q.alias_to_slot)
                    om = tuple((str(k), str(v)) for k, v in q.option_map) if q.option_map else None
                    if task == "SEL":
                        routed = route_sel_visible_task(q.expr)
                        seen_sel_routes.add(routed)
                        u_al, v_al = str(q.expr).strip().split()[-1].split(">")
                        suf = make_option_i_suffix(routed, alias_map, u_alias=u_al, v_alias=v_al, option_map=om)
                        self.assertNotIn("sel_subtask", suf)
                        res = verify_option_i_against_dual_oracles(
                            pg, pr.starts, task=routed, alias_to_slot=alias_map,
                            u_alias=u_al, v_alias=v_al, option_map=om,
                        )
                        parsed = parse_option_i_output(res["gt"]["target_str"], routed, res["gt"])
                    elif task == "JUMP":
                        suf = make_option_i_suffix("JUMP", alias_map, option_map=om)
                        self.assertIn("Task: JUMP", suf)
                        res = verify_option_i_against_dual_oracles(
                            pg, pr.starts, task="JUMP", alias_to_slot=alias_map, option_map=om,
                        )
                        seen_jump_sems.add(res["gt"]["sem"])
                        parsed = parse_option_i_output(res["gt"]["target_str"], "JUMP", res["gt"])
                    else:
                        u_al, v_al = str(q.expr).strip().split()[-1].split(">")
                        suf = make_option_i_suffix(task, alias_map, u_alias=u_al, v_alias=v_al, option_map=om)
                        res = verify_option_i_against_dual_oracles(
                            pg, pr.starts, task=task, alias_to_slot=alias_map,
                            u_alias=u_al, v_alias=v_al, option_map=om,
                        )
                        if task == "AXIS":
                            seen_axis_slots.add(len(pr.starts))
                            seen_axis_sems.add(res["gt"]["sem"])
                        parsed = parse_option_i_output(res["gt"]["target_str"], task, res["gt"])

                    self.assertTrue(res["dual_oracle_exact"])
                    self.assertEqual(res["gt"]["final_ans"], str(q.truth_output))
                    self.assertTrue(parsed["full_grounded_exact"])
                    self.assertTrue(parsed["trace_self_consistent"])
                    self.assertFalse(parsed["contradictory_fields"])
                    self.assertFalse(parsed["self_consistent_but_wrong"])
                    self.assertFalse(parsed["final_ans_right_but_trace_wrong"])

        self.assertEqual(seen_axis_slots, {3, 4})
        self.assertEqual(seen_axis_sems, {"POS", "NEG", "NON_ORTHO"})
        self.assertEqual(seen_jump_sems, {"CLEAN", "S0", "S1", "S2", "S3"})
        self.assertEqual(seen_sel_routes, {"SIGN", "AXIS"})

    def test_fail_closed_ties_zero_dots_non_star_invalid_rows(self) -> None:
        b4 = {"Cedar": 0, "Fern": 1, "Moss": 2, "Reed": 3}
        om_sign = (("A", "POS"), ("B", "NEG"))
        om_axis = (("A", "POS"), ("B", "NEG"), ("C", "NON_ORTHO"))
        om_jump = (("A", "CLEAN"), ("B", "Cedar"), ("C", "Fern"), ("D", "Moss"), ("E", "Reed"))

        # SIGN exact zero Im sum
        tbl_sign_zero = "(S0,S1) | 1 | +000 | +050 | +000 | -050"
        with self.assertRaises(OptionIGroundTruthError):
            extract_option_i_ground_truth(tbl_sign_zero, "SIGN", b4, u_alias="Cedar", v_alias="Fern", option_map=om_sign)

        # PHASE exact tie |re| == |im|
        tbl_ph_tie = "(S0,S1) | 1 | +050 | -050 | +000 | +000"
        with self.assertRaises(OptionIGroundTruthError):
            extract_option_i_ground_truth(tbl_ph_tie, "PHASE", b4, u_alias="Cedar", v_alias="Fern")

        # AXIS exact tie |I| == |R| MUST NOT silently map to NON_ORTHO!
        tbl_ax_tie = "(S0,S1) | 1 | +060 | +060 | +040 | +040"
        with self.assertRaises(OptionIGroundTruthError):
            extract_option_i_ground_truth(tbl_ax_tie, "AXIS", b4, u_alias="Cedar", v_alias="Fern", option_map=om_axis)

        # AXIS invalid row valid=0 MUST NOT silently map to NON_ORTHO!
        tbl_ax_inv = "(S0,S1) | 0 | +100 | +000 | +100 | +000"
        with self.assertRaises(OptionIGroundTruthError):
            extract_option_i_ground_truth(tbl_ax_inv, "AXIS", b4, u_alias="Cedar", v_alias="Fern", option_map=om_axis)

        # JUMP exact zero dot MUST NOT silently map to CLEAN!
        tbl_jump_zero = "\n".join([
            "(S0,S1) | 1 | +100 | +000 | +000 | +100",  # dot = 0!
            "(S0,S2) | 1 | +100 | +000 | +100 | +000",
            "(S0,S3) | 1 | +100 | +000 | +100 | +000",
            "(S1,S2) | 1 | +100 | +000 | +100 | +000",
            "(S1,S3) | 1 | +100 | +000 | +100 | +000",
            "(S2,S3) | 1 | +100 | +000 | +100 | +000",
        ])
        with self.assertRaises(OptionIGroundTruthError):
            extract_option_i_ground_truth(tbl_jump_zero, "JUMP", b4, option_map=om_jump)

        # JUMP non-star negative edge degrees [1,1,0,0] MUST NOT silently map to CLEAN!
        tbl_jump_nonstar = "\n".join([
            "(S0,S1) | 1 | +100 | +000 | -100 | +000",  # single neg edge -> deg=[1,1,0,0]
            "(S0,S2) | 1 | +100 | +000 | +100 | +000",
            "(S0,S3) | 1 | +100 | +000 | +100 | +000",
            "(S1,S2) | 1 | +100 | +000 | +100 | +000",
            "(S1,S3) | 1 | +100 | +000 | +100 | +000",
            "(S2,S3) | 1 | +100 | +000 | +100 | +000",
        ])
        with self.assertRaises(OptionIGroundTruthError):
            extract_option_i_ground_truth(tbl_jump_nonstar, "JUMP", b4, option_map=om_jump)

        # SEL invalid grammar rejected
        with self.assertRaises(ValueError):
            route_sel_visible_task("JUMP")

    def test_strict_parser_negative_cases_and_diagnostic_flags(self) -> None:
        gt_sg = {
            "task": "SIGN", "num_slots": 4, "u_slot": 2, "v_slot": 1, "rev_tag": "R1", "row_key": [1, 2],
            "raw_fields_int": [115, 115], "raw_fields_str": ["+115", "+115"],
            "sem": "NEG", "opt": "B", "option_map": (("A", "POS"), ("B", "NEG")),
            "target_str": "S2>S1|R1|(S1,S2)|+115|+115|NEG|B",
        }
        # Valid with deployed EOS stripped
        self.assertTrue(parse_option_i_output("S2>S1|R1|(S1,S2)|+115|+115|NEG|B<|im_end|>", "SIGN", gt_sg)["full_grounded_exact"])
        # Negative zero rejected
        self.assertTrue(parse_option_i_output("S2>S1|R1|(S1,S2)|-000|+115|NEG|B", "SIGN", gt_sg)["malformed_or_abstain"])
        # Out-of-bounds coord > 127 rejected
        self.assertTrue(parse_option_i_output("S2>S1|R1|(S1,S2)|+128|+115|NEG|B", "SIGN", gt_sg)["malformed_or_abstain"])
        # Substring rescue forbidden
        self.assertTrue(parse_option_i_output("Answer: S2>S1|R1|(S1,S2)|+115|+115|NEG|B", "SIGN", gt_sg)["malformed_or_abstain"])
        # Multi-line garbage rejected
        self.assertTrue(parse_option_i_output("S2>S1|R1|(S1,S2)|+115|+115|NEG|B\nExtra line", "SIGN", gt_sg)["malformed_or_abstain"])
        # Wrong width / missing sign rejected
        self.assertTrue(parse_option_i_output("S2>S1|R1|(S1,S2)|115|+115|NEG|B", "SIGN", gt_sg)["malformed_or_abstain"])
        # Contradictory fields: R0 with S2>S1
        c_res = parse_option_i_output("S2>S1|R0|(S1,S2)|+115|+115|NEG|B", "SIGN", gt_sg)
        self.assertTrue(c_res["contradictory_fields"])
        self.assertFalse(c_res["full_grounded_exact"])
        # Self-consistent but wrong (valid trace for S1>S2 with POS|A instead of S2>S1 with NEG|B!)
        scw = parse_option_i_output("S1>S2|R0|(S1,S2)|+115|+115|POS|A", "SIGN", gt_sg)
        self.assertTrue(scw["self_consistent_but_wrong"])
        self.assertFalse(scw["full_grounded_exact"])
        # Final answer right (`B`) but trace raw field wrong (`+116` instead of `+115`)
        artw = parse_option_i_output("S2>S1|R1|(S1,S2)|+115|+116|NEG|B", "SIGN", gt_sg)
        self.assertTrue(artw["final_ans_right_but_trace_wrong"])
        self.assertTrue(artw["self_consistent_but_wrong"])
        self.assertFalse(artw["full_grounded_exact"])

        # 3-slot AXIS rejects S3
        gt_ax3 = {
            "task": "AXIS", "num_slots": 3, "u_slot": 0, "v_slot": 2, "rev_tag": "R0", "row_key": [0, 2],
            "raw_fields_int": [2, 115, 3, 114], "raw_fields_str": ["+002", "+115", "+003", "+114"],
            "sem": "POS", "opt": "A", "option_map": (("A", "POS"), ("B", "NEG"), ("C", "NON_ORTHO")),
        }
        self.assertTrue(parse_option_i_output("S0>S3|R0|(S0,S3)|+002|+115|+003|+114|POS|A", "AXIS", gt_ax3)["malformed_or_abstain"])

        # JUMP parser rejects negative zero, >32258, and inconsistent degree vector
        b4 = {"Cedar": 0, "Fern": 1, "Moss": 2, "Reed": 3}
        om_j = (("A", "CLEAN"), ("B", "Cedar"), ("C", "Fern"), ("D", "Moss"), ("E", "Reed"))
        gt_j = {
            "task": "JUMP", "num_slots": 4, "alias_to_slot": b4, "option_map": om_j,
            "dots_int": [-10000, -10000, -10000, 10000, 10000, 10000],
            "dots_str": ["-10000", "-10000", "-10000", "+10000", "+10000", "+10000"],
            "neg_degrees": [3, 1, 1, 1], "sem": "S0", "opt": "B",
        }
        self.assertTrue(parse_option_i_output("JUMP|-10000,-10000,-10000,+10000,+10000,+10000|3,1,1,1|S0|B", "JUMP", gt_j)["full_grounded_exact"])
        self.assertTrue(parse_option_i_output("JUMP|-00000,-10000,-10000,+10000,+10000,+10000|3,1,1,1|S0|B", "JUMP", gt_j)["malformed_or_abstain"])
        self.assertTrue(parse_option_i_output("JUMP|-32259,-10000,-10000,+10000,+10000,+10000|3,1,1,1|S0|B", "JUMP", gt_j)["malformed_or_abstain"])
        j_contra = parse_option_i_output("JUMP|-10000,-10000,-10000,+10000,+10000,+10000|0,0,0,0|CLEAN|A", "JUMP", gt_j)
        self.assertTrue(j_contra["contradictory_fields"])
        self.assertFalse(j_contra["full_grounded_exact"])


class TestOptionIBalancePerturbationsAndGates(unittest.TestCase):
    def test_48_unit_full_s4_and_12_unit_s3_binding_blocks_unbiased(self) -> None:
        s4_audit = audit_binding_block_balance(build_full_s4_48_binding_block(), num_slots=4)
        self.assertTrue(s4_audit["family_parity_exact_balanced"])
        self.assertTrue(s4_audit["alias_slot_exact_uniform"])
        self.assertEqual(s4_audit["family_parity_counts"], {"fam0_even": 12, "fam0_odd": 12, "fam1_even": 12, "fam1_odd": 12})

        s3_audit = audit_binding_block_balance(build_full_s3_12_binding_block(), num_slots=3)
        self.assertTrue(s3_audit["family_parity_exact_balanced"])
        self.assertTrue(s3_audit["alias_slot_exact_uniform"])
        self.assertEqual(s3_audit["family_parity_counts"], {"fam0_even": 3, "fam0_odd": 3, "fam1_even": 3, "fam1_odd": 3})

    def test_counterfactual_option_alias_jump_and_sel_perturbations(self) -> None:
        b4 = {"Cedar": 0, "Fern": 1, "Moss": 2, "Reed": 3}
        b4_d = derange_alias_map(b4)
        self.assertTrue(all(b4_d[k] != b4[k] for k in b4))

        om_j = (("A", "CLEAN"), ("B", "Cedar"), ("C", "Fern"), ("D", "Moss"), ("E", "Reed"))
        om_j_ren = rename_option_map_for_alias_perm(om_j, b4, b4_d)
        self.assertEqual(dict(om_j_ren)["A"], "CLEAN")
        # Physical slot 0 had Cedar, under derangement slot 0 now has Reed -> B must map to Reed!
        self.assertEqual(dict(om_j_ren)["B"], "Reed")

        om_ax = (("A", "POS"), ("B", "NEG"), ("C", "NON_ORTHO"))
        om_ax_moved = permute_option_map(om_ax, mode="cyclic_shift")
        self.assertNotEqual(dict(om_ax_moved)["A"], "POS")
        om_ax_kept = permute_option_map(om_ax, mode="swap_non_target", target_semantic_val="POS")
        self.assertEqual(dict(om_ax_kept)["A"], "POS")
        self.assertNotEqual(om_ax_kept, om_ax)

        # Physical JUMP CLEAN <-> star & center move + SEL selected vs unselected perturbations
        pools = build_s22a_v2_s1_pools("smoke", n_per_task=4, verify_oracles=True)
        j_pr = pools["JUMP"][0]
        # Identify clean page via O2
        st_a, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(j_pr.page_a, mode="full"))
        om_j0 = tuple((str(k), str(v)) for k, v in j_pr.query_a.option_map)
        gt_ja = extract_option_i_ground_truth(render_s20_struct_table(st_a), "JUMP", dict(j_pr.query_a.alias_to_slot), option_map=om_j0)
        pg_clean = j_pr.page_a if gt_ja["sem"] == "CLEAN" else j_pr.page_b
        j_cfs = build_jump_physical_counterfactuals(pg_clean, j_pr.starts, orig_center=0, new_center=2)
        for tag, exp_sem in (("CLEAN", "CLEAN"), ("JUMP_ORIG", "S0"), ("JUMP_MOVED", "S2")):
            res = verify_option_i_against_dual_oracles(
                j_cfs[tag], j_pr.starts, task="JUMP", alias_to_slot=dict(j_pr.query_a.alias_to_slot), option_map=om_j0
            )
            self.assertEqual(res["gt"]["sem"], exp_sem)

        # SEL: rotating selected pair flips prediction; rotating unselected pair keeps trace & answer invariant!
        sel_pr = next(r for r in pools["SEL"] if r.query_a.task_type == "SIGN")
        qu, qv = int(sel_pr.query_a.expr_spec["u"]), int(sel_pr.query_a.expr_spec["v"])
        sel_pair = (qu, qv)
        unsel_pair = tuple(s for s in range(4) if s not in (qu, qv))
        assert len(unsel_pair) == 2
        s_cfs = build_sel_physical_perturbations(sel_pr.page_a, sel_pr.starts, selected_pair=sel_pair, unselected_pair=(unsel_pair[0], unsel_pair[1]))
        u_al, v_al = str(sel_pr.query_a.expr).strip().split()[-1].split(">")
        om_s = tuple((str(k), str(v)) for k, v in sel_pr.query_a.option_map)
        r_orig = verify_option_i_against_dual_oracles(s_cfs["ORIG"], sel_pr.starts, task="SIGN", alias_to_slot=dict(sel_pr.query_a.alias_to_slot), u_alias=u_al, v_alias=v_al, option_map=om_s)
        r_psel = verify_option_i_against_dual_oracles(s_cfs["PERTURB_SELECTED"], sel_pr.starts, task="SIGN", alias_to_slot=dict(sel_pr.query_a.alias_to_slot), u_alias=u_al, v_alias=v_al, option_map=om_s)
        r_puns = verify_option_i_against_dual_oracles(s_cfs["PERTURB_UNSELECTED"], sel_pr.starts, task="SIGN", alias_to_slot=dict(sel_pr.query_a.alias_to_slot), u_alias=u_al, v_alias=v_al, option_map=om_s)
        self.assertNotEqual(r_orig["gt"]["sem"], r_psel["gt"]["sem"])
        self.assertEqual(r_orig["gt"]["target_str"], r_puns["gt"]["target_str"])

    def test_threshold_boundaries_pass_and_miss_by_one_dot73_and_dot74(self) -> None:
        # Dot #73 P2 boundary
        ev_pass = {
            "bypass_zero": {"passed": True},
            "eval_pages_scored": 100,
            "primary": {
                t: {
                    "strict_pair_full_grounded_count": 6,
                    "both_pages_ordered_uv_exact_count": 7,
                    "both_pages_rev_exact_count": 7,
                    "both_pages_raw_fields_int_count": 7,
                    "evidence_swap_rev_flip_roots": 1,
                }
                for t in ("SIGN", "PHASE")
            },
            "counterfactuals": {
                "qrev": {"SIGN": {"passed_count": 4}, "PHASE": {"passed_count": 4}},
                "alias_perm": {"SIGN": {"passed_count": 4}, "PHASE": {"passed_count": 4}},
                "opt_swap": {"SIGN": {"passed_count": 4}},
            },
            "power_68": {t: {"strict_pair_final_ans_count": 0} for t in ("SIGN", "PHASE")},
            "null_68": {t: {"strict_pair_final_ans_count": 0} for t in ("SIGN", "PHASE")},
            "negctrl_wrong_root": {t: {"orig_truth_strict_pair_full_grounded_count": 0} for t in ("SIGN", "PHASE")},
        }
        g_ok = evaluate_dot73_p2_gates(ev_pass)
        self.assertTrue(g_ok["dot73_gate1_passed"] and g_ok["dot73_gate2_passed"])

        # Miss by 1 on each boundary fails closed!
        for mutate in (
            lambda d: d["primary"]["SIGN"].__setitem__("both_pages_ordered_uv_exact_count", 6),
            lambda d: d["primary"]["PHASE"].__setitem__("evidence_swap_rev_flip_roots", 2),
            lambda d: d["counterfactuals"]["opt_swap"]["SIGN"].__setitem__("passed_count", 3),
            lambda d: d["primary"]["PHASE"].__setitem__("strict_pair_full_grounded_count", 5),
            lambda d: d["bypass_zero"].__setitem__("passed", False),
            lambda d: d["power_68"]["SIGN"].__setitem__("strict_pair_final_ans_count", 1),
            lambda d: d.__setitem__("eval_pages_scored", 99),
        ):
            d_bad = copy.deepcopy(ev_pass)
            mutate(d_bad)
            self.assertFalse(evaluate_dot73_p2_gates(d_bad)["dot73_gate2_passed"])

        # Dot #74 proposed 5-task dev gate boundary
        rep_pass = {
            "tasks": {
                t: {
                    "n_roots": 16,
                    "key_field_counts": {"k1": 14, "k2": 14},
                    "full_grounded_count": 12,
                    "ev_swap_flips": 2,
                    "interventions": {"iv1": {"n_roots": 8, "paired_passed": 7, "single_page_passed": 7}},
                }
                for t in OPTION_I_FIVE_TASKS
            },
            "coverage": {
                "axis_3slot_and_4slot": True, "axis_all_3_sems": True,
                "jump_clean_and_4_centers": True, "sel_both_subtypes_and_perturbs": True,
            },
            "controls": {
                "bypass_zero": True, "power68_orig_hits": 0, "null68_orig_hits": 0,
                "negctrl_wr_orig_hits": 0, "missing_pages": 0, "duplicate_pages": 0,
                "legacy_gates_unmodified": True,
            },
        }
        self.assertTrue(evaluate_dot74_five_task_dev_gate_single_seed(rep_pass)["passed"])
        for mutate in (
            lambda d: d["tasks"]["JUMP"].__setitem__("n_roots", 15),
            lambda d: d["tasks"]["AXIS"]["key_field_counts"].__setitem__("k1", 13),
            lambda d: d["tasks"]["SIGN"].__setitem__("full_grounded_count", 11),
            lambda d: d["tasks"]["PHASE"].__setitem__("ev_swap_flips", 3),
            lambda d: d["tasks"]["SEL"]["interventions"]["iv1"].__setitem__("paired_passed", 6),
            lambda d: d["coverage"].__setitem__("jump_clean_and_4_centers", False),
            lambda d: d["controls"].__setitem__("duplicate_pages", 1),
            lambda d: d["controls"].__setitem__("negctrl_wr_orig_hits", 1),
        ):
            d_bad = copy.deepcopy(rep_pass)
            mutate(d_bad)
            self.assertFalse(evaluate_dot74_five_task_dev_gate_single_seed(d_bad)["passed"])

    def test_bpe_weights_and_five_task_token_budget_mock_and_real_qwen(self) -> None:
        bundle = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
        eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
        mock_audit = measure_five_task_token_and_l4_budget(bundle.tokenizer, eos_id)
        self.assertTrue(mock_audit["zero_cross_group_merges_all_five_tasks"])

        # Also run real Qwen3.5-4B tokenizer if cached locally (CI-safe fallback if absent)
        snaps = list((Path.home() / ".cache" / "huggingface" / "hub").glob("models--Qwen--Qwen3.5-4B/snapshots/*"))
        tok_dirs = [p for p in snaps if (p / "tokenizer.json").is_file() or (p / "vocab.json").is_file()]
        if tok_dirs:
            from transformers import AutoTokenizer
            tok = AutoTokenizer.from_pretrained(str(tok_dirs[0]), local_files_only=True)
            real_audit = measure_five_task_token_and_l4_budget(tok, int(tok.eos_token_id))
            self.assertTrue(real_audit["zero_cross_group_merges_all_five_tasks"])
            self.assertEqual(real_audit["probes"]["JUMP_STAR"]["n_tokens_incl_eos"], 53)
            self.assertEqual(real_audit["probes"]["JUMP_CLEAN"]["n_tokens_incl_eos"], 53)
            # Explicit negative-D01 regression test (`JUMP|-13572,...` merges `|-` cleanly inside `dots`!)
            gt_neg_d01 = {
                "task": "JUMP",
                "dots_str": ["-13572", "-13455", "-13225", "+13344", "+13573", "+13456"],
                "neg_degrees": [3, 1, 1, 1], "sem": "S0", "opt": "B",
                "target_str": "JUMP|-13572,-13455,-13225,+13344,+13573,+13456|3,1,1,1|S0|B",
            }
            enc_neg = build_option_i_target_and_weights(tok, gt_neg_d01, int(tok.eos_token_id))
            self.assertEqual(enc_neg["n_tokens_incl_eos"], 52)
            self.assertGreater(RECOMMENDED_MAX_NEW_TOKENS_BY_TASK["JUMP"], real_audit["probes"]["JUMP_STAR"]["n_tokens_incl_eos"])
            self.assertGreater(RECOMMENDED_MAX_NEW_TOKENS_BY_TASK["AXIS"], real_audit["probes"]["AXIS_NON_ORTHO"]["n_tokens_incl_eos"])

    def test_split_overlap_detection_fail_closed(self) -> None:
        p = build_s22a_v2_s1_pools("smoke", n_per_task=4, verify_oracles=False)
        with self.assertRaises(IsolationAuditError):
            audit_s22a_v2_isolation({"split_a": p["SIGN"], "split_b": p["SIGN"]})

    def test_independent_raw_text_rescoring_of_archived_p2_and_confirm_ledgers(self) -> None:
        manifest = json.loads((EVIDENCE_DIR / "option_i_p2_evidence_manifest.json").read_text(encoding="utf-8"))
        self.assertTrue(manifest["billing_and_release_ledger"]["all_sessions_verified_released_active_zero"])
        self.assertAlmostEqual(manifest["billing_and_release_ledger"]["total_observed_cu_delta"], 4.80, places=6)

        for fname, meta in manifest["raw_ledgers"].items():
            fpath = PKG_DIR / meta["relpath"]
            self.assertEqual(hashlib.sha256(fpath.read_bytes()).hexdigest(), meta["sha256"])
            raw_ledger = json.loads(fpath.read_text(encoding="utf-8"))
            rs = rescore_p2_receipt_from_raw_text(raw_ledger)
            self.assertEqual(rs["duplicate_pages"], 0)
            self.assertTrue(rs["matches_archived_verdict_exact"], f"Re-score verdict mismatch on {fname}")

        # Verify exact P2.1 52/52 & P2-Confirm s22101/s22102 counts from independent raw-text re-score!
        p21_rs = rescore_p2_receipt_from_raw_text(json.loads((EVIDENCE_DIR / "p2_1_r2_raw_ledger.json").read_text(encoding="utf-8")))
        self.assertEqual(p21_rs["unique_primary_and_cf_pages_rescored"], 52)
        self.assertTrue(p21_rs["recomputed"]["gates"]["dot73_gate1_passed"])
        self.assertTrue(p21_rs["recomputed"]["gates"]["dot73_gate2_passed"])

        s1_rs = rescore_p2_receipt_from_raw_text(json.loads((EVIDENCE_DIR / "p2_confirm_s22101_raw_ledger.json").read_text(encoding="utf-8")))
        self.assertEqual(s1_rs["recomputed"]["primary"]["PHASE"]["strict_pair_full_grounded_count"], 16)
        self.assertEqual(s1_rs["recomputed"]["primary"]["SIGN"]["strict_pair_full_grounded_count"], 15)
        self.assertEqual(s1_rs["recomputed"]["counterfactuals"]["joint_cf"]["SIGN"]["passed_count"], 15)
        self.assertEqual(s1_rs["recomputed"]["counterfactuals"]["joint_cf"]["SIGN"]["single_page_passed_count"], 16)

        s2_rs = rescore_p2_receipt_from_raw_text(json.loads((EVIDENCE_DIR / "p2_confirm_s22102_raw_ledger.json").read_text(encoding="utf-8")))
        self.assertEqual(s2_rs["recomputed"]["primary"]["PHASE"]["strict_pair_full_grounded_count"], 16)
        self.assertEqual(s2_rs["recomputed"]["primary"]["SIGN"]["strict_pair_full_grounded_count"], 14)
        self.assertEqual(s2_rs["recomputed"]["counterfactuals"]["joint_cf"]["PHASE"]["passed_count"], 16)
        self.assertEqual(s2_rs["recomputed"]["counterfactuals"]["joint_cf"]["SIGN"]["single_page_passed_count"], 16)


if __name__ == "__main__":
    unittest.main()
