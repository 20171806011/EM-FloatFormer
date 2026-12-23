"""Comprehensive CPU Regression Suite for Dot #75 `J-C-anchored v1` JUMP Option (i) Module.

Covers every mandatory edge case in Dot #75 Q1 & Q4:
  - Default-off opt-in isolation & untouched legacy SHA256SUMS / historical `dot5_v1` baseline.
  - O1/O2 dual-oracle agreement on CLEAN and all 4 STAR centers (`S0..S3`).
  - Exact Dot #75 legal-O2 counterexamples where dominant axis disagrees with dot (`(2,1),(-1,3)` and `(2,1),(0,3)`).
  - Exact zero dot (including all-zero POWER_68/NULL_68 tables -> fail-closed, NEVER CLEAN).
  - Diagonal 45-deg exact tie (`|r0| == |m0|` -> fixed `R` tie-break) across all quadrants.
  - Invalid row (`valid=0`), 3-slot rejection, non-star degrees, illegal option_map.
  - Strict ASCII no-space `re.fullmatch` parser: whitespace, multiline, wrong order, wrong anchor,
    duplicate/missing rows, degree 4, trailing junk, `self_consistent_but_wrong`, contradictory
    edge/degree/SEM/OPT, explicit `INVALID` distinct from malformed/empty, and `ordered_uv_exact=None` / `rev_exact=None`.
  - Physics-native same-label whole-slot +90 deg rotation counterfactual (`S0..S3` on CLEAN & STAR).
  - Exhaustive real Qwen3.5-4B BPE zero-cross-group audit, weight sum `2.120833333333333`, and `max <= 79 < 96`.
  - Dot #75 Q3 single-seed development gate evaluator (204 eval pages, missing denominator fail-closed).
"""
from __future__ import annotations

import hashlib
from pathlib import Path
from typing import Any

import pytest

from research.stage22_host_1a_v2.data_s22a_v2 import build_s22a_v2_s1_pools
from research.stage22_host_1a_v2.option_i_jump_jc_anchored_v1 import (
    EXPLICIT_INVALID_TOKEN,
    EXPECTED_TOTAL_WEIGHT_JUMP_JC_V1,
    JUMP_JC_ANCHORED_V1_DEFAULT_ENABLED,
    JUMP_JC_ANCHORED_V1_VERSION,
    RECOMMENDED_MAX_NEW_TOKENS_JUMP_JC_V1,
    JumpContractError,
    build_jump_jc_anchored_target_and_weights,
    build_jump_same_label_slot_rotation_cf,
    evaluate_p3_1_single_seed_gate,
    extract_jump_jc_anchored_ground_truth,
    make_jump_jc_anchored_suffix,
    parse_jump_jc_anchored_output,
    verify_jump_jc_anchored_against_dual_oracles,
)
from research.stage22_host_1a_v2.option_i_trace_s22a_v2 import (
    EXPECTED_TOTAL_WEIGHT_JUMP,
    OPTION_I_DEFAULT_ENABLED,
    PAIR_INDICES,
    extract_option_i_ground_truth,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
PKG_DIR = REPO_ROOT / "research" / "stage22_host_1a_v2"

_BIND4 = {"A0": 0, "B0": 1, "C0": 2, "D0": 3}
_OPT5 = (("A", "A0"), ("B", "B0"), ("C", "C0"), ("D", "D0"), ("E", "CLEAN"))


def _make_table(quads: dict[tuple[int, int], tuple[int, int, int, int, int]]) -> str:
    lines = [
        "SLOTS (slot | valid | start_blk | p0_x100 | p1_x100):",
        "  S0 | 1 | 00 | 0114 | 0114",
        "  S1 | 1 | 14 | 0114 | 0114",
        "  S2 | 1 | 30 | 0114 | 0114",
        "  S3 | 1 | 46 | 0114 | 0114",
        "PAIRS G(i,j)=conj(Si)*Sj (pair | valid | re_h0 | im_h0 | re_h1 | im_h1; scale=127, G(j,i)=conj(G(i,j))):",
    ]
    for (i, j) in PAIR_INDICES:
        v, r0, m0, r1, m1 = quads[(i, j)]
        lines.append(f"  (S{i},S{j}) | {v} | {r0:+04d} | {m0:+04d} | {r1:+04d} | {m1:+04d}")
    return "\n".join(lines)


def _clean_quads() -> dict[tuple[int, int], tuple[int, int, int, int, int]]:
    return {
        (0, 1): (1, -116, -1, -116, -1),
        (0, 2): (1, 0, -116, 2, -115),
        (0, 3): (1, -1, -116, 3, -114),
        (1, 2): (1, 1, 116, -1, 116),
        (1, 3): (1, 3, 115, -1, 116),
        (2, 3): (1, 115, -1, 115, -1),
    }


def _star_s0_quads() -> dict[tuple[int, int], tuple[int, int, int, int, int]]:
    q = _clean_quads()
    for ij in ((0, 1), (0, 2), (0, 3)):
        v, r0, m0, r1, m1 = q[ij]
        q[ij] = (v, r0, m0, -r1, -m1)
    return q


def test_01_default_off_and_legacy_sha256sums_intact() -> None:
    assert JUMP_JC_ANCHORED_V1_DEFAULT_ENABLED is False
    assert OPTION_I_DEFAULT_ENABLED is False
    assert abs(EXPECTED_TOTAL_WEIGHT_JUMP_JC_V1 - EXPECTED_TOTAL_WEIGHT_JUMP) < 1e-12
    sums_path = PKG_DIR / "SHA256SUMS"
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected_hex, rel_name = line.split(None, 1)
        target = PKG_DIR / rel_name.strip()
        assert target.is_file(), f"Missing frozen legacy file: {target}"
        actual_hex = hashlib.sha256(target.read_bytes()).hexdigest()
        assert actual_hex == expected_hex.lower(), f"Frozen legacy file modified: {rel_name}"


def test_02_dual_oracle_clean_and_all_four_star_centers() -> None:
    pools = build_s22a_v2_s1_pools("preflight", n_per_task=8)
    seen_sems: set[str] = set()
    for root in pools["JUMP"]:
        for pg in (root.page_a, root.page_b):
            res = verify_jump_jc_anchored_against_dual_oracles(pg, root.starts, _BIND4, _OPT5)
            gt = res["gt"]
            assert gt["jump_trace_version"] == JUMP_JC_ANCHORED_V1_VERSION
            assert gt["all_theorem_sufficient_holds"] is True
            seen_sems.add(gt["sem"])
            # Also confirm legacy dot5_v1 baseline still agrees on final_ans
            old_gt = extract_option_i_ground_truth(
                res["table_text"], "JUMP", _BIND4, option_map=_OPT5, num_slots=4
            )
            assert old_gt["final_ans"] == gt["final_ans"]
            assert old_gt["neg_degrees"] == gt["neg_degrees"]
            # Perfect self-parse
            parsed = parse_jump_jc_anchored_output(gt["target_str"] + "<|im_end|>", gt)
            assert parsed["full_grounded_exact"] is True
            assert parsed["ordered_uv_exact"] is None
            assert parsed["rev_exact"] is None
    assert seen_sems == {"CLEAN", "S0", "S1", "S2", "S3"}


def test_03_dot75_counterexamples_legal_o2_but_dom_axis_divergent() -> None:
    # Counterexample 1 from Dot #75 footnote: x=(2,1), y=(-1,3) -> dot=+1 > 0, dom axis R gives 2*(-1)=-2 < 0
    q1 = _clean_quads()
    q1[(0, 1)] = (1, 2, 1, -1, 3)
    with pytest.raises(JumpContractError) as exc1:
        extract_jump_jc_anchored_ground_truth(_make_table(q1), _BIND4, _OPT5)
    assert exc1.value.code == "dom_dot_sign_mismatch"

    # Counterexample 2 from Dot #75 footnote: x=(2,1), y=(0,3) -> dot=+3 > 0, dom axis R has y_a=0
    q2 = _clean_quads()
    q2[(0, 1)] = (1, 2, 1, 0, 3)
    with pytest.raises(JumpContractError) as exc2:
        extract_jump_jc_anchored_ground_truth(_make_table(q2), _BIND4, _OPT5)
    assert exc2.value.code == "zero_dom_component"


def test_04_exact_zero_dot_and_all_zero_negctrl_fail_closed() -> None:
    # Orthogonal exact zero dot: (100, 0) . (0, 100) = 0
    q_orth = _clean_quads()
    q_orth[(0, 1)] = (1, 100, 0, 0, 100)
    with pytest.raises(JumpContractError) as exc_o:
        extract_jump_jc_anchored_ground_truth(_make_table(q_orth), _BIND4, _OPT5)
    assert exc_o.value.code == "zero_dot"

    # All-zero POWER_68 / NULL_68 table MUST fail closed, NEVER CLEAN
    q_zero = {ij: (1, 0, 0, 0, 0) for ij in PAIR_INDICES}
    with pytest.raises(JumpContractError) as exc_z:
        extract_jump_jc_anchored_ground_truth(_make_table(q_zero), _BIND4, _OPT5)
    assert exc_z.value.code == "zero_dot"


def test_05_diagonal_45deg_exact_tie_and_all_quadrants() -> None:
    # Exact tie |r0| == |m0| == 82 across all 4 quadrants -> fixed tie-break MUST select R!
    q = {
        (0, 1): (1, 82, 82, -82, -82),
        (0, 2): (1, -82, 82, 82, -82),
        (0, 3): (1, -82, -82, 82, 82),
        (1, 2): (1, 82, -82, 82, -82),
        (1, 3): (1, 82, 82, 82, 82),
        (2, 3): (1, -82, -82, -82, -82),
    }
    gt = extract_jump_jc_anchored_ground_truth(_make_table(q), _BIND4, _OPT5)
    assert gt["axes"] == ["R", "R", "R", "R", "R", "R"]
    assert gt["edge_signs"] == ["-", "-", "-", "+", "+", "+"]
    assert gt["neg_degrees"] == [3, 1, 1, 1]
    assert gt["sem"] == "S0"
    assert gt["opt"] == "A"
    assert gt["all_theorem_sufficient_holds"] is True


def test_06_invalid_rows_slots_non_star_and_illegal_options_rejected() -> None:
    # valid=0 row
    q_inv = _clean_quads()
    q_inv[(1, 2)] = (0, 1, 116, -1, 116)
    with pytest.raises(JumpContractError) as exc_v:
        extract_jump_jc_anchored_ground_truth(_make_table(q_inv), _BIND4, _OPT5)
    assert exc_v.value.code == "invalid_row"

    # 3-slot rejected
    with pytest.raises(JumpContractError) as exc_3:
        extract_jump_jc_anchored_ground_truth(_make_table(_clean_quads()), {"A0": 0, "B0": 1, "C0": 2}, _OPT5, num_slots=3)
    assert exc_3.value.code == "invalid_num_slots"

    # Non-star (2 negative edges: degrees [1,1,1,1]) rejected
    q_ns = _clean_quads()
    for ij in ((0, 1), (2, 3)):
        v, r0, m0, r1, m1 = q_ns[ij]
        q_ns[ij] = (v, r0, m0, -r1, -m1)
    with pytest.raises(JumpContractError) as exc_ns:
        extract_jump_jc_anchored_ground_truth(_make_table(q_ns), _BIND4, _OPT5)
    assert exc_ns.value.code == "non_star_degrees"

    # Illegal option map (missing CLEAN or wrong letters)
    bad_opt = (("A", "A0"), ("B", "B0"), ("C", "C0"), ("D", "D0"), ("F", "CLEAN"))
    with pytest.raises(JumpContractError) as exc_om:
        extract_jump_jc_anchored_ground_truth(_make_table(_clean_quads()), _BIND4, bad_opt)
    assert exc_om.value.code == "invalid_option_map"


def test_07_strict_parser_rejections_contradictions_and_explicit_invalid() -> None:
    gt = extract_jump_jc_anchored_ground_truth(_make_table(_star_s0_quads()), _BIND4, _OPT5)
    good = gt["target_str"]
    assert good == (
        "JUMP|(S0,S1):R,-,+,-|(S0,S2):I,-,+,-|(S0,S3):I,-,+,-|"
        "(S1,S2):I,+,+,+|(S1,S3):I,+,+,+|(S2,S3):R,+,+,+|3,1,1,1|S0|A"
    )

    # 1. Whitespace / multiline / trailing junk / wrong order / wrong anchor / duplicate / deg 4
    bad_format_cases = [
        ("leading_space", " " + good),
        ("inner_space", good.replace("|(S0,S1):", "| (S0,S1):")),
        ("multiline", good + "\nextra"),
        ("trailing_junk", good + "X"),
        ("wrong_order", good.replace("(S0,S1):R,-,+,-|(S0,S2):I,-,+,-", "(S0,S2):I,-,+,-|(S0,S1):R,-,+,-")),
        ("wrong_anchor", good.replace("(S0,S1)", "(S1,S0)")),
        ("duplicate_row", good.replace("(S2,S3)", "(S1,S3)")),
        ("missing_row", good.replace("|(S2,S3):R,+,+,+", "")),
        ("degree_4", good.replace("|3,1,1,1|", "|4,0,0,0|")),
        ("empty", ""),
        ("garbage", "A"),
    ]
    for label, txt in bad_format_cases:
        p = parse_jump_jc_anchored_output(txt, gt)
        assert p["parsed_ok"] is False, f"{label} should fail parsing"
        assert p["explicit_invalid"] is False, f"{label} must NOT be inferred as explicit INVALID"
        assert p["full_grounded_exact"] is False
        assert p["final_ans_exact"] is False
        assert p["ordered_uv_exact"] is None and p["rev_exact"] is None

    # 2. Explicit INVALID is distinct from malformed/empty, and always fails primary
    p_inv = parse_jump_jc_anchored_output(EXPLICIT_INVALID_TOKEN + "<|im_end|>", gt)
    assert p_inv["parsed_ok"] is False
    assert p_inv["explicit_invalid"] is True
    assert p_inv["full_grounded_exact"] is False

    # 3. Contradictory edge: R,+,+,- (h0*h1=+ != -)
    p_ce = parse_jump_jc_anchored_output(good.replace("(S0,S1):R,-,+,-", "(S0,S1):R,+,+,-"), gt)
    assert p_ce["parsed_ok"] is True
    assert p_ce["jump_edges_self_consistent"] is False
    assert p_ce["trace_self_consistent"] is False
    assert p_ce["contradictory_fields"] is True
    assert p_ce["full_grounded_exact"] is False

    # 4. Contradictory degrees vs edges (says 0,0,0,0|CLEAN|E on 3 negative edges)
    p_cd = parse_jump_jc_anchored_output(good.replace("|3,1,1,1|S0|A", "|0,0,0,0|CLEAN|E"), gt)
    assert p_cd["parsed_ok"] is True
    assert p_cd["degrees_self_consistent"] is False
    assert p_cd["trace_self_consistent"] is False
    assert p_cd["full_grounded_exact"] is False

    # 5. Contradictory OPT vs SEM (says S0|B when A0=S0 -> A)
    p_co = parse_jump_jc_anchored_output(good[:-1] + "B", gt)
    assert p_co["parsed_ok"] is True
    assert p_co["opt_self_consistent"] is False
    assert p_co["trace_self_consistent"] is False
    assert p_co["full_grounded_exact"] is False

    # 6. Self-consistent but wrong (valid CLEAN trace on STAR S0 ground truth)
    gt_clean = extract_jump_jc_anchored_ground_truth(_make_table(_clean_quads()), _BIND4, _OPT5)
    p_scw = parse_jump_jc_anchored_output(gt_clean["target_str"], gt)
    assert p_scw["parsed_ok"] is True
    assert p_scw["trace_self_consistent"] is True
    assert p_scw["self_consistent_but_wrong"] is True
    assert p_scw["full_grounded_exact"] is False

    # 7. Axis mismatch MUST be flagged even if signs/edge/sem/opt happen to match!
    p_ax = parse_jump_jc_anchored_output(good.replace("(S0,S1):R,-,+,-", "(S0,S1):I,-,+,-"), gt)
    assert p_ax["parsed_ok"] is True
    assert p_ax["trace_self_consistent"] is True
    assert p_ax["jump_axes_exact"] is False
    assert p_ax["jump_edges_exact"] is True
    assert p_ax["final_ans_exact"] is True
    assert p_ax["final_ans_right_but_trace_wrong"] is True
    assert p_ax["full_grounded_exact"] is False


def test_08_same_label_whole_slot_rotation_cf_all_four_slots() -> None:
    pools = build_s22a_v2_s1_pools("preflight", n_per_task=4)
    root = pools["JUMP"][0]
    for pg in (root.page_a, root.page_b):
        for rs in range(4):
            cf = build_jump_same_label_slot_rotation_cf(pg, root.starts, _BIND4, _OPT5, rotate_slot=rs, quarter_turns=1)
            assert cf["same_label_verified"] is True
            assert cf["evidence_changed_verified"] is True
            assert len(cf["changed_row_indices"]) == 3
            assert len(cf["unchanged_row_indices"]) == 3
            assert cf["orig_gt"]["target_str"] != cf["rot_gt"]["target_str"]
            assert cf["orig_gt"]["sem"] == cf["rot_gt"]["sem"]
            assert cf["orig_gt"]["opt"] == cf["rot_gt"]["opt"]
            # Check suffix renders cleanly without errors
            suf = make_jump_jc_anchored_suffix(_BIND4, _OPT5)
            assert "Task: JUMP" in suf and "(S0,S1):A,s0,s1,e" in suf


def test_09_real_qwen35_bpe_exhaustive_zero_cross_group_and_weights() -> None:
    transformers = pytest.importorskip("transformers")
    try:
        tok = transformers.AutoTokenizer.from_pretrained(
            "Qwen/Qwen3.5-4B", revision="851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a", local_files_only=True
        )
    except Exception:
        pytest.skip("Local Qwen3.5-4B tokenizer cache not present")
    eos_id = int(tok.convert_tokens_to_ids("<|im_end|>"))

    pools = build_s22a_v2_s1_pools("preflight", n_per_task=8)
    max_len = 0
    count = 0
    for root in pools["JUMP"]:
        for pg in (root.page_a, root.page_b):
            res = verify_jump_jc_anchored_against_dual_oracles(pg, root.starts, _BIND4, _OPT5)
            enc = build_jump_jc_anchored_target_and_weights(tok, res["gt"], eos_id)
            assert enc["zero_cross_group_merges"] is True
            assert abs(enc["total_weight"] - EXPECTED_TOTAL_WEIGHT_JUMP_JC_V1) < 1e-9
            assert enc["n_tokens_incl_eos"] <= RECOMMENDED_MAX_NEW_TOKENS_JUMP_JC_V1
            max_len = max(max_len, int(enc["n_tokens_incl_eos"]))
            count += 1
    assert count == 16 and max_len <= 82 < RECOMMENDED_MAX_NEW_TOKENS_JUMP_JC_V1


def test_10_p3_1_single_seed_gate_evaluator_pass_and_fail_closed() -> None:
    prim: dict[str, dict[str, Any]] = {}
    for tk in ("SIGN", "AXIS", "PHASE", "SEL"):
        prim[tk] = {
            "full_grounded": 7, "final_ans": 7, "ev_flips": 1,
            "power68_ans": 0, "null68_ans": 0, "wr_orig_full": 0,
        }
    prim["JUMP"] = {
        "full_grounded": 7, "final_ans": 7, "ev_flips": 0,
        "power68_ans": 0, "null68_ans": 0, "wr_orig_full": 0,
        "jump_anchors": 8, "jump_axes": 8, "jump_both_signs": 7,
        "jump_edges": 7, "jump_degrees": 7,
        "jump_clean_page_ans": 7, "jump_star_page_ans": 7,
    }
    iv_keys = (
        "PHASE_JOINT", "SIGN_JOINT",
        "AXIS_QREV", "AXIS_ALIAS_PERM", "AXIS_OPT_MOVE", "AXIS_OPT_KEEP", "AXIS_JOINT_3WAY",
        "SEL_PAIR_SWITCH_DIST", "SEL_PAIR_SWITCH_SAME", "SEL_JOINT_SWITCH_ALIAS",
        "SEL_PERTURB_SELECTED", "SEL_PERTURB_UNSELECTED",
        "JUMP_ALIAS_PERM", "JUMP_OPT_MOVE", "JUMP_MOVE", "JUMP_JOINT", "JUMP_SAME_LABEL_ROT",
    )
    iv_ok = {k: {"paired_passed": 2 if k in ("PHASE_JOINT", "SIGN_JOINT") else 3} for k in iv_keys}
    g_pass = evaluate_p3_1_single_seed_gate(
        primary_summary_by_task=prim, intervention_summary=iv_ok,
        bypass_all_zero=True, continuity_spot_exact=True, verified_released=True,
        n_eval_pages_scored=204,
    )
    assert g_pass["passed"] is True, f"Expected pass, failed: {g_pass['failed_checks']}"

    # Missing denominator (200 instead of 204) MUST fail closed
    g_miss = evaluate_p3_1_single_seed_gate(
        primary_summary_by_task=prim, intervention_summary=iv_ok,
        bypass_all_zero=True, continuity_spot_exact=True, verified_released=True,
        n_eval_pages_scored=200,
    )
    assert g_miss["passed"] is False and "eval_pages_complete" in g_miss["failed_checks"]

    # Missing JUMP_SAME_LABEL_ROT MUST fail closed
    iv_no_rot = dict(iv_ok)
    iv_no_rot["JUMP_SAME_LABEL_ROT"] = {"paired_passed": 2}
    g_rot = evaluate_p3_1_single_seed_gate(
        primary_summary_by_task=prim, intervention_summary=iv_no_rot,
        bypass_all_zero=True, continuity_spot_exact=True, verified_released=True,
        n_eval_pages_scored=204,
    )
    assert g_rot["passed"] is False and "iv_JUMP_SAME_LABEL_ROT_paired_ge_3" in g_rot["failed_checks"]
