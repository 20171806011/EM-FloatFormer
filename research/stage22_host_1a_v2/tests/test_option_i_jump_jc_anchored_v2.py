"""Comprehensive CPU Regression Suite for Dot #76 `J-C-anchored v2` JUMP Option (i) Module.

Covers every mandatory edge case in Dot #76 Q1 & Q4:
  - Opt-in default-off isolation & untouched legacy SHA256SUMS + v1 / dot5_v1 baselines.
  - O1/O2 dual-oracle agreement on CLEAN and all 4 STAR centers (`S0..S3`).
  - Dot #75/#76 legal-O2 counterexamples (`(2,1),(-1,3)` and `(2,1),(0,3)`), zero dot, all-zero negctrl.
  - Diagonal 45-deg exact tie (`|r0| == |m0|` -> fixed `R`), invalid row, 3-slot, non-star, illegal option_map.
  - Strict parser rejections: whitespace, multiline, wrong order/anchor, duplicate/missing rows, illegal E
    (short/long/non-binary), E vs rows contradiction, degrees vs E contradiction, degree 4, P/M vs edge bit
    contradiction, self-consistent-but-wrong, explicit INVALID distinct from malformed/empty, UV/REV = None.
  - Same-label +90 deg whole-slot rotation counterfactual (`S0..S3` on CLEAN & STAR).
  - Exhaustive real Qwen3.5-4B BPE check across ALL 8 row combinations x 6 anchors x 5 valid E vectors x 5 options:
    11 tokens/row, 9 tokens/E, 9 tokens/degs, zero cross-group merges, exact total weight `2.120833333333333`,
    and `max <= 90 < max_new_tokens=104`.
  - Dot #76 Q4 single-seed screening gate evaluator (204 eval pages + `JUMP_e_vector >= 7/8`).
"""
from __future__ import annotations

import hashlib
from pathlib import Path
from typing import Any

import pytest

from research.stage22_host_1a_v2.data_s22a_v2 import build_s22a_v2_s1_pools
from research.stage22_host_1a_v2.option_i_jump_jc_anchored_v1 import (
    EXPLICIT_INVALID_TOKEN,
    JUMP_JC_ANCHORED_V1_DEFAULT_ENABLED,
    JumpContractError,
)
from research.stage22_host_1a_v2.option_i_jump_jc_anchored_v2 import (
    EXPECTED_TOTAL_WEIGHT_JUMP_JC_V2,
    JUMP_JC_ANCHORED_V2_DEFAULT_ENABLED,
    JUMP_JC_ANCHORED_V2_VERSION,
    RECOMMENDED_MAX_NEW_TOKENS_JUMP_JC_V2,
    build_jump_jc_anchored_v2_target_and_weights,
    build_jump_v2_same_label_slot_rotation_cf,
    evaluate_p3_2_single_seed_gate,
    extract_jump_jc_anchored_v2_ground_truth,
    make_jump_jc_anchored_v2_suffix,
    parse_jump_jc_anchored_v2_output,
    verify_jump_jc_anchored_v2_against_dual_oracles,
)
from research.stage22_host_1a_v2.option_i_trace_s22a_v2 import (
    EXPECTED_TOTAL_WEIGHT_JUMP,
    OPTION_I_DEFAULT_ENABLED,
    PAIR_INDICES,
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
    assert JUMP_JC_ANCHORED_V2_DEFAULT_ENABLED is False
    assert JUMP_JC_ANCHORED_V1_DEFAULT_ENABLED is False
    assert OPTION_I_DEFAULT_ENABLED is False
    assert abs(EXPECTED_TOTAL_WEIGHT_JUMP_JC_V2 - EXPECTED_TOTAL_WEIGHT_JUMP) < 1e-12
    for line in (PKG_DIR / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        expected_hex, rel_name = line.split(None, 1)
        actual_hex = hashlib.sha256((PKG_DIR / rel_name.strip()).read_bytes()).hexdigest()
        assert actual_hex == expected_hex.lower()


def test_02_dual_oracle_clean_and_all_four_star_centers() -> None:
    pools = build_s22a_v2_s1_pools("preflight", n_per_task=8)
    seen_sems: set[str] = set()
    for root in pools["JUMP"]:
        for pg in (root.page_a, root.page_b):
            res = verify_jump_jc_anchored_v2_against_dual_oracles(pg, root.starts, _BIND4, _OPT5)
            gt = res["gt"]
            assert gt["jump_trace_version"] == JUMP_JC_ANCHORED_V2_VERSION
            assert gt["all_theorem_sufficient_holds"] is True
            seen_sems.add(gt["sem"])
            p = parse_jump_jc_anchored_v2_output(gt["target_str"] + "<|im_end|>", gt)
            assert p["full_grounded_exact"] is True
            assert p["jump_e_exact"] is True
            assert p["jump_e_matches_rows"] is True
            assert p["ordered_uv_exact"] is None and p["rev_exact"] is None
    assert seen_sems == {"CLEAN", "S0", "S1", "S2", "S3"}


def test_03_counterexamples_zero_dot_and_diagonal_tie() -> None:
    q1 = _clean_quads()
    q1[(0, 1)] = (1, 2, 1, -1, 3)
    with pytest.raises(JumpContractError) as exc1:
        extract_jump_jc_anchored_v2_ground_truth(_make_table(q1), _BIND4, _OPT5)
    assert exc1.value.code == "dom_dot_sign_mismatch"

    q2 = _clean_quads()
    q2[(0, 1)] = (1, 2, 1, 0, 3)
    with pytest.raises(JumpContractError) as exc2:
        extract_jump_jc_anchored_v2_ground_truth(_make_table(q2), _BIND4, _OPT5)
    assert exc2.value.code == "zero_dom_component"

    q_zero = {ij: (1, 0, 0, 0, 0) for ij in PAIR_INDICES}
    with pytest.raises(JumpContractError) as exc_z:
        extract_jump_jc_anchored_v2_ground_truth(_make_table(q_zero), _BIND4, _OPT5)
    assert exc_z.value.code == "zero_dot"

    # Diagonal 45-deg tie -> fixed R
    q_diag = {
        (0, 1): (1, 82, 82, -82, -82),
        (0, 2): (1, -82, 82, 82, -82),
        (0, 3): (1, -82, -82, 82, 82),
        (1, 2): (1, 82, -82, 82, -82),
        (1, 3): (1, 82, 82, 82, 82),
        (2, 3): (1, -82, -82, -82, -82),
    }
    gt = extract_jump_jc_anchored_v2_ground_truth(_make_table(q_diag), _BIND4, _OPT5)
    assert gt["axes"] == ["R"] * 6 and gt["e_vector"] == "111000" and gt["sem"] == "S0"


def test_04_strict_parser_e_contradictions_and_invalid_grammar() -> None:
    gt = extract_jump_jc_anchored_v2_ground_truth(_make_table(_star_s0_quads()), _BIND4, _OPT5)
    good = gt["target_str"]
    assert good == (
        "JUMP|(S0,S1):R,M,P=1|(S0,S2):I,M,P=1|(S0,S3):I,M,P=1|"
        "(S1,S2):I,P,P=0|(S1,S3):I,P,P=0|(S2,S3):R,P,P=0|E:111000|3,1,1,1|S0|A"
    )

    bad_format = [
        ("space", " " + good),
        ("inner_space", good.replace("|E:", "| E:")),
        ("multiline", good + "\nfoo"),
        ("wrong_order", good.replace("(S0,S1):R,M,P=1|(S0,S2):I,M,P=1", "(S0,S2):I,M,P=1|(S0,S1):R,M,P=1")),
        ("duplicate_row", good.replace("(S2,S3)", "(S1,S3)")),
        ("e_short", good.replace("|E:111000|", "|E:11100|")),
        ("e_long", good.replace("|E:111000|", "|E:1110000|")),
        ("e_bad_char", good.replace("|E:111000|", "|E:111002|")),
        ("deg_4", good.replace("|3,1,1,1|", "|4,0,0,0|")),
        ("old_pm_plus", good.replace("R,M,P=1", "R,-,+,-")),
        ("empty", ""),
    ]
    for name, txt in bad_format:
        p = parse_jump_jc_anchored_v2_output(txt, gt)
        assert p["parsed_ok"] is False, f"{name} must fail parse"
        assert p["explicit_invalid"] is False
        assert p["full_grounded_exact"] is False

    # Standalone INVALID
    p_inv = parse_jump_jc_anchored_v2_output(EXPLICIT_INVALID_TOKEN, gt)
    assert p_inv["parsed_ok"] is False and p_inv["explicit_invalid"] is True and p_inv["full_grounded_exact"] is False

    # Contradiction 1: row P/M disagrees with row edge bit (M,M=1)
    p_re = parse_jump_jc_anchored_v2_output(good.replace("(S0,S1):R,M,P=1", "(S0,S1):R,M,M=1"), gt)
    assert p_re["parsed_ok"] is True and p_re["jump_edges_self_consistent"] is False and p_re["full_grounded_exact"] is False

    # Contradiction 2: E disagrees with rows (E:000000 on 111000 rows!)
    p_er = parse_jump_jc_anchored_v2_output(good.replace("|E:111000|3,1,1,1|S0|A", "|E:000000|0,0,0,0|CLEAN|E"), gt)
    assert p_er["parsed_ok"] is True and p_er["jump_e_matches_rows"] is False and p_er["full_grounded_exact"] is False

    # Contradiction 3: degrees disagree with E (E:111000 but degs 1,3,1,1|S1|B)
    p_de = parse_jump_jc_anchored_v2_output(good.replace("|3,1,1,1|S0|A", "|1,3,1,1|S1|B"), gt)
    assert p_de["parsed_ok"] is True and p_de["degrees_matches_e"] is False and p_de["full_grounded_exact"] is False

    # Contradiction 4: non-star E:100001 (degs 1,1,1,1)
    p_ns = parse_jump_jc_anchored_v2_output(
        "JUMP|(S0,S1):R,M,P=1|(S0,S2):I,M,M=0|(S0,S3):I,M,M=0|"
        "(S1,S2):I,P,P=0|(S1,S3):I,P,P=0|(S2,S3):R,P,M=1|E:100001|1,1,1,1|CLEAN|E",
        gt,
    )
    assert p_ns["parsed_ok"] is True and p_ns["star_topology_valid"] is False and p_ns["full_grounded_exact"] is False

    # Self-consistent but wrong (valid CLEAN on STAR S0)
    gt_clean = extract_jump_jc_anchored_v2_ground_truth(_make_table(_clean_quads()), _BIND4, _OPT5)
    p_scw = parse_jump_jc_anchored_v2_output(gt_clean["target_str"], gt)
    assert p_scw["parsed_ok"] is True and p_scw["trace_self_consistent"] is True and p_scw["self_consistent_but_wrong"] is True


def test_05_same_label_whole_slot_rotation_all_four_slots() -> None:
    pools = build_s22a_v2_s1_pools("preflight", n_per_task=4)
    root = pools["JUMP"][0]
    for pg in (root.page_a, root.page_b):
        for rs in range(4):
            cf = build_jump_v2_same_label_slot_rotation_cf(pg, root.starts, _BIND4, _OPT5, rotate_slot=rs, quarter_turns=1)
            assert cf["same_label_verified"] is True and cf["evidence_changed_verified"] is True
            assert cf["orig_gt"]["e_vector"] == cf["rot_gt"]["e_vector"]
            assert cf["orig_gt"]["target_str"] != cf["rot_gt"]["target_str"]
            suf = make_jump_jc_anchored_v2_suffix(_BIND4, _OPT5)
            assert "|E:abcdef|" in suf


def test_06_real_qwen35_bpe_exhaustive_11tok_9tok_exact_weights() -> None:
    transformers = pytest.importorskip("transformers")
    try:
        tok = transformers.AutoTokenizer.from_pretrained(
            "Qwen/Qwen3.5-4B", revision="851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a", local_files_only=True
        )
    except Exception:
        pytest.skip("Local Qwen3.5-4B tokenizer cache not present")
    eos_id = int(tok.convert_tokens_to_ids("<|im_end|>"))

    # Exhaustively test all 8 row combinations x all 5 graph topologies x all 5 option letters
    e_topos = [
        ("000000", [0, 0, 0, 0], "CLEAN"),
        ("111000", [3, 1, 1, 1], "S0"),
        ("100110", [1, 3, 1, 1], "S1"),
        ("010101", [1, 1, 3, 1], "S2"),
        ("001011", [1, 1, 1, 3], "S3"),
    ]
    all_8 = [(ax, p0, p1) for ax in ("R", "I") for p0 in ("P", "M") for p1 in ("P", "M")]
    max_len = 0
    tested = 0
    for e6, degs, sem in e_topos:
        for opt in ("A", "B", "C", "D", "E"):
            for shift in range(8):
                rows_spec = []
                for pi, (i, j) in enumerate(PAIR_INDICES):
                    eb = e6[pi]
                    # Pick one of the 4 (ax,p0,p1) combos matching edge bit eb
                    matching = [c for c in all_8 if ("0" if c[1] == c[2] else "1") == eb]
                    ax, p0, p1 = matching[(shift + pi) % len(matching)]
                    rows_spec.append({
                        "pair": [i, j], "anchor": f"(S{i},S{j})", "axis": ax,
                        "h0_pm": p0, "h1_pm": p1, "edge_bit": eb,
                        "row_str": f"(S{i},S{j}):{ax},{p0},{p1}={eb}",
                    })
                t_str = f"JUMP|{'|'.join(r['row_str'] for r in rows_spec)}|E:{e6}|{','.join(str(x) for x in degs)}|{sem}|{opt}"
                fake_gt = {
                    "task": "JUMP", "jump_trace_version": JUMP_JC_ANCHORED_V2_VERSION,
                    "rows": rows_spec, "e_vector": e6, "neg_degrees": degs, "sem": sem, "opt": opt,
                    "target_str": t_str,
                }
                enc = build_jump_jc_anchored_v2_target_and_weights(tok, fake_gt, eos_id)
                assert enc["zero_cross_group_merges"] is True
                assert abs(enc["total_weight"] - EXPECTED_TOTAL_WEIGHT_JUMP_JC_V2) < 1e-9
                assert enc["n_tokens_incl_eos"] <= 91 < RECOMMENDED_MAX_NEW_TOKENS_JUMP_JC_V2
                max_len = max(max_len, int(enc["n_tokens_incl_eos"]))
                tested += 1
    assert tested == 200 and max_len == 91


def test_07_p3_2_single_seed_gate_requires_e_vector_and_204_pages() -> None:
    prim: dict[str, dict[str, Any]] = {
        tk: {"full_grounded": 7, "final_ans": 7, "ev_flips": 1, "power68_ans": 0, "null68_ans": 0, "wr_orig_full": 0}
        for tk in ("SIGN", "AXIS", "PHASE", "SEL")
    }
    prim["JUMP"] = {
        "full_grounded": 7, "final_ans": 7, "ev_flips": 0, "power68_ans": 0, "null68_ans": 0, "wr_orig_full": 0,
        "jump_anchors": 8, "jump_axes": 8, "jump_both_signs": 7, "jump_edges": 7, "jump_e_vector": 7,
        "jump_degrees": 7, "jump_clean_page_ans": 7, "jump_star_page_ans": 7,
    }
    iv_keys = (
        "PHASE_JOINT", "SIGN_JOINT", "AXIS_QREV", "AXIS_ALIAS_PERM", "AXIS_OPT_MOVE", "AXIS_OPT_KEEP", "AXIS_JOINT_3WAY",
        "SEL_PAIR_SWITCH_DIST", "SEL_PAIR_SWITCH_SAME", "SEL_JOINT_SWITCH_ALIAS", "SEL_PERTURB_SELECTED", "SEL_PERTURB_UNSELECTED",
        "JUMP_ALIAS_PERM", "JUMP_OPT_MOVE", "JUMP_MOVE", "JUMP_JOINT", "JUMP_SAME_LABEL_ROT",
    )
    iv_ok = {k: {"paired_passed": 2 if k in ("PHASE_JOINT", "SIGN_JOINT") else 3} for k in iv_keys}
    g_pass = evaluate_p3_2_single_seed_gate(
        primary_summary_by_task=prim, intervention_summary=iv_ok,
        bypass_all_zero=True, continuity_spot_exact=True, verified_released=True, n_eval_pages_scored=204,
    )
    assert g_pass["passed"] is True

    prim_bad_e = dict(prim)
    prim_bad_e["JUMP"] = dict(prim["JUMP"], jump_e_vector=6)
    g_bad = evaluate_p3_2_single_seed_gate(
        primary_summary_by_task=prim_bad_e, intervention_summary=iv_ok,
        bypass_all_zero=True, continuity_spot_exact=True, verified_released=True, n_eval_pages_scored=204,
    )
    assert g_bad["passed"] is False and "JUMP_e_vector_ge_7_of_8" in g_bad["failed_checks"]
