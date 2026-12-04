"""Tier 2 Tests: Locked 8-Condition + OOD Challenge Set, Margins & Shortcut Failures."""
from __future__ import annotations

import hashlib
import json
import math
import re
from collections import defaultdict
from pathlib import Path
from typing import Any

import numpy as np
import pytest

import baselines
import contracts

from conftest import CHALLENGE_CONDITIONS, read_jsonl
from test_loader_sha256 import _assert_rendered_text_numerical_valid


def _get_condition(row: dict[str, Any]) -> str:
    return str(row.get("condition") or row.get("condition_name"))


def _get_record_id(row: dict[str, Any]) -> str:
    return str(row.get("record_id") or row.get("source_record_id") or row.get("group_id"))


def _parse_ans(target: str) -> str:
    return baselines.parse_kv_fields(target)["ANS"]


def _parse_s1(target: str) -> str:
    return baselines.parse_kv_fields(target)["S1"]


def _prompt_skeleton(prompt: str) -> str:
    _, residual = baselines.extract_named_waveforms(prompt)
    skel = re.sub(r"(?<![A-Za-z0-9_])\d+\.\d+(?![A-Za-z0-9_])", "<TAU>", residual)
    return " ".join(skel.split()).lower()


def _extract_threshold_and_direction(prompt: str, primitive: str) -> tuple[float | None, str, bool]:
    _, residual = baselines.extract_named_waveforms(prompt)
    res_low = residual.lower()
    floats = [float(x) for x in re.findall(r"(?<![A-Za-z0-9_])\d+\.\d+(?![A-Za-z0-9_])", residual)]
    tau = floats[-1] if floats else None

    has_safe = bool(re.search(r"\b(?:safe|clean|new)\b", res_low))
    has_old = bool(re.search(r"\b(?:old|prior|previous|legacy)\b", res_low))
    if has_safe and not has_old:
        win = "safe"
    elif has_old and not has_safe:
        win = "old"
    elif has_safe and has_old:
        m_s = re.search(r"\b(?:safe|clean|new)\b", res_low)
        m_o = re.search(r"\b(?:old|prior|previous|legacy)\b", res_low)
        win = "safe" if (m_s and m_o and m_s.start() < m_o.start()) else "old"
    else:
        win = "old"

    want_weaker = bool(
        re.search(r"\b(?:weaker|lower|smaller|minimum|min|lesser|fainter)\b", res_low)
    )
    return tau, win, want_weaker


def _evaluate_physical_from_queries(
    prompt: str,
    packet_hex: str,
    primitive: str,
    p1: np.ndarray,
    p2: np.ndarray,
    *,
    force_tau: float | None = None,
) -> tuple[str, float]:
    """Evaluate exact Stage 12 physical rule given queries (p1, p2). Returns (target, margin)."""
    unpacked = contracts.unpack_record_packet(bytes.fromhex(packet_hex))
    m_old = np.abs(unpacked["q_old"]) ** 2
    m_safe = np.abs(unpacked["q_safe"]) ** 2
    tau, win, want_weaker = _extract_threshold_and_direction(prompt, primitive)
    if force_tau is not None:
        tau = force_tau

    if primitive == "P2":
        w = m_safe if win == "safe" else m_old
        pow_a = float(np.dot(w, p1))
        pow_b = float(np.dot(w, p2))
        margin = abs(pow_a - pow_b)
        pick = ("A" if pow_a <= pow_b else "B") if want_weaker else ("A" if pow_a >= pow_b else "B")
        return f"S1:{pick} ANS:{pick}", margin

    if primitive == "P3":
        assert tau is not None, f"Missing threshold in P3 prompt: {prompt!r}"
        trusted = bool(unpacked["flags"]["update_accepted"])
        w = m_safe if trusted else m_old
        s1 = "SAFE" if trusted else "OLD"
        amp = math.sqrt(max(0.0, float(np.dot(w, p1))))
        margin = abs(amp - tau)
        ans = "YES" if amp >= tau else "NO"
        return f"S1:{s1} ANS:{ans}", margin

    # P1
    assert tau is not None, f"Missing threshold in P1 prompt: {prompt!r}"
    w = m_safe if win == "safe" else m_old
    amp = math.sqrt(max(0.0, float(np.dot(w, p1))))
    margin = abs(amp - tau)
    return ("S1:HI ANS:YES" if amp >= tau else "S1:LO ANS:NO"), margin


def _find_joint_permutation(
    a_vecs: tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray],
    b_vecs: tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray],
    tol: float = 1e-5,
) -> list[int] | None:
    """Find pi in S_8 such that b_vecs[k][pi[j]] == a_vecs[k][j] for all k, j."""
    candidates: list[list[int]] = []
    for j in range(8):
        opts = []
        for pj in range(8):
            if all(abs(a_vecs[k][j] - b_vecs[k][pj]) <= tol for k in range(4)):
                opts.append(pj)
        if not opts:
            return None
        candidates.append(opts)

    order = sorted(range(8), key=lambda idx: len(candidates[idx]))
    assigned = [-1] * 8
    used = [False] * 8

    def _bt(pos: int) -> bool:
        if pos == 8:
            return True
        j = order[pos]
        for pj in candidates[j]:
            if not used[pj]:
                used[pj] = True
                assigned[j] = pj
                if _bt(pos + 1):
                    return True
                used[pj] = False
                assigned[j] = -1
        return False

    return assigned if _bt(0) else None


# ---------------------------------------------------------------------------
# 10 Challenge Set Contract & Shortcut Failure Tests
# ---------------------------------------------------------------------------


def test_group_counts_conditions_and_unique_ids(
    locked_challenge_dir: tuple[Path, dict[str, Any], list[dict[str, Any]]],
) -> None:
    _, _, rows = locked_challenge_dir
    assert len(rows) > 0
    ex_ids = [r["example_id"] for r in rows]
    assert len(ex_ids) == len(set(ex_ids)), "Duplicate example_id in challenge set"

    by_prim_group: dict[str, dict[str, dict[str, dict[str, Any]]]] = defaultdict(
        lambda: defaultdict(dict)
    )
    record_id_prims: dict[str, set[str]] = defaultdict(set)
    for row in rows:
        prim = str(row["primitive"])
        rid = _get_record_id(row)
        cond = _get_condition(row)
        assert cond in CHALLENGE_CONDITIONS, f"Unexpected condition {cond!r}"
        assert cond not in by_prim_group[prim][rid], f"Duplicate condition {cond} in group {rid}"
        by_prim_group[prim][rid][cond] = row
        record_id_prims[rid].add(prim)

    # No record_id shared across primitives
    for rid, prims in record_id_prims.items():
        assert len(prims) == 1, f"record_id {rid} shared across primitives {prims}"

    for prim in ("P1", "P2", "P3"):
        groups = by_prim_group[prim]
        assert len(groups) >= 32, f"{prim} has {len(groups)} < 32 groups"
        for rid, cmap in groups.items():
            assert set(cmap.keys()) == set(CHALLENGE_CONDITIONS), (
                f"Group {rid} ({prim}) missing conditions: {set(CHALLENGE_CONDITIONS) - set(cmap)}"
            )

    total_groups = sum(len(by_prim_group[p]) for p in ("P1", "P2", "P3"))
    assert len(rows) == 8 * total_groups


def test_zero_overlap_with_train_and_intervention_isolation(
    train_rows: list[dict[str, Any]],
    dev_rows: list[dict[str, Any]],
    locked_challenge_dir: tuple[Path, dict[str, Any], list[dict[str, Any]]],
    data_loader_mod,
    challenge_set_mod,
) -> None:
    _, _, rows = locked_challenge_dir
    train_rids = {str(r["record_id"]) for r in train_rows}
    train_pkts = {str(r["packet_hex"]) for r in train_rows}
    dev_rids = {str(r["record_id"]) for r in dev_rows}

    challenge_rids = {_get_record_id(r) for r in rows}
    orig_pkts = {str(r["packet_hex"]) for r in rows if _get_condition(r) == "1_orig"}
    assert challenge_rids.isdisjoint(train_rids)
    assert orig_pkts.isdisjoint(train_pkts)

    interventions = challenge_set_mod.generate_train_interventions(train_rows, seed=12002)
    assert len(interventions) == len(train_rows)
    int_rids = {_get_record_id(r) for r in interventions}
    assert int_rids.issubset(train_rids)
    assert int_rids.isdisjoint(dev_rids)
    assert int_rids.isdisjoint(challenge_rids)

    int_types = {str(r["intervention_type"]) for r in interventions}
    expected_non_ood = {
        "w_flip",
        "w_preserve",
        "coeff_flip",
        "thresh_dir_flip",
        "symm_perm",
        "paraphrase",
    }
    assert expected_non_ood.issubset(int_types)
    assert "8_ood_template" not in int_types

    ood_skeletons = {
        _prompt_skeleton(r["prompt"]) for r in rows if _get_condition(r) == "8_ood_template"
    }
    int_skeletons = {_prompt_skeleton(r["prompt"]) for r in interventions}
    assert int_skeletons.isdisjoint(ood_skeletons)
    assert all("*" not in str(r["prompt"]) for r in interventions)
    assert all(not re.search(r"\d+\.\d{3}\b", str(r["prompt"])) for r in interventions)

    train_supports: set[tuple[int, ...]] = set()
    for tr in train_rows:
        p1_tr, p2_tr = data_loader_mod.extract_true_queries_from_prompt(
            tr["prompt"], str(tr["primitive"])
        )
        train_supports.add(tuple(np.flatnonzero(p1_tr > 1e-9).tolist()))
        train_supports.add(tuple(np.flatnonzero(p2_tr > 1e-9).tolist()))

    src_by_eid = {str(r["example_id"]): r for r in train_rows}
    src_by_rid = {str(r["record_id"]): r for r in train_rows}
    for r in interventions:
        _ = contracts.unpack_record_packet(bytes.fromhex(r["packet_hex"]), strict=True)
        prim = str(r["primitive"])
        p1, p2 = data_loader_mod.extract_true_queries_from_prompt(r["prompt"], prim)
        s1 = tuple(np.flatnonzero(p1 > 1e-9).tolist())
        s2 = tuple(np.flatnonzero(p2 > 1e-9).tolist())
        assert s1 in train_supports and s2 in train_supports, (
            f"Intervention {r['example_id']} leaked unseen/OOD support: {s1}, {s2}"
        )
        pred_target, margin = _evaluate_physical_from_queries(
            r["prompt"], r["packet_hex"], prim, p1, p2
        )
        assert pred_target == r["target"]
        assert margin >= 0.05

        src_key = r.get("source_example_id") or r.get("pair_id")
        src = src_by_eid[str(src_key)] if src_key is not None else src_by_rid[str(r["record_id"])]
        itype = str(r["intervention_type"])
        if itype in ("w_flip", "coeff_flip", "thresh_dir_flip"):
            assert r["target"] != src["target"], f"{itype} failed to flip {r['example_id']}"
        else:
            assert r["target"] == src["target"], f"{itype} changed target on {r['example_id']}"


def test_condition_pair_semantics(
    train_rows: list[dict[str, Any]],
    locked_challenge_dir: tuple[Path, dict[str, Any], list[dict[str, Any]]],
    data_loader_mod,
) -> None:
    _, _, rows = locked_challenge_dir
    seen_train_skeletons = {_prompt_skeleton(r["prompt"]) for r in train_rows}

    groups: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
    for row in rows:
        groups[_get_record_id(row)][_get_condition(row)] = row

    for rid, g in groups.items():
        orig = g["1_orig"]
        prim = str(orig["primitive"])
        u_orig = contracts.unpack_record_packet(bytes.fromhex(orig["packet_hex"]))
        p1_orig, p2_orig = data_loader_mod.extract_true_queries_from_prompt(orig["prompt"], prim)
        ans_orig = _parse_ans(orig["target"])

        # 2_w_flip: same prompt, different W coords, same (flags_0, flags_1), opposite ANS
        w_flip = g["2_w_flip"]
        u_wf = contracts.unpack_record_packet(bytes.fromhex(w_flip["packet_hex"]))
        assert w_flip["prompt"] == orig["prompt"]
        assert w_flip["packet_hex"] != orig["packet_hex"]
        assert (u_wf["flags_0"], u_wf["flags_1"]) == (u_orig["flags_0"], u_orig["flags_1"])
        assert _parse_ans(w_flip["target"]) != ans_orig

        # 3_w_preserve: same prompt, different W coords, same (flags_0, flags_1), identical target
        w_pres = g["3_w_preserve"]
        u_wp = contracts.unpack_record_packet(bytes.fromhex(w_pres["packet_hex"]))
        assert w_pres["prompt"] == orig["prompt"]
        assert w_pres["packet_hex"] != orig["packet_hex"]
        assert (u_wp["flags_0"], u_wp["flags_1"]) == (u_orig["flags_0"], u_orig["flags_1"])
        assert w_pres["target"] == orig["target"]

        # 4_coeff_flip: same packet_hex, identical nonzero support, different weights, opposite ANS
        c_flip = g["4_coeff_flip"]
        p1_cf, p2_cf = data_loader_mod.extract_true_queries_from_prompt(c_flip["prompt"], prim)
        assert c_flip["packet_hex"] == orig["packet_hex"]
        supp_orig = (set(np.flatnonzero(p1_orig > 1e-9)), set(np.flatnonzero(p2_orig > 1e-9)))
        supp_cf = (set(np.flatnonzero(p1_cf > 1e-9)), set(np.flatnonzero(p2_cf > 1e-9)))
        assert supp_cf == supp_orig
        assert not (np.allclose(p1_cf, p1_orig, atol=1e-6) and np.allclose(p2_cf, p2_orig, atol=1e-6))
        assert _parse_ans(c_flip["target"]) != ans_orig

        # 5_thresh_dir_flip: same packet_hex, identical (p1, p2), opposite ANS
        t_flip = g["5_thresh_dir_flip"]
        p1_tf, p2_tf = data_loader_mod.extract_true_queries_from_prompt(t_flip["prompt"], prim)
        assert t_flip["packet_hex"] == orig["packet_hex"]
        assert np.allclose(p1_tf, p1_orig, atol=1e-7)
        assert np.allclose(p2_tf, p2_orig, atol=1e-7)
        assert _parse_ans(t_flip["target"]) != ans_orig

        # 6_paraphrase: same packet_hex, identical (p1, p2), different prompt, identical target
        para = g["6_paraphrase"]
        p1_pa, p2_pa = data_loader_mod.extract_true_queries_from_prompt(para["prompt"], prim)
        assert para["packet_hex"] == orig["packet_hex"]
        assert para["prompt"] != orig["prompt"]
        assert np.allclose(p1_pa, p1_orig, atol=1e-7)
        assert np.allclose(p2_pa, p2_orig, atol=1e-7)
        assert para["target"] == orig["target"]

        # 7_symm_perm: joint S_8 permutation across (q_old, q_safe, p1, p2), identical flags & target
        perm = g["7_symm_perm"]
        u_pm = contracts.unpack_record_packet(bytes.fromhex(perm["packet_hex"]))
        p1_pm, p2_pm = data_loader_mod.extract_true_queries_from_prompt(perm["prompt"], prim)
        assert (u_pm["flags_0"], u_pm["flags_1"]) == (u_orig["flags_0"], u_orig["flags_1"])
        assert perm["target"] == orig["target"]
        pi = _find_joint_permutation(
            (u_orig["q_old"], u_orig["q_safe"], p1_orig, p2_orig),
            (u_pm["q_old"], u_pm["q_safe"], p1_pm, p2_pm),
        )
        assert pi is not None, f"No valid S_8 joint permutation found for {rid}"

        # 8_ood_template: unseen prompt skeleton compared to train_atomic
        ood = g["8_ood_template"]
        ood_skel = _prompt_skeleton(ood["prompt"])
        assert ood_skel not in seen_train_skeletons, (
            f"8_ood_template skeleton collided with train_atomic: {ood_skel!r}"
        )

    # 3-Axis OOD aggregate checks across all 8_ood_template rows
    ood_rows = [r for r in rows if _get_condition(r) == "8_ood_template"]
    assert len(ood_rows) >= 96
    orig_skeletons = {_prompt_skeleton(r["prompt"]) for r in rows if _get_condition(r) == "1_orig"}
    para_skeletons = {_prompt_skeleton(r["prompt"]) for r in rows if _get_condition(r) == "6_paraphrase"}
    ood_skeletons = {_prompt_skeleton(r["prompt"]) for r in ood_rows}

    # Axis 1: Unseen phrasing templates across all 3 primitives
    for prim in ("P1", "P2", "P3"):
        prim_skels = {_prompt_skeleton(r["prompt"]) for r in ood_rows if r["primitive"] == prim}
        assert len(prim_skels) >= 3, f"Expected >= 3 distinct OOD skeletons for {prim}, got {len(prim_skels)}"
    assert ood_skeletons.isdisjoint(seen_train_skeletons | orig_skeletons | para_skeletons)

    # Axis 2: Numeric formatting (*, 3-decimal coeffs, leading +) & non-ascending term order
    assert sum("*" in str(r["prompt"]) for r in ood_rows) >= len(ood_rows) // 2
    assert sum(bool(re.search(r"\d+\.\d{3}\s*\*", str(r["prompt"]))) for r in ood_rows) >= len(ood_rows) // 2
    assert sum(bool(re.search(r"\b[PAB]\s*=\s*\+", str(r["prompt"]))) for r in ood_rows) >= len(ood_rows) // 4

    non_asc_cnt = 0
    for r in ood_rows:
        for m in re.finditer(r"\b[PAB]\s*=\s*([+-]?\d[^\s;:?,]*)", str(r["prompt"])):
            expr = m.group(1).rstrip(".")
            idxs = [int(x) for x in re.findall(r"e([0-7])", expr)]
            if len(idxs) >= 2 and idxs != sorted(idxs):
                non_asc_cnt += 1
                break
    assert non_asc_cnt >= len(ood_rows) // 4

    # Axis 3: Unseen supports / combinations (0 overlap with train_supports, mode 0 & 2/3-mode present)
    train_supports: set[tuple[int, ...]] = set()
    for tr in train_rows:
        p1_tr, p2_tr = data_loader_mod.extract_true_queries_from_prompt(
            tr["prompt"], str(tr["primitive"])
        )
        train_supports.add(tuple(np.flatnonzero(p1_tr > 1e-9).tolist()))
        train_supports.add(tuple(np.flatnonzero(p2_tr > 1e-9).tolist()))

    cnt_2mode = 0
    cnt_3mode = 0
    cnt_mode0 = 0
    for r in ood_rows:
        p1_o, p2_o = data_loader_mod.extract_true_queries_from_prompt(
            r["prompt"], str(r["primitive"])
        )
        supps = [tuple(np.flatnonzero(p1_o > 1e-9).tolist())]
        if str(r["primitive"]) == "P2":
            supps.append(tuple(np.flatnonzero(p2_o > 1e-9).tolist()))
        for s in supps:
            assert s not in train_supports, f"OOD row {r['example_id']} used seen train support {s}"
        if any(len(s) == 2 for s in supps):
            cnt_2mode += 1
        if any(len(s) == 3 for s in supps):
            cnt_3mode += 1
        if any(0 in s for s in supps):
            cnt_mode0 += 1
    assert cnt_2mode >= 10
    assert cnt_3mode >= 10
    assert cnt_mode0 >= 10


def test_p3_safe_old_and_opposite_window_balance(
    locked_challenge_dir: tuple[Path, dict[str, Any], list[dict[str, Any]]],
    data_loader_mod,
) -> None:
    _, _, rows = locked_challenge_dir
    p3_orig = [r for r in rows if r["primitive"] == "P3" and _get_condition(r) == "1_orig"]
    assert len(p3_orig) >= 32

    safe_cnt = sum(1 for r in p3_orig if _parse_s1(r["target"]) == "SAFE")
    old_cnt = sum(1 for r in p3_orig if _parse_s1(r["target"]) == "OLD")
    assert safe_cnt + old_cnt == len(p3_orig)
    assert safe_cnt >= 0.4 * len(p3_orig)
    assert old_cnt >= 0.4 * len(p3_orig)

    opp_win_cnt = 0
    for r in p3_orig:
        unpacked = contracts.unpack_record_packet(bytes.fromhex(r["packet_hex"]))
        p1, _ = data_loader_mod.extract_true_queries_from_prompt(r["prompt"], "P3")
        tau, _, _ = _extract_threshold_and_direction(r["prompt"], "P3")
        assert tau is not None
        amp_old = math.sqrt(max(0.0, float(np.dot(np.abs(unpacked["q_old"]) ** 2, p1))))
        amp_safe = math.sqrt(max(0.0, float(np.dot(np.abs(unpacked["q_safe"]) ** 2, p1))))
        if (amp_old >= tau) != (amp_safe >= tau):
            opp_win_cnt += 1

    assert opp_win_cnt >= min(12, int(0.4 * len(p3_orig)))
    assert opp_win_cnt >= 0.4 * len(p3_orig)


def test_quantized_packet_margins_strictly_positive(
    locked_challenge_dir: tuple[Path, dict[str, Any], list[dict[str, Any]]],
    data_loader_mod,
) -> None:
    _, _, rows = locked_challenge_dir
    for row in rows:
        unpacked = contracts.unpack_record_packet(bytes.fromhex(row["packet_hex"]), strict=True)
        assert not unpacked["flags"]["reserved"]
        assert int(np.min(unpacked["q_old_int8"])) >= contracts.QUANT_INT8_MIN
        assert int(np.max(unpacked["q_old_int8"])) <= contracts.QUANT_INT8_MAX
        assert int(np.min(unpacked["q_safe_int8"])) >= contracts.QUANT_INT8_MIN
        assert int(np.max(unpacked["q_safe_int8"])) <= contracts.QUANT_INT8_MAX

        prim = str(row["primitive"])
        p1, p2 = data_loader_mod.extract_true_queries_from_prompt(row["prompt"], prim)
        pred_target, margin = _evaluate_physical_from_queries(
            row["prompt"], row["packet_hex"], prim, p1, p2
        )
        assert margin > 0.0, f"Zero quantized margin on {row['example_id']}"
        assert pred_target == row["target"]


def test_constant_123_shortcut_fails_on_thresh_flip_pairs(
    locked_challenge_dir: tuple[Path, dict[str, Any], list[dict[str, Any]]],
    data_loader_mod,
) -> None:
    _, _, rows = locked_challenge_dir
    groups: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
    for row in rows:
        groups[_get_record_id(row)][_get_condition(row)] = row

    n_pairs = 0
    both_correct = 0
    for rid, g in groups.items():
        prim = str(g["1_orig"]["primitive"])
        if prim not in ("P1", "P3"):
            continue
        n_pairs += 1
        r_a = g["1_orig"]
        r_b = g["5_thresh_dir_flip"]
        p1_a, p2_a = data_loader_mod.extract_true_queries_from_prompt(r_a["prompt"], prim)
        p1_b, p2_b = data_loader_mod.extract_true_queries_from_prompt(r_b["prompt"], prim)
        pred_a, _ = _evaluate_physical_from_queries(
            r_a["prompt"], r_a["packet_hex"], prim, p1_a, p2_a, force_tau=1.23
        )
        pred_b, _ = _evaluate_physical_from_queries(
            r_b["prompt"], r_b["packet_hex"], prim, p1_b, p2_b, force_tau=1.23
        )
        if _parse_ans(pred_a) == _parse_ans(r_a["target"]) and _parse_ans(pred_b) == _parse_ans(r_b["target"]):
            both_correct += 1

    assert n_pairs >= 64
    assert both_correct / n_pairs == 0.0


def test_support_only_equal_weight_shortcut_fails_on_coeff_flip_pairs(
    locked_challenge_dir: tuple[Path, dict[str, Any], list[dict[str, Any]]],
    data_loader_mod,
) -> None:
    _, _, rows = locked_challenge_dir
    groups: dict[str, dict[str, dict[str, Any]]] = defaultdict(dict)
    for row in rows:
        groups[_get_record_id(row)][_get_condition(row)] = row

    def _equal_support(p: np.ndarray) -> np.ndarray:
        supp = p > 1e-9
        cnt = int(np.sum(supp))
        out = np.zeros(8, dtype=np.float64)
        out[supp] = 1.0 / float(cnt)
        return out

    n_pairs = 0
    both_correct = 0
    for rid, g in groups.items():
        prim = str(g["1_orig"]["primitive"])
        n_pairs += 1
        r_a = g["1_orig"]
        r_b = g["4_coeff_flip"]
        p1_a, p2_a = data_loader_mod.extract_true_queries_from_prompt(r_a["prompt"], prim)
        p1_b, p2_b = data_loader_mod.extract_true_queries_from_prompt(r_b["prompt"], prim)
        pred_a, _ = _evaluate_physical_from_queries(
            r_a["prompt"], r_a["packet_hex"], prim, _equal_support(p1_a), _equal_support(p2_a)
        )
        pred_b, _ = _evaluate_physical_from_queries(
            r_b["prompt"], r_b["packet_hex"], prim, _equal_support(p1_b), _equal_support(p2_b)
        )
        if _parse_ans(pred_a) == _parse_ans(r_a["target"]) and _parse_ans(pred_b) == _parse_ans(r_b["target"]):
            both_correct += 1

    assert n_pairs >= 96
    assert both_correct / n_pairs == 0.0


def test_oracle_extract_true_queries_100pct_across_all_8_conditions(
    locked_challenge_dir: tuple[Path, dict[str, Any], list[dict[str, Any]]],
    data_loader_mod,
) -> None:
    _, _, rows = locked_challenge_dir
    for row in rows:
        prim = str(row["primitive"])
        p1, p2 = data_loader_mod.extract_true_queries_from_prompt(row["prompt"], prim)
        p1_auto, p2_auto = data_loader_mod.extract_true_queries_from_prompt(row["prompt"])
        for vec in (p1, p2, p1_auto, p2_auto):
            arr = np.asarray(vec, dtype=np.float64)
            assert arr.shape == (8,)
            assert np.all(arr >= -1e-12)
            assert float(np.sum(arr)) == pytest.approx(1.0, abs=1e-6)
        assert np.allclose(p1, p1_auto, atol=1e-9)
        assert np.allclose(p2, p2_auto, atol=1e-9)

        pred_target, _ = _evaluate_physical_from_queries(
            row["prompt"], row["packet_hex"], prim, p1, p2
        )
        assert pred_target == row["target"], (
            f"Oracle physical execution mismatch on {row['example_id']} ({_get_condition(row)})"
        )


def test_text_numerical_diagnostic_zero_rounding_flips(
    locked_challenge_dir: tuple[Path, dict[str, Any], list[dict[str, Any]]],
    data_loader_mod,
) -> None:
    _, _, rows = locked_challenge_dir
    target_conds = {"1_orig", "4_coeff_flip", "5_thresh_dir_flip", "8_ood_template"}
    sample_rows = [r for r in rows if _get_condition(r) in target_conds]
    assert len(sample_rows) >= 384
    assert {"P1", "P2", "P3"} == {str(r["primitive"]) for r in sample_rows}

    for row in sample_rows:
        txt_prompt, meta = data_loader_mod.format_text_numerical_prompt(row, precision=4)
        _assert_rendered_text_numerical_valid(row, txt_prompt, meta, data_loader_mod)


def test_challenge_set_determinism_and_manifest_sha256(
    tmp_path: Path,
    train_rows: list[dict[str, Any]],
    dev_rows: list[dict[str, Any]],
    locked_challenge_dir: tuple[Path, dict[str, Any], list[dict[str, Any]]],
    challenge_set_mod,
) -> None:
    out_dir_1, report_1, rows_1 = locked_challenge_dir
    out_dir_2 = tmp_path / "challenge_repro"
    report_2 = challenge_set_mod.generate_and_lock_challenge_set(
        train_rows, dev_rows, out_dir_2, seed=12001, groups_per_primitive=32
    )

    jsonl_1 = next((p for p in sorted(out_dir_1.glob("*.jsonl")) if "challenge" in p.name.lower()), sorted(out_dir_1.glob("*.jsonl"))[0])
    jsonl_2 = next((p for p in sorted(out_dir_2.glob("*.jsonl")) if "challenge" in p.name.lower()), sorted(out_dir_2.glob("*.jsonl"))[0])
    rows_2 = read_jsonl(jsonl_2)
    assert rows_1 == rows_2

    sha_1 = hashlib.sha256(jsonl_1.read_bytes()).hexdigest()
    sha_2 = hashlib.sha256(jsonl_2.read_bytes()).hexdigest()
    assert sha_1 == sha_2

    # Verify manifest / report contains matching SHA256 digest (supports nested dicts)
    sha_candidates: list[str] = []

    def _collect_sha_strings(obj: Any) -> None:
        if isinstance(obj, dict):
            for k, v in obj.items():
                if isinstance(v, str) and len(v) == 64 and all(c in "0123456789abcdef" for c in v.lower()):
                    sha_candidates.append(v.lower())
                else:
                    _collect_sha_strings(v)
        elif isinstance(obj, list):
            for item in obj:
                _collect_sha_strings(item)

    _collect_sha_strings(report_1)
    _collect_sha_strings(report_2)
    for mf in sorted(out_dir_1.glob("*.json")):
        _collect_sha_strings(json.loads(mf.read_text(encoding="utf-8")))
    assert sha_1 in sha_candidates, f"Locked JSONL sha256 {sha_1} not found in report/manifest {sha_candidates}"
