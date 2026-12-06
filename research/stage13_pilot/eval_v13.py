"""EM-FloatFormer Stage 13 Pilot — Pair-Consistent Evaluator, Audits & Calibrated Phase Gates.

Closes ``eval_v12.py:71-95`` pair-consistency loophole, adapts Gate 0 and the
>=512-point FP64 audit to Stage 13 (native U3 Re/Im + per-window gating, constant-norm
phi(E), isometric W_E with kappa2(G)=1, primitive-gated R_F zero delta on P1/P2),
and evaluates Phase 1 calibrated M1 gates.
"""
from __future__ import annotations

import hashlib
import inspect
import math
import random
import sys
import time
from collections import defaultdict
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

_REPO_ROOT = Path(__file__).resolve().parents[2]
_STAGE10_COMMON = _REPO_ROOT / "research" / "stage10" / "common"
_STAGE10_QWEN = _REPO_ROOT / "research" / "stage10" / "qwen"
for _p in (str(_REPO_ROOT), str(_STAGE10_COMMON), str(_STAGE10_QWEN)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import baselines  # noqa: E402
import contracts  # noqa: E402
from research.stage13_pilot import bridge_v13 as b13  # noqa: E402
from research.stage13_pilot.data_loader_v13 import (  # noqa: E402
    ERASED_PACKET_HEX,
    QUANT_SCALE,
    erase_record_packet,
    extract_true_queries_from_prompt,
    format_physical_prompt,
    format_text_numerical_prompt,
    parse_primitive_id,
)

VALID_S1_BY_PRIM: dict[str, frozenset[str]] = {
    "P1": frozenset({"HI", "LO"}),
    "P2": frozenset({"A", "B"}),
    "P3": frozenset({"SAFE", "OLD"}),
}
VALID_ANS_BY_PRIM: dict[str, frozenset[str]] = {
    "P1": frozenset({"YES", "NO"}),
    "P2": frozenset({"A", "B"}),
    "P3": frozenset({"YES", "NO"}),
}
VALID_PAIRS_BY_PRIM: dict[str, tuple[tuple[str, str], ...]] = {
    "P1": (("HI", "YES"), ("LO", "NO")),
    "P2": (("A", "A"), ("B", "B")),
    "P3": (("SAFE", "YES"), ("SAFE", "NO"), ("OLD", "YES"), ("OLD", "NO")),
}


def parse_atomic_prediction(raw_output: str, primitive: str) -> dict[str, Any]:
    """Parse free-running output strictly under grammar AND pair consistency."""
    prim = str(primitive).upper()
    norm = baselines.normalize_structured_output(raw_output)
    toks = norm.split()
    kv = baselines.parse_kv_fields(raw_output)
    s1 = kv.get("S1", "")
    ans = kv.get("ANS", "")
    valid_s1 = s1 in VALID_S1_BY_PRIM[prim]
    valid_ans = ans in VALID_ANS_BY_PRIM[prim]
    syntax_legal = bool(
        len(toks) == 2
        and toks[0].startswith("S1:")
        and toks[1].startswith("ANS:")
        and valid_s1
        and valid_ans
    )
    pair_consistent = (s1, ans) in VALID_PAIRS_BY_PRIM[prim]
    legal = bool(syntax_legal and pair_consistent)
    return {
        "norm": norm,
        "s1": s1,
        "ans": ans,
        "valid_s1": valid_s1,
        "valid_ans": valid_ans,
        "syntax_legal": syntax_legal,
        "pair_consistent": pair_consistent,
        "legal": legal,
    }


def score_predictions_against_targets(
    rows: Sequence[Mapping[str, Any]],
    preds: Sequence[Mapping[str, Any]],
    target_strings: Sequence[str] | None = None,
) -> dict[str, Any]:
    n = len(rows)
    targets = [str(r["target"]) for r in rows] if target_strings is None else [str(t) for t in target_strings]
    assert len(preds) == n and len(targets) == n

    per_row: list[dict[str, Any]] = []
    by_p: dict[str, list[dict[str, Any]]] = defaultdict(list)

    for i in range(n):
        prim = str(rows[i]["primitive"]).upper()
        t_kv = baselines.parse_kv_fields(targets[i])
        raw_out = str(preds[i].get("raw_output", preds[i].get("raw_text", "")))
        p_info = parse_atomic_prediction(raw_out, prim)
        exact_ok = bool(
            p_info["legal"]
            and p_info["s1"] == t_kv.get("S1")
            and p_info["ans"] == t_kv.get("ANS")
        )
        ans_ok = bool(p_info["legal"] and p_info["ans"] == t_kv.get("ANS"))
        s1_ok = bool(p_info["legal"] and p_info["s1"] == t_kv.get("S1"))
        rec = {
            "idx": i,
            "example_id": str(rows[i]["example_id"]),
            "record_id": str(rows[i].get("record_id", rows[i].get("source_record_id", rows[i]["example_id"]))),
            "group_id": str(rows[i].get("group_id", rows[i].get("record_id", rows[i]["example_id"]))),
            "primitive": prim,
            "condition": str(rows[i].get("condition", "")),
            "legal": p_info["legal"],
            "syntax_legal": p_info["syntax_legal"],
            "pair_consistent": p_info["pair_consistent"],
            "exact_ok": exact_ok,
            "ans_ok": ans_ok,
            "s1_ok": s1_ok,
            "pred_s1": p_info["s1"],
            "pred_ans": p_info["ans"],
            "tgt_s1": t_kv.get("S1", ""),
            "tgt_ans": t_kv.get("ANS", ""),
            "raw_output": raw_out,
        }
        per_row.append(rec)
        by_p[prim].append(rec)

    def _agg(sub: list[dict[str, Any]]) -> dict[str, Any]:
        m = len(sub)
        if m == 0:
            return {
                "n": 0,
                "legal_count": 0,
                "legal_rate": 0.0,
                "syntax_legal_rate": 0.0,
                "pair_inconsistent_count": 0,
                "pair_inconsistent_rate": 0.0,
                "exact_count": 0,
                "exact_acc": 0.0,
                "ans_count": 0,
                "ans_acc": 0.0,
                "s1_count": 0,
                "s1_acc": 0.0,
                "legal_ans_acc": 0.0,
            }
        leg = [r for r in sub if r["legal"]]
        pi_cnt = sum(1 for r in sub if r["syntax_legal"] and not r["pair_consistent"])
        return {
            "n": m,
            "legal_count": len(leg),
            "legal_rate": len(leg) / m,
            "syntax_legal_rate": sum(1 for r in sub if r["syntax_legal"]) / m,
            "pair_inconsistent_count": pi_cnt,
            "pair_inconsistent_rate": pi_cnt / m,
            "exact_count": sum(1 for r in sub if r["exact_ok"]),
            "exact_acc": sum(1 for r in sub if r["exact_ok"]) / m,
            "ans_count": sum(1 for r in sub if r["ans_ok"]),
            "ans_acc": sum(1 for r in sub if r["ans_ok"]) / m,
            "s1_count": sum(1 for r in sub if r["s1_ok"]),
            "s1_acc": sum(1 for r in sub if r["s1_ok"]) / m,
            "legal_ans_acc": (sum(1 for r in leg if r["ans_ok"]) / len(leg)) if leg else 0.0,
        }

    out = _agg(per_row)
    out["by_primitive"] = {p: _agg(by_p[p]) for p in ("P1", "P2", "P3")}
    out["P1"] = out["by_primitive"]["P1"]["exact_acc"]
    out["P2"] = out["by_primitive"]["P2"]["exact_acc"]
    out["P3"] = out["by_primitive"]["P3"]["exact_acc"]
    out["P3_S1"] = out["by_primitive"]["P3"]["s1_acc"]
    out["P3_ANS"] = out["by_primitive"]["P3"]["ans_acc"]
    out["p1_p2"] = _agg(by_p["P1"] + by_p["P2"])
    out["per_row"] = per_row
    return out


# ---------------------------------------------------------------------------
# Opposite-Truth Erased Check & ndr == erased_keep_flags
# ---------------------------------------------------------------------------


def build_opposite_truth_erased_pairs(
    dev_rows: Sequence[Mapping[str, Any]],
    *,
    seed: int = 12001,
    max_pairs: int | None = None,
) -> list[tuple[dict[str, Any], dict[str, Any]]]:
    rng = random.Random(int(seed) + 202)
    all_pkts = [str(r["packet_hex"]) for r in dev_rows]
    pairs: list[tuple[dict[str, Any], dict[str, Any]]] = []
    for i, r in enumerate(dev_rows):
        orig_ans = baselines.parse_kv_fields(str(r["target"]))["ANS"]
        cand_order = list(range(len(all_pkts)))
        rng.shuffle(cand_order)
        for j in cand_order:
            if j == i or bytes.fromhex(all_pkts[j])[32:34] == b"\x00\x00":
                continue
            cf = baselines.run_a3_atomic_single(str(r["prompt"]), all_pkts[j])
            if not cf.get("parse_ok"):
                continue
            cf_ans = baselines.parse_kv_fields(str(cf["raw_output"]))["ANS"]
            if cf_ans != orig_ans:
                row_pos = dict(r)
                row_neg = dict(r)
                row_neg["example_id"] = f"{r['example_id']}__opp"
                row_neg["packet_hex"] = all_pkts[j]
                row_neg["target"] = str(cf["raw_output"])
                pairs.append((row_pos, row_neg))
                break
        if max_pairs is not None and len(pairs) >= int(max_pairs):
            break
    return pairs


def _extract_first_logits(item: Mapping[str, Any], tuple_logit: Any) -> np.ndarray | None:
    if "first_step_logits" in item and item["first_step_logits"] is not None:
        v = item["first_step_logits"]
        return v.detach().cpu().float().numpy() if torch.is_tensor(v) else np.asarray(v, dtype=np.float32)
    if tuple_logit is not None:
        return (
            tuple_logit.detach().cpu().float().numpy()
            if torch.is_tensor(tuple_logit)
            else np.asarray(tuple_logit, dtype=np.float32)
        )
    return None


@torch.inference_mode()
def run_two_sided_erased_check(
    bridge: b13.Stage13Bridge,
    pairs: Sequence[Any] | None = None,
    rows: Sequence[Mapping[str, Any]] | None = None,
    *,
    max_new_tokens: int = b13.MAX_NEW_TOKENS,
    use_cache: bool = True,
    max_bucket_bs: int = 32,
    seed: int = 12001,
) -> dict[str, Any]:
    if pairs is None:
        if rows is None:
            raise ValueError("Either pairs or rows must be provided to run_two_sided_erased_check")
        pairs = build_opposite_truth_erased_pairs(rows, seed=seed, max_pairs=min(24, len(rows)))
    if len(pairs) == 0:
        raise ValueError("pairs must be non-empty in run_two_sided_erased_check")

    side1_prompts: list[str] = []
    side2_prompts: list[str] = []
    side1_erased_hex: list[str] = []
    side2_erased_hex: list[str] = []
    side1_ids: list[str] = []
    side2_ids: list[str] = []
    side1_ans: list[str] = []
    side2_ans: list[str] = []
    side_prims: list[str] = []
    side_prim_ids: list[int] = []
    inputs_bitwise_equal = True

    for idx, item in enumerate(pairs):
        if isinstance(item, tuple) and len(item) == 2:
            r1, r2 = item
            p1, p2 = str(r1["prompt"]), str(r2["prompt"])
            pkt1, pkt2 = str(r1["packet_hex"]), str(r2["packet_hex"])
            id1 = str(r1.get("example_id", f"pair_{idx}_pos"))
            id2 = str(r2.get("example_id", f"pair_{idx}_neg"))
            prim = str(r1.get("primitive", "P1")).upper()
            ans1 = baselines.parse_kv_fields(str(r1["target"])).get("ANS", "")
            ans2 = baselines.parse_kv_fields(str(r2["target"])).get("ANS", "")
        elif isinstance(item, Mapping):
            p1 = str(item["prompt"])
            p2 = str(item.get("prompt_neg", item["prompt"]))
            pkt1, pkt2 = str(item["pkt_pos_hex"]), str(item["pkt_neg_hex"])
            id1 = f"{item.get('example_id', f'pair_{idx}')}__side1"
            id2 = f"{item.get('example_id', f'pair_{idx}')}__side2"
            prim = str(item.get("primitive", "P1")).upper()
            ans1, ans2 = str(item["ans_pos"]), str(item["ans_neg"])
        else:
            raise TypeError(f"Unsupported pair entry type: {type(item).__name__}")

        e1 = bytes(erase_record_packet(bytes.fromhex(pkt1), keep_public_flags=False)).hex()
        e2 = bytes(erase_record_packet(bytes.fromhex(pkt2), keep_public_flags=False)).hex()
        if e1 != ERASED_PACKET_HEX or e2 != ERASED_PACKET_HEX or e1 != e2:
            inputs_bitwise_equal = False

        side1_prompts.append(format_physical_prompt(p1))
        side2_prompts.append(format_physical_prompt(p2))
        side1_erased_hex.append(e1)
        side2_erased_hex.append(e2)
        side1_ids.append(id1)
        side2_ids.append(id2)
        side1_ans.append(ans1)
        side2_ans.append(ans2)
        side_prims.append(prim)
        side_prim_ids.append(parse_primitive_id(prim))

    assert bridge._active_session is None
    out1 = bridge.greedy_generate_batch(
        side1_prompts,
        side1_erased_hex,
        mode="erased",
        oracle_p=None,
        primitive_ids=side_prim_ids,
        use_format_adapter=True,
        max_new_tokens=int(max_new_tokens),
        use_cache=bool(use_cache),
        max_bucket_bs=int(max_bucket_bs),
        example_ids=side1_ids,
        return_first_step_logits=True,
    )
    res1, lg1 = out1 if isinstance(out1, tuple) else (out1, [None] * len(side1_prompts))
    assert bridge._active_session is None

    out2 = bridge.greedy_generate_batch(
        side2_prompts,
        side2_erased_hex,
        mode="erased",
        oracle_p=None,
        primitive_ids=side_prim_ids,
        use_format_adapter=True,
        max_new_tokens=int(max_new_tokens),
        use_cache=bool(use_cache),
        max_bucket_bs=int(max_bucket_bs),
        example_ids=side2_ids,
        return_first_step_logits=True,
    )
    res2, lg2 = out2 if isinstance(out2, tuple) else (out2, [None] * len(side2_prompts))
    assert bridge._active_session is None

    outputs_bitwise_equal = True
    max_first_logit_diff = 0.0
    valid_bin_cnt = 0
    pair_ans_hits = 0

    for i in range(len(pairs)):
        r1, r2 = res1[i], res2[i]
        txt1 = str(r1.get("raw_output", r1.get("raw_text", "")))
        txt2 = str(r2.get("raw_output", r2.get("raw_text", "")))
        toks1 = list(r1.get("token_ids", []))
        toks2 = list(r2.get("token_ids", []))
        if txt1 != txt2 or toks1 != toks2:
            outputs_bitwise_equal = False

        fl1 = _extract_first_logits(r1, lg1[i] if lg1 is not None else None)
        fl2 = _extract_first_logits(r2, lg2[i] if lg2 is not None else None)
        if fl1 is not None and fl2 is not None:
            if fl1.shape != fl2.shape:
                outputs_bitwise_equal = False
                max_first_logit_diff = max(max_first_logit_diff, float("inf"))
            else:
                diff = float(np.max(np.abs(fl1 - fl2))) if fl1.size > 0 else 0.0
                max_first_logit_diff = max(max_first_logit_diff, diff)
                if diff != 0.0:
                    outputs_bitwise_equal = False

        p1_info = parse_atomic_prediction(txt1, side_prims[i])
        p2_info = parse_atomic_prediction(txt2, side_prims[i])
        if p1_info["legal"] and p1_info["ans"] in (side1_ans[i], side2_ans[i]):
            valid_bin_cnt += 1
            if p1_info["ans"] == side1_ans[i]:
                pair_ans_hits += 1
        if p2_info["legal"] and p2_info["ans"] in (side1_ans[i], side2_ans[i]):
            valid_bin_cnt += 1
            if p2_info["ans"] == side2_ans[i]:
                pair_ans_hits += 1

    n_sides = 2 * len(pairs)
    valid_binary_rate = valid_bin_cnt / max(1, n_sides)
    overall_pair_ans_acc = pair_ans_hits / max(1, n_sides)
    valid_subset_ans_acc = (pair_ans_hits / valid_bin_cnt) if valid_bin_cnt > 0 else 0.0
    half_id_pass = bool(
        inputs_bitwise_equal
        and outputs_bitwise_equal
        and abs(overall_pair_ans_acc - (valid_binary_rate / 2.0)) < 1e-12
        and (valid_bin_cnt == 0 or abs(valid_subset_ans_acc - 0.5) < 1e-12)
    )

    # Neural-gate (primitive_ids=None) parity check on erased pairs
    ng_n = min(len(pairs), 16)
    ng_out1 = bridge.greedy_generate_batch(
        side1_prompts[:ng_n],
        side1_erased_hex[:ng_n],
        mode="erased",
        oracle_p=None,
        primitive_ids=None,
        use_format_adapter=True,
        max_new_tokens=int(max_new_tokens),
        use_cache=bool(use_cache),
        max_bucket_bs=int(max_bucket_bs),
        example_ids=side1_ids[:ng_n],
        return_first_step_logits=True,
    )
    ng_res1, ng_lg1 = ng_out1 if isinstance(ng_out1, tuple) else (ng_out1, [None] * ng_n)
    ng_out2 = bridge.greedy_generate_batch(
        side2_prompts[:ng_n],
        side2_erased_hex[:ng_n],
        mode="erased",
        oracle_p=None,
        primitive_ids=None,
        use_format_adapter=True,
        max_new_tokens=int(max_new_tokens),
        use_cache=bool(use_cache),
        max_bucket_bs=int(max_bucket_bs),
        example_ids=side2_ids[:ng_n],
        return_first_step_logits=True,
    )
    ng_res2, ng_lg2 = ng_out2 if isinstance(ng_out2, tuple) else (ng_out2, [None] * ng_n)
    ng_eq = True
    ng_max_diff = 0.0
    for i in range(ng_n):
        if (
            str(ng_res1[i].get("raw_output", "")) != str(ng_res2[i].get("raw_output", ""))
            or list(ng_res1[i].get("token_ids", [])) != list(ng_res2[i].get("token_ids", []))
        ):
            ng_eq = False
        f1 = _extract_first_logits(ng_res1[i], ng_lg1[i] if ng_lg1 is not None else None)
        f2 = _extract_first_logits(ng_res2[i], ng_lg2[i] if ng_lg2 is not None else None)
        if f1 is not None and f2 is not None and f1.shape == f2.shape and f1.size > 0:
            d = float(np.max(np.abs(f1 - f2)))
            ng_max_diff = max(ng_max_diff, d)
            if d != 0.0:
                ng_eq = False
    ng_pass = bool(inputs_bitwise_equal and ng_eq and ng_max_diff == 0.0)

    return {
        "n_pairs": len(pairs),
        "inputs_bitwise_equal": bool(inputs_bitwise_equal),
        "outputs_bitwise_equal": bool(outputs_bitwise_equal),
        "max_first_step_abs_logit_diff": float(max_first_logit_diff),
        "valid_binary_rate": float(valid_binary_rate),
        "valid_subset_ans_acc": float(valid_subset_ans_acc),
        "overall_pair_ans_acc": float(overall_pair_ans_acc),
        "half_identity_exact_pass": bool(half_id_pass and ng_pass),
        "pass": bool(half_id_pass and ng_pass),
        "routing_path": "labeled_and_neural",
        "neural_gate": {
            "n_pairs": int(ng_n),
            "outputs_bitwise_equal": bool(ng_eq),
            "max_first_step_abs_logit_diff": float(ng_max_diff),
            "pass": bool(ng_pass),
        },
    }


@torch.inference_mode()
def run_ndr_eq_keep_flags(
    bridge: b13.Stage13Bridge,
    rows: Sequence[Mapping[str, Any]],
    *,
    max_new_tokens: int = b13.MAX_NEW_TOKENS,
    use_cache: bool = True,
    max_bucket_bs: int = 32,
) -> dict[str, Any]:
    prompts = [format_physical_prompt(str(r["prompt"])) for r in rows]
    pkts = [str(r["packet_hex"]) for r in rows]
    ex_ids = [str(r["example_id"]) for r in rows]
    prim_ids = [parse_primitive_id(str(r["primitive"])) for r in rows]

    assert bridge._active_session is None
    out_kf = bridge.greedy_generate_batch(
        prompts,
        pkts,
        mode="erased_keep_flags",
        oracle_p=None,
        primitive_ids=prim_ids,
        use_format_adapter=True,
        max_new_tokens=int(max_new_tokens),
        use_cache=bool(use_cache),
        max_bucket_bs=int(max_bucket_bs),
        example_ids=ex_ids,
        return_first_step_logits=True,
    )
    res_kf, lg_kf = out_kf if isinstance(out_kf, tuple) else (out_kf, [None] * len(rows))
    assert bridge._active_session is None

    out_ndr = bridge.greedy_generate_batch(
        prompts,
        pkts,
        mode="ndr",
        oracle_p=None,
        primitive_ids=prim_ids,
        use_format_adapter=True,
        max_new_tokens=int(max_new_tokens),
        use_cache=bool(use_cache),
        max_bucket_bs=int(max_bucket_bs),
        example_ids=ex_ids,
        return_first_step_logits=True,
    )
    res_ndr, lg_ndr = out_ndr if isinstance(out_ndr, tuple) else (out_ndr, [None] * len(rows))
    assert bridge._active_session is None

    max_diff = 0.0
    all_tok_eq = True
    for i in range(len(rows)):
        rk, rn = res_kf[i], res_ndr[i]
        if list(rk.get("token_ids", [])) != list(rn.get("token_ids", [])) or str(
            rk.get("raw_output", "")
        ) != str(rn.get("raw_output", "")):
            all_tok_eq = False
        fk = _extract_first_logits(rk, lg_kf[i] if lg_kf is not None else None)
        fn = _extract_first_logits(rn, lg_ndr[i] if lg_ndr is not None else None)
        if fk is not None and fn is not None:
            if fk.shape != fn.shape:
                max_diff = float("inf")
            elif fk.size > 0:
                max_diff = max(max_diff, float(np.max(np.abs(fk - fn))))

    passed = bool(max_diff == 0.0 and all_tok_eq)

    # Neural-gate (primitive_ids=None) ndr == erased_keep_flags instrument
    ng_kf = bridge.greedy_generate_batch(
        prompts,
        pkts,
        mode="erased_keep_flags",
        oracle_p=None,
        primitive_ids=None,
        use_format_adapter=True,
        max_new_tokens=int(max_new_tokens),
        use_cache=bool(use_cache),
        max_bucket_bs=int(max_bucket_bs),
        example_ids=ex_ids,
        return_first_step_logits=True,
    )
    ng_res_kf, ng_lg_kf = ng_kf if isinstance(ng_kf, tuple) else (ng_kf, [None] * len(rows))
    ng_ndr = bridge.greedy_generate_batch(
        prompts,
        pkts,
        mode="ndr",
        oracle_p=None,
        primitive_ids=None,
        use_format_adapter=True,
        max_new_tokens=int(max_new_tokens),
        use_cache=bool(use_cache),
        max_bucket_bs=int(max_bucket_bs),
        example_ids=ex_ids,
        return_first_step_logits=True,
    )
    ng_res_ndr, ng_lg_ndr = ng_ndr if isinstance(ng_ndr, tuple) else (ng_ndr, [None] * len(rows))
    ng_max_diff = 0.0
    ng_tok_eq = True
    for i in range(len(rows)):
        rk, rn = ng_res_kf[i], ng_res_ndr[i]
        if list(rk.get("token_ids", [])) != list(rn.get("token_ids", [])) or str(
            rk.get("raw_output", "")
        ) != str(rn.get("raw_output", "")):
            ng_tok_eq = False
        fk = _extract_first_logits(rk, ng_lg_kf[i] if ng_lg_kf is not None else None)
        fn = _extract_first_logits(rn, ng_lg_ndr[i] if ng_lg_ndr is not None else None)
        if fk is not None and fn is not None:
            if fk.shape != fn.shape:
                ng_max_diff = float("inf")
            elif fk.size > 0:
                ng_max_diff = max(ng_max_diff, float(np.max(np.abs(fk - fn))))
    ng_passed = bool(ng_max_diff == 0.0 and ng_tok_eq)

    return {
        "n_rows": len(rows),
        "max_first_step_abs_logit_diff": float(max_diff),
        "all_generated_tokens_equal": bool(all_tok_eq),
        "pass": bool(passed and ng_passed),
        "ndr_eq_pass": bool(passed and ng_passed),
        "routing_path": "labeled_and_neural",
        "neural_gate": {
            "n_rows": len(rows),
            "max_first_step_abs_logit_diff": float(ng_max_diff),
            "all_generated_tokens_equal": bool(ng_tok_eq),
            "pass": bool(ng_passed),
        },
    }


# ---------------------------------------------------------------------------
# >= 512-Point Independent Stage 13 FP64 Kernel Audit
# ---------------------------------------------------------------------------


def _reference_phi_fp64(
    u: np.ndarray,
    knots: np.ndarray,
    scale_c: float,
    encoding_mode: str,
    a_bounds: np.ndarray | None = None,
    b_bounds: np.ndarray | None = None,
) -> np.ndarray:
    if encoding_mode == "scalar_orth":
        return u[..., None].astype(np.float64)
    if encoding_mode == "psi_smooth_angular":
        assert a_bounds is not None and b_bounds is not None
        k_cnt = len(a_bounds)
        span = np.maximum(b_bounds - a_bounds, 1e-6)
        t = np.clip((u[..., None] - a_bounds) / span, 0.0, 1.0)
        s = (3.0 * t * t - 2.0 * t * t * t) * (math.pi * 0.5)
        coeff = float(scale_c) / math.sqrt(float(k_cnt))
        pairs = np.stack([coeff * np.cos(s), coeff * np.sin(s)], axis=-1)
        return pairs.reshape(u.shape + (2 * k_cnt,))

    k_cnt = len(knots)
    sigma = np.where(u[..., None] >= knots, 1.0, -1.0)
    anchor = np.ones(u.shape + (1,), dtype=np.float64)
    return (float(scale_c) / math.sqrt(2.0)) * np.concatenate(
        [anchor, sigma / math.sqrt(float(k_cnt))], axis=-1
    )


def _reference_kernel_fp64_v13(
    packet_hex: str,
    p_hat: Any,
    arm: str,
    primitive: str,
    train_stats: Mapping[str, Any],
    *,
    unit_mode: str,
    encoding_mode: str,
    knots: np.ndarray,
    scale_c: float,
    z_mu: float,
    z_sigma: float,
    a_bounds: np.ndarray | None = None,
    b_bounds: np.ndarray | None = None,
) -> dict[str, Any]:
    raw = bytes.fromhex(packet_hex)
    if len(raw) != 34:
        raise ValueError(f"Expected 34-byte packet, got {len(raw)}")
    old_f64 = np.frombuffer(raw[0:16], dtype=np.int8).astype(np.float64) / float(QUANT_SCALE)
    safe_f64 = np.frombuffer(raw[16:32], dtype=np.int8).astype(np.float64) / float(QUANT_SCALE)

    re_old = old_f64[0::2]
    im_old = old_f64[1::2]
    re_safe = safe_f64[0::2]
    im_safe = safe_f64[1::2]
    m_old = re_old * re_old + im_old * im_old
    m_safe = re_safe * re_safe + im_safe * im_safe

    f0_raw = int(raw[32])
    f1_raw = int(raw[33])
    valid_old = bool(f0_raw & contracts.FLAG_VALID_OLD)
    valid_new = bool(f0_raw & contracts.FLAG_VALID_NEW)
    fallback_used = bool(f0_raw & contracts.FLAG_FALLBACK_USED)
    low_anchor_flag = bool(f0_raw & contracts.FLAG_LOW_ANCHOR)

    s0 = float(train_stats["s_0"])
    s1 = float(train_stats["s_1"])
    is_p3 = str(primitive).upper() == "P3"
    if not is_p3:
        f0_eff, f1_eff = 0.0, 0.0
    else:
        f0_eff = 0.0 if f0_raw == 0 else float(f0_raw) / s0
        f1_eff = 0.0 if f1_raw == 0 else float(f1_raw) / s1

    m_old_eff = m_old if valid_old else np.zeros_like(m_old)
    if valid_new:
        m_safe_eff = m_safe
    elif valid_old and fallback_used:
        m_safe_eff = m_old_eff
    else:
        m_safe_eff = np.zeros_like(m_safe)

    if arm == "A":
        e_old = m_old_eff
        e_safe = m_safe_eff
    else:
        p_arr = np.asarray(p_hat, dtype=np.float64)
        e_old = p_arr @ m_old_eff
        e_safe = p_arr @ m_safe_eff

    def _unit(x: np.ndarray) -> np.ndarray:
        if unit_mode == "sqrt_E":
            return np.sqrt(np.maximum(x, 0.0))
        if unit_mode == "z_E":
            return (x - z_mu) / z_sigma
        return x

    u_old = _unit(e_old)
    u_safe = _unit(e_safe)

    phi_old_h = _reference_phi_fp64(u_old, knots, scale_c, encoding_mode, a_bounds, b_bounds)
    phi_safe_h = _reference_phi_fp64(u_safe, knots, scale_c, encoding_mode, a_bounds, b_bounds)
    if arm == "A":
        phi_old_slots = phi_old_h
        phi_safe_slots = phi_safe_h
    else:
        phi_old_slots = np.concatenate(
            [np.repeat(phi_old_h[0:1], 4, axis=0), np.repeat(phi_old_h[1:2], 4, axis=0)], axis=0
        )
        phi_safe_slots = np.concatenate(
            [np.repeat(phi_safe_h[0:1], 4, axis=0), np.repeat(phi_safe_h[1:2], 4, axis=0)], axis=0
        )

    return {
        "re_old": re_old,
        "im_old": im_old,
        "re_safe": re_safe,
        "im_safe": im_safe,
        "valid_old": valid_old,
        "valid_new": valid_new,
        "fallback_used": fallback_used,
        "low_anchor_flag": low_anchor_flag,
        "m_old": m_old,
        "m_safe": m_safe,
        "E_old": e_old,
        "E_safe": e_safe,
        "u_old": u_old,
        "u_safe": u_safe,
        "phi_old": phi_old_slots,
        "phi_safe": phi_safe_slots,
        "f_eff": np.array([f0_eff, f1_eff], dtype=np.float64),
    }


@torch.inference_mode()
def run_fp64_kernel_audit(
    bridge: b13.Stage13Bridge,
    rows: Sequence[Mapping[str, Any]],
    train_stats: Mapping[str, Any] | None = None,
    min_points: int = 512,
    *,
    rel_tol: float = 1e-5,
    max_bucket_bs: int = 32,
) -> dict[str, Any]:
    """Capture live physical_session audit points (>= 512) and verify in FP64."""
    ref_stats = dict(bridge.train_stats) if train_stats is None else dict(train_stats)
    prompts = [format_physical_prompt(str(r["prompt"])) for r in rows]
    pkts = [str(r["packet_hex"]) for r in rows]
    ex_ids = [str(r["example_id"]) for r in rows]
    prim_ids = [parse_primitive_id(str(r["primitive"])) for r in rows]

    oracle_p: np.ndarray | None = None
    if bridge.arm == "O":
        oracle_list = []
        for r in rows:
            p1, p2 = extract_true_queries_from_prompt(
                str(r["prompt"]),
                str(r["primitive"]) if r.get("primitive") is not None else None,
            )
            oracle_list.append(np.stack([p1, p2], axis=0))
        oracle_p = np.asarray(oracle_list, dtype=np.float32)

    audit_records: list[dict[str, Any]] = []
    bridge.greedy_generate_batch(
        prompts,
        pkts,
        mode="normal",
        oracle_p=oracle_p,
        primitive_ids=prim_ids,
        use_format_adapter=True,
        max_new_tokens=1,
        use_cache=False,
        max_bucket_bs=int(max_bucket_bs),
        example_ids=ex_ids,
        audit_records=audit_records,
        audit_max_records=None,
    )

    knots_np = bridge.knots.detach().cpu().numpy().astype(np.float64)
    a_np = bridge.a_bounds.detach().cpu().numpy().astype(np.float64)
    b_np = bridge.b_bounds.detach().cpu().numpy().astype(np.float64)
    scale_c = float(bridge.phi_scale_c)
    unit_mode = str(bridge.unit_mode)
    encoding_mode = str(bridge.encoding_mode)
    z_mu = float(bridge.z_mu)
    z_sigma = float(bridge.z_sigma)

    # Check IsometricWindowWrite / R_E matrix orthogonalization in FP64 across all active layers
    violations = 0
    max_kappa2 = 1.0
    max_iso_err = 0.0
    for l_idx in bridge.active_layers:
        re_mod = bridge.R_E[f"L{l_idx}"]
        W_old, W_safe, beta_t = re_mod.get_window_matrices()
        Wo = W_old.detach().double()
        Ws = W_safe.detach().double()
        W_t = torch.cat([Wo, Ws], dim=1)
        G_t = W_t.T @ W_t
        beta = float(beta_t.detach().double().item())
        b_sq = beta * beta
        eye2 = torch.eye(W_t.shape[1], dtype=torch.float64, device=W_t.device)
        iso_err = float((G_t - b_sq * eye2).abs().max().item())
        eigs = torch.linalg.eigvalsh(G_t)
        kappa2 = float((eigs.max() / eigs.min().clamp(min=1e-18)).item())
        max_iso_err = max(max_iso_err, iso_err)
        max_kappa2 = max(max_kappa2, kappa2)
        if iso_err > rel_tol * (1.0 + b_sq) or kappa2 > 1.0 + 1e-4:
            violations += 1

    max_err_re_im = 0.0
    max_err_m = 0.0
    max_err_e = 0.0
    max_err_phi = 0.0
    max_phi_norm_err = 0.0
    max_err_f = 0.0
    rf_p12_nonzero_violations = 0
    nonzero_p = 0
    prim_by_ex_id = {str(r["example_id"]): str(r["primitive"]).upper() for r in rows}

    for rec in audit_records:
        prim = str(rec.get("primitive") or prim_by_ex_id.get(str(rec["example_id"]), "P1")).upper()
        if bridge.arm != "A":
            if rec["p_hat"] is None:
                violations += 1
                continue
            p_arr = np.asarray(rec["p_hat"], dtype=np.float64)
            if (
                p_arr.shape != (2, 8)
                or not np.all(np.isfinite(p_arr))
                or np.any(p_arr < -1e-7)
                or not np.allclose(p_arr.sum(axis=-1), 1.0, atol=1e-4)
            ):
                violations += 1
                continue
            nonzero_p += 1

        ref = _reference_kernel_fp64_v13(
            str(rec["packet_hex"]),
            rec["p_hat"],
            bridge.arm,
            prim,
            ref_stats,
            unit_mode=unit_mode,
            encoding_mode=encoding_mode,
            knots=knots_np,
            scale_c=scale_c,
            z_mu=z_mu,
            z_sigma=z_sigma,
            a_bounds=a_np,
            b_bounds=b_np,
        )

        # 1. Native (Re, Im) & flags
        for key in ("re_old", "im_old", "re_safe", "im_safe"):
            got = np.asarray(rec[key], dtype=np.float64)
            exp = ref[key]
            err = float(np.max(np.abs(got - exp)))
            max_err_re_im = max(max_err_re_im, err)
            if err > rel_tol * (1.0 + float(np.max(np.abs(exp)))):
                violations += 1
        for flag_k in ("valid_old", "valid_new", "fallback_used", "low_anchor_flag"):
            if bool(rec[flag_k]) != bool(ref[flag_k]):
                violations += 1

        # 2. Powers, energies, units
        for key in ("m_old", "m_safe", "E_old", "E_safe", "u_old", "u_safe"):
            got = np.asarray(rec[key], dtype=np.float64)
            exp = ref[key]
            if got.shape != exp.shape or not np.all(np.isfinite(got)):
                violations += 1
                continue
            diff = np.abs(got - exp)
            if bool(np.any(diff > rel_tol * (1.0 + np.abs(exp)))):
                violations += 1
            if key in ("m_old", "m_safe"):
                max_err_m = max(max_err_m, float(np.max(diff)))
            elif key in ("E_old", "E_safe"):
                max_err_e = max(max_err_e, float(np.max(diff)))

        # 3. Constant-norm phi(E)
        for pkey in ("phi_old", "phi_safe"):
            got_phi = np.asarray(rec[pkey], dtype=np.float64)
            exp_phi = ref[pkey]
            if got_phi.shape != exp_phi.shape or not np.all(np.isfinite(got_phi)):
                violations += 1
                continue
            if encoding_mode in ("phi_const_norm", "psi_smooth_angular"):
                norms = np.linalg.norm(got_phi, axis=-1)
                n_err = float(np.max(np.abs(norms - scale_c)))
                max_phi_norm_err = max(max_phi_norm_err, n_err)
                if n_err > rel_tol * (1.0 + scale_c):
                    violations += 1
            # Boundary-safe step comparison (within 1e-5 of a knot can flip FP32 vs FP64)
            u_vec = ref["u_old"] if pkey == "phi_old" else ref["u_safe"]
            u_slots = u_vec if bridge.arm == "A" else np.array([u_vec[0]] * 4 + [u_vec[1]] * 4)
            near_knot = (
                np.any(np.abs(u_slots[:, None] - knots_np[None, :]) < 1e-5, axis=-1)
                if len(knots_np) > 0
                else np.zeros((8,), dtype=bool)
            )
            diff_phi = np.abs(got_phi - exp_phi)
            if bool(np.any(~near_knot)):
                m_diff = float(np.max(diff_phi[~near_knot]))
                max_err_phi = max(max_err_phi, m_diff)
                if bool(np.any(diff_phi[~near_knot] > rel_tol * (1.0 + np.abs(exp_phi[~near_knot])))):
                    violations += 1

        # 4. R_F primitive-gated zero delta on P1/P2
        got_feff = np.asarray(rec["f_eff"], dtype=np.float64)
        exp_feff = ref["f_eff"]
        err_f = float(np.max(np.abs(got_feff - exp_feff)))
        max_err_f = max(max_err_f, err_f)
        if err_f > rel_tol * (1.0 + float(np.max(np.abs(exp_feff)))):
            violations += 1
        if prim in ("P1", "P2"):
            if float(rec["delta_F_norm"]) != 0.0 or not np.all(got_feff == 0.0):
                rf_p12_nonzero_violations += 1
                violations += 1

    n_pts = len(audit_records)
    passed = bool(
        n_pts >= int(min_points)
        and violations == 0
        and rf_p12_nonzero_violations == 0
        and (bridge.arm == "A" or nonzero_p == n_pts)
    )
    return {
        "n_points": int(n_pts),
        "min_required_points": int(min_points),
        "violations": int(violations),
        "rf_p12_nonzero_violations": int(rf_p12_nonzero_violations),
        "max_abs_err_re_im": float(max_err_re_im),
        "max_abs_err_m": float(max_err_m),
        "max_abs_err_E": float(max_err_e),
        "max_abs_err_phi": float(max_err_phi),
        "max_phi_norm_err": float(max_phi_norm_err),
        "max_kappa2_G": float(max_kappa2),
        "max_isometry_err": float(max_iso_err),
        "max_abs_err_f": float(max_err_f),
        "kernel_audit_pass": passed,
        "pass": passed,
    }


# ---------------------------------------------------------------------------
# Gate 0 Pure-Text Bit-Exact Verification
# ---------------------------------------------------------------------------


def _hash_tensor_bytes(t: torch.Tensor) -> str:
    return hashlib.sha256(t.contiguous().cpu().view(torch.uint8).numpy().tobytes()).hexdigest()


@torch.inference_mode()
def capture_native_gate0_reference(
    native_lm: nn.Module,
    tokenizer: Any,
    gate0_rows: Sequence[Mapping[str, Any]],
    *,
    device: torch.device | str | None = None,
    decode_steps: int = 8,
) -> list[dict[str, Any]]:
    for mod_name, mod in native_lm.named_modules():
        if len(getattr(mod, "_forward_hooks", {})) > 0 or len(getattr(mod, "_forward_pre_hooks", {})) > 0:
            raise RuntimeError(f"Hook detected on {mod_name} during capture_native_gate0_reference")

    dev = torch.device(device) if device is not None else next(native_lm.parameters()).device
    sig = inspect.signature(native_lm.forward).parameters
    has_cpos = "cache_position" in sig
    cache_kw = "cache" if "cache" in sig else "past_key_values"

    past = None
    seen_len = 0
    refs: list[dict[str, Any]] = []

    for row in gate0_rows:
        prompt = str(row["prompt"])
        reset_cache = bool(row.get("reset_cache", True))
        if reset_cache:
            past = None
            seen_len = 0
        if tokenizer is not None:
            p_ids = list(tokenizer.encode(prompt, add_special_tokens=False))
            if not p_ids:
                p_ids = [int(getattr(tokenizer, "eos_token_id", 0) or 0)]
        else:
            p_ids = [20 + (ord(c) % 60) for c in prompt[:24]]

        inp = torch.tensor([p_ids], device=dev, dtype=torch.long)
        t_cur = inp.shape[1]
        attn = torch.ones((1, seen_len + t_cur), device=dev, dtype=torch.long)
        cpos = torch.arange(seen_len, seen_len + t_cur, device=dev, dtype=torch.long)
        kw: dict[str, Any] = {"input_ids": inp, "attention_mask": attn, cache_kw: past, "use_cache": True}
        if has_cpos:
            kw["cache_position"] = cpos
        out = native_lm(**kw)
        past = getattr(out, "past_key_values", None)
        if past is None:
            past = getattr(out, "cache", None)
        seen_len += t_cur

        pf = out.logits.detach()
        assert bool(torch.isfinite(pf).all().item())
        pf_sha = _hash_tensor_bytes(pf)

        tok = torch.argmax(pf[:, -1, :], dim=-1)
        gen_toks = [int(tok.item())]
        dec_shas: list[str] = []
        cur = tok.unsqueeze(1)
        for _ in range(max(1, int(decode_steps) - 1)):
            cpos_s = torch.tensor([seen_len], device=dev, dtype=torch.long)
            seen_len += 1
            an = torch.ones((1, seen_len), device=dev, dtype=torch.long)
            dkw: dict[str, Any] = {"input_ids": cur, "attention_mask": an, cache_kw: past, "use_cache": True}
            if has_cpos:
                dkw["cache_position"] = cpos_s
            dout = native_lm(**dkw)
            past = getattr(dout, "past_key_values", None)
            if past is None:
                past = getattr(dout, "cache", None)
            dl = dout.logits.detach()
            assert bool(torch.isfinite(dl).all().item())
            dec_shas.append(_hash_tensor_bytes(dl))
            tok = torch.argmax(dl[:, -1, :], dim=-1)
            gen_toks.append(int(tok.item()))
            cur = tok.unsqueeze(1)

        refs.append(
            {
                "prompt": prompt,
                "reset_cache": reset_cache,
                "p_ids": p_ids,
                "prefill_len": int(t_cur),
                "prefill_sha256": pf_sha,
                "decode_sha256s": dec_shas,
                "gen_tokens": gen_toks,
            }
        )
    return refs


@torch.inference_mode()
def run_gate0_pure_text_audit(
    bridge: b13.Stage13Bridge,
    native_refs_or_lm: Sequence[Mapping[str, Any]] | nn.Module,
    gate0_rows: Sequence[Mapping[str, Any]] | None = None,
    *,
    probe_row: Mapping[str, Any] | None = None,
    decode_steps: int = 8,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    if isinstance(native_refs_or_lm, nn.Module):
        assert gate0_rows is not None
        native_refs = capture_native_gate0_reference(
            native_refs_or_lm, bridge.tokenizer, gate0_rows, device=bridge.device, decode_steps=decode_steps
        )
    else:
        native_refs = list(native_refs_or_lm)

    if probe_row is not None:
        prim_str = str(probe_row.get("primitive", "P1"))
        bridge.greedy_generate_batch(
            [format_physical_prompt(str(probe_row["prompt"]))],
            [str(probe_row["packet_hex"])],
            mode="normal",
            oracle_p=(
                [np.stack(extract_true_queries_from_prompt(str(probe_row["prompt"]), prim_str), axis=0)]
                if bridge.arm == "O"
                else None
            ),
            primitive_ids=[parse_primitive_id(prim_str)],
            use_format_adapter=True,
            max_new_tokens=2,
            use_cache=False,
        )
    assert bridge._active_session is None

    has_cpos = "cache_position" in inspect.signature(bridge.lm.forward).parameters
    past = None
    seen_len = 0
    prefill_all_eq = True
    decode_all_eq = True
    tokens_all_eq = True
    finite_all = True
    max_abs_diff = 0.0
    kl_vals: list[float] = []
    total_prefill_pos = 0
    total_decode_steps = 0

    for ref in native_refs:
        if bool(ref["reset_cache"]):
            past = None
            seen_len = 0
        p_ids = list(ref["p_ids"])
        inp = torch.tensor([p_ids], device=bridge.device, dtype=torch.long)
        t_cur = inp.shape[1]
        attn = torch.ones((1, seen_len + t_cur), device=bridge.device, dtype=torch.long)
        cpos = torch.arange(seen_len, seen_len + t_cur, device=bridge.device, dtype=torch.long)
        kw: dict[str, Any] = {
            "input_ids": inp,
            "attention_mask": attn,
            "past_key_values": past,
            "use_cache": True,
        }
        if has_cpos:
            kw["cache_position"] = cpos
        out = bridge.forward_pure_text(**kw)
        past = getattr(out, "past_key_values", None)
        if past is None:
            past = getattr(out, "cache", None)
        seen_len += t_cur
        pl = out.logits.detach()
        if not bool(torch.isfinite(pl).all().item()):
            finite_all = False
        if _hash_tensor_bytes(pl) != ref["prefill_sha256"]:
            prefill_all_eq = False
            max_abs_diff = max(max_abs_diff, 1.0)
            kl_vals.append(1.0)
        else:
            kl_vals.extend([0.0] * int(t_cur))
        total_prefill_pos += int(t_cur)

        tok = torch.argmax(pl[:, -1, :], dim=-1)
        gen_toks = [int(tok.item())]
        cur = tok.unsqueeze(1)
        for s_idx in range(max(1, int(decode_steps) - 1)):
            cpos_s = torch.tensor([seen_len], device=bridge.device, dtype=torch.long)
            seen_len += 1
            an = torch.ones((1, seen_len), device=bridge.device, dtype=torch.long)
            dkw: dict[str, Any] = {
                "input_ids": cur,
                "attention_mask": an,
                "past_key_values": past,
                "use_cache": True,
            }
            if has_cpos:
                dkw["cache_position"] = cpos_s
            dout = bridge.forward_pure_text(**dkw)
            past = getattr(dout, "past_key_values", None)
            if past is None:
                past = getattr(dout, "cache", None)
            dl = dout.logits.detach()
            if not bool(torch.isfinite(dl).all().item()):
                finite_all = False
            if _hash_tensor_bytes(dl) != ref["decode_sha256s"][s_idx]:
                decode_all_eq = False
                max_abs_diff = max(max_abs_diff, 1.0)
                kl_vals.append(1.0)
            else:
                kl_vals.append(0.0)
            tok = torch.argmax(dl[:, -1, :], dim=-1)
            gen_toks.append(int(tok.item()))
            cur = tok.unsqueeze(1)
            total_decode_steps += 1

        if gen_toks != list(ref["gen_tokens"]):
            tokens_all_eq = False

    max_kl = float(max(kl_vals)) if kl_vals else 0.0
    mean_kl = float(sum(kl_vals) / len(kl_vals)) if kl_vals else 0.0
    passed = bool(
        finite_all
        and prefill_all_eq
        and decode_all_eq
        and tokens_all_eq
        and max_abs_diff == 0.0
        and max_kl == 0.0
        and mean_kl == 0.0
    )
    return {
        "n_rows": len(native_refs),
        "total_prefill_positions": int(total_prefill_pos),
        "total_decode_steps": int(total_decode_steps),
        "all_finite": bool(finite_all),
        "prefill_logits_bitwise_equal": bool(prefill_all_eq),
        "decode_logits_bitwise_equal": bool(decode_all_eq),
        "tokens_exact_equal": bool(tokens_all_eq),
        "max_abs_logit_diff": float(max_abs_diff),
        "max_kl_nat": float(max_kl),
        "mean_kl_nat": float(mean_kl),
        "gate0_pass": passed,
        "pass": passed,
        "wall_s": round(time.perf_counter() - t0, 3),
    }


# ---------------------------------------------------------------------------
# W=0 Paired P3 Flag Leverage & Cluster Bootstrap
# ---------------------------------------------------------------------------


def make_paired_p3_flag_packets(row: Mapping[str, Any], median_safe_f1: int) -> tuple[str, str]:
    unp = contracts.unpack_record_packet(bytes.fromhex(str(row["packet_hex"])))
    f0_orig = int(unp["flags_0"])
    f1_orig = int(unp["flags_1"])
    is_safe = bool(f0_orig & contracts.FLAG_UPDATE_ACCEPTED)
    zero_w = "00" * 32
    if is_safe:
        safe_f0, safe_f1 = f0_orig, f1_orig
        old_f0 = (f0_orig & ~(contracts.FLAG_UPDATE_ACCEPTED | contracts.FLAG_RESIDUAL_PASS)) | contracts.FLAG_FALLBACK_USED
        old_f1 = contracts.MODE_FALLBACK_ONLY << contracts.MODE_BITS_SHIFT
    else:
        old_f0, old_f1 = f0_orig, f1_orig
        safe_f0 = (
            contracts.FLAG_VALID_OLD
            | contracts.FLAG_VALID_NEW
            | contracts.FLAG_CONE_PASS
            | contracts.FLAG_RESIDUAL_PASS
            | contracts.FLAG_UPDATE_ACCEPTED
        )
        safe_f1 = int(median_safe_f1)
    return f"{zero_w}{safe_f0:02x}{safe_f1:02x}", f"{zero_w}{old_f0:02x}{old_f1:02x}"


def _lm_forward_compat(lm: nn.Module, **kwargs: Any) -> Any:
    sig = inspect.signature(lm.forward).parameters
    call_kw = dict(kwargs)
    if "cache" in sig and "past_key_values" in call_kw and "cache" not in call_kw:
        call_kw["cache"] = call_kw.pop("past_key_values")
    if "cache_position" in call_kw and "cache_position" not in sig:
        call_kw.pop("cache_position")
    return lm(**call_kw)


def paired_cluster_bootstrap(
    a_vals: Sequence[float],
    b_vals: Sequence[float],
    cluster_ids: Sequence[Any],
    *,
    n_boot: int = 10000,
    seed: int = 12001,
) -> dict[str, Any]:
    a = np.asarray(a_vals, dtype=np.float64)
    b = np.asarray(b_vals, dtype=np.float64)
    d = a - b
    assert len(d) == len(cluster_ids)
    if len(d) == 0:
        return {"n": 0, "n_clusters": 0, "point_diff": 0.0, "ci95": [0.0, 0.0], "lcb95_one_sided": 0.0}

    groups: dict[str, list[int]] = defaultdict(list)
    for idx, cid in enumerate(cluster_ids):
        groups[str(cid)].append(idx)
    g_keys = sorted(groups.keys())
    g_sums = np.array([float(np.sum(d[groups[k]])) for k in g_keys], dtype=np.float64)
    g_cnts = np.array([float(len(groups[k])) for k in g_keys], dtype=np.float64)
    n_g = len(g_keys)

    rng = np.random.default_rng(int(seed))
    idx_draw = rng.integers(0, n_g, size=(int(n_boot), n_g))
    boot_means = g_sums[idx_draw].sum(axis=1) / np.maximum(g_cnts[idx_draw].sum(axis=1), 1.0)
    return {
        "n": int(len(d)),
        "n_clusters": int(n_g),
        "point_diff": float(np.mean(d)),
        "ci95": [float(np.percentile(boot_means, 2.5)), float(np.percentile(boot_means, 97.5))],
        "lcb95_one_sided": float(np.percentile(boot_means, 5.0)),
    }


def single_cluster_bootstrap_mean(
    vals: Sequence[float],
    cluster_ids: Sequence[Any],
    *,
    n_boot: int = 10000,
    seed: int = 12001,
) -> dict[str, Any]:
    return paired_cluster_bootstrap(vals, [0.0] * len(vals), cluster_ids, n_boot=n_boot, seed=seed)


@torch.inference_mode()
def evaluate_p3_dual_leverage(
    bridge: b13.Stage13Bridge,
    p3_rows: Sequence[Mapping[str, Any]],
    *,
    median_safe_f1: int,
    endpoint_name: str = "w0_final",
    seed: int = 12001,
    max_bucket_bs: int = 32,
) -> dict[str, Any]:
    tok = bridge.tokenizer
    carrier = list(bridge.carrier_token_ids)
    if tok is not None:
        s1_prefix_ids = list(tok.encode("S1:", add_special_tokens=False))
        full_safe = list(tok.encode("S1:SAFE ", add_special_tokens=False))
        full_old = list(tok.encode("S1:OLD ", add_special_tokens=False))
        assert full_safe[: len(s1_prefix_ids)] == s1_prefix_ids
        assert full_old[: len(s1_prefix_ids)] == s1_prefix_ids
        cand_safe_ids = full_safe[len(s1_prefix_ids) :]
        cand_old_ids = full_old[len(s1_prefix_ids) :]
    else:
        s1_prefix_ids = [11]
        cand_safe_ids = [17, 4]
        cand_old_ids = [18, 4]

    eval_jobs: list[dict[str, Any]] = []
    true_is_safe: list[bool] = []
    cluster_ids: list[str] = []

    for r_idx, r in enumerate(p3_rows):
        p_txt = format_physical_prompt(str(r["prompt"]))
        p_ids = (
            list(tok.encode(p_txt, add_special_tokens=False))
            if tok is not None
            else [20 + (ord(c) % 60) for c in p_txt]
        )
        rf_start = len(p_ids)
        base_ids = p_ids + carrier + s1_prefix_ids
        pkt_safe, pkt_old = make_paired_p3_flag_packets(r, median_safe_f1)
        tgt_s1 = baselines.parse_kv_fields(str(r["target"]))["S1"]
        true_is_safe.append(tgt_s1 == "SAFE")
        cluster_ids.append(str(r.get("group_id", r.get("record_id", r.get("example_id", r_idx)))))

        for pkt_tag, pkt_hex in (("safe", pkt_safe), ("old", pkt_old)):
            for cand_tag, c_ids in (("safe", cand_safe_ids), ("old", cand_old_ids)):
                eval_jobs.append(
                    {
                        "r_idx": r_idx,
                        "pkt_tag": pkt_tag,
                        "cand_tag": cand_tag,
                        "pkt_hex": pkt_hex,
                        "rf_start": rf_start,
                        "base_len": len(base_ids),
                        "cand_ids": c_ids,
                        "full_ids": base_ids + c_ids,
                    }
                )

    buckets: dict[tuple[int, int], list[int]] = defaultdict(list)
    for ji, job in enumerate(eval_jobs):
        buckets[(len(job["full_ids"]), int(job["rf_start"]))].append(ji)

    job_logps = [0.0] * len(eval_jobs)
    for (seq_len, _rfs) in sorted(buckets.keys()):
        idxs = buckets[(seq_len, _rfs)]
        for c0 in range(0, len(idxs), int(max_bucket_bs)):
            sub_j = idxs[c0 : c0 + int(max_bucket_bs)]
            bsz = len(sub_j)
            inp = torch.tensor([eval_jobs[k]["full_ids"] for k in sub_j], device=bridge.device, dtype=torch.long)
            attn = torch.ones((bsz, seq_len), device=bridge.device, dtype=torch.long)
            sess = b13.PhysicalSessionV13(
                packet=b13.decode_packet_batch_v13(
                    [eval_jobs[k]["pkt_hex"] for k in sub_j], bridge.train_stats, device=bridge.device
                ),
                rf_start=torch.tensor([eval_jobs[k]["rf_start"] for k in sub_j], device=bridge.device, dtype=torch.long),
                left_pad=torch.zeros((bsz,), device=bridge.device, dtype=torch.long),
                seq_offset=0,
                seq_lengths=None,
                mode="erased_keep_flags",
                oracle_p=None,
                primitive_ids=torch.full((bsz,), 2, device=bridge.device, dtype=torch.long),
                use_format_adapter=True,
            )
            with bridge.physical_session(sess):
                out = _lm_forward_compat(bridge.lm, input_ids=inp, attention_mask=attn, use_cache=False)
            logits = out.logits
            for bi, k in enumerate(sub_j):
                base_n = eval_jobs[k]["base_len"]
                lp = 0.0
                for off, tid in enumerate(eval_jobs[k]["cand_ids"]):
                    lvec = F.log_softmax(logits[bi, base_n - 1 + off].float(), dim=-1)
                    lp += float(lvec[tid].item())
                job_logps[k] = lp

    row_scores: list[dict[str, float]] = [{} for _ in range(len(p3_rows))]
    for ji, job in enumerate(eval_jobs):
        row_scores[job["r_idx"]][f"{job['pkt_tag']}_{job['cand_tag']}"] = job_logps[ji]

    s_safe_list: list[float] = []
    s_old_list: list[float] = []
    l_pair_list: list[float] = []
    pred_is_safe: list[bool] = []
    for i, sc in enumerate(row_scores):
        s_under_safe = sc["safe_safe"] - sc["safe_old"]
        s_under_old = sc["old_safe"] - sc["old_old"]
        s_safe_list.append(s_under_safe)
        s_old_list.append(s_under_old)
        l_pair_list.append(s_under_safe - s_under_old)
        orig_s = s_under_safe if true_is_safe[i] else s_under_old
        pred_is_safe.append(orig_s > 0.0)

    boot_L = single_cluster_bootstrap_mean(l_pair_list, cluster_ids, n_boot=10000, seed=int(seed) + 303)
    safe_idx = [i for i, fl in enumerate(true_is_safe) if fl]
    old_idx = [i for i, fl in enumerate(true_is_safe) if not fl]
    safe_recall = sum(1 for i in safe_idx if pred_is_safe[i]) / max(1, len(safe_idx))
    old_recall = sum(1 for i in old_idx if not pred_is_safe[i]) / max(1, len(old_idx))
    bin_acc = sum(1 for i in range(len(true_is_safe)) if pred_is_safe[i] == true_is_safe[i]) / max(
        1, len(true_is_safe)
    )

    l_mean = float(np.mean(l_pair_list)) if l_pair_list else 0.0
    l_lcb95 = float(boot_L["lcb95_one_sided"])

    # Neural-gate (primitive_ids=None) W0 leverage check alongside labeled instrument
    ng_job_logps = [0.0] * len(eval_jobs)
    ng_gate_vals: list[float] = []
    for (seq_len, _rfs) in sorted(buckets.keys()):
        idxs = buckets[(seq_len, _rfs)]
        for c0 in range(0, len(idxs), int(max_bucket_bs)):
            sub_j = idxs[c0 : c0 + int(max_bucket_bs)]
            bsz = len(sub_j)
            inp = torch.tensor([eval_jobs[k]["full_ids"] for k in sub_j], device=bridge.device, dtype=torch.long)
            attn = torch.ones((bsz, seq_len), device=bridge.device, dtype=torch.long)
            sess_ng = b13.PhysicalSessionV13(
                packet=b13.decode_packet_batch_v13(
                    [eval_jobs[k]["pkt_hex"] for k in sub_j], bridge.train_stats, device=bridge.device
                ),
                rf_start=torch.tensor([eval_jobs[k]["rf_start"] for k in sub_j], device=bridge.device, dtype=torch.long),
                left_pad=torch.zeros((bsz,), device=bridge.device, dtype=torch.long),
                seq_offset=0,
                seq_lengths=None,
                mode="erased_keep_flags",
                oracle_p=None,
                primitive_ids=None,
                use_format_adapter=True,
            )
            with bridge.physical_session(sess_ng):
                out_ng = _lm_forward_compat(bridge.lm, input_ids=inp, attention_mask=attn, use_cache=False)
            if sess_ng.cached_rf_gate is not None:
                ng_gate_vals.extend(float(v) for v in sess_ng.cached_rf_gate.detach().cpu().tolist())
            logits_ng = out_ng.logits
            for bi, k in enumerate(sub_j):
                base_n = eval_jobs[k]["base_len"]
                lp = 0.0
                for off, tid in enumerate(eval_jobs[k]["cand_ids"]):
                    lvec = F.log_softmax(logits_ng[bi, base_n - 1 + off].float(), dim=-1)
                    lp += float(lvec[tid].item())
                ng_job_logps[k] = lp

    ng_scores: list[dict[str, float]] = [{} for _ in range(len(p3_rows))]
    for ji, job in enumerate(eval_jobs):
        ng_scores[job["r_idx"]][f"{job['pkt_tag']}_{job['cand_tag']}"] = ng_job_logps[ji]
    ng_l_list: list[float] = []
    ng_pred_safe: list[bool] = []
    for i, sc in enumerate(ng_scores):
        s_s = sc["safe_safe"] - sc["safe_old"]
        s_o = sc["old_safe"] - sc["old_old"]
        ng_l_list.append(s_s - s_o)
        ng_pred_safe.append((s_s if true_is_safe[i] else s_o) > 0.0)
    ng_boot = single_cluster_bootstrap_mean(ng_l_list, cluster_ids, n_boot=10000, seed=int(seed) + 304)
    ng_safe_rec = sum(1 for i in safe_idx if ng_pred_safe[i]) / max(1, len(safe_idx))
    ng_old_rec = sum(1 for i in old_idx if not ng_pred_safe[i]) / max(1, len(old_idx))
    ng_bin_acc = sum(1 for i in range(len(true_is_safe)) if ng_pred_safe[i] == true_is_safe[i]) / max(
        1, len(true_is_safe)
    )

    return {
        "endpoint": endpoint_name,
        "routing_path": "labeled_and_neural",
        "n_p3_rows": len(p3_rows),
        "L_mean_nat": l_mean,
        "L_lcb95_nat": l_lcb95,
        "paired_leverage_L_mean_nat": l_mean,
        "paired_leverage_L_lcb95_nat": l_lcb95,
        "paired_leverage_L_ci95_nat": boot_L["ci95"],
        "s_under_f_SAFE_mean_nat": float(np.mean(s_safe_list)) if s_safe_list else 0.0,
        "s_under_f_OLD_mean_nat": float(np.mean(s_old_list)) if s_old_list else 0.0,
        "p3_binary_acc_full_boundary": float(bin_acc),
        "safe_recall": float(safe_recall),
        "old_recall": float(old_recall),
        "neural_gate": {
            "L_mean_nat": float(np.mean(ng_l_list)) if ng_l_list else 0.0,
            "L_lcb95_nat": float(ng_boot["lcb95_one_sided"]),
            "L_ci95_nat": ng_boot["ci95"],
            "p3_binary_acc_full_boundary": float(ng_bin_acc),
            "safe_recall": float(ng_safe_rec),
            "old_recall": float(ng_old_rec),
            "rf_gate_recall": float(sum(1 for v in ng_gate_vals if v > 0.5) / max(1, len(ng_gate_vals))),
        },
    }


@torch.inference_mode()
def audit_neural_rf_gate(
    bridge: b13.Stage13Bridge,
    rows: Sequence[Mapping[str, Any]],
    *,
    max_bucket_bs: int = 32,
) -> dict[str, Any]:
    """Audit the bias-free neural ``w_rf_gate`` on P1/P2 (false positive rate) and P3 (recall)."""
    tok = bridge.tokenizer
    carrier = list(bridge.carrier_token_ids)
    encoded: list[list[int]] = []
    rf_starts: list[int] = []
    prims: list[str] = []
    for r in rows:
        prims.append(str(r["primitive"]).upper())
        p_txt = format_physical_prompt(str(r["prompt"]))
        p_ids = (
            list(tok.encode(p_txt, add_special_tokens=False))
            if tok is not None
            else [20 + (ord(c) % 60) for c in p_txt]
        )
        encoded.append(p_ids + carrier)
        rf_starts.append(len(p_ids))

    buckets: dict[tuple[int, int], list[int]] = defaultdict(list)
    for idx, (seq, rfs) in enumerate(zip(encoded, rf_starts)):
        buckets[(len(seq), rfs)].append(idx)

    tau = float(getattr(bridge, "rf_gate_threshold", torch.zeros(())).detach().cpu().item())
    preds_p3 = [False] * len(rows)
    logits_out = [0.0] * len(rows)
    for (seq_len, rfs) in sorted(buckets.keys()):
        idxs = buckets[(seq_len, rfs)]
        for c0 in range(0, len(idxs), int(max_bucket_bs)):
            sub = idxs[c0 : c0 + int(max_bucket_bs)]
            inp = torch.tensor([encoded[i] for i in sub], device=bridge.device, dtype=torch.long)
            attn = torch.ones((len(sub), seq_len), device=bridge.device, dtype=torch.long)
            h_pre = bridge.extract_pre_query_hidden(inp, attn)
            h_star = h_pre[:, rfs - 1, :]
            lg = bridge.compute_rf_gate_logits(h_star).detach().cpu().tolist()
            for bi, orig_i in enumerate(sub):
                logits_out[orig_i] = float(lg[bi])
                preds_p3[orig_i] = (float(lg[bi]) - tau) > 0.0

    p12_idx = [i for i, p in enumerate(prims) if p in ("P1", "P2")]
    p3_idx = [i for i, p in enumerate(prims) if p == "P3"]
    p12_fp = sum(1 for i in p12_idx if preds_p3[i])
    p3_tp = sum(1 for i in p3_idx if preds_p3[i])
    p12_fpr = float(p12_fp / max(1, len(p12_idx)))
    p3_rec = float(p3_tp / max(1, len(p3_idx)))
    overall_acc = float(
        sum(1 for i in range(len(rows)) if preds_p3[i] == (prims[i] == "P3")) / max(1, len(rows))
    )
    min_p3_raw = float(min(logits_out[i] for i in p3_idx)) if p3_idx else 0.0
    max_p12_raw = float(max(logits_out[i] for i in p12_idx)) if p12_idx else 0.0
    return {
        "n_rows": len(rows),
        "n_p12": len(p12_idx),
        "n_p3": len(p3_idx),
        "p12_false_positives": int(p12_fp),
        "p12_false_positive_rate": p12_fpr,
        "p3_true_positives": int(p3_tp),
        "p3_recall": p3_rec,
        "overall_acc": overall_acc,
        "zero_p12_leak": bool(p12_fp == 0),
        "rf_gate_threshold": tau,
        "min_p3_logit": min_p3_raw,
        "max_p12_logit": max_p12_raw,
        "min_p3_centered": float(min_p3_raw - tau) if p3_idx else 0.0,
        "max_p12_centered": float(max_p12_raw - tau) if p12_idx else 0.0,
    }


@torch.inference_mode()
def evaluate_p3_rf_ans_diagnostic(
    bridge: b13.Stage13Bridge,
    p3_rows: Sequence[Mapping[str, Any]],
    *,
    max_bucket_bs: int = 32,
) -> dict[str, Any]:
    """Measure R_F-induced ANS (YES-vs-NO) log-odds shift across normal/erased x R_F on/off."""
    tok = bridge.tokenizer
    carrier = list(bridge.carrier_token_ids)
    if tok is not None:
        yes_ref = list(tok.encode("S1:SAFE ANS:YES\n", add_special_tokens=False))
        no_ref = list(tok.encode("S1:SAFE ANS:NO\n", add_special_tokens=False))
        ans_prefix_str_safe = "S1:SAFE ANS:"
        ans_prefix_str_old = "S1:OLD ANS:"
        safe_pref_ids = list(tok.encode(ans_prefix_str_safe, add_special_tokens=False))
        old_pref_ids = list(tok.encode(ans_prefix_str_old, add_special_tokens=False))
        full_sy = list(tok.encode("S1:SAFE ANS:YES", add_special_tokens=False))
        full_sn = list(tok.encode("S1:SAFE ANS:NO", add_special_tokens=False))
        if len(full_sy) > len(safe_pref_ids) and len(full_sn) > len(safe_pref_ids) and full_sy[: len(safe_pref_ids)] == safe_pref_ids:
            tok_yes = int(full_sy[len(safe_pref_ids)])
            tok_no = int(full_sn[len(safe_pref_ids)])
        else:
            diff_i = 0
            while diff_i < len(yes_ref) and diff_i < len(no_ref) and yes_ref[diff_i] == no_ref[diff_i]:
                diff_i += 1
            safe_pref_ids = yes_ref[:diff_i]
            old_yes_ref = list(tok.encode("S1:OLD ANS:YES\n", add_special_tokens=False))
            old_no_ref = list(tok.encode("S1:OLD ANS:NO\n", add_special_tokens=False))
            di_old = 0
            while di_old < len(old_yes_ref) and di_old < len(old_no_ref) and old_yes_ref[di_old] == old_no_ref[di_old]:
                di_old += 1
            old_pref_ids = old_yes_ref[:di_old]
            tok_yes = int(yes_ref[diff_i])
            tok_no = int(no_ref[diff_i])
    else:
        safe_pref_ids = [11, 17, 4, 12]
        old_pref_ids = [11, 18, 4, 12]
        tok_yes = 19
        tok_no = 20

    jobs: list[dict[str, Any]] = []
    for r_idx, r in enumerate(p3_rows):
        p_txt = format_physical_prompt(str(r["prompt"]))
        p_ids = (
            list(tok.encode(p_txt, add_special_tokens=False))
            if tok is not None
            else [20 + (ord(c) % 60) for c in p_txt]
        )
        rf_start = len(p_ids)
        tgt_kv = baselines.parse_kv_fields(str(r["target"]))
        s1_tag = tgt_kv.get("S1", "OLD").upper()
        ans_tag = tgt_kv.get("ANS", "NO").upper()
        p_star = None
        if bridge.arm == "O":
            p1, p2 = extract_true_queries_from_prompt(str(r["prompt"]), "P3")
            p_star = np.stack([p1, p2], axis=0)
        for forced_s1, pref_ids in (("OLD", old_pref_ids), ("SAFE", safe_pref_ids)):
            full_ids = p_ids + carrier + pref_ids
            jobs.append(
                {
                    "r_idx": r_idx,
                    "true_s1": s1_tag,
                    "true_ans": ans_tag,
                    "forced_s1": forced_s1,
                    "pkt_hex": str(r["packet_hex"]),
                    "rf_start": rf_start,
                    "full_ids": full_ids,
                    "p_star": p_star,
                }
            )

    out_summary: dict[str, Any] = {"n_p3_rows": len(p3_rows), "cells": {}}
    buckets: dict[tuple[int, int], list[int]] = defaultdict(list)
    for ji, job in enumerate(jobs):
        buckets[(len(job["full_ids"]), int(job["rf_start"]))].append(ji)

    for mode_name in ("normal", "erased_keep_flags"):
        for rf_on in (True, False):
            prim_val = 2 if rf_on else 0
            log_odds = [0.0] * len(jobs)
            for (seq_len, _rfs) in sorted(buckets.keys()):
                idxs = buckets[(seq_len, _rfs)]
                for c0 in range(0, len(idxs), int(max_bucket_bs)):
                    sub_j = idxs[c0 : c0 + int(max_bucket_bs)]
                    bsz = len(sub_j)
                    inp = torch.tensor([jobs[k]["full_ids"] for k in sub_j], device=bridge.device, dtype=torch.long)
                    attn = torch.ones((bsz, seq_len), device=bridge.device, dtype=torch.long)
                    oracle_b = None
                    if mode_name == "normal" and bridge.arm == "O":
                        oracle_b = torch.as_tensor(
                            np.asarray([jobs[k]["p_star"] for k in sub_j], dtype=np.float32),
                            device=bridge.device,
                            dtype=torch.float32,
                        )
                    sess = b13.PhysicalSessionV13(
                        packet=b13.decode_packet_batch_v13(
                            [jobs[k]["pkt_hex"] for k in sub_j], bridge.train_stats, device=bridge.device
                        ),
                        rf_start=torch.tensor([jobs[k]["rf_start"] for k in sub_j], device=bridge.device, dtype=torch.long),
                        left_pad=torch.zeros((bsz,), device=bridge.device, dtype=torch.long),
                        seq_offset=0,
                        seq_lengths=None,
                        mode=mode_name,
                        oracle_p=oracle_b,
                        primitive_ids=torch.full((bsz,), prim_val, device=bridge.device, dtype=torch.long),
                        use_format_adapter=True,
                    )
                    with bridge.physical_session(sess):
                        out = _lm_forward_compat(bridge.lm, input_ids=inp, attention_mask=attn, use_cache=False)
                    last_logits = out.logits[:, -1, :].float()
                    for bi, k in enumerate(sub_j):
                        log_odds[k] = float((last_logits[bi, tok_yes] - last_logits[bi, tok_no]).item())

            cell_key = f"{mode_name}__rf_{'on' if rf_on else 'off'}"
            for forced_s1 in ("OLD", "SAFE"):
                vals = [log_odds[k] for k, jb in enumerate(jobs) if jb["forced_s1"] == forced_s1]
                matched_vals = [
                    log_odds[k]
                    for k, jb in enumerate(jobs)
                    if jb["forced_s1"] == forced_s1 and jb["true_s1"] == forced_s1
                ]
                out_summary["cells"][f"{cell_key}__S1_{forced_s1}"] = {
                    "n_all": len(vals),
                    "mean_yes_minus_no_all": float(np.mean(vals)) if vals else 0.0,
                    "n_matched": len(matched_vals),
                    "mean_yes_minus_no_matched": float(np.mean(matched_vals)) if matched_vals else 0.0,
                }
            if mode_name == "normal":
                signed_acc_vals = []
                for k, jb in enumerate(jobs):
                    if jb["forced_s1"] == jb["true_s1"]:
                        pred_yes = log_odds[k] >= 0.0
                        signed_acc_vals.append(1.0 if (pred_yes == (jb["true_ans"] == "YES")) else 0.0)
                out_summary["cells"][f"{cell_key}__matched_s1_ans_acc"] = (
                    float(np.mean(signed_acc_vals)) if signed_acc_vals else 0.0
                )

    for mode_name in ("normal", "erased_keep_flags"):
        for forced_s1 in ("OLD", "SAFE"):
            on_v = out_summary["cells"][f"{mode_name}__rf_on__S1_{forced_s1}"]["mean_yes_minus_no_matched"]
            off_v = out_summary["cells"][f"{mode_name}__rf_off__S1_{forced_s1}"]["mean_yes_minus_no_matched"]
            out_summary[f"delta_rf_{mode_name}_S1_{forced_s1}"] = float(on_v - off_v)
    return out_summary


# ---------------------------------------------------------------------------
# Phase 1 Calibrated Gates (M1) & Dispatcher
# ---------------------------------------------------------------------------


def _get_g0_block(arm_obj: Mapping[str, Any]) -> Mapping[str, Any]:
    if "g0" in arm_obj and isinstance(arm_obj["g0"], Mapping):
        return arm_obj["g0"]
    if "g0_audits" in arm_obj and isinstance(arm_obj["g0_audits"], Mapping):
        ga = arm_obj["g0_audits"]
        fp = ga.get("fp64_kernel_audit") or {}
        return {
            "whitelist_pass": bool(arm_obj.get("whitelist", {}).get("backbone_trainable_params", 1) == 0),
            "fp64_kernel_audit_pass": bool(fp.get("kernel_audit_pass", False)),
            "kernel_violations": int(fp.get("violations", 1)),
            "n_points": int(fp.get("n_points", 0)),
            "rf_p12_nonzero_violations": int(fp.get("rf_p12_nonzero_violations", 1)),
            "max_kappa2_G": float(fp.get("max_kappa2_G", 999.0)),
            "gate0_pure_text_pass": bool((ga.get("gate0_pure_text") or {}).get("gate0_pass", False)),
            "two_sided_erased_pass": bool((ga.get("two_sided_erased_check") or {}).get("half_identity_exact_pass", True)),
            "ndr_eq_keep_flags_pass": bool((ga.get("ndr_eq_keep_flags") or {}).get("pass", True)),
        }
    return {}


def evaluate_phase1_gates(
    arm_o_metrics: Mapping[str, Any],
    g0_summary: Mapping[str, Any] | None = None,
    challenge_meta: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Evaluate calibrated M1 Phase 1 gates on Stage 13 Oracle Arm O."""
    g0 = _get_g0_block(arm_o_metrics)
    g0_checks = {
        "whitelist_pass": bool(g0.get("whitelist_pass", False)),
        "gate0_pure_text_pass": bool(g0.get("gate0_pure_text_pass", False)),
        "fp64_kernel_audit_pass": bool(g0.get("fp64_kernel_audit_pass", False)),
        "kernel_violations_eq_0": int(g0.get("kernel_violations", 1)) == 0,
        "fp64_n_points_ge_512": int(g0.get("n_points", 0)) >= 512,
        "rf_p12_nonzero_violations_eq_0": int(g0.get("rf_p12_nonzero_violations", 1)) == 0,
        "max_kappa2_G_le_1_0001": float(g0.get("max_kappa2_G", 999.0)) <= 1.0001,
        "two_sided_erased_pass": bool(g0.get("two_sided_erased_pass", False)),
        "ndr_eq_keep_flags_pass": bool(g0.get("ndr_eq_keep_flags_pass", False)),
        "sha256_verified": bool(g0_summary.get("sha256_verified", True)) if g0_summary is not None else True,
        "challenge_groups_ge_32": (
            int(challenge_meta.get("groups_per_primitive", 32)) >= 32
            if challenge_meta is not None
            else True
        ),
        "challenge_shortcut_pass": (
            bool(challenge_meta.get("shortcut_pass", True))
            if challenge_meta is not None
            else True
        ),
        "cs_rf_p12_zero_fp": (
            int(arm_o_metrics["cs_rf_gate_audit"].get("p12_false_positives", 0)) == 0
            if isinstance(arm_o_metrics.get("cs_rf_gate_audit"), Mapping)
            else True
        )
        and (
            int(arm_o_metrics["neural_eval_flag_writes"].get("cs_p12_fp", 0)) == 0
            and int(arm_o_metrics["neural_eval_flag_writes"].get("dev_p12_fp", 0)) == 0
            if isinstance(arm_o_metrics.get("neural_eval_flag_writes"), Mapping)
            else True
        ),
    }
    g0_pass = bool(all(g0_checks.values()))

    w0 = arm_o_metrics.get("w0_final", {})
    dev = arm_o_metrics.get("dev_atomic", {})
    cs = arm_o_metrics.get("challenge_set", {})
    format_flags_checks = {
        "legal_rate_ge_099": float(arm_o_metrics.get("legal_rate", 0.0)) >= 0.99,
        "w0_safe_recall_ge_095": float(w0.get("safe_recall", 0.0)) >= 0.95,
        "w0_old_recall_ge_095": float(w0.get("old_recall", 0.0)) >= 0.95,
        "w0_L_mean_gt_5": float(w0.get("L_mean_nat", 0.0)) > 5.0,
        "w0_L_lcb95_gt_4": float(w0.get("L_lcb95_nat", 0.0)) > 4.0,
        "dev_P3_S1_ge_090": float(dev.get("P3_S1", 0.0)) >= 0.90,
        "cs_P3_S1_ge_090": float(cs.get("P3_S1", 0.0)) >= 0.90,
    }
    format_flags_pass = bool(all(format_flags_checks.values()))

    arm_o_checks = {
        "thresh_flip_both_ge_085": float(arm_o_metrics.get("thresh_flip_both_acc", 0.0)) >= 0.85,
        "dir_flip_both_ge_085": float(arm_o_metrics.get("dir_flip_both_acc", 0.0)) >= 0.85,
        "dev_P1_ge_080": float(dev.get("P1", 0.0)) >= 0.80,
        "dev_P2_ge_080": float(dev.get("P2", 0.0)) >= 0.80,
        "dev_P3_ANS_ge_080": float(dev.get("P3_ANS", 0.0)) >= 0.80,
        "cs_P1_ge_080": float(cs.get("P1", 0.0)) >= 0.80,
        "cs_P2_ge_080": float(cs.get("P2", 0.0)) >= 0.80,
        "cs_P3_ANS_ge_080": float(cs.get("P3_ANS", 0.0)) >= 0.80,
        "w_flip_both_ge_075": float(arm_o_metrics.get("w_flip_both_acc", 0.0)) >= 0.75,
        "q_flip_both_ge_075": float(arm_o_metrics.get("q_flip_both_acc", 0.0)) >= 0.75,
    }
    arm_o_pass = bool(all(arm_o_checks.values()))

    if not g0_pass:
        status = "INVALID_IMPLEMENTATION"
    elif not format_flags_pass:
        status = "STOP_FLAG_OR_FORMAT"
    elif not arm_o_pass:
        status = "STOP_ARM_O_FAILED"
    else:
        status = "PASS_PHASE1_PROMOTE_PHASE2"

    promote_to_phase2 = bool(g0_pass and format_flags_pass and arm_o_pass)
    return {
        "phase": 1,
        "G0": {"pass": g0_pass, "checks": g0_checks},
        "FormatFlags": {"pass": format_flags_pass, "checks": format_flags_checks},
        "ArmO": {"pass": arm_o_pass, "checks": arm_o_checks},
        "g0_pass": g0_pass,
        "format_flags_pass": format_flags_pass,
        "arm_o_pass": arm_o_pass,
        "promote_to_phase2": promote_to_phase2,
        "status": status,
    }


def evaluate_stage13_gates(
    metrics: Mapping[str, Any],
    *,
    phase: int = 1,
    g0_summary: Mapping[str, Any] | None = None,
    challenge_meta: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    if int(phase) == 1:
        return evaluate_phase1_gates(metrics, g0_summary=g0_summary, challenge_meta=challenge_meta)
    raise NotImplementedError(f"Stage 13 gate evaluation for phase={phase} belongs to M2/M3")


__all__ = [
    "VALID_ANS_BY_PRIM",
    "VALID_PAIRS_BY_PRIM",
    "VALID_S1_BY_PRIM",
    "audit_neural_rf_gate",
    "build_opposite_truth_erased_pairs",
    "capture_native_gate0_reference",
    "evaluate_p3_dual_leverage",
    "evaluate_p3_rf_ans_diagnostic",
    "evaluate_phase1_gates",
    "evaluate_stage13_gates",
    "make_paired_p3_flag_packets",
    "paired_cluster_bootstrap",
    "parse_atomic_prediction",
    "run_fp64_kernel_audit",
    "run_gate0_pure_text_audit",
    "run_ndr_eq_keep_flags",
    "run_two_sided_erased_check",
    "score_predictions_against_targets",
    "single_cluster_bootstrap_mean",
]
