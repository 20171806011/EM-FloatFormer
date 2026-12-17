"""EM-FloatFormer Stage 12 Pilot — Audits, Zero-Train Diagnostic, Bootstrap & Gates (Feature F7).

Implements:
  - Strict atomic prediction parser & scorer (`parse_atomic_prediction`, `score_predictions_against_targets`)
  - `run_two_sided_erased_check`: independent two-sided execution with session exit & cache reset
  - `run_ndr_eq_keep_flags`: exact first-step logit & token equivalence (`ndr == erased_keep_flags`)
  - `run_fp64_kernel_audit`: >=512-point independent FP64 recomputation audit using `train_stats`
  - `run_gate0_pure_text_audit` & `capture_native_gate0_reference`: bit-exact pure-text Gate 0 verification
  - `run_zero_train_text_numerical_diagnostic`: frozen native Qwen free-gen + legal log-odds diagnostic
  - `evaluate_p3_dual_leverage`: post-prompt slot-layout W=0 paired P3 flag leverage L
  - `paired_cluster_bootstrap` & `single_cluster_bootstrap_mean`: 10,000-iter cluster bootstrap (supports str IDs)
  - `evaluate_gates_g0_to_g5`: pre-registered Stage 12 PASS/STOP gates and Seed 2 promotion logic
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
from research.stage12_pilot import bridge_v12 as b12  # noqa: E402
from research.stage12_pilot.data_loader import (  # noqa: E402
    ERASED_PACKET_HEX,
    QUANT_SCALE,
    erase_record_packet,
    extract_true_queries_from_prompt,
    format_physical_prompt,
    format_text_numerical_prompt,
)

# ---------------------------------------------------------------------------
# Strict Structured Output Parsing & Scoring
# ---------------------------------------------------------------------------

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
    """Parse free-running output strictly under public grammar; malformed counts wrong."""
    prim = str(primitive).upper()
    norm = baselines.normalize_structured_output(raw_output)
    toks = norm.split()
    kv = baselines.parse_kv_fields(raw_output)
    s1 = kv.get("S1", "")
    ans = kv.get("ANS", "")
    valid_s1 = s1 in VALID_S1_BY_PRIM[prim]
    valid_ans = ans in VALID_ANS_BY_PRIM[prim]
    legal = bool(
        len(toks) == 2
        and toks[0].startswith("S1:")
        and toks[1].startswith("ANS:")
        and valid_s1
        and valid_ans
    )
    return {
        "norm": norm,
        "s1": s1,
        "ans": ans,
        "valid_s1": valid_s1,
        "valid_ans": valid_ans,
        "legal": legal,
    }


def score_predictions_against_targets(
    rows: Sequence[Mapping[str, Any]],
    preds: Sequence[Mapping[str, Any]],
    target_strings: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Compute exact, ANS, S1, legal rate, and legal-subset ANS accuracy (overall + by primitive)."""
    n = len(rows)
    if target_strings is None:
        targets = [str(r["target"]) for r in rows]
    else:
        targets = [str(t) for t in target_strings]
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
                "exact_count": 0,
                "exact_acc": 0.0,
                "ans_count": 0,
                "ans_acc": 0.0,
                "s1_count": 0,
                "s1_acc": 0.0,
                "legal_ans_acc": 0.0,
            }
        leg = [r for r in sub if r["legal"]]
        return {
            "n": m,
            "legal_count": len(leg),
            "legal_rate": len(leg) / m,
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
# Opposite-Truth Erased Check (Two-Sided Independent Execution)
# ---------------------------------------------------------------------------

def build_opposite_truth_erased_pairs(
    dev_rows: Sequence[Mapping[str, Any]],
    *,
    seed: int = 12001,
    max_pairs: int | None = None,
) -> list[tuple[dict[str, Any], dict[str, Any]]]:
    """Build opposite-truth pairs for two-sided erased verification."""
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
    bridge: b12.Stage12Bridge,
    pairs: Sequence[Any] | None = None,
    rows: Sequence[Mapping[str, Any]] | None = None,
    *,
    max_new_tokens: int = b12.MAX_NEW_TOKENS,
    use_cache: bool = True,
    max_bucket_bs: int = 32,
    seed: int = 12001,
) -> dict[str, Any]:
    """Independently erase and execute BOTH sides of opposite-truth pairs with session exit & cache reset."""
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
    inputs_bitwise_equal = True

    for idx, item in enumerate(pairs):
        if isinstance(item, tuple) and len(item) == 2:
            r1, r2 = item
            p1 = str(r1["prompt"])
            p2 = str(r2["prompt"])
            pkt1 = str(r1["packet_hex"])
            pkt2 = str(r2["packet_hex"])
            id1 = str(r1.get("example_id", f"pair_{idx}_pos"))
            id2 = str(r2.get("example_id", f"pair_{idx}_neg"))
            prim = str(r1.get("primitive", "P1")).upper()
            ans1 = baselines.parse_kv_fields(str(r1["target"])).get("ANS", "")
            ans2 = baselines.parse_kv_fields(str(r2["target"])).get("ANS", "")
        elif isinstance(item, Mapping):
            p1 = str(item["prompt"])
            p2 = str(item.get("prompt_neg", item["prompt"]))
            pkt1 = str(item["pkt_pos_hex"])
            pkt2 = str(item["pkt_neg_hex"])
            id1 = f"{item.get('example_id', f'pair_{idx}')}__side1"
            id2 = f"{item.get('example_id', f'pair_{idx}')}__side2"
            prim = str(item.get("primitive", "P1")).upper()
            ans1 = str(item["ans_pos"])
            ans2 = str(item["ans_neg"])
        else:
            raise TypeError(f"Unsupported pair entry type: {type(item).__name__}")

        # Must invoke module-level erase_record_packet with keep_public_flags=False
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

    # Side 1 independent execution
    assert bridge._active_session is None
    out1 = bridge.greedy_generate_batch(
        side1_prompts,
        side1_erased_hex,
        mode="erased",
        oracle_p=None,
        use_format_adapter=True,
        max_new_tokens=int(max_new_tokens),
        use_cache=bool(use_cache),
        max_bucket_bs=int(max_bucket_bs),
        example_ids=side1_ids,
        return_first_step_logits=True,
    )
    res1, lg1 = out1 if isinstance(out1, tuple) else (out1, [None] * len(side1_prompts))
    assert bridge._active_session is None, "Session did not exit cleanly after side 1"

    # Side 2 independent execution (fresh session + fresh cache)
    out2 = bridge.greedy_generate_batch(
        side2_prompts,
        side2_erased_hex,
        mode="erased",
        oracle_p=None,
        use_format_adapter=True,
        max_new_tokens=int(max_new_tokens),
        use_cache=bool(use_cache),
        max_bucket_bs=int(max_bucket_bs),
        example_ids=side2_ids,
        return_first_step_logits=True,
    )
    res2, lg2 = out2 if isinstance(out2, tuple) else (out2, [None] * len(side2_prompts))
    assert bridge._active_session is None, "Session did not exit cleanly after side 2"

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
    return {
        "n_pairs": len(pairs),
        "inputs_bitwise_equal": bool(inputs_bitwise_equal),
        "outputs_bitwise_equal": bool(outputs_bitwise_equal),
        "max_first_step_abs_logit_diff": float(max_first_logit_diff),
        "valid_binary_rate": float(valid_binary_rate),
        "valid_subset_ans_acc": float(valid_subset_ans_acc),
        "overall_pair_ans_acc": float(overall_pair_ans_acc),
        "half_identity_exact_pass": half_id_pass,
        "pass": half_id_pass,
    }


# ---------------------------------------------------------------------------
# ndr == erased_keep_flags Exact Equivalence Check
# ---------------------------------------------------------------------------

@torch.inference_mode()
def run_ndr_eq_keep_flags(
    bridge: b12.Stage12Bridge,
    rows: Sequence[Mapping[str, Any]],
    *,
    max_new_tokens: int = b12.MAX_NEW_TOKENS,
    use_cache: bool = True,
    max_bucket_bs: int = 32,
) -> dict[str, Any]:
    """Verify exact logit and token equivalence between mode='erased_keep_flags' and mode='ndr'."""
    prompts = [format_physical_prompt(str(r["prompt"])) for r in rows]
    pkts = [str(r["packet_hex"]) for r in rows]
    ex_ids = [str(r["example_id"]) for r in rows]

    assert bridge._active_session is None
    out_kf = bridge.greedy_generate_batch(
        prompts,
        pkts,
        mode="erased_keep_flags",
        oracle_p=None,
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
        tk = list(rk.get("token_ids", []))
        tn = list(rn.get("token_ids", []))
        txt_k = str(rk.get("raw_output", rk.get("raw_text", "")))
        txt_n = str(rn.get("raw_output", rn.get("raw_text", "")))
        if tk != tn or txt_k != txt_n:
            all_tok_eq = False

        fk = _extract_first_logits(rk, lg_kf[i] if lg_kf is not None else None)
        fn = _extract_first_logits(rn, lg_ndr[i] if lg_ndr is not None else None)
        if fk is not None and fn is not None:
            if fk.shape != fn.shape:
                max_diff = float("inf")
            elif fk.size > 0:
                diff = float(np.max(np.abs(fk - fn)))
                max_diff = max(max_diff, diff)

    passed = bool(max_diff == 0.0 and all_tok_eq)
    return {
        "n_rows": len(rows),
        "max_first_step_abs_logit_diff": float(max_diff),
        "all_generated_tokens_equal": bool(all_tok_eq),
        "pass": passed,
        "ndr_eq_pass": passed,
    }


# ---------------------------------------------------------------------------
# >= 512-Point Independent FP64 Kernel Audit
# ---------------------------------------------------------------------------

def _reference_kernel_fp64(
    packet_hex: str,
    p_hat: Any,
    arm: str,
    train_stats: Mapping[str, Any],
) -> dict[str, Any]:
    raw = bytes.fromhex(packet_hex)
    if len(raw) != 34:
        raise ValueError(f"Expected 34-byte packet, got {len(raw)}")
    old_f64 = np.frombuffer(raw[0:16], dtype=np.int8).astype(np.float64) / float(QUANT_SCALE)
    safe_f64 = np.frombuffer(raw[16:32], dtype=np.int8).astype(np.float64) / float(QUANT_SCALE)
    m_old = (old_f64[0::2] ** 2 + old_f64[1::2] ** 2).astype(np.float64)
    m_safe = (safe_f64[0::2] ** 2 + safe_f64[1::2] ** 2).astype(np.float64)

    f0_raw = int(raw[32])
    f1_raw = int(raw[33])
    s0 = float(train_stats["s_0"])
    s1 = float(train_stats["s_1"])
    f0 = 0.0 if f0_raw == 0 else float(f0_raw) / s0
    f1 = 0.0 if f1_raw == 0 else float(f1_raw) / s1

    mu_old = float(train_stats["mu_old"])
    denom_old = max(float(train_stats["sigma_old"]), 1e-3)
    mu_safe = float(train_stats["mu_safe"])
    denom_safe = max(float(train_stats["sigma_safe"]), 1e-3)

    if arm == "A":
        e_old = m_old
        e_safe = m_safe
        z_old = (m_old - mu_old) / denom_old
        z_safe = (m_safe - mu_safe) / denom_safe
    else:
        p_arr = np.asarray(p_hat, dtype=np.float64)
        e_old = p_arr @ m_old
        e_safe = p_arr @ m_safe
        z_o_k = (e_old - mu_old) / denom_old
        z_s_k = (e_safe - mu_safe) / denom_safe
        z_old = np.array([z_o_k[0]] * 4 + [z_o_k[1]] * 4, dtype=np.float64)
        z_safe = np.array([z_s_k[0]] * 4 + [z_s_k[1]] * 4, dtype=np.float64)

    return {
        "m_old": m_old,
        "m_safe": m_safe,
        "E_old": e_old,
        "E_safe": e_safe,
        "z_old": z_old,
        "z_safe": z_safe,
        "f0": f0,
        "f1": f1,
    }


@torch.inference_mode()
def run_fp64_kernel_audit(
    bridge: b12.Stage12Bridge,
    rows: Sequence[Mapping[str, Any]],
    train_stats: Mapping[str, Any] | None = None,
    min_points: int = 512,
    *,
    rel_tol: float = 1e-5,
    max_bucket_bs: int = 32,
) -> dict[str, Any]:
    """Capture live physical_session audit points and verify every point against FP64 reference."""
    ref_stats = dict(bridge.train_stats) if train_stats is None else dict(train_stats)
    prompts = [format_physical_prompt(str(r["prompt"])) for r in rows]
    pkts = [str(r["packet_hex"]) for r in rows]
    ex_ids = [str(r["example_id"]) for r in rows]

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
        use_format_adapter=True,
        max_new_tokens=1,
        use_cache=False,
        max_bucket_bs=int(max_bucket_bs),
        example_ids=ex_ids,
        audit_records=audit_records,
        audit_max_records=None,
    )

    violations = 0
    max_err_m = 0.0
    max_err_e = 0.0
    max_err_z = 0.0
    max_err_f = 0.0
    nonzero_p = 0

    for rec in audit_records:
        if bridge.arm != "A":
            if rec["p_hat"] is None:
                violations += 1
                continue
            p_arr = np.asarray(rec["p_hat"], dtype=np.float64)
            if p_arr.shape != (2, 8) or not np.all(np.isfinite(p_arr)) or np.any(p_arr < -1e-7) or not np.allclose(p_arr.sum(axis=-1), 1.0, atol=1e-4):
                violations += 1
                continue
            nonzero_p += 1

        ref = _reference_kernel_fp64(str(rec["packet_hex"]), rec["p_hat"], bridge.arm, ref_stats)
        for key in ("m_old", "m_safe", "E_old", "E_safe", "z_old", "z_safe"):
            got = np.asarray(rec[key], dtype=np.float64)
            exp = np.asarray(ref[key], dtype=np.float64)
            if got.shape != exp.shape or not np.all(np.isfinite(got)):
                violations += 1
                continue
            diff = np.abs(got - exp)
            tol = rel_tol * (1.0 + np.abs(exp))
            if bool(np.any(diff > tol)):
                violations += 1
            m_err = float(np.max(diff))
            if key in ("m_old", "m_safe"):
                max_err_m = max(max_err_m, m_err)
            elif key in ("E_old", "E_safe"):
                max_err_e = max(max_err_e, m_err)
            else:
                max_err_z = max(max_err_z, m_err)

        for key in ("f0", "f1"):
            got_f = float(rec[key])
            exp_f = float(ref[key])
            err_f = abs(got_f - exp_f)
            if (not math.isfinite(got_f)) or err_f > rel_tol * (1.0 + abs(exp_f)):
                violations += 1
            max_err_f = max(max_err_f, err_f)

    n_pts = len(audit_records)
    passed = bool(
        n_pts >= int(min_points)
        and violations == 0
        and (bridge.arm == "A" or nonzero_p == n_pts)
    )
    return {
        "n_points": int(n_pts),
        "min_required_points": int(min_points),
        "violations": int(violations),
        "max_abs_err_m": float(max_err_m),
        "max_abs_err_E": float(max_err_e),
        "max_abs_err_z": float(max_err_z),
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
    """Run unmodified native LM (0 hooks) on Gate 0 prompts and hash exact logit bit patterns."""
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
        assert bool(torch.isfinite(pf).all().item()), "Non-finite native Gate 0 prefill logits"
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
            assert bool(torch.isfinite(dl).all().item()), "Non-finite native Gate 0 decode logits"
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
    bridge: b12.Stage12Bridge,
    native_refs_or_lm: Sequence[Mapping[str, Any]] | nn.Module,
    gate0_rows: Sequence[Mapping[str, Any]] | None = None,
    *,
    probe_row: Mapping[str, Any] | None = None,
    decode_steps: int = 8,
) -> dict[str, Any]:
    """Exit a physical session, then verify bit-exact Gate 0 pure-text bypass against native reference."""
    t0 = time.perf_counter()
    if isinstance(native_refs_or_lm, nn.Module):
        assert gate0_rows is not None
        native_refs = capture_native_gate0_reference(
            native_refs_or_lm, bridge.tokenizer, gate0_rows, device=bridge.device, decode_steps=decode_steps
        )
    else:
        native_refs = list(native_refs_or_lm)

    if probe_row is not None:
        bridge.greedy_generate_batch(
            [format_physical_prompt(str(probe_row["prompt"]))],
            [str(probe_row["packet_hex"])],
            mode="normal",
            oracle_p=(
                [np.stack(extract_true_queries_from_prompt(str(probe_row["prompt"]), probe_row.get("primitive")), axis=0)]
                if bridge.arm == "O"
                else None
            ),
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
# Zero-Training Text-Numerical Diagnostic (Frozen Native Backbone)
# ---------------------------------------------------------------------------

def _lm_forward_compat(lm: nn.Module, **kwargs: Any) -> Any:
    sig = inspect.signature(lm.forward).parameters
    call_kw = dict(kwargs)
    if "cache" in sig and "past_key_values" in call_kw and "cache" not in call_kw:
        call_kw["cache"] = call_kw.pop("past_key_values")
    if "cache_position" in call_kw and "cache_position" not in sig:
        call_kw.pop("cache_position")
    return lm(**call_kw)


@torch.inference_mode()
def run_zero_train_text_numerical_diagnostic(
    backbone: nn.Module,
    tokenizer: Any,
    rows: Sequence[Mapping[str, Any]],
    *,
    device: torch.device | str | None = None,
    dtype: torch.dtype | None = None,
    precision: int = 4,
    max_new_tokens: int = b12.MAX_NEW_TOKENS,
    max_bucket_bs: int = 16,
) -> dict[str, Any]:
    """Evaluate frozen native backbone (0 training, 0 hooks) on equal-precision text-numerical prompts."""
    del dtype
    dev = torch.device(device) if device is not None else next(backbone.parameters()).device
    for mod_name, mod in backbone.named_modules():
        if len(getattr(mod, "_forward_hooks", {})) > 0 or len(getattr(mod, "_forward_pre_hooks", {})) > 0:
            raise RuntimeError(f"Non-zero hook on {mod_name} during zero-training diagnostic")

    formatted_prompts: list[str] = []
    metas: list[dict[str, Any]] = []
    prompt_ids_list: list[list[int]] = []
    for r in rows:
        w_prompt, meta = format_text_numerical_prompt(r, precision=int(precision))
        formatted_prompts.append(w_prompt)
        metas.append(meta)
        if tokenizer is not None:
            ids = list(tokenizer.encode(w_prompt, add_special_tokens=False))
        else:
            ids = [20 + (ord(c) % 60) for c in w_prompt]
        prompt_ids_list.append(ids)

    eos_ids: set[int] = set()
    newline_ids: set[int] = set()
    if tokenizer is not None:
        eid = getattr(tokenizer, "eos_token_id", None)
        if isinstance(eid, (list, tuple)):
            eos_ids.update(int(x) for x in eid)
        elif eid is not None:
            eos_ids.add(int(eid))
        nl = tokenizer.encode("\n", add_special_tokens=False)
        if len(nl) == 1:
            newline_ids.add(int(nl[0]))

    # 1. Free generation (length-bucketed, zero left-padding)
    gen_preds: list[dict[str, Any]] = [{} for _ in range(len(rows))]
    buckets: dict[int, list[int]] = defaultdict(list)
    for idx, ids in enumerate(prompt_ids_list):
        buckets[len(ids)].append(idx)

    lm_sig = inspect.signature(backbone.forward).parameters
    lm_has_cpos = "cache_position" in lm_sig

    for seq_len in sorted(buckets.keys()):
        idxs = buckets[seq_len]
        for c0 in range(0, len(idxs), int(max_bucket_bs)):
            sub_idx = idxs[c0 : c0 + int(max_bucket_bs)]
            bsz = len(sub_idx)
            cur_ids = torch.tensor([prompt_ids_list[i] for i in sub_idx], device=dev, dtype=torch.long)
            cur_attn = torch.ones((bsz, seq_len), device=dev, dtype=torch.long)
            past = None
            gen_toks: list[list[int]] = [[] for _ in range(bsz)]
            finished = [False] * bsz
            for step_k in range(int(max_new_tokens)):
                kw: dict[str, Any] = {
                    "input_ids": cur_ids,
                    "attention_mask": cur_attn,
                    "past_key_values": past,
                    "use_cache": True,
                }
                if lm_has_cpos:
                    kw["cache_position"] = (
                        torch.arange(0, seq_len, device=dev, dtype=torch.long)
                        if step_k == 0
                        else torch.tensor([seq_len + step_k - 1], device=dev, dtype=torch.long)
                    )
                out = _lm_forward_compat(backbone, **kw)
                past = getattr(out, "past_key_values", None)
                if past is None:
                    past = getattr(out, "cache", None)
                nxt = torch.argmax(out.logits[:, -1, :], dim=-1)
                for bi, tid in enumerate(nxt.detach().cpu().tolist()):
                    if not finished[bi]:
                        gen_toks[bi].append(int(tid))
                        if tid in eos_ids or tid in newline_ids:
                            finished[bi] = True
                        elif tokenizer is not None and "\n" in tokenizer.decode([tid]):
                            finished[bi] = True
                if all(finished):
                    break
                cur_ids = nxt.unsqueeze(1)
                cur_attn = torch.cat([cur_attn, torch.ones((bsz, 1), device=dev, dtype=torch.long)], dim=1)

            for bi, orig_i in enumerate(sub_idx):
                txt = (
                    tokenizer.decode(gen_toks[bi], skip_special_tokens=True)
                    if tokenizer is not None
                    else " ".join(str(t) for t in gen_toks[bi])
                )
                first_line = txt.splitlines()[0].strip() if txt.splitlines() else txt.strip()
                gen_preds[orig_i] = {"raw_output": first_line, "raw_text": first_line}

    fg_scores = score_predictions_against_targets(rows, gen_preds)
    fg_scores.pop("per_row", None)
    fg_summary = {
        "n": int(fg_scores["n"]),
        "legal_rate": float(fg_scores["legal_rate"]),
        "exact_acc": float(fg_scores["exact_acc"]),
        "ans_acc": float(fg_scores["ans_acc"]),
        "s1_acc": float(fg_scores["s1_acc"]),
        "legal_ans_acc": float(fg_scores["legal_ans_acc"]),
        "P1": float(fg_scores["P1"]),
        "P2": float(fg_scores["P2"]),
        "P3": float(fg_scores["P3"]),
        "P3_S1": float(fg_scores["P3_S1"]),
        "P3_ANS": float(fg_scores["P3_ANS"]),
        "rounding_safe_rate": float(sum(1 for m in metas if m.get("rounding_safe")) / max(1, len(metas))),
        "used_precision_mean": float(sum(float(m.get("used_precision", precision)) for m in metas) / max(1, len(metas))),
    }

    # 2. Legal candidate log-odds (length-bucketed, zero hooks)
    cand_items: list[dict[str, Any]] = []
    for row_i, r in enumerate(rows):
        prim = str(r["primitive"]).upper()
        p_ids = prompt_ids_list[row_i]
        for s1_v, ans_v in VALID_PAIRS_BY_PRIM[prim]:
            cand_str = f"S1:{s1_v} ANS:{ans_v}\n"
            c_ids = (
                list(tokenizer.encode(cand_str, add_special_tokens=False))
                if tokenizer is not None
                else [5 + (ord(c) % 15) for c in cand_str]
            )
            cand_items.append(
                {
                    "row_i": row_i,
                    "s1": s1_v,
                    "ans": ans_v,
                    "prompt_len": len(p_ids),
                    "cand_ids": c_ids,
                    "full_ids": p_ids + c_ids,
                }
            )

    cand_buckets: dict[int, list[int]] = defaultdict(list)
    for ci, item in enumerate(cand_items):
        cand_buckets[len(item["full_ids"])].append(ci)

    cand_logps: list[float] = [0.0] * len(cand_items)
    for seq_len in sorted(cand_buckets.keys()):
        c_idxs = cand_buckets[seq_len]
        for c0 in range(0, len(c_idxs), int(max_bucket_bs)):
            sub_c = c_idxs[c0 : c0 + int(max_bucket_bs)]
            inp = torch.tensor([cand_items[k]["full_ids"] for k in sub_c], device=dev, dtype=torch.long)
            attn = torch.ones_like(inp)
            out = _lm_forward_compat(backbone, input_ids=inp, attention_mask=attn, use_cache=False)
            logits = out.logits
            for bi, k in enumerate(sub_c):
                plen = cand_items[k]["prompt_len"]
                c_ids = cand_items[k]["cand_ids"]
                lp = 0.0
                for off, tid in enumerate(c_ids):
                    lvec = F.log_softmax(logits[bi, plen - 1 + off].float(), dim=-1)
                    lp += float(lvec[tid].item())
                cand_logps[k] = lp

    per_row_cands: dict[int, list[tuple[str, str, float]]] = defaultdict(list)
    for ci, item in enumerate(cand_items):
        per_row_cands[item["row_i"]].append((item["s1"], item["ans"], cand_logps[ci]))

    lo_exact = 0
    lo_ans = 0
    lo_s1 = 0
    lo_margins: list[float] = []
    lo_by_p: dict[str, list[tuple[bool, bool, bool]]] = defaultdict(list)

    for row_i, r in enumerate(rows):
        prim = str(r["primitive"]).upper()
        t_kv = baselines.parse_kv_fields(str(r["target"]))
        t_s1, t_ans = t_kv.get("S1", ""), t_kv.get("ANS", "")
        cands = per_row_cands[row_i]
        best_s1, best_ans, best_lp = max(cands, key=lambda x: x[2])
        true_lps = [lp for s1, ans, lp in cands if s1 == t_s1 and ans == t_ans]
        wrong_lps = [lp for s1, ans, lp in cands if not (s1 == t_s1 and ans == t_ans)]
        margin = (true_lps[0] - max(wrong_lps)) if (true_lps and wrong_lps) else 0.0
        lo_margins.append(float(margin))
        ok_e = (best_s1 == t_s1 and best_ans == t_ans)
        ok_a = (best_ans == t_ans)
        ok_s = (best_s1 == t_s1)
        lo_exact += int(ok_e)
        lo_ans += int(ok_a)
        lo_s1 += int(ok_s)
        lo_by_p[prim].append((ok_e, ok_a, ok_s))

    def _p_acc(prim: str, col: int) -> float:
        lst = lo_by_p[prim]
        return float(sum(1 for x in lst if x[col]) / len(lst)) if lst else 0.0

    n_rows = max(1, len(rows))
    lo_summary = {
        "n": int(len(rows)),
        "exact_acc": float(lo_exact / n_rows),
        "ans_acc": float(lo_ans / n_rows),
        "s1_acc": float(lo_s1 / n_rows),
        "mean_margin_nat": float(np.mean(lo_margins)) if lo_margins else 0.0,
        "P1": _p_acc("P1", 0),
        "P2": _p_acc("P2", 0),
        "P3": _p_acc("P3", 0),
        "P3_S1": _p_acc("P3", 2),
        "P3_ANS": _p_acc("P3", 1),
    }

    return {
        "precision": int(precision),
        "free_generation": fg_summary,
        "legal_log_odds": lo_summary,
    }


# ---------------------------------------------------------------------------
# W=0 Paired P3 Flag Leverage Evaluator (Stage 12 Post-Prompt Slots)
# ---------------------------------------------------------------------------

def make_paired_p3_flag_packets(row: Mapping[str, Any], median_safe_f1: int) -> tuple[str, str]:
    """Return legal W=0 (pkt_f_SAFE, pkt_f_OLD) preserving metadata & flipping only P3 trust state."""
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


@torch.inference_mode()
def evaluate_p3_dual_leverage(
    bridge: b12.Stage12Bridge,
    p3_rows: Sequence[Mapping[str, Any]],
    *,
    median_safe_f1: int,
    endpoint_name: str = "w0_final",
    seed: int = 12001,
    max_bucket_bs: int = 32,
) -> dict[str, Any]:
    """Compute W=0 paired P3 flag leverage L (10k cluster bootstrap) and SAFE/OLD recalls."""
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

    # Build all 4 evaluations per row: (pkt_safe/old, cand_safe/old)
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
            sess = b12.PhysicalSessionV12(
                packet=b12.decode_packet_batch_v12([eval_jobs[k]["pkt_hex"] for k in sub_j], bridge.train_stats, device=bridge.device),
                rf_start=torch.tensor([eval_jobs[k]["rf_start"] for k in sub_j], device=bridge.device, dtype=torch.long),
                left_pad=torch.zeros((bsz,), device=bridge.device, dtype=torch.long),
                seq_offset=0,
                seq_lengths=None,
                mode="erased_keep_flags",
                oracle_p=None,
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

    # Aggregate 4 logps per row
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
    bin_acc = sum(1 for i in range(len(true_is_safe)) if pred_is_safe[i] == true_is_safe[i]) / max(1, len(true_is_safe))

    l_mean = float(np.mean(l_pair_list)) if l_pair_list else 0.0
    l_lcb95 = float(boot_L["lcb95_one_sided"])
    return {
        "endpoint": endpoint_name,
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
    }


# ---------------------------------------------------------------------------
# 10,000-Iteration Paired Cluster Bootstrap
# ---------------------------------------------------------------------------

def paired_cluster_bootstrap(
    a_vals: Sequence[float],
    b_vals: Sequence[float],
    cluster_ids: Sequence[Any],
    *,
    n_boot: int = 10000,
    seed: int = 12001,
) -> dict[str, Any]:
    """Two-sided 95% CI and one-sided 95% lower bound for mean(a - b) clustered by string/int IDs."""
    a = np.asarray(a_vals, dtype=np.float64)
    b = np.asarray(b_vals, dtype=np.float64)
    d = a - b
    assert len(d) == len(cluster_ids), f"Length mismatch: len(d)={len(d)} != len(cluster_ids)={len(cluster_ids)}"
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
    num = g_sums[idx_draw].sum(axis=1)
    den = g_cnts[idx_draw].sum(axis=1)
    boot_means = num / np.maximum(den, 1.0)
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


# ---------------------------------------------------------------------------
# Pre-Registered Stage 12 Gates G0-G5 & Seed 2 Promotion
# ---------------------------------------------------------------------------

def _get_g0_block(arm_obj: Mapping[str, Any]) -> Mapping[str, Any]:
    if "g0" in arm_obj and isinstance(arm_obj["g0"], Mapping):
        return arm_obj["g0"]
    if "g0_audits" in arm_obj and isinstance(arm_obj["g0_audits"], Mapping):
        ga = arm_obj["g0_audits"]
        return {
            "whitelist_pass": bool(arm_obj.get("whitelist", {}).get("backbone_trainable_params", 1) == 0),
            "fp64_kernel_audit_pass": bool((ga.get("fp64_kernel_audit") or {}).get("kernel_audit_pass", False)),
            "kernel_violations": int((ga.get("fp64_kernel_audit") or {}).get("violations", 1)),
            "gate0_pure_text_pass": bool((ga.get("gate0_pure_text") or {}).get("gate0_pass", False)),
            "two_sided_erased_pass": bool((ga.get("two_sided_erased_check") or {}).get("half_identity_exact_pass", True)),
            "ndr_eq_keep_flags_pass": bool((ga.get("ndr_eq_keep_flags") or {}).get("pass", True)),
            "process_isolation_pass": bool(not arm_obj.get("inference_parser_used", False)),
        }
    return {}


def evaluate_gates_g0_to_g5(
    arm_metrics: Mapping[str, Mapping[str, Any]],
    g0_summary: Mapping[str, Any] | None = None,
    challenge_meta: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Evaluate pre-registered Stage 12 gates G0..G5 and Seed 2 promotion rule."""
    # --- G0: Implementation & Isolation ---
    g0_arms: dict[str, bool] = {}
    for arm_name in ("A", "O", "B0", "B+"):
        am = arm_metrics.get(arm_name, {})
        g0 = _get_g0_block(am)
        ok_arm = bool(
            g0.get("whitelist_pass", False)
            and g0.get("fp64_kernel_audit_pass", False)
            and int(g0.get("kernel_violations", 1)) == 0
            and g0.get("gate0_pure_text_pass", False)
            and g0.get("process_isolation_pass", True)
        )
        if arm_name in ("O", "B0", "B+"):
            ok_arm = ok_arm and bool(
                g0.get("two_sided_erased_pass", False)
                and g0.get("ndr_eq_keep_flags_pass", False)
            )
        g0_arms[arm_name] = ok_arm

    g0_extra_ok = True
    if g0_summary is not None:
        if "sha256_verified" in g0_summary:
            g0_extra_ok = g0_extra_ok and bool(g0_summary["sha256_verified"])
        if "g0_pass" in g0_summary:
            g0_extra_ok = g0_extra_ok and bool(g0_summary["g0_pass"])
    if challenge_meta is not None:
        if "groups_per_primitive" in challenge_meta:
            g0_extra_ok = g0_extra_ok and (int(challenge_meta["groups_per_primitive"]) >= 32)
        if "shortcut_pass" in challenge_meta:
            g0_extra_ok = g0_extra_ok and bool(challenge_meta["shortcut_pass"])
    g0_pass = bool(all(g0_arms.values()) and g0_extra_ok)

    # --- G1: Format & Flags (Primary B+, also tracked per arm) ---
    def _eval_g1_arm(m: Mapping[str, Any]) -> tuple[bool, dict[str, bool]]:
        w0 = m.get("w0_final", {})
        dev = m.get("dev_atomic", {})
        cs = m.get("challenge_set", {})
        checks = {
            "legal_rate_ge_099": float(m.get("legal_rate", 0.0)) >= 0.99,
            "w0_safe_recall_ge_080": float(w0.get("safe_recall", 0.0)) >= 0.80,
            "w0_old_recall_ge_080": float(w0.get("old_recall", 0.0)) >= 0.80,
            "w0_L_mean_gt_5": float(w0.get("L_mean_nat", 0.0)) > 5.0,
            "w0_L_lcb95_gt_4": float(w0.get("L_lcb95_nat", 0.0)) > 4.0,
            "dev_P3_S1_ge_090": float(dev.get("P3_S1", 0.0)) >= 0.90,
            "cs_P3_S1_ge_090": float(cs.get("P3_S1", 0.0)) >= 0.90,
        }
        return bool(all(checks.values())), checks

    g1_by_arm = {arm_k: _eval_g1_arm(arm_metrics.get(arm_k, {}))[0] for arm_k in ("A", "O", "B0", "B+")}
    g1_pass, g1_checks = _eval_g1_arm(arm_metrics.get("B+", {}))

    # --- G2: Arm A (Full Basis; does NOT block Seed 2) ---
    m_a = arm_metrics.get("A", {})
    dev_a = m_a.get("dev_atomic", {})
    cs_a = m_a.get("challenge_set", {})
    g2_checks = {
        "dev_P1_ge_070": float(dev_a.get("P1", 0.0)) >= 0.70,
        "dev_P2_ge_070": float(dev_a.get("P2", 0.0)) >= 0.70,
        "dev_P3_ANS_ge_070": float(dev_a.get("P3_ANS", 0.0)) >= 0.70,
        "cs_P1_ge_070": float(cs_a.get("P1", 0.0)) >= 0.70,
        "cs_P2_ge_070": float(cs_a.get("P2", 0.0)) >= 0.70,
        "cs_P3_ANS_ge_070": float(cs_a.get("P3_ANS", 0.0)) >= 0.70,
        "w_flip_both_ge_065": float(m_a.get("w_flip_both_acc", 0.0)) >= 0.65,
        "q_flip_both_ge_065": float(m_a.get("q_flip_both_acc", 0.0)) >= 0.65,
    }
    g2_pass = bool(all(g2_checks.values()))

    # --- G3: Arm O (Oracle Query; required for Seed 2) ---
    m_o = arm_metrics.get("O", {})
    dev_o = m_o.get("dev_atomic", {})
    cs_o = m_o.get("challenge_set", {})
    g3_checks = {
        "dev_P1_ge_080": float(dev_o.get("P1", 0.0)) >= 0.80,
        "dev_P2_ge_080": float(dev_o.get("P2", 0.0)) >= 0.80,
        "dev_P3_ANS_ge_080": float(dev_o.get("P3_ANS", 0.0)) >= 0.80,
        "cs_P1_ge_080": float(cs_o.get("P1", 0.0)) >= 0.80,
        "cs_P2_ge_080": float(cs_o.get("P2", 0.0)) >= 0.80,
        "cs_P3_ANS_ge_080": float(cs_o.get("P3_ANS", 0.0)) >= 0.80,
        "thresh_flip_both_ge_075": float(m_o.get("thresh_flip_both_acc", 0.0)) >= 0.75,
        "dir_flip_both_ge_075": float(m_o.get("dir_flip_both_acc", 0.0)) >= 0.75,
        "w_flip_both_ge_075": float(m_o.get("w_flip_both_acc", 1.0)) >= 0.75,
        "q_flip_both_ge_075": float(m_o.get("q_flip_both_acc", 1.0)) >= 0.75,
    }
    g3_pass = bool(all(g3_checks.values()))

    # --- G4: Arm B+ Content & Causality (required for Seed 2; B0 tracked as control) ---
    def _eval_g4_arm(m: Mapping[str, Any]) -> tuple[bool, dict[str, bool]]:
        dev = m.get("dev_atomic", {})
        cs = m.get("challenge_set", {})
        checks = {
            "dev_exact_ge_070": float(dev.get("exact_acc", 0.0)) >= 0.70,
            "dev_ans_ge_070": float(dev.get("ans_acc", 0.0)) >= 0.70,
            "dev_s1_ge_070": float(dev.get("s1_acc", 0.0)) >= 0.70,
            "cs_P1_ge_070": float(cs.get("P1", 0.0)) >= 0.70,
            "cs_P2_ge_070": float(cs.get("P2", 0.0)) >= 0.70,
            "cs_P3_ANS_ge_070": float(cs.get("P3_ANS", 0.0)) >= 0.70,
            "d_donor_ans_ge_070": float(m.get("d_donor_ans_acc", 0.0)) >= 0.70,
            "d_orig_ans_le_030": float(m.get("d_orig_ans_acc", 1.0)) <= 0.30,
            "w_flip_both_ge_065": float(m.get("w_flip_both_acc", 0.0)) >= 0.65,
            "w_flip_both_lcb95_gt_050": float(m.get("w_flip_both_lcb95", 0.0)) > 0.50,
            "q_flip_both_ge_065": float(m.get("q_flip_both_acc", 0.0)) >= 0.65,
            "q_flip_both_lcb95_gt_050": float(m.get("q_flip_both_lcb95", 0.0)) > 0.50,
            "symm_perm_stability_ge_090": float(m.get("symm_perm_stability", 0.0)) >= 0.90,
        }
        return bool(all(checks.values())), checks

    g4_pass, g4_checks = _eval_g4_arm(arm_metrics.get("B+", {}))
    g4_b0_pass, g4_b0_checks = _eval_g4_arm(arm_metrics.get("B0", {}))

    # --- G5: Arm B+ Dynamic Gain (required for Seed 2; B0 tracked as control) ---
    def _eval_g5_arm(m: Mapping[str, Any]) -> tuple[bool, dict[str, bool]]:
        checks = {
            "p1_p2_minus_keep_flags_ge_015": float(m.get("p1_p2_minus_keep_flags_diff", 0.0)) >= 0.15,
            "p1_p2_minus_keep_flags_lcb95_gt_0": float(m.get("p1_p2_minus_keep_flags_lcb95", 0.0)) > 0.0,
            "p1_p2_minus_fixed_unif_ge_010": float(m.get("p1_p2_minus_fixed_unif_diff", 0.0)) >= 0.10,
            "p1_p2_minus_fixed_unif_lcb95_gt_0": float(m.get("p1_p2_minus_fixed_unif_lcb95", 0.0)) > 0.0,
        }
        return bool(all(checks.values())), checks

    m_bp = arm_metrics.get("B+", {})
    m_b0 = arm_metrics.get("B0", {})
    g5_pass, g5_checks = _eval_g5_arm(m_bp)
    g5_b0_pass, g5_b0_checks = _eval_g5_arm(m_b0)
    bp_breakdowns = m_bp.get("breakdowns", m_bp.get("g5_breakdowns", {}))

    promote_to_seed2 = bool(g0_pass and g1_pass and g3_pass and g4_pass and g5_pass)

    if not g0_pass:
        status = "INVALID_IMPLEMENTATION"
    elif not g1_pass:
        status = "STOP_FLAG_OR_FORMAT"
    elif not g4_pass:
        status = "STOP_NO_CAUSAL_GROUNDING"
    elif not g3_pass:
        status = "STOP_ARM_O_FAILED"
    elif not g5_pass:
        status = "STOP_NO_DYNAMIC_GAIN"
    else:
        status = "PASS_PROMOTE_SEED2"

    return {
        "G0": {"pass": g0_pass, "by_arm": g0_arms},
        "G1": {"pass": g1_pass, "checks": g1_checks, "by_arm": g1_by_arm},
        "G2": {"pass": g2_pass, "checks": g2_checks},
        "G3": {"pass": g3_pass, "checks": g3_checks},
        "G4": {"pass": g4_pass, "checks": g4_checks, "b0_control": {"pass": g4_b0_pass, "checks": g4_b0_checks}},
        "G5": {
            "pass": g5_pass,
            "checks": g5_checks,
            "b0_control": {"pass": g5_b0_pass, "checks": g5_b0_checks},
            "breakdowns": bp_breakdowns,
        },
        "promote_to_seed2": promote_to_seed2,
        "b0_all_pass": bool(g0_pass and g1_by_arm.get("B0", False) and g4_b0_pass and g5_b0_pass),
        "status": status,
    }
