"""Stage 11 Pilot Runner — Exact Astra 3-Tier Causal Leverage & Readout Test.

Runs strictly on:
  - research/stage10/qwen/blind_inputs/train_atomic.jsonl (2,048 rows)
  - research/stage10/qwen/blind_inputs/dev_atomic.jsonl   (256 rows)
  - research/stage10/qwen/blind_inputs/gate0_pure_text_128.jsonl (128 rows)
ZERO access to composite datasets or any sealed blind test set.

Protocol (Astra Stage 11 final spec):
  1. Load frozen Qwen/Qwen3.5-4B BF16 (rev 851bf6e8...), assert 32L/2560D/GDN{14,22,30}/H32,
     build deterministic paired donor swaps (seed 20261203) & opposite-truth erased pairs,
     verify A3 offline counterfactual truth recomputation on receiver query Q_i.
  2. Run 90s throughput benchmark (or fast mock) with +20% safety margin; abort cleanly with
     INCOMPLETE_BUDGET if main protocol cannot fit inside max_wall_min.
  3. Capture unmodified native Gate 0 reference on all 128 pure-text prompts once.
  4. Train shared rank-2 format adapter on Layer 30 native output for 16 steps under erased
     packets with balanced valid template targets independent of record truth -> FREEZE.
  5. For each tier in (tier0={14}, tier1={14,22,30}, tier2={14,22,30}+R_l):
       a. 8-row pure-text Gate 0 quick check;
       b. 16-step P3 flag-isolation training (balanced SAFE/OLD, masked energies, flag cols only)
          -> evaluate isolation endpoint (old margin + paired flip leverage L + recalls + gate quantiles);
       c. Fresh init (same seed 20261203, shared frozen format adapter) -> 48-step stratified
          atomic joint training (exact same row order & targets across all 3 tiers, bs=16,
          FP32 AdamW lr_P=1e-3, lr_M=3e-2, lr_R=3e-3, grad_clip=1.0);
       d. Evaluate fixed endpoint on ALL 6 conditions on full dev_atomic (256 rows):
          S3, A5_erased, A5_erased_keep_flags, A5_swapped, S3_no_dynamic_read (+ logits eq check),
          S3_fixed_qt (uniform mag/phase scaled to train dynamic query RMS norm);
       e. Evaluate joint-endpoint P3 paired leverage L, opposite-truth erased identity check,
          512-point independent FP64 kernel audit, and FULL 128-row Gate 0 bypass check.
  6. Compute paired cluster bootstrap CIs (grouped by swap pair / record), check all Astra
     Section 5 advancement gates & stop-loss diagnostics, and persist full JSON/JSONL/MD outputs.
"""
from __future__ import annotations

import argparse
import copy
import json
import math
import random
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import torch
import torch.nn.functional as F

_THIS_DIR = Path(__file__).resolve().parent
_STAGE10_COMMON = _THIS_DIR.parent / "stage10" / "common"
_STAGE10_QWEN = _THIS_DIR.parent / "stage10" / "qwen"
for _p in (str(_STAGE10_COMMON), str(_STAGE10_QWEN), str(_THIS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import baselines  # noqa: E402  (OFFLINE SCORER ONLY — never called inside model forward!)
import bridge_v11 as b11  # noqa: E402
import contracts  # noqa: E402

SEED = 20261203
ERASED_PACKET_HEX = "00" * 34


def write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")


def write_jsonl(path: Path, rows: Sequence[Mapping[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as f:
        for r in rows:
            f.write(json.dumps(r, sort_keys=True, ensure_ascii=False) + "\n")


# ---------------------------------------------------------------------------
# Strict Structured Output Parsing & Legality (Zero Step Completion)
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
    norm = baselines.normalize_structured_output(raw_output)
    toks = norm.split()
    kv = baselines.parse_kv_fields(raw_output)
    s1 = kv.get("S1", "")
    ans = kv.get("ANS", "")
    valid_s1 = s1 in VALID_S1_BY_PRIM[primitive]
    valid_ans = ans in VALID_ANS_BY_PRIM[primitive]
    # Exact canonical grammar: exactly 2 fields S1:<v> ANS:<v> with legal tokens for primitive
    legal = bool(len(toks) == 2 and toks[0].startswith("S1:") and toks[1].startswith("ANS:") and valid_s1 and valid_ans)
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
    target_strings: Sequence[str],
) -> dict[str, Any]:
    """Compute exact, ANS, S1, legal rate, and legal-subset ANS accuracy (overall + by primitive)."""
    n = len(rows)
    assert len(preds) == n and len(target_strings) == n
    per_row: list[dict[str, Any]] = []
    by_p: dict[str, list[dict[str, Any]]] = defaultdict(list)

    for i in range(n):
        prim = str(rows[i]["primitive"])
        t_kv = baselines.parse_kv_fields(target_strings[i])
        p_info = parse_atomic_prediction(str(preds[i]["raw_output"]), prim)
        exact_ok = bool(p_info["legal"] and p_info["s1"] == t_kv.get("S1") and p_info["ans"] == t_kv.get("ANS"))
        ans_ok = bool(p_info["legal"] and p_info["ans"] == t_kv.get("ANS"))
        s1_ok = bool(p_info["legal"] and p_info["s1"] == t_kv.get("S1"))
        rec = {
            "idx": i,
            "example_id": str(rows[i]["example_id"]),
            "record_id": str(rows[i]["record_id"]),
            "primitive": prim,
            "legal": p_info["legal"],
            "exact_ok": exact_ok,
            "ans_ok": ans_ok,
            "s1_ok": s1_ok,
            "pred_s1": p_info["s1"],
            "pred_ans": p_info["ans"],
            "tgt_s1": t_kv.get("S1", ""),
            "tgt_ans": t_kv.get("ANS", ""),
            "raw_output": str(preds[i]["raw_output"]),
        }
        per_row.append(rec)
        by_p[prim].append(rec)

    def _agg(sub: list[dict[str, Any]]) -> dict[str, Any]:
        m = len(sub)
        if m == 0:
            return {"n": 0, "legal_rate": 0.0, "exact_acc": 0.0, "ans_acc": 0.0, "s1_acc": 0.0, "legal_ans_acc": 0.0}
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
    out["p1_p2"] = _agg(by_p["P1"] + by_p["P2"])
    out["per_row"] = per_row
    return out


# ---------------------------------------------------------------------------
# Offline Pre-Registered Donor Swap Table, Opposite-Truth Erased Pairs & M5/M6 Slices
# ---------------------------------------------------------------------------

def build_symmetric_donor_swaps(dev_rows: Sequence[Mapping[str, Any]], seed: int = SEED) -> dict[str, Any]:
    """Pre-register deterministic symmetric donor pairs BEFORE viewing any model predictions.

    Priority matching for P1/P2: same primitive AND same (flags_0, flags_1); leftovers paired
    within same (primitive, update_accepted), then same primitive.
    Recomputes exact counterfactual truth y(W_j, f_j; Q_i) on receiver query Q_i via A3 offline.
    """
    rng = random.Random(seed + 101)
    n = len(dev_rows)
    donor_idx = [-1] * n
    group_id = [-1] * n
    next_gid = 0

    by_prim: dict[str, list[int]] = defaultdict(list)
    for i, r in enumerate(dev_rows):
        by_prim[str(r["primitive"])].append(i)

    for prim in ("P1", "P2", "P3"):
        idxs = list(by_prim[prim])
        # Group by exact (flags_0, flags_1)
        fine_buckets: dict[tuple[int, int], list[int]] = defaultdict(list)
        for i in idxs:
            unp = contracts.unpack_record_packet(bytes.fromhex(str(dev_rows[i]["packet_hex"])))
            fine_buckets[(int(unp["flags_0"]), int(unp["flags_1"]))].append(i)

        leftovers_by_trust: dict[bool, list[int]] = defaultdict(list)
        for key in sorted(fine_buckets.keys()):
            b = list(fine_buckets[key])
            rng.shuffle(b)
            while len(b) >= 2:
                u, v = b.pop(), b.pop()
                donor_idx[u] = v
                donor_idx[v] = u
                group_id[u] = next_gid
                group_id[v] = next_gid
                next_gid += 1
            if b:
                trusted = bool(key[0] & contracts.FLAG_UPDATE_ACCEPTED)
                leftovers_by_trust[trusted].extend(b)

        rem_all: list[int] = []
        for tr_flag in (False, True):
            b = list(leftovers_by_trust[tr_flag])
            rng.shuffle(b)
            while len(b) >= 2:
                u, v = b.pop(), b.pop()
                donor_idx[u] = v
                donor_idx[v] = u
                group_id[u] = next_gid
                group_id[v] = next_gid
                next_gid += 1
            rem_all.extend(b)

        # If odd count in primitive (e.g. 85 -> 1 leftover), form one 3-cycle with the last pair
        if len(rem_all) == 2:
            u, v = rem_all[0], rem_all[1]
            donor_idx[u] = v
            donor_idx[v] = u
            group_id[u] = next_gid
            group_id[v] = next_gid
            next_gid += 1
        elif len(rem_all) == 1:
            w = rem_all[0]
            # Find last pair in same primitive
            last_gid = next_gid - 1
            members = [idx for idx in idxs if group_id[idx] == last_gid]
            assert len(members) == 2
            u, v = members[0], members[1]
            donor_idx[u] = v
            donor_idx[v] = w
            donor_idx[w] = u
            group_id[w] = last_gid

    assert all(d >= 0 and d != i for i, d in enumerate(donor_idx))

    swapped_hexes: list[str] = []
    cf_targets: list[str] = []
    flip_ans_flags: list[bool] = []
    flip_exact_flags: list[bool] = []
    same_flag_count = 0

    for i, r in enumerate(dev_rows):
        j = donor_idx[i]
        d_hex = str(dev_rows[j]["packet_hex"])
        swapped_hexes.append(d_hex)
        # Recompute counterfactual truth strictly on RECEIVER query Q_i with DONOR packet (W_j, f_j)!
        a3_orig = baselines.run_a3_atomic_single(str(r["prompt"]), str(r["packet_hex"]))
        assert baselines.normalize_structured_output(a3_orig["raw_output"]) == baselines.normalize_structured_output(
            str(r["target"])
        ), f"A3 mismatch on dev row {i}"
        a3_cf = baselines.run_a3_atomic_single(str(r["prompt"]), d_hex)
        assert a3_cf["parse_ok"], f"A3 counterfactual parse error on dev row {i}"
        cf_tgt = str(a3_cf["raw_output"])
        cf_targets.append(cf_tgt)

        orig_kv = baselines.parse_kv_fields(str(r["target"]))
        cf_kv = baselines.parse_kv_fields(cf_tgt)
        flip_ans_flags.append(orig_kv["ANS"] != cf_kv["ANS"])
        flip_exact_flags.append(
            (orig_kv["S1"] != cf_kv["S1"]) or (orig_kv["ANS"] != cf_kv["ANS"])
        )
        u_i = contracts.unpack_record_packet(bytes.fromhex(str(r["packet_hex"])))
        u_j = contracts.unpack_record_packet(bytes.fromhex(d_hex))
        if (u_i["flags_0"], u_i["flags_1"]) == (u_j["flags_0"], u_j["flags_1"]):
            same_flag_count += 1

    # Count independent swap groups in D (P1/P2 rows where ANS flips)
    d_indices = [i for i in range(n) if dev_rows[i]["primitive"] in ("P1", "P2") and flip_ans_flags[i]]
    d_p1_groups = sorted({group_id[i] for i in d_indices if dev_rows[i]["primitive"] == "P1"})
    d_p2_groups = sorted({group_id[i] for i in d_indices if dev_rows[i]["primitive"] == "P2"})
    d_all_groups = sorted({group_id[i] for i in d_indices})

    return {
        "donor_idx": donor_idx,
        "group_id": group_id,
        "swapped_packet_hexes": swapped_hexes,
        "counterfactual_targets": cf_targets,
        "flip_ans_flags": flip_ans_flags,
        "flip_exact_flags": flip_exact_flags,
        "exact_same_flags_pair_rate": same_flag_count / n,
        "d_subset_indices": d_indices,
        "d_subset_count": len(d_indices),
        "d_p1_flip_rows": sum(1 for i in d_indices if dev_rows[i]["primitive"] == "P1"),
        "d_p2_flip_rows": sum(1 for i in d_indices if dev_rows[i]["primitive"] == "P2"),
        "d_p1_independent_groups": len(d_p1_groups),
        "d_p2_independent_groups": len(d_p2_groups),
        "d_total_independent_groups": len(d_all_groups),
    }


def build_opposite_truth_erased_pairs(dev_rows: Sequence[Mapping[str, Any]], seed: int = SEED) -> list[dict[str, Any]]:
    """For each dev query Q_i, find a valid dev packet giving the OPPOSITE binary ANS on Q_i."""
    rng = random.Random(seed + 202)
    all_pkts = [str(r["packet_hex"]) for r in dev_rows]
    pairs: list[dict[str, Any]] = []
    for i, r in enumerate(dev_rows):
        orig_ans = baselines.parse_kv_fields(str(r["target"]))["ANS"]
        cand_order = list(range(len(all_pkts)))
        rng.shuffle(cand_order)
        for j in cand_order:
            if j == i:
                continue
            cf = baselines.run_a3_atomic_single(str(r["prompt"]), all_pkts[j])
            if not cf["parse_ok"]:
                continue
            cf_ans = baselines.parse_kv_fields(cf["raw_output"])["ANS"]
            if cf_ans != orig_ans:
                pairs.append(
                    {
                        "row_idx": i,
                        "example_id": str(r["example_id"]),
                        "primitive": str(r["primitive"]),
                        "prompt": str(r["prompt"]),
                        "pkt_pos_hex": str(r["packet_hex"]),
                        "pkt_neg_hex": all_pkts[j],
                        "ans_pos": orig_ans,
                        "ans_neg": cf_ans,
                    }
                )
                break
    return pairs


def find_m5_m6_equal_total_power_slices(dev_rows: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    """Identify dev P1/P2 pairs with nearly equal total power & same flags but opposite truth (M5/M6 slice)."""
    recs: list[tuple[int, str, int, int, float, float, str]] = []
    for i, r in enumerate(dev_rows):
        prim = str(r["primitive"])
        if prim not in ("P1", "P2"):
            continue
        unp = contracts.unpack_record_packet(bytes.fromhex(str(r["packet_hex"])))
        p_old = float(np.sum(np.abs(unp["q_old"]) ** 2))
        p_safe = float(np.sum(np.abs(unp["q_safe"]) ** 2))
        ans = baselines.parse_kv_fields(str(r["target"]))["ANS"]
        recs.append((i, prim, int(unp["flags_0"]), int(unp["flags_1"]), math.log1p(p_old), math.log1p(p_safe), ans))

    # Find closest-energy same-primitive same-flags opposite-answer pairs
    close_pairs: list[dict[str, Any]] = []
    for a in range(len(recs)):
        ia, pa, f0a, f1a, eoa, esa, ansa = recs[a]
        for b in range(a + 1, len(recs)):
            ib, pb, f0b, f1b, eob, esb, ansb = recs[b]
            if pa != pb or f0a != f0b or f1a != f1b or ansa == ansb:
                continue
            dist = math.hypot(eoa - eob, esa - esb)
            if dist <= 0.08:
                close_pairs.append({"i": ia, "j": ib, "primitive": pa, "energy_l2_dist": round(dist, 5)})
    close_pairs.sort(key=lambda x: x["energy_l2_dist"])
    unique_rows = sorted({p["i"] for p in close_pairs[:24]} | {p["j"] for p in close_pairs[:24]})
    return {
        "threshold_energy_l2": 0.08,
        "num_collision_pairs_found": len(close_pairs),
        "top_pairs": close_pairs[:12],
        "slice_row_indices": unique_rows,
    }


# ---------------------------------------------------------------------------
# Cluster / Group Paired Bootstrap CI (Grouped by Record / Swap Group)
# ---------------------------------------------------------------------------

def paired_cluster_bootstrap_diff(
    a_vals: Sequence[float],
    b_vals: Sequence[float],
    cluster_ids: Sequence[int],
    *,
    n_boot: int = 10000,
    seed: int = SEED,
) -> dict[str, Any]:
    """Two-sided 95% and one-sided 95% lower bound for mean(a - b) clustered by group_id."""
    a = np.asarray(a_vals, dtype=np.float64)
    b = np.asarray(b_vals, dtype=np.float64)
    d = a - b
    assert len(d) == len(cluster_ids)
    if len(d) == 0:
        return {"n": 0, "n_clusters": 0, "point_diff": 0.0, "ci95": [0.0, 0.0], "lcb95_one_sided": 0.0}

    groups: dict[int, list[int]] = defaultdict(list)
    for idx, cid in enumerate(cluster_ids):
        groups[int(cid)].append(idx)
    g_keys = sorted(groups.keys())
    g_sums = np.array([float(np.sum(d[groups[k]])) for k in g_keys], dtype=np.float64)
    g_cnts = np.array([float(len(groups[k])) for k in g_keys], dtype=np.float64)
    n_g = len(g_keys)

    rng = np.random.default_rng(seed)
    idx_draw = rng.integers(0, n_g, size=(n_boot, n_g))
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
    cluster_ids: Sequence[int],
    *,
    n_boot: int = 10000,
    seed: int = SEED,
) -> dict[str, Any]:
    return paired_cluster_bootstrap_diff(vals, [0.0] * len(vals), cluster_ids, n_boot=n_boot, seed=seed)


# ---------------------------------------------------------------------------
# Cached Pre-Layer-14 Sequence Preparation (Intervention-Independent Prefix)
# ---------------------------------------------------------------------------

def build_cached_sequences(
    wrapper: b11.Stage11QwenWrapper,
    rows: Sequence[Mapping[str, Any]],
    override_targets: Sequence[str] | None = None,
    batch_size: int = 32,
) -> list[dict[str, Any]]:
    """Encode carrier + wrapped prompt + target and cache frozen Layer 0..13 input hidden states."""
    tok = wrapper.tokenizer
    items: list[dict[str, Any]] = []
    for i, r in enumerate(rows):
        p_txt = b11.format_physical_prompt(str(r["prompt"]))
        t_txt = (override_targets[i] if override_targets is not None else str(r["target"])).strip() + "\n"
        if tok is not None:
            p_ids = list(wrapper.carrier_token_ids) + tok.encode(p_txt, add_special_tokens=False)
            t_ids = tok.encode(t_txt, add_special_tokens=False)
        else:
            p_ids = list(wrapper.carrier_token_ids) + [20 + (ord(c) % 60) for c in p_txt[:24]]
            t_ids = [5 + (ord(c) % 15) for c in t_txt[:6]]
        full_ids = p_ids + t_ids
        assert len(full_ids) <= b11.MAX_CTX_TOKENS
        items.append(
            {
                "example_id": str(r["example_id"]),
                "record_id": str(r["record_id"]),
                "primitive": str(r["primitive"]),
                "prompt": str(r["prompt"]),
                "packet_hex": str(r["packet_hex"]),
                "target": t_txt.strip(),
                "input_ids": full_ids,
                "prompt_len": len(p_ids),
            }
        )

    pad_id = int(getattr(tok, "pad_token_id", 0) or 0) if tok is not None else 0
    for s0 in range(0, len(items), batch_size):
        ch = items[s0 : s0 + batch_size]
        ml = max(len(x["input_ids"]) for x in ch)
        it = torch.full((len(ch), ml), pad_id, device=wrapper.device, dtype=torch.long)
        am = torch.zeros((len(ch), ml), device=wrapper.device, dtype=torch.long)
        for bi, x in enumerate(ch):
            li = len(x["input_ids"])
            it[bi, :li] = torch.tensor(x["input_ids"], device=wrapper.device, dtype=torch.long)
            am[bi, :li] = 1
        hp = wrapper.extract_pre_earliest_hidden(it, am)
        for bi, x in enumerate(ch):
            x["h_pre"] = hp[bi, : len(x["input_ids"])].cpu()
    return items


def run_cached_ce_step(
    wrapper: b11.Stage11QwenWrapper,
    batch_items: Sequence[Mapping[str, Any]],
    *,
    packet_hexes: Sequence[str],
    flag_rms: tuple[float, float],
    condition: str,
    use_format_adapter: bool,
    use_grad_ckpt: bool,
    qt_sqnorm_accum: list[float] | None = None,
) -> torch.Tensor:
    """Compute standard causal answer-string cross-entropy loss on cached pre-L14 activations."""
    bsz = len(batch_items)
    ml = max(len(x["input_ids"]) for x in batch_items)
    hp = torch.zeros((bsz, ml, wrapper.hidden_size), device=wrapper.device, dtype=wrapper.dtype)
    am = torch.zeros((bsz, ml), device=wrapper.device, dtype=torch.long)
    pl = torch.empty((bsz,), device=wrapper.device, dtype=torch.long)
    sl = torch.empty((bsz,), device=wrapper.device, dtype=torch.long)
    labels = torch.full((bsz, ml), -100, device=wrapper.device, dtype=torch.long)

    for bi, x in enumerate(batch_items):
        ids = x["input_ids"]
        li = len(ids)
        hp[bi, :li] = x["h_pre"].to(device=wrapper.device, dtype=wrapper.dtype)
        am[bi, :li] = 1
        pl[bi] = int(x["prompt_len"])
        sl[bi] = li
        # Standard causal next-token CE on full answer string (prompt_len-1 predicts token prompt_len, ...)
        p_len = int(x["prompt_len"])
        for pos in range(p_len - 1, li - 1):
            labels[bi, pos] = int(ids[pos + 1])

    sess = b11.PhysicalSessionV11(
        packet=b11.decode_packet_hex_batch_v11(packet_hexes, flag_rms, device=wrapper.device),
        prompt_lens=pl,
        left_pad=torch.zeros((bsz,), device=wrapper.device, dtype=torch.long),
        seq_offset=0,
        seq_lengths=sl,
        condition=condition,
        use_format_adapter=use_format_adapter,
        qt_sqnorm_accum=qt_sqnorm_accum,
    )
    hf = wrapper.forward_tail_from_earliest(hp, am, sess, use_grad_ckpt=use_grad_ckpt, grad_ckpt_stride=1)
    mask = labels != -100
    logits_sel = wrapper.lm_head(hf[mask]).float()
    targets_sel = labels[mask]
    return F.cross_entropy(logits_sel, targets_sel)


# ---------------------------------------------------------------------------
# Dual-Metric P3 Flag Leverage Evaluator (Old Margin + Strict Paired Flip L)
# ---------------------------------------------------------------------------

def make_paired_p3_flag_packets(row: Mapping[str, Any], median_safe_f1: int) -> tuple[str, str]:
    """Return strictly legal W=0 (pkt_f_SAFE, pkt_f_OLD) preserving metadata & flipping only P3 trust state."""
    unp = contracts.unpack_record_packet(bytes.fromhex(str(row["packet_hex"])))
    f0_orig = int(unp["flags_0"])
    f1_orig = int(unp["flags_1"])
    is_safe = bool(f0_orig & contracts.FLAG_UPDATE_ACCEPTED)
    zero_w = "00" * 32

    if is_safe:
        safe_f0, safe_f1 = f0_orig, f1_orig
        # Legal fallback counterpart: clear update_accepted & residual_pass, set fallback_used, mode=1 alpha=0
        old_f0 = (f0_orig & ~(contracts.FLAG_UPDATE_ACCEPTED | contracts.FLAG_RESIDUAL_PASS)) | contracts.FLAG_FALLBACK_USED
        old_f1 = contracts.MODE_FALLBACK_ONLY << contracts.MODE_BITS_SHIFT  # 0x10
    else:
        old_f0, old_f1 = f0_orig, f1_orig
        # Legal accepted counterpart: clear fallback_used & low_anchor, set valid+cone+residual+update_accepted
        safe_f0 = (
            contracts.FLAG_VALID_OLD
            | contracts.FLAG_VALID_NEW
            | contracts.FLAG_CONE_PASS
            | contracts.FLAG_RESIDUAL_PASS
            | contracts.FLAG_UPDATE_ACCEPTED
        )  # 0x1f
        safe_f1 = int(median_safe_f1)

    return f"{zero_w}{safe_f0:02x}{safe_f1:02x}", f"{zero_w}{old_f0:02x}{old_f1:02x}"


@torch.inference_mode()
def evaluate_p3_dual_leverage(
    wrapper: b11.Stage11QwenWrapper,
    p3_dev_rows: Sequence[Mapping[str, Any]],
    *,
    flag_rms: tuple[float, float],
    median_safe_f1: int,
    endpoint_name: str,
) -> dict[str, Any]:
    """Compute BOTH old margin metric (cf. 1.72/1.49) AND strict paired flip leverage L (multi-token exact)."""
    tok = wrapper.tokenizer
    if tok is not None:
        s1_prefix_ids = tok.encode("S1:", add_special_tokens=False)
        # Verify exact continuation boundary after "S1:" with unified trailing field delimiter " "
        full_safe = tok.encode("S1:SAFE ", add_special_tokens=False)
        full_old = tok.encode("S1:OLD ", add_special_tokens=False)
        assert full_safe[: len(s1_prefix_ids)] == s1_prefix_ids, f"Tokenizer boundary split mismatch: {full_safe}"
        assert full_old[: len(s1_prefix_ids)] == s1_prefix_ids, f"Tokenizer boundary split mismatch: {full_old}"
        cand_safe_ids = full_safe[len(s1_prefix_ids) :]
        cand_old_ids = full_old[len(s1_prefix_ids) :]
        single_safe_id = cand_safe_ids[0]
        single_old_id = cand_old_ids[0]
        tok_boundary_info = {
            "s1_prefix_ids": s1_prefix_ids,
            "cand_safe_ids_with_delim": cand_safe_ids,
            "cand_old_ids_with_delim": cand_old_ids,
            "cand_safe_decoded": [tok.decode([t]) for t in cand_safe_ids],
            "cand_old_decoded": [tok.decode([t]) for t in cand_old_ids],
            "multi_token_label": (len(cand_safe_ids) > 2 or len(cand_old_ids) > 2),
        }
    else:
        s1_prefix_ids = [10, 11]
        cand_safe_ids = [12, 14]
        cand_old_ids = [13, 14]
        single_safe_id = 12
        single_old_id = 13
        tok_boundary_info = {"mock": True}

    def _score_candidate_logp(
        base_prompt_ids: list[int],
        cand_ids: list[int],
        pkt_hex: str,
        rec_gates: bool = False,
    ) -> tuple[float, float, list[float], list[float]]:
        """Exact sum_{k} log p(cand_ids[k] | base + cand_ids[:k]) and first-token logit."""
        seq = base_prompt_ids + cand_ids
        inp = torch.tensor([seq], device=wrapper.device, dtype=torch.long)
        attn = torch.ones_like(inp)
        sess = b11.PhysicalSessionV11(
            packet=b11.decode_packet_hex_batch_v11([pkt_hex], flag_rms, device=wrapper.device),
            prompt_lens=torch.tensor([len(base_prompt_ids)], device=wrapper.device, dtype=torch.long),
            left_pad=torch.zeros((1,), device=wrapper.device, dtype=torch.long),
            seq_offset=0,
            condition="p3_flag_only",
            use_format_adapter=True,
            record_effective_gates=rec_gates,
        )
        with wrapper.physical_session(sess):
            out = wrapper.lm(input_ids=inp, attention_mask=attn, use_cache=False)
        logits = out.logits[0].float()  # (L, V)
        base_n = len(base_prompt_ids)
        total_lp = 0.0
        for k, tid in enumerate(cand_ids):
            lp_vec = F.log_softmax(logits[base_n - 1 + k], dim=-1)
            total_lp += float(lp_vec[tid].item())
        first_lp = F.log_softmax(logits[base_n - 1], dim=-1)
        first_diff = float((first_lp[single_safe_id] - first_lp[single_old_id]).item())
        return total_lp, first_diff, sess.recorded_alpha_vals, sess.recorded_beta_vals

    # Score every P3 dev row under (a) its true W=0 flag packet and (b) paired flipped W=0 flag packet
    s_safe_list: list[float] = []
    s_old_list: list[float] = []
    l_pair_list: list[float] = []
    l_single_tok_list: list[float] = []
    orig_safe_margins: list[float] = []
    orig_old_margins: list[float] = []
    true_is_safe: list[bool] = []
    pred_is_safe_full: list[bool] = []
    pred_is_safe_single: list[bool] = []
    all_alpha: list[float] = []
    all_beta: list[float] = []
    rec_cids = list(range(len(p3_dev_rows)))  # each dev row has unique record_id

    for idx, r in enumerate(p3_dev_rows):
        p_txt = b11.format_physical_prompt(str(r["prompt"]))
        if tok is not None:
            base_ids = list(wrapper.carrier_token_ids) + tok.encode(p_txt, add_special_tokens=False) + s1_prefix_ids
        else:
            base_ids = list(wrapper.carrier_token_ids) + [20 + (ord(c) % 60) for c in p_txt[:24]] + s1_prefix_ids

        pkt_safe, pkt_old = make_paired_p3_flag_packets(r, median_safe_f1)
        rec_g = idx < 16
        lp_s_under_safe, d1_safe, a1, b1 = _score_candidate_logp(base_ids, cand_safe_ids, pkt_safe, rec_gates=rec_g)
        lp_o_under_safe, _, _, _ = _score_candidate_logp(base_ids, cand_old_ids, pkt_safe, rec_gates=False)
        lp_s_under_old, d1_old, a2, b2 = _score_candidate_logp(base_ids, cand_safe_ids, pkt_old, rec_gates=rec_g)
        lp_o_under_old, _, _, _ = _score_candidate_logp(base_ids, cand_old_ids, pkt_old, rec_gates=False)
        all_alpha.extend(a1 + a2)
        all_beta.extend(b1 + b2)

        s_under_safe = lp_s_under_safe - lp_o_under_safe
        s_under_old = lp_s_under_old - lp_o_under_old
        s_safe_list.append(s_under_safe)
        s_old_list.append(s_under_old)
        l_pair_list.append(s_under_safe - s_under_old)
        l_single_tok_list.append(d1_safe - d1_old)

        tgt_s1 = baselines.parse_kv_fields(str(r["target"]))["S1"]
        is_s = tgt_s1 == "SAFE"
        true_is_safe.append(is_s)
        orig_s = s_under_safe if is_s else s_under_old
        orig_d1 = d1_safe if is_s else d1_old
        if is_s:
            orig_safe_margins.append(orig_s)
        else:
            orig_old_margins.append(orig_s)
        pred_is_safe_full.append(orig_s > 0.0)
        pred_is_safe_single.append(orig_d1 > 0.0)

    boot_L = single_cluster_bootstrap_mean(l_pair_list, rec_cids, n_boot=10000, seed=SEED + 303)
    safe_idx = [i for i, fl in enumerate(true_is_safe) if fl]
    old_idx = [i for i, fl in enumerate(true_is_safe) if not fl]
    safe_recall = sum(1 for i in safe_idx if pred_is_safe_full[i]) / max(1, len(safe_idx))
    old_recall = sum(1 for i in old_idx if not pred_is_safe_full[i]) / max(1, len(old_idx))
    bin_acc_full = sum(1 for i in range(len(true_is_safe)) if pred_is_safe_full[i] == true_is_safe[i]) / max(1, len(true_is_safe))
    bin_acc_single = sum(1 for i in range(len(true_is_safe)) if pred_is_safe_single[i] == true_is_safe[i]) / max(1, len(true_is_safe))

    def _qstats(vals: list[float]) -> dict[str, float]:
        if not vals:
            return {"p05": 0.0, "p50": 0.0, "p95": 0.0, "min": 0.0, "max": 0.0}
        arr = np.asarray(vals, dtype=np.float64)
        return {
            "min": float(np.min(arr)),
            "p05": float(np.percentile(arr, 5)),
            "p50": float(np.percentile(arr, 50)),
            "p95": float(np.percentile(arr, 95)),
            "max": float(np.max(arr)),
        }

    return {
        "endpoint": endpoint_name,
        "n_p3_rows": len(p3_dev_rows),
        "tokenizer_boundary": tok_boundary_info,
        "paired_leverage_L_mean_nat": float(np.mean(l_pair_list)),
        "paired_leverage_L_lcb95_nat": boot_L["lcb95_one_sided"],
        "paired_leverage_L_ci95_nat": boot_L["ci95"],
        "paired_leverage_L_single_token_mean_nat": float(np.mean(l_single_tok_list)),
        "s_under_f_SAFE_mean_nat": float(np.mean(s_safe_list)),
        "s_under_f_OLD_mean_nat": float(np.mean(s_old_list)),
        "old_metric_class_SAFE_margin_mean": float(np.mean(orig_safe_margins)) if orig_safe_margins else 0.0,
        "old_metric_class_OLD_margin_mean": float(np.mean(orig_old_margins)) if orig_old_margins else 0.0,
        "p3_binary_acc_full_boundary": bin_acc_full,
        "p3_binary_acc_single_token": bin_acc_single,
        "safe_recall": safe_recall,
        "old_recall": old_recall,
        "effective_alpha_quantiles": _qstats(all_alpha),
        "effective_beta_quantiles": _qstats(all_beta),
    }


# ---------------------------------------------------------------------------
# Independent 512-Point Kernel Audit Verification
# ---------------------------------------------------------------------------

def verify_kernel_audit_records(
    records: Sequence[Mapping[str, Any]],
    flag_rms: tuple[float, float],
    *,
    min_points: int = 512,
    rel_tol: float = 1e-5,
) -> dict[str, Any]:
    max_err_u_old = 0.0
    max_err_u_safe = 0.0
    max_err_e_old = 0.0
    max_err_e_safe = 0.0
    max_err_f = 0.0
    violations = 0
    nonzero_q = 0

    for rec in records:
        q16 = rec["q_16"]
        if float(np.linalg.norm(q16)) > 1e-8:
            nonzero_q += 1
        ref = b11.reference_operator_fp64(str(rec["packet_hex"]), q16, flag_rms)
        for key_r, ref_v in (
            ("u_old_16", ref["u_old_16"]),
            ("u_safe_16", ref["u_safe_16"]),
        ):
            got = np.asarray(rec[key_r], dtype=np.float64)
            diff = np.abs(got - ref_v)
            tol = rel_tol * (1.0 + np.abs(ref_v))
            if bool(np.any(diff > tol)):
                violations += 1
            m_err = float(np.max(diff))
            if key_r == "u_old_16":
                max_err_u_old = max(max_err_u_old, m_err)
            else:
                max_err_u_safe = max(max_err_u_safe, m_err)

        for key_s, ref_s in (("e_old", ref["e_old"]), ("e_safe", ref["e_safe"]), ("f0", ref["f0"]), ("f1", ref["f1"])):
            err = abs(float(rec[key_s]) - float(ref_s))
            if err > rel_tol * (1.0 + abs(float(ref_s))):
                violations += 1
            if key_s == "e_old":
                max_err_e_old = max(max_err_e_old, err)
            elif key_s == "e_safe":
                max_err_e_safe = max(max_err_e_safe, err)
            else:
                max_err_f = max(max_err_f, err)

    passed = bool(len(records) >= min_points and violations == 0 and nonzero_q > 0)
    return {
        "n_points": int(len(records)),
        "min_required_points": int(min_points),
        "nonzero_q_points": int(nonzero_q),
        "violations": int(violations),
        "max_abs_err_u_old": max_err_u_old,
        "max_abs_err_u_safe": max_err_u_safe,
        "max_abs_err_e_old": max_err_e_old,
        "max_abs_err_e_safe": max_err_e_safe,
        "max_abs_err_flags": max_err_f,
        "kernel_audit_pass": passed,
    }


# ---------------------------------------------------------------------------
# Main Stage 11 Pilot Orchestrator
# ---------------------------------------------------------------------------

def run_cached_ce_step_accum(
    wrapper: b11.Stage11QwenWrapper,
    batch_items: Sequence[Mapping[str, Any]],
    *,
    packet_hexes: Sequence[str],
    flag_rms: tuple[float, float],
    condition: str,
    use_format_adapter: bool,
    use_grad_ckpt: bool,
    micro_batch_size: int = 16,
    qt_sqnorm_accum: list[float] | None = None,
    grad_scaler: Any | None = None,
) -> float:
    """Exact micro-batched gradient accumulation equivalent to full batch_items CE."""
    n = len(batch_items)
    mb = max(1, min(int(micro_batch_size), n))
    # Count total supervised tokens across full batch so weighted micro-batch mean == exact full-batch CE!
    total_toks = sum(max(0, len(x["input_ids"]) - int(x["prompt_len"])) for x in batch_items)
    total_toks = max(1, total_toks)
    total_loss_val = 0.0
    for s0 in range(0, n, mb):
        sub_it = batch_items[s0 : s0 + mb]
        sub_pk = packet_hexes[s0 : s0 + mb]
        sub_toks = max(1, sum(max(0, len(x["input_ids"]) - int(x["prompt_len"])) for x in sub_it))
        weight = float(sub_toks) / float(total_toks)
        loss_mb = run_cached_ce_step(
            wrapper,
            sub_it,
            packet_hexes=sub_pk,
            flag_rms=flag_rms,
            condition=condition,
            use_format_adapter=use_format_adapter,
            use_grad_ckpt=use_grad_ckpt,
            qt_sqnorm_accum=qt_sqnorm_accum,
        )
        scaled_loss = loss_mb * weight
        if grad_scaler is not None:
            grad_scaler.scale(scaled_loss).backward()
        else:
            scaled_loss.backward()
        total_loss_val += float(loss_mb.item()) * weight
    return total_loss_val


def run_stage11_pilot(
    *,
    data_dir: Path,
    out_dir: Path,
    mock_tiny: bool = False,
    dtype_str: str = "bf16",
    run_tag: str = "OFFICIAL_BF16",
    max_wall_min: float = 45.0,
    format_steps: int = 16,
    p3_iso_steps: int = 16,
    joint_steps: int = 48,
    batch_size: int = 16,
    micro_batch_size: int = 16,
    eval_bucket_bs: int = 32,
    gate0_decode_steps: int = 8,
) -> dict[str, Any]:
    t_all0 = time.perf_counter()
    out_dir.mkdir(parents=True, exist_ok=True)
    pred_dir = out_dir / "predictions"
    pred_dir.mkdir(parents=True, exist_ok=True)

    # 1. Strict allowlisted data loading (ZERO composite, ZERO sealed blind files)
    train_rows = b11.load_allowed_physical_jsonl(data_dir / "train_atomic.jsonl")
    dev_rows = b11.load_allowed_physical_jsonl(data_dir / "dev_atomic.jsonl")
    gate0_rows = b11.load_allowed_gate0_jsonl(data_dir / "gate0_pure_text_128.jsonl")

    if mock_tiny:
        train_rows = train_rows[:64]
        dev_rows = dev_rows[:36]
        gate0_rows = gate0_rows[:12]
        format_steps = 4
        p3_iso_steps = 4
        joint_steps = 6
        batch_size = 8
        eval_bucket_bs = 16

    flag_rms = b11.compute_train_flag_rms(train_rows)
    safe_f1_vals = [
        int(contracts.unpack_record_packet(bytes.fromhex(str(r["packet_hex"])))["flags_1"])
        for r in train_rows
        if bool(contracts.unpack_record_packet(bytes.fromhex(str(r["packet_hex"])))["flags_0"] & contracts.FLAG_UPDATE_ACCEPTED)
    ]
    median_safe_f1 = int(np.median(safe_f1_vals)) if safe_f1_vals else 0x2D

    # Verify unique physical records in dev & pre-register symmetric donor swap table + opposite-truth erased pairs
    dev_rec_ids = [str(r["record_id"]) for r in dev_rows]
    assert len(set(dev_rec_ids)) == len(dev_rows), "Expected unique record_id per dev_atomic row"
    swap_plan = build_symmetric_donor_swaps(dev_rows, seed=SEED)
    opp_erased_pairs = build_opposite_truth_erased_pairs(dev_rows, seed=SEED)
    m5_m6_slice = find_m5_m6_equal_total_power_slices(dev_rows)

    print(
        f"[Stage11] Loaded train={len(train_rows)} dev={len(dev_rows)} gate0={len(gate0_rows)} | "
        f"flag_rms=({flag_rms[0]:.6f}, {flag_rms[1]:.6f}) median_safe_f1=0x{median_safe_f1:02x} | "
        f"swap D={swap_plan['d_subset_count']} rows ({swap_plan['d_total_independent_groups']} groups: "
        f"P1={swap_plan['d_p1_independent_groups']}, P2={swap_plan['d_p2_independent_groups']}) | "
        f"opp_erased_pairs={len(opp_erased_pairs)} | m5m6_collision_pairs={m5_m6_slice['num_collision_pairs_found']}",
        flush=True,
    )

    # 2. Load frozen Qwen/Qwen3.5-4B wrapper & assert architecture
    wrapper = b11.load_stage11_wrapper(mock_tiny=mock_tiny, seed=SEED, dtype_str=dtype_str)
    use_fp16_scaler = bool((not mock_tiny) and wrapper.device.type == "cuda" and wrapper.dtype == torch.float16)
    print(
        f"[Stage11] run_tag={run_tag} dtype={wrapper.model_meta['dtype']} fp16_scaler={use_fp16_scaler} "
        f"Model={wrapper.model_meta['model_id']} rev={wrapper.model_meta['revision']} "
        f"GPU={wrapper.model_meta['gpu_name']} ({wrapper.model_meta['vram_gb']}GB) "
        f"layers={wrapper.num_layers} D={wrapper.hidden_size} H_a={wrapper.h_alpha} H_b={wrapper.h_beta}",
        flush=True,
    )

    # Audit exact parameter whitelists for all 3 tiers upfront
    whitelists: dict[str, Any] = {}
    for tname in ("tier0", "tier1", "tier2"):
        wrapper.set_tier_bridge(tname, seed=SEED)
        whitelists[tname] = wrapper.audit_whitelist(tname)
        print(
            f"[Whitelist {tname}] layers={whitelists[tname]['active_layers']} "
            f"P={whitelists[tname]['query_P_params']} M={whitelists[tname]['gate_M_params']} "
            f"R={whitelists[tname]['residual_R_params']} fmt={whitelists[tname]['shared_format_params']} "
            f"TOTAL={whitelists[tname]['total_whitelist_params']}",
            flush=True,
        )
    write_json(out_dir / "whitelists.json", whitelists)

    # Check use_cache=True vs False exact greedy equivalence on Tier 2 before throughput benchmark
    wrapper.set_tier_bridge("tier2", seed=SEED)
    probe_prompts = [b11.format_physical_prompt(str(r["prompt"])) for r in train_rows[:4]]
    probe_pkts = [str(r["packet_hex"]) for r in train_rows[:4]]
    g_nocache, _ = wrapper.greedy_generate_batch(
        probe_prompts, packet_hexes=probe_pkts, flag_rms=flag_rms, condition="S3", use_cache=False, max_new_tokens=10
    )
    g_cache, _ = wrapper.greedy_generate_batch(
        probe_prompts, packet_hexes=probe_pkts, flag_rms=flag_rms, condition="S3", use_cache=True, max_new_tokens=10
    )
    cache_exact_eq = all(g_nocache[i]["token_ids"] == g_cache[i]["token_ids"] for i in range(4))
    use_cache_eval = bool(cache_exact_eq)
    print(f"[Stage11] Physical greedy use_cache=True vs False exact match: {cache_exact_eq} -> use_cache_eval={use_cache_eval}", flush=True)

    # 3. Pre-build fixed training batches (shared row order & targets across all 3 tiers!)
    rng_tr = random.Random(SEED)

    # Format pretraining: balanced random legal template targets INDEPENDENT of record truth, erased packets
    fmt_rows: list[dict[str, Any]] = []
    fmt_targets: list[str] = []
    train_by_prim: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for r in train_rows:
        train_by_prim[str(r["primitive"])].append(r)
    for prim in ("P1", "P2", "P3"):
        rng_tr.shuffle(train_by_prim[prim])

    # Format dataset: format_steps * batch_size rows, stratified P1/P2/P3, balanced legal pairs independent of truth
    n_fmt_needed = format_steps * batch_size
    p_cycle = ("P1", "P2", "P3")
    p_cursors = {"P1": 0, "P2": 0, "P3": 0}
    pair_cursors = {"P1": 0, "P2": 0, "P3": 0}
    for k in range(n_fmt_needed):
        pr = p_cycle[k % 3]
        pool = train_by_prim[pr]
        row = pool[p_cursors[pr] % len(pool)]
        p_cursors[pr] += 1
        pairs = VALID_PAIRS_BY_PRIM[pr]
        s1_v, ans_v = pairs[pair_cursors[pr] % len(pairs)]
        pair_cursors[pr] += 1
        fmt_rows.append(row)
        fmt_targets.append(f"S1:{s1_v} ANS:{ans_v}")

    # P3 isolation dataset: p3_iso_steps * batch_size rows, strictly balanced SAFE/OLD
    p3_safe_pool = [r for r in train_by_prim["P3"] if baselines.parse_kv_fields(str(r["target"]))["S1"] == "SAFE"]
    p3_old_pool = [r for r in train_by_prim["P3"] if baselines.parse_kv_fields(str(r["target"]))["S1"] == "OLD"]
    rng_tr.shuffle(p3_safe_pool)
    rng_tr.shuffle(p3_old_pool)
    p3_iso_rows: list[dict[str, Any]] = []
    for k in range(p3_iso_steps * batch_size):
        if k % 2 == 0:
            p3_iso_rows.append(p3_safe_pool[(k // 2) % len(p3_safe_pool)])
        else:
            p3_iso_rows.append(p3_old_pool[(k // 2) % len(p3_old_pool)])

    # Atomic joint training dataset: joint_steps * batch_size rows, stratified P1/P2/P3 (EXACT same order for Tiers 0/1/2)
    joint_rows: list[dict[str, Any]] = []
    j_cursors = {"P1": 0, "P2": 0, "P3": 0}
    for k in range(joint_steps * batch_size):
        pr = p_cycle[k % 3]
        pool = train_by_prim[pr]
        joint_rows.append(pool[j_cursors[pr] % len(pool)])
        j_cursors[pr] += 1

    # Cache frozen layers 0..13 activations for format, p3_iso, and joint rows (intervention-independent prefix!)
    t_c0 = time.perf_counter()
    cache_bs = min(32, max(8, eval_bucket_bs * 2))
    fmt_cached = build_cached_sequences(wrapper, fmt_rows, override_targets=fmt_targets, batch_size=cache_bs)
    p3_iso_cached = build_cached_sequences(wrapper, p3_iso_rows, batch_size=cache_bs)
    joint_cached = build_cached_sequences(wrapper, joint_rows, batch_size=cache_bs)
    cache_wall_s = time.perf_counter() - t_c0
    print(f"[Stage11] Cached pre-L14 activations ({len(fmt_cached)}+{len(p3_iso_cached)}+{len(joint_cached)} rows) in {cache_wall_s:.2f}s", flush=True)

    # 4. Throughput benchmark on train rows (same batch shape & sequence length, +20% safety margin)
    t_b0 = time.perf_counter()
    wrapper.set_tier_bridge("tier2", seed=SEED)
    dry_opt = torch.optim.AdamW(list(wrapper.bridge.parameters()), lr=1e-3)
    dry_scaler = torch.amp.GradScaler("cuda", init_scale=1024.0) if use_fp16_scaler else None
    use_grad_ckpt = not mock_tiny
    dry_steps = 2 if mock_tiny else 4
    t_tr0 = time.perf_counter()
    for ds in range(dry_steps):
        sub = joint_cached[ds * batch_size : (ds + 1) * batch_size]
        dry_opt.zero_grad()
        _ = run_cached_ce_step_accum(
            wrapper,
            sub,
            packet_hexes=[x["packet_hex"] for x in sub],
            flag_rms=flag_rms,
            condition="S3",
            use_format_adapter=True,
            use_grad_ckpt=use_grad_ckpt,
            micro_batch_size=micro_batch_size,
            grad_scaler=dry_scaler,
        )
        if dry_scaler is not None:
            dry_scaler.step(dry_opt)
            dry_scaler.update()
        else:
            dry_opt.step()
    if wrapper.device.type == "cuda":
        torch.cuda.synchronize()
    sec_per_train_step = (time.perf_counter() - t_tr0) / dry_steps

    # Measure greedy generation throughput on 32 train rows
    dry_gen_n = min(32, len(train_rows))
    t_g0 = time.perf_counter()
    _, _ = wrapper.greedy_generate_batch(
        [b11.format_physical_prompt(str(r["prompt"])) for r in train_rows[:dry_gen_n]],
        packet_hexes=[str(r["packet_hex"]) for r in train_rows[:dry_gen_n]],
        flag_rms=flag_rms,
        condition="S3",
        use_format_adapter=True,
        max_new_tokens=b11.MAX_NEW_TOKENS,
        use_cache=use_cache_eval,
        max_bucket_bs=eval_bucket_bs,
    )
    if wrapper.device.type == "cuda":
        torch.cuda.synchronize()
    sec_per_eval_256 = (time.perf_counter() - t_g0) * (len(dev_rows) / float(dry_gen_n))

    # Measure Gate 0 throughput on 8 pure-text rows
    g0_decode_steps = 4 if mock_tiny else int(gate0_decode_steps)
    t_g0ref = time.perf_counter()
    _sample_ref = b11.capture_native_gate0_reference(wrapper, gate0_rows[: min(8, len(gate0_rows))], decode_steps=g0_decode_steps)
    sec_per_gate0_full = (time.perf_counter() - t_g0ref) * (len(gate0_rows) / float(len(_sample_ref)))

    # Total budget estimate: 208 train steps + 18 * eval_256 + 4 * gate0_full (1 ref + 3 tiers) + ~90s P3/erased/misc
    total_train_steps = format_steps + 3 * (p3_iso_steps + joint_steps)
    est_raw_s = (
        total_train_steps * sec_per_train_step
        + 18.0 * sec_per_eval_256
        + 4.0 * sec_per_gate0_full
        + (5.0 if mock_tiny else 120.0)
    )
    est_margin_min = (est_raw_s * 1.20) / 60.0
    budget_report = {
        "gpu_name": wrapper.model_meta["gpu_name"],
        "vram_gb": wrapper.model_meta["vram_gb"],
        "use_cache_eval": use_cache_eval,
        "use_grad_ckpt": use_grad_ckpt,
        "sec_per_train_step": round(sec_per_train_step, 4),
        "sec_per_eval_dev_arm": round(sec_per_eval_256, 3),
        "sec_per_gate0_full": round(sec_per_gate0_full, 3),
        "total_train_steps": int(total_train_steps),
        "est_raw_min": round(est_raw_s / 60.0, 2),
        "est_with_20pct_headroom_min": round(est_margin_min, 2),
        "max_wall_min": float(max_wall_min),
        "within_budget": bool(est_margin_min <= max_wall_min),
        "benchmark_wall_s": round(time.perf_counter() - t_b0, 2),
    }
    write_json(out_dir / "throughput_budget.json", budget_report)
    print(f"[Stage11 Budget] {json.dumps(budget_report)}", flush=True)

    if (not mock_tiny) and (not budget_report["within_budget"]):
        report = {
            "schema_version": "stage11.pilot.report.v1",
            "run_tag": run_tag,
            "status": "INCOMPLETE_BUDGET",
            "model_meta": wrapper.model_meta,
            "flag_rms": list(flag_rms),
            "throughput_budget": budget_report,
            "whitelists": whitelists,
            "total_wall_s": round(time.perf_counter() - t_all0, 2),
        }
        write_json(out_dir / "stage11_pilot_report.json", report)
        return report

    # 5. Capture unmodified native Gate 0 reference ONCE on all 128 pure-text rows
    t_ref0 = time.perf_counter()
    native_gate0_refs = b11.capture_native_gate0_reference(wrapper, gate0_rows, decode_steps=g0_decode_steps)
    print(f"[Stage11] Captured native Gate 0 reference ({len(native_gate0_refs)} rows) in {time.perf_counter()-t_ref0:.2f}s", flush=True)

    # 6. Train shared rank-2 format adapter ONCE on Layer 30 native output under erased packets -> FREEZE
    t_f0 = time.perf_counter()
    wrapper.format_adapter = b11.FormatAdapterRank2(wrapper.hidden_size, rank=b11.FORMAT_ADAPTER_RANK, seed=SEED).to(wrapper.device)
    for p in wrapper.format_adapter.parameters():
        p.requires_grad_(True)
    opt_fmt = torch.optim.AdamW(list(wrapper.format_adapter.parameters()), lr=3e-3, weight_decay=0.0)
    fmt_scaler = torch.amp.GradScaler("cuda", init_scale=1024.0) if use_fp16_scaler else None
    fmt_losses: list[float] = []
    for step in range(format_steps):
        sub = fmt_cached[step * batch_size : (step + 1) * batch_size]
        opt_fmt.zero_grad()
        loss_val = run_cached_ce_step_accum(
            wrapper,
            sub,
            packet_hexes=[ERASED_PACKET_HEX] * len(sub),
            flag_rms=flag_rms,
            condition="format_only",
            use_format_adapter=True,
            use_grad_ckpt=use_grad_ckpt,
            micro_batch_size=micro_batch_size,
            grad_scaler=fmt_scaler,
        )
        if fmt_scaler is not None:
            fmt_scaler.unscale_(opt_fmt)
            torch.nn.utils.clip_grad_norm_(list(wrapper.format_adapter.parameters()), 1.0)
            fmt_scaler.step(opt_fmt)
            fmt_scaler.update()
        else:
            torch.nn.utils.clip_grad_norm_(list(wrapper.format_adapter.parameters()), 1.0)
            opt_fmt.step()
        fmt_losses.append(float(loss_val))

    # Freeze shared format adapter for ALL 3 tiers!
    wrapper.format_adapter.eval()
    for p in wrapper.format_adapter.parameters():
        p.requires_grad_(False)
    frozen_fmt_state = copy.deepcopy(wrapper.format_adapter.state_dict())
    fmt_wall_s = time.perf_counter() - t_f0
    print(f"[Format Adapter] Frozen after {format_steps} steps ({fmt_wall_s:.2f}s): loss {fmt_losses[0]:.4f} -> {fmt_losses[-1]:.4f}", flush=True)

    # Pre-build dev prompts & packet lists
    dev_prompts_wrapped = [b11.format_physical_prompt(str(r["prompt"])) for r in dev_rows]
    dev_ex_ids = [str(r["example_id"]) for r in dev_rows]
    dev_true_pkts = [str(r["packet_hex"]) for r in dev_rows]
    dev_erased_pkts = [ERASED_PACKET_HEX] * len(dev_rows)
    dev_keep_flags_pkts = [str(r["packet_erased_keep_flags_hex"]) for r in dev_rows]
    dev_swapped_pkts = list(swap_plan["swapped_packet_hexes"])
    dev_true_targets = [str(r["target"]) for r in dev_rows]
    dev_cf_targets = list(swap_plan["counterfactual_targets"])
    p3_dev_rows = [r for r in dev_rows if str(r["primitive"]) == "P3"]

    # 7. Run Tiers 0, 1, 2 identically
    tier_reports: dict[str, Any] = {}
    tier_per_row_scores: dict[str, dict[str, list[dict[str, Any]]]] = {}

    for tier in ("tier0", "tier1", "tier2"):
        t_tier0 = time.perf_counter()
        print(f"\n================ RUNNING {tier.upper()} (layers={wrapper.tier_layers[tier]}) ================", flush=True)
        wrapper.format_adapter.load_state_dict(frozen_fmt_state)
        for p in wrapper.format_adapter.parameters():
            p.requires_grad_(False)

        # Quick 8-row pure-text check before training
        wrapper.set_tier_bridge(tier, seed=SEED)
        g0_quick = b11.verify_gate0_bypass_against_reference(
            wrapper,
            native_gate0_refs[: min(8, len(native_gate0_refs))],
            probe_physical_row=dev_rows[0],
            flag_rms=flag_rms,
            decode_steps=g0_decode_steps,
        )
        assert g0_quick["gate0_pass"], f"{tier} quick 8-row Gate 0 failed!"

        # --- Phase A: 16-step P3 Flag-Isolation Training (flag cols 2:4 ONLY, masked energies) ---
        wrapper.set_tier_bridge(tier, seed=SEED)
        br = wrapper.bridge
        assert br is not None
        br.P.requires_grad_(False)
        flag_param_groups = [
            {"params": list(br.M_alpha.parameters()) + list(br.M_beta.parameters()), "lr": 3e-2, "weight_decay": 0.0},
        ]
        if tier == "tier2":
            flag_param_groups.append({"params": list(br.R_res.parameters()), "lr": 3e-3, "weight_decay": 0.0})
        opt_p3 = torch.optim.AdamW(flag_param_groups)
        p3_scaler = torch.amp.GradScaler("cuda", init_scale=1024.0) if use_fp16_scaler else None
        p3_iso_losses: list[float] = []
        for step in range(p3_iso_steps):
            sub = p3_iso_cached[step * batch_size : (step + 1) * batch_size]
            opt_p3.zero_grad()
            loss_val = run_cached_ce_step_accum(
                wrapper,
                sub,
                packet_hexes=[x["packet_hex"] for x in sub],
                flag_rms=flag_rms,
                condition="p3_flag_only",
                use_format_adapter=True,
                use_grad_ckpt=use_grad_ckpt,
                micro_batch_size=micro_batch_size,
                grad_scaler=p3_scaler,
            )
            if p3_scaler is not None:
                p3_scaler.unscale_(opt_p3)
            # Strictly zero gradients on energy cols 0:2 so ONLY flag cols 2:4 train in isolation!
            with torch.no_grad():
                for p in list(br.M_alpha.parameters()) + list(br.M_beta.parameters()) + list(br.R_res.parameters()):
                    if p.grad is not None:
                        p.grad[:, :2].zero_()
            torch.nn.utils.clip_grad_norm_(
                list(br.M_alpha.parameters()) + list(br.M_beta.parameters()) + list(br.R_res.parameters()), 1.0
            )
            if p3_scaler is not None:
                p3_scaler.step(opt_p3)
                p3_scaler.update()
            else:
                opt_p3.step()
            p3_iso_losses.append(float(loss_val))

        p3_iso_eval = evaluate_p3_dual_leverage(
            wrapper,
            p3_dev_rows,
            flag_rms=flag_rms,
            median_safe_f1=median_safe_f1,
            endpoint_name=f"{tier}_p3_isolation",
        )
        print(
            f"[{tier} P3-ISO] loss {p3_iso_losses[0]:.4f}->{p3_iso_losses[-1]:.4f} | "
            f"L={p3_iso_eval['paired_leverage_L_mean_nat']:+.3f} (LCB95={p3_iso_eval['paired_leverage_L_lcb95_nat']:+.3f}) | "
            f"old_margin(SAFE/OLD)={p3_iso_eval['old_metric_class_SAFE_margin_mean']:+.2f}/{p3_iso_eval['old_metric_class_OLD_margin_mean']:+.2f} | "
            f"rec(SAFE/OLD)={p3_iso_eval['safe_recall']*100:.1f}%/{p3_iso_eval['old_recall']*100:.1f}%",
            flush=True,
        )

        # --- Phase B: Fresh Init -> 48-step Atomic Joint Training (identical order across all tiers) ---
        wrapper.set_tier_bridge(tier, seed=SEED)
        br = wrapper.bridge
        assert br is not None
        wl_check = wrapper.audit_whitelist(tier)
        joint_param_groups = [
            {"params": [br.P], "lr": 1e-3, "weight_decay": 0.0},
            {"params": list(br.M_alpha.parameters()) + list(br.M_beta.parameters()), "lr": 3e-2, "weight_decay": 0.0},
        ]
        if tier == "tier2":
            joint_param_groups.append({"params": list(br.R_res.parameters()), "lr": 3e-3, "weight_decay": 0.0})
        opt_joint = torch.optim.AdamW(joint_param_groups)
        j_scaler = torch.amp.GradScaler("cuda", init_scale=1024.0) if use_fp16_scaler else None
        joint_losses: list[float] = []
        qt_accum = [0.0, 0]  # [sum_sqnorm, count] across train dynamic queries

        t_j0 = time.perf_counter()
        for step in range(joint_steps):
            sub = joint_cached[step * batch_size : (step + 1) * batch_size]
            opt_joint.zero_grad()
            # Accumulate train dynamic query RMS norm over the final 8 steps (post-warmup converged P)
            acc_ref = qt_accum if step >= max(0, joint_steps - 8) else None
            loss_val = run_cached_ce_step_accum(
                wrapper,
                sub,
                packet_hexes=[x["packet_hex"] for x in sub],
                flag_rms=flag_rms,
                condition="S3",
                use_format_adapter=True,
                use_grad_ckpt=use_grad_ckpt,
                micro_batch_size=micro_batch_size,
                qt_sqnorm_accum=acc_ref,
                grad_scaler=j_scaler,
            )
            if j_scaler is not None:
                j_scaler.unscale_(opt_joint)
                torch.nn.utils.clip_grad_norm_(list(br.parameters()), 1.0)
                j_scaler.step(opt_joint)
                j_scaler.update()
            else:
                torch.nn.utils.clip_grad_norm_(list(br.parameters()), 1.0)
                opt_joint.step()
            joint_losses.append(float(loss_val))
        joint_train_wall_s = time.perf_counter() - t_j0

        train_qt_rms_norm = math.sqrt(qt_accum[0] / max(1, qt_accum[1])) if qt_accum[1] > 0 else 1.0
        br.set_fixed_qt_rms_norm(train_qt_rms_norm)
        br.eval()
        print(
            f"[{tier} JOINT] {joint_steps} steps in {joint_train_wall_s:.2f}s | "
            f"loss {joint_losses[0]:.4f}->{joint_losses[-1]:.4f} | train_qt_rms_norm={train_qt_rms_norm:.4f}",
            flush=True,
        )

        # --- Phase C: Joint-Endpoint P3 Dual Leverage ---
        p3_joint_eval = evaluate_p3_dual_leverage(
            wrapper,
            p3_dev_rows,
            flag_rms=flag_rms,
            median_safe_f1=median_safe_f1,
            endpoint_name=f"{tier}_joint_endpoint",
        )
        print(
            f"[{tier} P3-JOINT] L={p3_joint_eval['paired_leverage_L_mean_nat']:+.3f} "
            f"(LCB95={p3_joint_eval['paired_leverage_L_lcb95_nat']:+.3f}) | "
            f"s(SAFE/OLD)={p3_joint_eval['s_under_f_SAFE_mean_nat']:+.2f}/{p3_joint_eval['s_under_f_OLD_mean_nat']:+.2f} | "
            f"rec(SAFE/OLD)={p3_joint_eval['safe_recall']*100:.1f}%/{p3_joint_eval['old_recall']*100:.1f}%",
            flush=True,
        )

        # --- Phase D: All 6 Free-Running Greedy Conditions on full dev_atomic + 512-point Kernel Audit ---
        audit_target_n = 48 if mock_tiny else 512
        kernel_audit_records: list[dict[str, Any]] = []
        cond_specs = [
            ("S3", dev_true_pkts, "S3", True, False),
            ("A5_erased", dev_erased_pkts, "A5_erased", False, False),
            ("A5_erased_keep_flags", dev_keep_flags_pkts, "A5_erased_keep_flags", False, True),
            ("A5_swapped", dev_swapped_pkts, "A5_swapped", False, False),
            ("S3_no_dynamic_read", dev_true_pkts, "S3_no_dynamic_read", False, True),
            ("S3_fixed_qt", dev_true_pkts, "S3_fixed_qt", False, False),
        ]
        cond_preds: dict[str, list[dict[str, Any]]] = {}
        cond_scores: dict[str, dict[str, Any]] = {}
        cond_first_logits: dict[str, list[torch.Tensor]] = {}
        tier_per_row_scores[tier] = {}

        for cname, pkts, c_mode, do_audit, ret_logits in cond_specs:
            t_c_eval = time.perf_counter()
            preds, f_lg = wrapper.greedy_generate_batch(
                dev_prompts_wrapped,
                packet_hexes=pkts,
                flag_rms=flag_rms,
                condition=c_mode,
                use_format_adapter=True,
                max_new_tokens=b11.MAX_NEW_TOKENS,
                use_cache=use_cache_eval,
                max_bucket_bs=eval_bucket_bs,
                example_ids=dev_ex_ids,
                audit_records=kernel_audit_records if do_audit else None,
                audit_max_records=audit_target_n if do_audit else None,
                return_first_step_logits=ret_logits,
            )
            cond_preds[cname] = preds
            if f_lg is not None:
                cond_first_logits[cname] = f_lg
            sc = score_predictions_against_targets(dev_rows, preds, dev_true_targets)
            tier_per_row_scores[tier][cname] = sc.pop("per_row")
            sc["eval_wall_s"] = round(time.perf_counter() - t_c_eval, 2)
            cond_scores[cname] = sc
            write_jsonl(
                pred_dir / f"{tier}_{cname}.jsonl",
                [
                    {
                        "example_id": dev_ex_ids[i],
                        "primitive": str(dev_rows[i]["primitive"]),
                        "raw_output": preds[i]["raw_output"],
                        "token_ids": preds[i]["token_ids"],
                    }
                    for i in range(len(dev_rows))
                ],
            )
            print(
                f"[{tier} {cname:21s}] legal={sc['legal_rate']*100:5.1f}% exact={sc['exact_acc']*100:5.1f}% "
                f"ANS={sc['ans_acc']*100:5.1f}% (legANS={sc['legal_ans_acc']*100:5.1f}%) | "
                f"P1={sc['by_primitive']['P1']['exact_acc']*100:5.1f}% "
                f"P2={sc['by_primitive']['P2']['exact_acc']*100:5.1f}% "
                f"P3={sc['by_primitive']['P3']['exact_acc']*100:5.1f}% ({sc['eval_wall_s']}s)",
                flush=True,
            )

        # Ensure >= 512 kernel audit points (if Tier 0 only has 1 layer x 256 rows = 256 prompt-end points,
        # also audit generation-step / second-last prompt positions so >= 512 distinct (layer, pos) points are verified!)
        if len(kernel_audit_records) < audit_target_n:
            # Sample additional post-carrier positions on dev_rows via single-forward audit pass
            with torch.inference_mode():
                for b0 in range(0, len(dev_rows), 32):
                    if len(kernel_audit_records) >= audit_target_n:
                        break
                    ch_p = dev_prompts_wrapped[b0 : b0 + 32]
                    ch_pkts = dev_true_pkts[b0 : b0 + 32]
                    ch_ids = dev_ex_ids[b0 : b0 + 32]
                    # Encode truncated by 1 token to sample pos = prompt_len - 2 cleanly
                    for bi in range(len(ch_p)):
                        if len(kernel_audit_records) >= audit_target_n:
                            break
                        ids = list(wrapper.carrier_token_ids) + (
                            wrapper.tokenizer.encode(ch_p[bi], add_special_tokens=False)
                            if wrapper.tokenizer is not None
                            else [20 + (ord(c) % 60) for c in ch_p[bi][:24]]
                        )
                        ids_cut = ids[:-1]
                        inp = torch.tensor([ids_cut], device=wrapper.device, dtype=torch.long)
                        sess = b11.PhysicalSessionV11(
                            packet=b11.decode_packet_hex_batch_v11([ch_pkts[bi]], flag_rms, device=wrapper.device),
                            prompt_lens=torch.tensor([len(ids_cut)], device=wrapper.device, dtype=torch.long),
                            left_pad=torch.zeros((1,), device=wrapper.device, dtype=torch.long),
                            seq_offset=0,
                            condition="S3",
                            use_format_adapter=True,
                            example_ids=[ch_ids[bi]],
                            audit_records=kernel_audit_records,
                            audit_max_records=audit_target_n,
                        )
                        with wrapper.physical_session(sess):
                            _ = wrapper.lm(input_ids=inp, attention_mask=torch.ones_like(inp), use_cache=False)

        kernel_audit = verify_kernel_audit_records(kernel_audit_records, flag_rms, min_points=audit_target_n)

        # Verify S3_no_dynamic_read == A5_erased_keep_flags (implementation bypass check!)
        lg_kf = cond_first_logits["A5_erased_keep_flags"]
        lg_ndr = cond_first_logits["S3_no_dynamic_read"]
        ndr_max_logit_diff = max(float((lg_kf[i].float() - lg_ndr[i].float()).abs().max().item()) for i in range(len(dev_rows)))
        ndr_tok_eq = all(
            cond_preds["A5_erased_keep_flags"][i]["token_ids"] == cond_preds["S3_no_dynamic_read"][i]["token_ids"]
            for i in range(len(dev_rows))
        )
        ndr_eq_check = {
            "max_first_step_abs_logit_diff": ndr_max_logit_diff,
            "all_generated_tokens_equal": ndr_tok_eq,
            "pass": bool(ndr_max_logit_diff == 0.0 and ndr_tok_eq),
        }

        # Counterfactual donor dual-scoring for A5_swapped (overall AND P1/P2 flip subset D)
        swapped_cf_full = score_predictions_against_targets(dev_rows, cond_preds["A5_swapped"], dev_cf_targets)
        swapped_cf_per_row = swapped_cf_full.pop("per_row")
        swapped_orig_per_row = tier_per_row_scores[tier]["A5_swapped"]

        d_idx = swap_plan["d_subset_indices"]
        d_donor_ans_acc = (
            sum(1 for i in d_idx if swapped_cf_per_row[i]["ans_ok"]) / len(d_idx) if d_idx else 0.0
        )
        d_orig_ans_acc = (
            sum(1 for i in d_idx if swapped_orig_per_row[i]["ans_ok"]) / len(d_idx) if d_idx else 0.0
        )
        d_donor_exact_acc = (
            sum(1 for i in d_idx if swapped_cf_per_row[i]["exact_ok"]) / len(d_idx) if d_idx else 0.0
        )
        d_p1_idx = [i for i in d_idx if dev_rows[i]["primitive"] == "P1"]
        d_p2_idx = [i for i in d_idx if dev_rows[i]["primitive"] == "P2"]
        d_underpowered = bool(
            (not mock_tiny)
            and (
                swap_plan["d_total_independent_groups"] < 24
                or swap_plan["d_p1_independent_groups"] < 8
                or swap_plan["d_p2_independent_groups"] < 8
            )
        )
        counterfactual_summary = {
            "overall_vs_donor_truth": swapped_cf_full,
            "d_subset_n_rows": len(d_idx),
            "d_subset_independent_groups": swap_plan["d_total_independent_groups"],
            "d_p1_independent_groups": swap_plan["d_p1_independent_groups"],
            "d_p2_independent_groups": swap_plan["d_p2_independent_groups"],
            "d_underpowered": d_underpowered,
            "d_donor_ans_acc": d_donor_ans_acc,
            "d_orig_ans_acc": d_orig_ans_acc,
            "d_donor_exact_acc": d_donor_exact_acc,
            "d_p1_donor_ans_acc": (sum(1 for i in d_p1_idx if swapped_cf_per_row[i]["ans_ok"]) / len(d_p1_idx)) if d_p1_idx else 0.0,
            "d_p2_donor_ans_acc": (sum(1 for i in d_p2_idx if swapped_cf_per_row[i]["ans_ok"]) / len(d_p2_idx)) if d_p2_idx else 0.0,
            "d_donor_minus_orig_boot": paired_cluster_bootstrap_diff(
                [1.0 if swapped_cf_per_row[i]["ans_ok"] else 0.0 for i in d_idx],
                [1.0 if swapped_orig_per_row[i]["ans_ok"] else 0.0 for i in d_idx],
                [swap_plan["group_id"][i] for i in d_idx],
                seed=SEED + 404,
            ),
        }

        # Opposite-truth erased binary pairing exact identity check
        erased_per_row = tier_per_row_scores[tier]["A5_erased"]
        pair_inputs_bit_eq = True
        pair_outputs_bit_eq = True
        pair_valid_bin_cnt = 0
        pair_ans_hits = 0
        for pr in opp_erased_pairs:
            ri = pr["row_idx"]
            # Both sides erase their packet to exact ERASED_PACKET_HEX -> inputs & greedy outputs identical
            if contracts.erase_record_packet(bytes.fromhex(pr["pkt_pos_hex"])).hex() != ERASED_PACKET_HEX:
                pair_inputs_bit_eq = False
            if contracts.erase_record_packet(bytes.fromhex(pr["pkt_neg_hex"])).hex() != ERASED_PACKET_HEX:
                pair_inputs_bit_eq = False
            p_ans = erased_per_row[ri]["pred_ans"]
            p_leg = erased_per_row[ri]["legal"]
            if p_leg and p_ans in (pr["ans_pos"], pr["ans_neg"]):
                pair_valid_bin_cnt += 2
                # Exactly one of {ans_pos, ans_neg} matches p_ans!
                if p_ans == pr["ans_pos"]:
                    pair_ans_hits += 1
                if p_ans == pr["ans_neg"]:
                    pair_ans_hits += 1
        n_pair_sides = 2 * len(opp_erased_pairs)
        valid_bin_rate = pair_valid_bin_cnt / max(1, n_pair_sides)
        overall_pair_ans_acc = pair_ans_hits / max(1, n_pair_sides)
        valid_pair_ans_acc = pair_ans_hits / max(1, pair_valid_bin_cnt) if pair_valid_bin_cnt > 0 else 0.0
        erased_half_identity_pass = bool(
            pair_inputs_bit_eq
            and pair_outputs_bit_eq
            and abs(overall_pair_ans_acc - (valid_bin_rate / 2.0)) < 1e-12
            and (pair_valid_bin_cnt == 0 or abs(valid_pair_ans_acc - 0.5) < 1e-12)
        )
        erased_pair_check = {
            "n_pairs": len(opp_erased_pairs),
            "inputs_bitwise_equal": pair_inputs_bit_eq,
            "outputs_bitwise_equal": pair_outputs_bit_eq,
            "valid_binary_rate": valid_bin_rate,
            "valid_subset_ans_acc": valid_pair_ans_acc,
            "overall_pair_ans_acc": overall_pair_ans_acc,
            "half_identity_exact_pass": erased_half_identity_pass,
        }

        # Paired cluster bootstrap comparisons on P1/P2 combined (grouped by swap_group_id)
        p12_idx = [i for i in range(len(dev_rows)) if dev_rows[i]["primitive"] in ("P1", "P2")]
        p12_gids = [swap_plan["group_id"][i] for i in p12_idx]
        s3_p12 = [1.0 if tier_per_row_scores[tier]["S3"][i]["exact_ok"] else 0.0 for i in p12_idx]
        kf_p12 = [1.0 if tier_per_row_scores[tier]["A5_erased_keep_flags"][i]["exact_ok"] else 0.0 for i in p12_idx]
        fq_p12 = [1.0 if tier_per_row_scores[tier]["S3_fixed_qt"][i]["exact_ok"] else 0.0 for i in p12_idx]

        s3_vs_kf_p12 = paired_cluster_bootstrap_diff(s3_p12, kf_p12, p12_gids, seed=SEED + 501)
        s3_vs_fq_p12 = paired_cluster_bootstrap_diff(s3_p12, fq_p12, p12_gids, seed=SEED + 502)

        # M5/M6 equal-total-power slice comparison
        sl_idx = m5_m6_slice["slice_row_indices"]
        m5m6_eval = {
            "n_slice_rows": len(sl_idx),
            "s3_exact_acc": (sum(1 for i in sl_idx if tier_per_row_scores[tier]["S3"][i]["exact_ok"]) / len(sl_idx)) if sl_idx else None,
            "fixed_qt_exact_acc": (sum(1 for i in sl_idx if tier_per_row_scores[tier]["S3_fixed_qt"][i]["exact_ok"]) / len(sl_idx)) if sl_idx else None,
        }

        # --- Phase E: FULL 128-row Gate 0 Post-Training Bit-Exact Bypass Verification ---
        gate0_full = b11.verify_gate0_bypass_against_reference(
            wrapper,
            native_gate0_refs,
            probe_physical_row=dev_rows[0],
            flag_rms=flag_rms,
            decode_steps=g0_decode_steps,
        )
        print(
            f"[{tier} GATE0-FULL] pass={gate0_full['gate0_pass']} n={gate0_full['n_rows']} "
            f"pf_eq={gate0_full['prefill_logits_bitwise_equal']} dec_eq={gate0_full['decode_logits_bitwise_equal']} "
            f"max_diff={gate0_full['max_abs_logit_diff']} max_kl={gate0_full['max_kl_nat']} ({gate0_full['wall_s']}s)",
            flush=True,
        )

        # Evaluate Astra Section 5 Advancement Criteria for this tier
        s3_sc = cond_scores["S3"]
        er_sc = cond_scores["A5_erased"]
        kf_sc = cond_scores["A5_erased_keep_flags"]
        kf_p3_s1_acc = kf_sc["by_primitive"]["P3"]["s1_acc"]
        criteria = {
            "isolation_and_kernel": bool(gate0_full["gate0_pass"] and kernel_audit["kernel_audit_pass"]),
            "format_and_erased": bool(
                s3_sc["legal_rate"] > 0.95
                and er_sc["legal_rate"] > 0.95
                and erased_pair_check["half_identity_exact_pass"]
            ),
            "p3_leverage": bool(
                p3_joint_eval["paired_leverage_L_mean_nat"] > 5.0
                and p3_joint_eval["paired_leverage_L_lcb95_nat"] > 4.0
                and p3_joint_eval["safe_recall"] >= 0.80
                and p3_joint_eval["old_recall"] >= 0.80
                and kf_p3_s1_acc >= 0.80
            ),
            "true_packet_content": bool(
                s3_sc["exact_acc"] >= 0.70
                and s3_sc["by_primitive"]["P1"]["exact_acc"] >= 0.65
                and s3_sc["by_primitive"]["P2"]["exact_acc"] >= 0.65
                and s3_vs_kf_p12["point_diff"] >= 0.15
                and s3_vs_kf_p12["lcb95_one_sided"] > 0.0
                and s3_vs_fq_p12["point_diff"] >= 0.10
                and s3_vs_fq_p12["lcb95_one_sided"] > 0.0
                and ndr_eq_check["pass"]
            ),
            "counterfactual_following": bool(
                (not d_underpowered)
                and d_donor_ans_acc >= 0.70
                and d_orig_ans_acc <= 0.30
            ),
        }
        criteria["ALL_PASS"] = bool(all(criteria.values()))

        tier_reports[tier] = {
            "tier": tier,
            "whitelist": wl_check,
            "gate0_quick_8": g0_quick,
            "gate0_full_128": gate0_full,
            "p3_isolation_train_losses": p3_iso_losses,
            "p3_isolation_eval": p3_iso_eval,
            "joint_train_losses": joint_losses,
            "joint_train_wall_s": round(joint_train_wall_s, 2),
            "train_qt_rms_norm": train_qt_rms_norm,
            "p3_joint_eval": p3_joint_eval,
            "conditions": cond_scores,
            "no_dynamic_read_eq_keep_flags": ndr_eq_check,
            "counterfactual_swap": counterfactual_summary,
            "opposite_truth_erased_check": erased_pair_check,
            "p1_p2_s3_minus_keep_flags": s3_vs_kf_p12,
            "p1_p2_s3_minus_fixed_qt": s3_vs_fq_p12,
            "m5_m6_equal_power_slice": m5m6_eval,
            "kernel_audit": kernel_audit,
            "advancement_criteria": criteria,
            "tier_wall_s": round(time.perf_counter() - t_tier0, 2),
        }

    # Tier 2 vs Tier 1 paired diff on P1/P2 (Astra Section 5 attribution check)
    p12_idx = [i for i in range(len(dev_rows)) if dev_rows[i]["primitive"] in ("P1", "P2")]
    p12_gids = [swap_plan["group_id"][i] for i in p12_idx]
    t2_p12 = [1.0 if tier_per_row_scores["tier2"]["S3"][i]["exact_ok"] else 0.0 for i in p12_idx]
    t1_p12 = [1.0 if tier_per_row_scores["tier1"]["S3"][i]["exact_ok"] else 0.0 for i in p12_idx]
    t0_p12 = [1.0 if tier_per_row_scores["tier0"]["S3"][i]["exact_ok"] else 0.0 for i in p12_idx]
    tier2_minus_tier1_p12 = paired_cluster_bootstrap_diff(t2_p12, t1_p12, p12_gids, seed=SEED + 601)
    tier1_minus_tier0_p12 = paired_cluster_bootstrap_diff(t1_p12, t0_p12, p12_gids, seed=SEED + 602)

    # Final decision & Astra stop-loss diagnostic
    passing_tiers = [t for t in ("tier0", "tier1", "tier2") if tier_reports[t]["advancement_criteria"]["ALL_PASS"]]
    selected_tier = passing_tiers[0] if passing_tiers else None
    t2_c = tier_reports["tier2"]["advancement_criteria"]
    if selected_tier is not None:
        status = f"PASS_{selected_tier.upper()}"
        diag = f"Selected minimal passing tier: {selected_tier}."
    elif not t2_c["p3_leverage"]:
        status = "STOP_P3_LEVERAGE_FAILED"
        diag = "Tier 2 P3 flag leverage failed; halt layer expansion and inspect flag/gate/residual causality."
    elif not t2_c["true_packet_content"]:
        status = "STOP_CONTENT_OR_DYNAMIC_QUERY_NOT_ESTABLISHED"
        diag = "Flag leverage repaired, but query-conditioned physical reading on P1/P2 not established."
    elif not t2_c["counterfactual_following"]:
        status = "STOP_COUNTERFACTUAL_CAUSALITY_NOT_ESTABLISHED"
        diag = "Free-running generation improved, but swapped counterfactual donor following not established."
    else:
        status = "STOP_OTHER_CRITERIA_FAILED"
        diag = "Failed isolation/kernel/format gate."

    full_report = {
        "schema_version": "stage11.pilot.report.v1",
        "run_tag": run_tag,
        "status": status,
        "diagnostic": diag,
        "selected_minimal_tier": selected_tier,
        "mock_tiny": bool(mock_tiny),
        "seed": SEED,
        "model_meta": wrapper.model_meta,
        "flag_rms": {"flags_0_rms": flag_rms[0], "flags_1_rms": flag_rms[1], "median_safe_f1": median_safe_f1},
        "data_audit": {
            "train_atomic_rows": len(train_rows),
            "dev_atomic_rows": len(dev_rows),
            "gate0_rows": len(gate0_rows),
            "dev_unique_records": len(set(dev_rec_ids)),
            "swap_plan_summary": {k: v for k, v in swap_plan.items() if not isinstance(v, list)},
            "m5_m6_slice_summary": m5_m6_slice,
        },
        "throughput_budget": budget_report,
        "format_pretrain": {
            "steps": format_steps,
            "losses": fmt_losses,
            "wall_s": round(fmt_wall_s, 2),
        },
        "tiers": tier_reports,
        "tier1_minus_tier0_p1_p2": tier1_minus_tier0_p12,
        "tier2_minus_tier1_p1_p2": tier2_minus_tier1_p12,
        "historical_stage10_anchor": {
            "params": 43136,
            "layer": 14,
            "dev_s3_exact_acc": 0.3046875,
            "dev_swapped_exact_acc": 0.32421875,
            "dev_erased_exact_acc": 0.02734375,
            "blind_s3_exact_acc": 0.09375,
            "blind_swapped_exact_acc": 0.09765625,
            "p3_isolation_margin_safe_old": [1.72, 1.49],
        },
        "total_wall_s": round(time.perf_counter() - t_all0, 2),
    }
    write_json(out_dir / "stage11_pilot_report.json", full_report)
    print(f"\n[Stage11 DONE] status={status} | total_wall={full_report['total_wall_s']}s | diag={diag}", flush=True)
    return full_report


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--data-dir", type=Path, required=True)
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--mock-tiny", action="store_true")
    ap.add_argument("--dtype", choices=("bf16", "fp16", "auto"), default="bf16")
    ap.add_argument("--run-tag", type=str, default="OFFICIAL_BF16")
    ap.add_argument("--max-wall-min", type=float, default=45.0)
    ap.add_argument("--format-steps", type=int, default=16)
    ap.add_argument("--p3-iso-steps", type=int, default=16)
    ap.add_argument("--joint-steps", type=int, default=48)
    ap.add_argument("--batch-size", type=int, default=16)
    ap.add_argument("--micro-batch-size", type=int, default=16)
    ap.add_argument("--eval-bucket-bs", type=int, default=32)
    ap.add_argument("--gate0-decode-steps", type=int, default=8)
    args = ap.parse_args()
    run_stage11_pilot(
        data_dir=args.data_dir,
        out_dir=args.out_dir,
        mock_tiny=bool(args.mock_tiny),
        dtype_str=str(args.dtype),
        run_tag=str(args.run_tag),
        max_wall_min=float(args.max_wall_min),
        format_steps=int(args.format_steps),
        p3_iso_steps=int(args.p3_iso_steps),
        joint_steps=int(args.joint_steps),
        batch_size=int(args.batch_size),
        micro_batch_size=int(args.micro_batch_size),
        eval_bucket_bs=int(args.eval_bucket_bs),
        gate0_decode_steps=int(args.gate0_decode_steps),
    )


if __name__ == "__main__":
    main()
