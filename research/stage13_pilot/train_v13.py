"""EM-FloatFormer Stage 13 Pilot — Symmetrized Staged Training Engine.

Implements:
  - ``_locate_decision_tokens`` locating BOTH ``idx_s1`` and ``idx_ans`` for ALL
    primitives ``P1``, ``P2``, and ``P3`` (exact 1x S1/ANS loss weighting).
  - ``train_shared_warmups``:
    - Stage 1 (48 steps, cosine lr): FormatAdapterRank2 warmup under erased packets.
    - Stage 2 (32 steps): Primitive-gated ``R_F`` warmup on stratified P1/P2/P3
      (50% P3 SAFE/OLD-balanced + 25% P1 + 25% P2), training ``R_F`` strictly on P3
      AND training bias-free ``w_rf_gate`` with BCE + P1/P2 KL invariance.
  - ``train_arm``:
    - 256 joint steps (16-step warmup + cosine decay), Stiefel-QR post-step retraction,
      configurable intervention fraction, and ``ce_lambda = 0.25``.
"""
from __future__ import annotations

import math
import random
import re
import time
from collections import defaultdict
from pathlib import Path
from typing import Any, Callable, Mapping, Sequence

import numpy as np
import torch
import torch.nn.functional as F

try:
    from . import bridge_v13 as b13
except ImportError:  # pragma: no cover
    import bridge_v13 as b13  # type: ignore[no-redef]

VALID_PAIRS_BY_PRIM: dict[str, tuple[tuple[str, str], ...]] = {
    "P1": (("HI", "YES"), ("LO", "NO")),
    "P2": (("A", "A"), ("B", "B")),
    "P3": (("SAFE", "YES"), ("SAFE", "NO"), ("OLD", "YES"), ("OLD", "NO")),
}

_S1_PROBES_BY_PRIM: dict[str, tuple[str, ...]] = {
    "P1": ("HI", "LO"),
    "P2": ("A", "B"),
    "P3": ("SAFE", "OLD"),
}
_ANS_PROBES_BY_PRIM: dict[str, tuple[str, ...]] = {
    "P1": ("YES", "NO"),
    "P2": ("A", "B"),
    "P3": ("YES", "NO"),
}


def _parse_target_fields(target_str: str) -> tuple[str, str]:
    toks = str(target_str).strip().upper().split()
    kv: dict[str, str] = {}
    for t in toks:
        if ":" in t:
            k, v = t.split(":", 1)
            kv[k] = v
    if not kv.get("S1") or not kv.get("ANS"):
        raise ValueError(f"Malformed atomic target {target_str!r}; expected 'S1:<v> ANS:<v>'")
    return kv["S1"], kv["ANS"]


def _safe_decode_target(tokenizer: Any, token_ids: Sequence[int]) -> str | None:
    decode_fn = getattr(tokenizer, "decode", None)
    if not callable(decode_fn):
        return None
    try:
        return str(decode_fn(token_ids, skip_special_tokens=False))
    except TypeError:
        try:
            return str(decode_fn(token_ids))
        except Exception:
            return None
    except Exception:
        return None


def _encode_ids(tokenizer: Any, text: str) -> list[int]:
    try:
        raw = tokenizer.encode(text, add_special_tokens=False)
    except TypeError:
        raw = tokenizer.encode(text)
    if isinstance(raw, Mapping) and "input_ids" in raw:
        raw = raw["input_ids"]
    elif hasattr(raw, "ids") and not isinstance(raw, (torch.Tensor, np.ndarray, list, tuple)):
        raw = raw.ids
    elif hasattr(raw, "input_ids") and not isinstance(raw, (torch.Tensor, np.ndarray, list, tuple)):
        raw = raw.input_ids
    if isinstance(raw, torch.Tensor):
        if raw.ndim == 2 and raw.shape[0] == 1:
            raw = raw[0]
        elif raw.ndim != 1:
            raw = raw.reshape(-1)
        return [int(x) for x in raw.tolist()]
    if isinstance(raw, np.ndarray):
        if raw.ndim == 2 and raw.shape[0] == 1:
            raw = raw[0]
        elif raw.ndim != 1:
            raw = raw.reshape(-1)
        return [int(x) for x in raw.tolist()]
    if isinstance(raw, (list, tuple)) and len(raw) == 1 and isinstance(raw[0], (list, tuple)):
        raw = raw[0]
    return [int(x) for x in raw]


def _try_encode_target(tokenizer: Any, text: str) -> list[int] | None:
    try:
        return _encode_ids(tokenizer, text)
    except Exception:
        return None


def _first_token_diff(a: Sequence[int], b: Sequence[int], start: int = 0) -> int:
    i = int(start)
    while i < len(a) and i < len(b) and a[i] == b[i]:
        i += 1
    return i


def _match_val_case(v: str, ref: str) -> str:
    if ref.islower():
        return v.lower()
    if ref.isupper():
        return v.upper()
    return v


def _locate_decision_tokens(
    tokenizer: Any,
    target_str: str,
    primitive: str,
) -> dict[str, Any]:
    """Locate BOTH ``idx_s1`` and ``idx_ans`` for ALL primitives ``P1, P2, P3``."""
    prim = str(primitive).strip().upper()
    if prim not in ("P1", "P2", "P3"):
        raise ValueError(f"Unknown primitive {primitive!r}")

    t_clean = str(target_str).strip()
    t_txt = t_clean + "\n"
    s1_val, ans_val = _parse_target_fields(t_clean)

    upper_txt = t_txt.upper()
    s1_bound_end = upper_txt.index("S1:") + 3
    ans_bound_end = upper_txt.index("ANS:") + 4
    if s1_bound_end >= ans_bound_end:
        raise ValueError(f"Malformed atomic target {target_str!r}; expected 'S1:<v> ANS:<v>'")

    if tokenizer is None:
        t_ids = [5 + (ord(c) % 15) for c in t_txt]
        return {
            "t_ids": t_ids,
            "idx_s1": int(s1_bound_end),
            "idx_ans": int(ans_bound_end),
            "s1_val": s1_val,
            "ans_val": ans_val,
        }

    t_ids = _encode_ids(tokenizer, t_txt)
    assert len(t_ids) > 0, f"Empty tokenization for target {t_txt!r}"

    # Tier 1: Faithful decode()-based boundary crossing across ALL primitives
    s1_prefix_str = t_txt[:s1_bound_end]
    ans_prefix_str = t_txt[:ans_bound_end]
    full_dec = _safe_decode_target(tokenizer, t_ids)
    if full_dec is not None and full_dec.startswith(ans_prefix_str):
        idx_s1: int | None = None
        idx_ans: int | None = None
        dec_ok = True
        for i in range(len(t_ids)):
            pref_dec = _safe_decode_target(tokenizer, t_ids[: i + 1])
            if pref_dec is None:
                dec_ok = False
                break
            if idx_s1 is None and len(pref_dec) > s1_bound_end and pref_dec.startswith(s1_prefix_str):
                idx_s1 = i
            if idx_ans is None and len(pref_dec) > ans_bound_end and pref_dec.startswith(ans_prefix_str):
                idx_ans = i
            if idx_s1 is not None and idx_ans is not None:
                break
        if dec_ok and idx_s1 is not None and idx_ans is not None and idx_s1 < idx_ans < len(t_ids):
            return {
                "t_ids": t_ids,
                "idx_s1": int(idx_s1),
                "idx_ans": int(idx_ans),
                "s1_val": s1_val,
                "ans_val": ans_val,
            }

    # Tier 2: Encode-only fallback across ALL primitives
    pref_s1 = _try_encode_target(tokenizer, s1_prefix_str)
    colon_tok = _try_encode_target(tokenizer, t_txt[s1_bound_end - 1 : s1_bound_end])
    if pref_s1 is not None and 0 < len(pref_s1) < len(t_ids) and t_ids[: len(pref_s1)] == pref_s1:
        idx_s1 = len(pref_s1)
    else:
        s1_cand = 0
        s1_key = _try_encode_target(tokenizer, t_txt[s1_bound_end - 3 : s1_bound_end - 1])
        if s1_key is not None and 0 < len(s1_key) < len(t_ids) and t_ids[: len(s1_key)] == s1_key:
            s1_cand = len(s1_key)
            if (
                colon_tok is not None
                and len(colon_tok) > 0
                and s1_cand + len(colon_tok) < len(t_ids)
                and t_ids[s1_cand : s1_cand + len(colon_tok)] == colon_tok
            ):
                s1_cand += len(colon_tok)

        s1_raw_val = t_txt[s1_bound_end : s1_bound_end + len(s1_val)]
        s1_rest_str = t_txt[s1_bound_end + len(s1_val) :]
        s1_probes = [v for v in _S1_PROBES_BY_PRIM[prim] if v.upper() != s1_val.upper()]
        for v in s1_probes:
            alt_s1_str = _match_val_case(v, s1_raw_val)
            p_ids = _try_encode_target(tokenizer, s1_prefix_str + alt_s1_str + s1_rest_str)
            if p_ids is not None:
                d_p = _first_token_diff(t_ids, p_ids, 0)
                if s1_cand < d_p < len(t_ids):
                    s1_cand = d_p

        s1_tail = _try_encode_target(tokenizer, t_txt[s1_bound_end:])
        if s1_tail is not None and 0 < len(s1_tail) < len(t_ids):
            k = len(t_ids) - len(s1_tail)
            if s1_cand < k < len(t_ids) and t_ids[k:] == s1_tail:
                s1_cand = k
        idx_s1 = s1_cand

    assert 0 <= idx_s1 < len(t_ids), f"Could not locate S1 decision token in {t_txt!r}"

    pref_ans = _try_encode_target(tokenizer, ans_prefix_str)
    if pref_ans is not None and idx_s1 < len(pref_ans) < len(t_ids) and t_ids[: len(pref_ans)] == pref_ans:
        idx_ans = len(pref_ans)
    else:
        ans_raw_val = t_txt[ans_bound_end : ans_bound_end + len(ans_val)]
        ans_rest_str = t_txt[ans_bound_end + len(ans_val) :]
        ans_probes = [v for v in _ANS_PROBES_BY_PRIM[prim] if v.upper() != ans_val.upper()]
        d = 0
        for v in ans_probes:
            alt_ans_str = _match_val_case(v, ans_raw_val)
            p_ids = _try_encode_target(tokenizer, ans_prefix_str + alt_ans_str + ans_rest_str)
            if p_ids is not None:
                d_p = _first_token_diff(t_ids, p_ids, 0)
                if d < d_p < len(t_ids):
                    d = d_p

        pref_ans_nocolon = _try_encode_target(tokenizer, t_txt[: ans_bound_end - 1])

        def _match_suffix(ref_seq: Sequence[int] | None, require_cover_d: bool, search_start: int) -> int | None:
            if not ref_seq:
                return None
            for suf_len in range(len(ref_seq), 0, -1):
                suf = list(ref_seq[-suf_len:])
                for pos in range(search_start, len(t_ids) - suf_len + 1):
                    if t_ids[pos : pos + suf_len] == suf:
                        end_pos = pos + suf_len
                        if idx_s1 < end_pos < len(t_ids) and end_pos >= d:
                            if not require_cover_d or (pos <= d < end_pos) or d <= idx_s1:
                                return end_pos
            return None

        idx_ans = _match_suffix(pref_ans, require_cover_d=False, search_start=idx_s1)
        if idx_ans is None and pref_ans_nocolon is not None:
            idx_ans = _match_suffix(pref_ans_nocolon, require_cover_d=True, search_start=idx_s1 + 1)
            if idx_ans is None:
                idx_ans = _match_suffix(pref_ans_nocolon, require_cover_d=True, search_start=idx_s1)
        if idx_ans is None:
            for tail_txt in (t_txt[ans_bound_end:], t_txt[ans_bound_end - 1 :]):
                tail_ids = _try_encode_target(tokenizer, tail_txt)
                if tail_ids is not None and 0 < len(tail_ids) < len(t_ids):
                    k = len(t_ids) - len(tail_ids)
                    if k > idx_s1 and k >= d and t_ids[k:] == tail_ids:
                        idx_ans = k
                        break
        if idx_ans is None and pref_ans is not None and len(pref_ans) >= 2:
            idx_ans = _match_suffix(pref_ans[:-1], require_cover_d=True, search_start=idx_s1 + 1)
        if idx_ans is None and idx_s1 < d < len(t_ids):
            idx_ans = d

        if (
            idx_ans is not None
            and colon_tok is not None
            and len(colon_tok) > 0
            and idx_ans + len(colon_tok) < len(t_ids)
            and t_ids[idx_ans : idx_ans + len(colon_tok)] == colon_tok
        ):
            idx_ans += len(colon_tok)

        ans_tail = _try_encode_target(tokenizer, t_txt[ans_bound_end:])
        if ans_tail is not None and 0 < len(ans_tail) < len(t_ids):
            k = len(t_ids) - len(ans_tail)
            if k > idx_s1 and k >= d and t_ids[k:] == ans_tail:
                if idx_ans is None or idx_ans < k:
                    idx_ans = k

    assert idx_ans is not None and 0 <= idx_s1 < idx_ans < len(t_ids), (
        f"Could not locate ANS decision token in {t_txt!r}: idx_s1={idx_s1}, idx_ans={idx_ans}, t_ids={t_ids}"
    )

    return {
        "t_ids": t_ids,
        "idx_s1": int(idx_s1),
        "idx_ans": int(idx_ans),
        "s1_val": s1_val,
        "ans_val": ans_val,
    }


def _build_tokenizer_decision_spec(tokenizer: Any) -> dict[str, Any]:
    """Precompute legal prefix token sets, candidate decision tokens, and colon-merged illegals."""
    legal_t_ids: dict[str, list[list[int]]] = {}
    prefix_table: dict[str, dict[tuple[int, ...], list[int]]] = {}
    s1_cand_toks: dict[str, tuple[int, int]] = {}
    ans_cand_toks: dict[tuple[str, str], tuple[int, int]] = {}

    colon_tok_id: int | None = None
    colon_merged_set: set[int] = set()
    if tokenizer is not None:
        s1_only = _try_encode_target(tokenizer, "S1")
        s1_colon = _try_encode_target(tokenizer, "S1:")
        if (
            s1_only is not None
            and s1_colon is not None
            and len(s1_colon) == len(s1_only) + 1
            and s1_colon[:-1] == s1_only
        ):
            colon_tok_id = int(s1_colon[-1])
            for val in ("NO", "YES", "A", "B", "HI", "LO", "SAFE", "OLD"):
                s1_val_ids = _try_encode_target(tokenizer, f"S1:{val}")
                if (
                    s1_val_ids is not None
                    and len(s1_val_ids) > len(s1_only)
                    and s1_val_ids[: len(s1_only)] == s1_only
                    and int(s1_val_ids[len(s1_only)]) != colon_tok_id
                ):
                    colon_merged_set.add(int(s1_val_ids[len(s1_only)]))
                c_val_ids = _try_encode_target(tokenizer, f":{val}")
                if c_val_ids is not None and len(c_val_ids) == 1 and int(c_val_ids[0]) != colon_tok_id:
                    colon_merged_set.add(int(c_val_ids[0]))

    for prim, pairs in VALID_PAIRS_BY_PRIM.items():
        seqs: list[list[int]] = []
        by_pair: dict[tuple[str, str], dict[str, Any]] = {}
        for s1_v, ans_v in pairs:
            t_str = f"S1:{s1_v} ANS:{ans_v}"
            info = _locate_decision_tokens(tokenizer, t_str, prim)
            seqs.append(list(info["t_ids"]))
            by_pair[(s1_v, ans_v)] = info
        legal_t_ids[prim] = seqs
        ptab: dict[tuple[int, ...], set[int]] = defaultdict(set)
        for seq in seqs:
            for k in range(len(seq)):
                ptab[tuple(seq[:k])].add(int(seq[k]))
        prefix_table[prim] = {k: sorted(v) for k, v in ptab.items()}

        if prim == "P1":
            i_hi = by_pair[("HI", "YES")]
            i_lo = by_pair[("LO", "NO")]
            s1_cand_toks[prim] = (int(i_hi["t_ids"][i_hi["idx_s1"]]), int(i_lo["t_ids"][i_lo["idx_s1"]]))
        elif prim == "P2":
            i_a = by_pair[("A", "A")]
            i_b = by_pair[("B", "B")]
            s1_cand_toks[prim] = (int(i_a["t_ids"][i_a["idx_s1"]]), int(i_b["t_ids"][i_b["idx_s1"]]))
        else:  # P3
            i_sy = by_pair[("SAFE", "YES")]
            i_sn = by_pair[("SAFE", "NO")]
            i_oy = by_pair[("OLD", "YES")]
            i_on = by_pair[("OLD", "NO")]
            s1_cand_toks[prim] = (int(i_sy["t_ids"][i_sy["idx_s1"]]), int(i_oy["t_ids"][i_oy["idx_s1"]]))
            ans_cand_toks[("P3", "SAFE")] = (int(i_sy["t_ids"][i_sy["idx_ans"]]), int(i_sn["t_ids"][i_sn["idx_ans"]]))
            ans_cand_toks[("P3", "OLD")] = (int(i_oy["t_ids"][i_oy["idx_ans"]]), int(i_on["t_ids"][i_on["idx_ans"]]))

    return {
        "prefix_table": prefix_table,
        "s1_cand_toks": s1_cand_toks,
        "all_s1_toks": (
            *s1_cand_toks["P3"],
            *s1_cand_toks["P1"],
            *s1_cand_toks["P2"],
        ),
        "ans_cand_toks": ans_cand_toks,
        "colon_tok_id": colon_tok_id,
        "colon_merged_toks": sorted(colon_merged_set),
    }


def _build_cached_sequences_v13(
    bridge: b13.Stage13Bridge,
    rows: Sequence[Mapping[str, Any]],
    *,
    override_targets: Sequence[str] | None = None,
    batch_size: int = 32,
) -> list[dict[str, Any]]:
    tok = bridge.tokenizer
    carrier = list(bridge.carrier_token_ids)
    assert len(carrier) == b13.NUM_RF_SLOTS
    tok_spec = _build_tokenizer_decision_spec(tok)
    items: list[dict[str, Any]] = []

    for i, r in enumerate(rows):
        prim = str(r["primitive"]).upper()
        p_raw = str(r["prompt"])
        p_txt = p_raw if p_raw.startswith("<|im_start|>user\n") else b13.format_physical_prompt(p_raw)
        t_raw = override_targets[i] if override_targets is not None else str(r["target"])
        dec_info = _locate_decision_tokens(tok, t_raw, prim)

        if tok is not None:
            p_ids = _encode_ids(tok, p_txt)
        else:
            p_ids = [20 + (ord(c) % 60) for c in p_txt]
        t_ids = dec_info["t_ids"]
        full_ids = p_ids + carrier + t_ids
        assert len(full_ids) <= b13.MAX_CTX_TOKENS, (
            f"Sequence length {len(full_ids)} > MAX_CTX_TOKENS={b13.MAX_CTX_TOKENS}"
        )

        ptab = tok_spec["prefix_table"][prim]
        allowed_by_pos = [ptab.get(tuple(t_ids[:k]), [int(t_ids[k])]) for k in range(len(t_ids))]

        s1_val = str(dec_info["s1_val"]).upper()
        ans_val = str(dec_info["ans_val"]).upper()
        if prim == "P1":
            cand_pos, cand_neg = tok_spec["s1_cand_toks"]["P1"]
            margin_pos = int(dec_info["idx_s1"])
            sign_val = 1.0 if s1_val == "HI" else -1.0
        elif prim == "P2":
            cand_pos, cand_neg = tok_spec["s1_cand_toks"]["P2"]
            margin_pos = int(dec_info["idx_s1"])
            sign_val = 1.0 if s1_val == "A" else -1.0
        else:
            cand_pos, cand_neg = tok_spec["ans_cand_toks"].get(
                ("P3", s1_val),
                (int(t_ids[dec_info["idx_ans"]]), int(t_ids[dec_info["idx_ans"]])),
            )
            margin_pos = int(dec_info["idx_ans"])
            sign_val = 1.0 if ans_val == "YES" else -1.0
        p3_s1_toks = tok_spec["s1_cand_toks"]["P3"]
        p1_s1_toks = tok_spec["s1_cand_toks"]["P1"]
        p2_s1_toks = tok_spec["s1_cand_toks"]["P2"]
        all_s1_toks = tok_spec["all_s1_toks"]

        rf_start = len(p_ids)
        ans_start = rf_start + b13.NUM_RF_SLOTS
        items.append(
            {
                "example_id": str(r["example_id"]),
                "record_id": str(r.get("record_id", r["example_id"])),
                "source_id": str(r.get("source_id", r.get("source_example_id", r["example_id"]))),
                "quartet_id": r.get("quartet_id"),
                "family_id": r.get("family_id"),
                "intervention_type": r.get("intervention_type"),
                "active_window": r.get("active_window"),
                "direction": r.get("direction"),
                "opp_window_answer": r.get("opp_window_answer"),
                "primitive": prim,
                "primitive_id": b13.PRIMITIVE_TO_ID[prim],
                "prompt": str(r["prompt"]),
                "packet_hex": str(r["packet_hex"]),
                "target": t_raw.strip(),
                "s1_val": s1_val,
                "ans_val": ans_val,
                "input_ids": full_ids,
                "t_ids": t_ids,
                "rf_start": rf_start,
                "ans_start": ans_start,
                "idx_s1": dec_info["idx_s1"],
                "idx_ans": dec_info["idx_ans"],
                "allowed_by_pos": allowed_by_pos,
                "colon_tok_id": tok_spec["colon_tok_id"],
                "colon_merged_toks": tok_spec["colon_merged_toks"],
                "margin_pos": margin_pos,
                "cand_pos_tok": cand_pos,
                "cand_neg_tok": cand_neg,
                "cand_sign": sign_val,
                "p3_s1_toks": p3_s1_toks,
                "p1_s1_toks": p1_s1_toks,
                "p2_s1_toks": p2_s1_toks,
                "all_s1_toks": all_s1_toks,
                "p_star": r.get("p_star"),
            }
        )

    pad_id = int(getattr(tok, "pad_token_id", 0) or 0) if tok is not None else 0
    need_query_cache = bridge.gate_query_layer_idx != bridge.earliest_phys_layer_idx
    for s0 in range(0, len(items), batch_size):
        ch = items[s0 : s0 + batch_size]
        ml = max(len(x["input_ids"]) for x in ch)
        it = torch.full((len(ch), ml), pad_id, device=bridge.device, dtype=torch.long)
        am = torch.zeros((len(ch), ml), device=bridge.device, dtype=torch.long)
        for bi, x in enumerate(ch):
            li = len(x["input_ids"])
            it[bi, :li] = torch.tensor(x["input_ids"], device=bridge.device, dtype=torch.long)
            am[bi, :li] = 1
        hp = bridge.extract_pre_earliest_hidden(it, am)
        hq = bridge.extract_pre_query_hidden(it, am) if need_query_cache else None
        for bi, x in enumerate(ch):
            x["h_pre"] = hp[bi, : len(x["input_ids"])].cpu()
            if hq is not None:
                x["h_star_query"] = hq[bi, int(x["rf_start"]) - 1].cpu()

    return items


def _resolve_oracle_queries(
    rows: Sequence[Mapping[str, Any]],
    *,
    oracle_query_fn: Callable[[str, str | None], tuple[np.ndarray, np.ndarray]] | None = None,
    p_star_by_id: Mapping[str, Any] | None = None,
) -> torch.Tensor:
    lazy_fn = oracle_query_fn
    out = np.empty((len(rows), b13.NUM_QUERY_HEADS, b13.NUM_RF_SLOTS), dtype=np.float32)
    for i, r in enumerate(rows):
        ex_id = str(r["example_id"])
        ps = r.get("p_star")
        if ps is None and p_star_by_id is not None and ex_id in p_star_by_id:
            ps = p_star_by_id[ex_id]
        if ps is not None:
            arr = np.asarray(ps, dtype=np.float32)
            assert arr.shape == (2, 8), f"Expected p_star shape (2, 8), got {arr.shape}"
            out[i] = arr
            continue
        if lazy_fn is None:
            try:
                from . import data_loader_v13 as dl  # type: ignore
            except ImportError:
                import data_loader_v13 as dl  # type: ignore
            lazy_fn = dl.extract_true_queries_from_prompt
        p1, p2 = lazy_fn(
            str(r["prompt"]),
            str(r.get("primitive")) if r.get("primitive") is not None else None,
        )
        out[i, 0] = np.asarray(p1, dtype=np.float32)
        out[i, 1] = np.asarray(p2, dtype=np.float32)
    return torch.from_numpy(out)


def _legal_prefix_loss_for_row(
    logits_bi: torch.Tensor,
    allowed_by_pos: Sequence[Sequence[int]],
) -> torch.Tensor:
    log_probs = F.log_softmax(logits_bi, dim=-1)
    losses: list[torch.Tensor] = []
    for k, allowed in enumerate(allowed_by_pos):
        if len(allowed) == 1:
            losses.append(-log_probs[k, int(allowed[0])])
        else:
            idx_t = torch.tensor(allowed, device=logits_bi.device, dtype=torch.long)
            losses.append(-torch.logsumexp(log_probs[k, idx_t], dim=0))
    return torch.stack(losses).mean()


def _erased_trie_grammar_loss_for_row(
    logits_bi: torch.Tensor,
    ce_toks: torch.Tensor,
    allowed_by_pos: Sequence[Sequence[int]],
    *,
    colon_tok_id: int | None = None,
    colon_merged_toks: Sequence[int] | None = None,
) -> torch.Tensor:
    """Gold-independent worst-margin erased trie objective across all reachable prefixes.

    Keeps singleton CE on deterministic positions (plus >=1.5 nat margin against
    colon-merged illegals like ':NO'/':YES'/':A'/':B' when allowed == [colon]),
    and penalizes the worst legal branch at multi-branch positions so no illegal
    token can beat any legal branch.
    """
    losses: list[torch.Tensor] = []
    for k, allowed in enumerate(allowed_by_pos):
        z = logits_bi[k]
        idx_a = torch.tensor(allowed, device=z.device, dtype=torch.long)
        z_other = z.clone()
        z_other[idx_a] = -1e9
        max_illegal = z_other.max()

        if len(allowed) == 1:
            tok_only = int(allowed[0])
            loss_k = ce_toks[k] + 0.5 * F.relu(1.0 + max_illegal - z[tok_only])
            if colon_tok_id is not None and tok_only == int(colon_tok_id) and colon_merged_toks:
                cm_ids = [int(tid) for tid in colon_merged_toks if int(tid) != tok_only and 0 <= int(tid) < z.shape[-1]]
                if cm_ids:
                    cm_t = torch.tensor(cm_ids, device=z.device, dtype=torch.long)
                    loss_k = loss_k + F.relu(1.5 + z[cm_t].max() - z[tok_only])
            losses.append(loss_k)
        else:
            per_branch_hinge = F.relu(1.0 + max_illegal - z[idx_a]).mean()
            worst_branch_hinge = F.relu(1.0 + max_illegal - z[idx_a].min())
            losses.append(0.5 * per_branch_hinge + 0.5 * worst_branch_hinge)

    pos_stack = torch.stack(losses)
    return 0.5 * pos_stack.mean() + 0.5 * pos_stack.max()


@torch.no_grad()
def _precompute_stage2_m0_refs(
    bridge: b13.Stage13Bridge,
    cached_items: Sequence[Mapping[str, Any]],
    *,
    batch_size: int = 32,
) -> list[float]:
    """Compute detached YES-minus-NO log-odds m_0 at E=0, R_F=off under forced gold S1 prefix."""
    m0_vals: list[float] = [0.0] * len(cached_items)
    p3_indices = [i for i, x in enumerate(cached_items) if x["primitive"] == "P3"]
    for c0 in range(0, len(p3_indices), int(batch_size)):
        sub_idx = p3_indices[c0 : c0 + int(batch_size)]
        sub = [cached_items[i] for i in sub_idx]
        bsz = len(sub)
        ml = max(len(x["input_ids"]) for x in sub)
        hp = torch.zeros((bsz, ml, bridge.hidden_size), device=bridge.device, dtype=bridge.dtype)
        am = torch.zeros((bsz, ml), device=bridge.device, dtype=torch.long)
        rf_starts = torch.empty((bsz,), device=bridge.device, dtype=torch.long)
        seq_lens = torch.empty((bsz,), device=bridge.device, dtype=torch.long)
        prim_ids = torch.empty((bsz,), device=bridge.device, dtype=torch.long)
        for bi, x in enumerate(sub):
            li = len(x["input_ids"])
            hp[bi, :li] = x["h_pre"].to(device=bridge.device, dtype=bridge.dtype)
            am[bi, :li] = 1
            rf_starts[bi] = int(x["rf_start"])
            seq_lens[bi] = li
            prim_ids[bi] = int(x["primitive_id"])
        sess_off = b13.PhysicalSessionV13(
            packet=b13.decode_packet_batch_v13(
                [str(x["packet_hex"]) for x in sub], bridge.train_stats, device=bridge.device
            ),
            rf_start=rf_starts,
            left_pad=torch.zeros((bsz,), device=bridge.device, dtype=torch.long),
            seq_offset=0,
            seq_lengths=seq_lens,
            mode="erased",
            oracle_p=None,
            primitive_ids=prim_ids,
            use_format_adapter=True,
            example_ids=[str(x["example_id"]) for x in sub],
        )
        hf_off = bridge.forward_tail_from_earliest(hp, am, sess_off, use_grad_ckpt=False, grad_ckpt_stride=1)
        for bi, orig_i in enumerate(sub_idx):
            x = cached_items[orig_i]
            ans_start = int(x["ans_start"])
            t_len = len(x["t_ids"])
            h_pred = hf_off[bi, ans_start - 1 : ans_start - 1 + t_len]
            logits_bi = bridge.lm_head(h_pred).float()
            m_pos = int(x["margin_pos"])
            c_pos = int(x["cand_pos_tok"])
            c_neg = int(x["cand_neg_tok"])
            m0_vals[orig_i] = float((logits_bi[m_pos, c_pos] - logits_bi[m_pos, c_neg]).item())
    return m0_vals


def _run_cached_step_accum(
    bridge: b13.Stage13Bridge,
    batch_items: Sequence[Mapping[str, Any]],
    *,
    packet_hexes: Sequence[str],
    mode: str,
    use_format_adapter: bool,
    use_grad_ckpt: bool,
    ce_lambda: float = 0.25,
    margin_lambda: float = 0.0,
    legal_prefix_lambda: float = 0.0,
    micro_batch_size: int | None = None,
    oracle_p_batch: torch.Tensor | None = None,
    pass_primitive_ids: bool = True,
    train_rf_gate: bool = False,
    equal_prim_weight: bool = False,
    pair_flags: Sequence[Mapping[str, Any]] | None = None,
    m0_ref_batch: Sequence[float] | None = None,
    rf_ans_inv_lambda: float = 0.1,
    erased_structural_only: bool = False,
    erased_trie_grammar: bool = False,
    add_reader_aux_loss: bool = False,
    loss_scale: float = 1.0,
) -> dict[str, Any]:
    """Execute one forward+backward step with exact global denominator accumulation."""
    n_total = len(batch_items)
    mbs = n_total if (micro_batch_size is None or micro_batch_size <= 0) else int(micro_batch_size)
    if pair_flags is not None and margin_lambda > 0.0 and n_total >= 2 and (mbs % 2 == 1):
        mbs = min(n_total, mbs + 1)

    # Global per-row denominators (invariant to micro_batch_size)
    if equal_prim_weight:
        prim_cnts = {0: 0, 1: 0, 2: 0}
        for x in batch_items:
            prim_cnts[int(x["primitive_id"])] += 1
        n_active_prims = max(1, sum(1 for c in prim_cnts.values() if c > 0))
        row_weights = [
            1.0 / float(n_active_prims * prim_cnts[int(x["primitive_id"])]) for x in batch_items
        ]
    else:
        row_weights = [1.0 / float(n_total)] * n_total

    n_p3_global = max(1, sum(1 for x in batch_items if x["primitive"] == "P3"))
    n_aux_global = max(
        1,
        sum(
            1
            for x in batch_items
            if x["primitive"] == "P2"
            and x.get("active_window") in ("old", "safe")
            and x.get("direction") in ("stronger", "weaker")
        ),
    )

    # Global per-pair denominators for paired_margin_loss (separately averaging P2 dir_pair and coeff_flip)
    pair_weights: dict[int, float] = {}
    if pair_flags is not None and margin_lambda > 0.0:
        flip_pair_prims: dict[int, int] = {0: 0, 1: 0, 2: 0}
        p2_subtypes: dict[str, list[int]] = defaultdict(list)
        valid_pairs: list[tuple[int, int, str]] = []
        for k0 in range(0, n_total - 1, 2):
            pf = pair_flags[k0 // 2] if (k0 // 2) < len(pair_flags) else {}
            if not bool(pf.get("is_flip", False)):
                continue
            xa, xb = batch_items[k0], batch_items[k0 + 1]
            if xa["primitive"] != xb["primitive"]:
                continue
            if xa["primitive"] == "P3" and xa["s1_val"] != xb["s1_val"]:
                continue
            if float(xa["cand_sign"]) * float(xb["cand_sign"]) >= 0.0:
                continue
            pid = int(xa["primitive_id"])
            ptype_k = str(pf.get("pair_type", "pair"))
            flip_pair_prims[pid] += 1
            if pid == 1:
                p2_subtypes[ptype_k].append(k0)
            valid_pairs.append((k0, pid, ptype_k))
        if equal_prim_weight:
            n_act_pp = max(1, sum(1 for c in flip_pair_prims.values() if c > 0))
            n_p2_subtypes = max(1, len(p2_subtypes))
            for k0, pid, ptype_k in valid_pairs:
                if pid == 1 and ptype_k in p2_subtypes:
                    pair_weights[k0] = 1.0 / float(n_act_pp * n_p2_subtypes * len(p2_subtypes[ptype_k]))
                else:
                    pair_weights[k0] = 1.0 / float(n_act_pp * flip_pair_prims[pid])
        elif valid_pairs:
            w_p = 1.0 / float(len(valid_pairs))
            for k0, _pid, _ptype_k in valid_pairs:
                pair_weights[k0] = w_p

    tot_dec_ce = 0.0
    tot_full_ce = 0.0
    tot_legal_pref = 0.0
    tot_margin = 0.0
    tot_erased_trie = 0.0
    tot_gate_bce = 0.0
    tot_rf_s1_ce = 0.0
    tot_rf_ans_inv = 0.0
    tot_reader_aux = 0.0
    tot_loss = 0.0
    margin_stats: dict[str, list[float]] = defaultdict(list)
    res_E_vals: list[float] = []
    res_F_vals: list[float] = []
    res_reader_vals: list[float] = []
    reader_pre_cap_norms: list[float] = []
    reader_cap_hits: list[float] = []
    reader_s_vals: list[float] = []
    p2_s_zero_count = 0
    h_nat_vals: list[float] = []
    cross_win_vals: list[float] = []
    gate_correct = 0
    gate_total = 0

    for s0 in range(0, n_total, mbs):
        sub = batch_items[s0 : s0 + mbs]
        sub_pkts = packet_hexes[s0 : s0 + mbs]
        bsz = len(sub)
        weight = float(bsz) / float(n_total)

        ml = max(len(x["input_ids"]) for x in sub)
        hp = torch.zeros((bsz, ml, bridge.hidden_size), device=bridge.device, dtype=bridge.dtype)
        am = torch.zeros((bsz, ml), device=bridge.device, dtype=torch.long)
        rf_starts = torch.empty((bsz,), device=bridge.device, dtype=torch.long)
        seq_lens = torch.empty((bsz,), device=bridge.device, dtype=torch.long)
        prim_ids = torch.empty((bsz,), device=bridge.device, dtype=torch.long)

        for bi, x in enumerate(sub):
            li = len(x["input_ids"])
            hp[bi, :li] = x["h_pre"].to(device=bridge.device, dtype=bridge.dtype)
            am[bi, :li] = 1
            rf_starts[bi] = int(x["rf_start"])
            seq_lens[bi] = li
            prim_ids[bi] = int(x["primitive_id"])

        sub_oracle = oracle_p_batch[s0 : s0 + mbs].to(bridge.device) if oracle_p_batch is not None else None
        sess = b13.PhysicalSessionV13(
            packet=b13.decode_packet_batch_v13(sub_pkts, bridge.train_stats, device=bridge.device),
            rf_start=rf_starts,
            left_pad=torch.zeros((bsz,), device=bridge.device, dtype=torch.long),
            seq_offset=0,
            seq_lengths=seq_lens,
            mode=mode,
            oracle_p=sub_oracle,
            primitive_ids=prim_ids if pass_primitive_ids else None,
            use_format_adapter=use_format_adapter,
            example_ids=[str(x["example_id"]) for x in sub],
        )

        hf = bridge.forward_tail_from_earliest(
            hp, am, sess, use_grad_ckpt=use_grad_ckpt, grad_ckpt_stride=1
        )

        # If train_rf_gate and m0_ref_batch is None, compute detached flag-off m_0 on-the-fly
        local_m0: list[float] | None = None
        if train_rf_gate and m0_ref_batch is None and any(x["primitive"] == "P3" for x in sub):
            with torch.no_grad():
                sess_off = b13.PhysicalSessionV13(
                    packet=b13.decode_packet_batch_v13(sub_pkts, bridge.train_stats, device=bridge.device),
                    rf_start=rf_starts,
                    left_pad=torch.zeros((bsz,), device=bridge.device, dtype=torch.long),
                    seq_offset=0,
                    seq_lengths=seq_lens,
                    mode="erased",
                    oracle_p=None,
                    primitive_ids=prim_ids if pass_primitive_ids else None,
                    use_format_adapter=use_format_adapter,
                    example_ids=[str(x["example_id"]) for x in sub],
                )
                hf_off = bridge.forward_tail_from_earliest(hp, am, sess_off, use_grad_ckpt=False, grad_ckpt_stride=1)
                local_m0 = [0.0] * bsz
                for bi, x in enumerate(sub):
                    if x["primitive"] == "P3":
                        a_s = int(x["ans_start"])
                        t_l = len(x["t_ids"])
                        lg_off = bridge.lm_head(hf_off[bi, a_s - 1 : a_s - 1 + t_l]).float()
                        local_m0[bi] = float(
                            (lg_off[int(x["margin_pos"]), int(x["cand_pos_tok"])]
                             - lg_off[int(x["margin_pos"]), int(x["cand_neg_tok"])]).item()
                        )

        micro_loss = torch.zeros((), device=bridge.device, dtype=torch.float32)
        row_margins: list[torch.Tensor] = []

        for bi, x in enumerate(sub):
            g_idx = s0 + bi
            w_r = float(row_weights[g_idx])
            t_ids = x["t_ids"]
            ans_start = int(x["ans_start"])
            t_len = len(t_ids)
            h_pred = hf[bi, ans_start - 1 : ans_start - 1 + t_len]
            logits_bi = bridge.lm_head(h_pred).float()
            targets_bi = torch.tensor(t_ids, device=bridge.device, dtype=torch.long)
            ce_toks = F.cross_entropy(logits_bi, targets_bi, reduction="none")
            full_i = ce_toks.mean()
            idx_s1 = int(x["idx_s1"])
            idx_ans = int(x["idx_ans"])
            dec_i = 0.5 * (ce_toks[idx_s1] + ce_toks[idx_ans])

            lp_i = (
                _legal_prefix_loss_for_row(logits_bi, x["allowed_by_pos"])
                if legal_prefix_lambda > 0.0
                else torch.zeros((), device=bridge.device, dtype=torch.float32)
            )
            m_pos = int(x["margin_pos"])
            c_pos = int(x["cand_pos_tok"])
            c_neg = int(x["cand_neg_tok"])
            m_bi = logits_bi[m_pos, c_pos] - logits_bi[m_pos, c_neg]
            row_margins.append(m_bi)

            tot_dec_ce += float(dec_i.item()) * w_r
            tot_full_ce += float(full_i.item()) * w_r
            tot_legal_pref += float(lp_i.item()) * w_r

            if mode == "format_only":
                micro_loss = micro_loss + w_r * (full_i + float(legal_prefix_lambda) * lp_i)
            elif erased_trie_grammar and mode == "erased":
                er_i = _erased_trie_grammar_loss_for_row(
                    logits_bi,
                    ce_toks,
                    x["allowed_by_pos"],
                    colon_tok_id=x.get("colon_tok_id"),
                    colon_merged_toks=x.get("colon_merged_toks"),
                )
                micro_loss = micro_loss + w_r * er_i
                tot_erased_trie += float(er_i.item()) * w_r
            elif erased_structural_only and mode == "erased":
                # Legacy structural-only fallback
                exclude = {idx_s1, idx_ans}
                struct_mask = [k for k in range(t_len) if k not in exclude]
                struct_ce = ce_toks[struct_mask].mean() if struct_mask else torch.zeros((), device=bridge.device)
                micro_loss = micro_loss + w_r * (struct_ce + float(legal_prefix_lambda) * lp_i)
            elif train_rf_gate:
                if x["primitive"] == "P3":
                    all_s1 = [int(tid) for tid in x["all_s1_toks"]]
                    s1_cand_logits = torch.stack([logits_bi[idx_s1, tid] for tid in all_s1])
                    y_s1 = 0 if str(x["s1_val"]).upper() == "SAFE" else 1
                    s1_cand_ce = F.cross_entropy(
                        s1_cand_logits.unsqueeze(0),
                        torch.tensor([y_s1], device=bridge.device, dtype=torch.long),
                    )
                    tgt_tid = all_s1[y_s1]
                    other_logits = [
                        logits_bi[idx_s1, tid] for j, tid in enumerate(all_s1) if j != y_s1 and tid != tgt_tid
                    ]
                    if other_logits:
                        s1_margin = 0.5 * F.relu(2.5 + torch.stack(other_logits).max() - s1_cand_logits[y_s1])
                    else:
                        s1_margin = torch.zeros((), device=bridge.device, dtype=torch.float32)
                    m0_val = float(m0_ref_batch[g_idx]) if m0_ref_batch is not None else float(local_m0[bi])  # type: ignore[index]
                    ans_inv_i = float(rf_ans_inv_lambda) * ((m_bi - m0_val) ** 2)
                    p3_w = 1.0 / float(n_p3_global)
                    micro_loss = micro_loss + p3_w * (s1_cand_ce + s1_margin + ans_inv_i)
                    tot_rf_s1_ce += float(s1_cand_ce.item()) * p3_w
                    tot_rf_ans_inv += float(ans_inv_i.item()) * p3_w
            else:
                micro_loss = micro_loss + w_r * (
                    dec_i + float(ce_lambda) * full_i + float(legal_prefix_lambda) * lp_i
                )

        if pair_weights and margin_lambda > 0.0 and (not train_rf_gate) and mode == "normal":
            for bi in range(0, bsz - 1, 2):
                g_k0 = s0 + bi
                w_p = pair_weights.get(g_k0)
                if w_p is None:
                    continue
                s_i = float(sub[bi]["cand_sign"])
                s_a = float(sub[bi]["cand_sign"])
                s_b = float(sub[bi + 1]["cand_sign"])
                ptype = (
                    str(pair_flags[g_k0 // 2].get("pair_type", "pair"))
                    if (pair_flags is not None and (g_k0 // 2) < len(pair_flags))
                    else "pair"
                )
                pm_diff = F.relu(2.0 - s_i * (row_margins[bi] - row_margins[bi + 1]))
                pm_sides = 0.5 * (
                    F.relu(1.0 - s_a * row_margins[bi]) + F.relu(1.0 - s_b * row_margins[bi + 1])
                )
                pm_i = pm_diff + pm_sides
                if str(sub[bi]["primitive"]) == "P2" and ptype == "dir_pair":
                    weak_side = torch.minimum(s_a * row_margins[bi], s_b * row_margins[bi + 1])
                    pm_i = pm_i + 0.5 * F.relu(1.0 - weak_side)
                micro_loss = micro_loss + float(margin_lambda) * float(w_p) * pm_i
                tot_margin += float(pm_i.item()) * float(w_p)
                if pair_flags is not None and (g_k0 // 2) < len(pair_flags):
                    prim_k = str(sub[bi]["primitive"])
                    ma_s = float((s_a * row_margins[bi]).item())
                    mb_s = float((s_b * row_margins[bi + 1]).item())
                    dir_a = sub[bi].get("direction")
                    dir_b = sub[bi + 1].get("direction")
                    if ptype == "dir_pair" and dir_a in ("stronger", "weaker") and dir_b in ("stronger", "weaker"):
                        is_int_a = dir_a == "weaker"
                        is_int_b = dir_b == "weaker"
                        margin_stats["P2_dir_pair_weak_side"].append(min(ma_s, mb_s))
                        opp_flag = sub[bi].get("opp_window_answer")
                        if opp_flag is not None:
                            margin_stats["P2_dir_pair_oppT" if bool(opp_flag) else "P2_dir_pair_oppF"].append(
                                min(ma_s, mb_s)
                            )
                    else:
                        itype_a = sub[bi].get("intervention_type")
                        itype_b = sub[bi + 1].get("intervention_type")
                        ex_a = str(sub[bi]["example_id"])
                        ex_b = str(sub[bi + 1]["example_id"])
                        is_int_a = (itype_a is not None) or ("int_" in ex_a) or ("_no" in ex_a) or ("_outL" in ex_a)
                        is_int_b = (itype_b is not None) or ("int_" in ex_b) or ("_no" in ex_b) or ("_outL" in ex_b)
                    margin_stats[f"{prim_k}_{ptype}_sideA" if not is_int_a else f"{prim_k}_{ptype}_int"].append(ma_s)
                    margin_stats[f"{prim_k}_{ptype}_sideB" if not is_int_b else f"{prim_k}_{ptype}_int"].append(mb_s)
                    if not is_int_a:
                        margin_stats[f"{prim_k}_{ptype}_orig"].append(ma_s)
                    if not is_int_b:
                        margin_stats[f"{prim_k}_{ptype}_orig"].append(mb_s)

        if (
            add_reader_aux_loss
            and (not train_rf_gate)
            and mode == "normal"
            and sess.cached_reader_w_logit is not None
            and sess.cached_reader_t_logit is not None
        ):
            aux_indices = [
                bi
                for bi, x in enumerate(sub)
                if x["primitive"] == "P2"
                and x.get("active_window") in ("old", "safe")
                and x.get("direction") in ("stronger", "weaker")
            ]
            if aux_indices:
                idx_t = torch.tensor(aux_indices, device=bridge.device, dtype=torch.long)
                w_lg = sess.cached_reader_w_logit[idx_t]
                t_lg = sess.cached_reader_t_logit[idx_t]
                is_old_t = torch.tensor(
                    [1.0 if sub[bi]["active_window"] == "old" else 0.0 for bi in aux_indices],
                    device=bridge.device,
                    dtype=torch.float32,
                )
                t_sgn_t = torch.tensor(
                    [1.0 if sub[bi]["direction"] == "stronger" else -1.0 for bi in aux_indices],
                    device=bridge.device,
                    dtype=torch.float32,
                )
                aux_w = 0.1 * F.binary_cross_entropy_with_logits(w_lg, is_old_t, reduction="sum") / float(n_aux_global)
                aux_t = 0.1 * F.softplus(-t_sgn_t * t_lg).sum() / float(n_aux_global)
                micro_loss = micro_loss + aux_w + aux_t
                tot_reader_aux += float((aux_w + aux_t).item())

        if train_rf_gate:
            if (bridge.gate_query_layer_idx != bridge.earliest_phys_layer_idx) and ("h_star_query" in sub[0]):
                h_star = torch.stack(
                    [x["h_star_query"].to(device=bridge.device, dtype=bridge.dtype) for x in sub], dim=0
                )
            else:
                b_arange = torch.arange(bsz, device=bridge.device, dtype=torch.long)
                h_star = hp[b_arange, rf_starts - 1]
            rf_logits = bridge.compute_rf_gate_logits(h_star)
            is_p3 = (prim_ids == 2).float()
            gate_bce = F.binary_cross_entropy_with_logits(rf_logits, is_p3)
            micro_loss = micro_loss + gate_bce * weight
            tot_gate_bce += float(gate_bce.item()) * weight
            with torch.no_grad():
                preds = (rf_logits > 0.0).float()
                gate_correct += int((preds == is_p3).sum().item())
                gate_total += bsz

        (micro_loss * float(loss_scale)).backward()
        tot_loss += float(micro_loss.item()) * float(loss_scale)
        res_E_vals.extend(sess.res_norm_E_vals)
        res_F_vals.extend(sess.res_norm_F_vals)
        res_reader_vals.extend(sess.res_norm_reader_vals)
        reader_pre_cap_norms.extend(sess.reader_pre_cap_norms)
        reader_cap_hits.extend(sess.reader_cap_hits)
        reader_s_vals.extend(sess.reader_s_vals)
        if sess.cached_ab_diff_gate is not None:
            s_cpu = sess.cached_ab_diff_gate.detach().cpu().tolist()
            for bi, x in enumerate(sub):
                if x["primitive"] == "P2" and float(s_cpu[bi]) < 0.5:
                    p2_s_zero_count += 1
        h_nat_vals.extend(sess.h_nat_norm_vals)
        cross_win_vals.extend(sess.cross_win_vals)

    pre_p50 = float(np.percentile(reader_pre_cap_norms, 50)) if reader_pre_cap_norms else 0.0
    pre_p95 = float(np.percentile(reader_pre_cap_norms, 95)) if reader_pre_cap_norms else 0.0
    pre_max = float(max(reader_pre_cap_norms)) if reader_pre_cap_norms else 0.0
    cap_hit_frac = float(sum(reader_cap_hits) / len(reader_cap_hits)) if reader_cap_hits else 0.0
    return {
        "loss": tot_loss,
        "decision_ce": tot_dec_ce,
        "full_ce": tot_full_ce,
        "legal_prefix_loss": tot_legal_pref,
        "paired_margin_loss": tot_margin,
        "erased_trie_loss": tot_erased_trie,
        "reader_aux_loss": tot_reader_aux,
        "margin_means": {k: float(sum(v) / len(v)) for k, v in margin_stats.items() if v},
        "rf_s1_cand_ce": tot_rf_s1_ce,
        "rf_ans_inv_loss": tot_rf_ans_inv,
        "gate_bce": tot_gate_bce,
        "gate_acc": float(gate_correct / gate_total) if gate_total > 0 else None,
        "res_norm_E": float(sum(res_E_vals) / len(res_E_vals)) if res_E_vals else 0.0,
        "res_norm_F": float(sum(res_F_vals) / len(res_F_vals)) if res_F_vals else 0.0,
        "res_norm_reader": float(sum(res_reader_vals) / len(res_reader_vals)) if res_reader_vals else 0.0,
        "reader_pre_cap_p50": pre_p50,
        "reader_pre_cap_p95": pre_p95,
        "reader_pre_cap_max": pre_max,
        "reader_cap_hit_frac": cap_hit_frac,
        "p2_s_zero_count": int(p2_s_zero_count),
        "h_nat_norm": float(sum(h_nat_vals) / len(h_nat_vals)) if h_nat_vals else 0.0,
        "cross_win": float(sum(cross_win_vals) / len(cross_win_vals)) if cross_win_vals else 0.0,
    }


def _grad_l2_norm(params: Sequence[torch.nn.Parameter]) -> float:
    sq = 0.0
    for p in params:
        if p.grad is not None:
            sq += float(p.grad.detach().float().pow(2).sum().item())
    return math.sqrt(sq)


def _cosine_lr(step: int, total_steps: int, lr_max: float, lr_min: float, warmup_steps: int = 0) -> float:
    if total_steps <= 1:
        return lr_max
    if warmup_steps > 0 and step < warmup_steps:
        return lr_max * float(step + 1) / float(warmup_steps)
    prog = float(step - warmup_steps) / float(max(1, total_steps - warmup_steps))
    prog = min(1.0, max(0.0, prog))
    return lr_min + 0.5 * (lr_max - lr_min) * (1.0 + math.cos(math.pi * prog))


# ---------------------------------------------------------------------------
# Stage 1 & Stage 2 Shared Warmups (FormatAdapterRank2 + Primitive-Gated R_F)
# ---------------------------------------------------------------------------


def _build_stage1_warmup_stream(
    train_by_prim: Mapping[str, Sequence[Mapping[str, Any]]],
    extra_by_prim: Mapping[str, Sequence[Mapping[str, Any]]],
    total_items: int,
    rng: random.Random,
) -> tuple[list[Mapping[str, Any]], list[str]]:
    """Build Stage 1 format warmup stream with independent per-(primitive, source) balanced target cycles."""
    fmt_rows: list[Mapping[str, Any]] = []
    fmt_targets: list[str] = []
    p_cycle = ("P1", "P2", "P3")
    p_cursors = {"P1": 0, "P2": 0, "P3": 0}
    e_cursors = {"P1": 0, "P2": 0, "P3": 0}
    target_cycles: dict[tuple[str, str], list[tuple[str, str]]] = {}

    def _next_target(pr: str, src_tag: str) -> tuple[str, str]:
        key = (pr, src_tag)
        buf = target_cycles.get(key)
        if not buf:
            buf = list(VALID_PAIRS_BY_PRIM[pr])
            rng.shuffle(buf)
            target_cycles[key] = buf
        return buf.pop()

    for k in range(int(total_items)):
        pr = p_cycle[k % 3]
        if (k % 2 == 1) and len(extra_by_prim.get(pr, ())) > 0:
            pool = extra_by_prim[pr]
            fmt_rows.append(pool[e_cursors[pr] % len(pool)])
            e_cursors[pr] += 1
            src_tag = "extra"
        else:
            pool = train_by_prim[pr]
            fmt_rows.append(pool[p_cursors[pr] % len(pool)])
            p_cursors[pr] += 1
            src_tag = "orig"
        s1_v, ans_v = _next_target(pr, src_tag)
        fmt_targets.append(f"S1:{s1_v} ANS:{ans_v}")
    return fmt_rows, fmt_targets


def train_shared_warmups(
    backbone: torch.nn.Module,
    tokenizer: Any,
    train_rows: Sequence[Mapping[str, Any]],
    train_stats: Mapping[str, Any],
    seed: int = 20261203,
    *,
    device: torch.device | str | None = None,
    dtype: torch.dtype | None = None,
    active_layers: Sequence[int] = b13.ACTIVE_LAYERS,
    rf_layers: Sequence[int] | None = None,
    format_layers: Sequence[int] | None = None,
    format_rank: int | Sequence[int] | None = None,
    format_steps: int = 160,
    rf_steps: int = 64,
    batch_size: int = 16,
    lr: float | None = None,
    fmt_lr: float = 1e-3,
    rf_lr: float = 2e-3,
    beta_init: float = 2.0,
    learn_beta: bool = False,
    ce_lambda: float = 0.50,
    legal_prefix_lambda: float = 1.0,
    rf_ans_inv_lambda: float = 1.0,
    clip_norm: float = 1.0,
    use_grad_ckpt: bool = True,
    micro_batch_size: int | None = None,
    unit_mode: str = "sqrt_E",
    encoding_mode: str = "phi_const_norm",
    num_knots: int | None = None,
    extra_format_rows: Sequence[Mapping[str, Any]] | None = None,
    return_diagnostics: bool = False,
) -> (
    tuple[dict[str, torch.Tensor], dict[str, torch.Tensor], torch.Tensor]
    | tuple[dict[str, torch.Tensor], dict[str, torch.Tensor], torch.Tensor, dict[str, Any]]
):
    """Run expanded FormatAdapterRank2 warmup (Stage 1) and neutralized P3 R_F + gate warmup (Stage 2)."""
    t0 = time.perf_counter()
    first_p = next(backbone.parameters())
    dev = torch.device(device) if device is not None else first_p.device
    dt = dtype if dtype is not None else first_p.dtype

    eff_fmt_lr = float(lr) if lr is not None else float(fmt_lr)
    eff_rf_lr = float(lr) if lr is not None else float(rf_lr)

    rng = random.Random(int(seed))
    train_by_prim: dict[str, list[Mapping[str, Any]]] = defaultdict(list)
    for r in train_rows:
        train_by_prim[str(r["primitive"]).upper()].append(r)
    for prim in ("P1", "P2", "P3"):
        assert len(train_by_prim[prim]) > 0, f"train_rows missing primitive {prim}"
        rng.shuffle(train_by_prim[prim])

    extra_by_prim: dict[str, list[Mapping[str, Any]]] = defaultdict(list)
    if extra_format_rows:
        for r in extra_format_rows:
            extra_by_prim[str(r["primitive"]).upper()].append(r)
        for prim in list(extra_by_prim.keys()):
            rng.shuffle(extra_by_prim[prim])

    # Stage 1: Stratified P1/P2/P3 format rows with independent per-(prim, source) target cycles
    fmt_rows, fmt_targets = _build_stage1_warmup_stream(
        train_by_prim,
        extra_by_prim,
        int(format_steps) * int(batch_size),
        rng,
    )

    # Stage 2: Stratified 50% P3 balanced across (OLD/SAFE) x (orig YES/NO) + 25% P1 + 25% P2
    p3_cells: dict[tuple[str, str], list[Mapping[str, Any]]] = {
        ("SAFE", "YES"): [],
        ("SAFE", "NO"): [],
        ("OLD", "YES"): [],
        ("OLD", "NO"): [],
    }
    p3_rf_pool = list(train_by_prim["P3"]) + list(extra_by_prim["P3"])
    for r in p3_rf_pool:
        s1_v, ans_v = _parse_target_fields(str(r["target"]))
        if (s1_v, ans_v) in p3_cells:
            p3_cells[(s1_v, ans_v)].append(r)
    for cell_lst in p3_cells.values():
        rng.shuffle(cell_lst)
    p3_safe_pool = p3_cells[("SAFE", "YES")] + p3_cells[("SAFE", "NO")]
    p3_old_pool = p3_cells[("OLD", "YES")] + p3_cells[("OLD", "NO")]
    assert len(p3_safe_pool) > 0 and len(p3_old_pool) > 0

    p1_rf_pool = list(train_by_prim["P1"]) + list(extra_by_prim["P1"])
    p2_rf_pool = list(train_by_prim["P2"]) + list(extra_by_prim["P2"])
    rng.shuffle(p1_rf_pool)
    rng.shuffle(p2_rf_pool)

    cell_order = (("SAFE", "YES"), ("SAFE", "NO"), ("OLD", "YES"), ("OLD", "NO"))
    cell_cursors = {c: 0 for c in cell_order}
    c_p1 = 0
    c_p2 = 0
    rf_rows: list[Mapping[str, Any]] = []
    for _step in range(int(rf_steps)):
        batch_rf: list[Mapping[str, Any]] = []
        n_p3 = max(2, int(batch_size) // 2)
        n_p1 = (int(batch_size) - n_p3) // 2
        n_p2 = int(batch_size) - n_p3 - n_p1
        for k in range(n_p3):
            cell = cell_order[k % 4]
            cpool = p3_cells[cell]
            if not cpool:
                cpool = p3_safe_pool if cell[0] == "SAFE" else p3_old_pool
            batch_rf.append(cpool[cell_cursors[cell] % len(cpool)])
            cell_cursors[cell] += 1
        for _ in range(n_p1):
            batch_rf.append(p1_rf_pool[c_p1 % len(p1_rf_pool)])
            c_p1 += 1
        for _ in range(n_p2):
            batch_rf.append(p2_rf_pool[c_p2 % len(p2_rf_pool)])
            c_p2 += 1
        rng.shuffle(batch_rf)
        rf_rows.extend(batch_rf)

    bridge = b13.Stage13Bridge(
        backbone=backbone,
        tokenizer=tokenizer,
        train_stats=train_stats,
        arm="A",
        device=dev,
        dtype=dt,
        use_grad_ckpt=use_grad_ckpt,
        seed=int(seed),
        active_layers=tuple(active_layers),
        rf_layers=tuple(rf_layers) if rf_layers is not None else None,
        format_layers=tuple(format_layers) if format_layers is not None else None,
        format_rank=format_rank,
        unit_mode=unit_mode,
        encoding_mode=encoding_mode,
        num_knots=num_knots,
        beta_init=beta_init,
        learn_beta=learn_beta,
    )

    cache_bs = max(16, int(batch_size))
    fmt_cached = _build_cached_sequences_v13(bridge, fmt_rows, override_targets=fmt_targets, batch_size=cache_bs)
    rf_cached = _build_cached_sequences_v13(bridge, rf_rows, batch_size=cache_bs)

    # Stage 1: FormatAdapterRank2 warmup
    for p in bridge.format_adapter.parameters():
        p.requires_grad_(True)
    for p in list(bridge.R_E.parameters()) + list(bridge.R_F.parameters()) + [bridge.w_rf_gate]:
        p.requires_grad_(False)

    opt_fmt = torch.optim.AdamW(
        list(bridge.format_adapter.parameters()),
        lr=eff_fmt_lr,
        betas=(0.9, 0.999),
        weight_decay=0.0,
    )
    bridge.verify_whitelist(stage="fmt_warmup", optimizer=opt_fmt)

    fmt_losses: list[float] = []
    for step in range(int(format_steps)):
        cur_lr = _cosine_lr(step, int(format_steps), eff_fmt_lr, 0.1 * eff_fmt_lr, warmup_steps=0)
        for pg in opt_fmt.param_groups:
            pg["lr"] = cur_lr
        sub = fmt_cached[step * int(batch_size) : (step + 1) * int(batch_size)]
        opt_fmt.zero_grad()
        metrics = _run_cached_step_accum(
            bridge,
            sub,
            packet_hexes=[b13.ERASED_PACKET_HEX] * len(sub),
            mode="format_only",
            use_format_adapter=True,
            use_grad_ckpt=use_grad_ckpt,
            legal_prefix_lambda=legal_prefix_lambda,
            micro_batch_size=micro_batch_size,
        )
        torch.nn.utils.clip_grad_norm_(list(bridge.format_adapter.parameters()), float(clip_norm))
        opt_fmt.step()
        fmt_losses.append(metrics["loss"])

    bridge.format_adapter.eval()
    for p in bridge.format_adapter.parameters():
        p.requires_grad_(False)
    fmt_state = {k: v.detach().cpu().clone() for k, v in bridge.format_adapter.state_dict().items()}

    # Stage 2: Primitive-gated R_F + w_rf_gate warmup (P3 S1 candidate CE + gate BCE + ANS invariance)
    with torch.no_grad():
        for p in bridge.R_F.parameters():
            p.zero_()
        bridge.w_rf_gate.zero_()
    for p in bridge.R_E.parameters():
        p.requires_grad_(False)
    for p in bridge.R_F.parameters():
        p.requires_grad_(True)
    bridge.w_rf_gate.requires_grad_(True)

    rf_params = list(bridge.R_F.parameters()) + [bridge.w_rf_gate]
    opt_rf = torch.optim.AdamW(rf_params, lr=eff_rf_lr, betas=(0.9, 0.999), weight_decay=0.0)
    bridge.verify_whitelist(stage="rf_warmup", optimizer=opt_rf)

    m0_refs = _precompute_stage2_m0_refs(bridge, rf_cached, batch_size=cache_bs)

    rf_losses: list[float] = []
    rf_s1_ces: list[float] = []
    rf_ans_invs: list[float] = []
    rf_gate_accs: list[float] = []
    for step in range(int(rf_steps)):
        cur_lr = _cosine_lr(step, int(rf_steps), eff_rf_lr, 0.1 * eff_rf_lr, warmup_steps=0)
        for pg in opt_rf.param_groups:
            pg["lr"] = cur_lr
        s0 = step * int(batch_size)
        s1 = (step + 1) * int(batch_size)
        sub = rf_cached[s0:s1]
        opt_rf.zero_grad()
        metrics = _run_cached_step_accum(
            bridge,
            sub,
            packet_hexes=[str(x["packet_hex"]) for x in sub],
            mode="erased_keep_flags",
            use_format_adapter=True,
            use_grad_ckpt=use_grad_ckpt,
            ce_lambda=ce_lambda,
            micro_batch_size=micro_batch_size,
            pass_primitive_ids=True,
            train_rf_gate=True,
            m0_ref_batch=m0_refs[s0:s1],
            rf_ans_inv_lambda=rf_ans_inv_lambda,
        )
        torch.nn.utils.clip_grad_norm_(rf_params, float(clip_norm))
        opt_rf.step()
        rf_losses.append(metrics["loss"])
        rf_s1_ces.append(metrics["rf_s1_cand_ce"])
        rf_ans_invs.append(metrics["rf_ans_inv_loss"])
        if metrics["gate_acc"] is not None:
            rf_gate_accs.append(float(metrics["gate_acc"]))

    for p in bridge.R_F.parameters():
        p.requires_grad_(False)

    # Diverse-weighted zero-reinit L2-ridge + asymmetric hard-neg margin + neutral anchor + held-out tau calibration
    gate_diag: dict[str, Any] = {"rf_gate_threshold": 0.0}
    if int(rf_steps) >= 8:
        all_rids = sorted({str(r.get("record_id", r["example_id"])) for r in train_rows})
        rng.shuffle(all_rids)
        if len(all_rids) >= 8:
            n_fit_rids = max(4, int(round(0.75 * len(all_rids))))
            fit_rids = set(all_rids[:n_fit_rids])
            cal_rids = set(all_rids[n_fit_rids:])
        else:
            fit_rids = set(all_rids)
            cal_rids = set(all_rids)

        def _rid(row: Mapping[str, Any]) -> str:
            return str(row.get("record_id", row["example_id"]))

        def _extract_fields(row: Mapping[str, Any]) -> dict[str, str]:
            prm = str(row["prompt"])
            low = prm.lower()
            win = "safe" if (re.search(r"\bsafe\b", low) and not re.search(r"\bold\b", low)) else "old"
            if re.search(r"\bold\b", low) and re.search(r"\bsafe\b", low):
                win = "old" if low.index("old") < low.index("safe") else "safe"
            mp = re.search(r"\bP=([+-]?\d[^\s,.;:]*)", prm)
            ma = re.search(r"\bA=([+-]?\d[^\s,.;:]*)", prm)
            mb = re.search(r"\bB=([+-]?\d[^\s,.;:]*)", prm)
            cleaned = re.sub(r"\b[PAB]=[+-]?\d[^\s,.;:]*", " ", prm)
            taus = re.findall(r"(?<![A-Za-z0-9_])(\d+\.\d+)(?![A-Za-z0-9_])", cleaned)
            return {
                "p_expr": mp.group(1) if mp else "",
                "a_expr": ma.group(1) if ma else "",
                "b_expr": mb.group(1) if mb else "",
                "win": win,
                "tau": taus[-1] if taus else "1.00",
            }

        extra_all = list(extra_format_rows or [])
        gate_fit_rows: list[tuple[Mapping[str, Any], float, bool]] = []
        gate_cal_rows: list[tuple[Mapping[str, Any], float]] = []

        for prim_k in ("P1", "P2", "P3"):
            y_val = 1.0 if prim_k == "P3" else 0.0
            e_fit = [r for r in extra_all if str(r.get("primitive", "")).upper() == prim_k and _rid(r) in fit_rids]
            o_fit = [r for r in train_by_prim[prim_k] if _rid(r) in fit_rids]
            rng.shuffle(e_fit)
            rng.shuffle(o_fit)
            for r in e_fit[:1000]:
                gate_fit_rows.append((r, y_val, False))
            for r in o_fit[:300]:
                gate_fit_rows.append((r, y_val, False))

            e_cal = [r for r in extra_all if str(r.get("primitive", "")).upper() == prim_k and _rid(r) in cal_rids]
            o_cal = [r for r in train_by_prim[prim_k] if _rid(r) in cal_rids]
            rng.shuffle(e_cal)
            rng.shuffle(o_cal)
            for r in e_cal[:160]:
                gate_cal_rows.append((r, y_val))
            for r in o_cal[:100]:
                gate_cal_rows.append((r, y_val))

        # Boilerplate-free neutral negative anchors (y=0) on fit_rids only (0 OOD phrases)
        p1_fit_orig = [r for r in train_by_prim["P1"] if _rid(r) in fit_rids]
        p2_fit_orig = [r for r in train_by_prim["P2"] if _rid(r) in fit_rids]
        rng.shuffle(p1_fit_orig)
        rng.shuffle(p2_fit_orig)
        p1_neu_tpls = (
            "P={p_expr}; {win}; {tau}",
            "Channel {win}: P={p_expr}; confirm >= {tau}",
            "Select HI/YES or LO/NO on {win} branch for P={p_expr}; {tau}",
            "Branch {win}: evaluate P={p_expr}; select HI/YES if >= {tau}, else LO/NO",
        )
        p2_neu_tpls = (
            "A={a_expr}; B={b_expr}; {win}",
            "Branch {win}: A={a_expr} vs B={b_expr}; Select stronger",
            "Branch {win}: A={a_expr} vs B={b_expr}; Select weaker",
            "Channel {win}: A={a_expr} vs B={b_expr}; confirm lower power",
        )
        for idx_n, r in enumerate(p1_fit_orig[:200]):
            f = _extract_fields(r)
            if f["p_expr"]:
                gate_fit_rows.append(
                    (
                        {"prompt": p1_neu_tpls[idx_n % len(p1_neu_tpls)].format(**f), "primitive": "P1"},
                        0.0,
                        True,
                    )
                )
        for idx_n, r in enumerate(p2_fit_orig[:200]):
            f = _extract_fields(r)
            if f["a_expr"] and f["b_expr"]:
                gate_fit_rows.append(
                    (
                        {"prompt": p2_neu_tpls[idx_n % len(p2_neu_tpls)].format(**f), "primitive": "P2"},
                        0.0,
                        True,
                    )
                )

        # Held-out train-origin novel-syntax calibration rows on cal_rids only (0 OOD overlap)
        p1_cal_tpls = (
            "On {win} branch, P={p_expr}: report whether amp >= {tau}.",
            "Measure P={p_expr} on {win} channel; confirm if amp >= {tau}.",
            "Select HI/YES if {win} branch P={p_expr} reaches {tau}, else LO/NO.",
        )
        p2_cal_tpls = (
            "On {win} channel, compare A={a_expr} and B={b_expr}; select stronger.",
            "Between A={a_expr} and B={b_expr} on {win} branch, confirm lower power.",
        )
        p3_cal_tpls = (
            "Route P={p_expr} to SAFE when update_accepted else OLD; test amp >= {tau}.",
            "Pick trusted channel (SAFE if update trusted else OLD on fallback) for P={p_expr}; verify amp >= {tau}.",
        )
        for prim_k, tpls in (("P1", p1_cal_tpls), ("P2", p2_cal_tpls), ("P3", p3_cal_tpls)):
            c_orig = [r for r in train_by_prim[prim_k] if _rid(r) in cal_rids]
            rng.shuffle(c_orig)
            y_val = 1.0 if prim_k == "P3" else 0.0
            for idx_c, r in enumerate(c_orig[:40]):
                f = _extract_fields(r)
                tpl = tpls[idx_c % len(tpls)]
                if prim_k in ("P1", "P3") and f["p_expr"]:
                    prm = tpl.format(p_expr=f["p_expr"], win=f["win"], tau=f["tau"])
                    gate_cal_rows.append(({"prompt": prm, "primitive": prim_k}, y_val))
                elif prim_k == "P2" and f["a_expr"] and f["b_expr"]:
                    prm = tpl.format(a_expr=f["a_expr"], b_expr=f["b_expr"], win=f["win"])
                    gate_cal_rows.append(({"prompt": prm, "primitive": prim_k}, y_val))

        rng.shuffle(gate_fit_rows)
        rng.shuffle(gate_cal_rows)

        tok_g = bridge.tokenizer
        carrier_g = list(bridge.carrier_token_ids)
        pad_id_g = int(getattr(tok_g, "pad_token_id", 0) or 0) if tok_g is not None else 0

        @torch.no_grad()
        def _extract_h_star(rows_in: Sequence[Mapping[str, Any]]) -> torch.Tensor:
            hs: list[torch.Tensor] = []
            step_bs = max(16, cache_bs)
            for g0 in range(0, len(rows_in), step_bs):
                sub_g = rows_in[g0 : g0 + step_bs]
                seqs_g: list[list[int]] = []
                rfs_g: list[int] = []
                for rg in sub_g:
                    p_raw = str(rg["prompt"])
                    p_txt = p_raw if p_raw.startswith("<|im_start|>user\n") else b13.format_physical_prompt(p_raw)
                    p_ids = _encode_ids(tok_g, p_txt) if tok_g is not None else [20 + (ord(c) % 60) for c in p_txt]
                    seqs_g.append(p_ids + carrier_g)
                    rfs_g.append(len(p_ids))
                ml_g = max(len(s) for s in seqs_g)
                it_g = torch.full((len(sub_g), ml_g), pad_id_g, device=dev, dtype=torch.long)
                am_g = torch.zeros((len(sub_g), ml_g), device=dev, dtype=torch.long)
                for bi_g, s_g in enumerate(seqs_g):
                    it_g[bi_g, : len(s_g)] = torch.tensor(s_g, device=dev, dtype=torch.long)
                    am_g[bi_g, : len(s_g)] = 1
                hq_g = bridge.extract_pre_query_hidden(it_g, am_g)
                b_ar_g = torch.arange(len(sub_g), device=dev, dtype=torch.long)
                rf_t_g = torch.tensor([r - 1 for r in rfs_g], device=dev, dtype=torch.long)
                hs.append(hq_g[b_ar_g, rf_t_g].detach().cpu())
            return torch.cat(hs, dim=0) if hs else torch.empty((0, bridge.hidden_size), dtype=dt)

        if gate_fit_rows:
            h_fit_all = _extract_h_star([x[0] for x in gate_fit_rows]).to(device=dev)
            y_fit_all = torch.tensor([x[1] for x in gate_fit_rows], device=dev, dtype=torch.float32)
            is_neu_all = torch.tensor([x[2] for x in gate_fit_rows], device=dev, dtype=torch.bool)

            def _fit_gate_ridge(neg_m: float, pos_m: float, neu_m: float, n_steps: int) -> None:
                with torch.no_grad():
                    bridge.w_rf_gate.zero_()
                opt_gate = torch.optim.AdamW([bridge.w_rf_gate], lr=5e-3, betas=(0.9, 0.999), weight_decay=0.0)
                n_g = h_fit_all.shape[0]
                g_bs = min(192, n_g)
                for _gs in range(n_steps):
                    idx_perm = torch.randperm(n_g, device=dev)[:g_bs]
                    hb = h_fit_all[idx_perm]
                    yb = y_fit_all[idx_perm]
                    nb = is_neu_all[idx_perm]
                    opt_gate.zero_grad()
                    lg_b = bridge.compute_rf_gate_logits(hb)
                    is_p3_b = yb > 0.5
                    is_neg_b = ~is_p3_b
                    is_neu_b = nb & is_neg_b
                    w_bce = torch.where(is_p3_b, torch.full_like(yb, 1.5), torch.full_like(yb, 3.5))
                    bce_g = F.binary_cross_entropy_with_logits(lg_b, yb, weight=w_bce)
                    l2_ridge = 0.002 * bridge.w_rf_gate.pow(2).sum()
                    neg_margin = (
                        (
                            2.0 * F.relu(neg_m + lg_b[is_neg_b]).mean()
                            + 0.5 * F.relu((neg_m - 0.5) + lg_b[is_neg_b].max())
                        )
                        if bool(is_neg_b.any().item())
                        else 0.0
                    )
                    pos_margin = (
                        (
                            1.25 * F.relu(pos_m - lg_b[is_p3_b]).mean()
                            + 0.5 * F.relu((pos_m - 0.5) - lg_b[is_p3_b].min())
                        )
                        if bool(is_p3_b.any().item())
                        else 0.0
                    )
                    neu_margin = (
                        1.5 * F.relu(neu_m + lg_b[is_neu_b]).mean()
                        if bool(is_neu_b.any().item())
                        else 0.0
                    )
                    loss_g = bce_g + l2_ridge + 0.5 * (neg_margin + pos_margin + neu_margin)
                    loss_g.backward()
                    torch.nn.utils.clip_grad_norm_([bridge.w_rf_gate], float(clip_norm))
                    opt_gate.step()

            _fit_gate_ridge(3.5, 3.0, 4.0, 400)

            if gate_cal_rows:
                h_cal_all = _extract_h_star([x[0] for x in gate_cal_rows]).to(device=dev)
                y_cal_all = torch.tensor([x[1] for x in gate_cal_rows], device=dev, dtype=torch.float32)
                with torch.no_grad():
                    cal_lg = bridge.compute_rf_gate_logits(h_cal_all)
                    cal_p12 = cal_lg[y_cal_all < 0.5]
                    cal_p3 = cal_lg[y_cal_all > 0.5]
                    max_p12 = float(cal_p12.max().item()) if cal_p12.numel() > 0 else 0.0
                    min_p3 = float(cal_p3.min().item()) if cal_p3.numel() > 0 else 0.0
                if max_p12 >= min_p3:
                    _fit_gate_ridge(4.5, 3.5, 5.0, 450)
                    with torch.no_grad():
                        cal_lg = bridge.compute_rf_gate_logits(h_cal_all)
                        cal_p12 = cal_lg[y_cal_all < 0.5]
                        cal_p3 = cal_lg[y_cal_all > 0.5]
                        max_p12 = float(cal_p12.max().item()) if cal_p12.numel() > 0 else 0.0
                        min_p3 = float(cal_p3.min().item()) if cal_p3.numel() > 0 else 0.0
                tau_cal = 0.5 * (max_p12 + min_p3) if (cal_p12.numel() > 0 and cal_p3.numel() > 0) else 0.0
                with torch.no_grad():
                    bridge.rf_gate_threshold.fill_(tau_cal)
                    fit_lg = bridge.compute_rf_gate_logits(h_fit_all)
                    fit_max_p12 = float(fit_lg[y_fit_all < 0.5].max().item()) if bool((y_fit_all < 0.5).any()) else 0.0
                    fit_min_p3 = float(fit_lg[y_fit_all > 0.5].min().item()) if bool((y_fit_all > 0.5).any()) else 0.0
                gate_diag = {
                    "n_fit": int(len(gate_fit_rows)),
                    "n_cal": int(len(gate_cal_rows)),
                    "gate_fit_max_p12": fit_max_p12,
                    "gate_fit_min_p3": fit_min_p3,
                    "gate_cal_max_p12": max_p12,
                    "gate_cal_min_p3": min_p3,
                    "rf_gate_threshold": float(tau_cal),
                }

    for p in rf_params:
        p.requires_grad_(False)
    bridge.verify_whitelist(stage="frozen")
    rf_state = {k: v.detach().cpu().clone() for k, v in bridge.R_F.state_dict().items()}
    rf_gate_state = bridge.w_rf_gate.detach().cpu().clone()

    if return_diagnostics:
        diag = {
            "active_layers": [int(x) for x in active_layers],
            "rf_layers": [int(x) for x in bridge.rf_layers],
            "format_steps": int(format_steps),
            "rf_steps": int(rf_steps),
            "batch_size": int(batch_size),
            "fmt_lr": float(eff_fmt_lr),
            "rf_lr": float(eff_rf_lr),
            "fmt_losses": fmt_losses,
            "rf_losses": rf_losses,
            "rf_s1_cand_ces": rf_s1_ces,
            "rf_ans_inv_losses": rf_ans_invs,
            "rf_gate_train_accs": rf_gate_accs,
            "rf_gate_threshold": float(gate_diag["rf_gate_threshold"]),
            "gate_calibration": gate_diag,
            "wall_s": round(time.perf_counter() - t0, 3),
        }
        return fmt_state, rf_state, rf_gate_state, diag
    return fmt_state, rf_state, rf_gate_state


# ---------------------------------------------------------------------------
# Joint Training Engine (Stiefel-QR Retraction + 1x S1/ANS Symmetrization)
# ---------------------------------------------------------------------------


def _build_joint_batch_stream(
    train_rows: Sequence[Mapping[str, Any]],
    train_interventions: Sequence[Mapping[str, Any]] | None,
    *,
    joint_steps: int,
    batch_size: int,
    seed: int,
    intervention_frac: float = 0.50,
) -> list[Mapping[str, Any]]:
    rng = random.Random(int(seed) + 1009)
    orig_by_prim: dict[str, list[Mapping[str, Any]]] = defaultdict(list)
    for r in train_rows:
        orig_by_prim[str(r["primitive"]).upper()].append(r)
    for prim in ("P1", "P2", "P3"):
        assert len(orig_by_prim[prim]) > 0
        rng.shuffle(orig_by_prim[prim])

    has_interv = train_interventions is not None and len(train_interventions) > 0
    int_by_prim: dict[str, list[Mapping[str, Any]]] = defaultdict(list)
    int_pool_all: list[Mapping[str, Any]] = []
    if has_interv:
        assert train_interventions is not None
        for r in train_interventions:
            int_by_prim[str(r["primitive"]).upper()].append(r)
            int_pool_all.append(r)
        for prim in list(int_by_prim.keys()):
            rng.shuffle(int_by_prim[prim])
        rng.shuffle(int_pool_all)

    p_cycle = ("P1", "P2", "P3")
    o_cursors = {"P1": 0, "P2": 0, "P3": 0}
    i_cursors = {"P1": 0, "P2": 0, "P3": 0}
    all_int_cursor = 0

    stream: list[Mapping[str, Any]] = []
    frac = min(1.0, max(0.0, float(intervention_frac))) if has_interv else 0.0
    n_int_per_batch = int(round(float(batch_size) * frac)) if has_interv else 0
    n_orig_per_batch = int(batch_size) - n_int_per_batch

    for step in range(int(joint_steps)):
        batch: list[Mapping[str, Any]] = []
        for k in range(n_orig_per_batch):
            pr = p_cycle[(step * max(1, n_orig_per_batch) + k) % 3]
            pool = orig_by_prim[pr]
            batch.append(pool[o_cursors[pr] % len(pool)])
            o_cursors[pr] += 1
        for k in range(n_int_per_batch):
            pr = p_cycle[(step * max(1, n_int_per_batch) + k) % 3]
            if len(int_by_prim[pr]) > 0:
                pool = int_by_prim[pr]
                batch.append(pool[i_cursors[pr] % len(pool)])
                i_cursors[pr] += 1
            else:
                batch.append(int_pool_all[all_int_cursor % len(int_pool_all)])
                all_int_cursor += 1
        rng.shuffle(batch)
        stream.extend(batch)
    return stream


def _build_paired_joint_stream(
    train_rows: Sequence[Mapping[str, Any]],
    train_interventions: Sequence[Mapping[str, Any]] | None,
    *,
    joint_steps: int,
    batch_size: int,
    seed: int,
    crossed_thresh_pairs: Sequence[tuple[Mapping[str, Any], Mapping[str, Any]]] | None = None,
    p2_dir_pairs: Sequence[tuple[Mapping[str, Any], Mapping[str, Any]]] | None = None,
    p2_dir_quartets: Sequence[tuple[Mapping[str, Any], Mapping[str, Any], Mapping[str, Any], Mapping[str, Any]]] | None = None,
    win_flip_pairs: Sequence[tuple[Mapping[str, Any], Mapping[str, Any]]] | None = None,
    diverse_format_rows: Sequence[Mapping[str, Any]] | None = None,
) -> tuple[list[Mapping[str, Any]], list[dict[str, Any]] | None]:
    """Build 8 source-matched pairs/batch: 3 P1/P3 thresh, 2 P2 quartet/dir, 1 w_flip, 1 coeff_flip, 1 preserve/diverse."""
    if (not train_interventions) and (not crossed_thresh_pairs) and (not p2_dir_pairs) and (not p2_dir_quartets):
        return _build_joint_batch_stream(
            train_rows, train_interventions, joint_steps=joint_steps, batch_size=batch_size, seed=seed
        ), None
    if int(batch_size) < 4 or (int(batch_size) % 2 != 0):
        return _build_joint_batch_stream(
            train_rows, train_interventions, joint_steps=joint_steps, batch_size=batch_size, seed=seed
        ), None

    rng = random.Random(int(seed) + 1009)
    orig_by_id = {str(r["example_id"]): r for r in train_rows}

    if crossed_thresh_pairs is None or (p2_dir_pairs is None and p2_dir_quartets is None):
        try:
            from . import challenge_set_v13 as cs13  # type: ignore
        except ImportError:  # pragma: no cover
            import challenge_set_v13 as cs13  # type: ignore
        if crossed_thresh_pairs is None:
            crossed_thresh_pairs = cs13.generate_crossed_threshold_pairs(train_rows, seed=int(seed) + 1)
        if p2_dir_pairs is None and p2_dir_quartets is None:
            p2_dir_pairs = cs13.generate_p2_direction_pairs(train_rows, seed=int(seed) + 1)

    t_p1 = [p for p in crossed_thresh_pairs if str(p[0]["primitive"]).upper() == "P1"]
    t_p3 = [p for p in crossed_thresh_pairs if str(p[0]["primitive"]).upper() == "P3"]
    d_p2 = list(p2_dir_pairs) if p2_dir_pairs is not None else []
    d_quartets = list(p2_dir_quartets) if p2_dir_quartets is not None else []
    win_pairs = list(win_flip_pairs) if win_flip_pairs else []

    wf_pairs: dict[str, list[tuple[Mapping[str, Any], Mapping[str, Any]]]] = defaultdict(list)
    cf_pairs: dict[str, list[tuple[Mapping[str, Any], Mapping[str, Any]]]] = defaultdict(list)
    pr_pairs: dict[str, list[tuple[Mapping[str, Any], Mapping[str, Any]]]] = defaultdict(list)
    if train_interventions:
        for r in train_interventions:
            src_id = str(r.get("source_example_id", ""))
            src = orig_by_id.get(src_id)
            if src is None:
                continue
            prim = str(r["primitive"]).upper()
            itype = str(r.get("intervention_type", ""))
            pair = (src, r)
            if itype == "w_flip":
                wf_pairs[prim].append(pair)
            elif itype == "coeff_flip":
                cf_pairs[prim].append(pair)
            elif itype in ("w_preserve", "symm_perm", "paraphrase"):
                pr_pairs[prim].append(pair)
            elif itype == "thresh_dir_flip":
                if str(src.get("primitive", "")).upper() != prim:
                    continue
                if str(src.get("target", "")).strip() == str(r.get("target", "")).strip():
                    continue
                if prim == "P1":
                    t_p1.append(pair)
                elif prim == "P3":
                    s1_src, ans_src = _parse_target_fields(str(src["target"]))
                    s1_r, ans_r = _parse_target_fields(str(r["target"]))
                    if s1_src == s1_r and ans_src != ans_r:
                        t_p3.append(pair)
                elif prim == "P2":
                    d_p2.append(pair)

    if diverse_format_rows:
        for r in diverse_format_rows:
            prim = str(r.get("primitive", "")).upper()
            if prim not in ("P1", "P2", "P3"):
                continue
            src = orig_by_id.get(str(r.get("source_example_id", "")))
            pr_pairs[prim].append((src if src is not None else r, r))

    rng.shuffle(t_p1)
    rng.shuffle(t_p3)
    rng.shuffle(d_p2)
    rng.shuffle(d_quartets)
    rng.shuffle(win_pairs)
    for d_map in (wf_pairs, cf_pairs, pr_pairs):
        for lst in d_map.values():
            rng.shuffle(lst)

    all_wf = [x for p in ("P1", "P2", "P3") for x in wf_pairs[p]]
    all_cf = [x for p in ("P1", "P2", "P3") for x in cf_pairs[p]]
    all_pr = [x for p in ("P1", "P2", "P3") for x in pr_pairs[p]]
    if not (t_p1 and t_p3 and (d_p2 or d_quartets)):
        return _build_joint_batch_stream(
            train_rows, train_interventions, joint_steps=joint_steps, batch_size=batch_size, seed=seed
        ), None

    n_pairs_per_batch = int(batch_size) // 2
    c_tp1, c_tp3, c_dp2, c_qp2, c_win = 0, 0, 0, 0, 0
    c_wf = {"P1": 0, "P2": 0, "P3": 0, "ALL": 0}
    c_cf = {"P1": 0, "P2": 0, "P3": 0, "ALL": 0}
    c_pr = {"P1": 0, "P2": 0, "P3": 0, "ALL": 0}
    prims = ("P1", "P2", "P3")

    stream: list[Mapping[str, Any]] = []
    pair_flags_stream: list[dict[str, Any]] = []

    def _pick_prim_pair(
        by_p: Mapping[str, list[tuple[Mapping[str, Any], Mapping[str, Any]]]],
        all_list: list[tuple[Mapping[str, Any], Mapping[str, Any]]],
        cursors: dict[str, int],
        prim: str,
        fallback_pair: tuple[Mapping[str, Any], Mapping[str, Any]],
    ) -> tuple[Mapping[str, Any], Mapping[str, Any]]:
        if by_p[prim]:
            res = by_p[prim][cursors[prim] % len(by_p[prim])]
            cursors[prim] += 1
            return res
        if all_list:
            res = all_list[cursors["ALL"] % len(all_list)]
            cursors["ALL"] += 1
            return res
        return fallback_pair

    opp_quartet_pairs: list[tuple[Mapping[str, Any], Mapping[str, Any]]] = []
    for q_os, q_ow, q_ss, q_sw in d_quartets:
        if bool(q_os.get("opp_window_answer", False)) or (
            str(q_os.get("target", "")).strip() != str(q_ss.get("target", "")).strip()
        ):
            opp_quartet_pairs.append((q_os, q_ss))
            opp_quartet_pairs.append((q_ow, q_sw))
    c_oq_win = 0
    preserve_step = 0
    win_step = 0

    for step in range(int(joint_steps)):
        batch_pairs: list[tuple[Mapping[str, Any], Mapping[str, Any], str, bool]] = []
        # Slot 0: 1 P1 thresh_pair
        if len(batch_pairs) < n_pairs_per_batch:
            pa, pb = t_p1[c_tp1 % len(t_p1)]
            c_tp1 += 1
            batch_pairs.append((pa, pb, "thresh_pair", True))

        # Slot 1: 1 P3 thresh_pair
        if len(batch_pairs) < n_pairs_per_batch:
            pa, pb = t_p3[c_tp3 % len(t_p3)]
            c_tp3 += 1
            batch_pairs.append((pa, pb, "thresh_pair", True))

        # Slots 2-3: 2 P2 dir_pair (3/4 steps from p2_dir_quartets, 1/4 step from p2_dir_pairs)
        n_p2_slots = min(2, max(0, n_pairs_per_batch - len(batch_pairs)))
        use_quartet_step = bool(d_quartets) and ((step % 4 != 3) or (not d_p2))
        if n_p2_slots >= 2 and use_quartet_step:
            q_os, q_ow, q_ss, q_sw = d_quartets[c_qp2 % len(d_quartets)]
            c_qp2 += 1
            batch_pairs.append((q_os, q_ow, "dir_pair", True))
            batch_pairs.append((q_ss, q_sw, "dir_pair", True))
        elif n_p2_slots > 0:
            for _ in range(n_p2_slots):
                if d_p2:
                    pa, pb = d_p2[c_dp2 % len(d_p2)]
                    c_dp2 += 1
                else:
                    q_os, q_ow, _q_ss, _q_sw = d_quartets[c_qp2 % len(d_quartets)]
                    c_qp2 += 1
                    pa, pb = q_os, q_ow
                batch_pairs.append((pa, pb, "dir_pair", True))

        # Slot 4: 1 w_flip pair (rotating P1/P2/P3)
        if len(batch_pairs) < n_pairs_per_batch:
            pr_w = prims[step % 3]
            fb = t_p3[c_tp3 % len(t_p3)]
            pa, pb = _pick_prim_pair(wf_pairs, all_wf, c_wf, pr_w, fb)
            batch_pairs.append((pa, pb, "w_flip", True))

        # Slot 5: 1 dedicated P2 coeff_flip every batch
        if len(batch_pairs) < n_pairs_per_batch:
            fb_p2 = d_p2[c_dp2 % len(d_p2)] if d_p2 else t_p1[c_tp1 % len(t_p1)]
            pa, pb = _pick_prim_pair(cf_pairs, all_cf, c_cf, "P2", fb_p2)
            batch_pairs.append((pa, pb, "coeff_flip", True))

        # Slot 6: 1/3 alternating P1/P3 coeff_flip (step%3==0) and 2/3 extra P1/P3 thresh_pair (step%3!=0)
        if len(batch_pairs) < n_pairs_per_batch:
            if step % 3 == 0:
                pr_c = "P1" if ((step // 3) % 2 == 0) else "P3"
                fb = t_p1[c_tp1 % len(t_p1)] if pr_c == "P1" else t_p3[c_tp3 % len(t_p3)]
                pa, pb = _pick_prim_pair(cf_pairs, all_cf, c_cf, pr_c, fb)
                batch_pairs.append((pa, pb, "coeff_flip", True))
            else:
                if step % 2 == 0:
                    pa, pb = t_p1[c_tp1 % len(t_p1)]
                    c_tp1 += 1
                else:
                    pa, pb = t_p3[c_tp3 % len(t_p3)]
                    c_tp3 += 1
                batch_pairs.append((pa, pb, "thresh_pair", True))

        # Slot 7: 1 preserve_para / win_flip with independent primitive & intervention cursors
        if len(batch_pairs) < n_pairs_per_batch:
            if (step % 4 == 2) and (win_pairs or opp_quartet_pairs):
                if win_pairs and ((win_step % 2 == 0) or not opp_quartet_pairs):
                    pa, pb = win_pairs[c_win % len(win_pairs)]
                    c_win += 1
                else:
                    pa, pb = opp_quartet_pairs[c_oq_win % len(opp_quartet_pairs)]
                    c_oq_win += 1
                win_step += 1
                batch_pairs.append((pa, pb, "win_flip", True))
            else:
                pr_p = prims[preserve_step % 3]
                preserve_step += 1
                fb = (train_rows[0], train_rows[0])
                pa, pb = _pick_prim_pair(pr_pairs, all_pr, c_pr, pr_p, fb)
                batch_pairs.append((pa, pb, "preserve_para", False))

        while len(batch_pairs) < n_pairs_per_batch:
            pa, pb = t_p1[c_tp1 % len(t_p1)]
            c_tp1 += 1
            batch_pairs.append((pa, pb, "thresh_pair", True))

        rng.shuffle(batch_pairs)
        for pa, pb, ptype, is_flip in batch_pairs:
            if rng.random() < 0.5:
                stream.extend((pa, pb))
            else:
                stream.extend((pb, pa))
            pair_flags_stream.append({"pair_type": ptype, "is_flip": bool(is_flip)})

    return stream, pair_flags_stream


def build_erased_grammar_stream(
    source_rows: Sequence[Mapping[str, Any]],
    *,
    n_steps: int,
    per_prim: int = 2,
    seed: int = 12001,
) -> tuple[list[Mapping[str, Any]], list[str]]:
    """Build gold-independent erased prompt stream (6/step = 2/prim) with balanced trie branch targets."""
    rng = random.Random(int(seed) + 888)
    by_prim: dict[str, list[Mapping[str, Any]]] = {"P1": [], "P2": [], "P3": []}
    for r in source_rows:
        pr = str(r["primitive"]).upper()
        if pr in by_prim:
            by_prim[pr].append(r)
    for pr in ("P1", "P2", "P3"):
        if not by_prim[pr]:
            by_prim[pr] = list(source_rows)
        rng.shuffle(by_prim[pr])

    cursors = {"P1": 0, "P2": 0, "P3": 0}
    cycles: dict[str, list[tuple[str, str]]] = {}

    def _next_branch(pr: str) -> tuple[str, str]:
        buf = cycles.get(pr)
        if not buf:
            buf = list(VALID_PAIRS_BY_PRIM[pr])
            rng.shuffle(buf)
            cycles[pr] = buf
        return buf.pop()

    erased_rows: list[Mapping[str, Any]] = []
    erased_targets: list[str] = []
    for _step in range(int(n_steps)):
        step_pairs: list[tuple[Mapping[str, Any], str]] = []
        for pr in ("P1", "P2", "P3"):
            pool = by_prim[pr]
            for _j in range(int(per_prim)):
                row = pool[cursors[pr] % len(pool)]
                cursors[pr] += 1
                s1_v, ans_v = _next_branch(pr)
                step_pairs.append((row, f"S1:{s1_v} ANS:{ans_v}"))
        rng.shuffle(step_pairs)
        for row, tgt in step_pairs:
            erased_rows.append(row)
            erased_targets.append(tgt)
    return erased_rows, erased_targets


def _resolve_alternating_schedule(
    joint_steps: int,
    adapter_steps: int,
    alternating_schedule: Sequence[tuple[str, int]] | None,
) -> list[tuple[str, int]]:
    if alternating_schedule is not None:
        sched = [(str(k).upper(), int(n)) for k, n in alternating_schedule if int(n) > 0]
        assert len(sched) > 0 and sched[-1][0] == "E", "Alternating schedule must end on an 'E' block"
        return sched
    e_tot = int(joint_steps)
    a_tot = int(adapter_steps)
    if a_tot <= 0:
        return [("E", e_tot)]
    if e_tot == 768 and a_tot == 96:
        return [("E", 96), ("A", 20)] * 4 + [("E", 304), ("A", 16), ("E", 80)]
    if e_tot == 768 and a_tot in (128, 192):
        a_blk = a_tot // 4
        return [
            ("E", 96),
            ("A", a_blk),
            ("E", 168),
            ("A", a_blk),
            ("E", 168),
            ("A", a_blk),
            ("E", 168),
            ("A", a_blk),
            ("E", 168),
        ]
    if e_tot >= 2:
        e0 = max(1, e_tot // 2)
        e1 = max(1, e_tot - e0)
        return [("E", e0), ("A", a_tot), ("E", e1)]
    return [("A", a_tot), ("E", max(1, e_tot))]


def train_arm(
    backbone: torch.nn.Module,
    tokenizer: Any,
    arm: str,
    train_rows: Sequence[Mapping[str, Any]],
    train_interventions: Sequence[Mapping[str, Any]] | None,
    train_stats: Mapping[str, Any],
    fmt_state: Mapping[str, torch.Tensor],
    rf_state: Mapping[str, torch.Tensor],
    rf_gate_state: torch.Tensor | None = None,
    seed: int = 20261203,
    *,
    device: torch.device | str | None = None,
    dtype: torch.dtype | None = None,
    active_layers: Sequence[int] = b13.ACTIVE_LAYERS,
    rf_layers: Sequence[int] | None = None,
    unit_mode: str = "sqrt_E",
    encoding_mode: str = "phi_const_norm",
    rf_write_scope: str = "rf_slots",
    num_knots: int | None = None,
    scale_c: float = 1.0,
    beta_init: float = 2.0,
    learn_beta: bool = False,
    joint_steps: int = 640,
    batch_size: int = 16,
    lr_WE: float = 1e-3,
    lr_min_WE: float = 1e-4,
    lr_beta: float | None = 0.0,
    warmup_steps: int = 32,
    ce_lambda: float = 0.50,
    margin_lambda: float = 0.75,
    legal_prefix_lambda: float = 0.50,
    equal_prim_weight: bool = True,
    intervention_frac: float = 0.75,
    clip_norm: float = 1.0,
    diag_every: int = 16,
    use_grad_ckpt: bool = True,
    micro_batch_size: int | None = None,
    save_path: str | Path | None = None,
    out_dir: str | Path | None = None,
    oracle_query_fn: Callable[[str, str | None], tuple[np.ndarray, np.ndarray]] | None = None,
    p_star_by_id: Mapping[str, Any] | None = None,
    crossed_thresh_pairs: Sequence[tuple[Mapping[str, Any], Mapping[str, Any]]] | None = None,
    p2_dir_pairs: Sequence[tuple[Mapping[str, Any], Mapping[str, Any]]] | None = None,
    p2_dir_quartets: Sequence[tuple[Mapping[str, Any], Mapping[str, Any], Mapping[str, Any], Mapping[str, Any]]] | None = None,
    format_layers: Sequence[int] | None = None,
    format_rank: int | Sequence[int] | None = None,
    reader_layer_idx: int | None = None,
    reader_rank: int = 8,
    lr_reader: float | None = None,
    clip_norm_reader: float = 0.5,
    rf_gate_threshold: float = 0.0,
    alternating: bool = False,
    adapter_steps: int = 0,
    lr_adapter: float = 2e-4,
    lr_min_adapter: float = 2e-5,
    alternating_schedule: Sequence[tuple[str, int]] | None = None,
    diverse_format_rows: Sequence[Mapping[str, Any]] | None = None,
    erased_per_prim: int = 4,
    save_block_ckpts: bool | None = None,
) -> dict[str, Any]:
    """Train one Stage 13 arm (Phase 1: Arm O / A) with paired-contrastive Stiefel optimization."""
    if arm not in b13.VALID_ARMS:
        raise ValueError(f"Unknown arm {arm!r}; expected {b13.VALID_ARMS}")
    del intervention_frac  # preserved for API compatibility; paired stream controls exact composition

    t0 = time.perf_counter()
    first_p = next(backbone.parameters())
    dev = torch.device(device) if device is not None else first_p.device
    dt = dtype if dtype is not None else first_p.dtype

    bridge = b13.Stage13Bridge(
        backbone=backbone,
        tokenizer=tokenizer,
        train_stats=train_stats,
        arm=arm,
        device=dev,
        dtype=dt,
        use_grad_ckpt=use_grad_ckpt,
        seed=int(seed),
        active_layers=tuple(active_layers),
        rf_layers=tuple(rf_layers) if rf_layers is not None else None,
        format_layers=tuple(format_layers) if format_layers is not None else None,
        format_rank=format_rank,
        reader_layer_idx=reader_layer_idx,
        reader_rank=reader_rank,
        unit_mode=unit_mode,
        encoding_mode=encoding_mode,
        rf_write_scope=rf_write_scope,
        num_knots=num_knots,
        scale_c=scale_c,
        beta_init=beta_init,
        learn_beta=learn_beta,
    )

    bridge.format_adapter.load_state_dict({k: v.to(device=dev) for k, v in fmt_state.items()})
    bridge.format_adapter.eval()
    for p in bridge.format_adapter.parameters():
        p.requires_grad_(False)

    bridge.R_F.load_state_dict({k: v.to(device=dev) for k, v in rf_state.items()})
    for p in bridge.R_F.parameters():
        p.requires_grad_(False)

    if rf_gate_state is not None:
        with torch.no_grad():
            bridge.w_rf_gate.copy_(rf_gate_state.to(device=dev, dtype=torch.float32))
    with torch.no_grad():
        bridge.rf_gate_threshold.fill_(float(rf_gate_threshold))
    bridge.w_rf_gate.requires_grad_(False)

    bridge.reinit_joint_params(seed=int(seed))
    for p in bridge.R_E.parameters():
        p.requires_grad_(True)
    reader_params: list[torch.nn.Parameter] = (
        list(bridge.carrier_reader.parameters()) if bridge.carrier_reader is not None else []
    )
    for p in reader_params:
        p.requires_grad_(True)
    if bridge.P is not None:
        bridge.P.requires_grad_(True)

    re_mat_params: list[torch.nn.Parameter] = []
    re_beta_params: list[torch.nn.Parameter] = []
    for pname, p in bridge.R_E.named_parameters():
        if pname.endswith("scale_E_log"):
            re_beta_params.append(p)
        else:
            re_mat_params.append(p)

    eff_lr_beta = float(lr_beta) if lr_beta is not None else (0.0 if not learn_beta else max(float(lr_WE), 5e-3))
    eff_lr_beta_min = eff_lr_beta * 0.1
    eff_lr_reader = float(lr_reader) if lr_reader is not None else 0.2 * float(lr_WE)
    eff_lr_reader_min = 0.1 * eff_lr_reader
    param_groups: list[dict[str, Any]] = [
        {"params": re_mat_params, "lr": float(lr_WE), "weight_decay": 0.0, "group_kind": "re_mat"},
    ]
    if re_beta_params:
        param_groups.append(
            {"params": re_beta_params, "lr": eff_lr_beta, "weight_decay": 0.0, "group_kind": "re_beta"}
        )
    if reader_params:
        param_groups.append(
            {"params": reader_params, "lr": eff_lr_reader, "weight_decay": 0.0, "group_kind": "carrier_reader"}
        )
    if bridge.P is not None:
        param_groups.append(
            {"params": [bridge.P], "lr": float(lr_WE) / 3.0, "weight_decay": 0.0, "group_kind": "P"}
        )

    opt = torch.optim.AdamW(param_groups, betas=(0.9, 0.999), weight_decay=0.0)
    wl = bridge.verify_whitelist(stage="joint", optimizer=opt)

    use_alt = bool(alternating) or int(adapter_steps) > 0 or (alternating_schedule is not None)
    schedule = (
        _resolve_alternating_schedule(joint_steps, adapter_steps, alternating_schedule)
        if use_alt
        else [("E", int(joint_steps))]
    )
    total_E_steps = sum(n for kind, n in schedule if kind == "E")
    total_A_steps = sum(n for kind, n in schedule if kind == "A")
    total_normal_steps = total_E_steps + total_A_steps

    opt_A: torch.optim.Optimizer | None = None
    if total_A_steps > 0:
        opt_A = torch.optim.AdamW(
            list(bridge.format_adapter.parameters()),
            lr=float(lr_adapter),
            betas=(0.9, 0.999),
            weight_decay=0.0,
        )

    joint_stream, pair_flags_stream = _build_paired_joint_stream(
        train_rows,
        train_interventions,
        joint_steps=total_normal_steps,
        batch_size=int(batch_size),
        seed=int(seed),
        crossed_thresh_pairs=crossed_thresh_pairs,
        p2_dir_pairs=p2_dir_pairs,
        p2_dir_quartets=p2_dir_quartets,
        diverse_format_rows=diverse_format_rows,
    )
    batch_example_ids = [str(r["example_id"]) for r in joint_stream]

    cache_bs = max(16, int(batch_size))
    joint_cached = _build_cached_sequences_v13(bridge, joint_stream, batch_size=cache_bs)

    # Fixed training-derived diagnostic panel (strictly train_rows derivatives)
    diag_panel_cached: list[dict[str, Any]] = []
    diag_panel_raw: list[Mapping[str, Any]] = []
    diag_panel_tags: list[str] = []
    if total_E_steps >= 16 and total_A_steps >= 16:
        if crossed_thresh_pairs:
            for r_a, r_b in crossed_thresh_pairs[-4:]:
                diag_panel_raw.extend([r_a, r_b])
                diag_panel_tags.extend(["thresh", "thresh"])
        if p2_dir_quartets:
            opp_q = [q for q in p2_dir_quartets if bool(q[0].get("opp_window_answer", False))][-2:]
            aln_q = [q for q in p2_dir_quartets if not bool(q[0].get("opp_window_answer", False))][-2:]
            for q in opp_q:
                diag_panel_raw.extend(q)
                diag_panel_tags.extend(["p2_opp_T"] * 4)
            for q in aln_q:
                diag_panel_raw.extend(q)
                diag_panel_tags.extend(["p2_opp_F"] * 4)
        elif p2_dir_pairs:
            opp_p = [p for p in p2_dir_pairs if bool(p[0].get("opp_window_answer", False))][-4:]
            aln_p = [p for p in p2_dir_pairs if not bool(p[0].get("opp_window_answer", False))][-4:]
            for r_a, r_b in opp_p:
                diag_panel_raw.extend([r_a, r_b])
                diag_panel_tags.extend(["p2_opp_T", "p2_opp_T"])
            for r_a, r_b in aln_p:
                diag_panel_raw.extend([r_a, r_b])
                diag_panel_tags.extend(["p2_opp_F", "p2_opp_F"])
        if diag_panel_raw:
            diag_panel_cached = _build_cached_sequences_v13(bridge, diag_panel_raw, batch_size=cache_bs)

    erased_cached: list[dict[str, Any]] = []
    erased_step_bs = 3 * int(erased_per_prim)
    if total_A_steps > 0:
        er_pool: list[Mapping[str, Any]] = list(train_rows)
        if diverse_format_rows:
            er_pool.extend(diverse_format_rows)
        if train_interventions:
            er_pool.extend(train_interventions)
        er_rows, er_targets = build_erased_grammar_stream(
            er_pool,
            n_steps=total_A_steps,
            per_prim=int(erased_per_prim),
            seed=int(seed) + 888,
        )
        erased_cached = _build_cached_sequences_v13(
            bridge, er_rows, override_targets=er_targets, batch_size=cache_bs
        )

    re_params_all = list(bridge.R_E.parameters())
    trainable_params = re_params_all + reader_params + ([bridge.P] if bridge.P is not None else [])
    fmt_params = list(bridge.format_adapter.parameters())
    diagnostics: list[dict[str, Any]] = []
    panel_diagnostics: list[dict[str, Any]] = []
    step_history: list[dict[str, Any]] = []
    n_pairs_per_batch = int(batch_size) // 2

    q_init: dict[str, torch.Tensor] = {
        k: mod.M_E.detach().clone() for k, mod in bridge.R_E.items()
    }
    q_prev: dict[str, torch.Tensor] = {
        k: mod.M_E.detach().clone() for k, mod in bridge.R_E.items()
    }

    @torch.no_grad()
    def _eval_diag_panel(tag: str, cur_e_step: int, cur_a_step: int) -> None:
        if not diag_panel_cached:
            return
        m_by_tag: dict[str, list[float]] = defaultdict(list)
        acc_by_tag: dict[str, list[float]] = defaultdict(list)
        mbs_p = max(4, min(16, int(micro_batch_size or 8)))
        for p0 in range(0, len(diag_panel_cached), mbs_p):
            sub_p = diag_panel_cached[p0 : p0 + mbs_p]
            sub_r = diag_panel_raw[p0 : p0 + mbs_p]
            sub_t = diag_panel_tags[p0 : p0 + mbs_p]
            bsz_p = len(sub_p)
            ml_p = max(len(x["input_ids"]) for x in sub_p)
            hp_p = torch.zeros((bsz_p, ml_p, bridge.hidden_size), device=bridge.device, dtype=bridge.dtype)
            am_p = torch.zeros((bsz_p, ml_p), device=bridge.device, dtype=torch.long)
            rf_p = torch.empty((bsz_p,), device=bridge.device, dtype=torch.long)
            sl_p = torch.empty((bsz_p,), device=bridge.device, dtype=torch.long)
            pr_p = torch.empty((bsz_p,), device=bridge.device, dtype=torch.long)
            for bi, x in enumerate(sub_p):
                li = len(x["input_ids"])
                hp_p[bi, :li] = x["h_pre"].to(device=bridge.device, dtype=bridge.dtype)
                am_p[bi, :li] = 1
                rf_p[bi] = int(x["rf_start"])
                sl_p[bi] = li
                pr_p[bi] = int(x["primitive_id"])
            op_p = (
                _resolve_oracle_queries(sub_r, oracle_query_fn=oracle_query_fn, p_star_by_id=p_star_by_id)
                if arm == "O"
                else None
            )
            sess_p = b13.PhysicalSessionV13(
                packet=b13.decode_packet_batch_v13(
                    [str(x["packet_hex"]) for x in sub_p], bridge.train_stats, device=bridge.device
                ),
                rf_start=rf_p,
                left_pad=torch.zeros((bsz_p,), device=bridge.device, dtype=torch.long),
                seq_offset=0,
                seq_lengths=sl_p,
                mode="normal",
                oracle_p=op_p,
                primitive_ids=None,
                use_format_adapter=True,
                example_ids=[str(x["example_id"]) for x in sub_p],
            )
            hf_p = bridge.forward_tail_from_earliest(hp_p, am_p, sess_p, use_grad_ckpt=False, grad_ckpt_stride=1)
            for bi, x in enumerate(sub_p):
                a_s = int(x["ans_start"])
                t_l = len(x["t_ids"])
                lg = bridge.lm_head(hf_p[bi, a_s - 1 : a_s - 1 + t_l]).float()
                m_pos = int(x["margin_pos"])
                signed_m = float(x["cand_sign"]) * float((lg[m_pos, int(x["cand_pos_tok"])] - lg[m_pos, int(x["cand_neg_tok"])]).item())
                m_by_tag[sub_t[bi]].append(signed_m)
                acc_by_tag[sub_t[bi]].append(1.0 if signed_m > 0.0 else 0.0)
        q_disp = math.sqrt(
            sum(float((mod.M_E.detach() - q_init[k]).float().pow(2).sum().item()) for k, mod in bridge.R_E.items())
        )
        rec_p = {
            "checkpoint": tag,
            "e_step": int(cur_e_step),
            "a_step": int(cur_a_step),
            "q_disp_from_init": float(q_disp),
            "p13_thresh_margin_mean": float(np.mean(m_by_tag["thresh"])) if m_by_tag["thresh"] else 0.0,
            "p13_thresh_acc": float(np.mean(acc_by_tag["thresh"])) if acc_by_tag["thresh"] else 0.0,
            "p2_opp_true_margin_mean": float(np.mean(m_by_tag["p2_opp_T"])) if m_by_tag["p2_opp_T"] else 0.0,
            "p2_opp_true_acc": float(np.mean(acc_by_tag["p2_opp_T"])) if acc_by_tag["p2_opp_T"] else 0.0,
            "p2_opp_false_margin_mean": float(np.mean(m_by_tag["p2_opp_F"])) if m_by_tag["p2_opp_F"] else 0.0,
            "p2_opp_false_acc": float(np.mean(acc_by_tag["p2_opp_F"])) if acc_by_tag["p2_opp_F"] else 0.0,
        }
        panel_diagnostics.append(rec_p)
        print(
            f"  [Panel {tag}] thresh_m={rec_p['p13_thresh_margin_mean']:+.3f} ({rec_p['p13_thresh_acc']:.2f}) "
            f"p2_oppT_m={rec_p['p2_opp_true_margin_mean']:+.3f} ({rec_p['p2_opp_true_acc']:.2f}) "
            f"p2_oppF_m={rec_p['p2_opp_false_margin_mean']:+.3f} ({rec_p['p2_opp_false_acc']:.2f}) "
            f"q_disp={q_disp:.3f}",
            flush=True,
        )

    target_path = (
        Path(save_path)
        if save_path is not None
        else ((Path(out_dir) / f"bridge_{arm}.pt") if out_dir is not None else None)
    )
    do_block_ckpts = (
        (target_path is not None and total_A_steps >= 16)
        if save_block_ckpts is None
        else (bool(save_block_ckpts) and target_path is not None)
    )

    e_step = 0
    a_step = 0
    norm_step = 0
    a_block_idx = 0

    for block_idx, (block_kind, block_n) in enumerate(schedule):
        if block_kind == "E":
            for p in fmt_params:
                p.requires_grad_(False)
            bridge.format_adapter.eval()
            for p in trainable_params:
                p.requires_grad_(True)
            bridge.verify_whitelist(stage="joint", optimizer=opt)

            for _b_i in range(block_n):
                wu = min(int(warmup_steps), max(0, total_E_steps // 4))
                cur_lr = _cosine_lr(
                    e_step,
                    total_E_steps,
                    float(lr_WE),
                    float(lr_min_WE),
                    warmup_steps=wu,
                )
                cur_beta_lr = _cosine_lr(
                    e_step,
                    total_E_steps,
                    eff_lr_beta,
                    eff_lr_beta_min,
                    warmup_steps=wu,
                )
                cur_reader_lr = _cosine_lr(
                    e_step,
                    total_E_steps,
                    eff_lr_reader,
                    eff_lr_reader_min,
                    warmup_steps=wu,
                )
                for pg in opt.param_groups:
                    gk = pg.get("group_kind")
                    if gk == "re_beta":
                        pg["lr"] = cur_beta_lr
                    elif gk == "carrier_reader":
                        pg["lr"] = cur_reader_lr
                    elif gk == "P":
                        pg["lr"] = cur_lr / 3.0
                    else:
                        pg["lr"] = cur_lr

                s0 = norm_step * int(batch_size)
                s1 = (norm_step + 1) * int(batch_size)
                sub_cached = joint_cached[s0:s1]
                sub_raw = joint_stream[s0:s1]
                sub_pair_flags = (
                    pair_flags_stream[norm_step * n_pairs_per_batch : (norm_step + 1) * n_pairs_per_batch]
                    if pair_flags_stream is not None
                    else None
                )
                oracle_p_batch = (
                    _resolve_oracle_queries(sub_raw, oracle_query_fn=oracle_query_fn, p_star_by_id=p_star_by_id)
                    if arm == "O"
                    else None
                )

                opt.zero_grad()
                metrics = _run_cached_step_accum(
                    bridge,
                    sub_cached,
                    packet_hexes=[str(x["packet_hex"]) for x in sub_cached],
                    mode="normal",
                    use_format_adapter=True,
                    use_grad_ckpt=use_grad_ckpt,
                    ce_lambda=ce_lambda,
                    margin_lambda=margin_lambda if sub_pair_flags is not None else 0.0,
                    legal_prefix_lambda=legal_prefix_lambda,
                    micro_batch_size=micro_batch_size,
                    oracle_p_batch=oracle_p_batch,
                    pass_primitive_ids=False,
                    equal_prim_weight=equal_prim_weight,
                    pair_flags=sub_pair_flags,
                    add_reader_aux_loss=(bridge.carrier_reader is not None),
                    loss_scale=1.0,
                )

                grad_norm_WE = _grad_l2_norm(re_params_all)
                grad_norm_reader = _grad_l2_norm(reader_params) if reader_params else 0.0
                torch.nn.utils.clip_grad_norm_(re_params_all, float(clip_norm))
                if reader_params:
                    torch.nn.utils.clip_grad_norm_(reader_params, float(clip_norm_reader))
                if bridge.P is not None:
                    torch.nn.utils.clip_grad_norm_([bridge.P], float(clip_norm))
                opt.step()
                bridge.retract_stiefel_()

                with torch.no_grad():
                    q_delta_sq = 0.0
                    for k, mod in bridge.R_E.items():
                        q_cur = mod.M_E.detach()
                        q_delta_sq += float((q_cur - q_prev[k]).float().pow(2).sum().item())
                        q_prev[k] = q_cur.clone()
                    q_step_delta = math.sqrt(q_delta_sq)

                geom = bridge.geometry_summary()
                h_nat = float(metrics.get("h_nat_norm", 0.0))
                rel_delta_e = float(metrics["res_norm_E"] / h_nat) if h_nat > 1e-6 else 0.0
                e_step += 1
                norm_step += 1
                step_rec = {
                    "step": int(norm_step),
                    "block_idx": int(block_idx),
                    "block_kind": "E",
                    "e_step": int(e_step),
                    "a_step": int(a_step),
                    "lr": float(cur_lr),
                    "lr_reader": float(cur_reader_lr),
                    "decision_ce": metrics["decision_ce"],
                    "full_ce": metrics["full_ce"],
                    "paired_margin_loss": metrics["paired_margin_loss"],
                    "legal_prefix_loss": metrics["legal_prefix_loss"],
                    "reader_aux_loss": metrics["reader_aux_loss"],
                    "margin_means": metrics.get("margin_means", {}),
                    "loss": metrics["loss"],
                    "grad_norm_WE": grad_norm_WE,
                    "grad_norm_reader": grad_norm_reader,
                    "q_step_delta_frob": q_step_delta,
                    "res_norm_E": metrics["res_norm_E"],
                    "rel_delta_E": rel_delta_e,
                    "res_norm_F": metrics["res_norm_F"],
                    "res_norm_reader": metrics["res_norm_reader"],
                    "reader_pre_cap_p50": metrics["reader_pre_cap_p50"],
                    "reader_pre_cap_p95": metrics["reader_pre_cap_p95"],
                    "reader_pre_cap_max": metrics["reader_pre_cap_max"],
                    "reader_cap_hit_frac": metrics["reader_cap_hit_frac"],
                    "p2_s_zero_count": metrics["p2_s_zero_count"],
                    "cross_win": metrics["cross_win"],
                    "max_kappa2_G": geom["max_kappa2_G"],
                    "max_isometry_err": geom["max_isometry_err"],
                    "beta_mean": geom["beta_mean"],
                }
                step_history.append(step_rec)
                if (e_step % int(diag_every) == 0) or (e_step == total_E_steps):
                    diagnostics.append(step_rec)
                if (e_step % 64 == 0) or (e_step == total_E_steps):
                    r_msg = (
                        f" rR={metrics['res_norm_reader']:.3f}(cap={metrics['reader_cap_hit_frac']:.2f},p95={metrics['reader_pre_cap_p95']:.2f},aux={metrics['reader_aux_loss']:.3f})"
                        if reader_params
                        else ""
                    )
                    print(
                        f"  [Joint-E {e_step:3d}/{total_E_steps}] dec={metrics['decision_ce']:.4f} "
                        f"pm={metrics['paired_margin_loss']:.4f} lp={metrics['legal_prefix_loss']:.4f} "
                        f"dq={q_step_delta:.4f} relE={rel_delta_e:.4f}{r_msg}",
                        flush=True,
                    )
        else:
            assert opt_A is not None
            a_block_idx += 1
            if a_block_idx == 4:
                _eval_diag_panel("pre_A4", e_step, a_step)
            if do_block_ckpts and target_path is not None:
                for p in trainable_params + fmt_params:
                    p.requires_grad_(False)
                bridge.format_adapter.eval()
                bridge.export_checkpoint(
                    target_path.parent / "block_ckpts" / f"{target_path.stem}_pre_A{a_block_idx}.pt",
                    extra_meta={"block_kind": "pre_A", "a_block_idx": a_block_idx, "e_step": e_step, "a_step": a_step},
                )

            for p in trainable_params:
                p.requires_grad_(False)
            for p in fmt_params:
                p.requires_grad_(True)
            bridge.format_adapter.train()
            bridge.verify_whitelist(stage="fmt_calib", optimizer=opt_A)

            for _b_i in range(block_n):
                cur_lr_a = _cosine_lr(
                    a_step,
                    total_A_steps,
                    float(lr_adapter),
                    float(lr_min_adapter),
                    warmup_steps=0,
                )
                for pg in opt_A.param_groups:
                    pg["lr"] = cur_lr_a

                s0 = norm_step * int(batch_size)
                s1 = (norm_step + 1) * int(batch_size)
                sub_cached = joint_cached[s0:s1]
                sub_raw = joint_stream[s0:s1]
                sub_pair_flags = (
                    pair_flags_stream[norm_step * n_pairs_per_batch : (norm_step + 1) * n_pairs_per_batch]
                    if pair_flags_stream is not None
                    else None
                )
                oracle_p_batch = (
                    _resolve_oracle_queries(sub_raw, oracle_query_fn=oracle_query_fn, p_star_by_id=p_star_by_id)
                    if arm == "O"
                    else None
                )

                es0 = a_step * erased_step_bs
                es1 = (a_step + 1) * erased_step_bs
                sub_er = erased_cached[es0:es1]

                opt_A.zero_grad()
                m_norm = _run_cached_step_accum(
                    bridge,
                    sub_cached,
                    packet_hexes=[str(x["packet_hex"]) for x in sub_cached],
                    mode="normal",
                    use_format_adapter=True,
                    use_grad_ckpt=use_grad_ckpt,
                    ce_lambda=ce_lambda,
                    margin_lambda=margin_lambda if sub_pair_flags is not None else 0.0,
                    legal_prefix_lambda=legal_prefix_lambda,
                    micro_batch_size=micro_batch_size,
                    oracle_p_batch=oracle_p_batch,
                    pass_primitive_ids=False,
                    equal_prim_weight=equal_prim_weight,
                    pair_flags=sub_pair_flags,
                    loss_scale=0.85,
                )
                m_er = _run_cached_step_accum(
                    bridge,
                    sub_er,
                    packet_hexes=[b13.ERASED_PACKET_HEX] * len(sub_er),
                    mode="erased",
                    use_format_adapter=True,
                    use_grad_ckpt=use_grad_ckpt,
                    ce_lambda=0.0,
                    margin_lambda=0.0,
                    legal_prefix_lambda=0.0,
                    micro_batch_size=micro_batch_size,
                    oracle_p_batch=None,
                    pass_primitive_ids=False,
                    equal_prim_weight=True,
                    erased_trie_grammar=True,
                    loss_scale=0.15,
                )
                grad_norm_fmt = _grad_l2_norm(fmt_params)
                torch.nn.utils.clip_grad_norm_(fmt_params, float(clip_norm))
                opt_A.step()

                a_step += 1
                norm_step += 1
                step_rec = {
                    "step": int(norm_step),
                    "block_idx": int(block_idx),
                    "block_kind": "A",
                    "e_step": int(e_step),
                    "a_step": int(a_step),
                    "lr": float(cur_lr_a),
                    "decision_ce": m_norm["decision_ce"],
                    "full_ce": m_norm["full_ce"],
                    "paired_margin_loss": m_norm["paired_margin_loss"],
                    "legal_prefix_loss": m_norm["legal_prefix_loss"],
                    "erased_trie_loss": m_er["erased_trie_loss"],
                    "margin_means": m_norm.get("margin_means", {}),
                    "loss": float(m_norm["loss"] + m_er["loss"]),
                    "grad_norm_fmt": grad_norm_fmt,
                }
                step_history.append(step_rec)
                if (a_step % int(diag_every) == 0) or (a_step == total_A_steps) or (_b_i == block_n - 1):
                    diagnostics.append(step_rec)
                if (_b_i == block_n - 1) or (a_step % 32 == 0):
                    print(
                        f"  [Adapt-A {a_step:3d}/{total_A_steps}] dec={m_norm['decision_ce']:.4f} "
                        f"pm={m_norm['paired_margin_loss']:.4f} er={m_er['erased_trie_loss']:.4f} "
                        f"gfmt={grad_norm_fmt:.3f}",
                        flush=True,
                    )

            if a_block_idx == 4:
                _eval_diag_panel("post_A4", e_step, a_step)

            if do_block_ckpts and target_path is not None:
                for p in trainable_params + fmt_params:
                    p.requires_grad_(False)
                bridge.format_adapter.eval()
                bridge.export_checkpoint(
                    target_path.parent / "block_ckpts" / f"{target_path.stem}_post_A{a_block_idx}.pt",
                    extra_meta={"block_kind": "post_A", "a_block_idx": a_block_idx, "e_step": e_step, "a_step": a_step},
                )

    for p in trainable_params + fmt_params:
        p.requires_grad_(False)
    bridge.format_adapter.eval()
    bridge.verify_whitelist(stage="frozen")
    _eval_diag_panel("final", e_step, a_step)

    ckpt_path: Path | None = None
    if target_path is not None:
        ckpt_path = bridge.export_checkpoint(
            target_path,
            extra_meta={
                "seed": int(seed),
                "joint_steps": int(total_E_steps),
                "adapter_steps": int(total_A_steps),
                "alternating": bool(use_alt),
                "schedule": [[k, int(n)] for k, n in schedule],
                "batch_size": int(batch_size),
                "active_layers": [int(x) for x in active_layers],
                "rf_layers": [int(x) for x in bridge.rf_layers],
                "format_layers": [int(x) for x in bridge.format_layers],
                "format_ranks": [int(x) for x in bridge.format_ranks],
                "reader_layer_idx": int(bridge.reader_layer_idx) if bridge.reader_layer_idx is not None else None,
                "reader_rank": int(bridge.reader_rank),
                "lr_reader": float(eff_lr_reader),
                "unit_mode": unit_mode,
                "encoding_mode": encoding_mode,
                "lr_WE": float(lr_WE),
                "lr_adapter": float(lr_adapter),
                "lr_beta": float(eff_lr_beta),
                "beta_init": float(beta_init),
                "learn_beta": bool(learn_beta),
            },
        )

    return {
        "arm": arm,
        "seed": int(seed),
        "whitelist": wl,
        "geometry": bridge.geometry_summary(),
        "diagnostics": diagnostics,
        "panel_diagnostics": panel_diagnostics,
        "step_history": step_history,
        "losses": [r["loss"] for r in step_history],
        "batch_example_ids": batch_example_ids,
        "uniform_fallback_count": int(bridge.uniform_fallback_count),
        "checkpoint_path": ckpt_path.name if ckpt_path is not None else None,
        "bridge": bridge,
        "wall_s": round(time.perf_counter() - t0, 3),
    }


def calibrate_format_adapter(
    bridge: b13.Stage13Bridge,
    train_rows: Sequence[Mapping[str, Any]],
    train_interventions: Sequence[Mapping[str, Any]] | None = None,
    diverse_format_rows: Sequence[Mapping[str, Any]] | None = None,
    seed: int = 20261203,
    *,
    calib_steps: int = 16,
    batch_size: int = 16,
    lr: float = 5e-5,
    lr_min: float = 1e-5,
    clip_norm: float = 1.0,
    ce_lambda: float = 0.50,
    margin_lambda: float = 1.0,
    legal_prefix_lambda: float = 1.0,
    use_grad_ckpt: bool = True,
    micro_batch_size: int | None = None,
    save_path: str | Path | None = None,
    oracle_query_fn: Callable[[str, str | None], tuple[np.ndarray, np.ndarray]] | None = None,
    p_star_by_id: Mapping[str, Any] | None = None,
    crossed_thresh_pairs: Sequence[tuple[Mapping[str, Any], Mapping[str, Any]]] | None = None,
    p2_dir_pairs: Sequence[tuple[Mapping[str, Any], Mapping[str, Any]]] | None = None,
    p2_dir_quartets: Sequence[tuple[Mapping[str, Any], Mapping[str, Any], Mapping[str, Any], Mapping[str, Any]]] | None = None,
    erased_per_prim: int = 3,
    erased_trie_grammar: bool = True,
) -> dict[str, Any]:
    """Post-joint Stage 3 calibration of FormatAdapter across normal + gold-independent erased grammar."""
    t0 = time.perf_counter()
    if int(calib_steps) <= 0:
        return {
            "calib_steps": 0,
            "batch_size": int(batch_size),
            "calib_losses": [],
            "calib_lp_normal": [],
            "calib_lp_erased": [],
            "wall_s": 0.0,
        }
    for p in list(bridge.R_E.parameters()) + list(bridge.R_F.parameters()) + [bridge.w_rf_gate]:
        p.requires_grad_(False)
    if bridge.carrier_reader is not None:
        for p in bridge.carrier_reader.parameters():
            p.requires_grad_(False)
    if bridge.P is not None:
        bridge.P.requires_grad_(False)
    if bridge.query_head is not None:
        for p in bridge.query_head.parameters():
            p.requires_grad_(False)
    for p in bridge.format_adapter.parameters():
        p.requires_grad_(True)
    bridge.format_adapter.train()

    fmt_params = list(bridge.format_adapter.parameters())
    opt_cal = torch.optim.AdamW(fmt_params, lr=float(lr), betas=(0.9, 0.999), weight_decay=0.0)
    bridge.verify_whitelist(stage="fmt_calib", optimizer=opt_cal)

    half_bs = max(2, int(batch_size))
    if half_bs % 2 == 1:
        half_bs = max(2, half_bs - 1)
    erased_bs = max(2, int(batch_size) // 2)

    normal_stream, normal_pair_flags = _build_paired_joint_stream(
        train_rows,
        train_interventions,
        joint_steps=int(calib_steps),
        batch_size=half_bs,
        seed=int(seed) + 777,
        crossed_thresh_pairs=crossed_thresh_pairs,
        p2_dir_pairs=p2_dir_pairs,
        p2_dir_quartets=p2_dir_quartets,
        diverse_format_rows=diverse_format_rows,
    )

    erased_pool: list[Mapping[str, Any]] = list(train_rows)
    if diverse_format_rows:
        erased_pool.extend(diverse_format_rows)
    if train_interventions:
        erased_pool.extend(train_interventions)
    cache_bs = max(16, int(batch_size))
    normal_cached = _build_cached_sequences_v13(bridge, normal_stream, batch_size=cache_bs)
    if erased_trie_grammar:
        er_per_prim = max(1, int(erased_per_prim))
        erased_bs_eff = 3 * er_per_prim
        erased_stream, erased_targets = build_erased_grammar_stream(
            erased_pool,
            n_steps=int(calib_steps),
            per_prim=er_per_prim,
            seed=int(seed) + 888,
        )
        erased_cached = _build_cached_sequences_v13(
            bridge, erased_stream, override_targets=erased_targets, batch_size=cache_bs
        )
    else:
        rng = random.Random(int(seed) + 888)
        er_by_prim: dict[str, list[Mapping[str, Any]]] = defaultdict(list)
        for r in erased_pool:
            er_by_prim[str(r["primitive"]).upper()].append(r)
        for lst in er_by_prim.values():
            rng.shuffle(lst)
        er_cursors = {"P1": 0, "P2": 0, "P3": 0}
        erased_stream = []
        p_cycle = ("P1", "P2", "P3")
        for step in range(int(calib_steps)):
            for k in range(erased_bs):
                pr = p_cycle[(step * erased_bs + k) % 3]
                pool = er_by_prim[pr] or erased_pool
                erased_stream.append(pool[er_cursors[pr] % len(pool)])
                er_cursors[pr] += 1
        erased_bs_eff = erased_bs
        erased_cached = _build_cached_sequences_v13(bridge, erased_stream, batch_size=cache_bs)

    n_pairs_half = half_bs // 2
    cal_losses: list[float] = []
    cal_lp_normal: list[float] = []
    cal_lp_erased: list[float] = []

    for step in range(int(calib_steps)):
        cur_lr = _cosine_lr(step, int(calib_steps), float(lr), float(lr_min), warmup_steps=0)
        for pg in opt_cal.param_groups:
            pg["lr"] = cur_lr

        ns0, ns1 = step * half_bs, (step + 1) * half_bs
        es0, es1 = step * erased_bs_eff, (step + 1) * erased_bs_eff
        sub_n = normal_cached[ns0:ns1]
        sub_n_raw = normal_stream[ns0:ns1]
        sub_e = erased_cached[es0:es1]
        sub_pf = (
            normal_pair_flags[step * n_pairs_half : (step + 1) * n_pairs_half]
            if normal_pair_flags is not None
            else None
        )

        oracle_n = (
            _resolve_oracle_queries(sub_n_raw, oracle_query_fn=oracle_query_fn, p_star_by_id=p_star_by_id)
            if bridge.arm == "O"
            else None
        )

        opt_cal.zero_grad()
        m_norm = _run_cached_step_accum(
            bridge,
            sub_n,
            packet_hexes=[str(x["packet_hex"]) for x in sub_n],
            mode="normal",
            use_format_adapter=True,
            use_grad_ckpt=use_grad_ckpt,
            ce_lambda=ce_lambda,
            margin_lambda=margin_lambda if sub_pf is not None else 0.0,
            legal_prefix_lambda=legal_prefix_lambda,
            micro_batch_size=micro_batch_size,
            oracle_p_batch=oracle_n,
            pass_primitive_ids=False,
            equal_prim_weight=True,
            pair_flags=sub_pf,
            loss_scale=0.85 if erased_trie_grammar else 0.65,
        )
        m_er = _run_cached_step_accum(
            bridge,
            sub_e,
            packet_hexes=([b13.ERASED_PACKET_HEX] * len(sub_e)) if erased_trie_grammar else [str(x["packet_hex"]) for x in sub_e],
            mode="erased",
            use_format_adapter=True,
            use_grad_ckpt=use_grad_ckpt,
            ce_lambda=0.0,
            margin_lambda=0.0,
            legal_prefix_lambda=0.0 if erased_trie_grammar else legal_prefix_lambda,
            micro_batch_size=micro_batch_size,
            oracle_p_batch=None,
            pass_primitive_ids=False,
            equal_prim_weight=True,
            erased_structural_only=not erased_trie_grammar,
            erased_trie_grammar=erased_trie_grammar,
            loss_scale=0.15 if erased_trie_grammar else 0.35,
        )
        torch.nn.utils.clip_grad_norm_(fmt_params, float(clip_norm))
        opt_cal.step()
        cal_losses.append(float(m_norm["loss"] + m_er["loss"]))
        cal_lp_normal.append(float(m_norm["legal_prefix_loss"]))
        cal_lp_erased.append(float(m_er["erased_trie_loss"] if erased_trie_grammar else m_er["legal_prefix_loss"]))

    bridge.format_adapter.eval()
    for p in fmt_params:
        p.requires_grad_(False)
    bridge.verify_whitelist(stage="frozen")

    if save_path is not None:
        bridge.export_checkpoint(
            Path(save_path),
            extra_meta={
                "seed": int(seed),
                "calibrated": True,
                "calib_steps": int(calib_steps),
                "active_layers": [int(x) for x in bridge.active_layers],
                "rf_layers": [int(x) for x in bridge.rf_layers],
                "unit_mode": bridge.unit_mode,
                "encoding_mode": bridge.encoding_mode,
                "beta_init": float(bridge.beta_init),
                "learn_beta": bool(bridge.learn_beta),
            },
        )

    return {
        "calib_steps": int(calib_steps),
        "batch_size": int(batch_size),
        "calib_losses": cal_losses,
        "calib_lp_normal": cal_lp_normal,
        "calib_lp_erased": cal_lp_erased,
        "wall_s": round(time.perf_counter() - t0, 3),
    }


__all__ = [
    "VALID_PAIRS_BY_PRIM",
    "_build_cached_sequences_v13",
    "_build_joint_batch_stream",
    "_build_paired_joint_stream",
    "_build_stage1_warmup_stream",
    "_erased_trie_grammar_loss_for_row",
    "_locate_decision_tokens",
    "_resolve_oracle_queries",
    "_run_cached_step_accum",
    "build_erased_grammar_stream",
    "calibrate_format_adapter",
    "train_arm",
    "train_shared_warmups",
]
