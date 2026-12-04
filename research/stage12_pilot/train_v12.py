"""EM-FloatFormer Stage 12 Pilot — Staged Anti-Crosstalk Training Engine (Feature F5).

Implements the exact Stage 12 staged training protocol:
  1. ``train_shared_warmups(...)``:
     - Stage 1 (16 steps, bs=16, lr=3e-3): FormatAdapterRank2 warmup under erased
       packets (``"00"*34``), stratified P1/P2/P3 with balanced legal template
       targets independent of record truth -> freeze ``fmt_state``.
     - Stage 2 (16 steps, bs=16, lr=3e-3): Zero-init ``R_F``, freeze ``fmt_state``,
       zero/disable ``R_E`` (``mode="erased_keep_flags"``), train ONLY ``R_F`` on
       strictly ``SAFE/OLD``-balanced P3 train rows -> freeze ``rf_state`` and
       copy identically to all 4 arms.
  2. ``train_arm(...)``:
     - Loads frozen ``fmt_state`` & ``rf_state``, deterministically initializes
       ``R_E ~ N(0, 1e-3)`` and (for ``B0/B+``) ``P ~ N(0, 1/sqrt(D))`` from
       ``seed``, and verifies ``verify_whitelist(stage="joint", optimizer=opt)``.
     - Runs 128 joint steps (bs=16, 2,048 presentations = 50% original train +
       50% paired interventions from train sources) with identical seed and
       row order across all 4 arms.
     - Loss: decision-token CE (``P1/P2``: first token determining ``S1`` answer;
       ``P3``: ``0.5 * (CE(S1_val) + CE(ANS_val))`` located via prefix-slicing)
       + ``0.1 *`` full-string CE.
     - Optimizer: AdamW (``betas=(0.9, 0.999)``, ``weight_decay=0.0``,
       ``clip=1.0``, ``lr_RE=3e-3``, ``lr_P=1e-3``).
     - Arm ``B+`` ONLY, during first 32 joint steps (``step < 32``) ONLY: adds
       ``0.5 * H(p^*, (1 - 1e-5) * p_hat + 1e-5 / 8)`` averaged over ``k=1,2``
       using training prompt ``p^*`` only.
     - Logs per-16-step diagnostics and exports final bridge checkpoint.
"""
from __future__ import annotations

import copy
import math
import random
import time
from collections import defaultdict
from pathlib import Path
from typing import Any, Callable, Mapping, Sequence

import numpy as np
import torch
import torch.nn.functional as F

try:
    from . import bridge_v12 as b12
except ImportError:
    import bridge_v12 as b12  # noqa: E402

VALID_PAIRS_BY_PRIM: dict[str, tuple[tuple[str, str], ...]] = {
    "P1": (("HI", "YES"), ("LO", "NO")),
    "P2": (("A", "A"), ("B", "B")),
    "P3": (("SAFE", "YES"), ("SAFE", "NO"), ("OLD", "YES"), ("OLD", "NO")),
}


# ---------------------------------------------------------------------------
# Target Parsing & Prefix-Sliced Decision-Token Localization
# ---------------------------------------------------------------------------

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
    """Locate exact decision token indices inside target_ids, robust to asymmetric BPE merges."""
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
            "idx_ans": int(ans_bound_end) if primitive == "P3" else None,
            "s1_val": s1_val,
            "ans_val": ans_val,
        }

    if primitive not in ("P1", "P2", "P3"):
        raise ValueError(f"Unknown primitive {primitive!r}")

    t_ids = _encode_ids(tokenizer, t_txt)
    assert len(t_ids) > 0, f"Empty tokenization for target {t_txt!r}"

    # Tier 1: Faithful decode()-based boundary crossing (handles arbitrary BPE merges)
    s1_prefix_str = t_txt[:s1_bound_end]
    ans_prefix_str = t_txt[:ans_bound_end]
    full_dec = _safe_decode_target(tokenizer, t_ids)
    req_prefix = ans_prefix_str if primitive == "P3" else s1_prefix_str
    if full_dec is not None and full_dec.startswith(req_prefix):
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
            if (
                primitive == "P3"
                and idx_ans is None
                and len(pref_dec) > ans_bound_end
                and pref_dec.startswith(ans_prefix_str)
            ):
                idx_ans = i
            if idx_s1 is not None and (primitive != "P3" or idx_ans is not None):
                break
        if dec_ok and idx_s1 is not None and (primitive != "P3" or (idx_ans is not None and idx_s1 < idx_ans)):
            return {
                "t_ids": t_ids,
                "idx_s1": int(idx_s1),
                "idx_ans": int(idx_ans) if idx_ans is not None else None,
                "s1_val": s1_val,
                "ans_val": ans_val,
            }

    # Tier 2: Encode-only fallback (when tokenizer lacks decode() or decode() is non-faithful)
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
        s1_probes = [
            v for v in ("HI", "LO", "A", "B", "SAFE", "OLD")
            if not s1_val or v[0].upper() != s1_val[0].upper()
        ]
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

    idx_ans = None
    if primitive == "P3":
        pref_ans = _try_encode_target(tokenizer, ans_prefix_str)
        if pref_ans is not None and idx_s1 < len(pref_ans) < len(t_ids) and t_ids[: len(pref_ans)] == pref_ans:
            idx_ans = len(pref_ans)
        else:
            ans_raw_val = t_txt[ans_bound_end : ans_bound_end + len(ans_val)]
            ans_rest_str = t_txt[ans_bound_end + len(ans_val) :]
            ans_probes = [
                v for v in ("YES", "NO", "A", "B", "SAFE", "OLD")
                if not ans_val or v[0].upper() != ans_val[0].upper()
            ]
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

            assert idx_ans is not None and idx_s1 < idx_ans < len(t_ids), (
                f"Could not locate ANS decision token in {t_txt!r}: "
                f"idx_s1={idx_s1}, idx_ans={idx_ans}, t_ids={t_ids}"
            )

    return {
        "t_ids": t_ids,
        "idx_s1": int(idx_s1),
        "idx_ans": int(idx_ans) if idx_ans is not None else None,
        "s1_val": s1_val,
        "ans_val": ans_val,
    }


# ---------------------------------------------------------------------------
# Pre-Layer-14 Activation Cache Builder & Step Runner
# ---------------------------------------------------------------------------

def _build_cached_sequences_v12(
    bridge: b12.Stage12Bridge,
    rows: Sequence[Mapping[str, Any]],
    *,
    override_targets: Sequence[str] | None = None,
    batch_size: int = 32,
) -> list[dict[str, Any]]:
    """Build post-prompt RF sequences and cache frozen Layer 0..13 inputs once."""
    tok = bridge.tokenizer
    carrier = list(bridge.carrier_token_ids)
    assert len(carrier) == b12.NUM_RF_SLOTS
    items: list[dict[str, Any]] = []

    for i, r in enumerate(rows):
        prim = str(r["primitive"])
        p_raw = str(r["prompt"])
        p_txt = p_raw if p_raw.startswith("<|im_start|>user\n") else b12.format_physical_prompt(p_raw)
        t_raw = override_targets[i] if override_targets is not None else str(r["target"])
        dec_info = _locate_decision_tokens(tok, t_raw, prim)

        if tok is not None:
            p_ids = _encode_ids(tok, p_txt)
        else:
            p_ids = [20 + (ord(c) % 60) for c in p_txt]
        t_ids = dec_info["t_ids"]
        full_ids = p_ids + carrier + t_ids
        assert len(full_ids) <= b12.MAX_CTX_TOKENS, (
            f"Sequence length {len(full_ids)} > MAX_CTX_TOKENS={b12.MAX_CTX_TOKENS}"
        )

        rf_start = len(p_ids)
        ans_start = rf_start + b12.NUM_RF_SLOTS
        items.append(
            {
                "example_id": str(r["example_id"]),
                "record_id": str(r.get("record_id", r["example_id"])),
                "primitive": prim,
                "prompt": str(r["prompt"]),
                "packet_hex": str(r["packet_hex"]),
                "target": t_raw.strip(),
                "input_ids": full_ids,
                "t_ids": t_ids,
                "rf_start": rf_start,
                "ans_start": ans_start,
                "idx_s1": dec_info["idx_s1"],
                "idx_ans": dec_info["idx_ans"],
                "p_star": r.get("p_star"),
            }
        )

    pad_id = int(getattr(tok, "pad_token_id", 0) or 0) if tok is not None else 0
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
        for bi, x in enumerate(ch):
            x["h_pre"] = hp[bi, : len(x["input_ids"])].cpu()

    return items


def _resolve_oracle_queries(
    rows: Sequence[Mapping[str, Any]],
    *,
    oracle_query_fn: Callable[[str, str | None], tuple[np.ndarray, np.ndarray]] | None = None,
    p_star_by_id: Mapping[str, Any] | None = None,
) -> torch.Tensor:
    """Resolve (B, 2, 8) ground-truth queries p^* for Arm O or Arm B+ (steps < 32)."""
    lazy_fn = oracle_query_fn
    out = np.empty((len(rows), b12.NUM_QUERY_HEADS, b12.NUM_RF_SLOTS), dtype=np.float32)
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
                from . import data_loader as dl  # type: ignore
            except ImportError:
                import data_loader as dl  # type: ignore
            lazy_fn = dl.extract_true_queries_from_prompt
        p1, p2 = lazy_fn(str(r["prompt"]), str(r.get("primitive")) if r.get("primitive") is not None else None)
        out[i, 0] = np.asarray(p1, dtype=np.float32)
        out[i, 1] = np.asarray(p2, dtype=np.float32)
    return torch.from_numpy(out)


def _run_cached_step_accum(
    bridge: b12.Stage12Bridge,
    batch_items: Sequence[Mapping[str, Any]],
    *,
    packet_hexes: Sequence[str],
    mode: str,
    use_format_adapter: bool,
    use_grad_ckpt: bool,
    micro_batch_size: int | None = None,
    oracle_p_batch: torch.Tensor | None = None,
    p_star_aux_batch: torch.Tensor | None = None,
    aux_weight: float = 0.0,
) -> dict[str, Any]:
    """Execute one forward+backward step (optionally micro-batched) and return scalar metrics."""
    n_total = len(batch_items)
    mbs = n_total if (micro_batch_size is None or micro_batch_size <= 0) else int(micro_batch_size)

    tot_dec_ce = 0.0
    tot_full_ce = 0.0
    tot_aux = 0.0
    tot_loss = 0.0
    res_E_vals: list[float] = []
    res_F_vals: list[float] = []
    p_hat_entropies: list[float] = []
    p_hat_maxes: list[float] = []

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

        for bi, x in enumerate(sub):
            li = len(x["input_ids"])
            hp[bi, :li] = x["h_pre"].to(device=bridge.device, dtype=bridge.dtype)
            am[bi, :li] = 1
            rf_starts[bi] = int(x["rf_start"])
            seq_lens[bi] = li

        sub_oracle = oracle_p_batch[s0 : s0 + mbs].to(bridge.device) if oracle_p_batch is not None else None
        sess = b12.PhysicalSessionV12(
            packet=b12.decode_packet_batch_v12(sub_pkts, bridge.train_stats, device=bridge.device),
            rf_start=rf_starts,
            left_pad=torch.zeros((bsz,), device=bridge.device, dtype=torch.long),
            seq_offset=0,
            seq_lengths=seq_lens,
            mode=mode,
            oracle_p=sub_oracle,
            use_format_adapter=use_format_adapter,
            example_ids=[str(x["example_id"]) for x in sub],
        )

        hf = bridge.forward_tail_from_earliest(
            hp, am, sess, use_grad_ckpt=use_grad_ckpt, grad_ckpt_stride=1
        )

        dec_losses: list[torch.Tensor] = []
        full_losses: list[torch.Tensor] = []
        for bi, x in enumerate(sub):
            t_ids = x["t_ids"]
            ans_start = int(x["ans_start"])
            t_len = len(t_ids)
            h_pred = hf[bi, ans_start - 1 : ans_start - 1 + t_len]  # (t_len, D)
            logits_bi = bridge.lm_head(h_pred).float()
            targets_bi = torch.tensor(t_ids, device=bridge.device, dtype=torch.long)
            ce_toks = F.cross_entropy(logits_bi, targets_bi, reduction="none")
            full_losses.append(ce_toks.mean())
            idx_s1 = int(x["idx_s1"])
            if x["primitive"] == "P3":
                idx_ans = int(x["idx_ans"])
                dec_losses.append(0.5 * (ce_toks[idx_s1] + ce_toks[idx_ans]))
            else:
                dec_losses.append(ce_toks[idx_s1])

        dec_ce = torch.stack(dec_losses).mean()
        full_ce = torch.stack(full_losses).mean()
        # FormatAdapter warmup (mode=='format_only') trains pure full-string CE on balanced templates
        # so the format shell ('S1:<v> ANS:<v>\\n') converges cleanly rather than spamming random value tokens.
        task_loss = full_ce if mode == "format_only" else (dec_ce + 0.1 * full_ce)

        if p_star_aux_batch is not None and aux_weight > 0.0:
            assert sess.cached_p_hat is not None, "Arm B+ auxiliary loss requires p_hat"
            p_star_sub = p_star_aux_batch[s0 : s0 + mbs].to(device=bridge.device, dtype=torch.float32)
            p_smooth = (1.0 - 1e-5) * sess.cached_p_hat + (1e-5 / float(b12.NUM_RF_SLOTS))
            aux_ce = -(p_star_sub * torch.log(p_smooth)).sum(dim=-1).mean()
            total_sub_loss = task_loss + float(aux_weight) * aux_ce
            aux_val = float(aux_ce.item())
        else:
            total_sub_loss = task_loss
            aux_val = 0.0

        (total_sub_loss * weight).backward()

        tot_dec_ce += float(dec_ce.item()) * weight
        tot_full_ce += float(full_ce.item()) * weight
        tot_aux += aux_val * weight
        tot_loss += float(total_sub_loss.item()) * weight

        res_E_vals.extend(sess.res_norm_E_vals)
        res_F_vals.extend(sess.res_norm_F_vals)
        if sess.cached_p_hat is not None:
            with torch.no_grad():
                ph = sess.cached_p_hat.detach().float()
                ent = -(ph * torch.log(ph.clamp(min=1e-12))).sum(dim=-1)
                p_hat_entropies.append(float(ent.mean().item()))
                p_hat_maxes.append(float(ph.max(dim=-1).values.mean().item()))

    return {
        "loss": tot_loss,
        "decision_ce": tot_dec_ce,
        "full_ce": tot_full_ce,
        "aux_query_loss": tot_aux,
        "res_norm_E": float(sum(res_E_vals) / len(res_E_vals)) if res_E_vals else 0.0,
        "res_norm_F": float(sum(res_F_vals) / len(res_F_vals)) if res_F_vals else 0.0,
        "p_hat_entropy": float(sum(p_hat_entropies) / len(p_hat_entropies)) if p_hat_entropies else None,
        "p_hat_max": float(sum(p_hat_maxes) / len(p_hat_maxes)) if p_hat_maxes else None,
    }


def _grad_l2_norm(params: Sequence[torch.nn.Parameter]) -> float:
    sq = 0.0
    for p in params:
        if p.grad is not None:
            sq += float(p.grad.detach().float().pow(2).sum().item())
    return math.sqrt(sq)


# ---------------------------------------------------------------------------
# Feature F5 Part 1: Shared Format Adapter & R_F Warmups
# ---------------------------------------------------------------------------

def train_shared_warmups(
    backbone: torch.nn.Module,
    tokenizer: Any,
    train_rows: Sequence[Mapping[str, Any]],
    train_stats: Mapping[str, Any],
    seed: int = 20261203,
    *,
    device: torch.device | str | None = None,
    dtype: torch.dtype | None = None,
    format_steps: int = 16,
    rf_steps: int = 16,
    batch_size: int = 16,
    lr: float = 3e-3,
    clip_norm: float = 1.0,
    use_grad_ckpt: bool = True,
    micro_batch_size: int | None = None,
    return_diagnostics: bool = False,
) -> tuple[dict[str, torch.Tensor], dict[str, torch.Tensor]] | tuple[dict[str, torch.Tensor], dict[str, torch.Tensor], dict[str, Any]]:
    """Run shared 16-step FormatAdapterRank2 warmup and 16-step balanced R_F warmup, then freeze both."""
    t0 = time.perf_counter()
    first_p = next(backbone.parameters())
    dev = torch.device(device) if device is not None else first_p.device
    dt = dtype if dtype is not None else first_p.dtype

    rng = random.Random(int(seed))
    train_by_prim: dict[str, list[Mapping[str, Any]]] = defaultdict(list)
    for r in train_rows:
        train_by_prim[str(r["primitive"])].append(r)
    for prim in ("P1", "P2", "P3"):
        assert len(train_by_prim[prim]) > 0, f"train_rows missing primitive {prim}"
        rng.shuffle(train_by_prim[prim])

    # Build Stage 1 format rows: stratified P1/P2/P3, balanced legal targets independent of truth
    fmt_rows: list[Mapping[str, Any]] = []
    fmt_targets: list[str] = []
    p_cycle = ("P1", "P2", "P3")
    p_cursors = {"P1": 0, "P2": 0, "P3": 0}
    pair_cursors = {"P1": 0, "P2": 0, "P3": 0}
    for k in range(int(format_steps) * int(batch_size)):
        pr = p_cycle[k % 3]
        pool = train_by_prim[pr]
        fmt_rows.append(pool[p_cursors[pr] % len(pool)])
        p_cursors[pr] += 1
        pairs = VALID_PAIRS_BY_PRIM[pr]
        s1_v, ans_v = pairs[pair_cursors[pr] % len(pairs)]
        pair_cursors[pr] += 1
        fmt_targets.append(f"S1:{s1_v} ANS:{ans_v}")

    # Build Stage 2 R_F warmup rows: strictly SAFE/OLD-balanced P3 train rows
    p3_safe_pool = [r for r in train_by_prim["P3"] if _parse_target_fields(str(r["target"]))[0] == "SAFE"]
    p3_old_pool = [r for r in train_by_prim["P3"] if _parse_target_fields(str(r["target"]))[0] == "OLD"]
    assert len(p3_safe_pool) > 0 and len(p3_old_pool) > 0, "P3 train rows must include both SAFE and OLD"
    rng.shuffle(p3_safe_pool)
    rng.shuffle(p3_old_pool)
    rf_rows: list[Mapping[str, Any]] = []
    for k in range(int(rf_steps) * int(batch_size)):
        if k % 2 == 0:
            rf_rows.append(p3_safe_pool[(k // 2) % len(p3_safe_pool)])
        else:
            rf_rows.append(p3_old_pool[(k // 2) % len(p3_old_pool)])

    # Instantiate bridge ("A") for shared warmups
    bridge = b12.Stage12Bridge(
        backbone=backbone,
        tokenizer=tokenizer,
        train_stats=train_stats,
        arm="A",
        device=dev,
        dtype=dt,
        use_grad_ckpt=use_grad_ckpt,
        seed=int(seed),
    )

    cache_bs = max(16, int(batch_size))
    fmt_cached = _build_cached_sequences_v12(bridge, fmt_rows, override_targets=fmt_targets, batch_size=cache_bs)
    rf_cached = _build_cached_sequences_v12(bridge, rf_rows, batch_size=cache_bs)

    # --- Stage 1: FormatAdapterRank2 Warmup (16 steps, erased packets) ---
    for p in bridge.format_adapter.parameters():
        p.requires_grad_(True)
    for p in list(bridge.R_E.parameters()) + list(bridge.R_F.parameters()):
        p.requires_grad_(False)

    opt_fmt = torch.optim.AdamW(
        list(bridge.format_adapter.parameters()),
        lr=float(lr),
        betas=(0.9, 0.999),
        weight_decay=0.0,
    )
    bridge.verify_whitelist(stage="fmt_warmup", optimizer=opt_fmt)

    fmt_losses: list[float] = []
    for step in range(int(format_steps)):
        sub = fmt_cached[step * int(batch_size) : (step + 1) * int(batch_size)]
        opt_fmt.zero_grad()
        metrics = _run_cached_step_accum(
            bridge,
            sub,
            packet_hexes=[b12.ERASED_PACKET_HEX] * len(sub),
            mode="format_only",
            use_format_adapter=True,
            use_grad_ckpt=use_grad_ckpt,
            micro_batch_size=micro_batch_size,
        )
        torch.nn.utils.clip_grad_norm_(list(bridge.format_adapter.parameters()), float(clip_norm))
        opt_fmt.step()
        fmt_losses.append(metrics["loss"])

    bridge.format_adapter.eval()
    for p in bridge.format_adapter.parameters():
        p.requires_grad_(False)
    fmt_state = {k: v.detach().cpu().clone() for k, v in bridge.format_adapter.state_dict().items()}

    # --- Stage 2: Shared Balanced R_F Flag-Only Warmup (16 steps, zero-init R_F, R_E=0) ---
    with torch.no_grad():
        for p in bridge.R_E.parameters():
            p.zero_()
        for p in bridge.R_F.parameters():
            p.zero_()
    for p in bridge.R_E.parameters():
        p.requires_grad_(False)
    for p in bridge.R_F.parameters():
        p.requires_grad_(True)

    opt_rf = torch.optim.AdamW(
        list(bridge.R_F.parameters()),
        lr=float(lr),
        betas=(0.9, 0.999),
        weight_decay=0.0,
    )
    bridge.verify_whitelist(stage="rf_warmup", optimizer=opt_rf)

    rf_losses: list[float] = []
    for step in range(int(rf_steps)):
        sub = rf_cached[step * int(batch_size) : (step + 1) * int(batch_size)]
        opt_rf.zero_grad()
        metrics = _run_cached_step_accum(
            bridge,
            sub,
            packet_hexes=[str(x["packet_hex"]) for x in sub],
            mode="erased_keep_flags",
            use_format_adapter=True,
            use_grad_ckpt=use_grad_ckpt,
            micro_batch_size=micro_batch_size,
        )
        torch.nn.utils.clip_grad_norm_(list(bridge.R_F.parameters()), float(clip_norm))
        opt_rf.step()
        rf_losses.append(metrics["loss"])

    for p in bridge.R_F.parameters():
        p.requires_grad_(False)
    bridge.verify_whitelist(stage="frozen")
    rf_state = {k: v.detach().cpu().clone() for k, v in bridge.R_F.state_dict().items()}

    if return_diagnostics:
        diag = {
            "format_steps": int(format_steps),
            "rf_steps": int(rf_steps),
            "batch_size": int(batch_size),
            "fmt_losses": fmt_losses,
            "rf_losses": rf_losses,
            "wall_s": round(time.perf_counter() - t0, 3),
        }
        return fmt_state, rf_state, diag
    return fmt_state, rf_state


# ---------------------------------------------------------------------------
# Feature F5 Part 2: 128-Step Joint Arm Training
# ---------------------------------------------------------------------------

def _build_joint_batch_stream(
    train_rows: Sequence[Mapping[str, Any]],
    train_interventions: Sequence[Mapping[str, Any]] | None,
    *,
    joint_steps: int,
    batch_size: int,
    seed: int,
) -> list[Mapping[str, Any]]:
    """Build deterministic 50/50 original+intervention stream identical across all 4 arms."""
    rng = random.Random(int(seed) + 1009)
    orig_by_prim: dict[str, list[Mapping[str, Any]]] = defaultdict(list)
    for r in train_rows:
        orig_by_prim[str(r["primitive"])].append(r)
    for prim in ("P1", "P2", "P3"):
        assert len(orig_by_prim[prim]) > 0, f"train_rows missing primitive {prim}"
        rng.shuffle(orig_by_prim[prim])

    has_interv = train_interventions is not None and len(train_interventions) > 0
    int_by_prim: dict[str, list[Mapping[str, Any]]] = defaultdict(list)
    int_pool_all: list[Mapping[str, Any]] = []
    if has_interv:
        assert train_interventions is not None
        for r in train_interventions:
            int_by_prim[str(r["primitive"])].append(r)
            int_pool_all.append(r)
        for prim in list(int_by_prim.keys()):
            rng.shuffle(int_by_prim[prim])
        rng.shuffle(int_pool_all)

    p_cycle = ("P1", "P2", "P3")
    o_cursors = {"P1": 0, "P2": 0, "P3": 0}
    i_cursors = {"P1": 0, "P2": 0, "P3": 0}
    all_int_cursor = 0

    stream: list[Mapping[str, Any]] = []
    n_orig_per_batch = (int(batch_size) // 2) if has_interv else int(batch_size)
    n_int_per_batch = int(batch_size) - n_orig_per_batch

    for step in range(int(joint_steps)):
        batch: list[Mapping[str, Any]] = []
        for k in range(n_orig_per_batch):
            pr = p_cycle[(step * n_orig_per_batch + k) % 3]
            pool = orig_by_prim[pr]
            batch.append(pool[o_cursors[pr] % len(pool)])
            o_cursors[pr] += 1
        for k in range(n_int_per_batch):
            pr = p_cycle[(step * n_int_per_batch + k) % 3]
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


def train_arm(
    backbone: torch.nn.Module,
    tokenizer: Any,
    arm: str,
    train_rows: Sequence[Mapping[str, Any]],
    train_interventions: Sequence[Mapping[str, Any]] | None,
    train_stats: Mapping[str, Any],
    fmt_state: Mapping[str, torch.Tensor],
    rf_state: Mapping[str, torch.Tensor],
    seed: int = 20261203,
    *,
    device: torch.device | str | None = None,
    dtype: torch.dtype | None = None,
    joint_steps: int = 128,
    batch_size: int = 16,
    lr_RE: float = 3e-3,
    lr_P: float = 1e-3,
    clip_norm: float = 1.0,
    b_plus_aux_steps: int = 32,
    b_plus_aux_weight: float = 0.5,
    diag_every: int = 16,
    use_grad_ckpt: bool = True,
    micro_batch_size: int | None = None,
    save_path: str | Path | None = None,
    out_dir: str | Path | None = None,
    oracle_query_fn: Callable[[str, str | None], tuple[np.ndarray, np.ndarray]] | None = None,
    p_star_by_id: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Train one Stage 12 arm (A, O, B0, or B+) for 128 joint steps and export checkpoint."""
    if arm not in b12.VALID_ARMS:
        raise ValueError(f"Unknown arm {arm!r}; expected {b12.VALID_ARMS}")

    t0 = time.perf_counter()
    first_p = next(backbone.parameters())
    dev = torch.device(device) if device is not None else first_p.device
    dt = dtype if dtype is not None else first_p.dtype

    bridge = b12.Stage12Bridge(
        backbone=backbone,
        tokenizer=tokenizer,
        train_stats=train_stats,
        arm=arm,
        device=dev,
        dtype=dt,
        use_grad_ckpt=use_grad_ckpt,
        seed=int(seed),
    )

    # Load frozen shared fmt_state & rf_state identically across all 4 arms
    bridge.format_adapter.load_state_dict({k: v.to(device=dev) for k, v in fmt_state.items()})
    bridge.format_adapter.eval()
    for p in bridge.format_adapter.parameters():
        p.requires_grad_(False)

    bridge.R_F.load_state_dict({k: v.to(device=dev) for k, v in rf_state.items()})
    for p in bridge.R_F.parameters():
        p.requires_grad_(False)

    # Freshly initialize joint parameters (R_E and, for B0/B+, P) from identical seed
    bridge.reinit_joint_params(seed=int(seed))
    for p in bridge.R_E.parameters():
        p.requires_grad_(True)
    if bridge.P is not None:
        bridge.P.requires_grad_(True)

    param_groups: list[dict[str, Any]] = [
        {"params": list(bridge.R_E.parameters()), "lr": float(lr_RE), "weight_decay": 0.0},
    ]
    if arm in ("B0", "B+"):
        assert bridge.P is not None
        param_groups.append({"params": [bridge.P], "lr": float(lr_P), "weight_decay": 0.0})

    opt = torch.optim.AdamW(param_groups, betas=(0.9, 0.999), weight_decay=0.0)
    wl = bridge.verify_whitelist(stage="joint", optimizer=opt)

    # Build deterministic 50/50 stream identical across all 4 arms
    joint_stream = _build_joint_batch_stream(
        train_rows,
        train_interventions,
        joint_steps=int(joint_steps),
        batch_size=int(batch_size),
        seed=int(seed),
    )
    batch_example_ids = [str(r["example_id"]) for r in joint_stream]

    # Cache frozen pre-L14 activations once
    cache_bs = max(16, int(batch_size))
    joint_cached = _build_cached_sequences_v12(bridge, joint_stream, batch_size=cache_bs)

    trainable_params = list(bridge.R_E.parameters()) + ([bridge.P] if bridge.P is not None else [])
    diagnostics: list[dict[str, Any]] = []
    step_history: list[dict[str, Any]] = []

    for step in range(int(joint_steps)):
        s0 = step * int(batch_size)
        s1 = (step + 1) * int(batch_size)
        sub_cached = joint_cached[s0:s1]
        sub_raw = joint_stream[s0:s1]

        oracle_p_batch = None
        p_star_aux_batch = None
        aux_w = 0.0

        if arm == "O":
            oracle_p_batch = _resolve_oracle_queries(
                sub_raw, oracle_query_fn=oracle_query_fn, p_star_by_id=p_star_by_id
            )
        elif arm == "B+" and step < int(b_plus_aux_steps):
            p_star_aux_batch = _resolve_oracle_queries(
                sub_raw, oracle_query_fn=oracle_query_fn, p_star_by_id=p_star_by_id
            )
            aux_w = float(b_plus_aux_weight)

        opt.zero_grad()
        metrics = _run_cached_step_accum(
            bridge,
            sub_cached,
            packet_hexes=[str(x["packet_hex"]) for x in sub_cached],
            mode="normal",
            use_format_adapter=True,
            use_grad_ckpt=use_grad_ckpt,
            micro_batch_size=micro_batch_size,
            oracle_p_batch=oracle_p_batch,
            p_star_aux_batch=p_star_aux_batch,
            aux_weight=aux_w,
        )

        # Compute pre-clip grad norms for diagnostics
        grad_norm_RE = _grad_l2_norm(list(bridge.R_E.parameters()))
        grad_norm_P = _grad_l2_norm([bridge.P]) if bridge.P is not None else 0.0

        torch.nn.utils.clip_grad_norm_(trainable_params, float(clip_norm))
        opt.step()

        step_rec = {
            "step": int(step + 1),
            "decision_ce": metrics["decision_ce"],
            "full_ce": metrics["full_ce"],
            "aux_query_loss": metrics["aux_query_loss"],
            "loss": metrics["loss"],
            "grad_norm_RE": grad_norm_RE,
            "grad_norm_P": grad_norm_P,
            "p_hat_entropy": metrics["p_hat_entropy"],
            "p_hat_max": metrics["p_hat_max"],
            "res_norm_E": metrics["res_norm_E"],
            "res_norm_F": metrics["res_norm_F"],
            "uniform_fallback_count": int(bridge.uniform_fallback_count),
        }
        step_history.append(step_rec)
        if ((step + 1) % int(diag_every) == 0) or (step == int(joint_steps) - 1):
            diagnostics.append(step_rec)

    # Freeze bridge after training and optionally export checkpoint
    for p in trainable_params:
        p.requires_grad_(False)
    bridge.verify_whitelist(stage="frozen")

    ckpt_path: Path | None = None
    target_path = Path(save_path) if save_path is not None else ((Path(out_dir) / f"bridge_{arm}.pt") if out_dir is not None else None)
    if target_path is not None:
        ckpt_path = bridge.export_checkpoint(
            target_path,
            extra_meta={
                "seed": int(seed),
                "joint_steps": int(joint_steps),
                "batch_size": int(batch_size),
                "supervised_query_grounding": bool(arm == "B+"),
            },
        )

    return {
        "arm": arm,
        "seed": int(seed),
        "supervised_query_grounding": bool(arm == "B+"),
        "whitelist": wl,
        "diagnostics": diagnostics,
        "step_history": step_history,
        "losses": [r["loss"] for r in step_history],
        "batch_example_ids": batch_example_ids,
        "uniform_fallback_count": int(bridge.uniform_fallback_count),
        "checkpoint_path": str(ckpt_path) if ckpt_path is not None else None,
        "bridge": bridge,
        "wall_s": round(time.perf_counter() - t0, 3),
    }
