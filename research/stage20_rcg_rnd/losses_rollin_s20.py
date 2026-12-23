"""Stage 20 Detached Self Roll-In, Unmasked Full-Vocab FP32 CE, Margin-Softplus & Training Queues.

Implements Sections 3.3 and 3.4 of `EMFF-S20-21-A63-v1`:
1. Identical training loss for BOTH Interface A (`b_struct`) and Interface B (`b_cont`):
   - Per-view (`batch=1`, pure causal, no padding) detached self roll-in under `torch.no_grad()`:
     greedily selects prefix tokens within each position's syntactic set (`0..3`, `|`, question options;
     NEVER using ground-truth prefix and NEVER narrowing by arithmetic or sharing across views).
   - Gradient forward pass (`use_cache=False`) over `[ctx, r_0, ..., r_{K-2}]` computing unmasked
     full-vocabulary FP32 cross-entropy on the last `K = len(y)` positions with exact weights:
       * `K = 2` (`SIGN/AXIS/JUMP/DIR/ENG/PHASE`): `(0.5, 0.5)`
       * `K = 10` (`SUM`: `a,|,b,|,s,|,r,|,L,EOS`): `(4, 1, 4, 1, 3, 1, 3, 1, 4, 2) / 24`
   - First-output-ID counterfactual margin-softplus over `D = {pairs where y_0(x_a) != y_0(x_b)}`:
       `m(x) = logits_1[a0] - logits_1[b0]`, `Delta = (m(x_a) - m(x_b)) / 2`,
       `L_margin = (0.25 / |D|) * sum_{i in D} softplus(0.5 - Delta_i)` (`0` if `D` is empty).
   - L4-memory-safe single-view backward via detached scalar coefficient `∓0.25 * sigmoid(0.5 - Delta) / (2|D|)`
     (verifying step-0 logit agreement with recompute path; mathematically exact vs direct 2-graph autograd).
2. Exact Section 3.4 training queues:
   - S1: `192` steps x `8` AT pairs (`2` per class `SIGN, AXIS, PHASE, JUMP`), 8 exact epochs.
   - S2: `16` pairs/step = `4 AT (1/class) + 3 B1 + 3 AB + 2 jump + 2 comp + 2 SEL`, exact `6/6/4/4/16`
     pairs/root, deterministic public shuffle seeds (`split=pool, panel=queue, r=epoch, stream=shuffle:S1|S2`).
3. Exact Section 3.4 AdamW (`betas=(0.9, 0.999), eps=1e-8, wd=0.01, fused=False`), L2 clip `1.0`,
   warmup `W=16` (`2e-4 * t / W`), cosine decay `2e-5 + 9e-5 * (1 + cos(pi*(t-W)/(T-W)))`, and
   exact FP64 `CE_cal` evaluator using detached self roll-in on formal `6/4/7` queries only.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import time
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from .bcont_rnd_s20 import S20BContRndFrontend
from .data_s20 import (
    AT_CLASSES,
    QuantizedOperatorState,
    S20AbstRoot,
    S20AtomicRoot,
    S20B1Root,
    S20B2Root,
    S20Mode,
    S20QuerySpec,
    S20SelEngRoot,
    _make_sum_query,
    canonicalize_state_and_aliases,
    derive_s20_rng,
    encode_s20_state_to_307d_rows,
    extract_s20_operator_state,
    is_sealed_split,
    render_s20_struct_table,
    rotate_page_slot_c64,
    verify_dual_oracles_for_query,
    verify_lossless_24_to_307,
)
from .lora_cache_s20 import (
    S20HostBundle,
    _extract_cache,
    _forward_accepts_cache_kw,
    _forward_accepts_logits_to_keep_kw,
    build_causal_gate_mask,
    collect_s20_lora_params,
    modality_gate_context,
    render_s20_chat_segments,
    resolve_primary_eos_id,
    resolve_single_token_map,
)

S20Interface = Literal["b_struct", "b_cont"]

W_2_FRAME: tuple[float, ...] = (0.5, 0.5)
W_10_SUM_FRAME: tuple[float, ...] = tuple(w / 24.0 for w in (4, 1, 4, 1, 3, 1, 3, 1, 4, 2))
S20_MARGIN_WEIGHT: float = 0.25
S20_MARGIN_TARGET: float = 0.5


@dataclass(frozen=True)
class S20TrainViewSpec:
    """Single view specification for either Interface A (`sig_ids`) or Interface B (`rows_307`)."""

    p_ids: tuple[int, ...]
    s_ids: tuple[int, ...]
    sig_ids: tuple[int, ...] | None  # Interface A (`b_struct`)
    rows_307: torch.Tensor | None  # Interface B (`b_cont`)
    target_ids: tuple[int, ...]  # Length 2 or 10 (including trailing primary EOS)
    weights: tuple[float, ...]  # Exact W_2 or W_10
    syntax_sets: tuple[tuple[int, ...], ...]  # Length K-1 syntactic candidate sets for roll-in
    task_type: str
    query_id: str
    state_sha256: str = ""


@dataclass(frozen=True)
class S20CounterfactualPair:
    """Paired views `(view_a, view_b)` sharing the exact same late query suffix."""

    pair_id: str
    queue_name: str
    root_id: str
    pair_kind: str
    is_first_id_diff: bool  # True iff target_ids_a[0] != target_ids_b[0] (member of set D)
    view_a: S20TrainViewSpec
    view_b: S20TrainViewSpec


def encode_target_and_syntax_sets(
    tokenizer: Any,
    query: S20QuerySpec,
    *,
    eos_id: int,
) -> tuple[tuple[int, ...], tuple[float, ...], tuple[tuple[int, ...], ...]]:
    """Encode exact target token IDs (with EOS), position weights, and roll-in syntactic sets."""
    if query.task_type == "SUM":
        sym_map = resolve_single_token_map(tokenizer, ["0", "1", "2", "3", "|", "A", "B", "C", "D"])
        digit_ids = tuple(sorted(sym_map[d] for d in "0123"))
        letter_ids = tuple(sorted(sym_map[ch] for ch in "ABCD"))
        pipe_id = sym_map["|"]
        content_ids = [int(x) for x in tokenizer.encode(query.truth_output, add_special_tokens=False)]
        if len(content_ids) != 9:
            raise RuntimeError(f"SUM truth {query.truth_output!r} did not encode to 9 tokens: {content_ids}")
        target_ids = tuple(content_ids + [int(eos_id)])
        syntax_sets = (
            digit_ids,      # pos 0: a
            (pipe_id,),     # pos 1: |
            digit_ids,      # pos 2: b
            (pipe_id,),     # pos 3: |
            digit_ids,      # pos 4: s (NEVER narrowed by arithmetic!)
            (pipe_id,),     # pos 5: |
            digit_ids,      # pos 6: r (NEVER narrowed by arithmetic!)
            (pipe_id,),     # pos 7: |
            letter_ids,     # pos 8: L (NEVER narrowed by r!)
        )
        return target_ids, W_10_SUM_FRAME, syntax_sets

    valid_map = resolve_single_token_map(tokenizer, query.valid_first_tokens)
    if query.truth_output not in valid_map:
        raise RuntimeError(f"Truth {query.truth_output!r} not in valid_first_tokens {query.valid_first_tokens}")
    target_ids = (int(valid_map[query.truth_output]), int(eos_id))
    cand_ids = tuple(sorted(valid_map.values()))
    return target_ids, W_2_FRAME, (cand_ids,)


def build_s20_train_view(
    tokenizer: Any,
    *,
    interface: S20Interface,
    page: np.ndarray,
    query: S20QuerySpec,
    mode: S20Mode,
    eos_id: int,
    page_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str | None, torch.Tensor | None]] | None = None,
) -> S20TrainViewSpec:
    cache_key = (id(page), str(mode))
    cached = page_cache.get(cache_key) if page_cache is not None else None
    if cached is not None:
        st, tbl_cached, rows_cached = cached
    else:
        st_raw = extract_s20_operator_state(page, mode=mode)
        verify_lossless_24_to_307(st_raw)
        st, _, _ = canonicalize_state_and_aliases(st_raw)
        tbl_cached = render_s20_struct_table(st) if interface == "b_struct" else None
        rows_cached = encode_s20_state_to_307d_rows(st) if interface == "b_cont" else None
        if page_cache is not None:
            page_cache[cache_key] = (st, tbl_cached, rows_cached)

    target_ids, weights, syntax_sets = encode_target_and_syntax_sets(tokenizer, query, eos_id=eos_id)

    if interface == "b_struct":
        tbl = tbl_cached if tbl_cached is not None else render_s20_struct_table(st)
        p_ids, sig_ids, s_ids = render_s20_chat_segments(
            tokenizer,
            user_suffix=query.user_suffix,
            signal_text=tbl,
        )
        assert sig_ids is not None
        return S20TrainViewSpec(
            p_ids=tuple(p_ids),
            s_ids=tuple(s_ids),
            sig_ids=tuple(sig_ids),
            rows_307=None,
            target_ids=target_ids,
            weights=weights,
            syntax_sets=syntax_sets,
            task_type=query.task_type,
            query_id=query.query_id,
            state_sha256=st.state_sha256,
        )

    p_ids, _, s_ids = render_s20_chat_segments(
        tokenizer,
        user_suffix=query.user_suffix,
        signal_text=None,
    )
    rows = rows_cached if rows_cached is not None else encode_s20_state_to_307d_rows(st)
    return S20TrainViewSpec(
        p_ids=tuple(p_ids),
        s_ids=tuple(s_ids),
        sig_ids=None,
        rows_307=rows,
        target_ids=target_ids,
        weights=weights,
        syntax_sets=syntax_sets,
        task_type=query.task_type,
        query_id=query.query_id,
        state_sha256=st.state_sha256,
    )


def _make_pair(
    tokenizer: Any,
    *,
    interface: S20Interface,
    mode: S20Mode,
    eos_id: int,
    pair_id: str,
    queue_name: str,
    root_id: str,
    pair_kind: str,
    pg_a: np.ndarray,
    pg_b: np.ndarray,
    q_a: S20QuerySpec,
    q_b: S20QuerySpec,
    page_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str | None, torch.Tensor | None]] | None = None,
) -> S20CounterfactualPair:
    if q_a.user_suffix != q_b.user_suffix:
        raise AssertionError(f"Counterfactual pair {pair_id} suffix mismatch!")
    va = build_s20_train_view(
        tokenizer, interface=interface, page=pg_a, query=q_a, mode=mode, eos_id=eos_id, page_cache=page_cache
    )
    vb = build_s20_train_view(
        tokenizer, interface=interface, page=pg_b, query=q_b, mode=mode, eos_id=eos_id, page_cache=page_cache
    )
    if va.p_ids != vb.p_ids or va.s_ids != vb.s_ids:
        raise AssertionError(f"Counterfactual pair {pair_id} prompt token mismatch!")
    return S20CounterfactualPair(
        pair_id=pair_id,
        queue_name=queue_name,
        root_id=root_id,
        pair_kind=pair_kind,
        is_first_id_diff=(va.target_ids[0] != vb.target_ids[0]),
        view_a=va,
        view_b=vb,
    )


# ---------------------------------------------------------------------------
# Section 3.4 Exact Pair Pool Builders (AT, B1=6, AB=6, jump=4, comp=4, SEL=16)
# ---------------------------------------------------------------------------

def build_s20_at_pair_queues(
    tokenizer: Any,
    at_roots: Sequence[S20AtomicRoot],
    *,
    interface: S20Interface,
    mode: S20Mode = "full",
    eos_id: int,
) -> dict[str, list[S20CounterfactualPair]]:
    """Build 4 per-class AT queues (`AT_SIGN`, `AT_AXIS`, `AT_PHASE`, `AT_JUMP`), 1 pair/root."""
    by_cls: dict[str, list[S20CounterfactualPair]] = {f"AT_{cls}": [] for cls in AT_CLASSES}
    page_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str | None, torch.Tensor | None]] = {}
    for r in at_roots:
        if not isinstance(r, S20AtomicRoot):
            raise TypeError(f"Expected S20AtomicRoot, got {type(r).__name__}")
        qname = f"AT_{r.atom_class}"
        pr = _make_pair(
            tokenizer,
            interface=interface,
            mode=mode,
            eos_id=eos_id,
            pair_id=f"{r.root_id}_at",
            queue_name=qname,
            root_id=r.root_id,
            pair_kind=f"at_{r.atom_class.lower()}",
            pg_a=r.page_a,
            pg_b=r.page_b,
            q_a=r.query_a,
            q_b=r.query_b,
            page_cache=page_cache,
        )
        assert pr.is_first_id_diff, f"AT pair {pr.pair_id} must differ on first output ID"
        by_cls[qname].append(pr)
    return by_cls


def build_s20_composite_pair_pools(
    tokenizer: Any,
    *,
    interface: S20Interface,
    b1_roots: Sequence[S20B1Root],
    ab_roots: Sequence[S20AbstRoot],
    b2_roots: Sequence[S20B2Root],
    sel_roots: Sequence[S20SelEngRoot],
    mode: S20Mode = "full",
    eos_id: int,
) -> dict[str, list[S20CounterfactualPair]]:
    """Build exact Section 3.4 S2 non-AT pools in root-index & table-listed order:
      - B1: 6 pairs/root
      - AB: 6 pairs/root
      - jump: 4 pairs/root
      - comp: 4 pairs/root
      - SEL: 16 pairs/root
    """
    pools: dict[str, list[S20CounterfactualPair]] = {"B1": [], "AB": [], "jump": [], "comp": [], "SEL": []}
    page_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str | None, torch.Tensor | None]] = {}

    # 1. B1: 6 pairs/root (leaf1 fwd/rev + leaf1 irrel-stab; leaf2 fwd/rev + leaf2 irrel-stab)
    for r in b1_roots:
        q_b_e1, q_b_e2 = r.queries_by_page["base"]
        q_f1_e1, q_f1_e1r = r.queries_by_page["flip_leaf1"]
        q_f2_e2, q_f2_e2r = r.queries_by_page["flip_leaf2"]
        b1_specs = [
            ("e1_fwd", "b1_flip_fwd", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf1"], q_b_e1, q_f1_e1, True),
            ("e1_rev", "b1_flip_rev", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf1"], r.train_extra_queries["base_e1rev"], q_f1_e1r, True),
            ("e1_stab", "b1_stable", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf2"], q_b_e1, r.train_extra_queries["f2_e1_stable"], False),
            ("e2_fwd", "b1_flip_fwd", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf2"], q_b_e2, q_f2_e2, True),
            ("e2_rev", "b1_flip_rev", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf2"], r.train_extra_queries["base_e2rev"], q_f2_e2r, True),
            ("e2_stab", "b1_stable", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf1"], q_b_e2, r.train_extra_queries["f1_e2_stable"], False),
        ]
        for suf, kind, pa, pb, qa, qb, exp_diff in b1_specs:
            pr = _make_pair(
                tokenizer, interface=interface, mode=mode, eos_id=eos_id,
                pair_id=f"{r.root_id}_{suf}", queue_name="B1", root_id=r.root_id,
                pair_kind=kind, pg_a=pa, pg_b=pb, q_a=qa, q_b=qb, page_cache=page_cache,
            )
            assert pr.is_first_id_diff == exp_diff
            pools["B1"].append(pr)

    # 2. AB: 6 pairs/root (5 cross-semantic + (k0, k2_pi) stability)
    ab_specs = (
        ("k0", "k1_pos", True),
        ("k0", "k3_neg", True),
        ("k2_pi", "k1_pos", True),
        ("k2_pi", "k3_neg", True),
        ("k1_pos", "k3_neg", True),
        ("k0", "k2_pi", False),
    )
    for r in ab_roots:
        for pa_t, pb_t, exp_diff in ab_specs:
            pr = _make_pair(
                tokenizer, interface=interface, mode=mode, eos_id=eos_id,
                pair_id=f"{r.root_id}_{pa_t}_vs_{pb_t}", queue_name="AB", root_id=r.root_id,
                pair_kind=f"ab_{pa_t}_{pb_t}",
                pg_a=r.pages_by_tag[pa_t], pg_b=r.pages_by_tag[pb_t],
                q_a=r.queries_by_page[pa_t][0], q_b=r.queries_by_page[pb_t][0], page_cache=page_cache,
            )
            assert pr.is_first_id_diff == exp_diff
            pools["AB"].append(pr)

    # 3. B2 jump (4 pairs/root) & B2 comp (4 pairs/root: T1(t) & T2(t) for comp1 & comp2)
    for r in b2_roots:
        sealed = is_sealed_split(r.split)
        jq_clean = r.queries_by_page["CLEAN"][0]
        for j_tag in ("S0", "S1", "S2", "S3"):
            pr = _make_pair(
                tokenizer, interface=interface, mode=mode, eos_id=eos_id,
                pair_id=f"{r.root_id}_jump_{j_tag}", queue_name="jump", root_id=r.root_id,
                pair_kind="b2_jump",
                pg_a=r.pages_by_tag["CLEAN"], pg_b=r.pages_by_tag[j_tag],
                q_a=jq_clean, q_b=r.queries_by_page[j_tag][0], page_cache=page_cache,
            )
            assert pr.is_first_id_diff
            pools["jump"].append(pr)

        q_c1 = r.queries_by_page["CLEAN"][1]
        q_c2 = r.queries_by_page["CLEAN"][2]
        pi = r.pi
        comp_defs = [
            ("comp1", q_c1, (pi[0], pi[1]), (pi[2], pi[3]), r.deltas[0], pi[1], +1, pi[3], +1),
            ("comp2", q_c2, (pi[0], pi[2]), (pi[3], pi[2]), r.deltas[1], pi[0], -1, pi[3], -1),
        ]
        for cname, q_base, e1, e2, delta, s_t1, sign_t1, s_t2, sign_t2 in comp_defs:
            t1, t2 = r.train_comp_t[cname]
            for op_name, slot_rot, sign_rot, t_val, exp_first_diff in (
                ("T1", s_t1, sign_t1, t1, True),   # T1 changes a -> enters D!
                ("T2", s_t2, sign_t2, t2, False),  # T2 changes ONLY b -> NOT in D (CE only)!
            ):
                k_shift = (sign_rot * t_val) % 4
                pg_cf = rotate_page_slot_c64(r.pages_by_tag["CLEAN"], r.starts[slot_rot], k_shift, half_only="full")
                ph_cf = list(r.phases_z4)
                ph_cf[slot_rot] = (ph_cf[slot_rot] + k_shift) % 4
                q_cf = _make_sum_query(
                    qid=f"{r.root_id}_{cname}_{op_name}_t{t_val}",
                    ptag=f"{cname}_{op_name}",
                    is_sealed=sealed,
                    aliases=r.aliases,
                    e1=e1,
                    e2=e2,
                    delta=delta,
                    phases=ph_cf,
                    om=q_base.option_map,
                    meta={"task": "comp_train", "comp_name": cname, "op": op_name, "t": t_val},
                )
                verify_dual_oracles_for_query(pg_cf, r.starts, q_cf, aliases_by_slot=r.aliases)
                pr = _make_pair(
                    tokenizer, interface=interface, mode=mode, eos_id=eos_id,
                    pair_id=f"{r.root_id}_{cname}_{op_name}", queue_name="comp", root_id=r.root_id,
                    pair_kind=f"b2_{cname}_{op_name}",
                    pg_a=r.pages_by_tag["CLEAN"], pg_b=pg_cf,
                    q_a=q_base, q_b=q_cf, page_cache=page_cache,
                )
                assert pr.is_first_id_diff == exp_first_diff
                pools["comp"].append(pr)

    # 4. SEL: 16 pairs/root = 2 * (4 flip fwd/rev + 2 other-flip stability + 2 AXIS 0<->1, 2<->3)
    for r in sel_roots:
        q_pp = r.queries_by_page["++"]  # (p1fwd, p1rev, p2fwd, p2rev)
        q_mp = r.queries_by_page["-+"]
        q_pm = r.queries_by_page["+-"]
        q_mm = r.queries_by_page["--"]
        sel_specs = [
            # Pair 1 (8 pairs)
            ("p1_p2pos_fwd", "sel_flip", "++", "-+", q_pp[0], q_mp[0], True),
            ("p1_p2pos_rev", "sel_flip", "++", "-+", q_pp[1], q_mp[1], True),
            ("p1_p2neg_fwd", "sel_flip", "+-", "--", q_pm[0], q_mm[0], True),
            ("p1_p2neg_rev", "sel_flip", "+-", "--", q_pm[1], q_mm[1], True),
            ("p1_pos_stab", "sel_stable", "++", "+-", q_pp[0], q_pm[0], False),
            ("p1_neg_stab", "sel_stable", "-+", "--", q_mp[0], q_mm[0], False),
            ("p1_axis_01", "sel_axis", "unc1_k0", "++", r.sel_p1_axis_queries["unc1_k0"], r.sel_p1_axis_queries["++"], True),
            ("p1_axis_23", "sel_axis", "unc1_k2", "-+", r.sel_p1_axis_queries["unc1_k2"], r.sel_p1_axis_queries["-+"], True),
            # Pair 2 (8 pairs)
            ("p2_p1pos_fwd", "sel_flip", "++", "+-", q_pp[2], q_pm[2], True),
            ("p2_p1pos_rev", "sel_flip", "++", "+-", q_pp[3], q_pm[3], True),
            ("p2_p1neg_fwd", "sel_flip", "-+", "--", q_mp[2], q_mm[2], True),
            ("p2_p1neg_rev", "sel_flip", "-+", "--", q_mp[3], q_mm[3], True),
            ("p2_pos_stab", "sel_stable", "++", "-+", q_pp[2], q_mp[2], False),
            ("p2_neg_stab", "sel_stable", "+-", "--", q_pm[2], q_mm[2], False),
            ("p2_axis_01", "sel_axis", "unc2_k0", "++", r.sel_p2_axis_queries["unc2_k0"], r.sel_p2_axis_queries["++"], True),
            ("p2_axis_23", "sel_axis", "unc2_k2", "+-", r.sel_p2_axis_queries["unc2_k2"], r.sel_p2_axis_queries["+-"], True),
        ]
        for suf, kind, pa_t, pb_t, qa, qb, exp_diff in sel_specs:
            pr = _make_pair(
                tokenizer, interface=interface, mode=mode, eos_id=eos_id,
                pair_id=f"{r.root_id}_{suf}", queue_name="SEL", root_id=r.root_id,
                pair_kind=kind,
                pg_a=r.pages_by_tag[pa_t], pg_b=r.pages_by_tag[pb_t],
                q_a=qa, q_b=qb, page_cache=page_cache,
            )
            assert pr.is_first_id_diff == exp_diff
            pools["SEL"].append(pr)

    assert len(pools["B1"]) == 6 * len(b1_roots)
    assert len(pools["AB"]) == 6 * len(ab_roots)
    assert len(pools["jump"]) == 4 * len(b2_roots)
    assert len(pools["comp"]) == 4 * len(b2_roots)
    assert len(pools["SEL"]) == 16 * len(sel_roots)
    return pools


class DeterministicCyclicQueue:
    """Deterministic per-pass shuffled queue seeded via Section 2.1/3.4 public derivation."""

    def __init__(
        self,
        items: Sequence[S20CounterfactualPair],
        *,
        pool_split: str,
        queue_name: str,
        stage_stream: Literal["shuffle:S1", "shuffle:S2"],
    ) -> None:
        if not items:
            raise ValueError(f"Queue {queue_name!r} cannot be empty")
        self._base = list(items)
        self._pool_split = str(pool_split)
        self._queue_name = str(queue_name)
        self._stage_stream = str(stage_stream)
        self._pass_idx = 0
        self._cursor = 0
        self._order: list[int] = []
        self._refill()

    def _refill(self) -> None:
        rng = derive_s20_rng(self._pool_split, self._queue_name, self._pass_idx, self._stage_stream)
        self._order = [int(x) for x in rng.permutation(len(self._base))]
        self._cursor = 0
        self._pass_idx += 1

    def take(self, n: int) -> list[S20CounterfactualPair]:
        out: list[S20CounterfactualPair] = []
        for _ in range(int(n)):
            if self._cursor >= len(self._order):
                self._refill()
            out.append(self._base[self._order[self._cursor]])
            self._cursor += 1
        return out


def build_s1_step_batches(
    at_queues_by_cls: dict[str, list[S20CounterfactualPair]],
    *,
    pool_split: str,
    total_steps: int = 192,
) -> list[list[S20CounterfactualPair]]:
    """Section 3.4 S1 schedule: `total_steps` steps x `8` pairs (`2` per AT class)."""
    qs = {
        cls: DeterministicCyclicQueue(
            at_queues_by_cls[f"AT_{cls}"],
            pool_split=pool_split,
            queue_name=f"AT_{cls}",
            stage_stream="shuffle:S1",
        )
        for cls in AT_CLASSES
    }
    batches: list[list[S20CounterfactualPair]] = []
    for _ in range(int(total_steps)):
        step_pairs: list[S20CounterfactualPair] = []
        for cls in AT_CLASSES:
            step_pairs.extend(qs[cls].take(2))
        batches.append(step_pairs)
    return batches


def build_s2_step_batches(
    at_queues_by_cls: dict[str, list[S20CounterfactualPair]],
    comp_pools: dict[str, list[S20CounterfactualPair]],
    *,
    at_pool_split: str,
    main_pool_split: str,
    sel_pool_split: str,
    total_steps: int,
) -> list[list[S20CounterfactualPair]]:
    """Section 3.4 S2 schedule: `16` pairs/step = `4 AT (1/class) + 3 B1 + 3 AB + 2 jump + 2 comp + 2 SEL`."""
    q_at = {
        cls: DeterministicCyclicQueue(
            at_queues_by_cls[f"AT_{cls}"],
            pool_split=at_pool_split,
            queue_name=f"AT_{cls}",
            stage_stream="shuffle:S2",
        )
        for cls in AT_CLASSES
    }
    q_b1 = DeterministicCyclicQueue(comp_pools["B1"], pool_split=main_pool_split, queue_name="B1", stage_stream="shuffle:S2")
    q_ab = DeterministicCyclicQueue(comp_pools["AB"], pool_split=main_pool_split, queue_name="AB", stage_stream="shuffle:S2")
    q_jump = DeterministicCyclicQueue(comp_pools["jump"], pool_split=main_pool_split, queue_name="jump", stage_stream="shuffle:S2")
    q_comp = DeterministicCyclicQueue(comp_pools["comp"], pool_split=main_pool_split, queue_name="comp", stage_stream="shuffle:S2")
    q_sel = DeterministicCyclicQueue(comp_pools["SEL"], pool_split=sel_pool_split, queue_name="SEL", stage_stream="shuffle:S2")

    batches: list[list[S20CounterfactualPair]] = []
    for _ in range(int(total_steps)):
        step_pairs: list[S20CounterfactualPair] = []
        for cls in AT_CLASSES:
            step_pairs.extend(q_at[cls].take(1))
        step_pairs.extend(q_b1.take(3))
        step_pairs.extend(q_ab.take(3))
        step_pairs.extend(q_jump.take(2))
        step_pairs.extend(q_comp.take(2))
        step_pairs.extend(q_sel.take(2))
        assert len(step_pairs) == 16
        batches.append(step_pairs)
    return batches


# ---------------------------------------------------------------------------
# Section 3.3 Detached Self Roll-In & Single-View Memory-Safe Forward/Backward
# ---------------------------------------------------------------------------

def _build_ctx_embeds_and_sig_span(
    bundle: S20HostBundle,
    view: S20TrainViewSpec,
    *,
    frontend: S20BContRndFrontend | None,
) -> tuple[torch.Tensor, int, int]:
    """Return `(ctx_embeds [1, n_ctx, H], sig_start, n_sig)` under `torch.no_grad()` (inputs frozen)."""
    dev = bundle.device
    dt = bundle.dtype
    embed_layer = bundle.model.get_input_embeddings()
    with torch.no_grad():
        p_emb = embed_layer(torch.tensor([list(view.p_ids)], dtype=torch.long, device=dev)).to(dtype=dt)
        s_emb = embed_layer(torch.tensor([list(view.s_ids)], dtype=torch.long, device=dev)).to(dtype=dt)
        if view.sig_ids is not None:
            sig_emb = embed_layer(torch.tensor([list(view.sig_ids)], dtype=torch.long, device=dev)).to(dtype=dt)
        else:
            assert view.rows_307 is not None and frontend is not None
            sig_emb = frontend.lift_rows(
                view.rows_307.to(device=dev),
                out_dtype=dt,
                state_sha256=(view.state_sha256 or None),
            )
            if sig_emb.ndim == 2:
                sig_emb = sig_emb.unsqueeze(0)
        ctx_emb = torch.cat([p_emb, sig_emb, s_emb], dim=1)
    return ctx_emb, len(view.p_ids), int(sig_emb.shape[1])


@torch.no_grad()
def generate_detached_self_rollin_prefix(
    bundle: S20HostBundle,
    view: S20TrainViewSpec,
    *,
    frontend: S20BContRndFrontend | None,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    return_step0_logits: bool = False,
) -> list[int] | tuple[list[int], torch.Tensor]:
    """Generate `K - 1` detached self roll-in prefix token IDs within each position's syntactic set."""
    dev = bundle.device
    dt = bundle.dtype
    ctx_emb, sig_start, n_sig = _build_ctx_embeds_and_sig_span(bundle, view, frontend=frontend)
    n_ctx = int(ctx_emb.shape[1])
    k_prefix = len(view.syntax_sets)
    assert k_prefix == len(view.target_ids) - 1

    sig_mask = torch.zeros((1, n_ctx), dtype=torch.bool, device=dev)
    sig_mask[0, sig_start : sig_start + n_sig] = True
    attn = torch.ones((1, n_ctx), dtype=torch.long, device=dev)
    pos = torch.arange(n_ctx, dtype=torch.long, device=dev).unsqueeze(0)

    if gate_mode == "frozen":
        g_ctx, new_l = build_causal_gate_mask("frozen", batch_size=1, seq_len=n_ctx, device=dev)
        g_step, _ = build_causal_gate_mask("frozen", batch_size=1, seq_len=1, device=dev)
    else:
        g_ctx, new_l = build_causal_gate_mask(
            "prefix_latched", batch_size=1, seq_len=n_ctx, signal_token_mask=sig_mask, device=dev
        )
        g_step, _ = build_causal_gate_mask(
            "prefix_latched",
            batch_size=1,
            seq_len=1,
            signal_token_mask=torch.zeros((1, 1), dtype=torch.bool, device=dev),
            prev_latched=new_l,
            device=dev,
        )

    use_cache_kw = _forward_accepts_cache_kw(bundle.model)
    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(bundle.model) else {}
    with modality_gate_context(g_ctx):
        out = bundle.model(
            inputs_embeds=ctx_emb,
            attention_mask=attn,
            position_ids=pos,
            use_cache=(k_prefix > 1),
            return_dict=True,
            **ltk_kw,
        )
    cur_logits = out.logits[0, -1, :].to(torch.float32)
    step0_logits = cur_logits.detach()
    past = _extract_cache(out) if k_prefix > 1 else None
    cur_len = n_ctx

    prefix_ids: list[int] = []
    for t_idx in range(k_prefix):
        cands = view.syntax_sets[t_idx]  # already sorted ascending
        if len(cands) == 1:
            chosen = int(cands[0])
        else:
            cand_logits = cur_logits[list(cands)]
            chosen = int(cands[int(torch.argmax(cand_logits).item())])
        prefix_ids.append(chosen)

        if t_idx + 1 < k_prefix:
            step_attn = torch.ones((1, cur_len + 1), dtype=torch.long, device=dev)
            step_pos = torch.tensor([[cur_len]], dtype=torch.long, device=dev)
            sc_kw = {"cache": past} if use_cache_kw else {"past_key_values": past}
            with modality_gate_context(g_step):
                step_out = bundle.model(
                    input_ids=torch.tensor([[chosen]], dtype=torch.long, device=dev),
                    attention_mask=step_attn,
                    position_ids=step_pos,
                    **sc_kw,
                    use_cache=True,
                    return_dict=True,
                    **ltk_kw,
                )
            past = _extract_cache(step_out)
            cur_len += 1
            cur_logits = step_out.logits[0, -1, :].to(torch.float32)

    if return_step0_logits:
        return prefix_ids, step0_logits
    return prefix_ids


def forward_s20_view_logits(
    bundle: S20HostBundle,
    view: S20TrainViewSpec,
    rollin_prefix: Sequence[int],
    *,
    frontend: S20BContRndFrontend | None,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
) -> torch.Tensor:
    """Single unpadded causal `use_cache=False` forward returning FP32 logits `[K, V]` for last `K=len(y)` positions."""
    dev = bundle.device
    dt = bundle.dtype
    k_len = len(view.target_ids)
    assert len(rollin_prefix) == k_len - 1
    ctx_emb, sig_start, n_sig = _build_ctx_embeds_and_sig_span(bundle, view, frontend=frontend)

    embed_layer = bundle.model.get_input_embeddings()
    if len(rollin_prefix) > 0:
        with torch.no_grad():
            r_emb = embed_layer(torch.tensor([list(rollin_prefix)], dtype=torch.long, device=dev)).to(dtype=dt)
        seq_emb = torch.cat([ctx_emb, r_emb], dim=1)
    else:
        seq_emb = ctx_emb

    seq_len = int(seq_emb.shape[1])
    attn = torch.ones((1, seq_len), dtype=torch.long, device=dev)
    pos = torch.arange(seq_len, dtype=torch.long, device=dev).unsqueeze(0)
    sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=dev)
    sig_mask[0, sig_start : sig_start + n_sig] = True

    g_state, _ = build_causal_gate_mask(
        gate_mode,
        batch_size=1,
        seq_len=seq_len,
        signal_token_mask=sig_mask,
        device=dev,
    )
    ltk_kw = {"logits_to_keep": k_len} if _forward_accepts_logits_to_keep_kw(bundle.model) else {}
    with modality_gate_context(g_state):
        out = bundle.model(
            inputs_embeds=seq_emb,
            attention_mask=attn,
            position_ids=pos,
            use_cache=False,
            return_dict=True,
            **ltk_kw,
        )
    # Last K positions align 1-to-1 with target_ids[0..K-1] (target aligned to previous position)
    return out.logits[0, -k_len:, :].to(dtype=torch.float32)


def weighted_view_ce(logits_kv: torch.Tensor, view: S20TrainViewSpec) -> torch.Tensor:
    """Unmasked full-vocab FP32 weighted CE: `C(x) = -sum_t w_t log softmax(l_t)[y_t]`."""
    dev = logits_kv.device
    tgt = torch.tensor(list(view.target_ids), dtype=torch.long, device=dev)
    w = torch.tensor(list(view.weights), dtype=torch.float32, device=dev)
    per_pos = F.cross_entropy(logits_kv, tgt, reduction="none")
    return torch.sum(w * per_pos)


def compute_s20_pair_step_loss(
    bundle: S20HostBundle,
    pairs: Sequence[S20CounterfactualPair],
    *,
    frontend: S20BContRndFrontend | None,
    backward: bool = True,
    memory_safe_single_view: bool = True,
    measure_margin_only_grad: bool = False,
    margin_weight: float = S20_MARGIN_WEIGHT,
    margin_target: float = S20_MARGIN_TARGET,
    first_logit_parity_tol: float | None = None,
    fixed_rollins: Sequence[tuple[list[int], list[int]]] | None = None,
) -> dict[str, Any]:
    """Compute and optionally backprop exact Section 3.3 loss over `N` pairs (`2N` views).

    When `memory_safe_single_view=True` (L4 production default), at most ONE view's autograd
    graph is alive at any time, backpropagating `∓0.25 * sigmoid(0.5 - Delta) * m / (2|D|)`
    with detached scalar coefficient after reading `m_ref(x)` on the EXACT SAME
    `forward_s20_view_logits(..., use_cache=False)` recompute path (length `T + K - 1`) under
    `torch.no_grad()` and verifying step-0 logit parity with dtype-calibrated tolerance
    (`1e-4` FP32, `0.125` BF16).
    """
    if not pairs:
        raise ValueError("pairs must be non-empty")
    n_pairs = len(pairs)
    n_views = 2 * n_pairs
    n_diff = sum(1 for pr in pairs if pr.is_first_id_diff)
    eff_tol = (
        float(first_logit_parity_tol)
        if first_logit_parity_tol is not None
        else (0.125 if bundle.dtype == torch.bfloat16 else 1e-4)
    )

    # 1. Pre-generate detached self roll-in prefixes (NEVER borrowing step-0 logits from mismatched len-T cache path!)
    rollins: list[tuple[list[int], list[int]]] = []
    if fixed_rollins is not None:
        rollins = [(list(ra), list(rb)) for ra, rb in fixed_rollins]
    else:
        for pr in pairs:
            ra = generate_detached_self_rollin_prefix(
                bundle, pr.view_a, frontend=frontend, return_step0_logits=False
            )
            rb = generate_detached_self_rollin_prefix(
                bundle, pr.view_b, frontend=frontend, return_step0_logits=False
            )
            assert isinstance(ra, list) and isinstance(rb, list)
            rollins.append((ra, rb))

    # 2. F-01 / BLK-07: Compute step-0 margin references `m_ref(x)` strictly on the IDENTICAL
    #    `forward_s20_view_logits` (`use_cache=False`, same length `T + K - 1`) recompute path under no_grad!
    m_refs: list[tuple[float, float] | None] = [None] * n_pairs
    if memory_safe_single_view and n_diff > 0:
        with torch.no_grad():
            for idx_p, (pr, (ra, rb)) in enumerate(zip(pairs, rollins)):
                if not pr.is_first_id_diff:
                    continue
                a0, b0 = pr.view_a.target_ids[0], pr.view_b.target_ids[0]
                la_ref = forward_s20_view_logits(bundle, pr.view_a, ra, frontend=frontend)
                lb_ref = forward_s20_view_logits(bundle, pr.view_b, rb, frontend=frontend)
                m_refs[idx_p] = (
                    float((la_ref[0, a0] - la_ref[0, b0]).item()),
                    float((lb_ref[0, a0] - lb_ref[0, b0]).item()),
                )

    # Optional step-1 / step-2 margin-only gradient norm measurement (cleared before real backward!)
    margin_only_grad_norm: float | None = None
    if backward and measure_margin_only_grad:
        lora_params = [p for _, p in collect_s20_lora_params(bundle.model)]
        for p in lora_params:
            p.grad = None
        if n_diff > 0:
            for pr, (ra, rb), mref in zip(pairs, rollins, m_refs):
                if not pr.is_first_id_diff:
                    continue
                a0, b0 = pr.view_a.target_ids[0], pr.view_b.target_ids[0]
                if memory_safe_single_view:
                    assert mref is not None
                    ma_ref, mb_ref = mref
                    delta_val = 0.5 * (ma_ref - mb_ref)
                    coeff = (
                        float(margin_weight)
                        * float(torch.sigmoid(torch.tensor(float(margin_target) - delta_val, dtype=torch.float64)).item())
                        / (2.0 * float(n_diff))
                    )
                    la_g = forward_s20_view_logits(bundle, pr.view_a, ra, frontend=frontend)
                    ma_g = la_g[0, a0] - la_g[0, b0]
                    if abs(float(ma_g.detach().item()) - ma_ref) > eff_tol:
                        raise RuntimeError(
                            f"Step-0 logit parity violated on margin-only view A of {pr.pair_id}: "
                            f"grad={float(ma_g.detach().item())} vs nograd={ma_ref} (tol={eff_tol})"
                        )
                    (-coeff * ma_g).backward()
                    del la_g, ma_g
                    lb_g = forward_s20_view_logits(bundle, pr.view_b, rb, frontend=frontend)
                    mb_g = lb_g[0, a0] - lb_g[0, b0]
                    if abs(float(mb_g.detach().item()) - mb_ref) > eff_tol:
                        raise RuntimeError(
                            f"Step-0 logit parity violated on margin-only view B of {pr.pair_id}: "
                            f"grad={float(mb_g.detach().item())} vs nograd={mb_ref} (tol={eff_tol})"
                        )
                    (+coeff * mb_g).backward()
                    del lb_g, mb_g
                else:
                    la_g = forward_s20_view_logits(bundle, pr.view_a, ra, frontend=frontend)
                    lb_g = forward_s20_view_logits(bundle, pr.view_b, rb, frontend=frontend)
                    ma_g = la_g[0, a0] - la_g[0, b0]
                    mb_g = lb_g[0, a0] - lb_g[0, b0]
                    m_loss = (float(margin_weight) / float(n_diff)) * F.softplus(float(margin_target) - 0.5 * (ma_g - mb_g))
                    m_loss.backward()
            sq_sum = sum(
                float(p.grad.detach().float().pow(2).sum().item())
                for p in lora_params
                if p.grad is not None
            )
            margin_only_grad_norm = math.sqrt(sq_sum)
            for p in lora_params:
                p.grad = None
        else:
            margin_only_grad_norm = 0.0

    ce_sum = 0.0
    margin_sum = 0.0
    diff_flips = 0
    diff_both_correct = 0

    for pr, (ra, rb), mref in zip(pairs, rollins, m_refs):
        a0, b0 = pr.view_a.target_ids[0], pr.view_b.target_ids[0]
        if memory_safe_single_view:
            coeff = 0.0
            ma_ref = 0.0
            mb_ref = 0.0
            if pr.is_first_id_diff and n_diff > 0:
                assert mref is not None
                ma_ref, mb_ref = mref
                delta_val = 0.5 * (ma_ref - mb_ref)
                margin_i = (float(margin_weight) / float(n_diff)) * float(
                    F.softplus(torch.tensor(float(margin_target) - delta_val, dtype=torch.float64)).item()
                )
                margin_sum += margin_i
                coeff = (
                    float(margin_weight)
                    * float(torch.sigmoid(torch.tensor(float(margin_target) - delta_val, dtype=torch.float64)).item())
                    / (2.0 * float(n_diff))
                )

            # View A forward + backward (single graph alive)
            la = forward_s20_view_logits(bundle, pr.view_a, ra, frontend=frontend)
            ce_a = weighted_view_ce(la, pr.view_a)
            ce_sum += float(ce_a.detach().item()) / float(n_views)
            if pr.is_first_id_diff and n_diff > 0:
                ma = la[0, a0] - la[0, b0]
                if abs(float(ma.detach().item()) - ma_ref) > eff_tol:
                    raise RuntimeError(
                        f"Step-0 logit parity violated on view A of {pr.pair_id}: "
                        f"grad={float(ma.detach().item())} vs nograd={ma_ref} (tol={eff_tol})"
                    )
                obj_a = (ce_a / float(n_views)) - coeff * ma
            else:
                obj_a = ce_a / float(n_views)
            if backward:
                if not obj_a.requires_grad:
                    raise RuntimeError("Stage 20 autograd disconnect on view A")
                obj_a.backward()
            with torch.no_grad():
                cands_a = list(pr.view_a.syntax_sets[0])
                pred_a = cands_a[int(torch.argmax(la[0, cands_a]).item())]
            del la, ce_a, obj_a

            # View B forward + backward (single graph alive)
            lb = forward_s20_view_logits(bundle, pr.view_b, rb, frontend=frontend)
            ce_b = weighted_view_ce(lb, pr.view_b)
            ce_sum += float(ce_b.detach().item()) / float(n_views)
            if pr.is_first_id_diff and n_diff > 0:
                mb = lb[0, a0] - lb[0, b0]
                if abs(float(mb.detach().item()) - mb_ref) > eff_tol:
                    raise RuntimeError(
                        f"Step-0 logit parity violated on view B of {pr.pair_id}: "
                        f"grad={float(mb.detach().item())} vs nograd={mb_ref} (tol={eff_tol})"
                    )
                obj_b = (ce_b / float(n_views)) + coeff * mb
            else:
                obj_b = ce_b / float(n_views)
            if backward:
                if not obj_b.requires_grad:
                    raise RuntimeError("Stage 20 autograd disconnect on view B")
                obj_b.backward()
            with torch.no_grad():
                cands_b = list(pr.view_b.syntax_sets[0])
                pred_b = cands_b[int(torch.argmax(lb[0, cands_b]).item())]
            del lb, ce_b, obj_b

            if pr.is_first_id_diff:
                if pred_a != pred_b:
                    diff_flips += 1
                if pred_a == a0 and pred_b == b0:
                    diff_both_correct += 1
        else:
            # Direct 2-graph reference path (for CPU mock gradient equivalence verification)
            la = forward_s20_view_logits(bundle, pr.view_a, ra, frontend=frontend)
            lb = forward_s20_view_logits(bundle, pr.view_b, rb, frontend=frontend)
            ce_pair = (weighted_view_ce(la, pr.view_a) + weighted_view_ce(lb, pr.view_b)) / float(n_views)
            ce_sum += float(ce_pair.detach().item())
            if pr.is_first_id_diff and n_diff > 0:
                ma = la[0, a0] - la[0, b0]
                mb = lb[0, a0] - lb[0, b0]
                m_term = (float(margin_weight) / float(n_diff)) * F.softplus(float(margin_target) - 0.5 * (ma - mb))
                margin_sum += float(m_term.detach().item())
                total_pair = ce_pair + m_term
                with torch.no_grad():
                    cands_a = list(pr.view_a.syntax_sets[0])
                    cands_b = list(pr.view_b.syntax_sets[0])
                    pred_a = cands_a[int(torch.argmax(la[0, cands_a]).item())]
                    pred_b = cands_b[int(torch.argmax(lb[0, cands_b]).item())]
                    if pred_a != pred_b:
                        diff_flips += 1
                    if pred_a == a0 and pred_b == b0:
                        diff_both_correct += 1
            else:
                total_pair = ce_pair
            if backward:
                if not total_pair.requires_grad:
                    raise RuntimeError("Stage 20 autograd disconnect on 2-graph pair")
                total_pair.backward()

    return {
        "ce_loss": ce_sum,
        "margin_loss": margin_sum,
        "total_loss": ce_sum + margin_sum,
        "n_pairs": n_pairs,
        "n_diff_pairs": n_diff,
        "margin_only_grad_norm": margin_only_grad_norm,
        "first_id_flip_count": diff_flips,
        "first_id_flip_rate": (float(diff_flips) / float(n_diff)) if n_diff > 0 else 0.0,
        "first_id_both_correct_count": diff_both_correct,
        "first_id_both_correct_rate": (float(diff_both_correct) / float(n_diff)) if n_diff > 0 else 0.0,
    }


# ---------------------------------------------------------------------------
# Section 3.4 Optimizer, LR Schedule & Calibration CE
# ---------------------------------------------------------------------------

def s20_lr_schedule(step_1based: int, total_steps: int, *, warmup_steps: int = 16) -> float:
    """Exact Section 3.4 LR schedule: 1-based `t`, `W=16`, linear `2e-4*t/W`, then `2e-5 + 9e-5*(1+cos(...))`."""
    t = int(step_1based)
    cap_t = int(total_steps)
    w = int(warmup_steps)
    if t < 1:
        raise ValueError(f"step_1based must be >= 1, got {t}")
    if t <= w or cap_t <= w:
        return 2e-4 * float(t) / float(max(1, w))
    prog = min(1.0, float(t - w) / float(max(1, cap_t - w)))
    return 2e-5 + 9e-5 * (1.0 + math.cos(math.pi * prog))


def create_s20_optimizer(model: nn.Module) -> torch.optim.AdamW:
    """Section 3.4 FP32 AdamW over all LoRA A/B matrices (`betas=(0.9, 0.999), eps=1e-8, wd=0.01, fused=False`)."""
    params = [p for _, p in collect_s20_lora_params(model)]
    if not params:
        raise RuntimeError("No Stage 20 LoRA parameters found for optimizer")
    for p in params:
        if p.dtype != torch.float32:
            raise RuntimeError(f"Expected FP32 LoRA parameter, got {p.dtype}")
    return torch.optim.AdamW(
        params,
        lr=2e-4,
        betas=(0.9, 0.999),
        eps=1e-8,
        weight_decay=0.01,
        fused=False,
    )


def build_s20_calib_views(
    tokenizer: Any,
    *,
    interface: S20Interface,
    mode: S20Mode,
    b1_roots: Sequence[S20B1Root],
    ab_roots: Sequence[S20AbstRoot],
    b2_roots: Sequence[S20B2Root],
    eos_id: int,
) -> dict[str, list[S20TrainViewSpec]]:
    """Pre-build formal `6/4/7` calib `S20TrainViewSpec` objects ONCE per `(interface, mode)` (MAJ-04)."""
    page_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str | None, torch.Tensor | None]] = {}

    def _collect(roots: Sequence[Any]) -> list[S20TrainViewSpec]:
        out: list[S20TrainViewSpec] = []
        for r in roots:
            for ptag, qs in r.queries_by_page.items():
                pg = r.pages_by_tag[ptag]
                for q in qs:
                    out.append(
                        build_s20_train_view(
                            tokenizer,
                            interface=interface,
                            page=pg,
                            query=q,
                            mode=mode,
                            eos_id=eos_id,
                            page_cache=page_cache,
                        )
                    )
        return out

    return {
        "B1": _collect(b1_roots),
        "AB": _collect(ab_roots),
        "B2": _collect(b2_roots),
    }


@torch.no_grad()
def compute_s20_calib_ce_fp64(
    bundle: S20HostBundle,
    *,
    interface: S20Interface,
    mode: S20Mode,
    b1_roots: Sequence[S20B1Root],
    ab_roots: Sequence[S20AbstRoot],
    b2_roots: Sequence[S20B2Root],
    frontend: S20BContRndFrontend | None,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    prebuilt_views: dict[str, list[S20TrainViewSpec]] | None = None,
    progress_label: str | None = None,
) -> dict[str, float]:
    """Exact Section 3.4 `CE_cal`: FP64 average of panel means of Section 3.3 `C(x)` on formal `6/4/7` queries only."""
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    views_by_panel = (
        prebuilt_views
        if prebuilt_views is not None
        else build_s20_calib_views(
            bundle.tokenizer,
            interface=interface,
            mode=mode,
            b1_roots=b1_roots,
            ab_roots=ab_roots,
            b2_roots=b2_roots,
            eos_id=eos_id,
        )
    )
    t_start = time.monotonic()

    def _panel_mean_ce(panel_name: str, views: Sequence[S20TrainViewSpec]) -> float:
        total = 0.0
        n_v = len(views)
        for idx_v, v in enumerate(views, start=1):
            rp = generate_detached_self_rollin_prefix(bundle, v, frontend=frontend, gate_mode=gate_mode)
            assert isinstance(rp, list)
            logits = forward_s20_view_logits(bundle, v, rp, frontend=frontend, gate_mode=gate_mode)
            total += float(weighted_view_ce(logits, v).item())
            if progress_label and (idx_v % 128 == 0 or idx_v == n_v):
                print(
                    f"[S20 calib_ce {progress_label} {panel_name}] views={idx_v}/{n_v} "
                    f"elapsed={time.monotonic() - t_start:.1f}s",
                    flush=True,
                )
        return total / float(max(1, n_v))

    ce_b1 = _panel_mean_ce("B1", views_by_panel["B1"])
    ce_ab = _panel_mean_ce("AB", views_by_panel["AB"])
    ce_b2 = _panel_mean_ce("B2", views_by_panel["B2"])
    ce_cal = (ce_b1 + ce_ab + ce_b2) / 3.0
    return {"ce_b1": ce_b1, "ce_ab": ce_ab, "ce_b2": ce_b2, "ce_cal": ce_cal}


__all__ = [
    "DeterministicCyclicQueue",
    "S20CounterfactualPair",
    "S20Interface",
    "S20TrainViewSpec",
    "S20_MARGIN_TARGET",
    "S20_MARGIN_WEIGHT",
    "W_10_SUM_FRAME",
    "W_2_FRAME",
    "build_s1_step_batches",
    "build_s20_at_pair_queues",
    "build_s20_calib_views",
    "build_s20_composite_pair_pools",
    "build_s20_train_view",
    "build_s2_step_batches",
    "compute_s20_calib_ce_fp64",
    "compute_s20_pair_step_loss",
    "create_s20_optimizer",
    "encode_target_and_syntax_sets",
    "forward_s20_view_logits",
    "generate_detached_self_rollin_prefix",
    "s20_lr_schedule",
    "weighted_view_ce",
]
