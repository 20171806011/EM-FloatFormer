"""Stage 17 Unified Runner: CPU Precheck, BF16 Smoke, Route B (Struct & Cont), and Route A (Gated LoRA).

Enforces every locked contract invariant from Dot x Astra 6.3 persistent:
- Official host: Qwen/Qwen3.5-4B (revision 851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a, enable_thinking=False,
  0 <think> leaks, BF16, TF32 disabled).
- Shared parent-prefill + read-only child cache fork isolation on every multi-query physical page.
- BOTH negative controls: legacy NULL_68 and TRUE POWER_68 (must score 0/N strict roots).
- Fail-closed autograd guards (step-1 lora_B / W_up grad > 0, step-2 lora_A / W_down grad > 0, non-zero
  parameter L2 delta, zero non-whitelist trainable params, bitwise-exact pure-text bypass max_abs_diff == 0.0).
- Exact 24-slot Bonferroni statistical gates (n=64: >=60 PASS, <=40 FAIL, 41..59 UNRESOLVED; McNemar p<=0.0020833 & >=8).
"""
from __future__ import annotations

import argparse
from collections import OrderedDict
import gc
import json
import math
import time
from pathlib import Path
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage14_open_signal.gated_lora import (
    ModalityGateState,
    build_causal_gate_mask,
    modality_gate_context,
)
from research.stage16_three_tracks.track2_stage3b_bridge.stage3b_trainer_eval import (
    HostBundle,
    _param_fingerprint,
    load_host_bundle,
)
from research.stage17_route_ab.audit_score import (
    BONFERRONI_ALPHA,
    classify_stage17_failure_mode,
    evaluate_absolute_endpoint,
    exact_mcnemar_paired,
)
from research.stage17_route_ab.root_split import (
    OFFICIAL_COUNTS,
    build_split_seal_manifest,
    derive_rng,
)
from research.stage17_route_ab.route_a_targets import (
    collect_route_a_lora_params,
    inject_whitelist_full_attn_lora,
    reset_route_a_lora_weights,
)
from research.stage17_route_ab.route_b_operator import (
    B_CONT_BRIDGE_PARAMS,
    BContOperatorFrontend,
    QuantizedOperatorState,
    SharedRowLocalBridge307,
    encode_operator_state_to_307d_rows,
    evaluate_b0_cpu_precheck,
    extract_prompt_blind_operator_state,
    render_b_struct_table,
)
from research.stage17_route_ab.sealed_reader import (
    PrefilledParentRecord,
    fork_and_query_parent,
    hash_cache_bytes,
    prefill_parent_page,
    verify_clean_text_bitwise_bypass,
    verify_fork_vs_uncached_parity,
)
from research.stage17_route_ab.synthetic_panels import (
    A1Root,
    A2B1Root,
    B2Root,
    BAbstRoot,
    Stage17RawFrontend,
    build_a1_panel,
    build_a2_b1_panel,
    build_b2_panel,
    build_b_abst_panel,
    eval_a1_oracles,
    page_sha256,
    verify_half_window_pi_jump_star_uniqueness,
    verify_single_slot_conjugation_gauge_dependence,
    verify_whole_vertex_rotation_holonomy_impossibility,
)

SIGNAL_SENTINEL: str = "<<<STAGE17_SIGNAL_SENTINEL>>>"

SYSTEM_PROMPT_STAGE17: str = (
    "You are an exact RF baseband phase-coherence evaluator.\n"
    "Conventions: G(u,v) = conj(u)*v, G(v,u) = conj(G(u,v)) (imaginary part flips sign on reversal).\n"
    "Phase classes (k mod 4): k=0 (0 rad, re>0,|re|>|im|), k=1 (+pi/2 lead, im>0,|im|>|re|), "
    "k=2 (pi rad, re<0,|re|>|im|), k=3 (-pi/2 lag, im<0,|im|>|re|).\n"
    "Half-window pi-jump: pair (i,j) flipped between h0 and h1 iff re_h0*re_h1 + im_h0*im_h1 < 0; "
    "a pi-jump at slot Si flips all 3 edges incident to Si.\n"
    "Reply with ONLY the single uppercase choice letter and nothing else."
)

PURE_TEXT_BYPASS_PROMPTS: tuple[str, ...] = (
    "Answer with only A or B.\nIf Im(G(u,v)) > 0, choose Positive.\nA) Positive (+pi/2)\nB) Negative (-pi/2)\nAnswer:",
    "Answer with only A, B, or C.\nWhat is (1 + 2 + 1) mod 4?\nA) 0\nB) 1\nC) 2\nAnswer:",
)


# ---------------------------------------------------------------------------
# ChatML Boundary Split & Multi-Letter BPE Choice Resolver
# ---------------------------------------------------------------------------

def resolve_multi_choice_tokens(
    tokenizer: Any,
    suffix_str: str,
    letters: Sequence[str],
) -> tuple[dict[str, int], str]:
    """Resolve context-exact single token IDs for arbitrary choice letters (e.g. A..E)."""
    norm_suffix = suffix_str
    base_ids = tokenizer.encode(norm_suffix, add_special_tokens=False)
    resolved: dict[str, int] = {}
    ok = True
    for ch in letters:
        ext = tokenizer.encode(norm_suffix + ch, add_special_tokens=False)
        if len(ext) == len(base_ids) + 1 and ext[: len(base_ids)] == base_ids:
            resolved[ch] = int(ext[-1])
        else:
            ok = False
            break
    if ok:
        return resolved, norm_suffix

    # Fallback: normalize trailing space boundary
    alt = norm_suffix.rstrip(" ") + "\n"
    base_ids = tokenizer.encode(alt, add_special_tokens=False)
    resolved = {}
    for ch in letters:
        ext = tokenizer.encode(alt + ch, add_special_tokens=False)
        if len(ext) == len(base_ids) + 1 and ext[: len(base_ids)] == base_ids:
            resolved[ch] = int(ext[-1])
        else:
            # Final fallback: direct single-char encode
            direct = tokenizer.encode(ch, add_special_tokens=False)
            resolved[ch] = int(direct[-1])
    return resolved, alt


def render_prefix_and_suffix(
    bundle: HostBundle,
    *,
    user_prefix: str,
    user_suffix: str,
    letters: Sequence[str],
) -> tuple[list[int], list[int], dict[str, int]]:
    """Render ChatML prompt split cleanly around SIGNAL_SENTINEL with Qwen3.5 thinking lock."""
    messages = [
        {"role": "system", "content": SYSTEM_PROMPT_STAGE17},
        {"role": "user", "content": f"{user_prefix}{SIGNAL_SENTINEL}{user_suffix}"},
    ]
    kwargs: dict[str, Any] = {"tokenize": False, "add_generation_prompt": True}
    if bundle.enable_thinking is not None:
        kwargs["enable_thinking"] = bundle.enable_thinking
    rendered = bundle.tokenizer.apply_chat_template(messages, **kwargs)
    if bundle.enable_thinking is False:
        tail = rendered.split(SIGNAL_SENTINEL)[-1]
        o_idx = tail.rfind("<think>")
        c_idx = tail.rfind("</think>")
        if o_idx != -1 and o_idx > c_idx:
            raise AssertionError("Unclosed <think> tag at Qwen3.5 decoding boundary")

    parts = rendered.split(SIGNAL_SENTINEL)
    if len(parts) != 2:
        raise RuntimeError("ChatML sentinel split failed")
    p_str, s_str = parts[0], parts[1]
    p_ids = [int(x) for x in bundle.tokenizer.encode(p_str, add_special_tokens=False)]
    choice_ids, norm_s = resolve_multi_choice_tokens(bundle.tokenizer, s_str, letters)
    s_ids = [int(x) for x in bundle.tokenizer.encode(norm_s, add_special_tokens=False)]
    return p_ids, s_ids, choice_ids


def _format_randomized_options(
    rng: np.random.Generator,
    items: Sequence[tuple[str, str]],
) -> tuple[str, dict[str, str], list[str]]:
    """Randomize option slot mapping; returns (options_text, semantic_key_to_letter, letters)."""
    letters = [chr(ord("A") + i) for i in range(len(items))]
    perm = [int(x) for x in rng.permutation(len(items))]
    lines: list[str] = []
    sem_to_letter: dict[str, str] = {}
    for pos, idx in enumerate(perm):
        sem_key, desc = items[idx]
        ch = letters[pos]
        sem_to_letter[sem_key] = ch
        lines.append(f"{ch}) {desc}")
    return "\n".join(lines), sem_to_letter, letters


# ---------------------------------------------------------------------------
# Canonical Query Builders for A1, A2/B1, B_ABST, and B2
# ---------------------------------------------------------------------------

def build_a1_query_spec(root: A1Root, sign: Literal["pos", "neg"], *, is_blind: bool) -> dict[str, Any]:
    """Fixed-slot A1 query: identical prompt for pos & neg twins, randomized A/B mapping per root."""
    rng = derive_rng("A1", root.split, root.root_index, "opt_order")
    opts_text, sem_map, letters = _format_randomized_options(
        rng,
        [("pos", "Positive (+pi/2 lead)"), ("neg", "Negative (-pi/2 lag)")],
    )
    prefix = "Baseband I/Q capture (two fixed burst slots):\n<iq_signal>\n"
    suffix = (
        "\n</iq_signal>\n"
        "Determine the relative phase of the second burst with respect to the first burst.\n"
        f"{opts_text}\nAnswer:"
    )
    return {
        "root_id": root.root_id,
        "subfamily": root.subfamily,
        "sign": sign,
        "page": root.page_pos if sign == "pos" else root.page_neg,
        "user_prefix": prefix,
        "user_suffix": suffix,
        "letters": letters,
        "truth_letter": sem_map[sign],
    }


def build_a2_b1_late_queries_for_page(
    root: A2B1Root,
    *,
    page_variant: Literal["base", "flip_leaf1", "flip_leaf2"],
    interface: Literal["b_struct", "b_cont", "route_a"],
) -> list[dict[str, Any]]:
    """Build 2 independent late queries (anchor->leaf1 and anchor->leaf2) for ONE prefilled physical page."""
    s1 = root.s1_truth
    s2 = root.s2_truth
    if page_variant == "flip_leaf1":
        s1 = "neg" if s1 == "pos" else "pos"
    elif page_variant == "flip_leaf2":
        s2 = "neg" if s2 == "pos" else "pos"

    out: list[dict[str, Any]] = []
    for edge_idx, (leaf_slot, edge_truth) in enumerate(((root.leaf1_slot, s1), (root.leaf2_slot, s2))):
        rng = derive_rng("A2_B1", root.split, root.root_index, f"q_{page_variant}_{edge_idx}")
        # Alternate forward (anchor -> leaf) and reversed (leaf -> anchor) directions deterministically
        reversed_dir = bool((root.root_index + edge_idx) % 2 == 1)
        u_slot = leaf_slot if reversed_dir else root.anchor_slot
        v_slot = root.anchor_slot if reversed_dir else leaf_slot
        truth_sign = ("neg" if edge_truth == "pos" else "pos") if reversed_dir else edge_truth

        opts_text, sem_map, letters = _format_randomized_options(
            rng,
            [("pos", "Positive (+pi/2 lead: Im(G(u,v)) > 0)"), ("neg", "Negative (-pi/2 lag: Im(G(u,v)) < 0)")],
        )
        u_name = f"S{u_slot}" if interface in ("b_struct", "b_cont") else f"{root.slot_labels[u_slot]} (blocks {root.slot_blocks[u_slot]}..{root.slot_blocks[u_slot] + 3})"
        v_name = f"S{v_slot}" if interface in ("b_struct", "b_cont") else f"{root.slot_labels[v_slot]} (blocks {root.slot_blocks[v_slot]}..{root.slot_blocks[v_slot] + 3})"
        phrasing = (
            f"Evaluate directed edge u={u_name} to v={v_name} (G(u,v) = conj(u)*v)."
            if root.split == "blind"
            else f"Determine the phase relation from u={u_name} to v={v_name} (G(u,v) = conj(u)*v)."
        )
        suffix = f"\n</iq_signal>\n{phrasing}\n{opts_text}\nAnswer:"
        out.append(
            {
                "root_id": root.root_id,
                "page_variant": page_variant,
                "edge_idx": edge_idx,
                "u_slot": u_slot,
                "v_slot": v_slot,
                "truth_sign": truth_sign,
                "user_suffix": suffix,
                "letters": letters,
                "truth_letter": sem_map[truth_sign],
            }
        )
    return out


def build_b_abst_late_queries(root: BAbstRoot) -> list[tuple[Literal["axis0", "axis_pi"], list[dict[str, Any]]]]:
    """Build all 4 phase queries ({+pi/2, -pi/2, 0, pi}) across 2 equal-power pages with randomized A/B/C."""
    items_3way = [
        ("POS", "Positive quadrature (+pi/2 lead: Im > 0, |Im| > |Re|)"),
        ("NEG", "Negative quadrature (-pi/2 lag: Im < 0, |Im| > |Re|)"),
        ("NON_ORTHO", "Neither orthogonal sign (0 or pi phase: |Re| >= |Im|)"),
    ]

    def _mk(tag: str, u: int, v: int, truth_cls: str) -> dict[str, Any]:
        rng = derive_rng("B_ABST", root.split, root.root_index, f"q_{tag}")
        opts_text, sem_map, letters = _format_randomized_options(rng, items_3way)
        suffix = (
            f"\n</iq_signal>\nClassify directed edge u=S{u} to v=S{v} (G(u,v) = conj(u)*v) "
            f"into the exact phase category:\n{opts_text}\nAnswer:"
        )
        return {
            "root_id": root.root_id,
            "tag": tag,
            "u_slot": u,
            "v_slot": v,
            "truth_class": truth_cls,
            "user_suffix": suffix,
            "letters": letters,
            "truth_letter": sem_map[truth_cls],
        }

    q_axis0 = [
        _mk("pos", root.anchor_slot, root.target_pos_slot, "POS"),
        _mk("neg", root.anchor_slot, root.target_neg_slot, "NEG"),
        _mk("zero", root.anchor_slot, root.target_axis_slot, "NON_ORTHO"),
    ]
    q_axis_pi = [
        _mk("pi", root.anchor_slot, root.target_axis_slot, "NON_ORTHO"),
    ]
    return [("axis0", q_axis0), ("axis_pi", q_axis_pi)]


def build_b2_jump_query(root: B2Root, page_tag: str) -> dict[str, Any]:
    """5-way half-window pi-jump star query with randomized A..E options."""
    rng = derive_rng("B2", root.split, root.root_index, f"jump_{page_tag}")
    items_5way = [
        ("CLEAN", "CLEAN (no slot flipped by pi between half h0 and half h1)"),
        ("S0", "S0 (all 3 edges incident to S0 flipped by pi between h0 and h1)"),
        ("S1", "S1 (all 3 edges incident to S1 flipped by pi between h0 and h1)"),
        ("S2", "S2 (all 3 edges incident to S2 flipped by pi between h0 and h1)"),
        ("S3", "S3 (all 3 edges incident to S3 flipped by pi between h0 and h1)"),
    ]
    opts_text, sem_map, letters = _format_randomized_options(rng, items_5way)
    suffix = (
        "\n</iq_signal>\nCompare half-window h0 vs h1 coherence across all 6 slot pairs. "
        "Identify whether no slot jumped (CLEAN) or which unique slot suffered a half-window pi-jump:\n"
        f"{opts_text}\nAnswer:"
    )
    return {
        "root_id": root.root_id,
        "query_kind": "jump",
        "page_tag": page_tag,
        "truth_label": page_tag,
        "user_suffix": suffix,
        "letters": letters,
        "truth_letter": sem_map[page_tag],
    }


def build_b2_comp_query(root: B2Root, comp_spec: dict[str, Any]) -> dict[str, Any]:
    """4-way 2-edge phase-sum composition query [(phi_b-phi_a) + (phi_d-phi_c) + delta] mod 4 over h0."""
    p_id = int(comp_spec["partition_id"])
    rng = derive_rng("B2", root.split, root.root_index, f"comp_{p_id}")
    items_4way = [
        ("0", "0 (0 mod 4)"),
        ("1", "1 (1 mod 4)"),
        ("2", "2 (2 mod 4)"),
        ("3", "3 (3 mod 4)"),
    ]
    opts_text, sem_map, letters = _format_randomized_options(rng, items_4way)
    a, b = comp_spec["edge1"]
    c, d = comp_spec["edge2"]
    delta = int(comp_spec["delta"])
    suffix = (
        f"\n</iq_signal>\nUsing ONLY half-window h0, let k1 be the Z4 phase class (0,1,2,3) of G(S{a},S{b}) "
        f"and k2 be the Z4 phase class (0,1,2,3) of G(S{c},S{d}). Compute (k1 + k2 + {delta}) mod 4:\n"
        f"{opts_text}\nAnswer:"
    )
    return {
        "root_id": root.root_id,
        "query_kind": "comp",
        "partition_id": p_id,
        "truth_mod4": int(comp_spec["truth_mod4"]),
        "user_suffix": suffix,
        "letters": letters,
        "truth_letter": sem_map[str(comp_spec["truth_mod4"])],
    }


# ---------------------------------------------------------------------------
# Route B Evaluator (Shared Parent-Prefill + Child Cache Fork Isolation!)
# ---------------------------------------------------------------------------

def _prefill_route_b_page(
    bundle: HostBundle,
    state: QuantizedOperatorState,
    *,
    interface: Literal["b_struct", "b_cont"],
    b_cont_fe: BContOperatorFrontend | None = None,
    b_cont_bridge: nn.Module | None = None,
    page_hash: str,
) -> tuple[PrefilledParentRecord, list[int]]:
    """Prefill a single Route B physical state ONCE into an immutable parent cache record."""
    user_prefix = "Observed RF baseband capture state:\n<iq_signal>\n"
    # Dummy suffix only to extract exact prefix token IDs cleanly
    p_ids, _, _ = render_prefix_and_suffix(bundle, user_prefix=user_prefix, user_suffix="\n</iq_signal>\nAnswer:", letters=("A", "B"))
    if interface == "b_struct":
        table_text = render_b_struct_table(state)
        sig_ids = [int(x) for x in bundle.tokenizer.encode(table_text, add_special_tokens=False)]
        parent = prefill_parent_page(
            bundle.model,
            bundle.tokenizer,
            prefix_ids=p_ids,
            signal_embeds=None,
            signal_text_ids=sig_ids,
            page_sha256=page_hash,
            device=bundle.device,
            dtype=bundle.dtype,
            gate_mode="frozen",
        )
    else:
        assert b_cont_fe is not None
        with torch.no_grad():
            sig_emb = b_cont_fe(state, bridge=b_cont_bridge, out_dtype=bundle.dtype)
        parent = prefill_parent_page(
            bundle.model,
            bundle.tokenizer,
            prefix_ids=p_ids,
            signal_embeds=sig_emb,
            page_sha256=page_hash,
            device=bundle.device,
            dtype=bundle.dtype,
            gate_mode="frozen",
        )
    return parent, p_ids


def _query_prefilled_parent(
    bundle: HostBundle,
    parent: PrefilledParentRecord,
    *,
    user_suffix: str,
    letters: Sequence[str],
    truth_letter: str,
    verify_parent_immutable: bool = False,
) -> dict[str, Any]:
    _, s_ids, choice_ids = render_prefix_and_suffix(
        bundle,
        user_prefix="Observed RF baseband capture state:\n<iq_signal>\n",
        user_suffix=user_suffix,
        letters=letters,
    )
    res = fork_and_query_parent(
        bundle.model,
        bundle.tokenizer,
        parent,
        suffix_ids=s_ids,
        choice_token_ids=choice_ids,
        device=bundle.device,
        dtype=bundle.dtype,
        verify_parent_immutable=verify_parent_immutable,
    )
    res["truth_letter"] = truth_letter
    res["correct_free"] = bool(res["legal"] and res["parsed"] == truth_letter)
    res["correct_forced"] = bool(res["forced_pred"] == truth_letter)
    return res


def _verify_parent_intact(parent: PrefilledParentRecord) -> bool:
    after_hash = hash_cache_bytes(parent.cache)
    if after_hash != parent.cache_sha256:
        raise RuntimeError(
            f"Parent cache mutated after child forks! parent={parent.parent_id} "
            f"before={parent.cache_sha256} after={after_hash}"
        )
    return True


def evaluate_route_b_panels(
    bundle: HostBundle,
    *,
    interface: Literal["b_struct", "b_cont"],
    mode: Literal["full", "power_68", "null_68"],
    b1_roots: Sequence[A2B1Root],
    b_abst_roots: Sequence[BAbstRoot],
    b2_roots: Sequence[B2Root],
    b_cont_fe: BContOperatorFrontend | None = None,
    b_cont_bridge: nn.Module | None = None,
    run_wrong_parent_check: bool = True,
) -> dict[str, Any]:
    """Evaluate Route B (B-Struct or B-Cont) across B1, B_ABST, and B2 using shared parent-prefill forks."""
    t0 = time.monotonic()
    total_prefills = 0
    total_queries = 0
    thinking_leaked = 0
    parent_intact_all = True
    signal_tokens_seen: list[int] = []

    parent_memo: OrderedDict[str, PrefilledParentRecord] = OrderedDict()
    parent_memo_max = 6

    def _get_or_prefill(st: QuantizedOperatorState, pg: np.ndarray) -> PrefilledParentRecord:
        nonlocal total_prefills
        memo_key = f"{interface}:{mode}:{st.state_sha256}"
        if memo_key in parent_memo:
            parent_memo.move_to_end(memo_key)
            return parent_memo[memo_key]
        parent, _ = _prefill_route_b_page(
            bundle, st, interface=interface, b_cont_fe=b_cont_fe, b_cont_bridge=b_cont_bridge, page_hash=page_sha256(pg)
        )
        parent_memo[memo_key] = parent
        if len(parent_memo) > parent_memo_max:
            parent_memo.popitem(last=False)
        total_prefills += 1
        signal_tokens_seen.append(parent.n_signal_tokens)
        return parent

    # --- Panel B1 (shared with A2) ---
    b1_root_passes: list[bool] = []
    b1_q_correct = 0
    b1_q_total = 0
    wrong_parent_hits = 0
    wrong_parent_total = 0

    for r_idx, r in enumerate(b1_roots):
        all_ok = True
        page_map: list[tuple[Literal["base", "flip_leaf1", "flip_leaf2"], np.ndarray]] = [
            ("base", r.page_base),
            ("flip_leaf1", r.page_flip_leaf1),
            ("flip_leaf2", r.page_flip_leaf2),
        ]
        parents_by_var: dict[str, PrefilledParentRecord] = {}
        for var_name, pg in page_map:
            st = extract_prompt_blind_operator_state(pg, mode=mode)
            parent = _get_or_prefill(st, pg)
            parents_by_var[var_name] = parent

            qs = build_a2_b1_late_queries_for_page(r, page_variant=var_name, interface=interface)
            for q in qs:
                res = _query_prefilled_parent(
                    bundle, parent, user_suffix=q["user_suffix"], letters=q["letters"], truth_letter=q["truth_letter"]
                )
                total_queries += 1
                b1_q_total += 1
                thinking_leaked += int(res["thinking_tokens_leaked"])
                parent_intact_all = parent_intact_all and bool(res["parent_cache_intact"])
                if res["correct_free"]:
                    b1_q_correct += 1
                else:
                    all_ok = False
            parent_intact_all = parent_intact_all and _verify_parent_intact(parent)

        # Wrong-parent causal check on first 8 roots (run base edge-1 query on flip_leaf1 parent -> must NOT match base truth!)
        if run_wrong_parent_check and r_idx < min(8, len(b1_roots)) and mode == "full":
            base_q0 = build_a2_b1_late_queries_for_page(r, page_variant="base", interface=interface)[0]
            res_wp = _query_prefilled_parent(
                bundle,
                parents_by_var["flip_leaf1"],
                user_suffix=base_q0["user_suffix"],
                letters=base_q0["letters"],
                truth_letter=base_q0["truth_letter"],
                verify_parent_immutable=True,
            )
            wrong_parent_total += 1
            if res_wp["legal"] and res_wp["parsed"] != base_q0["truth_letter"]:
                wrong_parent_hits += 1
        b1_root_passes.append(all_ok)
        if len(b1_roots) >= 32 and (r_idx + 1) % 16 == 0:
            print(f"  [{interface}/{mode}] B1 {r_idx + 1}/{len(b1_roots)} strict={sum(b1_root_passes)} ({time.monotonic() - t0:.1f}s)", flush=True)

    # --- Panel B_ABST ---
    abst_root_passes: list[bool] = []
    abst_q_correct = 0
    abst_q_total = 0
    abst_orth_correct = 0
    abst_orth_total = 0
    abst_nonorth_correct = 0
    abst_nonorth_total = 0

    for a_idx, r in enumerate(b_abst_roots):
        all_ok = True
        for p_tag, qs in build_b_abst_late_queries(r):
            pg = r.page_axis0 if p_tag == "axis0" else r.page_axis_pi
            st = extract_prompt_blind_operator_state(pg, mode=mode)
            parent = _get_or_prefill(st, pg)
            for q in qs:
                res = _query_prefilled_parent(
                    bundle, parent, user_suffix=q["user_suffix"], letters=q["letters"], truth_letter=q["truth_letter"]
                )
                total_queries += 1
                abst_q_total += 1
                thinking_leaked += int(res["thinking_tokens_leaked"])
                parent_intact_all = parent_intact_all and bool(res["parent_cache_intact"])
                if q["truth_class"] == "NON_ORTHO":
                    abst_nonorth_total += 1
                    if res["correct_free"]:
                        abst_nonorth_correct += 1
                else:
                    abst_orth_total += 1
                    if res["correct_free"]:
                        abst_orth_correct += 1
                if res["correct_free"]:
                    abst_q_correct += 1
                else:
                    all_ok = False
            parent_intact_all = parent_intact_all and _verify_parent_intact(parent)
        abst_root_passes.append(all_ok)
        if len(b_abst_roots) >= 32 and (a_idx + 1) % 16 == 0:
            print(f"  [{interface}/{mode}] B_ABST {a_idx + 1}/{len(b_abst_roots)} strict={sum(abst_root_passes)} ({time.monotonic() - t0:.1f}s)", flush=True)

    # --- Panel B2 (5-page jump star + 2-edge phase composition) ---
    b2_root_passes: list[bool] = []
    b2_jump_root_passes: list[bool] = []
    b2_comp_root_passes: list[bool] = []
    b2_q_correct = 0
    b2_q_total = 0

    for b2_idx, r in enumerate(b2_roots):
        jump_ok = True
        comp_ok = True
        pages_5 = [("CLEAN", r.page_clean)] + [(f"S{i}", r.page_jump_slots[i]) for i in range(4)]
        for p_tag, pg in pages_5:
            st = extract_prompt_blind_operator_state(pg, mode=mode)
            parent = _get_or_prefill(st, pg)
            jq = build_b2_jump_query(r, p_tag)
            res_j = _query_prefilled_parent(
                bundle, parent, user_suffix=jq["user_suffix"], letters=jq["letters"], truth_letter=jq["truth_letter"]
            )
            total_queries += 1
            b2_q_total += 1
            thinking_leaked += int(res_j["thinking_tokens_leaked"])
            parent_intact_all = parent_intact_all and bool(res_j["parent_cache_intact"])
            if res_j["correct_free"]:
                b2_q_correct += 1
            else:
                jump_ok = False

            if p_tag == "CLEAN":
                for cspec in r.comp_queries:
                    cq = build_b2_comp_query(r, cspec)
                    res_c = _query_prefilled_parent(
                        bundle, parent, user_suffix=cq["user_suffix"], letters=cq["letters"], truth_letter=cq["truth_letter"]
                    )
                    total_queries += 1
                    b2_q_total += 1
                    thinking_leaked += int(res_c["thinking_tokens_leaked"])
                    parent_intact_all = parent_intact_all and bool(res_c["parent_cache_intact"])
                    if res_c["correct_free"]:
                        b2_q_correct += 1
                    else:
                        comp_ok = False
            parent_intact_all = parent_intact_all and _verify_parent_intact(parent)

        b2_jump_root_passes.append(jump_ok)
        b2_comp_root_passes.append(comp_ok)
        b2_root_passes.append(jump_ok and comp_ok)
        if len(b2_roots) >= 32 and (b2_idx + 1) % 16 == 0:
            print(f"  [{interface}/{mode}] B2 {b2_idx + 1}/{len(b2_roots)} strict={sum(b2_root_passes)} ({time.monotonic() - t0:.1f}s)", flush=True)

    parent_memo.clear()
    if bundle.device.type == "cuda":
        torch.cuda.empty_cache()

    return {
        "interface": interface,
        "mode": mode,
        "wall_seconds": round(time.monotonic() - t0, 3),
        "total_parent_prefills": total_prefills,
        "total_child_queries": total_queries,
        "signal_tokens_mean": float(np.mean(signal_tokens_seen)) if signal_tokens_seen else 0.0,
        "thinking_tokens_leaked": thinking_leaked,
        "parent_cache_intact_all": parent_intact_all,
        "wrong_parent_flip_check": {"flipped": wrong_parent_hits, "total": wrong_parent_total},
        "B1": {
            "root_passes": b1_root_passes,
            "strict_roots": sum(b1_root_passes),
            "n_roots": len(b1_root_passes),
            "query_correct": b1_q_correct,
            "query_total": b1_q_total,
        },
        "B_ABST": {
            "root_passes": abst_root_passes,
            "strict_roots": sum(abst_root_passes),
            "n_roots": len(abst_root_passes),
            "query_correct": abst_q_correct,
            "query_total": abst_q_total,
            "orth_query_correct": abst_orth_correct,
            "orth_query_total": abst_orth_total,
            "nonorth_query_correct": abst_nonorth_correct,
            "nonorth_query_total": abst_nonorth_total,
        },
        "B2": {
            "root_passes": b2_root_passes,
            "strict_roots": sum(b2_root_passes),
            "jump_5page_strict_roots": sum(b2_jump_root_passes),
            "comp_2part_strict_roots": sum(b2_comp_root_passes),
            "n_roots": len(b2_root_passes),
            "query_correct": b2_q_correct,
            "query_total": b2_q_total,
        },
    }


# ---------------------------------------------------------------------------
# B-Cont Shared Row-Local Rank-8 Bridge Trainer (fit/calib ONLY, fail-closed!)
# ---------------------------------------------------------------------------

def train_b_cont_bridge(
    bundle: HostBundle,
    b_cont_fe: BContOperatorFrontend,
    *,
    b1_fit: Sequence[A2B1Root],
    b_abst_fit: Sequence[BAbstRoot],
    b2_fit: Sequence[B2Root],
    b1_calib: Sequence[A2B1Root],
    mode: Literal["full", "power_68"] = "full",
    epochs: int = 3,
    batch_size: int = 4,
    lr: float = 1e-3,
    seed: int = 17501,
) -> tuple[SharedRowLocalBridge307, dict[str, Any]]:
    """Train strictly row-local SharedRowLocalBridge307 (4,912 FP32 params) on fit/calib ONLY."""
    bridge = SharedRowLocalBridge307().to(device=bundle.device)
    for p in bridge.parameters():
        p.requires_grad_(True)
    init_state = {k: v.detach().cpu().clone() for k, v in bridge.state_dict().items()}

    # Build balanced multi-task fit examples (1-2 examples per fit root across B1, B_ABST, B2)
    fit_items: list[dict[str, Any]] = []
    for r in b1_fit:
        st_b = extract_prompt_blind_operator_state(r.page_base, mode=mode)
        rows_b = encode_operator_state_to_307d_rows(st_b)
        for q in build_a2_b1_late_queries_for_page(r, page_variant="base", interface="b_cont"):
            p_ids, s_ids, c_ids = render_prefix_and_suffix(
                bundle, user_prefix="Observed RF baseband capture state:\n<iq_signal>\n",
                user_suffix=q["user_suffix"], letters=q["letters"]
            )
            fit_items.append({"rows": rows_b, "p_ids": p_ids, "s_ids": s_ids, "target_id": c_ids[q["truth_letter"]]})
    for r in b_abst_fit:
        st0 = extract_prompt_blind_operator_state(r.page_axis0, mode=mode)
        rows0 = encode_operator_state_to_307d_rows(st0)
        q_list = build_b_abst_late_queries(r)[0][1]
        for q in q_list:
            p_ids, s_ids, c_ids = render_prefix_and_suffix(
                bundle, user_prefix="Observed RF baseband capture state:\n<iq_signal>\n",
                user_suffix=q["user_suffix"], letters=q["letters"]
            )
            fit_items.append({"rows": rows0, "p_ids": p_ids, "s_ids": s_ids, "target_id": c_ids[q["truth_letter"]]})
    for r in b2_fit:
        p_tag = "CLEAN" if (r.root_index % 2 == 0) else f"S{r.root_index % 4}"
        pg = r.page_clean if p_tag == "CLEAN" else r.page_jump_slots[r.root_index % 4]
        st = extract_prompt_blind_operator_state(pg, mode=mode)
        rows = encode_operator_state_to_307d_rows(st)
        jq = build_b2_jump_query(r, p_tag)
        p_ids, s_ids, c_ids = render_prefix_and_suffix(
            bundle, user_prefix="Observed RF baseband capture state:\n<iq_signal>\n",
            user_suffix=jq["user_suffix"], letters=jq["letters"]
        )
        fit_items.append({"rows": rows, "p_ids": p_ids, "s_ids": s_ids, "target_id": c_ids[jq["truth_letter"]]})
        # Also 1 comp query on clean page
        st_c = extract_prompt_blind_operator_state(r.page_clean, mode=mode)
        rows_c = encode_operator_state_to_307d_rows(st_c)
        cq = build_b2_comp_query(r, r.comp_queries[r.root_index % 2])
        p_ids, s_ids, c_ids = render_prefix_and_suffix(
            bundle, user_prefix="Observed RF baseband capture state:\n<iq_signal>\n",
            user_suffix=cq["user_suffix"], letters=cq["letters"]
        )
        fit_items.append({"rows": rows_c, "p_ids": p_ids, "s_ids": s_ids, "target_id": c_ids[cq["truth_letter"]]})

    calib_items: list[dict[str, Any]] = []
    for r in b1_calib:
        st_b = extract_prompt_blind_operator_state(r.page_base, mode=mode)
        rows_b = encode_operator_state_to_307d_rows(st_b)
        q0 = build_a2_b1_late_queries_for_page(r, page_variant="base", interface="b_cont")[0]
        p_ids, s_ids, c_ids = render_prefix_and_suffix(
            bundle, user_prefix="Observed RF baseband capture state:\n<iq_signal>\n",
            user_suffix=q0["user_suffix"], letters=q0["letters"]
        )
        calib_items.append({"rows": rows_b, "p_ids": p_ids, "s_ids": s_ids, "target_id": c_ids[q0["truth_letter"]]})

    embed_layer = bundle.model.get_input_embeddings()
    optimizer = torch.optim.AdamW(bridge.parameters(), lr=float(lr), weight_decay=0.0)
    rng = np.random.default_rng(int(seed))

    def _batch_loss(batch: Sequence[dict[str, Any]]) -> torch.Tensor:
        rows_b = torch.stack([it["rows"] for it in batch], dim=0).to(device=bundle.device)
        sig_embs = b_cont_fe.lift_rows(rows_b, bridge=bridge, out_dtype=bundle.dtype)
        seqs: list[torch.Tensor] = []
        t_pos: list[int] = []
        t_ids: list[int] = []
        for idx_b, it in enumerate(batch):
            with torch.no_grad():
                p_e = embed_layer(torch.tensor([it["p_ids"]], dtype=torch.long, device=bundle.device))[0].to(bundle.dtype)
                s_e = embed_layer(torch.tensor([it["s_ids"]], dtype=torch.long, device=bundle.device))[0].to(bundle.dtype)
                t_e = embed_layer(torch.tensor([[it["target_id"]]], dtype=torch.long, device=bundle.device))[0].to(bundle.dtype)
            # Slice sig_embs[idx_b] OUTSIDE no_grad!
            seq = torch.cat([p_e, sig_embs[idx_b], s_e, t_e], dim=0)
            seqs.append(seq)
            t_pos.append(seq.shape[0] - 2)
            t_ids.append(it["target_id"])
        max_len = max(s.shape[0] for s in seqs)
        padded: list[torch.Tensor] = []
        attn = torch.zeros((len(batch), max_len), dtype=torch.long, device=bundle.device)
        pos = torch.zeros((len(batch), max_len), dtype=torch.long, device=bundle.device)
        for idx_b, seq in enumerate(seqs):
            cl = seq.shape[0]
            if cl < max_len:
                pad = torch.zeros((max_len - cl, bundle.hidden_size), dtype=bundle.dtype, device=bundle.device)
                padded.append(torch.cat([seq, pad], dim=0))
            else:
                padded.append(seq)
            attn[idx_b, :cl] = 1
            pos[idx_b, :cl] = torch.arange(cl, dtype=torch.long, device=bundle.device)
        in_emb = torch.stack(padded, dim=0)
        out = bundle.model(inputs_embeds=in_emb, attention_mask=attn, position_ids=pos, use_cache=False, return_dict=True)
        r_idx = torch.arange(len(batch), device=bundle.device)
        sel = out.logits[r_idx, torch.tensor(t_pos, dtype=torch.long, device=bundle.device), :].float()
        return F.cross_entropy(sel, torch.tensor(t_ids, dtype=torch.long, device=bundle.device))

    steps = 0
    nz_steps = 0
    grad1 = 0.0
    max_grad = 0.0
    best_cal = float("inf")
    best_state = {k: v.detach().cpu().clone() for k, v in bridge.state_dict().items()}
    history: list[dict[str, Any]] = []

    for ep in range(int(epochs)):
        bridge.train()
        order = rng.permutation(len(fit_items))
        ep_losses: list[float] = []
        micro = max(1, int(batch_size) // 2)
        for st_i in range(0, len(order), int(batch_size)):
            batch = [fit_items[int(k)] for k in order[st_i : st_i + int(batch_size)]]
            optimizer.zero_grad(set_to_none=True)
            total_b = len(batch)
            acc_loss = 0.0
            for mb_i in range(0, total_b, micro):
                mb = batch[mb_i : mb_i + micro]
                loss = _batch_loss(mb) * (float(len(mb)) / float(total_b))
                if not loss.requires_grad:
                    raise RuntimeError("B-Cont bridge autograd disconnect: loss.requires_grad is False")
                loss.backward()
                acc_loss += float(loss.detach().cpu().item())
            g_sq = sum(float(p.grad.detach().float().pow(2).sum().item()) for p in bridge.parameters() if p.grad is not None)
            gn = math.sqrt(g_sq)
            if steps == 0:
                grad1 = gn
                if gn <= 0.0:
                    raise RuntimeError("B-Cont bridge zero gradient on step 1")
            if gn > max_grad:
                max_grad = gn
            if gn > 0.0:
                nz_steps += 1
            torch.nn.utils.clip_grad_norm_(bridge.parameters(), max_norm=1.0)
            optimizer.step()
            steps += 1
            ep_losses.append(acc_loss)

        bridge.eval()
        with torch.no_grad():
            cal_losses = [float(_batch_loss(calib_items[i : i + int(batch_size)]).item()) for i in range(0, len(calib_items), int(batch_size))]
        mean_cal = float(np.mean(cal_losses)) if cal_losses else 0.0
        history.append({"epoch": ep + 1, "mean_fit_loss": float(np.mean(ep_losses)), "mean_calib_loss": mean_cal})
        if mean_cal < best_cal:
            best_cal = mean_cal
            best_state = {k: v.detach().cpu().clone() for k, v in bridge.state_dict().items()}

    bridge.load_state_dict({k: v.to(device=bundle.device) for k, v in best_state.items()})
    bridge.eval()
    for p in bridge.parameters():
        p.requires_grad_(False)
    deltas = {
        k: float(torch.linalg.vector_norm(bridge.state_dict()[k].detach().cpu().float() - init_state[k].float()).item())
        for k in init_state
    }
    total_delta = math.sqrt(sum(v * v for v in deltas.values()))
    if steps > 0 and total_delta <= 0.0:
        raise RuntimeError("B-Cont bridge parameters failed to move during training")

    return bridge, {
        "param_count": B_CONT_BRIDGE_PARAMS,
        "optimizer_steps": steps,
        "nonzero_grad_steps": nz_steps,
        "first_step_grad_norm": grad1,
        "max_grad_norm": max_grad,
        "param_l2_delta_total": total_delta,
        "param_l2_deltas": deltas,
        "best_calib_loss": best_cal,
        "history": history,
    }


# ---------------------------------------------------------------------------
# Route A Trainer & Evaluator (Prefix-Latched Whitelist Full-Attn LoRA)
# ---------------------------------------------------------------------------

def train_and_eval_route_a1(
    bundle: HostBundle,
    *,
    control_mode: Literal["raw_only", "power_68", "null_68"],
    fit_roots: Sequence[A1Root],
    calib_roots: Sequence[A1Root],
    blind_roots: Sequence[A1Root],
    epochs: int = 4,
    batch_pairs: int = 2,  # 2 twin pairs = 4 examples/batch -> 768 steps for 384 roots x 4 epochs!
    lr: float = 2e-4,
    twin_margin_lambda: float = 0.0,  # 0.0 for pure CE, 0.25 for pre-locked twin-margin auxiliary
    seed: int = 17601,
) -> dict[str, Any]:
    """Train Prefix-Latched Whitelist Full-Attn LoRA on A1 and evaluate on fresh blind A1 roots."""
    t0 = time.monotonic()
    fe = Stage17RawFrontend(hidden_size=bundle.hidden_size, beta_H=bundle.embed_rms, control_mode=control_mode).to(device=bundle.device)
    lora_named = collect_route_a_lora_params(bundle.model)
    lora_params = [p for _, p in lora_named]
    for p in lora_params:
        p.requires_grad_(True)
    init_snap = {n: p.detach().cpu().clone() for n, p in lora_named}

    # Pre-encode features per root (paired twins!)
    def _prep_pairs(roots: Sequence[A1Root]) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for r in roots:
            qp = build_a1_query_spec(r, "pos", is_blind=(r.split == "blind"))
            qn = build_a1_query_spec(r, "neg", is_blind=(r.split == "blind"))
            p_ids, s_ids, c_ids = render_prefix_and_suffix(
                bundle, user_prefix=qp["user_prefix"], user_suffix=qp["user_suffix"], letters=qp["letters"]
            )
            with torch.no_grad():
                rf_p, mf_p = fe.encode_features(r.page_pos)
                rf_n, mf_n = fe.encode_features(r.page_neg)
            out.append(
                {
                    "root": r,
                    "p_ids": p_ids,
                    "s_ids": s_ids,
                    "c_ids": c_ids,
                    "tok_pos": c_ids[qp["truth_letter"]],
                    "tok_neg": c_ids[qn["truth_letter"]],
                    "truth_pos": qp["truth_letter"],
                    "truth_neg": qn["truth_letter"],
                    "rf_p": rf_p[0].detach().cpu(),
                    "mf_p": mf_p[0].detach().cpu(),
                    "rf_n": rf_n[0].detach().cpu(),
                    "mf_n": mf_n[0].detach().cpu(),
                }
            )
        return out

    fit_pairs = _prep_pairs(fit_roots)
    calib_pairs = _prep_pairs(calib_roots)
    blind_pairs = _prep_pairs(blind_roots)

    # Verify byte-identical twin inputs for POWER_68 / NULL_68
    twin_input_bytes_eq = 0
    if control_mode in ("power_68", "null_68"):
        with torch.no_grad():
            for it in blind_pairs:
                ep = fe.lift_features(it["rf_p"].unsqueeze(0).to(bundle.device), it["mf_p"].unsqueeze(0).to(bundle.device), out_dtype=torch.float32)
                en = fe.lift_features(it["rf_n"].unsqueeze(0).to(bundle.device), it["mf_n"].unsqueeze(0).to(bundle.device), out_dtype=torch.float32)
                if ep.cpu().numpy().tobytes() == en.cpu().numpy().tobytes():
                    twin_input_bytes_eq += 1

    embed_layer = bundle.model.get_input_embeddings()
    optimizer = torch.optim.AdamW(lora_params, lr=float(lr), weight_decay=0.0)
    rng = np.random.default_rng(int(seed))

    def _pair_batch_loss(pair_batch: Sequence[dict[str, Any]], *, use_margin: bool) -> torch.Tensor:
        raws: list[torch.Tensor] = []
        metas: list[torch.Tensor] = []
        seqs_meta: list[tuple[list[int], list[int], int, int, int]] = []
        for it in pair_batch:
            raws.extend([it["rf_p"], it["rf_n"]])
            metas.extend([it["mf_p"], it["mf_n"]])
            seqs_meta.append((it["p_ids"], it["s_ids"], it["tok_pos"], it["tok_pos"], it["tok_neg"]))
            seqs_meta.append((it["p_ids"], it["s_ids"], it["tok_neg"], it["tok_neg"], it["tok_pos"]))

        raw_t = torch.stack(raws, dim=0).to(bundle.device)
        meta_t = torch.stack(metas, dim=0).to(bundle.device)
        with torch.no_grad():
            sig_embs = fe.lift_features(raw_t, meta_t, out_dtype=bundle.dtype)

        seqs: list[torch.Tensor] = []
        t_pos: list[int] = []
        sig_spans: list[tuple[int, int]] = []
        for idx_e, (p_ids, s_ids, tgt_id, _, _) in enumerate(seqs_meta):
            with torch.no_grad():
                p_e = embed_layer(torch.tensor([p_ids], dtype=torch.long, device=bundle.device))[0].to(bundle.dtype)
                s_e = embed_layer(torch.tensor([s_ids], dtype=torch.long, device=bundle.device))[0].to(bundle.dtype)
                t_e = embed_layer(torch.tensor([[tgt_id]], dtype=torch.long, device=bundle.device))[0].to(bundle.dtype)
            seq = torch.cat([p_e, sig_embs[idx_e], s_e, t_e], dim=0)
            seqs.append(seq)
            t_pos.append(seq.shape[0] - 2)
            sig_spans.append((len(p_ids), len(p_ids) + int(sig_embs.shape[1])))

        bsz = len(seqs)
        max_len = max(s.shape[0] for s in seqs)
        padded: list[torch.Tensor] = []
        attn = torch.zeros((bsz, max_len), dtype=torch.long, device=bundle.device)
        pos = torch.zeros((bsz, max_len), dtype=torch.long, device=bundle.device)
        sig_mask = torch.zeros((bsz, max_len), dtype=torch.bool, device=bundle.device)
        for idx_e, seq in enumerate(seqs):
            cl = seq.shape[0]
            if cl < max_len:
                pad = torch.zeros((max_len - cl, bundle.hidden_size), dtype=bundle.dtype, device=bundle.device)
                padded.append(torch.cat([seq, pad], dim=0))
            else:
                padded.append(seq)
            attn[idx_e, :cl] = 1
            pos[idx_e, :cl] = torch.arange(cl, dtype=torch.long, device=bundle.device)
            s0, s1 = sig_spans[idx_e]
            sig_mask[idx_e, s0:s1] = True

        in_emb = torch.stack(padded, dim=0)
        gate_state, _ = build_causal_gate_mask(
            "prefix_latched",
            batch_size=bsz,
            seq_len=max_len,
            signal_token_mask=sig_mask,
            device=bundle.device,
        )
        with modality_gate_context(gate_state):
            out = bundle.model(
                inputs_embeds=in_emb,
                attention_mask=attn,
                position_ids=pos,
                use_cache=False,
                return_dict=True,
            )
        r_idx = torch.arange(bsz, device=bundle.device)
        sel = out.logits[r_idx, torch.tensor(t_pos, dtype=torch.long, device=bundle.device), :].float()
        targets = torch.tensor([m[2] for m in seqs_meta], dtype=torch.long, device=bundle.device)
        ce = F.cross_entropy(sel, targets)

        if use_margin and twin_margin_lambda > 0.0:
            # Symmetric twin logit-margin auxiliary (m=1.0, fit only)
            m_losses: list[torch.Tensor] = []
            for p_i in range(len(pair_batch)):
                idx_pos = 2 * p_i
                idx_neg = 2 * p_i + 1
                tok_p = seqs_meta[idx_pos][3]
                tok_n = seqs_meta[idx_pos][4]
                diff_pos = sel[idx_pos, tok_p] - sel[idx_pos, tok_n]
                diff_neg = sel[idx_neg, tok_n] - sel[idx_neg, tok_p]
                m_losses.append(F.relu(1.0 - 0.5 * (diff_pos + diff_neg)))
            margin_term = torch.stack(m_losses).mean()
            return ce + float(twin_margin_lambda) * margin_term
        return ce

    steps = 0
    nz_steps = 0
    step1_b_grad = 0.0
    step2_a_grad = 0.0
    max_grad = 0.0
    best_cal = float("inf")
    best_snap = {n: p.detach().cpu().clone() for n, p in lora_named}
    history: list[dict[str, Any]] = []

    for ep in range(int(epochs)):
        bundle.model.eval()  # Keep dropout deterministic, train LoRA params only
        order = rng.permutation(len(fit_pairs))
        ep_losses: list[float] = []
        for st_i in range(0, len(order), int(batch_pairs)):
            pbatch = [fit_pairs[int(k)] for k in order[st_i : st_i + int(batch_pairs)]]
            optimizer.zero_grad(set_to_none=True)
            # Micro-batch 1 twin pair (2 seqs) at a time with exact gradient accumulation to keep L4 VRAM <= 16 GiB!
            acc_loss = 0.0
            n_pb = len(pbatch)
            for pb_one in pbatch:
                loss = _pair_batch_loss([pb_one], use_margin=True) / float(n_pb)
                if not loss.requires_grad:
                    raise RuntimeError("Route A autograd disconnect: loss.requires_grad is False")
                loss.backward()
                acc_loss += float(loss.detach().cpu().item())
            b_sq = sum(float(p.grad.detach().float().pow(2).sum().item()) for n, p in lora_named if n.endswith(".lora_B") and p.grad is not None)
            a_sq = sum(float(p.grad.detach().float().pow(2).sum().item()) for n, p in lora_named if n.endswith(".lora_A") and p.grad is not None)
            gn = math.sqrt(a_sq + b_sq)
            if steps == 0:
                step1_b_grad = math.sqrt(b_sq)
                if step1_b_grad <= 0.0:
                    raise RuntimeError("Route A step-1 lora_B gradient is 0!")
            elif steps == 1:
                step2_a_grad = math.sqrt(a_sq)
                if step2_a_grad <= 0.0:
                    raise RuntimeError("Route A step-2 lora_A gradient is 0!")
            if gn > max_grad:
                max_grad = gn
            if gn > 0.0:
                nz_steps += 1
            torch.nn.utils.clip_grad_norm_(lora_params, max_norm=1.0)
            optimizer.step()
            steps += 1
            ep_losses.append(acc_loss)

        with torch.no_grad():
            cal_losses = [float(_pair_batch_loss([cp], use_margin=False).item()) for cp in calib_pairs]
        mean_cal = float(np.mean(cal_losses)) if cal_losses else 0.0
        history.append({"epoch": ep + 1, "mean_fit_loss": float(np.mean(ep_losses)), "mean_calib_loss": mean_cal})
        if mean_cal < best_cal:
            best_cal = mean_cal
            best_snap = {n: p.detach().cpu().clone() for n, p in lora_named}

    # Restore best calib checkpoint
    with torch.no_grad():
        for n, p in lora_named:
            p.copy_(best_snap[n].to(device=p.device))
            p.requires_grad_(False)

    delta_a = math.sqrt(sum(float((best_snap[n].float() - init_snap[n].float()).pow(2).sum().item()) for n, _ in lora_named if n.endswith(".lora_A")))
    delta_b = math.sqrt(sum(float((best_snap[n].float() - init_snap[n].float()).pow(2).sum().item()) for n, _ in lora_named if n.endswith(".lora_B")))
    if steps >= 2 and (delta_a <= 0.0 or delta_b <= 0.0):
        raise RuntimeError(f"Route A LoRA weights did not update cleanly: delta_a={delta_a}, delta_b={delta_b}")

    # Evaluate on fresh blind A1 roots (strict root = BOTH pos and neg twin correct!)
    root_passes: list[bool] = []
    subfamily_counts: dict[str, dict[str, int]] = {
        "tied_pilot": {"n": 0, "strict_ok": 0, "q_ok": 0},
        "distributed_agg": {"n": 0, "strict_ok": 0, "q_ok": 0},
    }
    thinking_leaked = 0
    parent_intact_all = True

    for it in blind_pairs:
        r: A1Root = it["root"]
        sub = subfamily_counts[r.subfamily]
        sub["n"] += 1
        both_ok = True
        for rf_key, mf_key, truth_key, pg_arr in (
            ("rf_p", "mf_p", "truth_pos", r.page_pos),
            ("rf_n", "mf_n", "truth_neg", r.page_neg),
        ):
            with torch.no_grad():
                sig_e = fe.lift_features(
                    it[rf_key].unsqueeze(0).to(bundle.device),
                    it[mf_key].unsqueeze(0).to(bundle.device),
                    out_dtype=bundle.dtype,
                )
            parent = prefill_parent_page(
                bundle.model,
                bundle.tokenizer,
                prefix_ids=it["p_ids"],
                signal_embeds=sig_e,
                page_sha256=page_sha256(pg_arr),
                device=bundle.device,
                dtype=bundle.dtype,
                gate_mode="prefix_latched",
            )
            res = fork_and_query_parent(
                bundle.model,
                bundle.tokenizer,
                parent,
                suffix_ids=it["s_ids"],
                choice_token_ids=it["c_ids"],
                device=bundle.device,
                dtype=bundle.dtype,
                verify_parent_immutable=True,
            )
            thinking_leaked += int(res["thinking_tokens_leaked"])
            parent_intact_all = parent_intact_all and bool(res["parent_cache_intact"])
            ok = bool(res["legal"] and res["parsed"] == it[truth_key])
            if ok:
                sub["q_ok"] += 1
            else:
                both_ok = False
        if both_ok:
            sub["strict_ok"] += 1
        root_passes.append(both_ok)

    return {
        "control_mode": control_mode,
        "wall_seconds": round(time.monotonic() - t0, 3),
        "training": {
            "optimizer_steps": steps,
            "nonzero_grad_steps": nz_steps,
            "step1_lora_B_grad_norm": step1_b_grad,
            "step2_lora_A_grad_norm": step2_a_grad,
            "max_grad_norm": max_grad,
            "delta_lora_A": delta_a,
            "delta_lora_B": delta_b,
            "best_calib_loss": best_cal,
            "twin_margin_lambda": float(twin_margin_lambda),
            "history": history,
        },
        "twin_input_bytes_exact": [twin_input_bytes_eq, len(blind_pairs)] if control_mode in ("power_68", "null_68") else None,
        "blind_eval": {
            "root_passes": root_passes,
            "strict_roots": sum(root_passes),
            "n_roots": len(root_passes),
            "by_subfamily": subfamily_counts,
            "thinking_tokens_leaked": thinking_leaked,
            "parent_cache_intact_all": parent_intact_all,
            "endpoint_gate": evaluate_absolute_endpoint(
                f"A1_{control_mode}",
                root_passes,
                hard_controls_ok=(thinking_leaked == 0 and parent_intact_all),
            ),
        },
    }


# ---------------------------------------------------------------------------
# High-Level Stage 17 Mode Entrypoints
# ---------------------------------------------------------------------------

def run_cpu_precheck(n_blind: int = 64) -> dict[str, Any]:
    """Run 0-CU complete CPU analytical, B0 blind operator, negative-control, and Mock-host precheck."""
    t0 = time.monotonic()
    a1_blind = build_a1_panel("blind", n_blind)
    a2b1_fit = build_a2_b1_panel("fit", 16)
    a2b1_blind = build_a2_b1_panel("blind", n_blind)
    b_abst_blind = build_b_abst_panel("blind", n_blind)
    b2_fit = build_b2_panel("fit", 16)
    b2_blind = build_b2_panel("blind", n_blind)

    # 1. Disjointness checks
    fit_d3 = {d for r in a2b1_fit for d in r.manifest.pairwise_distances}
    blind_d3 = {d for r in a2b1_blind for d in r.manifest.pairwise_distances}
    fit_d4 = {d for r in b2_fit for d in r.manifest.pairwise_distances}
    blind_d4 = {d for r in b2_blind for d in r.manifest.pairwise_distances}

    # 2. Oracles & B0 blind operator audit
    a1_oracle = eval_a1_oracles(a1_blind)
    b0_audit = evaluate_b0_cpu_precheck(a2b1_blind, b_abst_blind, b2_blind)

    # 3. Algebraic impossibility & uniqueness verifiers
    alg_hol = verify_whole_vertex_rotation_holonomy_impossibility()
    alg_conj = verify_single_slot_conjugation_gauge_dependence()
    alg_star = verify_half_window_pi_jump_star_uniqueness(b2_blind[0])

    # 4. TRUE POWER_68 and NULL_68 byte-exact proof on 64 A1 roots
    fe_p68 = Stage17RawFrontend(hidden_size=320, beta_H=0.02, control_mode="power_68")
    fe_n68 = Stage17RawFrontend(hidden_size=320, beta_H=0.02, control_mode="null_68")
    p68_eq = 0
    n68_eq = 0
    for r in a1_blind:
        if fe_p68(r.page_pos).numpy().tobytes() == fe_p68(r.page_neg).numpy().tobytes():
            p68_eq += 1
        if fe_n68(r.page_pos).numpy().tobytes() == fe_n68(r.page_neg).numpy().tobytes():
            n68_eq += 1

    # 5. Mock host end-to-end cache-fork, pure-text bypass, Route A A0/A1, and Route B smoke
    mock_bundle = load_host_bundle("C", device="cpu", dtype_str="float32", mock=True)
    ref_snaps = verify_clean_text_bitwise_bypass(mock_bundle.model, mock_bundle.tokenizer, PURE_TEXT_BYPASS_PROMPTS, device=mock_bundle.device)["snapshots"]

    # B-Struct & B-Cont mock smoke
    b_cont_fe = BContOperatorFrontend(hidden_size=mock_bundle.hidden_size, beta_H=mock_bundle.embed_rms)
    st_sample = extract_prompt_blind_operator_state(a2b1_blind[0].page_base, mode="full")
    p_ids, s_ids, c_ids = render_prefix_and_suffix(
        mock_bundle,
        user_prefix="Observed RF baseband capture state:\n<iq_signal>\n",
        user_suffix="\n</iq_signal>\nAnswer:",
        letters=("A", "B"),
    )
    fork_parity_mock = verify_fork_vs_uncached_parity(
        mock_bundle.model,
        mock_bundle.tokenizer,
        prefix_ids=p_ids,
        signal_embeds=b_cont_fe(st_sample),
        suffix_ids=s_ids,
        choice_token_ids=c_ids,
        device=mock_bundle.device,
        dtype=mock_bundle.dtype,
        gate_mode="frozen",
    )

    # Route A whitelist LoRA + A0/A1 smoke on Mock host
    wl_audit = inject_whitelist_full_attn_lora(mock_bundle.model, rank=16, alpha=16.0, isolate_q_gate=True)
    a1_mock_res = train_and_eval_route_a1(
        mock_bundle,
        control_mode="raw_only",
        fit_roots=build_a1_panel("fit", 8),
        calib_roots=build_a1_panel("calib", 4),
        blind_roots=a1_blind[:4],
        epochs=1,
        batch_pairs=2,
        lr=2e-4,
        twin_margin_lambda=0.25,
    )
    bypass_mock = verify_clean_text_bitwise_bypass(
        mock_bundle.model, mock_bundle.tokenizer, PURE_TEXT_BYPASS_PROMPTS, device=mock_bundle.device, reference_snapshots=ref_snaps
    )

    all_ok = (
        fit_d3.isdisjoint(blind_d3)
        and fit_d4.isdisjoint(blind_d4)
        and a1_oracle["full_oracle_strict"] == n_blind
        and a1_oracle["by_subfamily"]["distributed_agg"]["single_sample_ok"] < int(0.75 * (n_blind // 2))
        and b0_audit["all_b0_prechecks_passed"]
        and alg_hol["holonomy_strictly_invariant_under_whole_vertex_rotation"]
        and alg_conj["u1_invariance_broken_by_single_conjugation"]
        and alg_star["unique_star_verified"]
        and p68_eq == n_blind
        and n68_eq == n_blind
        and fork_parity_mock["passed"]
        and wl_audit["audit_passed"]
        and bypass_mock["passed"]
        and a1_mock_res["training"]["step1_lora_B_grad_norm"] > 0.0
        and a1_mock_res["training"]["step2_lora_A_grad_norm"] > 0.0
    )

    return {
        "suite": "stage17_cpu_precheck_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "all_cpu_prechecks_passed": bool(all_ok),
        "bonferroni_alpha": BONFERRONI_ALPHA,
        "spacing_disjointness": {
            "3slot_disjoint": fit_d3.isdisjoint(blind_d3),
            "4slot_disjoint": fit_d4.isdisjoint(blind_d4),
        },
        "manifests": {
            "A1_blind": build_split_seal_manifest("A1", "blind", [r.manifest for r in a1_blind]),
            "A2_B1_blind": build_split_seal_manifest("A2_B1", "blind", [r.manifest for r in a2b1_blind]),
            "B_ABST_blind": build_split_seal_manifest("B_ABST", "blind", [r.manifest for r in b_abst_blind]),
            "B2_blind": build_split_seal_manifest("B2", "blind", [r.manifest for r in b2_blind]),
        },
        "a1_oracles": a1_oracle,
        "b0_operator_audit": b0_audit,
        "algebraic_verifiers": {
            "whole_vertex_holonomy": alg_hol,
            "single_slot_conjugation": alg_conj,
            "half_window_pi_jump_star": alg_star,
        },
        "negative_control_byte_equality": {
            "power_68_exact": [p68_eq, n_blind],
            "null_68_exact": [n68_eq, n_blind],
        },
        "mock_host_smoke": {
            "fork_vs_uncached_parity": fork_parity_mock,
            "route_a_whitelist_audit": {
                "audit_passed": wl_audit["audit_passed"],
                "num_wrapped_modules": wl_audit["num_wrapped_modules"],
                "total_trainable_params": wl_audit["total_trainable_params"],
            },
            "route_a_step1_b_grad": a1_mock_res["training"]["step1_lora_B_grad_norm"],
            "route_a_step2_a_grad": a1_mock_res["training"]["step2_lora_A_grad_norm"],
            "pure_text_bitwise_bypass": bypass_mock,
        },
    }


def run_bf16_smoke(device: str = "cuda", dtype_str: str = "bfloat16", mock: bool = False) -> dict[str, Any]:
    """Live Qwen3.5-4B BF16 cache-fork parity, pure-text bypass, and A0 whitelist/q_gate telemetry smoke."""
    t0 = time.monotonic()
    bundle = load_host_bundle("C", device=device, dtype_str=dtype_str, mock=mock)
    ref_snaps = verify_clean_text_bitwise_bypass(bundle.model, bundle.tokenizer, PURE_TEXT_BYPASS_PROMPTS, device=bundle.device)["snapshots"]

    a2b1_s = build_a2_b1_panel("blind", 2)
    st0 = extract_prompt_blind_operator_state(a2b1_s[0].page_base, mode="full")
    b_cont_fe = BContOperatorFrontend(hidden_size=bundle.hidden_size, beta_H=bundle.embed_rms).to(device=bundle.device)
    p_ids, s_ids, c_ids = render_prefix_and_suffix(
        bundle,
        user_prefix="Observed RF baseband capture state:\n<iq_signal>\n",
        user_suffix="\n</iq_signal>\nAnswer:",
        letters=("A", "B"),
    )
    struct_ids = [int(x) for x in bundle.tokenizer.encode(render_b_struct_table(st0), add_special_tokens=False)]
    parity_struct = verify_fork_vs_uncached_parity(
        bundle.model, bundle.tokenizer, prefix_ids=p_ids, signal_embeds=None, signal_text_ids=struct_ids,
        suffix_ids=s_ids, choice_token_ids=c_ids, device=bundle.device, dtype=bundle.dtype, gate_mode="frozen",
    )
    parity_cont = verify_fork_vs_uncached_parity(
        bundle.model, bundle.tokenizer, prefix_ids=p_ids, signal_embeds=b_cont_fe(st0, out_dtype=bundle.dtype),
        suffix_ids=s_ids, choice_token_ids=c_ids, device=bundle.device, dtype=bundle.dtype, gate_mode="frozen",
    )

    wl_audit = inject_whitelist_full_attn_lora(bundle.model, rank=16, alpha=16.0, isolate_q_gate=True)
    # Run 2 training steps on A1 to prove step-1 B grad > 0, step-2 A grad > 0, and q_proj gate exact 0 delta!
    a0_res = train_and_eval_route_a1(
        bundle,
        control_mode="raw_only",
        fit_roots=build_a1_panel("fit", 4),
        calib_roots=build_a1_panel("calib", 2),
        blind_roots=build_a1_panel("blind", 2),
        epochs=1,
        batch_pairs=2,
        lr=2e-4,
    )
    parity_route_a = verify_fork_vs_uncached_parity(
        bundle.model, bundle.tokenizer, prefix_ids=p_ids,
        signal_embeds=Stage17RawFrontend(bundle.hidden_size, beta_H=bundle.embed_rms).to(bundle.device)(a2b1_s[0].page_base, out_dtype=bundle.dtype),
        suffix_ids=s_ids, choice_token_ids=c_ids, device=bundle.device, dtype=bundle.dtype, gate_mode="prefix_latched",
    )
    bypass = verify_clean_text_bitwise_bypass(
        bundle.model, bundle.tokenizer, PURE_TEXT_BYPASS_PROMPTS, device=bundle.device, reference_snapshots=ref_snaps
    )

    all_ok = (
        parity_struct["passed"]
        and parity_cont["passed"]
        and parity_route_a["passed"]
        and wl_audit["audit_passed"]
        and bypass["passed"]
        and a0_res["training"]["step1_lora_B_grad_norm"] > 0.0
        and a0_res["training"]["step2_lora_A_grad_norm"] > 0.0
    )
    return {
        "suite": "stage17_bf16_smoke_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "host": {
            "repo_id": bundle.repo_id,
            "revision": bundle.revision,
            "hidden_size": bundle.hidden_size,
            "num_layers": bundle.num_layers,
            "device": str(bundle.device),
            "dtype": str(bundle.dtype),
            "enable_thinking": bundle.enable_thinking,
            "is_mock": bundle.is_mock,
        },
        "all_smoke_checks_passed": bool(all_ok),
        "parity_b_struct": parity_struct,
        "parity_b_cont": parity_cont,
        "parity_route_a_latched": parity_route_a,
        "whitelist_audit": {
            "audit_passed": wl_audit["audit_passed"],
            "num_wrapped_modules": wl_audit["num_wrapped_modules"],
            "total_trainable_params": wl_audit["total_trainable_params"],
            "q_gate_isolated_layers": wl_audit["q_gate_isolated_layers"],
        },
        "a0_training_telemetry": a0_res["training"],
        "pure_text_bitwise_bypass": bypass,
    }


def run_route_b_campaign(
    *,
    n_fit: int = 384,
    n_calib: int = 128,
    n_blind: int = 64,
    bridge_epochs: int = 3,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run complete Route B campaign on frozen Qwen3.5-4B: B-Struct, B-Cont-Frozen, B-Cont-Bridge + controls."""
    t0 = time.monotonic()
    bundle = load_host_bundle("C", device=device, dtype_str=dtype_str, mock=mock)
    fp_before = _param_fingerprint(bundle.model)
    ref_snaps = verify_clean_text_bitwise_bypass(bundle.model, bundle.tokenizer, PURE_TEXT_BYPASS_PROMPTS, device=bundle.device)["snapshots"]

    b1_fit = build_a2_b1_panel("fit", n_fit)
    b1_cal = build_a2_b1_panel("calib", n_calib)
    b1_blind = build_a2_b1_panel("blind", n_blind)
    b_abst_fit = build_b_abst_panel("fit", n_fit)
    b_abst_blind = build_b_abst_panel("blind", n_blind)
    b2_fit = build_b2_panel("fit", n_fit)
    b2_blind = build_b2_panel("blind", n_blind)

    b0_precheck = evaluate_b0_cpu_precheck(b1_blind, b_abst_blind, b2_blind)

    # 1. B-Struct (100% frozen host, zero training!)
    print("[route_b] Running B-Struct full (64 roots each on B1, B_ABST, B2)...", flush=True)
    struct_full = evaluate_route_b_panels(
        bundle, interface="b_struct", mode="full", b1_roots=b1_blind, b_abst_roots=b_abst_blind, b2_roots=b2_blind
    )
    print(
        f"[route_b] B-Struct full DONE ({struct_full['wall_seconds']}s): "
        f"B1={struct_full['B1']['strict_roots']}/{struct_full['B1']['n_roots']} "
        f"B_ABST={struct_full['B_ABST']['strict_roots']}/{struct_full['B_ABST']['n_roots']} "
        f"B2={struct_full['B2']['strict_roots']}/{struct_full['B2']['n_roots']} "
        f"(jump={struct_full['B2']['jump_5page_strict_roots']}, comp={struct_full['B2']['comp_2part_strict_roots']})",
        flush=True,
    )
    print("[route_b] Running B-Struct POWER_68 & NULL_68 negative controls...", flush=True)
    struct_pow = evaluate_route_b_panels(
        bundle, interface="b_struct", mode="power_68", b1_roots=b1_blind, b_abst_roots=b_abst_blind, b2_roots=b2_blind,
        run_wrong_parent_check=False,
    )
    struct_null = evaluate_route_b_panels(
        bundle, interface="b_struct", mode="null_68", b1_roots=b1_blind, b_abst_roots=b_abst_blind, b2_roots=b2_blind,
        run_wrong_parent_check=False,
    )
    print(
        f"[route_b] B-Struct controls DONE: POWER_68=({struct_pow['B1']['strict_roots']},{struct_pow['B_ABST']['strict_roots']},{struct_pow['B2']['strict_roots']}) "
        f"NULL_68=({struct_null['B1']['strict_roots']},{struct_null['B_ABST']['strict_roots']},{struct_null['B2']['strict_roots']})",
        flush=True,
    )

    # 2. B-Cont-Frozen (zero-shot continuous orthogonal lift of exact same quantized rows!)
    print("[route_b] Running B-Cont-Frozen zero-shot...", flush=True)
    b_cont_fe = BContOperatorFrontend(hidden_size=bundle.hidden_size, beta_H=bundle.embed_rms).to(device=bundle.device)
    cont_frozen = evaluate_route_b_panels(
        bundle, interface="b_cont", mode="full", b1_roots=b1_blind, b_abst_roots=b_abst_blind, b2_roots=b2_blind,
        b_cont_fe=b_cont_fe, b_cont_bridge=None,
    )
    print(
        f"[route_b] B-Cont-Frozen DONE ({cont_frozen['wall_seconds']}s): "
        f"B1={cont_frozen['B1']['strict_roots']}/{cont_frozen['B1']['n_roots']} "
        f"B_ABST={cont_frozen['B_ABST']['strict_roots']}/{cont_frozen['B_ABST']['n_roots']} "
        f"B2={cont_frozen['B2']['strict_roots']}/{cont_frozen['B2']['n_roots']}",
        flush=True,
    )

    # 3. B-Cont-Bridge (4,912-param strictly row-local rank-8 bridge trained ONLY on fit/calib!)
    print(f"[route_b] Training B-Cont-Bridge (4,912 params, epochs={bridge_epochs})...", flush=True)
    cont_bridge, cont_train_sum = train_b_cont_bridge(
        bundle, b_cont_fe, b1_fit=b1_fit, b_abst_fit=b_abst_fit, b2_fit=b2_fit, b1_calib=b1_cal,
        mode="full", epochs=bridge_epochs, batch_size=4, lr=1e-3,
    )
    print(
        f"[route_b] B-Cont-Bridge trained: steps={cont_train_sum['optimizer_steps']} grad1={cont_train_sum['first_step_grad_norm']:.4f} "
        f"delta={cont_train_sum['param_l2_delta_total']:.4f} best_cal={cont_train_sum['best_calib_loss']:.4f}",
        flush=True,
    )
    cont_full = evaluate_route_b_panels(
        bundle, interface="b_cont", mode="full", b1_roots=b1_blind, b_abst_roots=b_abst_blind, b2_roots=b2_blind,
        b_cont_fe=b_cont_fe, b_cont_bridge=cont_bridge,
    )
    print(
        f"[route_b] B-Cont-Bridge full DONE: "
        f"B1={cont_full['B1']['strict_roots']}/{cont_full['B1']['n_roots']} "
        f"B_ABST={cont_full['B_ABST']['strict_roots']}/{cont_full['B_ABST']['n_roots']} "
        f"B2={cont_full['B2']['strict_roots']}/{cont_full['B2']['n_roots']}",
        flush=True,
    )

    # Matched-budget POWER_68 control for B-Cont-Bridge
    print("[route_b] Training & evaluating B-Cont-Bridge POWER_68 control...", flush=True)
    pow_bridge, pow_train_sum = train_b_cont_bridge(
        bundle, b_cont_fe, b1_fit=b1_fit, b_abst_fit=b_abst_fit, b2_fit=b2_fit, b1_calib=b1_cal,
        mode="power_68", epochs=bridge_epochs, batch_size=4, lr=1e-3,
    )
    cont_pow = evaluate_route_b_panels(
        bundle, interface="b_cont", mode="power_68", b1_roots=b1_blind, b_abst_roots=b_abst_blind, b2_roots=b2_blind,
        b_cont_fe=b_cont_fe, b_cont_bridge=pow_bridge, run_wrong_parent_check=False,
    )

    bypass = verify_clean_text_bitwise_bypass(
        bundle.model, bundle.tokenizer, PURE_TEXT_BYPASS_PROMPTS, device=bundle.device, reference_snapshots=ref_snaps
    )
    fp_after = _param_fingerprint(bundle.model)
    weights_unchanged = (fp_before == fp_after)

    # Exact 24-slot Bonferroni endpoints & McNemar contrasts
    def _hc(arm_d: dict[str, Any], pow_d: dict[str, Any], panel: str) -> bool:
        return (
            weights_unchanged
            and bypass["passed"]
            and arm_d["thinking_tokens_leaked"] == 0
            and arm_d["parent_cache_intact_all"]
            and pow_d[panel]["strict_roots"] == 0
        )

    endpoints = {
        "Struct_B1": evaluate_absolute_endpoint("Struct_B1", struct_full["B1"]["root_passes"], hard_controls_ok=_hc(struct_full, struct_pow, "B1")),
        "Struct_B_ABST": evaluate_absolute_endpoint("Struct_B_ABST", struct_full["B_ABST"]["root_passes"], hard_controls_ok=_hc(struct_full, struct_pow, "B_ABST")),
        "Struct_B2": evaluate_absolute_endpoint("Struct_B2", struct_full["B2"]["root_passes"], hard_controls_ok=_hc(struct_full, struct_pow, "B2")),
        "Cont_B1": evaluate_absolute_endpoint("Cont_B1", cont_full["B1"]["root_passes"], hard_controls_ok=_hc(cont_full, cont_pow, "B1")),
        "Cont_B_ABST": evaluate_absolute_endpoint("Cont_B_ABST", cont_full["B_ABST"]["root_passes"], hard_controls_ok=_hc(cont_full, cont_pow, "B_ABST")),
        "Cont_B2": evaluate_absolute_endpoint("Cont_B2", cont_full["B2"]["root_passes"], hard_controls_ok=_hc(cont_full, cont_pow, "B2")),
    }
    paired = {
        "Struct_B1_vs_POWER68": exact_mcnemar_paired("Struct_B1_vs_POWER68", struct_pow["B1"]["root_passes"], struct_full["B1"]["root_passes"]),
        "Struct_B2_vs_POWER68": exact_mcnemar_paired("Struct_B2_vs_POWER68", struct_pow["B2"]["root_passes"], struct_full["B2"]["root_passes"]),
        "Cont_B1_vs_POWER68": exact_mcnemar_paired("Cont_B1_vs_POWER68", cont_pow["B1"]["root_passes"], cont_full["B1"]["root_passes"]),
        "Cont_B2_vs_POWER68": exact_mcnemar_paired("Cont_B2_vs_POWER68", cont_pow["B2"]["root_passes"], cont_full["B2"]["root_passes"]),
        "Cont_B2_vs_Struct_B2": exact_mcnemar_paired("Cont_B2_vs_Struct_B2", struct_full["B2"]["root_passes"], cont_full["B2"]["root_passes"]),
    }

    del bundle
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    return {
        "suite": "stage17_route_b_bf16_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "host_lock": {"repo_id": "Qwen/Qwen3.5-4B", "weights_byte_unchanged": weights_unchanged},
        "pure_text_bitwise_bypass": bypass,
        "b0_rule_oracle_precheck": b0_precheck,
        "arms": {
            "b_struct_full": struct_full,
            "b_struct_power_68": struct_pow,
            "b_struct_null_68": struct_null,
            "b_cont_frozen": cont_frozen,
            "b_cont_bridge_training": cont_train_sum,
            "b_cont_bridge_full": cont_full,
            "b_cont_bridge_power_68_training": pow_train_sum,
            "b_cont_bridge_power_68": cont_pow,
        },
        "endpoints_24slot_bonferroni": endpoints,
        "paired_mcnemar_24slot": paired,
        "failure_localization": {
            p: classify_stage17_failure_mode(
                raw_oracle_ok=b0_precheck["all_b0_prechecks_passed"],
                rule_program_ok=b0_precheck["all_b0_prechecks_passed"],
                struct_passed=(endpoints[f"Struct_{p}"]["verdict"] == "PASS"),
                cont_passed=(endpoints[f"Cont_{p}"]["verdict"] == "PASS"),
                causal_and_cache_ok=(struct_full["parent_cache_intact_all"] and cont_full["parent_cache_intact_all"]),
            )
            for p in ("B1", "B_ABST", "B2")
        },
    }


def run_route_a_campaign(
    *,
    n_fit: int = 384,
    n_calib: int = 128,
    n_blind: int = 64,
    epochs: int = 4,
    lr: float = 2e-4,
    rank: int = 16,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run bounded Route A mechanistic diagnostic (A1 + matched POWER_68 / NULL_68; A2 gated on A1 PASS)."""
    t0 = time.monotonic()
    bundle = load_host_bundle("C", device=device, dtype_str=dtype_str, mock=mock)
    ref_snaps = verify_clean_text_bitwise_bypass(bundle.model, bundle.tokenizer, PURE_TEXT_BYPASS_PROMPTS, device=bundle.device)["snapshots"]
    wl_audit = inject_whitelist_full_attn_lora(bundle.model, rank=rank, alpha=float(rank), isolate_q_gate=True)

    a1_fit = build_a1_panel("fit", n_fit)
    a1_cal = build_a1_panel("calib", n_calib)
    a1_blind = build_a1_panel("blind", n_blind)
    a1_oracles = eval_a1_oracles(a1_blind)

    # 1. Calib selection between pure CE (lambda=0.0) and pre-locked twin-margin (lambda=0.25) — NEVER peeking at blind!
    print(f"[route_a] Training A1 CE (lambda=0.0, n_fit={n_fit}, epochs={epochs}, rank={rank})...", flush=True)
    reset_route_a_lora_weights(bundle.model, seed_base=17100)
    a1_ce_cal = train_and_eval_route_a1(
        bundle, control_mode="raw_only", fit_roots=a1_fit, calib_roots=a1_cal, blind_roots=(),
        epochs=epochs, batch_pairs=2, lr=lr, twin_margin_lambda=0.0, seed=17601,
    )
    print(f"[route_a] A1 CE calib DONE: best_cal={a1_ce_cal['training']['best_calib_loss']:.4f} grad1_B={a1_ce_cal['training']['step1_lora_B_grad_norm']:.4f} grad2_A={a1_ce_cal['training']['step2_lora_A_grad_norm']:.4f}", flush=True)
    snap_ce = {n: p.detach().cpu().clone() for n, p in collect_route_a_lora_params(bundle.model)}

    print(f"[route_a] Training A1 Twin-Margin (lambda=0.25, n_fit={n_fit}, epochs={epochs}, rank={rank})...", flush=True)
    reset_route_a_lora_weights(bundle.model, seed_base=17100)
    a1_mar_cal = train_and_eval_route_a1(
        bundle, control_mode="raw_only", fit_roots=a1_fit, calib_roots=a1_cal, blind_roots=(),
        epochs=epochs, batch_pairs=2, lr=lr, twin_margin_lambda=0.25, seed=17601,
    )
    print(f"[route_a] A1 Twin-Margin calib DONE: best_cal={a1_mar_cal['training']['best_calib_loss']:.4f}", flush=True)
    snap_mar = {n: p.detach().cpu().clone() for n, p in collect_route_a_lora_params(bundle.model)}

    use_margin_winner = a1_mar_cal["training"]["best_calib_loss"] < a1_ce_cal["training"]["best_calib_loss"]
    selected_lambda = 0.25 if use_margin_winner else 0.0
    winner_cal = a1_mar_cal if use_margin_winner else a1_ce_cal
    winner_snap = snap_mar if use_margin_winner else snap_ce

    print(f"[route_a] Selected lambda={selected_lambda} on calib; evaluating ONCE on n={n_blind} blind A1 roots...", flush=True)
    with torch.no_grad():
        for n, p in collect_route_a_lora_params(bundle.model):
            p.copy_(winner_snap[n].to(device=p.device))
            p.requires_grad_(False)
    a1_eval_only = train_and_eval_route_a1(
        bundle, control_mode="raw_only", fit_roots=(), calib_roots=(), blind_roots=a1_blind,
        epochs=0, batch_pairs=2, lr=lr, twin_margin_lambda=selected_lambda, seed=17601,
    )
    print(
        f"[route_a] A1 blind DONE: strict={a1_eval_only['blind_eval']['strict_roots']}/{a1_eval_only['blind_eval']['n_roots']} "
        f"by_subfamily={a1_eval_only['blind_eval']['by_subfamily']}",
        flush=True,
    )
    a1_ce = {
        "control_mode": "raw_only",
        "selected_lambda_by_calib": selected_lambda,
        "calib_selection_comparison": {
            "ce_best_calib_loss": a1_ce_cal["training"]["best_calib_loss"],
            "twin_margin_0p25_best_calib_loss": a1_mar_cal["training"]["best_calib_loss"],
        },
        "wall_seconds": round(a1_ce_cal["wall_seconds"] + a1_mar_cal["wall_seconds"] + a1_eval_only["wall_seconds"], 3),
        "training": winner_cal["training"],
        "twin_input_bytes_exact": None,
        "blind_eval": a1_eval_only["blind_eval"],
    }
    bypass_after_a1 = verify_clean_text_bitwise_bypass(
        bundle.model, bundle.tokenizer, PURE_TEXT_BYPASS_PROMPTS, device=bundle.device, reference_snapshots=ref_snaps
    )

    # 2. Matched-budget TRUE POWER_68 LoRA control (same selected_lambda, must score 0/64!)
    reset_route_a_lora_weights(bundle.model, seed_base=17100)
    a1_pow = train_and_eval_route_a1(
        bundle, control_mode="power_68", fit_roots=a1_fit, calib_roots=a1_cal, blind_roots=a1_blind,
        epochs=epochs, batch_pairs=2, lr=lr, twin_margin_lambda=selected_lambda, seed=17601,
    )

    # 3. Matched-budget NULL_68 LoRA control (same selected_lambda, must score 0/64!)
    reset_route_a_lora_weights(bundle.model, seed_base=17100)
    a1_null = train_and_eval_route_a1(
        bundle, control_mode="null_68", fit_roots=a1_fit, calib_roots=a1_cal, blind_roots=a1_blind,
        epochs=epochs, batch_pairs=2, lr=lr, twin_margin_lambda=selected_lambda, seed=17601,
    )

    hard_ok = (
        bypass_after_a1["passed"]
        and a1_ce["blind_eval"]["thinking_tokens_leaked"] == 0
        and a1_ce["blind_eval"]["parent_cache_intact_all"]
        and a1_pow["blind_eval"]["strict_roots"] == 0
        and a1_null["blind_eval"]["strict_roots"] == 0
    )
    a1_gate = evaluate_absolute_endpoint("A1", a1_ce["blind_eval"]["root_passes"], hard_controls_ok=hard_ok)
    a1_vs_pow = exact_mcnemar_paired("A1_vs_POWER68", a1_pow["blind_eval"]["root_passes"], a1_ce["blind_eval"]["root_passes"])

    # Hard Gate: A2 only runs if A1 achieves PASS (>= 60/64) AND all hard controls pass!
    a2_status: dict[str, Any]
    if a1_gate["verdict"] == "PASS":
        a2_status = {"status": "ELIGIBLE_FOR_A2_RUN", "endpoint": evaluate_absolute_endpoint("A2", None)}
    else:
        a2_status = {
            "status": "STOPPED_AT_A1_GATE",
            "reason": f"A1 verdict={a1_gate['verdict']} ({a1_gate['k_pass_observed']}/{a1_gate['n_roots']}); per Dot contract A2 is NOT_RUN.",
            "endpoint": evaluate_absolute_endpoint("A2", None),
        }

    del bundle
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    return {
        "suite": "stage17_route_a_bf16_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "whitelist_audit": {
            "audit_passed": wl_audit["audit_passed"],
            "num_wrapped_modules": wl_audit["num_wrapped_modules"],
            "total_trainable_params": wl_audit["total_trainable_params"],
            "q_gate_isolated_layers": wl_audit["q_gate_isolated_layers"],
        },
        "a1_oracles": a1_oracles,
        "pure_text_bitwise_bypass": bypass_after_a1,
        "arms": {
            "a1_full_attn_lora": a1_ce,
            "a1_power_68_lora": a1_pow,
            "a1_null_68_lora": a1_null,
        },
        "endpoints_24slot_bonferroni": {"A1": a1_gate, "A2": a2_status["endpoint"]},
        "paired_mcnemar_24slot": {"A1_vs_POWER68": a1_vs_pow},
        "a2_gate_decision": a2_status,
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 17 Route A vs Route B Runner")
    ap.add_argument("--mode", choices=("cpu_precheck", "bf16_smoke", "route_b", "route_a"), required=True)
    ap.add_argument("--n-fit", type=int, default=384)
    ap.add_argument("--n-calib", type=int, default=128)
    ap.add_argument("--n-blind", type=int, default=64)
    ap.add_argument("--epochs", type=int, default=4)
    ap.add_argument("--bridge-epochs", type=int, default=3)
    ap.add_argument("--lr", type=float, default=2e-4)
    ap.add_argument("--rank", type=int, default=16)
    ap.add_argument("--device", type=str, default="cpu")
    ap.add_argument("--dtype", choices=("float32", "bfloat16"), default="float32")
    ap.add_argument("--mock", action="store_true")
    ap.add_argument("--out", type=str, default="")
    args = ap.parse_args(argv)

    if args.mode == "cpu_precheck":
        res = run_cpu_precheck(n_blind=args.n_blind)
    elif args.mode == "bf16_smoke":
        res = run_bf16_smoke(device=args.device, dtype_str=args.dtype, mock=args.mock)
    elif args.mode == "route_b":
        res = run_route_b_campaign(
            n_fit=args.n_fit, n_calib=args.n_calib, n_blind=args.n_blind,
            bridge_epochs=args.bridge_epochs, device=args.device, dtype_str=args.dtype, mock=args.mock,
        )
    elif args.mode == "route_a":
        res = run_route_a_campaign(
            n_fit=args.n_fit, n_calib=args.n_calib, n_blind=args.n_blind,
            epochs=args.epochs, lr=args.lr, rank=args.rank, device=args.device, dtype_str=args.dtype, mock=args.mock,
        )
    else:
        raise ValueError(args.mode)

    text = json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n"
    if args.out:
        out_p = Path(args.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_bytes(text.encode("utf-8"))
        print(f"WROTE {out_p} ({len(text)} bytes)", flush=True)
    else:
        print(text, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
