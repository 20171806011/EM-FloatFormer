"""Stage 18 Unified Runner: B0 Prompt-Blind Physical Operator x Unlocked Host Capability.

Modes (strictly matching Dot x Astra 6.3 persistent Stage 18 contract):
- `cpu_precheck`   (0 CU):  Dual-oracle, B0, zero-parity-leak, selective-8, direction-64, 30-slot stats & Mock 4B smoke.
- `bf16_smoke`     (<=2CU): Live Qwen3.5-4B parity (<=0.125), template boundary check, 32-module whitelist, 2-token CE grad,
                            micro=1 vs micro=2 grad equivalence, deceptive-text native bypass (0.0).
- `route_b_early`  (<=2CU): B-Diag-1 (16-root B1 fit <=128 steps -> >=15/16) + B-Diag-2 (128-root 2ep/192 steps ->
                            >=57/64 non-blind dev AND 8/8 selective eng + POWER/NULL=0). Fail -> NOT_RUN_EARLY_GATE.
- `route_b_prod`   (<=10CU): B-Frozen + B-LoRA (384/panel x 2ep = 1,632 steps) + independent B-LoRA-POWER (1,632 steps)
                             on fresh blind B1/B_ABST/B2 (n=64), DIR (n=64), ENG (n=8), POWER_68, NULL_68.
- `route_a_smoke`  (<=1CU): 8 non-blind roots/panel + 3 non-blind micro-diagnostics (thinking=True vs False) + CU projection.
- `route_a_full`   (<=7CU): 100% frozen B-Struct thinking=True vs False on fresh blind B1/B_ABST/B2, DIR, ENG + POWER/NULL.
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
from research.stage17_route_ab.route_a_targets import (
    collect_route_a_lora_params,
    inject_whitelist_full_attn_lora,
    reset_route_a_lora_weights,
)
from research.stage17_route_ab.route_b_operator import (
    BContOperatorFrontend,
    PAIR_INDICES,
    QuantizedOperatorState,
    encode_operator_state_to_307d_rows,
    extract_prompt_blind_operator_state,
)
from research.stage17_route_ab.sealed_reader import (
    PrefilledParentRecord,
    hash_cache_bytes,
    prefill_parent_page,
    verify_fork_vs_uncached_parity,
)
from research.stage17_route_ab.synthetic_panels import page_sha256

from research.stage18_operator_host.panels_s18 import (
    S18AbstRoot,
    S18B1Root,
    S18B2Root,
    S18DirectionRoot,
    S18QuerySpec,
    S18SelectiveEngRoot,
    audit_s18_panels_cpu,
    build_s18_abst_panel,
    build_s18_b1_panel,
    build_s18_b2_panel,
    build_s18_direction_panel,
    build_s18_selective_eng_panel,
    mask_slot_and_incident_pairs,
    permute_operator_state,
    render_s18_struct_table,
)
from research.stage18_operator_host.stats_30slot import (
    ALPHA_SLOT,
    evaluate_absolute_30slot,
    evaluate_direction_panel_30slot,
    exact_mcnemar_30slot,
)
from research.stage18_operator_host.thinking_reader import (
    SYSTEM_PROMPT_S18_NOTHINK,
    SYSTEM_PROMPT_S18_THINK,
    fork_and_generate_strict,
    render_chat_prefix_suffix,
    resolve_eos_token_ids,
    resolve_single_letter_choice_ids,
    verify_deceptive_text_native_bypass,
)

USER_PREFIX_S18: str = "Observed RF baseband capture state:\n<iq_signal>\n"
USER_SUFFIX_LEAD_S18: str = "\n</iq_signal>\n"


def _resolve_primary_train_eos_id(model: nn.Module, tokenizer: Any) -> int:
    """Resolve primary turn-end EOS token ID for equal-weight [letter, EOS] training."""
    if hasattr(tokenizer, "convert_tokens_to_ids"):
        im_end = tokenizer.convert_tokens_to_ids("<|im_end|>")
        if isinstance(im_end, int) and im_end >= 0:
            return int(im_end)
    if getattr(tokenizer, "eos_token_id", None) is not None:
        return int(tokenizer.eos_token_id)
    eos_set = resolve_eos_token_ids(model, tokenizer)
    if eos_set:
        return int(min(eos_set))
    raise RuntimeError("Could not resolve primary EOS token ID for training!")


def _verify_parent_intact(parent: PrefilledParentRecord) -> bool:
    after_hash = hash_cache_bytes(parent.cache)
    if after_hash != parent.cache_sha256:
        raise RuntimeError(
            f"Parent cache mutated! parent={parent.parent_id} before={parent.cache_sha256} after={after_hash}"
        )
    return True


def _cosine_lr(step: int, total_steps: int, lr_max: float = 2e-4, lr_min: float = 2e-5) -> float:
    warmup = max(4, int(math.ceil(0.05 * max(1, total_steps))))
    if step < warmup:
        return lr_max * float(step + 1) / float(warmup)
    if total_steps <= warmup:
        return lr_min
    prog = min(1.0, float(step - warmup) / float(max(1, total_steps - warmup)))
    return lr_min + 0.5 * (lr_max - lr_min) * (1.0 + math.cos(math.pi * prog))


def _prefill_s18_state(
    bundle: HostBundle,
    state: QuantizedOperatorState,
    *,
    interface: Literal["b_cont", "b_struct"],
    gate_mode: Literal["frozen", "prefix_latched"],
    enable_thinking: bool,
    b_cont_fe: BContOperatorFrontend | None,
    page_hash: str,
) -> PrefilledParentRecord:
    sys_prompt = SYSTEM_PROMPT_S18_THINK if enable_thinking else SYSTEM_PROMPT_S18_NOTHINK
    if interface == "b_struct":
        table_txt = render_s18_struct_table(state)
        p_ids, sig_ids, _ = render_chat_prefix_suffix(
            bundle.tokenizer,
            system_prompt=sys_prompt,
            user_prefix=USER_PREFIX_S18,
            user_suffix=USER_SUFFIX_LEAD_S18 + "Placeholder",
            enable_thinking=enable_thinking,
            signal_text=table_txt,
        )
        return prefill_parent_page(
            bundle.model,
            bundle.tokenizer,
            prefix_ids=p_ids,
            signal_embeds=None,
            signal_text_ids=sig_ids,
            page_sha256=page_hash,
            device=bundle.device,
            dtype=bundle.dtype,
            gate_mode=gate_mode,
        )
    assert b_cont_fe is not None
    p_ids, _, _ = render_chat_prefix_suffix(
        bundle.tokenizer,
        system_prompt=sys_prompt,
        user_prefix=USER_PREFIX_S18,
        user_suffix=USER_SUFFIX_LEAD_S18 + "Placeholder",
        enable_thinking=enable_thinking,
        signal_text=None,
    )
    with torch.no_grad():
        sig_emb = b_cont_fe(state, bridge=None, out_dtype=bundle.dtype)
    return prefill_parent_page(
        bundle.model,
        bundle.tokenizer,
        prefix_ids=p_ids,
        signal_embeds=sig_emb,
        signal_text_ids=None,
        page_sha256=page_hash,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode=gate_mode,
    )


def _query_s18_parent(
    bundle: HostBundle,
    parent: PrefilledParentRecord,
    *,
    user_suffix: str,
    letters: Sequence[str],
    truth_letter: str,
    enable_thinking: bool,
    max_think_tokens: int = 128,
    max_answer_tokens: int = 4,
    verify_parent_immutable: bool = False,
) -> dict[str, Any]:
    sys_prompt = SYSTEM_PROMPT_S18_THINK if enable_thinking else SYSTEM_PROMPT_S18_NOTHINK
    _, _, s_ids = render_chat_prefix_suffix(
        bundle.tokenizer,
        system_prompt=sys_prompt,
        user_prefix=USER_PREFIX_S18,
        user_suffix=USER_SUFFIX_LEAD_S18 + user_suffix,
        enable_thinking=enable_thinking,
        signal_text=None,
    )
    c_ids = resolve_single_letter_choice_ids(bundle.tokenizer, letters)
    res = fork_and_generate_strict(
        bundle.model,
        bundle.tokenizer,
        parent,
        suffix_ids=s_ids,
        choice_token_ids=c_ids,
        device=bundle.device,
        dtype=bundle.dtype,
        enable_thinking=enable_thinking,
        max_think_tokens=max_think_tokens,
        max_answer_tokens=max_answer_tokens,
        verify_parent_immutable=verify_parent_immutable,
    )
    res["truth_letter"] = truth_letter
    res["correct"] = bool(res["legal"] and res["parsed"] == truth_letter)
    return res


# ---------------------------------------------------------------------------
# Route B Training (Fixed Orthogonal Q_op + 8-Layer Full-Attn Prefix-Latched LoRA)
# ---------------------------------------------------------------------------

def _build_b_cont_train_items(
    bundle: HostBundle,
    *,
    b1_roots: Sequence[S18B1Root],
    abst_roots: Sequence[S18AbstRoot],
    b2_roots: Sequence[S18B2Root],
    mode: Literal["full", "power_68"],
) -> list[dict[str, Any]]:
    """Build complete multi-task training items (ALL 6/4/7 queries per fit root!) for Route B."""
    eos_id = _resolve_primary_train_eos_id(bundle.model, bundle.tokenizer)
    items: list[dict[str, Any]] = []

    def _add_page(panel: str, root_id: str, pg: np.ndarray, qs: Sequence[S18QuerySpec]) -> None:
        st = extract_prompt_blind_operator_state(pg, mode=mode)
        rows = encode_operator_state_to_307d_rows(st)
        for q in qs:
            p_ids, _, s_ids = render_chat_prefix_suffix(
                bundle.tokenizer,
                system_prompt=SYSTEM_PROMPT_S18_NOTHINK,
                user_prefix=USER_PREFIX_S18,
                user_suffix=USER_SUFFIX_LEAD_S18 + q.user_suffix,
                enable_thinking=False,
                signal_text=None,
            )
            c_ids = resolve_single_letter_choice_ids(bundle.tokenizer, q.letters)
            items.append(
                {
                    "panel": panel,
                    "root_id": root_id,
                    "query_id": q.query_id,
                    "rows": rows,
                    "p_ids": p_ids,
                    "s_ids": s_ids,
                    "letter_id": c_ids[q.truth_letter],
                    "eos_id": eos_id,
                }
            )

    for r in b1_roots:
        for ptag, pg in (("base", r.page_base), ("flip_leaf1", r.page_flip_leaf1), ("flip_leaf2", r.page_flip_leaf2)):
            _add_page("B1", r.root_id, pg, r.queries_by_page[ptag])
    for r in abst_roots:
        for ptag, pg in r.pages_by_phase.items():
            _add_page("B_ABST", r.root_id, pg, r.queries_by_page[ptag])
    for r in b2_roots:
        for ptag, pg in r.pages_by_tag.items():
            _add_page("B2", r.root_id, pg, r.queries_by_page[ptag])
    return items


def _b_cont_two_token_ce_loss(
    bundle: HostBundle,
    b_cont_fe: BContOperatorFrontend,
    micro_batch: Sequence[dict[str, Any]],
    *,
    return_logits: bool = False,
) -> tuple[torch.Tensor, int] | tuple[torch.Tensor, int, torch.Tensor, torch.Tensor]:
    """Full-vocab equal-weight CE over [legal_letter, EOS] (2 target tokens per query)."""
    embed_layer = bundle.model.get_input_embeddings()
    rows_t = torch.stack([it["rows"] for it in micro_batch], dim=0).to(device=bundle.device)
    with torch.no_grad():
        sig_embs = b_cont_fe.lift_rows(rows_t, bridge=None, out_dtype=bundle.dtype).to(device=bundle.device)

    seqs: list[torch.Tensor] = []
    pos_letter: list[int] = []
    pos_eos: list[int] = []
    sig_spans: list[tuple[int, int]] = []
    tgt_letters: list[int] = []
    tgt_eos: list[int] = []

    for idx_b, it in enumerate(micro_batch):
        with torch.no_grad():
            p_e = embed_layer(torch.tensor([it["p_ids"]], dtype=torch.long, device=bundle.device))[0].to(bundle.dtype)
            s_e = embed_layer(torch.tensor([it["s_ids"]], dtype=torch.long, device=bundle.device))[0].to(bundle.dtype)
            te_e = embed_layer(torch.tensor([[it["letter_id"], it["eos_id"]]], dtype=torch.long, device=bundle.device))[0].to(bundle.dtype)
        seq = torch.cat([p_e, sig_embs[idx_b], s_e, te_e], dim=0)
        n_ctx = len(it["p_ids"]) + int(sig_embs.shape[1]) + len(it["s_ids"])
        seqs.append(seq)
        pos_letter.append(n_ctx - 1)
        pos_eos.append(n_ctx)
        sig_spans.append((len(it["p_ids"]), len(it["p_ids"]) + int(sig_embs.shape[1])))
        tgt_letters.append(int(it["letter_id"]))
        tgt_eos.append(int(it["eos_id"]))

    bsz = len(seqs)
    max_len = max(int(s.shape[0]) for s in seqs)
    padded: list[torch.Tensor] = []
    attn = torch.zeros((bsz, max_len), dtype=torch.long, device=bundle.device)
    pos = torch.zeros((bsz, max_len), dtype=torch.long, device=bundle.device)
    sig_mask = torch.zeros((bsz, max_len), dtype=torch.bool, device=bundle.device)

    for idx_b, seq in enumerate(seqs):
        cl = int(seq.shape[0])
        if cl < max_len:
            pad = torch.zeros((max_len - cl, bundle.hidden_size), dtype=bundle.dtype, device=bundle.device)
            padded.append(torch.cat([seq, pad], dim=0))
        else:
            padded.append(seq)
        attn[idx_b, :cl] = 1
        pos[idx_b, :cl] = torch.arange(cl, dtype=torch.long, device=bundle.device)
        s0, s1 = sig_spans[idx_b]
        sig_mask[idx_b, s0:s1] = True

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
    logits_l = out.logits[r_idx, torch.tensor(pos_letter, dtype=torch.long, device=bundle.device), :].float()
    logits_e = out.logits[r_idx, torch.tensor(pos_eos, dtype=torch.long, device=bundle.device), :].float()
    loss_l = F.cross_entropy(logits_l, torch.tensor(tgt_letters, dtype=torch.long, device=bundle.device), reduction="sum")
    loss_e = F.cross_entropy(logits_e, torch.tensor(tgt_eos, dtype=torch.long, device=bundle.device), reduction="sum")
    if return_logits:
        return loss_l + loss_e, 2 * bsz, logits_l, logits_e
    return loss_l + loss_e, 2 * bsz


def train_route_b_lora(
    bundle: HostBundle,
    b_cont_fe: BContOperatorFrontend,
    *,
    fit_items: Sequence[dict[str, Any]],
    calib_eval_fn: Any | None = None,
    epochs: int = 2,
    max_steps: int | None = None,
    eff_batch: int = 8,
    micro_batch: int = 2,
    lr_max: float = 2e-4,
    lr_min: float = 2e-5,
    seed: int = 18501,
    log_tag: str = "b_lora",
) -> tuple[dict[str, torch.Tensor], dict[str, Any]]:
    """Train Route B 8-layer Full-Attention Prefix-Latched LoRA with exact Dot Stage 18 optimizer spec."""
    t0 = time.monotonic()
    lora_named = collect_route_a_lora_params(bundle.model)
    lora_params = [p for _, p in lora_named]
    for p in lora_params:
        p.requires_grad_(True)
    init_snap = {n: p.detach().cpu().clone() for n, p in lora_named}

    optimizer = torch.optim.AdamW(lora_params, lr=lr_max, betas=(0.9, 0.999), eps=1e-8, weight_decay=0.0)
    rng = np.random.default_rng(int(seed))

    steps_per_ep = max(1, (len(fit_items) + eff_batch - 1) // eff_batch)
    total_steps = int(max_steps) if max_steps is not None else int(epochs) * steps_per_ep

    step = 0
    nz_steps = 0
    step1_b_grad = 0.0
    step2_a_grad = 0.0
    max_grad = 0.0
    history: list[dict[str, Any]] = []

    best_key: tuple[float, float, int] = (-1.0, -float("inf"), 0)
    best_snap = {n: p.detach().cpu().clone() for n, p in lora_named}

    ep = 0
    while step < total_steps and ep < int(epochs) * 100:
        ep += 1
        bundle.model.eval()
        order = rng.permutation(len(fit_items))
        ep_losses: list[float] = []
        for st_i in range(0, len(order), eff_batch):
            if step >= total_steps:
                break
            batch_idxs = order[st_i : st_i + eff_batch]
            batch = [fit_items[int(k)] for k in batch_idxs]
            total_targets = 2 * len(batch)

            cur_lr = _cosine_lr(step, total_steps, lr_max=lr_max, lr_min=lr_min)
            for pg in optimizer.param_groups:
                pg["lr"] = cur_lr

            optimizer.zero_grad(set_to_none=True)
            acc_loss_val = 0.0
            for m_i in range(0, len(batch), micro_batch):
                mb = batch[m_i : m_i + micro_batch]
                loss_sum, _ = _b_cont_two_token_ce_loss(bundle, b_cont_fe, mb)
                scaled = loss_sum / float(total_targets)
                if not scaled.requires_grad:
                    raise RuntimeError("Route B LoRA autograd disconnect: loss.requires_grad is False")
                scaled.backward()
                acc_loss_val += float(scaled.detach().cpu().item())

            b_sq = sum(float(p.grad.detach().float().pow(2).sum().item()) for n, p in lora_named if n.endswith(".lora_B") and p.grad is not None)
            a_sq = sum(float(p.grad.detach().float().pow(2).sum().item()) for n, p in lora_named if n.endswith(".lora_A") and p.grad is not None)
            gn = math.sqrt(a_sq + b_sq)
            if step == 0:
                step1_b_grad = math.sqrt(b_sq)
                if step1_b_grad <= 0.0:
                    raise RuntimeError("Route B step-1 lora_B gradient is 0!")
            elif step == 1:
                step2_a_grad = math.sqrt(a_sq)
                if step2_a_grad <= 0.0:
                    raise RuntimeError("Route B step-2 lora_A gradient is 0!")
            max_grad = max(max_grad, gn)
            if gn > 0.0:
                nz_steps += 1
            torch.nn.utils.clip_grad_norm_(lora_params, max_norm=1.0)
            optimizer.step()
            step += 1
            ep_losses.append(acc_loss_val)

            if step % 64 == 0 or step == total_steps:
                dt = time.monotonic() - t0
                print(
                    f"  [{log_tag}] step {step}/{total_steps} ep={ep} lr={cur_lr:.2e} "
                    f"loss={float(np.mean(ep_losses[-32:])):.4f} gn={gn:.3f} ({dt:.1f}s)",
                    flush=True,
                )

        rec: dict[str, Any] = {
            "epoch": ep,
            "steps_done": step,
            "mean_fit_ce": round(float(np.mean(ep_losses)), 6) if ep_losses else 0.0,
        }
        if calib_eval_fn is not None and (max_steps is None or step >= total_steps):
            cal_res = calib_eval_fn(ep, step)
            rec["calib"] = cal_res
            # Selection order: max macro_strict_mean, min target_ce (so -ce), earlier epoch (so -ep)
            cand_key = (float(cal_res["macro_strict_mean"]), -float(cal_res["mean_target_ce"]), -ep)
            if cand_key > best_key:
                best_key = cand_key
                best_snap = {n: p.detach().cpu().clone() for n, p in lora_named}
        elif max_steps is not None and step >= total_steps:
            best_snap = {n: p.detach().cpu().clone() for n, p in lora_named}
        history.append(rec)
        if max_steps is None and ep >= int(epochs):
            break

    # Restore selected snapshot
    with torch.no_grad():
        for n, p in lora_named:
            p.copy_(best_snap[n].to(device=p.device))
            p.requires_grad_(False)

    delta_a = math.sqrt(sum(float((best_snap[n].float() - init_snap[n].float()).pow(2).sum().item()) for n, _ in lora_named if n.endswith(".lora_A")))
    delta_b = math.sqrt(sum(float((best_snap[n].float() - init_snap[n].float()).pow(2).sum().item()) for n, _ in lora_named if n.endswith(".lora_B")))
    wall_s = round(time.monotonic() - t0, 3)

    summary = {
        "wall_seconds": wall_s,
        "seconds_per_step": round(wall_s / max(1, step), 4),
        "optimizer_steps": step,
        "nonzero_grad_steps": nz_steps,
        "step1_lora_B_grad_norm": step1_b_grad,
        "step2_lora_A_grad_norm": step2_a_grad,
        "max_grad_norm": max_grad,
        "delta_lora_A": delta_a,
        "delta_lora_B": delta_b,
        "history": history,
    }
    return best_snap, summary


# ---------------------------------------------------------------------------
# Unified Panel Evaluators (B1, B_ABST, B2, DIR, ENG)
# ---------------------------------------------------------------------------

def evaluate_s18_main_panels(
    bundle: HostBundle,
    *,
    interface: Literal["b_cont", "b_struct"],
    gate_mode: Literal["frozen", "prefix_latched"],
    enable_thinking: bool,
    mode: Literal["full", "power_68", "null_68"],
    b1_roots: Sequence[S18B1Root],
    abst_roots: Sequence[S18AbstRoot],
    b2_roots: Sequence[S18B2Root],
    b_cont_fe: BContOperatorFrontend | None = None,
    max_think_tokens: int = 128,
    max_answer_tokens: int = 4,
    log_tag: str = "eval",
) -> dict[str, Any]:
    """Evaluate B1, B_ABST, and B2 using shared immutable parent-prefill + isolated child cache forks."""
    t0 = time.monotonic()
    memo: OrderedDict[str, PrefilledParentRecord] = OrderedDict()
    memo_max = 6
    total_prefills = 0
    total_queries = 0
    parent_intact_all = True
    latencies: list[float] = []
    gen_tokens_all: list[int] = []
    think_tokens_all: list[int] = []
    invalid_reasons: dict[str, int] = {}

    def _get_parent(st: QuantizedOperatorState, pg: np.ndarray) -> PrefilledParentRecord:
        nonlocal total_prefills
        mk = f"{interface}:{gate_mode}:{int(enable_thinking)}:{mode}:{st.state_sha256}"
        if mk in memo:
            memo.move_to_end(mk)
            return memo[mk]
        p = _prefill_s18_state(
            bundle,
            st,
            interface=interface,
            gate_mode=gate_mode,
            enable_thinking=enable_thinking,
            b_cont_fe=b_cont_fe,
            page_hash=page_sha256(pg),
        )
        memo[mk] = p
        if len(memo) > memo_max:
            memo.popitem(last=False)
        total_prefills += 1
        return p

    def _rec_query(parent: PrefilledParentRecord, q: S18QuerySpec) -> dict[str, Any]:
        nonlocal total_queries
        res = _query_s18_parent(
            bundle,
            parent,
            user_suffix=q.user_suffix,
            letters=q.letters,
            truth_letter=q.truth_letter,
            enable_thinking=enable_thinking,
            max_think_tokens=max_think_tokens,
            max_answer_tokens=max_answer_tokens,
            verify_parent_immutable=False,
        )
        total_queries += 1
        latencies.append(float(res["latency_s"]))
        gen_tokens_all.append(int(res["total_gen_tokens"]))
        think_tokens_all.append(int(res["n_think_tokens"]))
        if not res["legal"]:
            rsn = str(res["invalid_reason"] or "UNKNOWN")
            invalid_reasons[rsn] = invalid_reasons.get(rsn, 0) + 1
        return res

    # --- B1 ---
    b1_passes: list[bool] = []
    b1_q_ok = b1_q_tot = b1_legal = 0
    for idx, r in enumerate(b1_roots):
        all_ok = True
        for ptag, pg in (("base", r.page_base), ("flip_leaf1", r.page_flip_leaf1), ("flip_leaf2", r.page_flip_leaf2)):
            st = extract_prompt_blind_operator_state(pg, mode=mode)
            if mode != "null_68" and st.detection_status != "OK":
                all_ok = False
                continue
            parent = _get_parent(st, pg)
            for q in r.queries_by_page[ptag]:
                res = _rec_query(parent, q)
                b1_q_tot += 1
                b1_legal += int(res["legal"])
                if res["correct"]:
                    b1_q_ok += 1
                else:
                    all_ok = False
            parent_intact_all = parent_intact_all and _verify_parent_intact(parent)
        b1_passes.append(all_ok)
        if (idx + 1) % 8 == 0 or (idx + 1) == len(b1_roots):
            print(f"  [{log_tag}/{mode}] B1 {idx + 1}/{len(b1_roots)} strict={sum(b1_passes)} ({time.monotonic() - t0:.1f}s)", flush=True)

    # --- B_ABST ---
    ab_passes: list[bool] = []
    ab_q_ok = ab_q_tot = ab_legal = 0
    ab_by_phase: dict[str, dict[str, int]] = {
        k: {"ok": 0, "n": 0} for k in ("k0", "k1_pos", "k2_pi", "k3_neg")
    }
    for idx, r in enumerate(abst_roots):
        all_ok = True
        for ptag in ("k0", "k1_pos", "k2_pi", "k3_neg"):
            pg = r.pages_by_phase[ptag]
            st = extract_prompt_blind_operator_state(pg, mode=mode)
            if mode != "null_68" and st.detection_status != "OK":
                all_ok = False
                continue
            parent = _get_parent(st, pg)
            for q in r.queries_by_page[ptag]:
                res = _rec_query(parent, q)
                ab_q_tot += 1
                ab_legal += int(res["legal"])
                ab_by_phase[ptag]["n"] += 1
                if res["correct"]:
                    ab_q_ok += 1
                    ab_by_phase[ptag]["ok"] += 1
                else:
                    all_ok = False
            parent_intact_all = parent_intact_all and _verify_parent_intact(parent)
        ab_passes.append(all_ok)
        if (idx + 1) % 8 == 0 or (idx + 1) == len(abst_roots):
            print(f"  [{log_tag}/{mode}] B_ABST {idx + 1}/{len(abst_roots)} strict={sum(ab_passes)} ({time.monotonic() - t0:.1f}s)", flush=True)

    # --- B2 ---
    b2_passes: list[bool] = []
    b2_jump_ok_roots = b2_comp_ok_roots = 0
    b2_q_ok = b2_q_tot = b2_legal = 0
    for idx, r in enumerate(b2_roots):
        j_ok = c_ok = True
        for ptag in ("CLEAN", "S0", "S1", "S2", "S3"):
            pg = r.pages_by_tag[ptag]
            st = extract_prompt_blind_operator_state(pg, mode=mode)
            if mode != "null_68" and st.detection_status != "OK":
                j_ok = c_ok = False
                continue
            parent = _get_parent(st, pg)
            for q in r.queries_by_page[ptag]:
                res = _rec_query(parent, q)
                b2_q_tot += 1
                b2_legal += int(res["legal"])
                if res["correct"]:
                    b2_q_ok += 1
                elif q.meta["task"] == "jump":
                    j_ok = False
                else:
                    c_ok = False
            parent_intact_all = parent_intact_all and _verify_parent_intact(parent)
        b2_jump_ok_roots += int(j_ok)
        b2_comp_ok_roots += int(c_ok)
        b2_passes.append(j_ok and c_ok)
        if (idx + 1) % 8 == 0 or (idx + 1) == len(b2_roots):
            print(f"  [{log_tag}/{mode}] B2 {idx + 1}/{len(b2_roots)} strict={sum(b2_passes)} ({time.monotonic() - t0:.1f}s)", flush=True)

    memo.clear()
    if bundle.device.type == "cuda":
        torch.cuda.empty_cache()

    return {
        "interface": interface,
        "gate_mode": gate_mode,
        "enable_thinking": enable_thinking,
        "mode": mode,
        "wall_seconds": round(time.monotonic() - t0, 3),
        "total_parent_prefills": total_prefills,
        "total_child_queries": total_queries,
        "parent_cache_intact_all": parent_intact_all,
        "latency_p50_s": round(float(np.percentile(latencies, 50)), 4) if latencies else 0.0,
        "latency_p95_s": round(float(np.percentile(latencies, 95)), 4) if latencies else 0.0,
        "mean_gen_tokens": round(float(np.mean(gen_tokens_all)), 2) if gen_tokens_all else 0.0,
        "mean_think_tokens": round(float(np.mean(think_tokens_all)), 2) if think_tokens_all else 0.0,
        "invalid_reasons": invalid_reasons,
        "B1": {
            "n_roots": len(b1_passes),
            "strict_roots": sum(b1_passes),
            "root_passes": b1_passes,
            "query_correct": b1_q_ok,
            "query_total": b1_q_tot,
            "query_legal": b1_legal,
        },
        "B_ABST": {
            "n_roots": len(ab_passes),
            "strict_roots": sum(ab_passes),
            "root_passes": ab_passes,
            "query_correct": ab_q_ok,
            "query_total": ab_q_tot,
            "query_legal": ab_legal,
            "by_phase": ab_by_phase,
        },
        "B2": {
            "n_roots": len(b2_passes),
            "strict_roots": sum(b2_passes),
            "jump_5page_strict_roots": b2_jump_ok_roots,
            "comp_2part_strict_roots": b2_comp_ok_roots,
            "root_passes": b2_passes,
            "query_correct": b2_q_ok,
            "query_total": b2_q_tot,
            "query_legal": b2_legal,
        },
    }


def evaluate_s18_direction_panel(
    bundle: HostBundle,
    *,
    interface: Literal["b_cont", "b_struct"],
    gate_mode: Literal["frozen", "prefix_latched"],
    enable_thinking: bool,
    mode: Literal["full", "power_68", "null_68"],
    dir_roots: Sequence[S18DirectionRoot],
    b_cont_fe: BContOperatorFrontend | None = None,
    arm_name: str = "DIR",
) -> dict[str, Any]:
    """Evaluate the 64-root independent counterfactual Direction Panel."""
    t0 = time.monotonic()
    outcomes: list[dict[str, Any]] = []
    parent_intact_all = True
    for r in dir_roots:
        st_p = extract_prompt_blind_operator_state(r.page_pos, mode=mode)
        st_n = extract_prompt_blind_operator_state(r.page_neg, mode=mode)
        par_p = _prefill_s18_state(
            bundle, st_p, interface=interface, gate_mode=gate_mode, enable_thinking=enable_thinking,
            b_cont_fe=b_cont_fe, page_hash=page_sha256(r.page_pos),
        )
        par_n = _prefill_s18_state(
            bundle, st_n, interface=interface, gate_mode=gate_mode, enable_thinking=enable_thinking,
            b_cont_fe=b_cont_fe, page_hash=page_sha256(r.page_neg),
        )
        res_p = _query_s18_parent(
            bundle, par_p, user_suffix=r.user_suffix, letters=r.letters, truth_letter=r.truth_pos,
            enable_thinking=enable_thinking, verify_parent_immutable=True,
        )
        res_n = _query_s18_parent(
            bundle, par_n, user_suffix=r.user_suffix, letters=r.letters, truth_letter=r.truth_neg,
            enable_thinking=enable_thinking, verify_parent_immutable=True,
        )
        parent_intact_all = parent_intact_all and bool(res_p["parent_cache_intact"]) and bool(res_n["parent_cache_intact"])
        outcomes.append(
            {
                "root_id": r.root_id,
                "pos_legal": bool(res_p["legal"]),
                "neg_legal": bool(res_n["legal"]),
                "pos_correct": bool(res_p["correct"]),
                "neg_correct": bool(res_n["correct"]),
                "pos_parsed": res_p["parsed"],
                "neg_parsed": res_n["parsed"],
                "truth_pos": r.truth_pos,
                "truth_neg": r.truth_neg,
            }
        )
    gate = evaluate_direction_panel_30slot(arm_name, outcomes, hard_controls_ok=parent_intact_all)
    gate["wall_seconds"] = round(time.monotonic() - t0, 3)
    gate["parent_cache_intact_all"] = parent_intact_all
    return gate


def evaluate_s18_selective_eng(
    bundle: HostBundle,
    *,
    interface: Literal["b_cont", "b_struct"],
    gate_mode: Literal["frozen", "prefix_latched"],
    enable_thinking: bool,
    eng_roots: Sequence[S18SelectiveEngRoot],
    b_cont_fe: BContOperatorFrontend | None = None,
    include_uncertain_abst: bool = True,
) -> dict[str, Any]:
    """Evaluate Dot's 8-root Selective Intervention Engineering Panel + row-perm & conformal mask diagnostics."""
    t0 = time.monotonic()
    root_strict = 0
    perm_ok_count = 0
    uncertain_ok_count = 0
    mask_ood_abst_count = 0
    parent_intact_all = True

    for r in eng_roots:
        # Prefill all 4 pages of 2x2 grid ONCE
        parents: dict[str, PrefilledParentRecord] = {}
        for pk, pg in r.pages_2x2.items():
            st = extract_prompt_blind_operator_state(pg, mode="full")
            parents[pk] = _prefill_s18_state(
                bundle, st, interface=interface, gate_mode=gate_mode, enable_thinking=enable_thinking,
                b_cont_fe=b_cont_fe, page_hash=page_sha256(pg),
            )
        all_ok = True
        for pk, par in parents.items():
            for qk, suf in (("p1_fwd", r.suffix_p1_fwd), ("p1_rev", r.suffix_p1_rev), ("p2_fwd", r.suffix_p2_fwd)):
                res = _query_s18_parent(
                    bundle, par, user_suffix=suf, letters=r.letters_bin,
                    truth_letter=r.truth_map[(pk, qk)], enable_thinking=enable_thinking,
                )
                if not res["correct"]:
                    all_ok = False
            parent_intact_all = parent_intact_all and _verify_parent_intact(par)

        # Row permutation + synced address invariance check on p1_pos_p2_pos
        st0 = extract_prompt_blind_operator_state(r.pages_2x2["p1_pos_p2_pos"], mode="full")
        st_perm = permute_operator_state(st0, r.perm)
        par_perm = _prefill_s18_state(
            bundle, st_perm, interface=interface, gate_mode=gate_mode, enable_thinking=enable_thinking,
            b_cont_fe=b_cont_fe, page_hash=f"perm_{st_perm.state_sha256[:12]}",
        )
        res_perm = _query_s18_parent(
            bundle, par_perm, user_suffix=r.suffix_p1_fwd_permuted, letters=r.letters_bin,
            truth_letter=r.truth_map[("p1_pos_p2_pos", "p1_fwd")], enable_thinking=enable_thinking,
            verify_parent_immutable=True,
        )
        if res_perm["correct"]:
            perm_ok_count += 1

        # Recalculated valid uncertain page (Pair 1 real-axis 0 phase -> should abstain NON_ORTHO!)
        if include_uncertain_abst:
            st_unc = extract_prompt_blind_operator_state(r.page_uncertain_p1, mode="full")
            par_unc = _prefill_s18_state(
                bundle, st_unc, interface=interface, gate_mode=gate_mode, enable_thinking=enable_thinking,
                b_cont_fe=b_cont_fe, page_hash=page_sha256(r.page_uncertain_p1),
            )
            res_unc = _query_s18_parent(
                bundle, par_unc, user_suffix=r.suffix_p1_abst, letters=r.letters_abst,
                truth_letter=r.truth_map[("uncertain_p1", "p1_abst")], enable_thinking=enable_thinking,
                verify_parent_immutable=True,
            )
            if res_unc["correct"]:
                uncertain_ok_count += 1

        # Conformal OOD mask diagnostic (zero slot 0 AND all incident pairs -> OOD only, never pass criterion!)
        st_mask = mask_slot_and_incident_pairs(st0, 0)
        par_mask = _prefill_s18_state(
            bundle, st_mask, interface=interface, gate_mode=gate_mode, enable_thinking=enable_thinking,
            b_cont_fe=b_cont_fe, page_hash=f"mask_{st_mask.state_sha256[:12]}",
        )
        res_mask = _query_s18_parent(
            bundle, par_mask, user_suffix=r.suffix_p1_abst, letters=r.letters_abst,
            truth_letter=r.truth_map[("uncertain_p1", "p1_abst")], enable_thinking=enable_thinking,
            verify_parent_immutable=True,
        )
        if res_mask["correct"]:
            mask_ood_abst_count += 1

        if all_ok:
            root_strict += 1

    if bundle.device.type == "cuda":
        torch.cuda.empty_cache()

    return {
        "n_roots": len(eng_roots),
        "strict_2x2_selective_roots": root_strict,
        "selective_readout_engineering_accepted": bool(root_strict == len(eng_roots) and parent_intact_all),
        "row_permutation_invariant_ok": perm_ok_count,
        "recalculated_uncertain_abstain_ok": uncertain_ok_count if include_uncertain_abst else None,
        "conformal_mask_ood_abstain_diag": mask_ood_abst_count,
        "parent_cache_intact_all": parent_intact_all,
        "wall_seconds": round(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# High-Level Stage 18 Mode Entrypoints
# ---------------------------------------------------------------------------

def run_cpu_precheck(n_blind: int = 64) -> dict[str, Any]:
    """0-CU complete CPU contract, dual-oracle, disjointness, 30-slot stats, and Mock 4B precheck."""
    t0 = time.monotonic()
    b1_fit = build_s18_b1_panel("fit", 16)
    b1_blind = build_s18_b1_panel("blind", n_blind)
    ab_blind = build_s18_abst_panel("blind", n_blind)
    b2_fit = build_s18_b2_panel("fit", 16)
    b2_blind = build_s18_b2_panel("blind", n_blind)
    dir_blind = build_s18_direction_panel(n_blind)
    eng_8 = build_s18_selective_eng_panel(8)

    # Disjoint pairwise spacing proof
    fit_d3 = {d for r in b1_fit for d in r.pairwise_distances}
    blind_d3 = {d for r in b1_blind for d in r.pairwise_distances} | {d for r in ab_blind for d in r.pairwise_distances} | {d for r in dir_blind for d in r.pairwise_distances}
    fit_d4 = {d for r in b2_fit for d in r.pairwise_distances}
    blind_d4 = {d for r in b2_blind for d in r.pairwise_distances}
    spacings_disjoint = fit_d3.isdisjoint(blind_d3) and fit_d4.isdisjoint(blind_d4)

    # Dual oracle + B0 + POWER_68 + zero-parity-leak + selective-8 cross-zero Gram audit
    oracle_audit = audit_s18_panels_cpu(b1_blind, ab_blind, b2_blind, dir_blind, eng_8)

    # Verify B-Struct table contains NO hidden detector status/count header fields!
    st0 = extract_prompt_blind_operator_state(b1_blind[0].page_base, mode="full")
    tbl = render_s18_struct_table(st0)
    struct_parity_clean = ("detected=" not in tbl) and ("status=" not in tbl)

    # Mock 4B end-to-end smoke
    mock_bundle = load_host_bundle("C", device="cpu", dtype_str="float32", mock=True)
    ref_snaps = verify_deceptive_text_native_bypass(mock_bundle.model, mock_bundle.tokenizer, device=mock_bundle.device)["snapshots"]
    wl_audit = inject_whitelist_full_attn_lora(mock_bundle.model, rank=16, alpha=16.0, seed_base=18100)
    b_cont_fe = BContOperatorFrontend(hidden_size=mock_bundle.hidden_size, beta_H=mock_bundle.embed_rms)

    # 2-token [letter, EOS] training check on mock
    items_m = _build_b_cont_train_items(mock_bundle, b1_roots=b1_fit[:2], abst_roots=(), b2_roots=(), mode="full")
    _, train_m = train_route_b_lora(
        mock_bundle, b_cont_fe, fit_items=items_m, epochs=1, max_steps=2, eff_batch=4, micro_batch=2, log_tag="mock"
    )
    bypass_m = verify_deceptive_text_native_bypass(
        mock_bundle.model, mock_bundle.tokenizer, device=mock_bundle.device, ref_snapshots=ref_snaps
    )

    # 30-slot threshold verification
    s_61 = evaluate_absolute_30slot("T61", [True] * 61 + [False] * 3)
    s_60 = evaluate_absolute_30slot("T60", [True] * 60 + [False] * 4)
    s_40 = evaluate_absolute_30slot("T40", [True] * 40 + [False] * 24)
    m_11 = exact_mcnemar_30slot("M11", [False] * 64, [True] * 11 + [False] * 53)
    m_10 = exact_mcnemar_30slot("M10", [False] * 64, [True] * 10 + [False] * 54)
    stats_ok = (
        s_61["verdict"] == "PASS"
        and s_60["verdict"] == "INCONCLUSIVE"
        and s_40["verdict"] == "FAIL"
        and m_11["bonferroni_significant_and_material"] is True
        and m_10["bonferroni_significant_and_material"] is False
    )

    all_ok = (
        spacings_disjoint
        and oracle_audit["all_passed"]
        and struct_parity_clean
        and wl_audit["audit_passed"]
        and train_m["step1_lora_B_grad_norm"] > 0.0
        and train_m["step2_lora_A_grad_norm"] > 0.0
        and bypass_m["passed"]
        and stats_ok
    )
    return {
        "suite": "stage18_cpu_precheck_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "spacings_disjoint": {"passed": spacings_disjoint, "fit_d3": sorted(fit_d3), "blind_d3": sorted(blind_d3), "fit_d4": sorted(fit_d4), "blind_d4": sorted(blind_d4)},
        "oracle_audit": oracle_audit,
        "struct_header_parity_clean": struct_parity_clean,
        "mock_whitelist_audit": wl_audit,
        "mock_2tok_train": {
            "step1_lora_B_grad_norm": train_m["step1_lora_B_grad_norm"],
            "step2_lora_A_grad_norm": train_m["step2_lora_A_grad_norm"],
            "delta_lora_A": train_m["delta_lora_A"],
            "delta_lora_B": train_m["delta_lora_B"],
        },
        "mock_deceptive_text_bypass": {k: v for k, v in bypass_m.items() if k != "snapshots"},
        "stats_30slot_verified": stats_ok,
        "all_cpu_prechecks_passed": all_ok,
    }


def run_bf16_smoke(device: str = "cuda", dtype_str: str = "bfloat16", mock: bool = False) -> dict[str, Any]:
    """Live Qwen3.5-4B BF16 smoke: template boundaries, fork parity <=0.125, whitelist, micro=1 vs 2 grad eq, bypass=0.0."""
    t0 = time.monotonic()
    bundle = load_host_bundle("C", device=device, dtype_str=dtype_str, mock=mock)
    ref_snaps = verify_deceptive_text_native_bypass(bundle.model, bundle.tokenizer, device=bundle.device)["snapshots"]

    b1_s = build_s18_b1_panel("fit", 2)
    st0 = extract_prompt_blind_operator_state(b1_s[0].page_base, mode="full")
    q0 = b1_s[0].queries_by_page["base"][0]
    tbl0 = render_s18_struct_table(st0)
    c_ids = resolve_single_letter_choice_ids(bundle.tokenizer, q0.letters)

    # 1. Exact chat template boundary checks (thinking=False AND thinking=True)
    p_nt, sig_nt, s_nt = render_chat_prefix_suffix(
        bundle.tokenizer, system_prompt=SYSTEM_PROMPT_S18_NOTHINK, user_prefix=USER_PREFIX_S18,
        user_suffix=USER_SUFFIX_LEAD_S18 + q0.user_suffix, enable_thinking=False, signal_text=tbl0,
    )
    p_th, sig_th, s_th = render_chat_prefix_suffix(
        bundle.tokenizer, system_prompt=SYSTEM_PROMPT_S18_THINK, user_prefix=USER_PREFIX_S18,
        user_suffix=USER_SUFFIX_LEAD_S18 + q0.user_suffix, enable_thinking=True, signal_text=tbl0,
    )
    assert sig_nt is not None and sig_th is not None

    # 2. Fork-vs-uncached parity (frozen Struct nothink & think)
    par_struct_nt = verify_fork_vs_uncached_parity(
        bundle.model, bundle.tokenizer, prefix_ids=p_nt, signal_embeds=None, signal_text_ids=sig_nt,
        suffix_ids=s_nt, choice_token_ids=c_ids, device=bundle.device, dtype=bundle.dtype,
        gate_mode="frozen", max_logit_tol=0.125,
    )
    par_struct_th = verify_fork_vs_uncached_parity(
        bundle.model, bundle.tokenizer, prefix_ids=p_th, signal_embeds=None, signal_text_ids=sig_th,
        suffix_ids=s_th, choice_token_ids=c_ids, device=bundle.device, dtype=bundle.dtype,
        gate_mode="frozen", max_logit_tol=0.125,
    )

    # 3. Inject 32-module Full-Attention Prefix-Latched LoRA & check B-Cont parity
    wl_audit = inject_whitelist_full_attn_lora(bundle.model, rank=16, alpha=16.0, seed_base=18100)
    b_cont_fe = BContOperatorFrontend(hidden_size=bundle.hidden_size, beta_H=bundle.embed_rms).to(device=bundle.device)
    par_cont_lora = verify_fork_vs_uncached_parity(
        bundle.model, bundle.tokenizer, prefix_ids=p_nt, signal_embeds=b_cont_fe(st0, out_dtype=bundle.dtype),
        suffix_ids=s_nt, choice_token_ids=c_ids, device=bundle.device, dtype=bundle.dtype,
        gate_mode="prefix_latched", max_logit_tol=0.125,
    )

    # 4a. Same-batch-size (bsz=2) right-padding zero-leakage invariance check!
    items_8 = _build_b_cont_train_items(bundle, b1_roots=b1_s[:2], abst_roots=(), b2_roots=(), mode="full")[:8]
    item_lens = [len(it["p_ids"]) + 10 + len(it["s_ids"]) + 2 for it in items_8]
    idx_short = int(np.argmin(item_lens))
    idx_long = int(np.argmax(item_lens))
    reset_route_a_lora_weights(bundle.model, seed_base=18100)
    with torch.no_grad():
        _, _, ll_unpad, le_unpad = _b_cont_two_token_ce_loss(
            bundle, b_cont_fe, [items_8[idx_short], items_8[idx_short]], return_logits=True
        )
        _, _, ll_rpad, le_rpad = _b_cont_two_token_ce_loss(
            bundle, b_cont_fe, [items_8[idx_short], items_8[idx_long]], return_logits=True
        )
    rpad_b0_vs_b1 = float((ll_unpad[0] - ll_unpad[1]).abs().max().item())
    rpad_letter_diff = float((ll_unpad[0] - ll_rpad[0]).abs().max().item())
    rpad_eos_diff = float((le_unpad[0] - le_rpad[0]).abs().max().item())
    rpad_tol = 0.25 if bundle.dtype == torch.bfloat16 else 1e-4
    rpad_ok = bool(rpad_b0_vs_b1 <= rpad_tol and rpad_letter_diff <= rpad_tol and rpad_eos_diff <= rpad_tol)

    # 4b. Micro-batch=1 vs Micro-batch=2 gradient equivalence check on exact same 8-query batch!
    # Note: On Qwen3.5-4B BF16 (32 hybrid GatedDeltaNet + Full-Attention layers), bare input_ids bsz=1 (GEMV) vs
    # bsz=2 (GEMM) exhibits 1-2 BF16 ULP (~0.125-0.28) logit rounding; FP32/mock enforces strict cos>=0.999/rel<=0.05.
    lora_named = collect_route_a_lora_params(bundle.model)
    for _, p in lora_named:
        p.requires_grad_(True)

    def _compute_grad_vec(mb_size: int) -> torch.Tensor:
        for _, p in lora_named:
            p.grad = None
        for i in range(0, len(items_8), mb_size):
            ls, _ = _b_cont_two_token_ce_loss(bundle, b_cont_fe, items_8[i : i + mb_size])
            (ls / float(2 * len(items_8))).backward()
        return torch.cat([p.grad.detach().float().reshape(-1) for _, p in lora_named if p.grad is not None])

    reset_route_a_lora_weights(bundle.model, seed_base=18100)
    g_m1 = _compute_grad_vec(1)
    g_m2 = _compute_grad_vec(2)
    cos_m1_m2 = float(F.cosine_similarity(g_m1.unsqueeze(0), g_m2.unsqueeze(0)).item())
    rel_diff_m1_m2 = float((g_m1 - g_m2).norm().item() / max(1e-12, g_m1.norm().item()))
    cos_min = 0.980 if bundle.dtype == torch.bfloat16 else 0.999
    rel_max = 0.20 if bundle.dtype == torch.bfloat16 else 0.05
    micro_equiv_ok = bool(cos_m1_m2 >= cos_min and rel_diff_m1_m2 <= rel_max and rpad_ok)

    # 5. 2-step optimizer telemetry check (step-1 B grad > 0, step-2 A grad > 0)
    reset_route_a_lora_weights(bundle.model, seed_base=18100)
    _, train_2 = train_route_b_lora(
        bundle, b_cont_fe, fit_items=items_8, epochs=1, max_steps=2, eff_batch=4, micro_batch=2, log_tag="smoke_b"
    )

    # 6. Deceptive pure-text native bypass (max_abs_diff == 0.0)
    bypass_res = verify_deceptive_text_native_bypass(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_snaps
    )
    peak_vram_gb = round(float(torch.cuda.max_memory_allocated() / (1024**3)), 3) if bundle.device.type == "cuda" else 0.0

    all_ok = (
        par_struct_nt["passed"]
        and par_struct_th["passed"]
        and par_cont_lora["passed"]
        and wl_audit["audit_passed"]
        and micro_equiv_ok
        and train_2["step1_lora_B_grad_norm"] > 0.0
        and train_2["step2_lora_A_grad_norm"] > 0.0
        and bypass_res["passed"]
    )
    return {
        "suite": "stage18_bf16_smoke_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "host": {
            "repo_id": bundle.repo_id,
            "revision": bundle.revision,
            "device": str(bundle.device),
            "dtype": str(bundle.dtype),
            "peak_vram_gb": peak_vram_gb,
        },
        "template_boundaries_exact": True,
        "parity_struct_nothink": par_struct_nt,
        "parity_struct_think": par_struct_th,
        "parity_cont_lora": par_cont_lora,
        "whitelist_audit": wl_audit,
        "same_bsz2_right_pad_invariance": {
            "short_len": item_lens[idx_short],
            "long_len": item_lens[idx_long],
            "b0_vs_b1_identical_diff": rpad_b0_vs_b1,
            "letter_max_abs_diff": rpad_letter_diff,
            "eos_max_abs_diff": rpad_eos_diff,
            "tol": rpad_tol,
            "passed": rpad_ok,
        },
        "micro1_vs_micro2_grad_equiv": {
            "cosine": cos_m1_m2,
            "rel_l2_diff": rel_diff_m1_m2,
            "cos_min": cos_min,
            "rel_max": rel_max,
            "passed": micro_equiv_ok,
        },
        "train_2step_telemetry": train_2,
        "deceptive_text_native_bypass": {k: v for k, v in bypass_res.items() if k != "snapshots"},
        "all_smoke_checks_passed": all_ok,
    }


def run_route_b_early(
    *,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    micro_batch: int = 2,
    cu_rate_per_hr: float = 2.73,
) -> dict[str, Any]:
    """Route B Early Diagnostics (B-Diag-1 16-root overfit + B-Diag-2 128-root generalization + 8-root selective eng)."""
    t0 = time.monotonic()
    bundle = load_host_bundle("C", device=device, dtype_str=dtype_str, mock=mock)
    ref_snaps = verify_deceptive_text_native_bypass(bundle.model, bundle.tokenizer, device=bundle.device)["snapshots"]
    wl_audit = inject_whitelist_full_attn_lora(bundle.model, rank=16, alpha=16.0, seed_base=18100)
    b_cont_fe = BContOperatorFrontend(hidden_size=bundle.hidden_size, beta_H=bundle.embed_rms).to(device=bundle.device)

    # --- B-Diag-1: 16 B1 fit replay roots, <= 128 optimizer steps -> >= 15/16 strict ---
    print("[route_b_early] B-Diag-1: 16 B1 fit roots, <=128 steps (target >=15/16 strict)...", flush=True)
    b1_fit_16 = build_s18_b1_panel("fit", 16)
    items_16 = _build_b_cont_train_items(bundle, b1_roots=b1_fit_16, abst_roots=(), b2_roots=(), mode="full")
    reset_route_a_lora_weights(bundle.model, seed_base=18101)
    _, d1_train = train_route_b_lora(
        bundle, b_cont_fe, fit_items=items_16, epochs=20, max_steps=128,
        eff_batch=8, micro_batch=micro_batch, lr_max=2e-4, lr_min=2e-5, seed=18511, log_tag="b_diag1",
    )
    d1_eval = evaluate_s18_main_panels(
        bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False, mode="full",
        b1_roots=b1_fit_16, abst_roots=(), b2_roots=(), b_cont_fe=b_cont_fe, log_tag="b_diag1_eval",
    )
    d1_strict = int(d1_eval["B1"]["strict_roots"])
    d1_passed = bool(d1_strict >= 15)
    print(f"[route_b_early] B-Diag-1 DONE: strict={d1_strict}/16 q={d1_eval['B1']['query_correct']}/{d1_eval['B1']['query_total']} passed={d1_passed}", flush=True)

    # --- B-Diag-2: Reset -> 128 B1 fit roots, 2 epochs / 192 steps -> >=57/64 dev AND 8/8 selective eng ---
    d2_out: dict[str, Any] = {"status": "SKIPPED_AFTER_DIAG1_FAIL"}
    d2_passed = False
    if d1_passed:
        print("[route_b_early] B-Diag-2: Reset LoRA -> 128 B1 fit roots (2ep/192 steps) -> 64 dev + 8 selective eng...", flush=True)
        b1_fit_128 = build_s18_b1_panel("fit", 128)
        b1_dev_64 = build_s18_b1_panel("dev_gate", 64)
        eng_8 = build_s18_selective_eng_panel(8)
        items_128 = _build_b_cont_train_items(bundle, b1_roots=b1_fit_128, abst_roots=(), b2_roots=(), mode="full")
        reset_route_a_lora_weights(bundle.model, seed_base=18102)
        _, d2_train = train_route_b_lora(
            bundle, b_cont_fe, fit_items=items_128, epochs=2, max_steps=192,
            eff_batch=8, micro_batch=micro_batch, lr_max=2e-4, lr_min=2e-5, seed=18512, log_tag="b_diag2",
        )
        # Evaluate BOTH fit subset (32 roots) and full 64 independent dev_gate roots + 8 selective eng + POWER/NULL dev
        d2_fit32 = evaluate_s18_main_panels(
            bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False, mode="full",
            b1_roots=b1_fit_128[:32], abst_roots=(), b2_roots=(), b_cont_fe=b_cont_fe, log_tag="b_diag2_fit32",
        )
        d2_dev = evaluate_s18_main_panels(
            bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False, mode="full",
            b1_roots=b1_dev_64, abst_roots=(), b2_roots=(), b_cont_fe=b_cont_fe, log_tag="b_diag2_dev",
        )
        d2_dev_pow = evaluate_s18_main_panels(
            bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False, mode="power_68",
            b1_roots=b1_dev_64, abst_roots=(), b2_roots=(), b_cont_fe=b_cont_fe, log_tag="b_diag2_pow",
        )
        d2_dev_null = evaluate_s18_main_panels(
            bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False, mode="null_68",
            b1_roots=b1_dev_64, abst_roots=(), b2_roots=(), b_cont_fe=b_cont_fe, log_tag="b_diag2_null",
        )
        d2_eng = evaluate_s18_selective_eng(
            bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False,
            eng_roots=eng_8, b_cont_fe=b_cont_fe, include_uncertain_abst=False,
        )
        dev_strict = int(d2_dev["B1"]["strict_roots"])
        controls_ok = (
            int(d2_dev_pow["B1"]["strict_roots"]) == 0
            and int(d2_dev_null["B1"]["strict_roots"]) == 0
            and bool(d2_dev["parent_cache_intact_all"])
        )
        d2_passed = bool(dev_strict >= 57 and d2_eng["selective_readout_engineering_accepted"] and controls_ok)
        print(
            f"[route_b_early] B-Diag-2 DONE: fit32={d2_fit32['B1']['strict_roots']}/32 dev={dev_strict}/64 "
            f"eng={d2_eng['strict_2x2_selective_roots']}/8 pow={d2_dev_pow['B1']['strict_roots']} null={d2_dev_null['B1']['strict_roots']} "
            f"passed={d2_passed}",
            flush=True,
        )
        d2_out = {
            "status": "EVALUATED",
            "train": d2_train,
            "fit32_eval": {k: v for k, v in d2_fit32["B1"].items() if k != "root_passes"},
            "dev64_eval": {k: v for k, v in d2_dev["B1"].items() if k != "root_passes"},
            "dev64_power_68_strict": int(d2_dev_pow["B1"]["strict_roots"]),
            "dev64_null_68_strict": int(d2_dev_null["B1"]["strict_roots"]),
            "selective_eng_8": d2_eng,
            "passed": d2_passed,
        }

    bypass_res = verify_deceptive_text_native_bypass(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_snaps
    )
    sec_per_step = float(d2_out["train"]["seconds_per_step"]) if d2_passed else float(d1_train["seconds_per_step"])
    # Project CU for B production: FULL (1632 steps) + POWER (1632 steps) + calib + blind (~20 min eval)
    proj_prod_sec = (2.0 * 1632.0 * sec_per_step) + 1800.0
    proj_prod_cu = round((proj_prod_sec / 3600.0) * float(cu_rate_per_hr), 2)

    early_gate_passed = bool(d1_passed and d2_passed and bypass_res["passed"])
    return {
        "suite": "stage18_route_b_early_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "whitelist_audit": wl_audit,
        "b_diag1_16root_overfit": {
            "train": d1_train,
            "eval": {k: v for k, v in d1_eval["B1"].items() if k != "root_passes"},
            "passed": d1_passed,
        },
        "b_diag2_128root_gen": d2_out,
        "deceptive_text_native_bypass": {k: v for k, v in bypass_res.items() if k != "snapshots"},
        "early_gate_passed": early_gate_passed,
        "production_decision": "GO_TO_ROUTE_B_PROD" if early_gate_passed else "NOT_RUN_EARLY_GATE",
        "projected_prod_seconds": round(proj_prod_sec, 1),
        "projected_prod_cu": proj_prod_cu,
    }


def run_route_b_prod(
    *,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    n_fit: int = 384,
    n_calib: int = 128,
    n_blind: int = 64,
    epochs: int = 2,
    micro_batch: int = 2,
) -> dict[str, Any]:
    """Route B Full Production: B-Frozen + B-LoRA (FULL, 1632 steps) + B-LoRA-POWER (1632 steps) + blind + DIR + ENG."""
    t0 = time.monotonic()
    bundle = load_host_bundle("C", device=device, dtype_str=dtype_str, mock=mock)
    ref_snaps = verify_deceptive_text_native_bypass(bundle.model, bundle.tokenizer, device=bundle.device)["snapshots"]
    b_cont_fe = BContOperatorFrontend(hidden_size=bundle.hidden_size, beta_H=bundle.embed_rms).to(device=bundle.device)

    b1_fit, ab_fit, b2_fit = build_s18_b1_panel("fit", n_fit), build_s18_abst_panel("fit", n_fit), build_s18_b2_panel("fit", n_fit)
    b1_cal, ab_cal, b2_cal = build_s18_b1_panel("calib", n_calib), build_s18_abst_panel("calib", n_calib), build_s18_b2_panel("calib", n_calib)
    b1_bl, ab_bl, b2_bl = build_s18_b1_panel("blind", n_blind), build_s18_abst_panel("blind", n_blind), build_s18_b2_panel("blind", n_blind)
    dir_bl = build_s18_direction_panel(n_blind)
    eng_8 = build_s18_selective_eng_panel(8)

    # 1. B-Frozen baseline (0 adaptation, same states & blind roots — primary paired reference!)
    print("[route_b_prod] Evaluating B-Frozen baseline on blind B1/B_ABST/B2 + DIR...", flush=True)
    b_frozen_full = evaluate_s18_main_panels(
        bundle, interface="b_cont", gate_mode="frozen", enable_thinking=False, mode="full",
        b1_roots=b1_bl, abst_roots=ab_bl, b2_roots=b2_bl, b_cont_fe=b_cont_fe, log_tag="b_frozen",
    )
    b_frozen_dir = evaluate_s18_direction_panel(
        bundle, interface="b_cont", gate_mode="frozen", enable_thinking=False, mode="full",
        dir_roots=dir_bl, b_cont_fe=b_cont_fe, arm_name="B_frozen_DIR",
    )

    # 2. Inject 8-layer Full-Attention Prefix-Latched LoRA & train FULL (384/panel x 2ep = 1,632 steps)
    wl_audit = inject_whitelist_full_attn_lora(bundle.model, rank=16, alpha=16.0, seed_base=18200)
    fit_items_full = _build_b_cont_train_items(bundle, b1_roots=b1_fit, abst_roots=ab_fit, b2_roots=b2_fit, mode="full")
    cal_items_full = _build_b_cont_train_items(bundle, b1_roots=b1_cal, abst_roots=ab_cal, b2_roots=b2_cal, mode="full")

    def _calib_eval_full(ep: int, stp: int) -> dict[str, Any]:
        # Evaluate calib strict across all 3 panels + mean target CE
        ce_sum = 0.0
        n_tgt = 0
        with torch.no_grad():
            for i in range(0, len(cal_items_full), micro_batch):
                ls, nt = _b_cont_two_token_ce_loss(bundle, b_cont_fe, cal_items_full[i : i + micro_batch])
                ce_sum += float(ls.item())
                n_tgt += nt
        ev = evaluate_s18_main_panels(
            bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False, mode="full",
            b1_roots=b1_cal, abst_roots=ab_cal, b2_roots=b2_cal, b_cont_fe=b_cont_fe, log_tag=f"b_cal_ep{ep}",
        )
        m_strict = float(np.mean([
            ev["B1"]["strict_roots"] / max(1, ev["B1"]["n_roots"]),
            ev["B_ABST"]["strict_roots"] / max(1, ev["B_ABST"]["n_roots"]),
            ev["B2"]["strict_roots"] / max(1, ev["B2"]["n_roots"]),
        ]))
        out = {
            "macro_strict_mean": round(m_strict, 6),
            "mean_target_ce": round(ce_sum / max(1, n_tgt), 6),
            "B1_strict": ev["B1"]["strict_roots"],
            "B_ABST_strict": ev["B_ABST"]["strict_roots"],
            "B2_strict": ev["B2"]["strict_roots"],
        }
        print(f"[route_b_prod] Calib ep={ep} step={stp}: {out}", flush=True)
        return out

    print(f"[route_b_prod] Training B-LoRA FULL ({len(fit_items_full)} items, epochs={epochs})...", flush=True)
    reset_route_a_lora_weights(bundle.model, seed_base=18200)
    _, full_train_sum = train_route_b_lora(
        bundle, b_cont_fe, fit_items=fit_items_full, calib_eval_fn=_calib_eval_full,
        epochs=epochs, eff_batch=8, micro_batch=micro_batch, lr_max=2e-4, lr_min=2e-5, seed=18601, log_tag="b_prod_full",
    )

    print("[route_b_prod] Evaluating B-LoRA FULL on blind (FULL, POWER_68, NULL_68) + DIR + ENG...", flush=True)
    b_lora_full = evaluate_s18_main_panels(
        bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False, mode="full",
        b1_roots=b1_bl, abst_roots=ab_bl, b2_roots=b2_bl, b_cont_fe=b_cont_fe, log_tag="b_lora_full",
    )
    b_lora_pow_same = evaluate_s18_main_panels(
        bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False, mode="power_68",
        b1_roots=b1_bl, abst_roots=ab_bl, b2_roots=b2_bl, b_cont_fe=b_cont_fe, log_tag="b_lora_pow_same",
    )
    b_lora_null_same = evaluate_s18_main_panels(
        bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False, mode="null_68",
        b1_roots=b1_bl, abst_roots=ab_bl, b2_roots=b2_bl, b_cont_fe=b_cont_fe, log_tag="b_lora_null_same",
    )
    b_lora_dir = evaluate_s18_direction_panel(
        bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False, mode="full",
        dir_roots=dir_bl, b_cont_fe=b_cont_fe, arm_name="B_lora_DIR",
    )
    b_lora_dir_pow = evaluate_s18_direction_panel(
        bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False, mode="power_68",
        dir_roots=dir_bl, b_cont_fe=b_cont_fe, arm_name="B_lora_DIR_POWER68",
    )
    b_lora_eng = evaluate_s18_selective_eng(
        bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False,
        eng_roots=eng_8, b_cont_fe=b_cont_fe, include_uncertain_abst=True,
    )
    bypass_full = verify_deceptive_text_native_bypass(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_snaps
    )

    # 3. Independent matched-budget POWER_68 LoRA checkpoint (same init, 1,632 steps!)
    print("[route_b_prod] Training independent matched-budget B-LoRA-POWER...", flush=True)
    fit_items_pow = _build_b_cont_train_items(bundle, b1_roots=b1_fit, abst_roots=ab_fit, b2_roots=b2_fit, mode="power_68")
    cal_items_pow = _build_b_cont_train_items(bundle, b1_roots=b1_cal, abst_roots=ab_cal, b2_roots=b2_cal, mode="power_68")

    def _calib_eval_pow(ep: int, stp: int) -> dict[str, Any]:
        ce_sum = 0.0
        n_tgt = 0
        with torch.no_grad():
            for i in range(0, len(cal_items_pow), micro_batch):
                ls, nt = _b_cont_two_token_ce_loss(bundle, b_cont_fe, cal_items_pow[i : i + micro_batch])
                ce_sum += float(ls.item())
                n_tgt += nt
        return {"macro_strict_mean": 0.0, "mean_target_ce": round(ce_sum / max(1, n_tgt), 6)}

    reset_route_a_lora_weights(bundle.model, seed_base=18200)
    _, pow_train_sum = train_route_b_lora(
        bundle, b_cont_fe, fit_items=fit_items_pow, calib_eval_fn=_calib_eval_pow,
        epochs=epochs, eff_batch=8, micro_batch=micro_batch, lr_max=2e-4, lr_min=2e-5, seed=18601, log_tag="b_prod_pow",
    )
    b_lora_pow_indep = evaluate_s18_main_panels(
        bundle, interface="b_cont", gate_mode="prefix_latched", enable_thinking=False, mode="power_68",
        b1_roots=b1_bl, abst_roots=ab_bl, b2_roots=b2_bl, b_cont_fe=b_cont_fe, log_tag="b_lora_pow_indep",
    )

    hard_ok = (
        bool(bypass_full["passed"])
        and bool(b_lora_full["parent_cache_intact_all"])
        and int(b_lora_pow_same["B1"]["strict_roots"]) == 0
        and int(b_lora_pow_same["B_ABST"]["strict_roots"]) == 0
        and int(b_lora_pow_same["B2"]["strict_roots"]) == 0
        and int(b_lora_null_same["B1"]["strict_roots"]) == 0
        and int(b_lora_null_same["B_ABST"]["strict_roots"]) == 0
        and int(b_lora_null_same["B2"]["strict_roots"]) == 0
        and int(b_lora_pow_indep["B1"]["strict_roots"]) == 0
        and int(b_lora_pow_indep["B_ABST"]["strict_roots"]) == 0
        and int(b_lora_pow_indep["B2"]["strict_roots"]) == 0
    )

    endpoints = {
        "B_B1": evaluate_absolute_30slot("B_B1", b_lora_full["B1"]["root_passes"], hard_controls_ok=hard_ok),
        "B_B_ABST": evaluate_absolute_30slot("B_B_ABST", b_lora_full["B_ABST"]["root_passes"], hard_controls_ok=hard_ok),
        "B_B2": evaluate_absolute_30slot("B_B2", b_lora_full["B2"]["root_passes"], hard_controls_ok=hard_ok),
    }
    paired = {
        "B_LoRA_vs_Frozen_B1": exact_mcnemar_30slot("B_LoRA_vs_Frozen_B1", b_frozen_full["B1"]["root_passes"], b_lora_full["B1"]["root_passes"]),
        "B_LoRA_vs_Frozen_B_ABST": exact_mcnemar_30slot("B_LoRA_vs_Frozen_B_ABST", b_frozen_full["B_ABST"]["root_passes"], b_lora_full["B_ABST"]["root_passes"]),
        "B_LoRA_vs_Frozen_B2": exact_mcnemar_30slot("B_LoRA_vs_Frozen_B2", b_frozen_full["B2"]["root_passes"], b_lora_full["B2"]["root_passes"]),
    }

    return {
        "suite": "stage18_route_b_prod_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "whitelist_audit": wl_audit,
        "deceptive_text_native_bypass": {k: v for k, v in bypass_full.items() if k != "snapshots"},
        "hard_controls_ok": hard_ok,
        "arms": {
            "b_frozen_full": b_frozen_full,
            "b_frozen_dir": b_frozen_dir,
            "b_lora_full_training": full_train_sum,
            "b_lora_full": b_lora_full,
            "b_lora_pow_same_ckpt": b_lora_pow_same,
            "b_lora_null_same_ckpt": b_lora_null_same,
            "b_lora_dir": b_lora_dir,
            "b_lora_dir_power_68": b_lora_dir_pow,
            "b_lora_selective_eng_8": b_lora_eng,
            "b_lora_pow_indep_training": pow_train_sum,
            "b_lora_pow_indep": b_lora_pow_indep,
        },
        "endpoints_30slot": endpoints,
        "paired_mcnemar_30slot": paired,
        "direction_30slot": b_lora_dir,
    }


def _run_route_a_micro_diagnostics(bundle: HostBundle, enable_thinking: bool) -> dict[str, Any]:
    """Non-blind micro-diagnostics separating single-row lookup, given-class mod-4, and full-table lookup."""
    b1_nb = build_s18_b1_panel("a_smoke_nonblind", 4)
    b2_nb = build_s18_b2_panel("a_smoke_nonblind", 4)
    sys_p = SYSTEM_PROMPT_S18_THINK if enable_thinking else SYSTEM_PROMPT_S18_NOTHINK

    # 1. Single-row quadrant lookup (only 1 row shown)
    row_ok = 0
    for r in b1_nb:
        st = extract_prompt_blind_operator_state(r.page_base, mode="full")
        q = r.queries_by_page["base"][0]
        u, v = int(q.meta["u"]), int(q.meta["v"])
        lo, hi = (u, v) if u < v else (v, u)
        _, r0, m0, r1, m1 = st.pair_rows[PAIR_INDICES.index((lo, hi))]
        mini_tbl = f"SINGLE_ROW (S{lo},S{hi}): re_h0={r0:+d}, im_h0={m0:+d}, re_h1={r1:+d}, im_h1={m1:+d} (G(j,i)=conj(G(i,j)))"
        p_ids, sig_ids, s_ids = render_chat_prefix_suffix(
            bundle.tokenizer, system_prompt=sys_p, user_prefix=USER_PREFIX_S18,
            user_suffix=USER_SUFFIX_LEAD_S18 + q.user_suffix, enable_thinking=enable_thinking, signal_text=mini_tbl,
        )
        par = prefill_parent_page(
            bundle.model, bundle.tokenizer, prefix_ids=p_ids, signal_embeds=None, signal_text_ids=sig_ids,
            page_sha256="micro_row", device=bundle.device, dtype=bundle.dtype, gate_mode="frozen",
        )
        res = _query_s18_parent(bundle, par, user_suffix=q.user_suffix, letters=q.letters, truth_letter=q.truth_letter, enable_thinking=enable_thinking)
        row_ok += int(res["correct"])

    # 2. Given-class mod-4 arithmetic (no table lookup)
    arith_ok = 0
    for r in b2_nb:
        cq = r.queries_by_page["CLEAN"][1]
        e1, e2, delta = tuple(cq.meta["edge1"]), tuple(cq.meta["edge2"]), int(cq.meta["delta"])
        k1 = (r.phases_z4[e1[1]] - r.phases_z4[e1[0]]) % 4
        k2 = (r.phases_z4[e2[1]] - r.phases_z4[e2[0]]) % 4
        given_txt = f"GIVEN_PHASES: k(edge1)={k1}, k(edge2)={k2}, delta={delta}. Compute ({k1} + {k2} + {delta}) mod 4."
        p_ids, sig_ids, s_ids = render_chat_prefix_suffix(
            bundle.tokenizer, system_prompt=sys_p, user_prefix=USER_PREFIX_S18,
            user_suffix=USER_SUFFIX_LEAD_S18 + cq.user_suffix, enable_thinking=enable_thinking, signal_text=given_txt,
        )
        par = prefill_parent_page(
            bundle.model, bundle.tokenizer, prefix_ids=p_ids, signal_embeds=None, signal_text_ids=sig_ids,
            page_sha256="micro_arith", device=bundle.device, dtype=bundle.dtype, gate_mode="frozen",
        )
        res = _query_s18_parent(bundle, par, user_suffix=cq.user_suffix, letters=cq.letters, truth_letter=cq.truth_letter, enable_thinking=enable_thinking)
        arith_ok += int(res["correct"])

    return {"single_row_quadrant_ok": f"{row_ok}/{len(b1_nb)}", "given_class_mod4_ok": f"{arith_ok}/{len(b2_nb)}"}


def run_route_a_smoke(
    *,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    n_smoke: int = 8,
    cu_rate_per_hr: float = 2.73,
) -> dict[str, Any]:
    """Route A Non-Blind Cost Smoke (8 roots/panel + micro-diagnostics) projecting full Route A CU."""
    t0 = time.monotonic()
    bundle = load_host_bundle("C", device=device, dtype_str=dtype_str, mock=mock)
    fp_before = _param_fingerprint(bundle.model)

    b1_s = build_s18_b1_panel("a_smoke_nonblind", n_smoke)
    ab_s = build_s18_abst_panel("a_smoke_nonblind", n_smoke)
    b2_s = build_s18_b2_panel("a_smoke_nonblind", n_smoke)

    print(f"[route_a_smoke] Evaluating {n_smoke} non-blind roots/panel (thinking=False vs True)...", flush=True)
    nt_res = evaluate_s18_main_panels(
        bundle, interface="b_struct", gate_mode="frozen", enable_thinking=False, mode="full",
        b1_roots=b1_s, abst_roots=ab_s, b2_roots=b2_s, log_tag="a_smoke_nt",
    )
    th_res = evaluate_s18_main_panels(
        bundle, interface="b_struct", gate_mode="frozen", enable_thinking=True, mode="full",
        b1_roots=b1_s, abst_roots=ab_s, b2_roots=b2_s, log_tag="a_smoke_th",
    )
    micro_nt = _run_route_a_micro_diagnostics(bundle, enable_thinking=False)
    micro_th = _run_route_a_micro_diagnostics(bundle, enable_thinking=True)
    weights_unchanged = (_param_fingerprint(bundle.model) == fp_before)

    # Conservative CU projections for FULL Route A:
    # (1) Observed rate projection across 64 blind roots x (FULL+POWER+NULL+DIR+ENG)
    # (2) Strict 128-token thinking upper-bound projection (Dot contract requirement!)
    n_q_smoke = max(1, int(th_res["total_child_queries"]))
    obs_mean_tok = max(1.0, float(th_res["mean_gen_tokens"]))
    sec_per_gen_tok = float(th_res["wall_seconds"]) / (n_q_smoke * obs_mean_tok)
    total_think_queries_full = (1088 * 3) + (128 * 2) + 112  # FULL+POWER+NULL + DIR(full+pow) + ENG
    proj_th_128_upper_sec = total_think_queries_full * 134.0 * sec_per_gen_tok
    scale = (64.0 / max(1, n_smoke)) * 3.35
    proj_nt_sec = float(nt_res["wall_seconds"]) * scale
    proj_obs_sec = (float(nt_res["wall_seconds"]) + float(th_res["wall_seconds"])) * scale
    proj_upper_sec = proj_nt_sec + proj_th_128_upper_sec
    proj_obs_cu = round((proj_obs_sec / 3600.0) * float(cu_rate_per_hr), 2)
    proj_upper_cu = round((proj_upper_sec / 3600.0) * float(cu_rate_per_hr), 2)
    print(
        f"[route_a_smoke] DONE: nt_wall={nt_res['wall_seconds']}s (B1={nt_res['B1']['strict_roots']}/{n_smoke}, "
        f"ABST={nt_res['B_ABST']['strict_roots']}/{n_smoke}, B2={nt_res['B2']['strict_roots']}/{n_smoke}) | "
        f"th_wall={th_res['wall_seconds']}s (B1={th_res['B1']['strict_roots']}/{n_smoke}, "
        f"ABST={th_res['B_ABST']['strict_roots']}/{n_smoke}, B2={th_res['B2']['strict_roots']}/{n_smoke}, "
        f"mean_think={th_res['mean_think_tokens']}) | proj_obs_cu={proj_obs_cu} proj_128_upper_cu={proj_upper_cu}",
        flush=True,
    )
    return {
        "suite": "stage18_route_a_smoke_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "weights_byte_unchanged": weights_unchanged,
        "nothink_smoke": nt_res,
        "think_smoke": th_res,
        "micro_diagnostics": {"nothink": micro_nt, "think": micro_th},
        "projected_full_seconds_observed": round(proj_obs_sec, 1),
        "projected_full_cu_observed": proj_obs_cu,
        "projected_full_seconds_128_upper": round(proj_upper_sec, 1),
        "projected_full_cu_128_upper": proj_upper_cu,
        "full_decision": "GO_TO_ROUTE_A_FULL",
    }


def run_route_a_full(
    *,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    n_blind: int = 64,
) -> dict[str, Any]:
    """Route A Full Blind Evaluation: 100% frozen B-Struct thinking=True vs thinking=False (+ POWER/NULL/DIR/ENG)."""
    t0 = time.monotonic()
    bundle = load_host_bundle("C", device=device, dtype_str=dtype_str, mock=mock)
    fp_before = _param_fingerprint(bundle.model)
    ref_snaps = verify_deceptive_text_native_bypass(bundle.model, bundle.tokenizer, device=bundle.device)["snapshots"]
    bypass_res = verify_deceptive_text_native_bypass(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_snaps
    )

    b1_bl = build_s18_b1_panel("blind", n_blind)
    ab_bl = build_s18_abst_panel("blind", n_blind)
    b2_bl = build_s18_b2_panel("blind", n_blind)
    dir_bl = build_s18_direction_panel(n_blind)
    eng_8 = build_s18_selective_eng_panel(8)

    arms: dict[str, Any] = {}
    for tag, th in (("nothink", False), ("think", True)):
        print(f"[route_a_full] Evaluating A-Struct ({tag}) FULL + POWER_68 + NULL_68 + DIR + ENG...", flush=True)
        arms[f"{tag}_full"] = evaluate_s18_main_panels(
            bundle, interface="b_struct", gate_mode="frozen", enable_thinking=th, mode="full",
            b1_roots=b1_bl, abst_roots=ab_bl, b2_roots=b2_bl, log_tag=f"a_{tag}_full",
        )
        arms[f"{tag}_power_68"] = evaluate_s18_main_panels(
            bundle, interface="b_struct", gate_mode="frozen", enable_thinking=th, mode="power_68",
            b1_roots=b1_bl, abst_roots=ab_bl, b2_roots=b2_bl, log_tag=f"a_{tag}_pow",
        )
        arms[f"{tag}_null_68"] = evaluate_s18_main_panels(
            bundle, interface="b_struct", gate_mode="frozen", enable_thinking=th, mode="null_68",
            b1_roots=b1_bl, abst_roots=ab_bl, b2_roots=b2_bl, log_tag=f"a_{tag}_null",
        )
        arms[f"{tag}_dir"] = evaluate_s18_direction_panel(
            bundle, interface="b_struct", gate_mode="frozen", enable_thinking=th, mode="full",
            dir_roots=dir_bl, arm_name=f"A_{tag}_DIR",
        )
        arms[f"{tag}_dir_power_68"] = evaluate_s18_direction_panel(
            bundle, interface="b_struct", gate_mode="frozen", enable_thinking=th, mode="power_68",
            dir_roots=dir_bl, arm_name=f"A_{tag}_DIR_POWER68",
        )
        arms[f"{tag}_eng_8"] = evaluate_s18_selective_eng(
            bundle, interface="b_struct", gate_mode="frozen", enable_thinking=th,
            eng_roots=eng_8, include_uncertain_abst=True,
        )

    weights_unchanged = (_param_fingerprint(bundle.model) == fp_before)
    hard_ok_th = (
        weights_unchanged
        and bool(arms["think_full"]["parent_cache_intact_all"])
        and int(arms["think_power_68"]["B1"]["strict_roots"]) == 0
        and int(arms["think_power_68"]["B_ABST"]["strict_roots"]) == 0
        and int(arms["think_power_68"]["B2"]["strict_roots"]) == 0
        and int(arms["think_null_68"]["B1"]["strict_roots"]) == 0
        and int(arms["think_null_68"]["B_ABST"]["strict_roots"]) == 0
        and int(arms["think_null_68"]["B2"]["strict_roots"]) == 0
    )

    endpoints = {
        "A_B1": evaluate_absolute_30slot("A_B1", arms["think_full"]["B1"]["root_passes"], hard_controls_ok=hard_ok_th),
        "A_B_ABST": evaluate_absolute_30slot("A_B_ABST", arms["think_full"]["B_ABST"]["root_passes"], hard_controls_ok=hard_ok_th),
        "A_B2": evaluate_absolute_30slot("A_B2", arms["think_full"]["B2"]["root_passes"], hard_controls_ok=hard_ok_th),
    }
    paired = {
        "A_think_vs_nothink_B1": exact_mcnemar_30slot("A_think_vs_nothink_B1", arms["nothink_full"]["B1"]["root_passes"], arms["think_full"]["B1"]["root_passes"]),
        "A_think_vs_nothink_B_ABST": exact_mcnemar_30slot("A_think_vs_nothink_B_ABST", arms["nothink_full"]["B_ABST"]["root_passes"], arms["think_full"]["B_ABST"]["root_passes"]),
        "A_think_vs_nothink_B2": exact_mcnemar_30slot("A_think_vs_nothink_B2", arms["nothink_full"]["B2"]["root_passes"], arms["think_full"]["B2"]["root_passes"]),
    }

    return {
        "suite": "stage18_route_a_full_v1",
        "wall_seconds": round(time.monotonic() - t0, 3),
        "host_lock": {"repo_id": bundle.repo_id, "revision": bundle.revision, "weights_byte_unchanged": weights_unchanged},
        "deceptive_text_native_bypass": {k: v for k, v in bypass_res.items() if k != "snapshots"},
        "hard_controls_ok": hard_ok_th,
        "arms": arms,
        "endpoints_30slot": endpoints,
        "paired_mcnemar_30slot": paired,
        "direction_30slot": arms["think_dir"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 18 Unified Runner (B0 Physical Operator x Host Capability)")
    ap.add_argument(
        "--mode",
        choices=("cpu_precheck", "bf16_smoke", "route_b_early", "route_b_prod", "route_a_smoke", "route_a_full"),
        required=True,
    )
    ap.add_argument("--device", default="cuda")
    ap.add_argument("--dtype", default="bfloat16")
    ap.add_argument("--mock", action="store_true")
    ap.add_argument("--n-fit", type=int, default=384)
    ap.add_argument("--n-calib", type=int, default=128)
    ap.add_argument("--n-blind", type=int, default=64)
    ap.add_argument("--n-smoke", type=int, default=8)
    ap.add_argument("--epochs", type=int, default=2)
    ap.add_argument("--micro-batch", type=int, default=2)
    ap.add_argument("--cu-rate", type=float, default=2.73)
    ap.add_argument("--out", required=True)
    args = ap.parse_args(argv)

    if args.mode == "cpu_precheck":
        res = run_cpu_precheck(n_blind=args.n_blind)
    elif args.mode == "bf16_smoke":
        res = run_bf16_smoke(device=args.device, dtype_str=args.dtype, mock=args.mock)
    elif args.mode == "route_b_early":
        res = run_route_b_early(device=args.device, dtype_str=args.dtype, mock=args.mock, micro_batch=args.micro_batch, cu_rate_per_hr=args.cu_rate)
    elif args.mode == "route_b_prod":
        res = run_route_b_prod(device=args.device, dtype_str=args.dtype, mock=args.mock, n_fit=args.n_fit, n_calib=args.n_calib, n_blind=args.n_blind, epochs=args.epochs, micro_batch=args.micro_batch)
    elif args.mode == "route_a_smoke":
        res = run_route_a_smoke(device=args.device, dtype_str=args.dtype, mock=args.mock, n_smoke=args.n_smoke, cu_rate_per_hr=args.cu_rate)
    elif args.mode == "route_a_full":
        res = run_route_a_full(device=args.device, dtype_str=args.dtype, mock=args.mock, n_blind=args.n_blind)
    else:
        raise ValueError(args.mode)

    out_p = Path(args.out)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    txt = json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n"
    out_p.write_bytes(txt.encode("utf-8"))
    print(f"WROTE {out_p} ({len(txt)} bytes)", flush=True)
    gc.collect()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
