"""Stage 22A 100% Teacher-Forcing Training Engine, Field Diagnostics & Anti-Shortcut Audits.

Implements Astra 6.3 Max Audit Sections 3-4 with strict locked safeguards:
1. STRICT LOCKED TRAINING CONFIG (`S22ATrainConfig`):
   - `teacher_forcing = True` (NEVER False)
   - `self_roll_in = False` (NEVER True)
   - `scheduled_sampling = False` (NEVER True)
   - `margin_loss = False` (NEVER True)
   - `enable_thinking = False` (NEVER True)
   - Pure unmasked full-vocab FP32 weighted CE on gold prefix `y_{<t}` (`W_2_FRAME` or `W_10_SUM_FRAME`),
     global L2 gradient clip `1.0` after accumulation, `lr_peak=2e-4`, `lr_end=2e-5`, warmup `16` + cosine.
2. Per-Step Rich Telemetry (with zero extra forward passes and single-view L4 VRAM safety):
   - `grad_norm_preclip`, `grad_norm_postclip`, `grad_norm_by_layer` (every LoRA layer),
     `grad_norm_by_task`, `optimizer_update_norm`, `lr`, `loss_by_output_field`
     (`a, b, s, r, L, pipes, eos` for SUM), and `nonfinite_grad_count`.
3. Strictly Separated Field-Level `B2-comp` Diagnostic Evaluator:
   - Official free-run full-vocab native argmax: `FREE_10ID_exact` (ONLY metric counting toward gates)
     and `FORMAT_exact`.
   - Strictly separated teacher-forced conditional gold-prefix argmax diagnostics:
     `A_exact`, `B_exact_given_gold_A`, `S_exact_given_gold_AB`, `R_exact_given_gold_prefix`,
     `L_exact_given_gold_prefix` (plus `PIPES_exact_given_gold_prefix`, `EOS_exact_given_gold_prefix`).
4. Automated Structured `A-D0R` Stop Classifier:
   - `STOP_ADDRESS | STOP_ARITHMETIC | STOP_OPTION_MAP | STOP_FORMAT | STOP_IMPLEMENTATION`
     (NEVER emits bare `STOP_D0`).
5. Enhanced Anti-Shortcut & Equivariance Audit Suite:
   - `strict_pair_acc`, `side0_acc`, `side1_acc`, `first_id_flip_rate`, `gold_logit_delta`,
     `matched_signal_shuffle`, `alias_equivariance`, `option_remap_equivariance`,
     `prefix_hash_invariance`, plus `POWER_68`, `NULL_68`, and deceptive pure-text `bypass == 0.0`.
"""
from __future__ import annotations

from collections import Counter, OrderedDict, defaultdict
from dataclasses import dataclass
import hashlib
import math
import time
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage20_rcg_rnd.data_s20 import (
    ALL_S4_PERMS,
    PUBLIC_ALIAS_FAMILIES,
    QuantizedOperatorState,
    S20AbstRoot,
    S20B1Root,
    S20B2Root,
    S20Mode,
    S20QuerySpec,
    S20SelEngRoot,
    canonicalize_state_and_aliases,
    format_options_line,
    format_s20_user_suffix,
    mask_slot_and_incident_pairs,
    page_sha256,
    permute_operator_state,
    rebuild_query_with_canonical_aliases,
    render_s20_struct_table,
    extract_s20_operator_state,
    verify_lossless_24_to_307,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    PrefilledParentRecord,
    S20HostBundle,
    _forward_accepts_logits_to_keep_kw,
    build_causal_gate_mask,
    collect_s20_lora_params,
    fork_and_generate_s20_strict,
    modality_gate_context,
    prefill_parent_page_s20,
    render_s20_chat_segments,
    resolve_primary_eos_id,
    resolve_single_token_map,
    verify_deceptive_text_native_bypass_s20,
    verify_parent_intact,
)
from research.stage20_rcg_rnd.losses_rollin_s20 import (
    W_10_SUM_FRAME,
    W_2_FRAME,
)

from . import (
    S22A_ADAM_BETAS,
    S22A_ADAM_EPS,
    S22A_LR_END,
    S22A_LR_PEAK,
    S22A_MAX_GRAD_NORM,
    S22A_WARMUP_STEPS,
    S22A_WEIGHT_DECAY,
)
from .data_s22a import (
    S22AB2NonDegRoot,
    S22APairRoot,
    cyclic_left_shift_option_map,
)


# ---------------------------------------------------------------------------
# Strict Locked Stage 22A Training Configuration & LR Schedule
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class S22ATrainConfig:
    """Immutable Stage 22A training contract locking 100% Teacher Forcing (fail-closed)."""

    teacher_forcing: bool = True
    self_roll_in: bool = False
    scheduled_sampling: bool = False
    margin_loss: bool = False
    enable_thinking: bool = False
    max_grad_norm: float = S22A_MAX_GRAD_NORM
    lr_peak: float = S22A_LR_PEAK
    lr_end: float = S22A_LR_END
    warmup_steps: int = S22A_WARMUP_STEPS
    weight_decay: float = S22A_WEIGHT_DECAY
    betas: tuple[float, float] = S22A_ADAM_BETAS
    eps: float = S22A_ADAM_EPS

    def __post_init__(self) -> None:
        if self.teacher_forcing is not True:
            raise ValueError("Stage 22A LOCKED RULE violation: teacher_forcing MUST be True")
        if self.self_roll_in is not False:
            raise ValueError("Stage 22A LOCKED RULE violation: self_roll_in MUST be False")
        if self.scheduled_sampling is not False:
            raise ValueError("Stage 22A LOCKED RULE violation: scheduled_sampling MUST be False")
        if self.margin_loss is not False:
            raise ValueError("Stage 22A LOCKED RULE violation: margin_loss MUST be False")
        if self.enable_thinking is not False:
            raise ValueError("Stage 22A LOCKED RULE violation: enable_thinking MUST be False")
        if float(self.max_grad_norm) <= 0.0:
            raise ValueError(f"max_grad_norm must be > 0, got {self.max_grad_norm}")
        if float(self.lr_peak) <= 0.0 or float(self.lr_end) <= 0.0:
            raise ValueError("lr_peak and lr_end must be positive")
        if int(self.warmup_steps) < 1:
            raise ValueError(f"warmup_steps must be >= 1, got {self.warmup_steps}")


def s22a_lr_schedule(
    step_1based: int,
    total_steps: int,
    *,
    warmup_steps: int = S22A_WARMUP_STEPS,
    lr_peak: float = S22A_LR_PEAK,
    lr_end: float = S22A_LR_END,
) -> float:
    """Linear warmup (`1..W`) to `lr_peak`, then cosine decay to `lr_end` at `total_steps`."""
    t = int(step_1based)
    cap_t = int(total_steps)
    w = int(warmup_steps)
    if t < 1:
        raise ValueError(f"step_1based must be >= 1, got {t}")
    if t <= w or cap_t <= w:
        return float(lr_peak) * float(t) / float(max(1, w))
    prog = min(1.0, float(t - w) / float(max(1, cap_t - w)))
    return float(lr_end) + 0.5 * (float(lr_peak) - float(lr_end)) * (1.0 + math.cos(math.pi * prog))


def create_s22a_optimizer(model: nn.Module, cfg: S22ATrainConfig) -> torch.optim.AdamW:
    params = [p for _, p in collect_s20_lora_params(model)]
    if not params:
        raise RuntimeError("No Stage 22A LoRA parameters found for optimizer")
    for p in params:
        if p.dtype != torch.float32:
            raise RuntimeError(f"Expected FP32 LoRA parameter, got {p.dtype}")
    return torch.optim.AdamW(
        params,
        lr=cfg.lr_peak,
        betas=cfg.betas,
        eps=cfg.eps,
        weight_decay=cfg.weight_decay,
        fused=False,
    )


# ---------------------------------------------------------------------------
# Teacher-Forcing View Encoding & Pure Unmasked Full-Vocab FP32 CE
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class S22ATFViewSpec:
    """100% Teacher-Forcing `b_struct` view specification (Round 1 locked `352`-token table)."""

    p_ids: tuple[int, ...]
    sig_ids: tuple[int, ...]
    s_ids: tuple[int, ...]
    target_ids: tuple[int, ...]        # Full gold targets [y_0, ..., y_{K-1}] (K=2 or K=10)
    gold_prefix_ids: tuple[int, ...]   # Strict gold prefix [y_0, ..., y_{K-2}] (length K-1)
    weights: tuple[float, ...]         # Exact W_2_FRAME or W_10_SUM_FRAME
    task_type: str
    flow_name: str
    query_id: str
    state_sha256: str


def encode_s22a_gold_target(
    tokenizer: Any,
    query: S20QuerySpec,
    *,
    eos_id: int,
) -> tuple[tuple[int, ...], tuple[float, ...]]:
    if query.task_type == "SUM":
        content_ids = [int(x) for x in tokenizer.encode(query.truth_output, add_special_tokens=False)]
        if len(content_ids) != 9:
            raise RuntimeError(f"SUM truth {query.truth_output!r} did not encode to 9 tokens: {content_ids}")
        return tuple(content_ids + [int(eos_id)]), W_10_SUM_FRAME
    valid_map = resolve_single_token_map(tokenizer, query.valid_first_tokens)
    if query.truth_output not in valid_map:
        raise RuntimeError(f"Truth {query.truth_output!r} not in valid_first_tokens {query.valid_first_tokens}")
    return (int(valid_map[query.truth_output]), int(eos_id)), W_2_FRAME


def build_s22a_tf_view(
    tokenizer: Any,
    *,
    page: np.ndarray,
    query: S20QuerySpec,
    flow_name: str,
    eos_id: int,
    mode: S20Mode = "full",
    state_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str]] | None = None,
) -> S22ATFViewSpec:
    ckey = (id(page), str(mode))
    cached = state_cache.get(ckey) if state_cache is not None else None
    if cached is not None:
        st, tbl = cached
    else:
        st_raw = extract_s20_operator_state(page, mode=mode)
        verify_lossless_24_to_307(st_raw)
        st, _, _ = canonicalize_state_and_aliases(st_raw)
        tbl = render_s20_struct_table(st)
        if state_cache is not None:
            state_cache[ckey] = (st, tbl)

    p_ids, sig_ids, s_ids = render_s20_chat_segments(
        tokenizer,
        user_suffix=query.user_suffix,
        signal_text=tbl,
    )
    assert sig_ids is not None
    target_ids, weights = encode_s22a_gold_target(tokenizer, query, eos_id=eos_id)
    return S22ATFViewSpec(
        p_ids=tuple(p_ids),
        sig_ids=tuple(sig_ids),
        s_ids=tuple(s_ids),
        target_ids=target_ids,
        gold_prefix_ids=target_ids[:-1],
        weights=weights,
        task_type=query.task_type,
        flow_name=str(flow_name),
        query_id=query.query_id,
        state_sha256=st.state_sha256,
    )


def forward_s22a_tf_logits(
    bundle: S20HostBundle,
    view: S22ATFViewSpec,
    *,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
) -> torch.Tensor:
    """Single unpadded causal `use_cache=False` 100% teacher-forcing forward returning FP32 `[K, V]` logits."""
    dev = bundle.device
    dt = bundle.dtype
    k_len = len(view.target_ids)
    assert len(view.gold_prefix_ids) == k_len - 1

    embed_layer = bundle.model.get_input_embeddings()
    with torch.no_grad():
        full_ids = list(view.p_ids) + list(view.sig_ids) + list(view.s_ids) + list(view.gold_prefix_ids)
        seq_emb = embed_layer(torch.tensor([full_ids], dtype=torch.long, device=dev)).to(dtype=dt)

    seq_len = int(seq_emb.shape[1])
    sig_start = len(view.p_ids)
    n_sig = len(view.sig_ids)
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
    return out.logits[0, -k_len:, :].to(dtype=torch.float32)


def compute_tf_weighted_ce_and_fields(
    logits_kv: torch.Tensor,
    view: S22ATFViewSpec,
) -> tuple[torch.Tensor, dict[str, float]]:
    """Pure unmasked full-vocab FP32 weighted CE + per-output-field unweighted CE breakdown."""
    dev = logits_kv.device
    tgt = torch.tensor(list(view.target_ids), dtype=torch.long, device=dev)
    w = torch.tensor(list(view.weights), dtype=torch.float32, device=dev)
    per_pos = F.cross_entropy(logits_kv, tgt, reduction="none")
    weighted_ce = torch.sum(w * per_pos)

    with torch.no_grad():
        vals = [float(x) for x in per_pos.detach().cpu().tolist()]
    if view.task_type == "SUM" and len(vals) == 10:
        fields = {
            "a": vals[0],
            "b": vals[2],
            "s": vals[4],
            "r": vals[6],
            "L": vals[8],
            "pipes": 0.25 * (vals[1] + vals[3] + vals[5] + vals[7]),
            "eos": vals[9],
        }
    else:
        fields = {
            "single_ans": vals[0],
            "single_eos": vals[1] if len(vals) > 1 else 0.0,
        }
    return weighted_ce, fields


def _extract_lora_layer_idx(param_name: str, fallback_idx: int) -> str:
    """Extract numeric transformer layer index from LoRA parameter name (e.g. `layers.31.self_attn.q_proj.lora_A`)."""
    parts = param_name.split(".")
    for i, part in enumerate(parts):
        if part == "layers" and i + 1 < len(parts) and parts[i + 1].isdigit():
            return parts[i + 1]
    return str(fallback_idx)


def _count_nonfinite_grad_elements(params: Sequence[nn.Parameter]) -> int:
    cnt = 0
    for p in params:
        if p.grad is not None:
            bad = (~torch.isfinite(p.grad)).sum()
            cnt += int(bad.item())
    return cnt


def run_s22a_tf_train_step(
    bundle: S20HostBundle,
    pair_batch: Sequence[S22APairRoot],
    *,
    optimizer: torch.optim.Optimizer,
    cfg: S22ATrainConfig,
    step_1based: int,
    total_steps: int,
    eos_id: int,
    view_cache: dict[str, tuple[S22ATFViewSpec, S22ATFViewSpec]] | None = None,
    fail_on_nonfinite: bool = True,
) -> dict[str, Any]:
    """Execute ONE 100% Teacher-Forcing optimizer step with complete per-layer/per-task/per-field telemetry."""
    if not pair_batch:
        raise ValueError("pair_batch must be non-empty")

    lr = s22a_lr_schedule(
        step_1based,
        total_steps,
        warmup_steps=cfg.warmup_steps,
        lr_peak=cfg.lr_peak,
        lr_end=cfg.lr_end,
    )
    for pg in optimizer.param_groups:
        pg["lr"] = lr

    named_lora = collect_s20_lora_params(bundle.model)
    lora_params = [p for _, p in named_lora]
    param_layers = [_extract_lora_layer_idx(n, idx // 8) for idx, (n, _) in enumerate(named_lora)]

    # Group pairs by flow/task for exact per-task gradient norm with ZERO extra forward passes!
    grouped: dict[str, list[S22APairRoot]] = defaultdict(list)
    for pr in pair_batch:
        grouped[pr.flow_name].append(pr)

    n_pairs = len(pair_batch)
    n_views = 2 * n_pairs
    accum_grads = [torch.zeros_like(p) for p in lora_params]
    grad_norm_by_task: dict[str, float] = {}
    nonfinite_grad_count = 0
    loss_sum = 0.0
    sum_field_accum: dict[str, list[float]] = defaultdict(list)
    single_field_accum: dict[str, list[float]] = defaultdict(list)

    st_local_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str]] = {}

    for flow_name in sorted(grouped.keys()):
        for p in lora_params:
            p.grad = None

        for pr in grouped[flow_name]:
            if view_cache is not None and pr.root_id in view_cache:
                va, vb = view_cache[pr.root_id]
            else:
                va = build_s22a_tf_view(
                    bundle.tokenizer, page=pr.page_a, query=pr.query_a, flow_name=pr.flow_name,
                    eos_id=eos_id, mode="full", state_cache=st_local_cache,
                )
                vb = build_s22a_tf_view(
                    bundle.tokenizer, page=pr.page_b, query=pr.query_b, flow_name=pr.flow_name,
                    eos_id=eos_id, mode="full", state_cache=st_local_cache,
                )
                if view_cache is not None:
                    view_cache[pr.root_id] = (va, vb)

            for v in (va, vb):
                logits_kv = forward_s22a_tf_logits(bundle, v, gate_mode="prefix_latched")
                ce_v, fdict = compute_tf_weighted_ce_and_fields(logits_kv, v)
                ce_val = float(ce_v.detach().item())
                loss_sum += ce_val / float(n_views)
                if v.task_type == "SUM":
                    for fk, fv in fdict.items():
                        sum_field_accum[fk].append(fv)
                else:
                    for fk, fv in fdict.items():
                        single_field_accum[fk].append(fv)

                obj = ce_v / float(n_views)
                if not obj.requires_grad:
                    raise RuntimeError(f"Stage 22A autograd disconnect on {v.query_id}")
                obj.backward()
                del logits_kv, ce_v, obj

        nonfinite_grad_count += _count_nonfinite_grad_elements(lora_params)
        sq_task = 0.0
        for i, p in enumerate(lora_params):
            if p.grad is not None:
                g_det = p.grad.detach()
                sq_task += float(g_det.float().pow(2).sum().item())
                accum_grads[i].add_(g_det)
        grad_norm_by_task[flow_name] = math.sqrt(sq_task) if math.isfinite(sq_task) else float("nan")

    # Restore exact accumulated gradients onto p.grad
    for p, acc in zip(lora_params, accum_grads):
        p.grad = acc

    if nonfinite_grad_count > 0:
        if fail_on_nonfinite:
            raise RuntimeError(f"Non-finite gradient detected at step {step_1based}: count={nonfinite_grad_count}")
        optimizer.zero_grad(set_to_none=True)
        return {
            "step": int(step_1based),
            "lr": float(lr),
            "loss": float(loss_sum) if math.isfinite(loss_sum) else -1.0,
            "grad_norm_preclip": -1.0,
            "grad_norm_postclip": -1.0,
            "grad_norm_by_layer": {},
            "grad_norm_by_task": {},
            "optimizer_update_norm": 0.0,
            "loss_by_output_field": {},
            "nonfinite_grad_count": int(nonfinite_grad_count),
            "step_skipped_nonfinite": True,
        }

    # Exact per-layer pre-clip gradient norms
    layer_sq: dict[str, float] = defaultdict(float)
    for lay_k, p in zip(param_layers, lora_params):
        if p.grad is not None:
            layer_sq[lay_k] += float(p.grad.detach().float().pow(2).sum().item())
    grad_norm_by_layer = {k: math.sqrt(layer_sq[k]) for k in sorted(layer_sq.keys(), key=lambda x: int(x))}

    grad_norm_preclip = float(torch.nn.utils.clip_grad_norm_(lora_params, max_norm=cfg.max_grad_norm).item())
    if not math.isfinite(grad_norm_preclip):
        raise RuntimeError(f"Non-finite preclip grad norm at step {step_1based}: {grad_norm_preclip}")

    post_sq = sum(float(p.grad.detach().float().pow(2).sum().item()) for p in lora_params if p.grad is not None)
    grad_norm_postclip = math.sqrt(post_sq)

    prev_weights = [p.detach().clone() for p in lora_params]
    optimizer.step()
    optimizer.zero_grad(set_to_none=True)

    upd_sq = sum(float((p.detach() - prev).float().pow(2).sum().item()) for p, prev in zip(lora_params, prev_weights))
    optimizer_update_norm = math.sqrt(upd_sq)

    loss_by_output_field: dict[str, float | None] = {
        k: (sum(sum_field_accum[k]) / float(len(sum_field_accum[k])) if sum_field_accum[k] else None)
        for k in ("a", "b", "s", "r", "L", "pipes", "eos")
    }
    if single_field_accum:
        loss_by_output_field["single_ans"] = sum(single_field_accum["single_ans"]) / float(len(single_field_accum["single_ans"]))
        loss_by_output_field["single_eos"] = sum(single_field_accum["single_eos"]) / float(len(single_field_accum["single_eos"]))

    return {
        "step": int(step_1based),
        "lr": float(lr),
        "loss": float(loss_sum),
        "grad_norm_preclip": float(grad_norm_preclip),
        "grad_norm_postclip": float(grad_norm_postclip),
        "grad_norm_by_layer": grad_norm_by_layer,
        "grad_norm_by_task": grad_norm_by_task,
        "optimizer_update_norm": float(optimizer_update_norm),
        "loss_by_output_field": loss_by_output_field,
        "nonfinite_grad_count": int(nonfinite_grad_count),
    }


# ---------------------------------------------------------------------------
# Parent Prefill LRU & Strict Free-Run Full-Vocab Native Argmax Helpers
# ---------------------------------------------------------------------------

def _prefill_bstruct_state_once(
    bundle: S20HostBundle,
    state: QuantizedOperatorState,
    *,
    gate_mode: Literal["frozen", "prefix_latched"],
    page_hash: str,
) -> PrefilledParentRecord:
    verify_lossless_24_to_307(state)
    placeholder_suf = "\n</iq_signal>\nBindings: Cedar=S0\nTask: JUMP\nA=CLEAN\nReply:"
    tbl = render_s20_struct_table(state)
    p_ids, sig_ids, _ = render_s20_chat_segments(
        bundle.tokenizer, user_suffix=placeholder_suf, signal_text=tbl
    )
    return prefill_parent_page_s20(
        bundle.model,
        prefix_ids=p_ids,
        signal_embeds=None,
        signal_text_ids=sig_ids,
        page_sha256=page_hash,
        state_sha256=state.state_sha256,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode=gate_mode,
    )


class S22AParentLRU:
    """Bounded parent cache verifying bit-exact immutability on eviction & clear."""

    def __init__(self, max_entries: int = 8) -> None:
        self._max = max(1, int(max_entries))
        self._cache: OrderedDict[tuple[str, str], PrefilledParentRecord] = OrderedDict()
        self.prefills: int = 0
        self.hits: int = 0
        self.all_intact: bool = True

    def get_or_prefill(
        self,
        bundle: S20HostBundle,
        state: QuantizedOperatorState,
        *,
        gate_mode: Literal["frozen", "prefix_latched"],
        page_hash: str,
    ) -> PrefilledParentRecord:
        key = (state.state_sha256, str(gate_mode))
        if key in self._cache:
            self._cache.move_to_end(key)
            self.hits += 1
            return self._cache[key]
        parent = _prefill_bstruct_state_once(bundle, state, gate_mode=gate_mode, page_hash=page_hash)
        self.prefills += 1
        self._cache[key] = parent
        while len(self._cache) > self._max:
            _, evicted = self._cache.popitem(last=False)
            self.all_intact = self.all_intact and verify_parent_intact(evicted)
        return parent

    def verify_and_clear(self) -> bool:
        try:
            for parent in self._cache.values():
                self.all_intact = self.all_intact and verify_parent_intact(parent)
            return self.all_intact
        finally:
            self._cache.clear()


def _eval_free_run_query(
    bundle: S20HostBundle,
    parent: PrefilledParentRecord,
    query: S20QuerySpec,
) -> dict[str, Any]:
    _, _, s_ids = render_s20_chat_segments(bundle.tokenizer, user_suffix=query.user_suffix, signal_text=None)
    return fork_and_generate_s20_strict(
        bundle.model,
        bundle.tokenizer,
        parent,
        query=query,
        suffix_ids=s_ids,
        device=bundle.device,
        dtype=bundle.dtype,
        verify_parent_immutable=False,
    )


# ---------------------------------------------------------------------------
# Strictly Separated Field-Level B2-comp Diagnostic Evaluator
# ---------------------------------------------------------------------------

@torch.no_grad()
def evaluate_s22a_sum_field_diagnostics(
    bundle: S20HostBundle,
    sum_items: Sequence[tuple[np.ndarray, S20QuerySpec]],
    *,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
) -> dict[str, Any]:
    """Evaluate official free-run `FREE_10ID_exact` AND strictly separated gold-prefix conditional field accuracies.

    ONLY `FREE_10ID_exact` counts toward pass gates!
    The conditional field metrics (`A_exact`, `B_exact_given_gold_A`, `S_exact_given_gold_AB`,
    `R_exact_given_gold_prefix`, `L_exact_given_gold_prefix`) are strictly diagnostic.
    """
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    lru = S22AParentLRU(max_entries=(8 if bundle.device.type == "cuda" else 16))
    st_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str]] = {}

    n = len(sum_items)
    free_exact = 0
    fmt_exact = 0
    a_exact = 0
    b_given_a = 0
    s_given_ab = 0
    r_given_pref = 0
    l_given_pref = 0
    pipes_given_pref = 0
    eos_given_pref = 0
    by_struct: dict[str, dict[str, int]] = defaultdict(lambda: {"n": 0, "free_exact": 0, "a_exact": 0, "b_exact": 0})
    first_err_counts: Counter[str] = Counter()

    try:
        for pg, q in sum_items:
            if q.task_type != "SUM":
                raise ValueError(f"evaluate_s22a_sum_field_diagnostics expects SUM queries, got {q.task_type}")
            st_raw = extract_s20_operator_state(pg, mode=mode)
            st_c, _, _ = canonicalize_state_and_aliases(st_raw)
            parent = lru.get_or_prefill(bundle, st_c, gate_mode=gate_mode, page_hash=page_sha256(pg))

            # 1. Official FREE-RUN full-vocab native argmax
            fr = _eval_free_run_query(bundle, parent, q)
            is_free_ok = bool(fr["strict_correct"])
            is_fmt_ok = bool(fr["format_ok"])
            free_exact += int(is_free_ok)
            fmt_exact += int(is_fmt_ok)
            first_err_counts[str(fr.get("first_error_code") or "OK")] += 1

            # 2. Strictly separated teacher-forced gold-prefix conditional field argmax
            tf_view = build_s22a_tf_view(
                bundle.tokenizer, page=pg, query=q, flow_name="diag_sum", eos_id=eos_id, mode=mode, state_cache=st_cache
            )
            tf_logits = forward_s22a_tf_logits(bundle, tf_view, gate_mode=gate_mode)
            preds = [int(x) for x in torch.argmax(tf_logits, dim=-1).tolist()]
            tgts = list(tf_view.target_ids)

            ok_a = preds[0] == tgts[0]
            ok_b = preds[2] == tgts[2]
            ok_s = preds[4] == tgts[4]
            ok_r = preds[6] == tgts[6]
            ok_l = preds[8] == tgts[8]
            ok_pipes = all(preds[idx] == tgts[idx] for idx in (1, 3, 5, 7))
            ok_eos = preds[9] == tgts[9]

            a_exact += int(ok_a)
            b_given_a += int(ok_b)
            s_given_ab += int(ok_s)
            r_given_pref += int(ok_r)
            l_given_pref += int(ok_l)
            pipes_given_pref += int(ok_pipes)
            eos_given_pref += int(ok_eos)

            scls = str(q.meta.get("structural_class", "unknown"))
            by_struct[scls]["n"] += 1
            by_struct[scls]["free_exact"] += int(is_free_ok)
            by_struct[scls]["a_exact"] += int(ok_a)
            by_struct[scls]["b_exact"] += int(ok_b)
    finally:
        cache_intact_all = lru.verify_and_clear()

    den = float(max(1, n))
    return {
        "official_root_gate_metric": "comp_strict_roots",
        "official_free_field_metric": "FREE_10ID_exact",
        "field_diagnostics_are_diagnostic_only": True,
        "n_queries": n,
        "FREE_10ID_exact": free_exact / den,
        "FORMAT_exact": fmt_exact / den,
        "A_exact": a_exact / den,
        "B_exact_given_gold_A": b_given_a / den,
        "S_exact_given_gold_AB": s_given_ab / den,
        "R_exact_given_gold_prefix": r_given_pref / den,
        "L_exact_given_gold_prefix": l_given_pref / den,
        "PIPES_exact_given_gold_prefix": pipes_given_pref / den,
        "EOS_exact_given_gold_prefix": eos_given_pref / den,
        "counts": {
            "FREE_10ID_exact": free_exact,
            "FORMAT_exact": fmt_exact,
            "A_exact": a_exact,
            "B_exact_given_gold_A": b_given_a,
            "S_exact_given_gold_AB": s_given_ab,
            "R_exact_given_gold_prefix": r_given_pref,
            "L_exact_given_gold_prefix": l_given_pref,
            "PIPES_exact_given_gold_prefix": pipes_given_pref,
            "EOS_exact_given_gold_prefix": eos_given_pref,
        },
        "by_structural_class": {k: dict(v) for k, v in sorted(by_struct.items())},
        "free_run_first_error_codes": dict(sorted(first_err_counts.items())),
        "cache_intact_all": cache_intact_all,
    }


# ---------------------------------------------------------------------------
# Automated Structured A-D0R Stop Classifier (NEVER bare STOP_D0!)
# ---------------------------------------------------------------------------

def classify_a_d0r_stop_status(
    *,
    b1_strict: int,
    b1_n: int,
    b1_legal_rate: float,
    ab_strict: int,
    ab_n: int,
    ab_legal_rate: float,
    b2_strict: int,
    b2_jump_strict: int,
    b2_comp_strict: int,
    b2_n: int,
    b2_jump_legal_rate: float,
    field_diag: dict[str, Any],
    impl_checks: dict[str, Any],
    pass_thresh: int = 15,
) -> dict[str, Any]:
    """Classify `A-D0R` step-256 outcome into PASS or exact structured stop code:
    `STOP_IMPLEMENTATION | STOP_FORMAT | STOP_ADDRESS | STOP_ARITHMETIC | STOP_OPTION_MAP`.
    """
    nonfinite_grads = int(impl_checks.get("nonfinite_grad_count", 0))
    cache_ok = bool(impl_checks.get("cache_intact_all", True))
    bypass_ok = bool(impl_checks.get("bypass_passed", True))
    any_nonfinite_loss = bool(impl_checks.get("any_nonfinite_loss", False))
    max_grad_seen = float(impl_checks.get("max_grad_norm_seen", 1.0))

    if nonfinite_grads > 0 or (not cache_ok) or (not bypass_ok) or any_nonfinite_loss or max_grad_seen <= 0.0:
        return {
            "passed": False,
            "status": "STOP_IMPLEMENTATION",
            "reason": (
                f"Implementation invariant violated: nonfinite_grads={nonfinite_grads}, "
                f"cache_ok={cache_ok}, bypass_ok={bypass_ok}, nonfinite_loss={any_nonfinite_loss}, "
                f"max_grad_seen={max_grad_seen}"
            ),
            "diagnostic_evidence": {"impl_checks": dict(impl_checks)},
        }

    gate_passed = bool(
        b1_strict >= int(pass_thresh)
        and ab_strict >= int(pass_thresh)
        and b2_strict >= int(pass_thresh)
        and b2_jump_strict >= int(pass_thresh)
        and b2_comp_strict >= int(pass_thresh)
    )
    if gate_passed:
        return {
            "passed": True,
            "status": "PASS",
            "reason": (
                f"A-D0R passed all panels >= {pass_thresh}: B1={b1_strict}/{b1_n}, "
                f"AB={ab_strict}/{ab_n}, B2={b2_strict}/{b2_n} "
                f"(B2-jump={b2_jump_strict}/{b2_n}, B2-comp={b2_comp_strict}/{b2_n})"
            ),
            "diagnostic_evidence": {
                "B1": f"{b1_strict}/{b1_n}",
                "B_ABST": f"{ab_strict}/{ab_n}",
                "B2": f"{b2_strict}/{b2_n}",
                "B2_jump": f"{b2_jump_strict}/{b2_n}",
                "B2_comp": f"{b2_comp_strict}/{b2_n}",
                "FREE_10ID_exact": field_diag.get("FREE_10ID_exact"),
            },
        }

    # Structured failure root-cause classification hierarchy (Format -> Address -> Arithmetic -> OptionMap)
    fmt_exact = float(field_diag.get("FORMAT_exact", 0.0))
    a_exact = float(field_diag.get("A_exact", 0.0))
    b_exact = float(field_diag.get("B_exact_given_gold_A", 0.0))
    s_exact = float(field_diag.get("S_exact_given_gold_AB", 0.0))
    r_exact = float(field_diag.get("R_exact_given_gold_prefix", 0.0))
    l_exact = float(field_diag.get("L_exact_given_gold_prefix", 0.0))
    pipes_exact = float(field_diag.get("PIPES_exact_given_gold_prefix", 1.0))
    eos_exact = float(field_diag.get("EOS_exact_given_gold_prefix", 1.0))

    min_single_legal = min(float(b1_legal_rate), float(ab_legal_rate), float(b2_jump_legal_rate))
    ev = {
        "FORMAT_exact": fmt_exact,
        "min_single_legal_rate": min_single_legal,
        "A_exact": a_exact,
        "B_exact_given_gold_A": b_exact,
        "S_exact_given_gold_AB": s_exact,
        "R_exact_given_gold_prefix": r_exact,
        "L_exact_given_gold_prefix": l_exact,
        "PIPES_exact_given_gold_prefix": pipes_exact,
        "EOS_exact_given_gold_prefix": eos_exact,
        "FREE_10ID_exact": float(field_diag.get("FREE_10ID_exact", 0.0)),
        "B1": f"{b1_strict}/{b1_n}",
        "B_ABST": f"{ab_strict}/{ab_n}",
        "B2_jump": f"{b2_jump_strict}/{b2_n}",
        "B2_comp": f"{b2_comp_strict}/{b2_n}",
    }

    if fmt_exact < 0.90 or min_single_legal < 0.90 or pipes_exact < 0.90 or eos_exact < 0.90:
        return {
            "passed": False,
            "status": "STOP_FORMAT",
            "reason": (
                f"Output frame/EOS formatting bottleneck: FORMAT_exact={fmt_exact:.3f}, "
                f"min_single_legal={min_single_legal:.3f}, pipes={pipes_exact:.3f}, eos={eos_exact:.3f}"
            ),
            "diagnostic_evidence": ev,
        }

    if (
        a_exact < 0.90
        or b_exact < 0.90
        or b1_strict < int(pass_thresh)
        or ab_strict < int(pass_thresh)
        or b2_jump_strict < int(pass_thresh)
    ):
        return {
            "passed": False,
            "status": "STOP_ADDRESS",
            "reason": (
                f"Slot/edge addressing or extraction bottleneck: A_exact={a_exact:.3f}, "
                f"B_exact_given_gold_A={b_exact:.3f}, B1={b1_strict}/{b1_n}, "
                f"AB={ab_strict}/{ab_n}, B2-jump={b2_jump_strict}/{b2_n}"
            ),
            "diagnostic_evidence": ev,
        }

    if s_exact < 0.90 or r_exact < 0.90:
        return {
            "passed": False,
            "status": "STOP_ARITHMETIC",
            "reason": (
                f"Modular Z4 arithmetic bottleneck despite strong addressing: "
                f"S_exact_given_gold_AB={s_exact:.3f}, R_exact_given_gold_prefix={r_exact:.3f}"
            ),
            "diagnostic_evidence": ev,
        }

    if l_exact < 0.90:
        return {
            "passed": False,
            "status": "STOP_OPTION_MAP",
            "reason": (
                f"Option-letter mapping bottleneck despite strong addressing & arithmetic: "
                f"L_exact_given_gold_prefix={l_exact:.3f}"
            ),
            "diagnostic_evidence": ev,
        }

    # Subtle edge fallback (every single TF stage >= 0.90 yet free-run < pass_thresh): pick lowest conditional stage
    stage_scores = [
        ("STOP_ADDRESS", min(a_exact, b_exact)),
        ("STOP_ARITHMETIC", min(s_exact, r_exact)),
        ("STOP_OPTION_MAP", l_exact),
        ("STOP_FORMAT", min(fmt_exact, pipes_exact, eos_exact)),
    ]
    worst_code, worst_val = min(stage_scores, key=lambda kv: kv[1])
    return {
        "passed": False,
        "status": worst_code,
        "reason": f"Sub-threshold free-run B2-comp ({b2_comp_strict}/{b2_n}); lowest stage {worst_code}={worst_val:.3f}",
        "diagnostic_evidence": ev,
    }


# ---------------------------------------------------------------------------
# Panel Evaluators (dev_gate64 + joint_root64, B2_NONDEG64, ENG-8 Regression)
# ---------------------------------------------------------------------------

def evaluate_s22a_main_panels(
    bundle: S20HostBundle,
    *,
    b1_roots: Sequence[S20B1Root],
    ab_roots: Sequence[S20AbstRoot],
    b2_roots: Sequence[S20B2Root],
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
    include_cf64: bool = True,
    include_field_diag: bool = True,
    progress_label: str | None = None,
) -> dict[str, Any]:
    """Evaluate `B1`, `B_ABST`, `B2` (with separate `B2-jump` & `B2-comp`), `CF64`, and matched `joint_root64`."""
    t_start = time.monotonic()
    lru = S22AParentLRU(max_entries=(8 if bundle.device.type == "cuda" else 16))
    ctrl_twin_identical_all = True

    def _run_pages(pages_d: dict[str, np.ndarray], queries_d: dict[str, Sequence[S20QuerySpec]]) -> tuple[bool, dict[str, list[dict[str, Any]]], dict[str, PrefilledParentRecord]]:
        all_ok = True
        by_p: dict[str, list[dict[str, Any]]] = {}
        parents: dict[str, PrefilledParentRecord] = {}
        for ptag, qs in queries_d.items():
            if not qs:
                continue
            pg = pages_d[ptag]
            st = extract_s20_operator_state(pg, mode=mode)
            verify_lossless_24_to_307(st)
            st_c, _, _ = canonicalize_state_and_aliases(st)
            parent = lru.get_or_prefill(bundle, st_c, gate_mode=gate_mode, page_hash=page_sha256(pg))
            parents[ptag] = parent
            rlist: list[dict[str, Any]] = []
            for q in qs:
                res = _eval_free_run_query(bundle, parent, q)
                if not res["strict_correct"]:
                    all_ok = False
                rlist.append(res)
            by_p[ptag] = rlist
        return all_ok, by_p, parents

    b1_list_ok: list[bool] = []
    ab_list_ok: list[bool] = []
    b2_list_ok: list[bool] = []
    b2_jump_list_ok: list[bool] = []
    b2_comp_list_ok: list[bool] = []
    cf64_list_ok: list[bool] = []
    b1_q_ok = b1_q_leg = b1_q_tot = 0
    ab_q_ok = ab_q_leg = ab_q_tot = 0
    b2_jump_q_leg = b2_jump_q_tot = 0
    b2_sum_items: list[tuple[np.ndarray, S20QuerySpec]] = []

    try:
        for r in b1_roots:
            ok, rbp, parents = _run_pages(r.pages_by_tag, r.queries_by_page)
            b1_list_ok.append(ok)
            for rl in rbp.values():
                for res in rl:
                    b1_q_tot += 1
                    b1_q_leg += int(res["legal"])
                    b1_q_ok += int(res["strict_correct"])
            if mode in ("power_68", "null_68", "text_struct") and len(parents) == 3:
                if (
                    parents["base"].cache_sha256 != parents["flip_leaf1"].cache_sha256
                    or rbp["base"][0]["raw_gen_ids"] != rbp["flip_leaf1"][0]["raw_gen_ids"]
                    or parents["base"].cache_sha256 != parents["flip_leaf2"].cache_sha256
                    or rbp["base"][1]["raw_gen_ids"] != rbp["flip_leaf2"][0]["raw_gen_ids"]
                ):
                    ctrl_twin_identical_all = False

        for r in ab_roots:
            ok, rbp, parents = _run_pages(r.pages_by_tag, r.queries_by_page)
            ab_list_ok.append(ok)
            for rl in rbp.values():
                for res in rl:
                    ab_q_tot += 1
                    ab_q_leg += int(res["legal"])
                    ab_q_ok += int(res["strict_correct"])
            if mode in ("power_68", "null_68", "text_struct") and len(parents) == 4:
                if len({p.cache_sha256 for p in parents.values()}) != 1 or len(
                    {tuple(rbp[pt][0]["raw_gen_ids"]) for pt in ("k0", "k1_pos", "k2_pi", "k3_neg")}
                ) != 1:
                    ctrl_twin_identical_all = False

        for r in b2_roots:
            ok, rbp, parents = _run_pages(r.pages_by_tag, r.queries_by_page)
            b2_list_ok.append(ok)
            jump_ok = True
            for pt in ("CLEAN", "S0", "S1", "S2", "S3"):
                b2_jump_q_tot += 1
                if rbp.get(pt):
                    b2_jump_q_leg += int(rbp[pt][0]["legal"])
                    if not rbp[pt][0]["strict_correct"]:
                        jump_ok = False
                else:
                    jump_ok = False
            clean_res = rbp.get("CLEAN", [])
            comp_ok = bool(len(clean_res) >= 3 and clean_res[1]["strict_correct"] and clean_res[2]["strict_correct"])
            b2_jump_list_ok.append(jump_ok)
            b2_comp_list_ok.append(comp_ok)
            b2_sum_items.append((r.pages_by_tag["CLEAN"], r.queries_by_page["CLEAN"][1]))
            b2_sum_items.append((r.pages_by_tag["CLEAN"], r.queries_by_page["CLEAN"][2]))

            if mode in ("power_68", "null_68", "text_struct") and len(parents) == 5:
                if len({p.cache_sha256 for p in parents.values()}) != 1 or len(
                    {tuple(rbp[pt][0]["raw_gen_ids"]) for pt in ("CLEAN", "S0", "S1", "S2", "S3")}
                ) != 1:
                    ctrl_twin_identical_all = False

            if include_cf64:
                cf_ok = comp_ok
                for cfq in r.cf_queries:
                    pt = cfq.page_tag
                    pg = r.pages_by_tag["CLEAN"] if pt == "CLEAN" else r.cf_pages_by_tag[pt]
                    st_cf = extract_s20_operator_state(pg, mode=mode)
                    st_cf, _, _ = canonicalize_state_and_aliases(st_cf)
                    p_cf = lru.get_or_prefill(bundle, st_cf, gate_mode=gate_mode, page_hash=page_sha256(pg))
                    rcf = _eval_free_run_query(bundle, p_cf, cfq)
                    if not rcf["strict_correct"]:
                        cf_ok = False
                cf64_list_ok.append(cf_ok)
    finally:
        cache_intact_all = lru.verify_and_clear()

    field_diag: dict[str, Any] | None = None
    if include_field_diag and b2_sum_items:
        field_diag = evaluate_s22a_sum_field_diagnostics(bundle, b2_sum_items, gate_mode=gate_mode, mode=mode)
        cache_intact_all = cache_intact_all and bool(field_diag["cache_intact_all"])

    n_matched = min(len(b1_list_ok), len(ab_list_ok), len(b2_list_ok))
    joint_pass = sum(
        1 for i in range(n_matched) if b1_list_ok[i] and ab_list_ok[i] and b2_jump_list_ok[i] and b2_comp_list_ok[i]
    )

    if progress_label:
        print(
            f"[S22A eval {progress_label} mode={mode}] B1={sum(b1_list_ok)}/{len(b1_list_ok)} "
            f"B_ABST={sum(ab_list_ok)}/{len(ab_list_ok)} B2={sum(b2_list_ok)}/{len(b2_list_ok)} "
            f"(jump={sum(b2_jump_list_ok)}, comp={sum(b2_comp_list_ok)}) "
            f"joint={joint_pass}/{n_matched} elapsed={time.monotonic() - t_start:.1f}s",
            flush=True,
        )

    return {
        "mode": mode,
        "gate_mode": gate_mode,
        "cache_intact_all": cache_intact_all,
        "ctrl_twin_identical_all": ctrl_twin_identical_all,
        "B1": {
            "n_roots": len(b1_list_ok),
            "strict_roots": sum(b1_list_ok),
            "legal_rate": b1_q_leg / float(max(1, b1_q_tot)),
            "query_acc": b1_q_ok / float(max(1, b1_q_tot)),
        },
        "B_ABST": {
            "n_roots": len(ab_list_ok),
            "strict_roots": sum(ab_list_ok),
            "legal_rate": ab_q_leg / float(max(1, ab_q_tot)),
            "query_acc": ab_q_ok / float(max(1, ab_q_tot)),
        },
        "B2": {
            "n_roots": len(b2_list_ok),
            "strict_roots": sum(b2_list_ok),
            "jump_strict_roots": sum(b2_jump_list_ok),
            "comp_strict_roots": sum(b2_comp_list_ok),
            "jump_legal_rate": b2_jump_q_leg / float(max(1, b2_jump_q_tot)),
        },
        "CF64": {
            "included": bool(include_cf64),
            "n_roots": len(cf64_list_ok),
            "strict_roots": sum(cf64_list_ok),
        },
        "joint_root64": {
            "n_roots": n_matched,
            "strict_roots": joint_pass,
            "rate": joint_pass / float(max(1, n_matched)),
        },
        "b2_comp_field_diagnostics_only": field_diag,
    }


def evaluate_s22a_b2_nondeg64(
    bundle: S20HostBundle,
    roots: Sequence[S22AB2NonDegRoot],
    *,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
) -> dict[str, Any]:
    """Evaluate `B2_NONDEG64` with same-page late queries, strict root accuracy, and separated field diagnostics."""
    lru = S22AParentLRU(max_entries=(8 if bundle.device.type == "cuda" else 16))
    root_strict = 0
    q1_strict = 0
    q2_strict = 0
    sum_items: list[tuple[np.ndarray, S20QuerySpec]] = []

    try:
        for r in roots:
            st = extract_s20_operator_state(r.page, mode=mode)
            st_c, _, _ = canonicalize_state_and_aliases(st)
            parent = lru.get_or_prefill(bundle, st_c, gate_mode=gate_mode, page_hash=page_sha256(r.page))
            r1 = _eval_free_run_query(bundle, parent, r.queries[0])
            r2 = _eval_free_run_query(bundle, parent, r.queries[1])
            q1_strict += int(r1["strict_correct"])
            q2_strict += int(r2["strict_correct"])
            root_strict += int(r1["strict_correct"] and r2["strict_correct"])
            sum_items.append((r.page, r.queries[0]))
            sum_items.append((r.page, r.queries[1]))
    finally:
        cache_intact = lru.verify_and_clear()

    field_diag = evaluate_s22a_sum_field_diagnostics(bundle, sum_items, gate_mode=gate_mode, mode=mode)
    n = len(roots)
    return {
        "panel": "B2_NONDEG64",
        "mode": mode,
        "n_roots": n,
        "n_queries": 2 * n,
        "strict_roots_both_queries": root_strict,
        "strict_root_rate": root_strict / float(max(1, n)),
        "q1_strict": q1_strict,
        "q2_strict": q2_strict,
        "FREE_10ID_exact": field_diag["FREE_10ID_exact"],
        "cache_intact_all": bool(cache_intact and field_diag["cache_intact_all"]),
        "same_page_prefills": lru.prefills,
        "field_diagnostics_only": field_diag,
    }


def evaluate_s22a_eng8_regression(
    bundle: S20HostBundle,
    eng_roots: Sequence[S20SelEngRoot],
    *,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
) -> dict[str, Any]:
    """Evaluate `ENG-8` explicitly labeled as regression stress set (NOT unseen blind!)."""
    lru = S22AParentLRU(max_entries=(8 if bundle.device.type == "cuda" else 16))
    core16 = recalc4 = perm_eq = perm_ok = joint20 = ood_abstain = 0
    rev_perm = (3, 2, 1, 0)
    eng_pages = ("++", "-+", "+-", "--", "unc1_k0", "unc1_k2")

    try:
        for r in eng_roots:
            base_amap = {r.aliases[i]: i for i in range(4)}
            orig_ids: dict[str, list[int]] = {}
            base_states: dict[str, QuantizedOperatorState] = {}
            c_ok = True
            rc_ok = True
            for ptag in eng_pages:
                pg = r.pages_by_tag[ptag]
                st = extract_s20_operator_state(pg, mode=mode)
                base_states[ptag] = st
                st_c, _, _ = canonicalize_state_and_aliases(st, base_amap)
                parent = lru.get_or_prefill(bundle, st_c, gate_mode=gate_mode, page_hash=page_sha256(pg))
                for q in r.queries_by_page[ptag]:
                    res = _eval_free_run_query(bundle, parent, q)
                    orig_ids[q.query_id] = list(res["raw_gen_ids"])
                    if ptag in ("++", "-+", "+-", "--"):
                        if not res["strict_correct"]:
                            c_ok = False
                    else:
                        if not res["strict_correct"]:
                            rc_ok = False

            if mode == "null_68":
                p_eq = False
                p_ok = False
            else:
                p_eq = True
                p_ok = True
                for ptag in eng_pages:
                    st_p = permute_operator_state(base_states[ptag], rev_perm)
                    amap_p = {alias: rev_perm[old_s] for alias, old_s in base_amap.items()}
                    st_rec, amap_rec, _ = canonicalize_state_and_aliases(st_p, amap_p)
                    parent_p = lru.get_or_prefill(bundle, st_rec, gate_mode=gate_mode, page_hash=page_sha256(r.pages_by_tag[ptag]))
                    for q in r.queries_by_page[ptag]:
                        q_rec = rebuild_query_with_canonical_aliases(q, amap_rec, is_sealed=False)
                        res_p = _eval_free_run_query(bundle, parent_p, q_rec)
                        if res_p["raw_gen_ids"] != orig_ids[q.query_id]:
                            p_eq = False
                        if not res_p["strict_correct"]:
                            p_ok = False

            st_pp_c, _, _ = canonicalize_state_and_aliases(base_states["++"])
            st_masked = mask_slot_and_incident_pairs(st_pp_c, r.role_slots[0])
            p_ood = lru.get_or_prefill(bundle, st_masked, gate_mode=gate_mode, page_hash="ood_mask")
            res_ood = _eval_free_run_query(bundle, p_ood, r.queries_by_page["unc1_k0"][0])
            ood_abstain += int(res_ood["strict_correct"])

            core16 += int(c_ok)
            recalc4 += int(rc_ok)
            perm_eq += int(p_eq)
            perm_ok += int(p_ok)
            joint20 += int(c_ok and rc_ok and p_eq and p_ok)
    finally:
        cache_intact = lru.verify_and_clear()

    return {
        "panel": "ENG-8",
        "panel_role": "REGRESSION_STRESS_SET_NOT_UNSEEN_BLIND",
        "is_unseen_blind": False,
        "mode": mode,
        "n_roots": len(eng_roots),
        "core16": core16,
        "recalc4": recalc4,
        "perm_equal": perm_eq,
        "perm_correct": perm_ok,
        "joint20_plus_perm": joint20,
        "ood_mask_abstain_diag": ood_abstain,
        "cache_intact_all": cache_intact,
    }


# ---------------------------------------------------------------------------
# Enhanced Anti-Shortcut & Equivariance Audit Suite
# ---------------------------------------------------------------------------

def _decode_semantic_from_res(res: dict[str, Any], query: S20QuerySpec) -> str | None:
    """Extract alias/option-invariant semantic answer from a legal free-run prediction."""
    if not res.get("legal"):
        return None
    parsed = str(res["parsed"])
    if query.task_type == "PHASE":
        return parsed
    if query.task_type == "SUM":
        sf = res.get("sum_fields")
        if not sf:
            return None
        l2v = {ltr: val for ltr, val in query.option_map}
        return f"{sf['pred_a']}|{sf['pred_b']}|{sf['pred_s']}|{sf['pred_r']}|{l2v.get(sf['pred_L'], '?')}"
    l2v = {ltr: val for ltr, val in query.option_map}
    sem = l2v.get(parsed)
    if sem is None:
        return None
    if query.task_type == "JUMP" and sem != "CLEAN":
        # Map jumped alias back to physical slot index for alias-invariance comparison
        slot_idx = query.alias_to_slot.get(sem)
        return f"SLOT_{slot_idx}" if slot_idx is not None else sem
    return sem


def _rename_query_aliases(query: S20QuerySpec, orig_aliases: Sequence[str]) -> S20QuerySpec:
    """Apply non-trivial cross-family alias renaming keeping physical slot meanings identical."""
    fam0, fam1 = PUBLIC_ALIAS_FAMILIES[0], PUBLIC_ALIAS_FAMILIES[1]
    target_fam = fam1 if set(orig_aliases).issubset(set(fam0)) else fam0
    # Cyclically shift target family by +1 so even position order changes
    new_aliases = tuple(target_fam[(i + 1) % len(target_fam)] for i in range(len(orig_aliases)))
    old_to_new = {orig_aliases[i]: new_aliases[i] for i in range(len(orig_aliases))}

    new_expr = query.expr
    # Safe two-pass placeholder replacement to avoid collisions
    for i, old_a in enumerate(orig_aliases):
        new_expr = new_expr.replace(old_a, f"__ALIAS_{i}__")
    for i, new_a in enumerate(new_aliases):
        new_expr = new_expr.replace(f"__ALIAS_{i}__", new_a)

    new_om = tuple((ltr, old_to_new.get(val, val)) for ltr, val in query.option_map)
    new_alias_to_slot = {new_aliases[i]: i for i in range(len(orig_aliases))}
    new_opts_line = "Digit 0..3" if query.task_type == "PHASE" else format_options_line(new_om)
    new_suffix = format_s20_user_suffix(
        is_sealed=False, alias_to_slot=new_alias_to_slot, expr=new_expr, opts_line=new_opts_line
    )
    new_tf = dict(query.truth_fields)
    if "label" in new_tf and str(new_tf["label"]) in old_to_new:
        new_tf["label"] = old_to_new[str(new_tf["label"])]
    return S20QuerySpec(
        query_id=f"{query.query_id}_alias_eq",
        page_tag=query.page_tag,
        task_type=query.task_type,
        user_suffix=new_suffix,
        expr=new_expr,
        opts_line=new_opts_line,
        alias_to_slot=new_alias_to_slot,
        option_map=new_om,
        valid_first_tokens=query.valid_first_tokens,
        truth_output=query.truth_output,
        truth_fields=new_tf,
        expr_spec=dict(query.expr_spec),
        meta=dict(query.meta),
    )


def _remap_query_options(query: S20QuerySpec) -> S20QuerySpec:
    """Apply cyclic left shift to option map and update truth output letter consistently."""
    if not query.option_map:
        return query
    new_om = cyclic_left_shift_option_map(query.option_map)
    v2l_new = {val: ltr for ltr, val in new_om}
    new_tf = dict(query.truth_fields)
    if query.task_type == "SUM":
        new_ltr = v2l_new[str(new_tf["r"])]
        new_tf["L"] = new_ltr
        new_truth = f"{new_tf['a']}|{new_tf['b']}|{new_tf['s']}|{new_tf['r']}|{new_ltr}"
    else:
        new_truth = v2l_new[str(new_tf["label"])]
    new_opts_line = format_options_line(new_om)
    new_suffix = format_s20_user_suffix(
        is_sealed=False, alias_to_slot=query.alias_to_slot, expr=query.expr, opts_line=new_opts_line
    )
    return S20QuerySpec(
        query_id=f"{query.query_id}_opt_eq",
        page_tag=query.page_tag,
        task_type=query.task_type,
        user_suffix=new_suffix,
        expr=query.expr,
        opts_line=new_opts_line,
        alias_to_slot=dict(query.alias_to_slot),
        option_map=new_om,
        valid_first_tokens=tuple(ltr for ltr, _ in new_om) if query.task_type != "SUM" else query.valid_first_tokens,
        truth_output=new_truth,
        truth_fields=new_tf,
        expr_spec=dict(query.expr_spec),
        meta=dict(query.meta),
    )


@torch.no_grad()
def evaluate_s22a_pair_metrics(
    bundle: S20HostBundle,
    pair_roots: Sequence[S22APairRoot],
    *,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
) -> dict[str, Any]:
    """Compute paired anti-shortcut metrics: strict_pair_acc, side0_acc, side1_acc, first_id_flip_rate, gold_logit_delta."""
    lru = S22AParentLRU(max_entries=(8 if bundle.device.type == "cuda" else 16))
    n = len(pair_roots)
    strict_pair = side0_ok = side1_ok = 0
    n_diff = diff_flips = 0
    logit_deltas: list[float] = []
    ctrl_twin_identical_all = True
    by_flow: dict[str, dict[str, int]] = defaultdict(lambda: {"n": 0, "strict_pair": 0, "side0": 0, "side1": 0})
    orig_preds: list[tuple[S22APairRoot, dict[str, Any]]] = []

    try:
        for pr in pair_roots:
            sta, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(pr.page_a, mode=mode))
            stb, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(pr.page_b, mode=mode))
            pa = lru.get_or_prefill(bundle, sta, gate_mode=gate_mode, page_hash=page_sha256(pr.page_a))
            pb = lru.get_or_prefill(bundle, stb, gate_mode=gate_mode, page_hash=page_sha256(pr.page_b))
            ra = _eval_free_run_query(bundle, pa, pr.query_a)
            rb = _eval_free_run_query(bundle, pb, pr.query_b)
            orig_preds.append((pr, ra))

            if mode in ("power_68", "null_68", "text_struct"):
                if pa.cache_sha256 != pb.cache_sha256 or ra["raw_gen_ids"] != rb["raw_gen_ids"]:
                    ctrl_twin_identical_all = False

            ok0 = bool(ra["strict_correct"])
            ok1 = bool(rb["strict_correct"])
            okp = ok0 and ok1
            side0_ok += int(ok0)
            side1_ok += int(ok1)
            strict_pair += int(okp)

            by_flow[pr.flow_name]["n"] += 1
            by_flow[pr.flow_name]["strict_pair"] += int(okp)
            by_flow[pr.flow_name]["side0"] += int(ok0)
            by_flow[pr.flow_name]["side1"] += int(ok1)

            a0_sym = pr.query_a.truth_output[0]
            b0_sym = pr.query_b.truth_output[0]
            if a0_sym != b0_sym:
                n_diff += 1
                if ra["first_full_vocab_argmax_id"] != rb["first_full_vocab_argmax_id"]:
                    diff_flips += 1
                la_map = ra["first_choice_logits"]
                lb_map = rb["first_choice_logits"]
                if a0_sym in la_map and b0_sym in la_map and a0_sym in lb_map and b0_sym in lb_map:
                    delta_i = 0.5 * ((la_map[a0_sym] - la_map[b0_sym]) - (lb_map[a0_sym] - lb_map[b0_sym]))
                    logit_deltas.append(float(delta_i))
    finally:
        cache_intact = lru.verify_and_clear()

    den = float(max(1, n))
    return {
        "mode": mode,
        "n_pairs": n,
        "strict_pair_acc": strict_pair / den,
        "side0_acc": side0_ok / den,
        "side1_acc": side1_ok / den,
        "strict_pair_count": strict_pair,
        "side0_count": side0_ok,
        "side1_count": side1_ok,
        "n_diff_pairs": n_diff,
        "first_id_flip_rate": (diff_flips / float(n_diff)) if n_diff > 0 else 0.0,
        "gold_logit_delta": (sum(logit_deltas) / float(len(logit_deltas))) if logit_deltas else 0.0,
        "by_flow": {k: dict(v) for k, v in sorted(by_flow.items())},
        "ctrl_twin_identical_all": ctrl_twin_identical_all,
        "cache_intact_all": cache_intact,
        "_side0_records": orig_preds,
    }


@torch.no_grad()
def run_s22a_anti_shortcut_and_equivariance_audit(
    bundle: S20HostBundle,
    pair_roots: Sequence[S22APairRoot],
    *,
    ref_bypass_snapshots: Sequence[dict[str, Any]],
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
) -> dict[str, Any]:
    """Run full Stage 22A anti-shortcut & equivariance audit suite:
    - `strict_pair_acc`, `side0_acc`, `side1_acc`, `first_id_flip_rate`, `gold_logit_delta`
    - `matched_signal_shuffle` (template/slot/SNR-matched unrelated root swap!)
    - `alias_equivariance`
    - `option_remap_equivariance`
    - `prefix_hash_invariance` (+ 24 S4 canonicalization byte identity)
    - `POWER_68`, `NULL_68`, and deceptive pure-text `bypass == 0.0`!
    """
    full_m = evaluate_s22a_pair_metrics(bundle, pair_roots, gate_mode=gate_mode, mode="full")
    pow_m = evaluate_s22a_pair_metrics(bundle, pair_roots, gate_mode=gate_mode, mode="power_68")
    null_m = evaluate_s22a_pair_metrics(bundle, pair_roots, gate_mode=gate_mode, mode="null_68")
    side0_records: list[tuple[S22APairRoot, dict[str, Any]]] = full_m.pop("_side0_records")
    pow_m.pop("_side0_records", None)
    null_m.pop("_side0_records", None)

    lru = S22AParentLRU(max_entries=(8 if bundle.device.type == "cuda" else 16))
    # 1. matched_signal_shuffle: group by (task_type, num_slots, round(snr_db, 1))
    buckets: dict[tuple[str, int, float], list[tuple[S22APairRoot, dict[str, Any], QuantizedOperatorState]]] = defaultdict(list)
    for pr, res0 in side0_records:
        st0, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(pr.page_a, mode="full"))
        bkey = (pr.query_a.task_type, int(pr.num_slots), round(float(pr.snr_db), 1))
        buckets[bkey].append((pr, res0, st0))

    shuf_checked = shuf_orig_ok = shuf_acc_ok = shuf_same_pred = 0
    shuf_all_matched = True
    alias_checked = alias_equiv = alias_strict = 0
    opt_checked = opt_equiv = opt_letter_rot = opt_strict = 0
    prefix_hash_mismatches = 0
    s4_canon_24_mismatches = 0

    try:
        for bkey, items in sorted(buckets.items()):
            m = len(items)
            if m >= 2:
                for i in range(m):
                    pr_i, res_i, st_i = items[i]
                    # Pick matched unrelated root j != i with different state_sha256
                    j = (i + 1) % m
                    pr_j, _, st_j = items[j]
                    if pr_i.root_id == pr_j.root_id or st_i.state_sha256 == st_j.state_sha256:
                        shuf_all_matched = False
                    if (
                        pr_i.query_a.task_type != pr_j.query_a.task_type
                        or pr_i.num_slots != pr_j.num_slots
                        or round(float(pr_i.snr_db), 1) != round(float(pr_j.snr_db), 1)
                    ):
                        shuf_all_matched = False
                    p_swapped = lru.get_or_prefill(bundle, st_j, gate_mode=gate_mode, page_hash=page_sha256(pr_j.page_a))
                    res_sw = _eval_free_run_query(bundle, p_swapped, pr_i.query_a)
                    shuf_checked += 1
                    shuf_orig_ok += int(res_i["strict_correct"])
                    shuf_acc_ok += int(res_sw["strict_correct"])
                    shuf_same_pred += int(res_sw["raw_gen_ids"] == res_i["raw_gen_ids"])

            # 2. alias_equivariance & 3. option_remap_equivariance on same items
            for pr_i, res_i, st_i in items:
                p_orig = lru.get_or_prefill(bundle, st_i, gate_mode=gate_mode, page_hash=page_sha256(pr_i.page_a))
                sem_orig = _decode_semantic_from_res(res_i, pr_i.query_a)

                # Alias renaming
                q_al = _rename_query_aliases(pr_i.query_a, pr_i.aliases)
                res_al = _eval_free_run_query(bundle, p_orig, q_al)
                sem_al = _decode_semantic_from_res(res_al, q_al)
                alias_checked += 1
                alias_strict += int(res_al["strict_correct"])
                if sem_orig is not None and sem_al == sem_orig:
                    alias_equiv += 1

                # Option remap (only on option-bearing queries: SIGN, AXIS, JUMP, SUM)
                if pr_i.query_a.option_map:
                    q_op = _remap_query_options(pr_i.query_a)
                    res_op = _eval_free_run_query(bundle, p_orig, q_op)
                    sem_op = _decode_semantic_from_res(res_op, q_op)
                    opt_checked += 1
                    opt_strict += int(res_op["strict_correct"])
                    if sem_orig is not None and sem_op == sem_orig:
                        opt_equiv += 1
                    if res_i["legal"] and res_op["legal"] and res_op["parsed"][-1] != res_i["parsed"][-1]:
                        opt_letter_rot += 1

        # 4. prefix_hash_invariance (+ 24 S4 canonicalization token ID invariance on first 4-slot root)
        for pr, _, st in [items[0] for items in buckets.values() if items][:4]:
            p1 = _prefill_bstruct_state_once(bundle, st, gate_mode=gate_mode, page_hash="hash_probe_A")
            p2 = _prefill_bstruct_state_once(bundle, st, gate_mode=gate_mode, page_hash="hash_probe_B")
            if p1.cache_sha256 != p2.cache_sha256:
                prefix_hash_mismatches += 1
            if pr.num_slots == 4:
                ref_tbl = render_s20_struct_table(st)
                ref_ids = bundle.tokenizer.encode(ref_tbl, add_special_tokens=False)
                for perm in ALL_S4_PERMS:
                    st_p = permute_operator_state(st, perm)
                    st_rec, _, _ = canonicalize_state_and_aliases(st_p)
                    if st_rec.state_sha256 != st.state_sha256:
                        s4_canon_24_mismatches += 1
                    elif bundle.tokenizer.encode(render_s20_struct_table(st_rec), add_special_tokens=False) != ref_ids:
                        s4_canon_24_mismatches += 1
    finally:
        lru_intact = lru.verify_and_clear()

    # 5. Deceptive pure-text native bypass == 0.0
    bypass_res = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass_snapshots
    )

    shuf_acc = shuf_acc_ok / float(max(1, shuf_checked))
    shuf_orig_acc = shuf_orig_ok / float(max(1, shuf_checked))
    return {
        "full_pair_metrics": full_m,
        "strict_pair_acc": full_m["strict_pair_acc"],
        "side0_acc": full_m["side0_acc"],
        "side1_acc": full_m["side1_acc"],
        "first_id_flip_rate": full_m["first_id_flip_rate"],
        "gold_logit_delta": full_m["gold_logit_delta"],
        "matched_signal_shuffle": {
            "n_checked": shuf_checked,
            "orig_side0_acc": shuf_orig_acc,
            "shuffled_acc": shuf_acc,
            "signal_causal_drop": shuf_orig_acc - shuf_acc,
            "same_pred_despite_shuffle_rate": shuf_same_pred / float(max(1, shuf_checked)),
            "all_swaps_matched_template_slot_snr": shuf_all_matched,
        },
        "alias_equivariance": {
            "n_checked": alias_checked,
            "semantic_equivariance_rate": alias_equiv / float(max(1, alias_checked)),
            "strict_acc_after_alias_rename": alias_strict / float(max(1, alias_checked)),
        },
        "option_remap_equivariance": {
            "n_checked": opt_checked,
            "semantic_equivariance_rate": opt_equiv / float(max(1, opt_checked)),
            "letter_rotation_follow_rate": opt_letter_rot / float(max(1, opt_checked)),
            "strict_acc_after_option_remap": opt_strict / float(max(1, opt_checked)),
        },
        "prefix_hash_invariance": {
            "prefix_hash_mismatches": prefix_hash_mismatches,
            "s4_canon_24_mismatches": s4_canon_24_mismatches,
            "passed": bool(prefix_hash_mismatches == 0 and s4_canon_24_mismatches == 0),
        },
        "POWER_68": {
            "strict_pair_acc": pow_m["strict_pair_acc"],
            "strict_pair_count": pow_m["strict_pair_count"],
            "ctrl_twin_identical_all": pow_m["ctrl_twin_identical_all"],
        },
        "NULL_68": {
            "strict_pair_acc": null_m["strict_pair_acc"],
            "strict_pair_count": null_m["strict_pair_count"],
            "ctrl_twin_identical_all": null_m["ctrl_twin_identical_all"],
        },
        "deceptive_text_bypass": bypass_res,
        "cache_intact_all": bool(full_m["cache_intact_all"] and pow_m["cache_intact_all"] and null_m["cache_intact_all"] and lru_intact),
    }


__all__ = [
    "S22AParentLRU",
    "S22ATFViewSpec",
    "S22ATrainConfig",
    "build_s22a_tf_view",
    "classify_a_d0r_stop_status",
    "compute_tf_weighted_ce_and_fields",
    "create_s22a_optimizer",
    "encode_s22a_gold_target",
    "evaluate_s22a_b2_nondeg64",
    "evaluate_s22a_eng8_regression",
    "evaluate_s22a_main_panels",
    "evaluate_s22a_pair_metrics",
    "evaluate_s22a_sum_field_diagnostics",
    "forward_s22a_tf_logits",
    "run_s22a_anti_shortcut_and_equivariance_audit",
    "run_s22a_tf_train_step",
    "s22a_lr_schedule",
]
