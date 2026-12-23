"""Stage 22A Stack v2 Pure-TF Optimization, Diagnostics & Fail-Closed Gate Engine.

Implements every Track 1A Stack v2 optimization & safety requirement while preserving
100% Pure Teacher Forcing (`teacher_forcing=True`, `scheduled_sampling=False`,
`self_roll_in=False`, strict `A-D0R -> A-S2` weight-isolation guard):
  (a) Per-task L2 gradient cap `tau_flow=0.50` BEFORE summing flows (downward-only; never
      boosts converged flows), followed by post-sum global L2 clip `1.0` via `torch._foreach_norm`.
  (b) Dynamic EMA `W_10^addr` field weighting (`a = b = 44.44%`, rest `11.11%`) with
      Phase-0 format warmup and automatic rebound if any non-(a,b) field `ema > 0.05`;
      `W_2 = (0.5, 0.5)` inside `A-D0R`/`A-S2`, `(0.95, 0.05)` strictly inside `A-S1 v2`.
  (c) `WSD-512` LR schedule (`W=16, lr_peak=2e-4, S_end=410, decay=0.20, lr_end=2e-5,
      beta2=0.98, wd=0.01`), `PlatCos` fallback trigger if `ema['a']` variance > `0.35`,
      and single-trunk cooldown branches `(204->256, 307->384, 410->512)` selected blind
      strictly on `a_s2_val64`.
  (d) Fixed `rsLoRA` scaling `4.0 / sqrt(r)` (NEVER `16.0 / sqrt(r)`!) and `P0_act`
      active-only `lora_B_q[active_out, r]` (`[4096, r]` on Qwen3.5-4B), mutually exclusive
      with `isolate_q_gate=False`.
  (e) Fail-closed gates: `official_root_gate_metric = "B2_comp_strict_roots"`,
      `STOP_ADDRESS`, `STOP_EXPOSURE_BIAS`, `STOP_MEMORIZER_TRAP`, and strict union
      `A-S1` gate (`PASS_SIGNAL_GROUNDED` vs `FORMAT_INIT_ONLY` + `VACUOUS_SIGNAL_BLIND`).
  (f) 5-replay diagnostic clamp (`all_free`, `clamp_A`, `free_A_clamp_B`, `clamp_AB`,
      `legal_wrong_A` with recomputed `truth_cf` + exact FP64 NLL decomposition),
      `per_view_ce` (`CLEAN`, `T1`, `T2`, `T12`), `cos(g_a, g_b)` telemetry (zero extra
      forward passes), right-padded `B=4` micro-batching, and `--ckpt-every 32` / `--resume`.
  (g) Full `--mock` CPU CLI (`preflight`, `smoke`, `run_a_s1`, `run_a_d0r`, `run_a_s2`,
      `eval_val64`, `eval_public`).
"""
from __future__ import annotations

import argparse
from collections import Counter, OrderedDict, defaultdict
from dataclasses import dataclass, replace
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import time
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage20_rcg_rnd.data_s20 import (
    ALL_S4_PERMS,
    QuantizedOperatorState,
    S20AbstRoot,
    S20B1Root,
    S20B2Root,
    S20Mode,
    S20QuerySpec,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    oracle_o2_state_solve,
    page_sha256,
    render_s20_struct_table,
    verify_lossless_24_to_307,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    ModalityGateState,
    PrefilledParentRecord,
    S20HostBundle,
    S20PrefixLatchedLoRALinear,
    _extract_cache,
    _forward_accepts_cache_kw,
    _forward_accepts_logits_to_keep_kw,
    _get_text_config,
    _locate_text_layers,
    _resolve_full_attn_layers,
    build_causal_gate_mask,
    build_interleaved_q_only_mask,
    clone_s20_session_cache,
    fork_and_generate_s20_strict,
    get_active_gate_state,
    hash_lora_snapshot,
    load_s20_host_bundle,
    modality_gate_context,
    prefill_parent_page_s20,
    render_s20_chat_segments,
    resolve_eos_token_ids,
    resolve_primary_eos_id,
    resolve_single_token_map,
    resolve_special_token_ids,
    resolve_think_token_ids,
    validate_s20_raw_frame,
    verify_deceptive_text_native_bypass_s20,
    verify_parent_intact,
    verify_tokenizer_s20_contract,
)
from research.stage20_rcg_rnd.losses_rollin_s20 import W_10_SUM_FRAME
from research.stage22_host_1a.data_s22a import S22AB2NonDegRoot, S22APairRoot
from research.stage22_host_1a.train_eval_s22a import (
    S22AParentLRU,
    S22ATFViewSpec,
    _decode_semantic_from_res,
    _eval_free_run_query,
    _extract_lora_layer_idx,
    _remap_query_options,
    _rename_query_aliases,
    build_s22a_tf_view,
    encode_s22a_gold_target,
)

from . import (
    S22A_V2_1_CURRICULUM_MODES,
    S22A_V2_1_DEFAULT_CURRICULUM,
    S22A_V2_1_DOMAIN_PREFIX,
    S22A_V2_1_OFF_AXIS_MAX_DEG,
    S22A_V2_ADAM_BETAS,
    S22A_V2_ADAM_EPS,
    S22A_V2_D0R_DIAG_STEP,
    S22A_V2_D0R_PASS_THRESH,
    S22A_V2_D0R_ROOTS_PER_PANEL,
    S22A_V2_D0R_TOTAL_STEPS,
    S22A_V2_DOMAIN_PREFIX,
    S22A_V2_EMA_DECAY,
    S22A_V2_EMA_L_READY_THRESH,
    S22A_V2_EMA_PIPES_READY_THRESH,
    S22A_V2_EMA_REBOUND_THRESH,
    S22A_V2_EVAL_VIEWS,
    S22A_V2_FULL_ATTN_LAYERS,
    S22A_V2_GLOBAL_TORCH_SEED,
    S22A_V2_INIT_SEEDS,
    S22A_V2_LORA_RANK,
    S22A_V2_LORA_TARGETS_ORDERED,
    S22A_V2_LR_END,
    S22A_V2_LR_PEAK,
    S22A_V2_MAX_GRAD_NORM,
    S22A_V2_MAX_WEIGHT_DECAY,
    S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
    S22A_V2_P0_ACT_PARAM_COUNT_4B,
    S22A_V2_PLATCOS_MID_LR,
    S22A_V2_PLATCOS_VAR_TRIGGER,
    S22A_V2_RSLORA_ALPHA_BASE,
    S22A_V2_S1_EPOCHS,
    S22A_V2_S1_PAIRS_PER_STEP,
    S22A_V2_S1_ROOTS_PER_TASK,
    S22A_V2_S1_TOTAL_STEPS,
    S22A_V2_S2_PAIRS_PER_STEP,
    S22A_V2_S2_ROOTS_PER_FLOW,
    S22A_V2_SPEC_ID,
    S22A_V2_TAU_FLOW,
    S22A_V2_W10_ADDR_RAW,
    S22A_V2_W2_S1,
    S22A_V2_W2_S2,
    S22A_V2_WARMUP_STEPS,
    S22A_V2_WEIGHT_DECAY,
    S22A_V2_WSD_BRANCHES,
    S22A_V2_WSD_DECAY_FRAC,
    S22A_V2_WSD_S_END,
    S22A_V2_WSD_TOTAL_STEPS,
)
from .data_s22a_v2 import (
    DeltaDomain,
    S22AV2SumEvalItem,
    audit_b2_nondeg64_invariants,
    audit_s22a_s1_coverage,
    audit_s22a_v2_isolation,
    audit_s22a_v2_s2_balance,
    build_4view_sum_items_from_b2_roots,
    build_a_s2_v2_1_dev_manifest,
    build_s22a_v2_1_multisnr_offaxis_pools,
    build_s22a_v2_1_val64_stress,
    build_s22a_v2_b2_nondeg64_panel,
    build_s22a_v2_d0r_manifest,
    build_s22a_v2_dev_gate64,
    build_s22a_v2_four_flow_step_batches,
    build_s22a_v2_s1_pools,
    build_s22a_v2_s1_step_batches,
    build_s22a_v2_s2_pools,
    build_s22a_v2_s2_val64,
)

StageV2Name = Literal["a_s1", "a_d0r", "a_s2"]
QGateMode = Literal["p0_act_compact", "c_qgate_unmasked", "legacy_masked", "no_gate_pure_attn"]
CurriculumMode = Literal["v2_1_multisnr_offaxis", "v2_fixed10"]

Q_GATE_MODE_FLAGS: dict[str, tuple[bool, bool]] = {
    "p0_act_compact": (True, True),
    "legacy_masked": (False, True),
    "c_qgate_unmasked": (False, False),
    "no_gate_pure_attn": (False, False),
}

FORBIDDEN_SUBTREE_TOKENS_V2: tuple[str, ...] = (
    "visual",
    "vision_tower",
    "vision_model",
    "multi_modal_projector",
    "lm_head",
    "embed_tokens",
    "linear_attn",
    ".mlp.",
)

SUM_FIELD_KEYS: tuple[str, ...] = ("a", "b", "s", "r", "L", "pipes", "eos")
SUM_REBOUND_RAW_FLOOR: dict[str, float] = {
    "s": 0.50,
    "r": 0.50,
    "L": 0.50,
    "pipes": 0.25,
    "eos": 0.25,
}
SUM_FIELD_INDICES: dict[str, tuple[int, ...]] = {
    "a": (0,),
    "b": (2,),
    "s": (4,),
    "r": (6,),
    "L": (8,),
    "pipes": (1, 3, 5, 7),
    "eos": (9,),
}


# ---------------------------------------------------------------------------
# 1. Fixed rsLoRA Scaling & P0_act Active-Only LoRA (`lora_B_q[4096, r]`)
# ---------------------------------------------------------------------------

def rslora_scaling_v2(rank: int, *, alpha_base: float = S22A_V2_RSLORA_ALPHA_BASE) -> float:
    """Fixed rsLoRA scaling: `sqrt(alpha_base) / sqrt(r)` = `4.0 / sqrt(r)` at `alpha_base=16.0`.

    NEVER uses the buggy `16.0 / sqrt(r)` formula (which silently multiplies LR by 4x at r=16!).
    """
    r = int(rank)
    if r < 1:
        raise ValueError(f"rank must be >= 1, got {rank}")
    ab = float(alpha_base)
    if ab <= 0.0 or not math.isfinite(ab):
        raise ValueError(f"alpha_base must be finite and > 0, got {alpha_base}")
    return math.sqrt(ab) / math.sqrt(float(r))


def resolve_q_gate_mode(
    *,
    q_gate_mode: QGateMode | None = None,
    p0_act_active_q_only: bool | None = None,
    isolate_q_gate: bool | None = None,
) -> tuple[QGateMode, bool, bool]:
    """Reconcile legacy `(p0_act_active_q_only, isolate_q_gate)` booleans with canonical 4-way `QGateMode`.

    Canonical mapping (eliminating contradictory inverted boolean interpretations):
      - `p0_act_compact`:     `p0_act_active_q_only=True,  isolate_q_gate=True`  (gate rows omitted from lora_B)
      - `legacy_masked`:      `p0_act_active_q_only=False, isolate_q_gate=True`  (full lora_B with output mask)
      - `c_qgate_unmasked`:   `p0_act_active_q_only=False, isolate_q_gate=False` (full q+gate LoRA unmasked)
      - `no_gate_pure_attn`:  `p0_act_active_q_only=False, isolate_q_gate=False` (non-gated pure attention)
    """
    if q_gate_mode is not None:
        if q_gate_mode not in Q_GATE_MODE_FLAGS:
            raise ValueError(
                f"Unknown q_gate_mode={q_gate_mode!r}; expected one of {tuple(Q_GATE_MODE_FLAGS.keys())}"
            )
        exp_p0, exp_iso = Q_GATE_MODE_FLAGS[q_gate_mode]
        if p0_act_active_q_only is not None and bool(p0_act_active_q_only) != exp_p0:
            raise ValueError(
                f"Contradictory q_gate_mode={q_gate_mode!r} (expects p0_act_active_q_only={exp_p0}) "
                f"vs explicit p0_act_active_q_only={p0_act_active_q_only}"
            )
        if isolate_q_gate is not None and bool(isolate_q_gate) != exp_iso:
            raise ValueError(
                f"Contradictory q_gate_mode={q_gate_mode!r} (expects isolate_q_gate={exp_iso}) "
                f"vs explicit isolate_q_gate={isolate_q_gate}"
            )
        return q_gate_mode, exp_p0, exp_iso

    eff_p0 = True if p0_act_active_q_only is None else bool(p0_act_active_q_only)
    eff_iso = True if isolate_q_gate is None else bool(isolate_q_gate)
    if eff_p0 and (not eff_iso):
        raise ValueError(
            "Mutually exclusive flags violated: p0_act_active_q_only=True requires isolate_q_gate=True "
            "(canonical q_gate_mode='p0_act_compact' omits gate rows from lora_B_q, so it cannot coexist "
            "with isolate_q_gate=False; use q_gate_mode='c_qgate_unmasked' for unmasked full q+gate LoRA)"
        )
    if eff_p0 and eff_iso:
        return "p0_act_compact", True, True
    if (not eff_p0) and eff_iso:
        return "legacy_masked", False, True
    return "c_qgate_unmasked", False, False


def validate_q_gate_flags(
    *,
    p0_act_active_q_only: bool,
    isolate_q_gate: bool,
    q_gate_mode: QGateMode | None = None,
) -> QGateMode:
    """Validate `(p0_act_active_q_only, isolate_q_gate)` and return canonical `QGateMode`."""
    resolved_mode, _, _ = resolve_q_gate_mode(
        q_gate_mode=q_gate_mode,
        p0_act_active_q_only=p0_act_active_q_only,
        isolate_q_gate=isolate_q_gate,
    )
    return resolved_mode


class P0ActLoRALinear(nn.Module):
    """Active-only `q_proj` FP32 prefix-latched LoRA (`lora_B` shape `[num_heads*head_dim, r]`).

    On Qwen3.5-4B (`out_features=8192`, `num_heads=16`, `head_dim=256`), `lora_B` has exact shape
    `[4096, r]` — removing all `524,288` dead gate rows (`-6.00 MiB` AdamW, halving B-GEMM)
    while producing mathematically identical output to masked `S20PrefixLatchedLoRALinear`
    and exact `0.0` clean bypass on pure-text inputs.
    """

    def __init__(
        self,
        base_layer: nn.Linear,
        *,
        num_heads: int,
        head_dim: int,
        rank: int = S22A_V2_LORA_RANK,
        alpha_base: float = S22A_V2_RSLORA_ALPHA_BASE,
        use_rslora: bool = True,
        layer_idx: int = -1,
        proj_name: str = "q_proj",
        order_index: int = -1,
        seed: int = 22100,
    ) -> None:
        super().__init__()
        if not isinstance(base_layer, nn.Linear):
            raise TypeError(f"Expected nn.Linear, got {type(base_layer).__name__}")
        self.base_layer = base_layer
        for p in self.base_layer.parameters():
            p.requires_grad_(False)

        self.in_features = int(base_layer.in_features)
        self.out_features = int(base_layer.out_features)
        self.num_heads = int(num_heads)
        self.head_dim = int(head_dim)
        self.active_out_features = self.num_heads * self.head_dim
        if self.out_features != 2 * self.active_out_features:
            raise ValueError(
                f"P0ActLoRALinear expects interleaved q+gate out_features={2 * self.active_out_features}, "
                f"got {self.out_features}"
            )
        self.rank = int(rank)
        self.alpha_base = float(alpha_base)
        self.use_rslora = bool(use_rslora)
        self.scaling = rslora_scaling_v2(self.rank, alpha_base=self.alpha_base) if self.use_rslora else (self.alpha_base / float(self.rank))
        self.layer_idx = int(layer_idx)
        self.proj_name = str(proj_name)
        self.order_index = int(order_index)
        self.q_gate_isolated = True
        self.is_p0_act = True

        dev = base_layer.weight.device
        gen = torch.Generator(device="cpu").manual_seed(int(seed))
        bound = 1.0 / math.sqrt(float(self.in_features))
        a_init = torch.empty((self.rank, self.in_features), dtype=torch.float32)
        a_init.uniform_(-bound, bound, generator=gen)
        b_init = torch.zeros((self.active_out_features, self.rank), dtype=torch.float32)

        self.lora_A = nn.Parameter(a_init.to(device=dev))
        self.lora_B = nn.Parameter(b_init.to(device=dev))

    @property
    def weight(self) -> torch.Tensor:
        return self.base_layer.weight

    @property
    def bias(self) -> torch.Tensor | None:
        return self.base_layer.bias

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        base_out = self.base_layer(x)
        state = get_active_gate_state()
        if state is None or state.mode == "frozen" or state.clean_bypass:
            return base_out

        h = F.linear(x.to(dtype=torch.float32), self.lora_A)
        delta_q_fp32 = F.linear(h, self.lora_B) * self.scaling
        delta_q_heads = delta_q_fp32.view(*x.shape[:-1], self.num_heads, self.head_dim)
        zeros_gate = torch.zeros_like(delta_q_heads)
        # Pack exact [..., num_heads, 2, head_dim] BEFORE cast to BF16/base_out.dtype
        delta = torch.stack((delta_q_heads, zeros_gate), dim=-2).reshape(base_out.shape).to(dtype=base_out.dtype)

        if state.mode == "ungated":
            return base_out + delta
        g_bool = state.resolve_bool_mask(x)
        if g_bool is None:
            return base_out + delta
        return torch.where(g_bool, base_out + delta, base_out)


_LORA_WRAPPER_TYPES = (S20PrefixLatchedLoRALinear, P0ActLoRALinear)


def _ordered_s22a_v2_lora_modules(model: nn.Module) -> list[tuple[str, nn.Module]]:
    mods: list[tuple[str, nn.Module]] = []
    for name, mod in model.named_modules():
        if isinstance(mod, _LORA_WRAPPER_TYPES):
            mods.append((name, mod))
    proj_rank = {p: i for i, p in enumerate(S22A_V2_LORA_TARGETS_ORDERED)}
    mods.sort(key=lambda item: (int(getattr(item[1], "layer_idx", -1)), proj_rank.get(str(getattr(item[1], "proj_name", "")), 99), item[0]))
    return mods


def collect_s22a_v2_lora_params(model: nn.Module) -> list[tuple[str, nn.Parameter]]:
    out: list[tuple[str, nn.Parameter]] = []
    for name, mod in _ordered_s22a_v2_lora_modules(model):
        out.append((f"{name}.lora_A", getattr(mod, "lora_A")))
        out.append((f"{name}.lora_B", getattr(mod, "lora_B")))
    return out


def snapshot_s22a_v2_lora_weights(model: nn.Module) -> dict[str, torch.Tensor]:
    return {name: p.detach().cpu().clone() for name, p in collect_s22a_v2_lora_params(model)}


def load_s22a_v2_lora_weights(model: nn.Module, snap: dict[str, torch.Tensor]) -> None:
    params = collect_s22a_v2_lora_params(model)
    if set(snap.keys()) != {name for name, _ in params}:
        raise ValueError("V2 LoRA snapshot key mismatch")
    with torch.no_grad():
        for name, p in params:
            if tuple(snap[name].shape) != tuple(p.shape):
                raise ValueError(f"V2 LoRA shape mismatch on {name}: {tuple(snap[name].shape)} vs {tuple(p.shape)}")
            p.copy_(snap[name].to(device=p.device, dtype=p.dtype))


def reset_s22a_v2_lora_weights(model: nn.Module, *, init_seed: int) -> None:
    for j, (_name, mod) in enumerate(_ordered_s22a_v2_lora_modules(model)):
        gen = torch.Generator(device="cpu").manual_seed(int(init_seed) + j)
        in_f = int(getattr(mod, "in_features"))
        r = int(getattr(mod, "rank"))
        bound = 1.0 / math.sqrt(float(in_f))
        a_new = torch.empty((r, in_f), dtype=torch.float32)
        a_new.uniform_(-bound, bound, generator=gen)
        with torch.no_grad():
            getattr(mod, "lora_A").copy_(a_new.to(device=getattr(mod, "lora_A").device))
            getattr(mod, "lora_B").zero_()


def inject_s22a_v2_lora(
    model: nn.Module,
    *,
    init_seed: int,
    rank: int = S22A_V2_LORA_RANK,
    alpha_base: float = S22A_V2_RSLORA_ALPHA_BASE,
    use_rslora: bool = True,
    p0_act_active_q_only: bool | None = None,
    isolate_q_gate: bool | None = None,
    q_gate_mode: QGateMode | None = None,
    allowed_layer_indices: Sequence[int] | None = None,
) -> dict[str, Any]:
    """Inject Stack v2 FP32 LoRA (`p0_act_compact`, `legacy_masked`, `c_qgate_unmasked`, or `no_gate_pure_attn`)."""
    resolved_q_mode, eff_p0_act, eff_iso_q = resolve_q_gate_mode(
        q_gate_mode=q_gate_mode,
        p0_act_active_q_only=p0_act_active_q_only,
        isolate_q_gate=isolate_q_gate,
    )
    p0_act_active_q_only = eff_p0_act
    isolate_q_gate = eff_iso_q
    eff_scaling = rslora_scaling_v2(rank, alpha_base=alpha_base) if use_rslora else (float(alpha_base) / float(rank))

    for p in model.parameters():
        p.requires_grad_(False)

    prefix, layers = _locate_text_layers(model)
    n_layers = len(layers)
    if allowed_layer_indices is not None:
        layer_whitelist = sorted(set(int(i) for i in allowed_layer_indices))
    elif n_layers == 32:
        layer_whitelist = sorted(S22A_V2_FULL_ATTN_LAYERS)
    else:
        layer_whitelist = list(range(n_layers))

    cfg = getattr(getattr(model, "config", None), "text_config", None) or getattr(model, "config", None)
    cfg_head_dim = getattr(cfg, "head_dim", None)
    cfg_num_heads = getattr(cfg, "num_attention_heads", None)

    injected_records: list[dict[str, Any]] = []
    q_gate_isolated_layers: list[int] = []
    p0_act_layers: list[int] = []
    mod_counter = 0

    for layer_idx in layer_whitelist:
        layer = layers[layer_idx]
        attn_block = getattr(layer, "self_attn", None)
        attn_prefix = f"{prefix}.{layer_idx}.self_attn"
        if attn_block is None:
            attn_block = layer
            attn_prefix = f"{prefix}.{layer_idx}"
        block_head_dim = getattr(attn_block, "head_dim", cfg_head_dim)

        for child_name in S22A_V2_LORA_TARGETS_ORDERED:
            child_mod = getattr(attn_block, child_name, None)
            if child_mod is None or not isinstance(child_mod, nn.Linear):
                continue
            if isinstance(child_mod, _LORA_WRAPPER_TYPES):
                continue

            o_proj = getattr(attn_block, "o_proj", None)
            o_in = getattr(o_proj, "in_features", None) if o_proj is not None else None
            expected_q_dim = (
                int(o_in)
                if o_in is not None
                else (int(cfg_num_heads) * int(block_head_dim) if (cfg_num_heads is not None and block_head_dim is not None) else None)
            )
            has_interleaved_gate = (
                child_name == "q_proj"
                and block_head_dim is not None
                and expected_q_dim is not None
                and child_mod.out_features == 2 * int(expected_q_dim)
            )

            wrapped: nn.Module
            if has_interleaved_gate and p0_act_active_q_only:
                n_heads = int(expected_q_dim) // int(block_head_dim)
                wrapped = P0ActLoRALinear(
                    child_mod,
                    num_heads=n_heads,
                    head_dim=int(block_head_dim),
                    rank=rank,
                    alpha_base=alpha_base,
                    use_rslora=use_rslora,
                    layer_idx=layer_idx,
                    proj_name=child_name,
                    order_index=mod_counter,
                    seed=int(init_seed) + mod_counter,
                )
                q_gate_isolated_layers.append(layer_idx)
                p0_act_layers.append(layer_idx)
            else:
                out_mask: torch.Tensor | None = None
                if has_interleaved_gate and isolate_q_gate:
                    out_mask = build_interleaved_q_only_mask(child_mod.out_features, int(block_head_dim))
                    q_gate_isolated_layers.append(layer_idx)
                w_s20 = S20PrefixLatchedLoRALinear(
                    child_mod,
                    rank=rank,
                    alpha=float(alpha_base),
                    dropout=0.0,
                    layer_idx=layer_idx,
                    proj_name=child_name,
                    order_index=mod_counter,
                    output_channel_mask=out_mask,
                    seed=int(init_seed) + mod_counter,
                )
                w_s20.scaling = eff_scaling
                wrapped = w_s20

            setattr(attn_block, child_name, wrapped)
            injected_records.append(
                {
                    "order_index": mod_counter,
                    "seed": int(init_seed) + mod_counter,
                    "name": f"{attn_prefix}.{child_name}",
                    "layer_idx": layer_idx,
                    "proj": child_name,
                    "rank": int(rank),
                    "scaling": float(eff_scaling),
                    "is_p0_act": bool(isinstance(wrapped, P0ActLoRALinear)),
                    "q_gate_isolated": bool(getattr(wrapped, "q_gate_isolated", False)),
                    "lora_B_shape": list(getattr(wrapped, "lora_B").shape),
                    "lora_params": int(getattr(wrapped, "lora_A").numel() + getattr(wrapped, "lora_B").numel()),
                }
            )
            mod_counter += 1

    res = audit_s22a_v2_lora_whitelist(
        model,
        allowed_layer_indices=layer_whitelist,
        injected_records=injected_records,
        q_gate_isolated_layers=q_gate_isolated_layers,
        p0_act_layers=p0_act_layers,
        p0_act_active_q_only=p0_act_active_q_only,
        rank=rank,
        expected_scaling=eff_scaling,
        is_qwen35_4b=(n_layers == 32),
    )
    res["q_gate_mode"] = resolved_q_mode
    return res


def audit_s22a_v2_lora_whitelist(
    model: nn.Module,
    *,
    allowed_layer_indices: Sequence[int],
    injected_records: Sequence[dict[str, Any]] | None = None,
    q_gate_isolated_layers: Sequence[int] | None = None,
    p0_act_layers: Sequence[int] | None = None,
    p0_act_active_q_only: bool = True,
    rank: int = S22A_V2_LORA_RANK,
    expected_scaling: float | None = None,
    is_qwen35_4b: bool = False,
) -> dict[str, Any]:
    allowed_set = set(int(i) for i in allowed_layer_indices)
    ordered = _ordered_s22a_v2_lora_modules(model)
    forbidden_hits: list[str] = []
    for name, mod in ordered:
        low = name.lower()
        if any(tok in low for tok in FORBIDDEN_SUBTREE_TOKENS_V2):
            forbidden_hits.append(name)
        if int(getattr(mod, "layer_idx", -1)) not in allowed_set:
            forbidden_hits.append(name)
        if getattr(mod, "lora_A").dtype != torch.float32 or getattr(mod, "lora_B").dtype != torch.float32:
            forbidden_hits.append(f"{name}:non_fp32")
        if expected_scaling is not None and abs(float(getattr(mod, "scaling")) - float(expected_scaling)) > 1e-12:
            forbidden_hits.append(f"{name}:bad_scaling")

    trainable_params = 0
    non_lora_trainable: list[str] = []
    for pname, p in model.named_parameters():
        if p.requires_grad:
            trainable_params += int(p.numel())
            if not (pname.endswith(".lora_A") or pname.endswith(".lora_B")):
                non_lora_trainable.append(pname)

    exact_4b_ok = True
    if is_qwen35_4b and p0_act_active_q_only and int(rank) == 16:
        exact_4b_ok = (len(ordered) == 32 and trainable_params == S22A_V2_P0_ACT_PARAM_COUNT_4B)

    passed = (len(forbidden_hits) == 0 and len(non_lora_trainable) == 0 and len(ordered) > 0 and exact_4b_ok)
    if not passed:
        raise RuntimeError(
            f"Stage 22A V2 LoRA whitelist audit failed: modules={len(ordered)}, "
            f"trainable={trainable_params}, forbidden={forbidden_hits}, non_lora={non_lora_trainable}"
        )
    return {
        "audit_passed": True,
        "num_wrapped_modules": len(ordered),
        "total_trainable_params": trainable_params,
        "q_gate_isolated_layers": sorted(set(q_gate_isolated_layers or ())),
        "p0_act_layers": sorted(set(p0_act_layers or ())),
        "p0_act_active_q_only": bool(p0_act_active_q_only),
        "scaling": float(expected_scaling) if expected_scaling is not None else None,
        "forbidden_hits": forbidden_hits,
        "non_lora_trainable": non_lora_trainable,
        "wrapped_modules": list(injected_records or ()),
    }


# ---------------------------------------------------------------------------
# 2. Pure-TF Config, W_2 Stage Rule, Dynamic EMA W_10^addr & WSD-512 Schedule
# ---------------------------------------------------------------------------

def get_w2_for_stage(stage_name: StageV2Name) -> tuple[float, float]:
    """Return `(w_ans, w_eos)`: `(0.95, 0.05)` strictly in `a_s1`, `(0.5, 0.5)` in `a_d0r`/`a_s2`."""
    if stage_name == "a_s1":
        return S22A_V2_W2_S1
    if stage_name in ("a_d0r", "a_s2"):
        return S22A_V2_W2_S2
    raise ValueError(f"Unknown stage_name={stage_name!r}; expected 'a_s1', 'a_d0r', or 'a_s2'")


@dataclass(frozen=True)
class S22AV2TrainConfig:
    """Immutable Stack v2 Pure-TF training contract (fail-closed)."""

    teacher_forcing: bool = True
    self_roll_in: bool = False
    scheduled_sampling: bool = False
    margin_loss: bool = False
    enable_thinking: bool = False
    d0r_weights_migrated: bool = False
    stage_name: StageV2Name = "a_s2"
    tau_flow: float = S22A_V2_TAU_FLOW
    max_grad_norm: float = S22A_V2_MAX_GRAD_NORM
    lr_peak: float = S22A_V2_LR_PEAK
    lr_end: float = S22A_V2_LR_END
    platcos_mid_lr: float = S22A_V2_PLATCOS_MID_LR
    warmup_steps: int = S22A_V2_WARMUP_STEPS
    wsd_s_end: int = S22A_V2_WSD_S_END
    wsd_decay_frac: float = S22A_V2_WSD_DECAY_FRAC
    wsd_total_steps: int = S22A_V2_WSD_TOTAL_STEPS
    betas: tuple[float, float] = S22A_V2_ADAM_BETAS
    eps: float = S22A_V2_ADAM_EPS
    weight_decay: float = S22A_V2_WEIGHT_DECAY
    ema_decay: float = S22A_V2_EMA_DECAY
    ema_rebound_thresh: float = S22A_V2_EMA_REBOUND_THRESH
    platcos_var_trigger: float = S22A_V2_PLATCOS_VAR_TRIGGER
    platcos_min_step: int = 250
    use_rslora: bool = True
    rslora_alpha_base: float = S22A_V2_RSLORA_ALPHA_BASE
    p0_act_active_q_only: bool = True
    isolate_q_gate: bool = True
    q_gate_mode: QGateMode | None = None
    micro_batch_size: int = 4
    ckpt_every: int = 32
    cos_ab_every: int = 16
    layer_grad_every: int = 8
    fused_adamw: bool | None = None
    curriculum_mode: CurriculumMode = S22A_V2_1_DEFAULT_CURRICULUM
    delta_domain: DeltaDomain = "fin4"
    off_axis_max_deg: float = S22A_V2_1_OFF_AXIS_MAX_DEG
    suffix_version: str | None = None

    def __post_init__(self) -> None:
        if self.teacher_forcing is not True:
            raise ValueError("Stack v2 LOCKED RULE violation: teacher_forcing MUST be True")
        if self.self_roll_in is not False:
            raise ValueError("Stack v2 LOCKED RULE violation: self_roll_in MUST be False")
        if self.scheduled_sampling is not False:
            raise ValueError("Stack v2 LOCKED RULE violation: scheduled_sampling MUST be False")
        if self.margin_loss is not False:
            raise ValueError("Stack v2 LOCKED RULE violation: margin_loss MUST be False")
        if self.enable_thinking is not False:
            raise ValueError("Stack v2 LOCKED RULE violation: enable_thinking MUST be False")
        if self.d0r_weights_migrated is not False:
            raise ValueError("Stack v2 ISOLATION violation: A-D0R weights MUST NEVER migrate to A-S2")
        resolved_mode = validate_q_gate_flags(
            p0_act_active_q_only=self.p0_act_active_q_only,
            isolate_q_gate=self.isolate_q_gate,
            q_gate_mode=self.q_gate_mode,
        )
        if self.q_gate_mode is None:
            object.__setattr__(self, "q_gate_mode", resolved_mode)
        if self.curriculum_mode not in S22A_V2_1_CURRICULUM_MODES:
            raise ValueError(
                f"Unknown curriculum_mode={self.curriculum_mode!r}; expected one of {S22A_V2_1_CURRICULUM_MODES}"
            )
        if self.delta_domain not in ("fin4", "binary"):
            raise ValueError(f"Unknown delta_domain={self.delta_domain!r}; expected 'fin4' or 'binary'")
        if not (0.0 <= float(self.off_axis_max_deg) <= 38.0):
            raise ValueError(f"off_axis_max_deg must be in [0, 38], got {self.off_axis_max_deg}")
        get_w2_for_stage(self.stage_name)
        if float(self.tau_flow) <= 0.0:
            raise ValueError(f"tau_flow must be > 0, got {self.tau_flow}")
        if float(self.max_grad_norm) <= 0.0:
            raise ValueError(f"max_grad_norm must be > 0, got {self.max_grad_norm}")
        if float(self.lr_peak) <= 0.0 or float(self.lr_end) <= 0.0 or float(self.lr_end) > float(self.lr_peak):
            raise ValueError(f"Invalid LR bounds: peak={self.lr_peak}, end={self.lr_end}")
        if int(self.warmup_steps) < 1:
            raise ValueError(f"warmup_steps must be >= 1, got {self.warmup_steps}")
        if not (0.0 < float(self.weight_decay) <= S22A_V2_MAX_WEIGHT_DECAY) and float(self.weight_decay) != 0.0:
            raise ValueError(f"weight_decay must be in [0, {S22A_V2_MAX_WEIGHT_DECAY}], got {self.weight_decay}")
        if not (0.0 < float(self.wsd_decay_frac) < 1.0):
            raise ValueError(f"wsd_decay_frac must be in (0, 1), got {self.wsd_decay_frac}")
        if int(self.micro_batch_size) < 1:
            raise ValueError(f"micro_batch_size must be >= 1, got {self.micro_batch_size}")
        if int(self.ckpt_every) < 1:
            raise ValueError(f"ckpt_every must be >= 1, got {self.ckpt_every}")

    def fingerprint(self) -> str:
        payload = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(payload.encode("utf-8")).hexdigest()

    def to_dict(self) -> dict[str, Any]:
        return {
            "teacher_forcing": self.teacher_forcing,
            "self_roll_in": self.self_roll_in,
            "scheduled_sampling": self.scheduled_sampling,
            "margin_loss": self.margin_loss,
            "enable_thinking": self.enable_thinking,
            "d0r_weights_migrated": self.d0r_weights_migrated,
            "stage_name": self.stage_name,
            "tau_flow": self.tau_flow,
            "max_grad_norm": self.max_grad_norm,
            "lr_peak": self.lr_peak,
            "lr_end": self.lr_end,
            "platcos_mid_lr": self.platcos_mid_lr,
            "warmup_steps": self.warmup_steps,
            "wsd_s_end": self.wsd_s_end,
            "wsd_decay_frac": self.wsd_decay_frac,
            "wsd_total_steps": self.wsd_total_steps,
            "betas": list(self.betas),
            "eps": self.eps,
            "weight_decay": self.weight_decay,
            "ema_decay": self.ema_decay,
            "ema_rebound_thresh": self.ema_rebound_thresh,
            "platcos_var_trigger": self.platcos_var_trigger,
            "platcos_min_step": self.platcos_min_step,
            "use_rslora": self.use_rslora,
            "rslora_alpha_base": self.rslora_alpha_base,
            "p0_act_active_q_only": self.p0_act_active_q_only,
            "isolate_q_gate": self.isolate_q_gate,
            "q_gate_mode": self.q_gate_mode,
            "micro_batch_size": self.micro_batch_size,
            "ckpt_every": self.ckpt_every,
            "cos_ab_every": self.cos_ab_every,
            "layer_grad_every": self.layer_grad_every,
            "curriculum_mode": self.curriculum_mode,
            "delta_domain": self.delta_domain,
            "off_axis_max_deg": self.off_axis_max_deg,
            "suffix_version": self.suffix_version,
        }


def normalized_w10_addr_weights() -> tuple[float, ...]:
    total = float(sum(S22A_V2_W10_ADDR_RAW))
    return tuple(float(x) / total for x in S22A_V2_W10_ADDR_RAW)


class DynamicEMAFieldWeighter:
    """Dynamic EMA `W_10^addr` controller (`a = b = 44.44%`, rest `11.11%`) with automatic rebound."""

    def __init__(
        self,
        *,
        decay: float = S22A_V2_EMA_DECAY,
        rebound_thresh: float = S22A_V2_EMA_REBOUND_THRESH,
        pipes_ready_thresh: float = S22A_V2_EMA_PIPES_READY_THRESH,
        l_ready_thresh: float = S22A_V2_EMA_L_READY_THRESH,
    ) -> None:
        self.decay = float(decay)
        self.rebound_thresh = float(rebound_thresh)
        self.pipes_ready_thresh = float(pipes_ready_thresh)
        self.l_ready_thresh = float(l_ready_thresh)
        self.ema: dict[str, float | None] = {k: None for k in SUM_FIELD_KEYS}
        self.phase1_entered: bool = False
        self.ema_a_history: list[tuple[int, float]] = []
        self.last_phase: str = "phase0_frame"
        self.last_rebounded: list[str] = []

    def update(self, field_losses: dict[str, float], *, step_1based: int | None = None) -> None:
        for k in SUM_FIELD_KEYS:
            if k not in field_losses or field_losses[k] is None:
                continue
            val = float(field_losses[k])
            if not math.isfinite(val):
                continue
            prev = self.ema[k]
            self.ema[k] = val if prev is None else (self.decay * prev + (1.0 - self.decay) * val)
        if step_1based is not None and self.ema["a"] is not None:
            self.ema_a_history.append((int(step_1based), float(self.ema["a"])))
        ep = self.ema["pipes"]
        el = self.ema["L"]
        if (not self.phase1_entered) and (ep is not None and el is not None) and (ep < self.pipes_ready_thresh and el < self.l_ready_thresh):
            self.phase1_entered = True

    def current_w10(self) -> tuple[float, ...]:
        if not self.phase1_entered:
            self.last_phase = "phase0_frame"
            self.last_rebounded = []
            return tuple(float(x) for x in W_10_SUM_FRAME)

        raw = list(S22A_V2_W10_ADDR_RAW)
        rebounded: list[str] = []
        for field in ("s", "r", "L", "pipes", "eos"):
            ev = self.ema.get(field)
            if ev is not None and ev > self.rebound_thresh:
                rebounded.append(field)
                floor_val = SUM_REBOUND_RAW_FLOOR[field]
                for idx in SUM_FIELD_INDICES[field]:
                    raw[idx] = max(raw[idx], floor_val)
        total = float(sum(raw))
        self.last_phase = "phase1_rebound" if rebounded else "phase1_addr"
        self.last_rebounded = rebounded
        return tuple(float(x) / total for x in raw)

    def ema_a_variance(self, *, min_step: int = 250) -> float:
        vals = [v for s, v in self.ema_a_history if s >= int(min_step)]
        if len(vals) < 2:
            return 0.0
        mean_v = sum(vals) / float(len(vals))
        return sum((v - mean_v) ** 2 for v in vals) / float(len(vals))

    def should_trigger_platcos(
        self,
        step_1based: int,
        *,
        var_thresh: float = S22A_V2_PLATCOS_VAR_TRIGGER,
        min_step: int = 250,
    ) -> bool:
        if int(step_1based) < int(min_step):
            return False
        return self.ema_a_variance(min_step=min_step) > float(var_thresh)

    def state_dict(self) -> dict[str, Any]:
        return {
            "decay": self.decay,
            "rebound_thresh": self.rebound_thresh,
            "pipes_ready_thresh": self.pipes_ready_thresh,
            "l_ready_thresh": self.l_ready_thresh,
            "ema": dict(self.ema),
            "phase1_entered": self.phase1_entered,
            "ema_a_history": list(self.ema_a_history),
            "last_phase": self.last_phase,
            "last_rebounded": list(self.last_rebounded),
        }

    def load_state_dict(self, sd: dict[str, Any]) -> None:
        self.ema = {k: (None if sd["ema"].get(k) is None else float(sd["ema"][k])) for k in SUM_FIELD_KEYS}
        self.phase1_entered = bool(sd.get("phase1_entered", False))
        self.ema_a_history = [(int(s), float(v)) for s, v in sd.get("ema_a_history", ())]
        self.last_phase = str(sd.get("last_phase", "phase0_frame"))
        self.last_rebounded = [str(x) for x in sd.get("last_rebounded", ())]


def wsd_lr_schedule(
    step_1based: int,
    *,
    total_steps: int = S22A_V2_WSD_TOTAL_STEPS,
    warmup_steps: int = S22A_V2_WARMUP_STEPS,
    s_end: int | None = S22A_V2_WSD_S_END,
    decay_frac: float = S22A_V2_WSD_DECAY_FRAC,
    lr_peak: float = S22A_V2_LR_PEAK,
    lr_end: float = S22A_V2_LR_END,
) -> float:
    """WSD schedule: linear warmup `1..W`, stable plateau `W+1..S_end`, cosine cooldown `S_end+1..T`."""
    t = int(step_1based)
    cap_t = int(total_steps)
    w = int(warmup_steps)
    if t < 1:
        raise ValueError(f"step_1based must be >= 1, got {t}")
    eff_s_end = int(round(cap_t * (1.0 - float(decay_frac)))) if s_end is None else int(s_end)
    eff_s_end = max(w, min(cap_t, eff_s_end))
    if t <= w:
        return float(lr_peak) * float(t) / float(max(1, w))
    if t <= eff_s_end:
        return float(lr_peak)
    decay_len = max(1, cap_t - eff_s_end)
    prog = min(1.0, float(t - eff_s_end) / float(decay_len))
    return float(lr_end) + 0.5 * (float(lr_peak) - float(lr_end)) * (1.0 + math.cos(math.pi * prog))


def platcos_lr_schedule(
    step_1based: int,
    *,
    total_steps: int = S22A_V2_WSD_TOTAL_STEPS,
    warmup_steps: int = S22A_V2_WARMUP_STEPS,
    s_end: int | None = S22A_V2_WSD_S_END,
    decay_frac: float = S22A_V2_WSD_DECAY_FRAC,
    lr_peak: float = S22A_V2_LR_PEAK,
    mid_lr: float = S22A_V2_PLATCOS_MID_LR,
    lr_end: float = S22A_V2_LR_END,
) -> float:
    """PlatCos fallback: warmup `1..W`, gentle linear slope `lr_peak -> mid_lr`, cosine `mid_lr -> lr_end`."""
    t = int(step_1based)
    cap_t = int(total_steps)
    w = int(warmup_steps)
    eff_s_end = int(round(cap_t * (1.0 - float(decay_frac)))) if s_end is None else int(s_end)
    eff_s_end = max(w, min(cap_t, eff_s_end))
    if t <= w:
        return float(lr_peak) * float(t) / float(max(1, w))
    if t <= eff_s_end:
        prog_p = float(t - w) / float(max(1, eff_s_end - w))
        return float(lr_peak) + prog_p * (float(mid_lr) - float(lr_peak))
    prog_d = min(1.0, float(t - eff_s_end) / float(max(1, cap_t - eff_s_end)))
    return float(lr_end) + 0.5 * (float(mid_lr) - float(lr_end)) * (1.0 + math.cos(math.pi * prog_d))


def compare_wsd_vs_cosine256_lr_mass(*, after_step: int = 150) -> dict[str, float]:
    """Compute exact post-step LR mass ratio of WSD-512 vs Cosine-256."""
    from research.stage22_host_1a.train_eval_s22a import s22a_lr_schedule

    cos_mass = sum(s22a_lr_schedule(t, 256, warmup_steps=16, lr_peak=2e-4, lr_end=2e-5) for t in range(after_step + 1, 257))
    wsd_mass = sum(wsd_lr_schedule(t, total_steps=512, warmup_steps=16, s_end=410, lr_peak=2e-4, lr_end=2e-5) for t in range(after_step + 1, 513))
    return {
        "cosine256_post_mass": cos_mass,
        "wsd512_post_mass": wsd_mass,
        "ratio": wsd_mass / max(1e-30, cos_mass),
    }


class WSDController:
    """Stateful WSD-512 LR controller with automatic PlatCos fallback trigger & checkpoint serialization."""

    def __init__(self, cfg: S22AV2TrainConfig, *, total_steps: int | None = None, s_end: int | None = None) -> None:
        self.cfg = cfg
        self.total_steps = int(cfg.wsd_total_steps if total_steps is None else total_steps)
        if s_end is not None:
            self.s_end = int(s_end)
        elif self.total_steps == cfg.wsd_total_steps:
            self.s_end = int(cfg.wsd_s_end)
        else:
            self.s_end = max(int(cfg.warmup_steps), int(round(self.total_steps * (1.0 - float(cfg.wsd_decay_frac)))))
        self.platcos_triggered: bool = False
        self.platcos_trigger_step: int | None = None

    def lr_at(self, step_1based: int, weighter: DynamicEMAFieldWeighter | None = None) -> float:
        if (not self.platcos_triggered) and weighter is not None:
            if weighter.should_trigger_platcos(
                step_1based,
                var_thresh=self.cfg.platcos_var_trigger,
                min_step=self.cfg.platcos_min_step,
            ):
                self.platcos_triggered = True
                self.platcos_trigger_step = int(step_1based)
        if self.platcos_triggered:
            return platcos_lr_schedule(
                step_1based,
                total_steps=self.total_steps,
                warmup_steps=self.cfg.warmup_steps,
                s_end=self.s_end,
                lr_peak=self.cfg.lr_peak,
                mid_lr=self.cfg.platcos_mid_lr,
                lr_end=self.cfg.lr_end,
            )
        return wsd_lr_schedule(
            step_1based,
            total_steps=self.total_steps,
            warmup_steps=self.cfg.warmup_steps,
            s_end=self.s_end,
            lr_peak=self.cfg.lr_peak,
            lr_end=self.cfg.lr_end,
        )

    def state_dict(self) -> dict[str, Any]:
        return {
            "total_steps": self.total_steps,
            "s_end": self.s_end,
            "platcos_triggered": self.platcos_triggered,
            "platcos_trigger_step": self.platcos_trigger_step,
        }

    def load_state_dict(self, sd: dict[str, Any]) -> None:
        self.total_steps = int(sd["total_steps"])
        self.s_end = int(sd["s_end"])
        self.platcos_triggered = bool(sd["platcos_triggered"])
        self.platcos_trigger_step = None if sd["platcos_trigger_step"] is None else int(sd["platcos_trigger_step"])


def select_wsd_branch_blind(branch_evals: Sequence[dict[str, Any]]) -> dict[str, Any]:
    """Select best single-trunk cooldown branch `(204->256, 307->384, 410->512)` BLIND on `a_s2_val64`."""
    if not branch_evals:
        raise ValueError("branch_evals must be non-empty")
    for rec in branch_evals:
        split_name = str(rec.get("eval_split", ""))
        if split_name != "a_s2_val64":
            raise ValueError(
                f"WSD branch selection MUST be strictly blind on 'a_s2_val64'; got eval_split={split_name!r} "
                "(peeking at dev_gate64 or blind64 is forbidden!)"
            )
    best = max(
        branch_evals,
        key=lambda r: (
            int(r.get(S22A_V2_OFFICIAL_ROOT_GATE_METRIC, 0)),
            int(r.get("B2_NONDEG64_strict_roots", 0)),
            -float(r.get("val_mean_ce", 0.0)),
            -int(r.get("total_steps", 0)),
        ),
    )
    n_candidates = len(branch_evals)
    selection_mode = (
        "FIXED_SINGLE_BRANCH_NOT_MULTI_BRANCH_SELECTION"
        if n_candidates == 1
        else "MULTI_BRANCH_BLIND_VAL64_SELECTION"
    )
    return {
        "selected_split": "a_s2_val64",
        "selected_s_end": int(best["s_end"]),
        "selected_total_steps": int(best["total_steps"]),
        "selected_score": int(best.get(S22A_V2_OFFICIAL_ROOT_GATE_METRIC, 0)),
        "selection_mode": selection_mode,
        "n_candidates": n_candidates,
        "validated_multi_branch_selection": n_candidates > 1,
        "all_branches": [
            {
                "s_end": int(r["s_end"]),
                "total_steps": int(r["total_steps"]),
                S22A_V2_OFFICIAL_ROOT_GATE_METRIC: int(r.get(S22A_V2_OFFICIAL_ROOT_GATE_METRIC, 0)),
            }
            for r in branch_evals
        ],
    }


def create_s22a_v2_optimizer(
    model: nn.Module,
    cfg: S22AV2TrainConfig,
    *,
    device_type: str = "cpu",
) -> torch.optim.AdamW:
    params = [p for _, p in collect_s22a_v2_lora_params(model)]
    if not params:
        raise RuntimeError("No Stage 22A V2 LoRA parameters found for optimizer")
    for p in params:
        if p.dtype != torch.float32:
            raise RuntimeError(f"Expected FP32 LoRA parameter, got {p.dtype}")
    use_fused = bool(cfg.fused_adamw) if cfg.fused_adamw is not None else (device_type == "cuda")
    return torch.optim.AdamW(
        params,
        lr=cfg.lr_peak,
        betas=cfg.betas,
        eps=cfg.eps,
        weight_decay=cfg.weight_decay,
        fused=use_fused,
    )


# ---------------------------------------------------------------------------
# 3. Per-Task L2 Cap (`tau_flow=0.50`) + Global Clip (`1.0`) via `_foreach_norm`
# ---------------------------------------------------------------------------

def _foreach_l2_norm(tensors: Sequence[torch.Tensor]) -> float:
    active = [t.detach() for t in tensors if t is not None]
    if not active:
        return 0.0
    if hasattr(torch, "_foreach_norm"):
        norms = torch._foreach_norm(active, 2)
        sq = sum(float(n.float().item()) ** 2 for n in norms)
    else:
        sq = sum(float(t.float().pow(2).sum().item()) for t in active)
    return math.sqrt(sq) if math.isfinite(sq) else float("nan")


def cap_and_sum_flow_grads(
    flow_grads: dict[str, list[torch.Tensor | None]],
    *,
    num_params: int,
    tau_flow: float = S22A_V2_TAU_FLOW,
    global_max_norm: float = S22A_V2_MAX_GRAD_NORM,
) -> tuple[list[torch.Tensor | None], dict[str, Any]]:
    """Apply downward-only per-task L2 cap `tau_flow` BEFORE summing flows, then global clip `1.0`.

    Because `sqrt(4 * 0.50^2) == 1.000`, 4 orthogonal flows capped at `0.50` never trigger
    clip-hijacking even when one flow spikes to `26.15` (protecting `B2-comp` post_C!).
    """
    tau = float(tau_flow)
    gmax = float(global_max_norm)
    if tau <= 0.0 or gmax <= 0.0:
        raise ValueError(f"tau_flow ({tau}) and global_max_norm ({gmax}) must be > 0")

    accum: list[torch.Tensor | None] = [None] * int(num_params)
    pre_cap_norm: dict[str, float] = {}
    post_cap_norm: dict[str, float] = {}
    cap_factor: dict[str, float] = {}
    capped_flag: dict[str, bool] = {}

    for flow_name in sorted(flow_grads.keys()):
        g_list = flow_grads[flow_name]
        if len(g_list) != int(num_params):
            raise ValueError(f"Flow {flow_name!r} grad len {len(g_list)} != num_params {num_params}")
        non_none = [g for g in g_list if g is not None]
        raw_norm = _foreach_l2_norm(non_none)
        if not math.isfinite(raw_norm):
            pre_cap_norm[flow_name] = float("nan")
            post_cap_norm[flow_name] = float("nan")
            cap_factor[flow_name] = 0.0
            capped_flag[flow_name] = False
            continue
        # STRICTLY downward-only: min(1.0, tau / (||g_f||_2 + 1e-12)) — NEVER boost upward!
        scale = min(1.0, tau / (raw_norm + 1e-12))
        pre_cap_norm[flow_name] = raw_norm
        post_cap_norm[flow_name] = raw_norm * scale
        cap_factor[flow_name] = scale
        capped_flag[flow_name] = (scale < 1.0 - 1e-12)
        for i, g in enumerate(g_list):
            if g is None:
                continue
            term = g.detach().float() * scale
            if accum[i] is None:
                accum[i] = term
            else:
                accum[i].add_(term)

    pre_global_norm = _foreach_l2_norm([t for t in accum if t is not None])
    if math.isfinite(pre_global_norm) and pre_global_norm > gmax:
        g_scale = gmax / (pre_global_norm + 1e-12)
        active = [t for t in accum if t is not None]
        if hasattr(torch, "_foreach_mul_"):
            torch._foreach_mul_(active, g_scale)
        else:
            for t in active:
                t.mul_(g_scale)
        post_global_norm = _foreach_l2_norm(active)
        global_clipped = True
    else:
        g_scale = 1.0
        post_global_norm = pre_global_norm
        global_clipped = False

    # Effective per-flow post-global norm & energy share
    effective_post = {k: v * g_scale for k, v in post_cap_norm.items()}
    total_e = sum(v * v for v in effective_post.values() if math.isfinite(v))
    energy_share = {
        k: ((v * v) / total_e if total_e > 0.0 and math.isfinite(v) else 0.0)
        for k, v in effective_post.items()
    }
    return accum, {
        "grad_norm_by_task_precap": pre_cap_norm,
        "grad_norm_by_task_postcap": effective_post,
        "grad_cap_factors": cap_factor,
        "grad_capped_flags": capped_flag,
        "energy_share_by_task": energy_share,
        "grad_norm_preclip": pre_global_norm,
        "grad_norm_postclip": post_global_norm,
        "global_clip_scale": g_scale,
        "global_clipped": global_clipped,
    }


# ---------------------------------------------------------------------------
# 4. Right-Padded `B=4` Micro-Batched TF Forward, Loss & `cos(g_a, g_b)`
# ---------------------------------------------------------------------------

def _resolve_codec_and_suffix_v2(
    codec_name: str = "base352",
    suffix_version: str | None = None,
) -> tuple[str, str]:
    """Canonicalize `(codec_name, suffix_version)` (`SUFFIX-V1` for `base352`, `CANON-v1` for V2 compact codecs)."""
    from research.stage22_codecs_v2.codecs_signed_s22r2 import (
        default_suffix_for_codec,
        resolve_canonical_codec_name,
        resolve_canonical_suffix_id,
    )

    cname = resolve_canonical_codec_name(codec_name or "base352", domain="runtime")
    if suffix_version is None or not str(suffix_version).strip():
        suf = default_suffix_for_codec(cname, domain="runtime")
    else:
        suf = resolve_canonical_suffix_id(suffix_version, domain="runtime")
    return cname, suf


def _with_suffix_version(query: S20QuerySpec, suffix_version: str) -> S20QuerySpec:
    """Return `query` rendered with canonical `suffix_version` (`V1` immutable or `CANON-v1` zero-splice)."""
    from research.stage22_codecs_v2 import S22V2_SUFFIX_CANON_SPEC_ID, S22V2_SUFFIX_V1_SPEC_ID
    from research.stage22_codecs_v2.codecs_signed_s22r2 import (
        format_s22a_user_suffix_canon_v1,
        resolve_canonical_suffix_id,
    )

    eff_suf = resolve_canonical_suffix_id(suffix_version, domain="runtime")
    if eff_suf == S22V2_SUFFIX_V1_SPEC_ID:
        return query
    assert eff_suf == S22V2_SUFFIX_CANON_SPEC_ID
    is_sealed = query.user_suffix.startswith("\n</iq_signal>\nRegistry:")
    canon_suf = format_s22a_user_suffix_canon_v1(
        is_sealed=is_sealed,
        alias_to_slot=dict(query.alias_to_slot),
        expr=query.expr,
        opts_line=query.opts_line,
        spec_id=S22V2_SUFFIX_CANON_SPEC_ID,
    )
    if canon_suf == query.user_suffix:
        return query
    return replace(query, user_suffix=canon_suf)


def _render_signal_table_for_codec_v2(
    state: QuantizedOperatorState,
    codec_name: str = "base352",
) -> str:
    """Render canonical state using validated signed-decimal codec (`base352` default)."""
    cname, _ = _resolve_codec_and_suffix_v2(codec_name)
    if cname == "base352":
        return render_s20_struct_table(state)
    from research.stage22_codecs_v2.codecs_signed_s22r2 import get_signed_codec

    spec = get_signed_codec(cname, target="1B-T", allow_disqualified_negctrl=False)
    return spec.encode_state(state)


class _S22AV2CodecParentLRU:
    """Codec-aware bounded parent LRU verifying bit-exact immutability on eviction & clear."""

    def __init__(
        self,
        max_entries: int = 8,
        *,
        codec_name: str = "base352",
        use_prefix_cache: bool = True,
    ) -> None:
        self._codec_name, _ = _resolve_codec_and_suffix_v2(codec_name)
        self._use_prefix_cache = bool(use_prefix_cache)
        self._max = max(1, int(max_entries))
        self._cache: OrderedDict[tuple[str, str, str], PrefilledParentRecord] = OrderedDict()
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
        key = (state.state_sha256, str(gate_mode), self._codec_name)
        if self._use_prefix_cache and key in self._cache:
            self._cache.move_to_end(key)
            self.hits += 1
            return self._cache[key]
        verify_lossless_24_to_307(state)
        placeholder_suf = "\n</iq_signal>\nBindings: Cedar = S0\nTask: JUMP\nA=CLEAN\nReply:"
        tbl = _render_signal_table_for_codec_v2(state, self._codec_name)
        p_ids, sig_ids, _ = render_s20_chat_segments(
            bundle.tokenizer, user_suffix=placeholder_suf, signal_text=tbl
        )
        parent = prefill_parent_page_s20(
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
        self.prefills += 1
        if self._use_prefix_cache:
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


def build_s22a_v2_tf_view(
    tokenizer: Any,
    *,
    page: np.ndarray,
    query: S20QuerySpec,
    flow_name: str,
    eos_id: int,
    stage_name: StageV2Name,
    w10_weights: tuple[float, ...],
    mode: S20Mode = "full",
    state_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str]] | None = None,
    codec_name: str = "base352",
    suffix_version: str | None = None,
) -> S22ATFViewSpec:
    from research.stage22_codecs_v2 import S22V2_SUFFIX_V1_SPEC_ID

    cname, eff_suf = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    eff_query = _with_suffix_version(query, eff_suf)
    if cname == "base352" and eff_suf == S22V2_SUFFIX_V1_SPEC_ID:
        base_v = build_s22a_tf_view(
            tokenizer, page=page, query=eff_query, flow_name=flow_name,
            eos_id=eos_id, mode=mode, state_cache=state_cache,
        )
    else:
        ckey = (id(page), f"{mode}:{cname}")
        cached = state_cache.get(ckey) if state_cache is not None else None
        if cached is not None:
            st, tbl = cached
        else:
            st_raw = extract_s20_operator_state(page, mode=mode)
            verify_lossless_24_to_307(st_raw)
            st, _, _ = canonicalize_state_and_aliases(st_raw)
            tbl = _render_signal_table_for_codec_v2(st, cname)
            if state_cache is not None:
                state_cache[ckey] = (st, tbl)
        p_ids, sig_ids, s_ids = render_s20_chat_segments(
            tokenizer, user_suffix=eff_query.user_suffix, signal_text=tbl
        )
        assert sig_ids is not None
        target_ids, base_w = encode_s22a_gold_target(tokenizer, eff_query, eos_id=eos_id)
        base_v = S22ATFViewSpec(
            p_ids=tuple(p_ids),
            sig_ids=tuple(sig_ids),
            s_ids=tuple(s_ids),
            target_ids=target_ids,
            gold_prefix_ids=target_ids[:-1],
            weights=base_w,
            task_type=eff_query.task_type,
            flow_name=str(flow_name),
            query_id=eff_query.query_id,
            state_sha256=st.state_sha256,
        )
    eff_w = tuple(float(x) for x in w10_weights) if eff_query.task_type == "SUM" else get_w2_for_stage(stage_name)
    return S22ATFViewSpec(
        p_ids=base_v.p_ids,
        sig_ids=base_v.sig_ids,
        s_ids=base_v.s_ids,
        target_ids=base_v.target_ids,
        gold_prefix_ids=base_v.gold_prefix_ids,
        weights=eff_w,
        task_type=base_v.task_type,
        flow_name=base_v.flow_name,
        query_id=base_v.query_id,
        state_sha256=base_v.state_sha256,
    )


def _cuda_grad_checkpointing_ctx(model: nn.Module, *, enable: bool):
    """Enable non-reentrant activation checkpointing + `train()` on CUDA, restoring state cleanly."""
    import contextlib

    @contextlib.contextmanager
    def _cm():
        if not enable or not (hasattr(model, "gradient_checkpointing_enable") or hasattr(model, "activation_checkpointing_enable")):
            yield False
            return
        was_training = bool(model.training)
        was_gc = (
            bool(getattr(model, "is_activation_checkpointing", False))
            if hasattr(model, "is_activation_checkpointing")
            else bool(getattr(model, "is_gradient_checkpointing", False))
        )
        try:
            if not was_gc:
                if hasattr(model, "activation_checkpointing_enable"):
                    model.activation_checkpointing_enable(activation_checkpointing_kwargs={"use_reentrant": False})
                else:
                    model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
            model.train(True)
            yield True
        finally:
            model.train(was_training)
            if not was_gc:
                if hasattr(model, "activation_checkpointing_disable"):
                    model.activation_checkpointing_disable()
                elif hasattr(model, "gradient_checkpointing_disable"):
                    model.gradient_checkpointing_disable()

    return _cm()


def forward_s22a_v2_tf_logits_batched(
    bundle: S20HostBundle,
    views: Sequence[S22ATFViewSpec],
    *,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    micro_batch_size: int = 4,
) -> list[torch.Tensor]:
    """Right-padded pure-causal TF forward (`B <= micro_batch_size`, NEVER left-pad!).

    Uses `logits_to_keep` when supported so `lm_head` never materializes full-sequence
    `[B, L, V]` logits, and gathers exact `[seq_len_i - K_i : seq_len_i]` answer logits in FP32.
    """
    if not views:
        return []
    dev = bundle.device
    dt = bundle.dtype
    mb = max(1, int(micro_batch_size))
    pad_id = int(getattr(bundle.tokenizer, "pad_token_id", 0) or 0)
    embed_layer = bundle.model.get_input_embeddings()
    accepts_ltk = _forward_accepts_logits_to_keep_kw(bundle.model)
    outputs: list[torch.Tensor] = []

    for start in range(0, len(views), mb):
        chunk = views[start : start + mb]
        bsz = len(chunk)
        seqs = [list(v.p_ids) + list(v.sig_ids) + list(v.s_ids) + list(v.gold_prefix_ids) for v in chunk]
        lens = [len(s) for s in seqs]
        max_len = max(lens)
        min_start = min(l_i - len(v.target_ids) for v, l_i in zip(chunk, lens))
        keep_b = max(1, max_len - min_start)
        eff_min_start = min_start if accepts_ltk else 0
        ltk_kw = {"logits_to_keep": keep_b} if accepts_ltk else {}

        ids_mat = torch.full((bsz, max_len), pad_id, dtype=torch.long, device=dev)
        attn = torch.zeros((bsz, max_len), dtype=torch.long, device=dev)
        pos = torch.arange(max_len, dtype=torch.long, device=dev).unsqueeze(0).expand(bsz, max_len).contiguous()
        sig_mask = torch.zeros((bsz, max_len), dtype=torch.bool, device=dev)

        for i, (v, seq_i, l_i) in enumerate(zip(chunk, seqs, lens)):
            # Strictly RIGHT-padded: valid tokens occupy [0 : l_i], padding occupies [l_i : max_len]
            ids_mat[i, :l_i] = torch.tensor(seq_i, dtype=torch.long, device=dev)
            attn[i, :l_i] = 1
            sig_start = len(v.p_ids)
            sig_end = sig_start + len(v.sig_ids)
            sig_mask[i, sig_start:sig_end] = True

        with torch.no_grad():
            seq_emb = embed_layer(ids_mat).to(dtype=dt)

        g_state, _ = build_causal_gate_mask(
            gate_mode, batch_size=bsz, seq_len=max_len, signal_token_mask=sig_mask, device=dev
        )
        with modality_gate_context(g_state):
            out = bundle.model(
                inputs_embeds=seq_emb,
                attention_mask=attn,
                position_ids=pos,
                use_cache=False,
                return_dict=True,
                **ltk_kw,
            )
        logits_all = out.logits
        for i, (v, l_i) in enumerate(zip(chunk, lens)):
            k_len = len(v.target_ids)
            rel_s = (l_i - k_len) - eff_min_start
            rel_e = l_i - eff_min_start
            outputs.append(logits_all[i, rel_s:rel_e, :].to(dtype=torch.float32))
    return outputs


def _per_pos_ce_and_fields(
    logits_kv: torch.Tensor,
    view: S22ATFViewSpec,
    *,
    override_weights: tuple[float, ...] | None = None,
) -> tuple[torch.Tensor, torch.Tensor, dict[str, float]]:
    dev = logits_kv.device
    tgt = torch.tensor(list(view.target_ids), dtype=torch.long, device=dev)
    w_use = override_weights if override_weights is not None else view.weights
    w = torch.tensor(list(w_use), dtype=torch.float32, device=dev)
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
        fields = {"single_ans": vals[0], "single_eos": vals[1] if len(vals) > 1 else 0.0}
    return weighted_ce, per_pos, fields


def compute_cos_ga_gb_from_sum_positions(
    per_pos_list: Sequence[tuple[torch.Tensor, S22ATFViewSpec]],
    lora_params: Sequence[nn.Parameter],
) -> dict[str, float]:
    """Compute `||g_a||, ||g_b||, cos(g_a, g_b)` with ZERO extra forward passes via `autograd.grad`."""
    if not per_pos_list or not lora_params:
        return {"norm_g_a": 0.0, "norm_g_b": 0.0, "cos_ga_gb": 0.0}
    n = float(len(per_pos_list))
    loss_a = sum(pp[0] for pp, _ in per_pos_list) / n
    loss_b = sum(pp[2] for pp, _ in per_pos_list) / n
    ga_list = torch.autograd.grad(loss_a, lora_params, retain_graph=True, allow_unused=True)
    gb_list = torch.autograd.grad(loss_b, lora_params, retain_graph=True, allow_unused=True)
    dot = 0.0
    sq_a = 0.0
    sq_b = 0.0
    for ga, gb in zip(ga_list, gb_list):
        if ga is not None:
            gaf = ga.detach().float()
            sq_a += float(gaf.pow(2).sum().item())
        if gb is not None:
            gbf = gb.detach().float()
            sq_b += float(gbf.pow(2).sum().item())
        if ga is not None and gb is not None:
            dot += float((ga.detach().float() * gb.detach().float()).sum().item())
    na = math.sqrt(sq_a)
    nb = math.sqrt(sq_b)
    cos_val = (dot / (na * nb)) if (na > 1e-12 and nb > 1e-12) else 0.0
    cos_val = max(-1.0, min(1.0, cos_val)) if math.isfinite(cos_val) else 0.0
    return {"norm_g_a": na, "norm_g_b": nb, "cos_ga_gb": cos_val}


def _count_nonfinite_tensors(tensors: Sequence[torch.Tensor | None]) -> int:
    cnt = 0
    for t in tensors:
        if t is not None:
            cnt += int((~torch.isfinite(t)).sum().item())
    return cnt


def run_s22a_v2_tf_train_step(
    bundle: S20HostBundle,
    pair_batch: Sequence[S22APairRoot],
    *,
    optimizer: torch.optim.Optimizer,
    cfg: S22AV2TrainConfig,
    weighter: DynamicEMAFieldWeighter,
    wsd: WSDController,
    step_1based: int,
    eos_id: int,
    view_cache: dict[str, tuple[S22ATFViewSpec, S22ATFViewSpec]] | None = None,
    fail_on_nonfinite: bool = True,
    codec_name: str = "base352",
    suffix_version: str | None = None,
) -> dict[str, Any]:
    """Execute ONE Stack v2 Pure-TF optimizer step with per-task L2 cap, dynamic EMA W_10^addr,
    WSD-512/PlatCos, `B=4` right-padded micro-batching, `per_view_ce`, and `cos(g_a, g_b)` telemetry.
    """
    if not pair_batch:
        raise ValueError("pair_batch must be non-empty")
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(
        codec_name, suffix_version if suffix_version is not None else cfg.suffix_version
    )
    lr = wsd.lr_at(step_1based, weighter=weighter)
    for pg in optimizer.param_groups:
        pg["lr"] = lr

    named_lora = collect_s22a_v2_lora_params(bundle.model)
    lora_params = [p for _, p in named_lora]
    param_layers = [_extract_lora_layer_idx(n, idx // 8) for idx, (n, _) in enumerate(named_lora)]

    w10_now = weighter.current_w10()
    ema_phase = weighter.last_phase
    rebounded_fields = list(weighter.last_rebounded)

    grouped: dict[str, list[S22APairRoot]] = defaultdict(list)
    for pr in pair_batch:
        grouped[pr.flow_name].append(pr)

    n_views = 2 * len(pair_batch)
    st_local_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str]] = {}
    flow_grads: dict[str, list[torch.Tensor | None]] = {}
    nonfinite_grad_count = 0
    loss_sum = 0.0
    sum_field_accum: dict[str, list[float]] = defaultdict(list)
    single_field_accum: dict[str, list[float]] = defaultdict(list)
    per_view_ce_accum: dict[str, list[float]] = defaultdict(list)
    cos_ab_rec: dict[str, float] | None = None
    want_cos_ab = (step_1based == 1) or (cfg.cos_ab_every > 0 and step_1based % cfg.cos_ab_every == 0)

    for flow_name in sorted(grouped.keys()):
        for p in lora_params:
            p.grad = None

        views_in_flow: list[tuple[S22ATFViewSpec, str]] = []
        for pr in grouped[flow_name]:
            if view_cache is not None and pr.root_id in view_cache:
                va, vb = view_cache[pr.root_id]
            else:
                va = build_s22a_v2_tf_view(
                    bundle.tokenizer, page=pr.page_a, query=pr.query_a, flow_name=pr.flow_name,
                    eos_id=eos_id, stage_name=cfg.stage_name, w10_weights=w10_now, mode="full",
                    state_cache=st_local_cache, codec_name=eff_codec, suffix_version=eff_suffix,
                )
                vb = build_s22a_v2_tf_view(
                    bundle.tokenizer, page=pr.page_b, query=pr.query_b, flow_name=pr.flow_name,
                    eos_id=eos_id, stage_name=cfg.stage_name, w10_weights=w10_now, mode="full",
                    state_cache=st_local_cache, codec_name=eff_codec, suffix_version=eff_suffix,
                )
                if view_cache is not None:
                    view_cache[pr.root_id] = (va, vb)
            vop_a = str(pr.meta.get("view_op_a", "CLEAN"))
            vop_b = str(pr.meta.get("view_op_b", pr.meta.get("op", "FLIP")))
            views_in_flow.append((va, vop_a))
            views_in_flow.append((vb, vop_b))

        dev = bundle.device
        dt = bundle.dtype
        mb = max(1, int(cfg.micro_batch_size))
        pad_id = int(getattr(bundle.tokenizer, "pad_token_id", 0) or 0)
        embed_layer = bundle.model.get_input_embeddings()
        accepts_ltk = _forward_accepts_logits_to_keep_kw(bundle.model)

        sum_ga_acc: list[torch.Tensor | None] = [None] * len(lora_params)
        sum_gb_acc: list[torch.Tensor | None] = [None] * len(lora_params)
        sum_cos_count = 0

        # Execute each micro-batch forward + backward INSIDE modality_gate_context with
        # non-reentrant CUDA activation checkpointing & logits_to_keep (bit-exact, ~11 GiB peak).
        with _cuda_grad_checkpointing_ctx(bundle.model, enable=(dev.type == "cuda")):
            for start in range(0, len(views_in_flow), mb):
                chunk_pairs = views_in_flow[start : start + mb]
                chunk = [v for v, _ in chunk_pairs]
                bsz = len(chunk)
                seqs = [list(v.p_ids) + list(v.sig_ids) + list(v.s_ids) + list(v.gold_prefix_ids) for v in chunk]
                lens = [len(s) for s in seqs]
                max_len = max(lens)
                min_start = min(l_i - len(v.target_ids) for v, l_i in zip(chunk, lens))
                keep_b = max(1, max_len - min_start)
                eff_min_start = min_start if accepts_ltk else 0
                ltk_kw = {"logits_to_keep": keep_b} if accepts_ltk else {}

                ids_mat = torch.full((bsz, max_len), pad_id, dtype=torch.long, device=dev)
                attn = torch.zeros((bsz, max_len), dtype=torch.long, device=dev)
                pos = torch.arange(max_len, dtype=torch.long, device=dev).unsqueeze(0).expand(bsz, max_len).contiguous()
                sig_mask = torch.zeros((bsz, max_len), dtype=torch.bool, device=dev)
                for i, (v, seq_i, l_i) in enumerate(zip(chunk, seqs, lens)):
                    ids_mat[i, :l_i] = torch.tensor(seq_i, dtype=torch.long, device=dev)
                    attn[i, :l_i] = 1
                    sig_start = len(v.p_ids)
                    sig_mask[i, sig_start : sig_start + len(v.sig_ids)] = True

                with torch.no_grad():
                    seq_emb = embed_layer(ids_mat).to(dtype=dt)

                g_state, _ = build_causal_gate_mask(
                    "prefix_latched", batch_size=bsz, seq_len=max_len, signal_token_mask=sig_mask, device=dev
                )
                with modality_gate_context(g_state):
                    out = bundle.model(
                        inputs_embeds=seq_emb,
                        attention_mask=attn,
                        position_ids=pos,
                        use_cache=False,
                        return_dict=True,
                        **ltk_kw,
                    )
                    logits_all = out.logits
                    chunk_obj_terms: list[torch.Tensor] = []
                    chunk_sum_pp: list[torch.Tensor] = []
                    for i, ((v, vop), l_i) in enumerate(zip(chunk_pairs, lens)):
                        k_len = len(v.target_ids)
                        rel_s = (l_i - k_len) - eff_min_start
                        rel_e = l_i - eff_min_start
                        logits_kv = logits_all[i, rel_s:rel_e, :].to(dtype=torch.float32)
                        eff_w = w10_now if v.task_type == "SUM" else get_w2_for_stage(cfg.stage_name)
                        ce_v, pp_v, fdict = _per_pos_ce_and_fields(logits_kv, v, override_weights=eff_w)
                        ce_val = float(ce_v.detach().item())
                        loss_sum += ce_val / float(n_views)
                        if v.task_type == "SUM":
                            for fk, fv in fdict.items():
                                sum_field_accum[fk].append(fv)
                            if vop in S22A_V2_EVAL_VIEWS:
                                per_view_ce_accum[vop].append(ce_val)
                            if want_cos_ab:
                                chunk_sum_pp.append(pp_v)
                        else:
                            for fk, fv in fdict.items():
                                single_field_accum[fk].append(fv)
                        chunk_obj_terms.append(ce_v / float(n_views))

                    if want_cos_ab and chunk_sum_pp and lora_params:
                        sum_cos_count += len(chunk_sum_pp)
                        loss_a_c = sum(pp[0] for pp in chunk_sum_pp)
                        loss_b_c = sum(pp[2] for pp in chunk_sum_pp)
                        ga_c = torch.autograd.grad(loss_a_c, lora_params, retain_graph=True, allow_unused=True)
                        gb_c = torch.autograd.grad(loss_b_c, lora_params, retain_graph=True, allow_unused=True)
                        for idx_p, (ga_t, gb_t) in enumerate(zip(ga_c, gb_c)):
                            if ga_t is not None:
                                g_cpu = ga_t.detach().to(device="cpu", dtype=torch.float32)
                                sum_ga_acc[idx_p] = g_cpu if sum_ga_acc[idx_p] is None else (sum_ga_acc[idx_p] + g_cpu)
                            if gb_t is not None:
                                g_cpu = gb_t.detach().to(device="cpu", dtype=torch.float32)
                                sum_gb_acc[idx_p] = g_cpu if sum_gb_acc[idx_p] is None else (sum_gb_acc[idx_p] + g_cpu)

                    chunk_obj = torch.stack(chunk_obj_terms).sum()
                    if not chunk_obj.requires_grad:
                        raise RuntimeError(f"Stack v2 autograd disconnect on flow={flow_name}")
                    chunk_obj.backward()
                del out, logits_all, chunk_obj, chunk_obj_terms, seq_emb, ids_mat, attn, pos, sig_mask

        if want_cos_ab and sum_cos_count > 0:
            inv_n = 1.0 / float(sum_cos_count)
            dot = 0.0
            sq_a = 0.0
            sq_b = 0.0
            for ga_t, gb_t in zip(sum_ga_acc, sum_gb_acc):
                if ga_t is not None:
                    gaf = ga_t * inv_n
                    sq_a += float(gaf.pow(2).sum().item())
                if gb_t is not None:
                    gbf = gb_t * inv_n
                    sq_b += float(gbf.pow(2).sum().item())
                if ga_t is not None and gb_t is not None:
                    dot += float(((ga_t * inv_n) * (gb_t * inv_n)).sum().item())
            na = math.sqrt(sq_a)
            nb = math.sqrt(sq_b)
            cos_val = (dot / (na * nb)) if (na > 1e-12 and nb > 1e-12) else 0.0
            cos_val = max(-1.0, min(1.0, cos_val)) if math.isfinite(cos_val) else 0.0
            cos_ab_rec = {"norm_g_a": na, "norm_g_b": nb, "cos_ga_gb": cos_val}

        g_snapshot = [p.grad.detach().clone() if p.grad is not None else None for p in lora_params]
        nonfinite_grad_count += _count_nonfinite_tensors(g_snapshot)
        flow_grads[flow_name] = g_snapshot

    if nonfinite_grad_count > 0:
        if fail_on_nonfinite:
            raise RuntimeError(f"Non-finite gradient at step {step_1based}: count={nonfinite_grad_count}")
        optimizer.zero_grad(set_to_none=True)
        return {
            "step": int(step_1based), "lr": float(lr),
            "loss": float(loss_sum) if math.isfinite(loss_sum) else -1.0,
            "grad_norm_preclip": -1.0, "grad_norm_postclip": -1.0,
            "nonfinite_grad_count": int(nonfinite_grad_count),
            "step_skipped_nonfinite": True,
        }

    accum_grads, cap_stats = cap_and_sum_flow_grads(
        flow_grads, num_params=len(lora_params), tau_flow=cfg.tau_flow, global_max_norm=cfg.max_grad_norm
    )
    for p, acc in zip(lora_params, accum_grads):
        p.grad = acc

    # Per-layer norms every `layer_grad_every` steps (always step 1)
    grad_norm_by_layer: dict[str, float] = {}
    if step_1based == 1 or (cfg.layer_grad_every > 0 and step_1based % cfg.layer_grad_every == 0):
        layer_sq: dict[str, float] = defaultdict(float)
        for lay_k, p in zip(param_layers, lora_params):
            if p.grad is not None:
                layer_sq[lay_k] += float(p.grad.detach().float().pow(2).sum().item())
        grad_norm_by_layer = {k: math.sqrt(layer_sq[k]) for k in sorted(layer_sq.keys(), key=lambda x: int(x))}

    prev_weights = [p.detach().clone() for p in lora_params]
    optimizer.step()
    optimizer.zero_grad(set_to_none=True)
    upd_sq = sum(float((p.detach() - prev).float().pow(2).sum().item()) for p, prev in zip(lora_params, prev_weights))
    optimizer_update_norm = math.sqrt(upd_sq)

    loss_by_field: dict[str, float | None] = {
        k: (sum(sum_field_accum[k]) / float(len(sum_field_accum[k])) if sum_field_accum[k] else None)
        for k in SUM_FIELD_KEYS
    }
    if sum_field_accum:
        weighter.update({k: float(v) for k, v in loss_by_field.items() if v is not None}, step_1based=step_1based)
    if single_field_accum:
        loss_by_field["single_ans"] = sum(single_field_accum["single_ans"]) / float(len(single_field_accum["single_ans"]))
        loss_by_field["single_eos"] = sum(single_field_accum["single_eos"]) / float(len(single_field_accum["single_eos"]))

    per_view_ce = {
        vop: (sum(per_view_ce_accum[vop]) / float(len(per_view_ce_accum[vop])) if per_view_ce_accum[vop] else None)
        for vop in S22A_V2_EVAL_VIEWS
    }
    return {
        "step": int(step_1based),
        "lr": float(lr),
        "loss": float(loss_sum),
        "ema_phase": ema_phase,
        "rebounded_fields": rebounded_fields,
        "w10_weights": [round(x, 6) for x in w10_now],
        "platcos_triggered": bool(wsd.platcos_triggered),
        "platcos_trigger_step": wsd.platcos_trigger_step,
        "grad_norm_by_task": cap_stats["grad_norm_by_task_precap"],
        "grad_norm_by_task_postcap": cap_stats["grad_norm_by_task_postcap"],
        "grad_cap_factors": cap_stats["grad_cap_factors"],
        "energy_share_by_task": cap_stats["energy_share_by_task"],
        "grad_norm_preclip": float(cap_stats["grad_norm_preclip"]),
        "grad_norm_postclip": float(cap_stats["grad_norm_postclip"]),
        "global_clipped": bool(cap_stats["global_clipped"]),
        "grad_norm_by_layer": grad_norm_by_layer,
        "optimizer_update_norm": float(optimizer_update_norm),
        "loss_by_output_field": loss_by_field,
        "per_view_ce": per_view_ce,
        "cos_ga_gb": cos_ab_rec,
        "nonfinite_grad_count": int(nonfinite_grad_count),
    }


# ---------------------------------------------------------------------------
# 5. 5-Replay Diagnostic Clamp (`all_free`, `clamp_A`, `free_A_clamp_B`, `clamp_AB`, `legal_wrong_A`)
# ---------------------------------------------------------------------------

def _recompute_legal_wrong_a_truth_cf(
    query: S20QuerySpec,
    *,
    a_cf: int,
    b_gold: int,
) -> S20QuerySpec:
    """Recompute exact consistent `truth_cf = a_cf|b_gold|s_cf|r_cf|L_cf` (NEVER reuse old suffix!)."""
    delta = int(query.expr_spec["delta"])
    s_cf = (int(a_cf) + int(b_gold)) % 4
    r_cf = (s_cf + delta) % 4
    v2l = {val: ltr for ltr, val in query.option_map}
    l_cf = v2l[str(r_cf)]
    return S20QuerySpec(
        query_id=f"{query.query_id}_cf_a{int(a_cf)}",
        page_tag=query.page_tag,
        task_type="SUM",
        user_suffix=query.user_suffix,
        expr=query.expr,
        opts_line=query.opts_line,
        alias_to_slot=dict(query.alias_to_slot),
        option_map=query.option_map,
        valid_first_tokens=query.valid_first_tokens,
        truth_output=f"{int(a_cf)}|{int(b_gold)}|{s_cf}|{r_cf}|{l_cf}",
        truth_fields={"a": int(a_cf), "b": int(b_gold), "s": s_cf, "r": r_cf, "L": l_cf},
        expr_spec=dict(query.expr_spec),
        meta={**query.meta, "recomputed_truth_cf": True, "a_cf": int(a_cf)},
    )


def _nll_legal_decomp(logits_1d_fp64: torch.Tensor, *, gold_id: int, legal_ids: Sequence[int]) -> dict[str, Any]:
    log_probs = F.log_softmax(logits_1d_fp64.double(), dim=-1)
    nll_total = float(-log_probs[int(gold_id)].item())
    leg_t = torch.tensor(list(legal_ids), dtype=torch.long, device=logits_1d_fp64.device)
    lse_legal = float(torch.logsumexp(logits_1d_fp64.double()[leg_t], dim=0).item())
    lse_all = float(torch.logsumexp(logits_1d_fp64.double(), dim=0).item())
    nll_illegal_mass = max(0.0, lse_all - lse_legal)
    nll_within_legal = lse_legal - float(logits_1d_fp64.double()[int(gold_id)].item())
    assert abs(nll_total - (nll_illegal_mass + nll_within_legal)) < 1e-4
    return {
        "nll_total": nll_total,
        "nll_illegal_mass": nll_illegal_mass,
        "nll_within_legal": nll_within_legal,
    }


@torch.no_grad()
def fork_and_generate_sum_clamped_v2(
    model: nn.Module,
    tokenizer: Any,
    parent: PrefilledParentRecord,
    *,
    query: S20QuerySpec,
    suffix_ids: Sequence[int],
    forced_tokens: dict[int, int],
    device: torch.device,
    dtype: torch.dtype,
    eval_query: S20QuerySpec | None = None,
) -> dict[str, Any]:
    """Pure-causal KV-fork SUM decode clamping chosen positions (`forced_tokens`) with raw-ID validation."""
    text_cfg = _get_text_config(model)
    full_attn_layers = _resolve_full_attn_layers(model)
    child_cache = clone_s20_session_cache(parent.cache, text_config=text_cfg, full_attn_layers=full_attn_layers)

    embed_layer = model.get_input_embeddings()
    s_emb = embed_layer(torch.tensor([list(suffix_ids)], dtype=torch.long, device=device)).to(dtype=dtype)
    suf_len = int(s_emb.shape[1])
    total_len = parent.parent_seq_len + suf_len
    use_cache_kw = _forward_accepts_cache_kw(model)
    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(model) else {}

    if parent.gate_mode == "frozen":
        gate_state = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
        step_gate = gate_state
    else:
        prev_l = torch.tensor([parent.gate_latched], dtype=torch.bool, device=device)
        gate_state, new_l = build_causal_gate_mask(
            parent.gate_mode, batch_size=1, seq_len=suf_len,
            signal_token_mask=torch.zeros((1, suf_len), dtype=torch.bool, device=device),
            prev_latched=prev_l, device=device,
        )
        step_gate, _ = build_causal_gate_mask(
            parent.gate_mode, batch_size=1, seq_len=1,
            signal_token_mask=torch.zeros((1, 1), dtype=torch.bool, device=device),
            prev_latched=new_l, device=device,
        )

    cache_kw = {"cache": child_cache} if use_cache_kw else {"past_key_values": child_cache}
    with modality_gate_context(gate_state):
        out = model(
            inputs_embeds=s_emb,
            attention_mask=torch.ones((1, total_len), dtype=torch.long, device=device),
            position_ids=torch.arange(parent.parent_seq_len, total_len, dtype=torch.long, device=device).unsqueeze(0),
            **cache_kw, use_cache=True, return_dict=True, **ltk_kw,
        )
    past = _extract_cache(out)
    cur_len = total_len
    eos_ids = resolve_eos_token_ids(model, tokenizer)
    primary_eos_id = resolve_primary_eos_id(model, tokenizer)
    think_open_id, think_close_id = resolve_think_token_ids(tokenizer)
    special_ids = resolve_special_token_ids(tokenizer)

    cur_logits = out.logits[0, -1, :].to(torch.float32)
    gen_ids: list[int] = []
    for pos_i in range(10):
        pred_id = int(torch.argmax(cur_logits).item())
        tok_id = int(forced_tokens[pos_i]) if pos_i in forced_tokens else pred_id
        gen_ids.append(tok_id)
        if tok_id in eos_ids and pos_i not in forced_tokens:
            break
        if pos_i == 9:
            break
        sc_kw = {"cache": past} if use_cache_kw else {"past_key_values": past}
        with modality_gate_context(step_gate):
            step_out = model(
                input_ids=torch.tensor([[tok_id]], dtype=torch.long, device=device),
                attention_mask=torch.ones((1, cur_len + 1), dtype=torch.long, device=device),
                position_ids=torch.tensor([[cur_len]], dtype=torch.long, device=device),
                **sc_kw, use_cache=True, return_dict=True, **ltk_kw,
            )
        past = _extract_cache(step_out)
        cur_len += 1
        cur_logits = step_out.logits[0, -1, :].to(torch.float32)

    val = validate_s20_raw_frame(
        gen_ids, tokenizer=tokenizer, query=(eval_query or query),
        eos_ids=eos_ids, think_open_id=think_open_id, think_close_id=think_close_id,
        special_ids=special_ids, primary_eos_id=primary_eos_id,
    )
    val["forced_positions"] = sorted(forced_tokens.keys())
    return val


@torch.no_grad()
def evaluate_s22a_v2_5replay_clamp(
    bundle: S20HostBundle,
    sum_items: Sequence[tuple[np.ndarray, S20QuerySpec]],
    *,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
    codec_name: str = "base352",
    suffix_version: str | None = None,
    use_prefix_cache: bool = True,
) -> dict[str, Any]:
    """Run exact 5-replay diagnostic clamp on SUM queries:
    `(1) all_free`, `(2) clamp_A`, `(3) free_A_clamp_B`, `(4) clamp_AB`,
    `(5) legal_wrong_A` (with recomputed `truth_cf = a_cf|b_gold|s_cf|r_cf|L_cf`!).
    """
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    sym_map = resolve_single_token_map(bundle.tokenizer, ["0", "1", "2", "3", "|", "A", "B", "C", "D"])
    digit_ids = [sym_map[d] for d in "0123"]
    id_to_digit = {sym_map[d]: int(d) for d in "0123"}
    pipe_id = sym_map["|"]

    lru = _S22AV2CodecParentLRU(
        max_entries=(8 if bundle.device.type == "cuda" else 16),
        codec_name=eff_codec,
        use_prefix_cache=use_prefix_cache,
    )
    st_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str]] = {}
    n = len(sum_items)

    c_free = c_clamp_a = c_free_a_clamp_b = c_clamp_ab = 0
    c_err_a_free = c_rescued_by_clamp_a = 0
    c_b_free_given_pred_a = c_b_gold_a = 0
    c_srl_cf_follow = c_pred_a_illegal = 0
    nll_a_list: list[dict[str, float]] = []
    nll_b_list: list[dict[str, float]] = []
    records: list[dict[str, Any]] = []

    try:
        for pg, q_raw in sum_items:
            if q_raw.task_type != "SUM":
                raise ValueError(f"5-replay clamp expects SUM queries, got {q_raw.task_type}")
            q = _with_suffix_version(q_raw, eff_suffix)
            st = extract_s20_operator_state(pg, mode=mode)
            st_c, _, _ = canonicalize_state_and_aliases(st)
            parent = lru.get_or_prefill(bundle, st_c, gate_mode=gate_mode, page_hash=page_sha256(pg))
            _, _, s_ids = render_s20_chat_segments(bundle.tokenizer, user_suffix=q.user_suffix, signal_text=None)

            gold_a = int(q.truth_fields["a"])
            gold_b = int(q.truth_fields["b"])
            gold_ids = [int(x) for x in bundle.tokenizer.encode(q.truth_output, add_special_tokens=False)] + [eos_id]

            # 1. all_free
            r_free = fork_and_generate_sum_clamped_v2(
                bundle.model, bundle.tokenizer, parent, query=q, suffix_ids=s_ids,
                forced_tokens={}, device=bundle.device, dtype=bundle.dtype,
            )
            # 2. clamp_A (gold a|)
            r_ca = fork_and_generate_sum_clamped_v2(
                bundle.model, bundle.tokenizer, parent, query=q, suffix_ids=s_ids,
                forced_tokens={0: gold_ids[0], 1: pipe_id}, device=bundle.device, dtype=bundle.dtype,
            )
            # 3. free_A_clamp_B (pred a|gold b|)
            pred_a_id = int(r_free["raw_gen_ids"][0]) if r_free["raw_gen_ids"] else -1
            pred_a_digit = id_to_digit.get(pred_a_id)
            if pred_a_digit is None:
                c_pred_a_illegal += 1
                a_for_r3 = gold_a
            else:
                a_for_r3 = pred_a_digit
            q_r3 = _recompute_legal_wrong_a_truth_cf(q, a_cf=a_for_r3, b_gold=gold_b) if a_for_r3 != gold_a else q
            r_facb = fork_and_generate_sum_clamped_v2(
                bundle.model, bundle.tokenizer, parent, query=q, suffix_ids=s_ids,
                forced_tokens={0: sym_map[str(a_for_r3)], 1: pipe_id, 2: gold_ids[2], 3: pipe_id},
                device=bundle.device, dtype=bundle.dtype, eval_query=q_r3,
            )
            # 4. clamp_AB (gold a|b|)
            r_cab = fork_and_generate_sum_clamped_v2(
                bundle.model, bundle.tokenizer, parent, query=q, suffix_ids=s_ids,
                forced_tokens={0: gold_ids[0], 1: pipe_id, 2: gold_ids[2], 3: pipe_id},
                device=bundle.device, dtype=bundle.dtype,
            )
            # 5. legal_wrong_A (with recomputed truth_cf!)
            a_cf = pred_a_digit if (pred_a_digit is not None and pred_a_digit != gold_a) else ((gold_a + 1) % 4)
            q_cf = _recompute_legal_wrong_a_truth_cf(q, a_cf=a_cf, b_gold=gold_b)
            # Cross-check O2 solver consistency when legal state exists
            assert int(q_cf.truth_fields["s"]) == (a_cf + gold_b) % 4
            assert int(q_cf.truth_fields["r"]) == (int(q_cf.truth_fields["s"]) + int(q.expr_spec["delta"])) % 4
            r_lwa = fork_and_generate_sum_clamped_v2(
                bundle.model, bundle.tokenizer, parent, query=q, suffix_ids=s_ids,
                forced_tokens={0: sym_map[str(a_cf)], 1: pipe_id, 2: gold_ids[2], 3: pipe_id},
                device=bundle.device, dtype=bundle.dtype, eval_query=q_cf,
            )

            # Exact FP64 NLL decomposition at a and b (given gold prefix)
            tf_v = build_s22a_v2_tf_view(
                bundle.tokenizer, page=pg, query=q, flow_name="diag5", eos_id=eos_id,
                stage_name="a_s2", w10_weights=W_10_SUM_FRAME, mode=mode, state_cache=st_cache,
                codec_name=eff_codec, suffix_version=eff_suffix,
            )
            tf_logits = forward_s22a_v2_tf_logits_batched(bundle, [tf_v], gate_mode=gate_mode, micro_batch_size=1)[0]
            nll_a_list.append(_nll_legal_decomp(tf_logits[0], gold_id=gold_ids[0], legal_ids=digit_ids))
            nll_b_list.append(_nll_legal_decomp(tf_logits[2], gold_id=gold_ids[2], legal_ids=digit_ids))

            c_free += int(r_free["strict_correct"])
            c_clamp_a += int(r_ca["strict_correct"])
            c_free_a_clamp_b += int(r_facb["strict_correct"] and (pred_a_digit is not None))
            c_clamp_ab += int(r_cab["strict_correct"])
            c_srl_cf_follow += int(r_lwa["strict_correct"])

            free_sf = r_free.get("sum_fields") or {}
            ca_sf = r_ca.get("sum_fields") or {}
            if not bool(free_sf.get("a_ok", False)):
                c_err_a_free += 1
                if bool(r_ca["strict_correct"]):
                    c_rescued_by_clamp_a += 1
            c_b_free_given_pred_a += int(bool(free_sf.get("b_ok", False)))
            c_b_gold_a += int(bool(ca_sf.get("b_ok", False)))
            records.append({
                "query_id": q.query_id,
                "all_free": bool(r_free["strict_correct"]),
                "clamp_A": bool(r_ca["strict_correct"]),
                "free_A_clamp_B": bool(r_facb["strict_correct"] and (pred_a_digit is not None)),
                "clamp_AB": bool(r_cab["strict_correct"]),
                "legal_wrong_A_follow": bool(r_lwa["strict_correct"]),
                "a_cf": int(a_cf),
                "truth_cf": q_cf.truth_output,
            })
    finally:
        cache_intact = lru.verify_and_clear()

    den = float(max(1, n))
    mean_nll = lambda rows: {k: sum(r[k] for r in rows) / float(max(1, len(rows))) for k in ("nll_total", "nll_illegal_mass", "nll_within_legal")}
    b_gold_a_rate = c_b_gold_a / den
    b_free_rate = c_b_free_given_pred_a / den
    return {
        "n_queries": n,
        "all_free_exact": c_free / den,
        "clamp_A_exact": c_clamp_a / den,
        "free_A_clamp_B_exact": c_free_a_clamp_b / den,
        "clamp_AB_exact": c_clamp_ab / den,
        "legal_wrong_A_follow_rate": c_srl_cf_follow / den,
        "counts": {
            "all_free": c_free,
            "clamp_A": c_clamp_a,
            "free_A_clamp_B": c_free_a_clamp_b,
            "clamp_AB": c_clamp_ab,
            "legal_wrong_A_follow": c_srl_cf_follow,
            "err_a_free": c_err_a_free,
            "rescued_by_clamp_a": c_rescued_by_clamp_a,
            "pred_a_illegal": c_pred_a_illegal,
        },
        "rescue_fraction_clamp_a": (c_rescued_by_clamp_a / float(c_err_a_free)) if c_err_a_free > 0 else 1.0,
        "delta_eb_b": b_gold_a_rate - b_free_rate,
        "nll_decomp_a": mean_nll(nll_a_list),
        "nll_decomp_b": mean_nll(nll_b_list),
        "cache_intact_all": cache_intact,
        "records": records,
    }


def _extract_u_gt_v(query: S20QuerySpec) -> bool | None:
    """Extract `u > v` slot-index ordering from `S20QuerySpec` without guessing."""
    for mapping in (query.expr_spec, query.meta):
        if not isinstance(mapping, dict):
            continue
        e1 = mapping.get("e1")
        if isinstance(e1, (tuple, list)) and len(e1) == 2:
            u, v = e1[0], e1[1]
            if (
                u is not None
                and v is not None
                and not isinstance(u, bool)
                and not isinstance(v, bool)
            ):
                try:
                    return int(u) > int(v)
                except (TypeError, ValueError):
                    return None
    for mapping in (query.truth_fields, query.expr_spec, query.meta):
        if not isinstance(mapping, dict):
            continue
        if "u" in mapping and "v" in mapping:
            u, v = mapping.get("u"), mapping.get("v")
            if (
                u is not None
                and v is not None
                and not isinstance(u, bool)
                and not isinstance(v, bool)
            ):
                try:
                    return int(u) > int(v)
                except (TypeError, ValueError):
                    return None
    return None


@torch.no_grad()
def evaluate_s22a_v2_per_view_ce(
    bundle: S20HostBundle,
    items: Sequence[S22AV2SumEvalItem],
    *,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    micro_batch_size: int = 4,
    codec_name: str = "base352",
    suffix_version: str | None = None,
) -> dict[str, Any]:
    """Compute per-view TF CE, exact accuracy, and raw per-root x view 0/1 records across `{CLEAN, T1, T2, T12}`."""
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    st_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str]] = {}
    views = [
        build_s22a_v2_tf_view(
            bundle.tokenizer, page=it.page, query=it.query, flow_name=f"view_{it.view_op}",
            eos_id=eos_id, stage_name="a_s2", w10_weights=W_10_SUM_FRAME, mode="full",
            state_cache=st_cache, codec_name=eff_codec, suffix_version=eff_suffix,
        )
        for it in items
    ]
    logits_list = forward_s22a_v2_tf_logits_batched(
        bundle, views, gate_mode=gate_mode, micro_batch_size=micro_batch_size
    )

    ce_by_view: dict[str, list[float]] = {v: [] for v in S22A_V2_EVAL_VIEWS}
    b_ce_by_view: dict[str, list[float]] = {v: [] for v in S22A_V2_EVAL_VIEWS}
    b_ok_by_view: dict[str, list[int]] = {v: [] for v in S22A_V2_EVAL_VIEWS}
    a_ok_by_view: dict[str, list[int]] = {v: [] for v in S22A_V2_EVAL_VIEWS}
    b_ok_4view_by_view: dict[str, list[int]] = {v: [] for v in S22A_V2_EVAL_VIEWS}
    b_ok_4view_by_root: dict[str, dict[str, list[int]]] = {v: defaultdict(list) for v in S22A_V2_EVAL_VIEWS}
    forced_b2_ok: list[int] = []
    forced_b2_stratum_binary: list[int] = []
    forced_b2_b_ok_by_view: dict[str, list[int]] = {v: [] for v in S22A_V2_EVAL_VIEWS}
    all_a_ok: list[int] = []
    u_gt_v_a_ok: list[int] = []
    records: list[dict[str, Any]] = []

    for it, v, lg in zip(items, views, logits_list):
        ce_v, _, fdict = _per_pos_ce_and_fields(lg, v, override_weights=W_10_SUM_FRAME)
        ce_val = float(ce_v.detach().item())
        preds = [int(x) for x in torch.argmax(lg, dim=-1).tolist()]
        ok_a = int(preds[0] == v.target_ids[0])
        ok_b = int(preds[2] == v.target_ids[2])
        ok_full = int(preds == list(v.target_ids))
        u_gt_v = _extract_u_gt_v(it.query)

        ce_by_view[it.view_op].append(ce_val)
        b_ce_by_view[it.view_op].append(float(fdict["b"]))
        a_ok_by_view[it.view_op].append(ok_a)
        b_ok_by_view[it.view_op].append(ok_b)
        all_a_ok.append(ok_a)
        if u_gt_v is True:
            u_gt_v_a_ok.append(ok_a)
        if it.is_b_eq_2:
            forced_b2_ok.append(ok_full)
        if it.is_forced_b2_stratum:
            forced_b2_stratum_binary.append(ok_full)
            forced_b2_b_ok_by_view[it.view_op].append(ok_b)
        else:
            b_ok_4view_by_view[it.view_op].append(ok_b)
            b_ok_4view_by_root[it.view_op][str(it.root_id)].append(ok_b)

        records.append({
            "root_id": str(it.root_id),
            "query_id": str(it.query.query_id),
            "comp_name": str(it.comp_name),
            "view_op": str(it.view_op),
            "is_b_eq_2": bool(it.is_b_eq_2),
            "is_forced_b2_stratum": bool(it.is_forced_b2_stratum),
            "u_gt_v": u_gt_v,
            "a_exact": ok_a,
            "b_exact_given_gold_a": ok_b,
            "full_exact": ok_full,
            "ce": ce_val,
        })

    def _mean(xs: Sequence[float | int]) -> float | None:
        return (float(sum(xs)) / float(len(xs))) if xs else None

    per_view_ce = {v: _mean(ce_by_view[v]) for v in S22A_V2_EVAL_VIEWS}
    per_view_b_ce = {v: _mean(b_ce_by_view[v]) for v in S22A_V2_EVAL_VIEWS}
    per_view_a_acc = {v: _mean(a_ok_by_view[v]) for v in S22A_V2_EVAL_VIEWS}
    per_view_b_acc = {v: _mean(b_ok_by_view[v]) for v in S22A_V2_EVAL_VIEWS}
    per_view_b_acc_4view = {v: _mean(b_ok_4view_by_view[v]) for v in S22A_V2_EVAL_VIEWS}

    root_ids_4view_by_view = {v: sorted(b_ok_4view_by_root[v].keys()) for v in S22A_V2_EVAL_VIEWS}
    b_root_bin_4view_by_view = {
        v: [int(all(x == 1 for x in b_ok_4view_by_root[v][rid])) for rid in root_ids_4view_by_view[v]]
        for v in S22A_V2_EVAL_VIEWS
    }

    flip_ces = [x for v in ("T1", "T2", "T12") for x in ce_by_view[v]]
    clean_ce = per_view_ce["CLEAN"]
    flip_mean = _mean(flip_ces)
    flip_minus_clean = (flip_mean - clean_ce) if (flip_mean is not None and clean_ce is not None) else 0.0
    u_gt_v_n = len(u_gt_v_a_ok)
    u_gt_v_a_mean = _mean(u_gt_v_a_ok)
    u_gt_v_err_a = (1.0 - u_gt_v_a_mean) if u_gt_v_a_mean is not None else None

    return {
        "n_items": len(items),
        "per_view_ce": per_view_ce,
        "per_view_b_ce": per_view_b_ce,
        "per_view_a_acc": per_view_a_acc,
        "per_view_b_given_gold_a_acc": per_view_b_acc,
        "per_view_b_given_gold_a_acc_4view": per_view_b_acc_4view,
        "b_given_gold_a_binary_by_view": {v: list(b_ok_4view_by_view[v]) for v in S22A_V2_EVAL_VIEWS},
        "b_given_gold_a_binary_by_view_4view": {v: list(b_ok_4view_by_view[v]) for v in S22A_V2_EVAL_VIEWS},
        "b_given_gold_a_root_binary_by_view_4view": b_root_bin_4view_by_view,
        "root_ids_4view_by_view": root_ids_4view_by_view,
        "forced_b2_binary": forced_b2_stratum_binary,
        "forced_b2_b_given_gold_a_binary_by_view": {v: list(forced_b2_b_ok_by_view[v]) for v in S22A_V2_EVAL_VIEWS},
        "a_exact_overall": _mean(all_a_ok),
        "u_gt_v_n": u_gt_v_n,
        "u_gt_v_err_a": u_gt_v_err_a,
        "flip_mean_ce": flip_mean,
        "flip_minus_clean_ce": flip_minus_clean,
        "abs_flip_minus_clean_ce": abs(flip_minus_clean),
        "b_eq_2_n": len(forced_b2_ok),
        "b_eq_2_exact_rate": _mean(forced_b2_ok),
        "records": records,
    }


# ---------------------------------------------------------------------------
# 6. Fail-Closed Gates (`A-S1 v2`, `A-D0R v2`, 3-Seed `A-D0R`, `A-S2 v2`)
# ---------------------------------------------------------------------------

def evaluate_a_s1_gate_v2(audit: dict[str, Any]) -> dict[str, Any]:
    """Strict union `A-S1` exit gate (fixes live `c63_a_s1` false-green `"PASS"` bug!).

    Returns `"PASS_SIGNAL_GROUNDED"` iff ALL hold:
      `bypass == 0.0` AND `cache_intact` AND `POWER_68 == NULL_68 == 0` AND
      `drop >= 0.30` AND `gold_logit_delta >= 1.0` AND `same_pred < 0.50` AND
      `PHASE >= 5/8` AND `strict >= 10/40` AND `tail16_single_ans <= 0.45`;
    else `"FORMAT_INIT_ONLY"` + `equivariance_status = "VACUOUS_SIGNAL_BLIND"`.
    """
    bypass = audit.get("deceptive_text_bypass", {})
    bypass_ok = bool(bypass.get("passed", False)) and float(bypass.get("max_abs_diff", 1.0)) == 0.0
    cache_ok = bool(audit.get("cache_intact_all", False))
    p68 = audit.get("POWER_68", {})
    n68 = audit.get("NULL_68", {})
    p68_zero = int(p68.get("strict_pair_count", -1)) == 0 and bool(p68.get("ctrl_twin_identical_all", False))
    n68_zero = int(n68.get("strict_pair_count", -1)) == 0 and bool(n68.get("ctrl_twin_identical_all", False))

    shuf = audit.get("matched_signal_shuffle", {})
    drop = float(shuf.get("signal_causal_drop", -1.0))
    same_pred = float(shuf.get("same_pred_despite_shuffle_rate", 1.0))
    gold_delta = float(audit.get("gold_logit_delta", -1.0))

    full_m = audit.get("full_pair_metrics", {})
    strict_cnt = int(full_m.get("strict_pair_count", audit.get("strict_pair_count", 0)))
    strict_n = max(1, int(full_m.get("n_pairs", audit.get("n_pairs", 40))))
    phase_rec = full_m.get("by_flow", {}).get("PHASE", {})
    phase_cnt = int(phase_rec.get("strict_pair", audit.get("phase_strict_pair_count", 0)))
    phase_n = max(1, int(phase_rec.get("n", audit.get("phase_n_pairs", 8))))

    tail16 = audit.get("tail16_single_ans")
    tail16_ok = (tail16 is not None) and math.isfinite(float(tail16)) and (float(tail16) <= 0.45)

    # Support both full-scale (8 PHASE / 40 total) and proportional rate checks cleanly
    phase_ok = (phase_cnt >= 5) if phase_n == 8 else ((phase_cnt / float(phase_n)) >= (5.0 / 8.0))
    strict_ok = (strict_cnt >= 10) if strict_n == 40 else ((strict_cnt / float(strict_n)) >= (10.0 / 40.0))

    checks = {
        "bypass_zero": bypass_ok,
        "cache_intact": cache_ok,
        "power_68_zero": p68_zero,
        "null_68_zero": n68_zero,
        "drop_ge_0p30": drop >= 0.30,
        "gold_logit_delta_ge_1p0": gold_delta >= 1.0,
        "same_pred_lt_0p50": same_pred < 0.50,
        "phase_ge_5_of_8": phase_ok,
        "strict_ge_10_of_40": strict_ok,
        "tail16_single_ans_le_0p45": tail16_ok,
    }
    failed = [k for k, v in checks.items() if not v]
    passed = len(failed) == 0
    return {
        "passed": passed,
        "status": "PASS_SIGNAL_GROUNDED" if passed else "FORMAT_INIT_ONLY",
        "equivariance_status": "GROUNDED" if passed else "VACUOUS_SIGNAL_BLIND",
        "checks": checks,
        "failed_clauses": failed,
        "metrics_summary": {
            "strict_pair": f"{strict_cnt}/{strict_n}",
            "phase_pair": f"{phase_cnt}/{phase_n}",
            "signal_causal_drop": drop,
            "gold_logit_delta": gold_delta,
            "same_pred_despite_shuffle_rate": same_pred,
            "tail16_single_ans": tail16,
        },
    }


def classify_a_d0r_stop_status_v2(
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
    per_view_diag: dict[str, Any] | None = None,
    clamp_5replay: dict[str, Any] | None = None,
    pass_thresh: int = S22A_V2_D0R_PASS_THRESH,
) -> dict[str, Any]:
    """Fail-closed `A-D0R` v2 classifier emitting:
    `PASS | STOP_IMPLEMENTATION | STOP_MEMORIZER_TRAP | STOP_FORMAT |
     STOP_EXPOSURE_BIAS | STOP_ADDRESS | STOP_ARITHMETIC | STOP_OPTION_MAP`.
    """
    nonfinite_grads = int(impl_checks.get("nonfinite_grad_count", 0))
    cache_ok = bool(impl_checks.get("cache_intact_all", True))
    bypass_ok = bool(impl_checks.get("bypass_passed", True))
    any_nonfinite_loss = bool(impl_checks.get("any_nonfinite_loss", False))
    max_grad_seen = float(impl_checks.get("max_grad_norm_seen", 1.0))
    d0r_migrated = bool(impl_checks.get("d0r_weights_migrated", False))
    tf_locked = bool(impl_checks.get("teacher_forcing", True))
    p68_zero = int(impl_checks.get("power_68_count", 0)) == 0
    n68_zero = int(impl_checks.get("null_68_count", 0)) == 0

    if (
        nonfinite_grads > 0
        or (not cache_ok)
        or (not bypass_ok)
        or any_nonfinite_loss
        or max_grad_seen <= 0.0
        or d0r_migrated
        or (not tf_locked)
        or (not p68_zero)
        or (not n68_zero)
    ):
        return {
            "passed": False,
            "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
            "status": "STOP_IMPLEMENTATION",
            "reason": f"Implementation/control invariant violated: {impl_checks}",
            "diagnostic_evidence": {"impl_checks": dict(impl_checks)},
        }

    # 1. Memorizer-trap veto (catches CLEAN-only 3:1 memorizer, T1/T2 single-flip loophole, forced b==2 collapse, suffix-skipper)
    mem_reasons: list[str] = []
    if per_view_diag is not None:
        abs_gap = per_view_diag.get("abs_flip_minus_clean_ce")
        if abs_gap is not None and float(abs_gap) > 0.25:
            mem_reasons.append(f"|flip_ce-clean_ce|={float(abs_gap):.4f}>0.25")
        pv_b_acc = per_view_diag.get("per_view_b_given_gold_a_acc", {})
        b_thresh = float(pass_thresh) / float(max(1, b2_n))
        clean_b_acc = pv_b_acc.get("CLEAN")
        for vop in ("T1", "T2", "T12"):
            v_b = pv_b_acc.get(vop)
            if v_b is not None and clean_b_acc is not None and float(clean_b_acc) >= b_thresh and float(v_b) < min(0.85, b_thresh):
                mem_reasons.append(f"B|gold_A({vop})={float(v_b):.3f}<<CLEAN={float(clean_b_acc):.3f}")
            elif v_b is not None and b2_comp_strict >= int(pass_thresh) and float(v_b) < b_thresh:
                mem_reasons.append(f"B|gold_A({vop})={float(v_b):.3f}<{b_thresh:.3f}")
        b2_stratum = per_view_diag.get("b_eq_2_exact_rate")
        if b2_stratum is not None and clean_b_acc is not None and float(clean_b_acc) >= 0.90 and float(b2_stratum) < 0.75:
            mem_reasons.append(f"forced_b2_exact={float(b2_stratum):.3f}<0.75")
        # Also catch large CLEAN-vs-flip CE discrepancy on `b` specifically
        pv_b_ce = per_view_diag.get("per_view_b_ce", {})
        if pv_b_ce.get("CLEAN") is not None:
            cb_ce = float(pv_b_ce["CLEAN"])
            for vop in ("T1", "T2", "T12"):
                if pv_b_ce.get(vop) is not None and (float(pv_b_ce[vop]) - cb_ce) > 0.25:
                    mem_reasons.append(f"flip_ce_b({vop})-clean={float(pv_b_ce[vop]) - cb_ce:.3f}>0.25")
    if clamp_5replay is not None:
        lwa_rate = float(clamp_5replay.get("legal_wrong_A_follow_rate", 1.0))
        if lwa_rate < (30.0 / 32.0) and b2_comp_strict >= int(pass_thresh):
            mem_reasons.append(f"legal_wrong_A_follow={lwa_rate:.3f}<0.9375")

    if mem_reasons:
        return {
            "passed": False,
            "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
            "status": "STOP_MEMORIZER_TRAP",
            "reason": "Memorization / counterfactual-shortcut trap detected: " + "; ".join(mem_reasons),
            "diagnostic_evidence": {
                "memorizer_reasons": mem_reasons,
                "per_view_diag": per_view_diag,
                "B2_comp_strict_roots": f"{b2_comp_strict}/{b2_n}",
            },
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
            "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
            "status": "PASS",
            "reason": (
                f"A-D0R v2 passed all panels >= {pass_thresh}: B1={b1_strict}/{b1_n}, "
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

    fmt_exact = float(field_diag.get("FORMAT_exact", 0.0))
    free_exact = float(field_diag.get("FREE_10ID_exact", 0.0))
    a_exact = float(field_diag.get("A_exact", 0.0))
    b_exact = float(field_diag.get("B_exact_given_gold_A", 0.0))
    s_exact = float(field_diag.get("S_exact_given_gold_AB", 0.0))
    r_exact = float(field_diag.get("R_exact_given_gold_prefix", 0.0))
    l_exact = float(field_diag.get("L_exact_given_gold_prefix", 0.0))
    pipes_exact = float(field_diag.get("PIPES_exact_given_gold_prefix", 1.0))
    eos_exact = float(field_diag.get("EOS_exact_given_gold_prefix", 1.0))
    min_single_legal = min(float(b1_legal_rate), float(ab_legal_rate), float(b2_jump_legal_rate))

    ev = {
        "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
        "FORMAT_exact": fmt_exact,
        "FREE_10ID_exact": free_exact,
        "min_single_legal_rate": min_single_legal,
        "A_exact": a_exact,
        "B_exact_given_gold_A": b_exact,
        "S_exact_given_gold_AB": s_exact,
        "R_exact_given_gold_prefix": r_exact,
        "L_exact_given_gold_prefix": l_exact,
        "PIPES_exact_given_gold_prefix": pipes_exact,
        "EOS_exact_given_gold_prefix": eos_exact,
        "B1": f"{b1_strict}/{b1_n}",
        "B_ABST": f"{ab_strict}/{ab_n}",
        "B2_jump": f"{b2_jump_strict}/{b2_n}",
        "B2_comp": f"{b2_comp_strict}/{b2_n}",
    }

    if fmt_exact < 0.90 or min_single_legal < 0.90 or pipes_exact < 0.90 or eos_exact < 0.90:
        return {
            "passed": False,
            "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
            "status": "STOP_FORMAT",
            "reason": f"Format/EOS bottleneck: FORMAT={fmt_exact:.3f}, pipes={pipes_exact:.3f}, eos={eos_exact:.3f}",
            "diagnostic_evidence": ev,
        }

    # Exposure bias detector (FIXED from missing V1 branch!): strong TF prefix stages yet collapsed free-run!
    delta_eb_b = float(clamp_5replay.get("delta_eb_b", 0.0)) if clamp_5replay is not None else 0.0
    tf_stage_min = min(a_exact, b_exact, s_exact, r_exact, l_exact)
    if (a_exact >= 0.95 and delta_eb_b >= 0.10) or (tf_stage_min >= 0.90 and (tf_stage_min - free_exact) >= 0.10):
        ev["delta_eb_b"] = delta_eb_b
        ev["tf_minus_free_gap"] = tf_stage_min - free_exact
        return {
            "passed": False,
            "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
            "status": "STOP_EXPOSURE_BIAS",
            "reason": (
                f"Exposure bias detected: TF stages strong (min={tf_stage_min:.3f}, A={a_exact:.3f}) "
                f"but free-run collapsed (FREE_10ID={free_exact:.3f}, delta_eb_b={delta_eb_b:.3f})"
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
            "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
            "status": "STOP_ADDRESS",
            "reason": (
                f"Slot/edge addressing bottleneck: A_exact={a_exact:.3f}, "
                f"B|gold_A={b_exact:.3f}, B1={b1_strict}/{b1_n}, AB={ab_strict}/{ab_n}, "
                f"B2-jump={b2_jump_strict}/{b2_n}, B2-comp={b2_comp_strict}/{b2_n}"
            ),
            "diagnostic_evidence": ev,
        }

    if s_exact < 0.90 or r_exact < 0.90:
        return {
            "passed": False,
            "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
            "status": "STOP_ARITHMETIC",
            "reason": f"Modular Z4 arithmetic bottleneck: S|AB={s_exact:.3f}, R|pref={r_exact:.3f}",
            "diagnostic_evidence": ev,
        }

    if l_exact < 0.90:
        return {
            "passed": False,
            "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
            "status": "STOP_OPTION_MAP",
            "reason": f"Option-letter mapping bottleneck: L|pref={l_exact:.3f}",
            "diagnostic_evidence": ev,
        }

    stage_scores = [
        ("STOP_ADDRESS", min(a_exact, b_exact)),
        ("STOP_ARITHMETIC", min(s_exact, r_exact)),
        ("STOP_OPTION_MAP", l_exact),
        ("STOP_FORMAT", min(fmt_exact, pipes_exact, eos_exact)),
    ]
    worst_code, worst_val = min(stage_scores, key=lambda kv: kv[1])
    return {
        "passed": False,
        "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
        "status": worst_code,
        "reason": f"Sub-threshold B2_comp_strict_roots ({b2_comp_strict}/{b2_n}); lowest={worst_code}:{worst_val:.3f}",
        "diagnostic_evidence": ev,
    }


def evaluate_a_d0r_3seed_gate(seed_records: Sequence[dict[str, Any]]) -> dict[str, Any]:
    """3-seed `A-D0R` gate (`48` roots): pooled>=44/48, min>=13/16, B|gold_A(T1,T2,T12)>=15/16/seed, |flip-clean|<=0.25, ctrl=0."""
    if len(seed_records) != 3:
        raise ValueError(f"Expected exactly 3 seed records, got {len(seed_records)}")
    b2_counts = [int(r["b2_comp_strict_roots"]) for r in seed_records]
    pooled = sum(b2_counts)
    min_seed = min(b2_counts)
    ok_views = all(
        min(float(r["b_given_gold_a_T1"]), float(r["b_given_gold_a_T2"]), float(r["b_given_gold_a_T12"])) >= (15.0 / 16.0)
        for r in seed_records
    )
    ok_gap = all(float(r["abs_flip_minus_clean_ce"]) <= 0.25 for r in seed_records)
    ok_ctrl = all(int(r["power_68_count"]) == 0 and int(r["null_68_count"]) == 0 for r in seed_records)
    passed = bool(pooled >= 44 and min_seed >= 13 and ok_views and ok_gap and ok_ctrl)
    return {
        "passed": passed,
        "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
        "pooled_b2_comp": f"{pooled}/48",
        "min_seed_b2_comp": min_seed,
        "per_view_b_ok": ok_views,
        "ce_gap_ok": ok_gap,
        "controls_zero": ok_ctrl,
    }


def evaluate_a_s2_gate_v2(
    *,
    b2_comp_strict: int,
    cf64_strict: int,
    nondeg64_strict: int,
    t12_strict: int,
    power_68_count: int,
    null_68_count: int,
    b2_n: int = 64,
    t12_n: int = 16,
    nondeg64_n: int | None = None,
) -> dict[str, Any]:
    """Fail-closed `A-S2` gate: B2-comp>=60/64, CF64>=58/64, B2_NONDEG64>=58/64, T12>=14/16, ctrl=0/64."""
    nd_n = int(b2_n) if nondeg64_n is None else int(nondeg64_n)
    b2_n_i = int(b2_n)
    t12_n_i = int(t12_n)
    checks = {
        "b2_comp_ge_60_64": (b2_n_i > 0 and (b2_comp_strict >= 60 if b2_n_i == 64 else b2_comp_strict / float(b2_n_i) >= 60.0 / 64.0)),
        "cf64_ge_58_64": (b2_n_i > 0 and (cf64_strict >= 58 if b2_n_i == 64 else cf64_strict / float(b2_n_i) >= 58.0 / 64.0)),
        "nondeg64_ge_58_64": (nd_n > 0 and (nondeg64_strict >= 58 if nd_n == 64 else nondeg64_strict / float(nd_n) >= 58.0 / 64.0)),
        "t12_ge_14_16": (t12_n_i > 0 and (t12_strict >= 14 if t12_n_i == 16 else t12_strict / float(t12_n_i) >= 14.0 / 16.0)),
        "power_68_zero": int(power_68_count) == 0,
        "null_68_zero": int(null_68_count) == 0,
    }
    passed = all(checks.values())
    return {
        "passed": passed,
        "status": "PASS" if passed else "FAIL_A_S2_GATE",
        "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
        "denominators": {"b2_n": b2_n_i, "nondeg64_n": nd_n, "t12_n": t12_n_i},
        "checks": checks,
    }


# ---------------------------------------------------------------------------
# 7. Evaluators & Checkpointing (`--ckpt-every 32` / `--resume` / Stage Isolation)
# ---------------------------------------------------------------------------

def _assert_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{i}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj}")


def write_json_lf_v2(path: Path, payload: dict[str, Any]) -> str:
    _assert_finite(payload, path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def save_verified_v2_checkpoint(
    path: Path,
    *,
    model: nn.Module,
    stage: StageV2Name,
    step: int,
    total_steps: int,
    is_mock: bool,
    init_seed: int,
    cfg: S22AV2TrainConfig,
    optimizer: torch.optim.Optimizer | None = None,
    weighter: DynamicEMAFieldWeighter | None = None,
    wsd: WSDController | None = None,
    history: Sequence[dict[str, Any]] = (),
    source_checkpoint_sha256: str | None = None,
    codec_name: str = "base352",
    suffix_version: str | None = None,
) -> str:
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(
        codec_name, suffix_version if suffix_version is not None else cfg.suffix_version
    )
    snap = snapshot_s22a_v2_lora_weights(model)
    sha = hash_lora_snapshot(snap)
    payload: dict[str, Any] = {
        "spec_id": S22A_V2_SPEC_ID,
        "domain_prefix": S22A_V2_DOMAIN_PREFIX,
        "stage": str(stage),
        "codec_name": eff_codec,
        "suffix_version": eff_suffix,
        "curriculum_mode": str(cfg.curriculum_mode),
        "q_gate_mode": str(cfg.q_gate_mode),
        "step": int(step),
        "total_steps": int(total_steps),
        "is_mock": bool(is_mock),
        "init_seed": int(init_seed),
        "config_fingerprint": cfg.fingerprint(),
        "config": cfg.to_dict(),
        "lora_state": snap,
        "lora_sha256": sha,
        "source_checkpoint_sha256": source_checkpoint_sha256,
        "optimizer_state": optimizer.state_dict() if optimizer is not None else None,
        "weighter_state": weighter.state_dict() if weighter is not None else None,
        "wsd_state": wsd.state_dict() if wsd is not None else None,
        "rng_torch_cpu": torch.get_rng_state(),
        "history": list(history),
    }
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    torch.save(payload, tmp)
    os.replace(tmp, path)
    return sha


def load_verified_v2_checkpoint(
    path: Path,
    *,
    expected_stage: StageV2Name,
    expect_mock: bool,
    expected_config_fingerprint: str | None = None,
    forbid_stage: str | None = None,
    expected_codec_name: str | None = None,
) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Missing required Stack v2 checkpoint: {path.name}")
    ckpt = torch.load(path, map_location="cpu", weights_only=False)
    if not isinstance(ckpt, dict) or ckpt.get("spec_id") != S22A_V2_SPEC_ID:
        raise RuntimeError(f"Invalid or mismatched spec_id in checkpoint {path.name}")
    actual_stage = str(ckpt.get("stage", ""))
    if forbid_stage is not None and actual_stage == str(forbid_stage):
        raise RuntimeError(f"Strict stage isolation guard triggered: {path.name} has forbidden stage={actual_stage!r}")
    if actual_stage != expected_stage:
        raise RuntimeError(f"Checkpoint stage mismatch in {path.name}: expected {expected_stage!r}, got {actual_stage!r}")
    if bool(ckpt.get("is_mock")) != bool(expect_mock):
        raise RuntimeError(f"Checkpoint mock/real mismatch in {path.name}")
    if expected_codec_name is not None:
        exp_codec, _ = _resolve_codec_and_suffix_v2(expected_codec_name)
        actual_codec = ckpt.get("codec_name")
        if actual_codec is None:
            if not expect_mock or exp_codec != "base352":
                raise RuntimeError(
                    f"Checkpoint missing codec_name metadata in {path.name} (expected {exp_codec!r})"
                )
        else:
            norm_actual, _ = _resolve_codec_and_suffix_v2(str(actual_codec))
            if norm_actual != exp_codec:
                raise RuntimeError(
                    f"Checkpoint codec_name mismatch in {path.name}: expected {exp_codec!r}, got {norm_actual!r}"
                )
    if expected_config_fingerprint is not None and str(ckpt.get("config_fingerprint")) != str(expected_config_fingerprint):
        raise RuntimeError(f"Resume config fingerprint mismatch in {path.name}")
    lora_state = ckpt.get("lora_state")
    if not isinstance(lora_state, dict) or hash_lora_snapshot(lora_state) != ckpt.get("lora_sha256"):
        raise RuntimeError(f"Checkpoint SHA-256 verification failed for {path.name}")
    return ckpt


def _base_frozen_weights_sha256_v2(model: nn.Module) -> str:
    h = hashlib.sha256()
    items = sorted(
        (name.replace(".base_layer.", "."), p)
        for name, p in model.named_parameters()
        if not (name.endswith(".lora_A") or name.endswith(".lora_B"))
    )
    for name, p in items:
        t = p.detach().cpu().contiguous()
        h.update(f"{name}:{tuple(t.shape)}:{t.dtype}:".encode("ascii"))
        h.update(t.reshape(-1).view(torch.uint8).numpy().tobytes())
    return h.hexdigest()


@torch.no_grad()
def evaluate_s22a_v2_sum_field_diagnostics(
    bundle: S20HostBundle,
    sum_items: Sequence[tuple[np.ndarray, S20QuerySpec]],
    *,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
    codec_name: str = "base352",
    suffix_version: str | None = None,
    use_prefix_cache: bool = True,
) -> dict[str, Any]:
    """Evaluate free-run `FREE_10ID_exact` + separated gold-prefix conditional field diagnostics and `u>v` `ERR_A`."""
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    lru = _S22AV2CodecParentLRU(
        max_entries=(8 if bundle.device.type == "cuda" else 16),
        codec_name=eff_codec,
        use_prefix_cache=use_prefix_cache,
    )
    st_cache: dict[tuple[int, str], tuple[QuantizedOperatorState, str]] = {}
    n = len(sum_items)
    free_exact = fmt_exact = a_ex = b_ex = s_ex = r_ex = l_ex = p_ex = e_ex = 0
    u_gt_v_a_ok: list[int] = []
    records: list[dict[str, Any]] = []
    try:
        for pg, q_raw in sum_items:
            q = _with_suffix_version(q_raw, eff_suffix)
            st_c, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(pg, mode=mode))
            parent = lru.get_or_prefill(bundle, st_c, gate_mode=gate_mode, page_hash=page_sha256(pg))
            fr = _eval_free_run_query(bundle, parent, q)
            free_hit = int(bool(fr["strict_correct"]))
            fmt_hit = int(bool(fr["format_ok"]))
            free_exact += free_hit
            fmt_exact += fmt_hit
            tf_v = build_s22a_v2_tf_view(
                bundle.tokenizer, page=pg, query=q, flow_name="diag_sum", eos_id=eos_id,
                stage_name="a_s2", w10_weights=W_10_SUM_FRAME, mode=mode, state_cache=st_cache,
                codec_name=eff_codec, suffix_version=eff_suffix,
            )
            tf_lg = forward_s22a_v2_tf_logits_batched(bundle, [tf_v], gate_mode=gate_mode, micro_batch_size=1)[0]
            preds = [int(x) for x in torch.argmax(tf_lg, dim=-1).tolist()]
            tgts = list(tf_v.target_ids)
            a_hit = int(preds[0] == tgts[0])
            b_hit = int(preds[2] == tgts[2])
            a_ex += a_hit
            b_ex += b_hit
            s_ex += int(preds[4] == tgts[4])
            r_ex += int(preds[6] == tgts[6])
            l_ex += int(preds[8] == tgts[8])
            p_ex += int(all(preds[i] == tgts[i] for i in (1, 3, 5, 7)))
            e_ex += int(preds[9] == tgts[9])
            u_gt_v = _extract_u_gt_v(q)
            if u_gt_v is True:
                u_gt_v_a_ok.append(a_hit)
            records.append({
                "query_id": str(q.query_id),
                "u_gt_v": u_gt_v,
                "a_exact": a_hit,
                "b_exact_given_gold_a": b_hit,
                "free_strict_exact": free_hit,
                "format_ok": fmt_hit,
            })
    finally:
        cache_intact = lru.verify_and_clear()
    den = float(max(1, n))
    u_gt_v_n = len(u_gt_v_a_ok)
    u_gt_v_a_exact = (float(sum(u_gt_v_a_ok)) / float(u_gt_v_n)) if u_gt_v_n > 0 else None
    u_gt_v_err_a = (1.0 - u_gt_v_a_exact) if u_gt_v_a_exact is not None else None
    return {
        "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
        "official_free_field_metric": "FREE_10ID_exact",
        "field_diagnostics_are_diagnostic_only": True,
        "n_queries": n,
        "FREE_10ID_exact": free_exact / den,
        "FORMAT_exact": fmt_exact / den,
        "A_exact": a_ex / den,
        "B_exact_given_gold_A": b_ex / den,
        "S_exact_given_gold_AB": s_ex / den,
        "R_exact_given_gold_prefix": r_ex / den,
        "L_exact_given_gold_prefix": l_ex / den,
        "PIPES_exact_given_gold_prefix": p_ex / den,
        "EOS_exact_given_gold_prefix": e_ex / den,
        "u_gt_v_n": u_gt_v_n,
        "u_gt_v_a_exact": u_gt_v_a_exact,
        "u_gt_v_err_a": u_gt_v_err_a,
        "cache_intact_all": cache_intact,
        "records": records,
    }


@torch.no_grad()
def evaluate_s22a_v2_main_panels(
    bundle: S20HostBundle,
    *,
    b1_roots: Sequence[S20B1Root],
    ab_roots: Sequence[S20AbstRoot],
    b2_roots: Sequence[S20B2Root],
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
    include_cf64: bool = True,
    codec_name: str = "base352",
    suffix_version: str | None = None,
    use_prefix_cache: bool = True,
) -> dict[str, Any]:
    """Evaluate `B1, B_ABST, B2` (`B2-jump`, `B2_comp_strict_roots`), `CF64`, and field diagnostics."""
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    lru = _S22AV2CodecParentLRU(
        max_entries=(8 if bundle.device.type == "cuda" else 16),
        codec_name=eff_codec,
        use_prefix_cache=use_prefix_cache,
    )
    ctrl_ok = True

    def _run(pages_d: dict[str, np.ndarray], queries_d: dict[str, Sequence[S20QuerySpec]]) -> tuple[bool, dict[str, list[dict[str, Any]]], dict[str, PrefilledParentRecord]]:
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
            rlist = []
            for q_raw in qs:
                q = _with_suffix_version(q_raw, eff_suffix)
                res = _eval_free_run_query(bundle, parent, q)
                if not res["strict_correct"]:
                    all_ok = False
                rlist.append(res)
            by_p[ptag] = rlist
        return all_ok, by_p, parents

    b1_ok: list[bool] = []
    ab_ok: list[bool] = []
    b2_ok: list[bool] = []
    b2_j_ok: list[bool] = []
    b2_c_ok: list[bool] = []
    cf_ok_l: list[bool] = []
    b1_leg = b1_tot = ab_leg = ab_tot = b2j_leg = b2j_tot = 0
    b2_sum_items: list[tuple[np.ndarray, S20QuerySpec]] = []

    try:
        for r in b1_roots:
            ok, rbp, parents = _run(r.pages_by_tag, r.queries_by_page)
            b1_ok.append(ok)
            for rl in rbp.values():
                for res in rl:
                    b1_tot += 1
                    b1_leg += int(res["legal"])
            if mode in ("power_68", "null_68", "text_struct") and len(parents) == 3:
                if parents["base"].cache_sha256 != parents["flip_leaf1"].cache_sha256 or rbp["base"][0]["raw_gen_ids"] != rbp["flip_leaf1"][0]["raw_gen_ids"]:
                    ctrl_ok = False
        for r in ab_roots:
            ok, rbp, parents = _run(r.pages_by_tag, r.queries_by_page)
            ab_ok.append(ok)
            for rl in rbp.values():
                for res in rl:
                    ab_tot += 1
                    ab_leg += int(res["legal"])
            if mode in ("power_68", "null_68", "text_struct") and len(parents) == 4:
                if len({p.cache_sha256 for p in parents.values()}) != 1:
                    ctrl_ok = False
        for r in b2_roots:
            ok, rbp, parents = _run(r.pages_by_tag, r.queries_by_page)
            b2_ok.append(ok)
            j_ok = True
            for pt in ("CLEAN", "S0", "S1", "S2", "S3"):
                b2j_tot += 1
                if rbp.get(pt):
                    b2j_leg += int(rbp[pt][0]["legal"])
                    j_ok = j_ok and bool(rbp[pt][0]["strict_correct"])
                else:
                    j_ok = False
            cr = rbp.get("CLEAN", [])
            c_ok = bool(len(cr) >= 3 and cr[1]["strict_correct"] and cr[2]["strict_correct"])
            b2_j_ok.append(j_ok)
            b2_c_ok.append(c_ok)
            b2_sum_items.append((r.pages_by_tag["CLEAN"], r.queries_by_page["CLEAN"][1]))
            b2_sum_items.append((r.pages_by_tag["CLEAN"], r.queries_by_page["CLEAN"][2]))
            if mode in ("power_68", "null_68", "text_struct") and len(parents) == 5:
                if len({p.cache_sha256 for p in parents.values()}) != 1:
                    ctrl_ok = False
            if include_cf64:
                cf_r_ok = c_ok
                for cfq in r.cf_queries:
                    pg = r.pages_by_tag["CLEAN"] if cfq.page_tag == "CLEAN" else r.cf_pages_by_tag[cfq.page_tag]
                    st_cf, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(pg, mode=mode))
                    p_cf = lru.get_or_prefill(bundle, st_cf, gate_mode=gate_mode, page_hash=page_sha256(pg))
                    cf_r_ok = cf_r_ok and bool(_eval_free_run_query(bundle, p_cf, _with_suffix_version(cfq, eff_suffix))["strict_correct"])
                cf_ok_l.append(cf_r_ok)
    finally:
        cache_intact = lru.verify_and_clear()

    field_diag = evaluate_s22a_v2_sum_field_diagnostics(
        bundle, b2_sum_items, gate_mode=gate_mode, mode=mode,
        codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache,
    )
    return {
        "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
        "mode": mode,
        "cache_intact_all": bool(cache_intact and field_diag["cache_intact_all"]),
        "ctrl_twin_identical_all": ctrl_ok,
        "B1": {"n_roots": len(b1_ok), "strict_roots": sum(b1_ok), "legal_rate": b1_leg / float(max(1, b1_tot))},
        "B_ABST": {"n_roots": len(ab_ok), "strict_roots": sum(ab_ok), "legal_rate": ab_leg / float(max(1, ab_tot))},
        "B2": {
            "n_roots": len(b2_ok),
            "strict_roots": sum(b2_ok),
            "jump_strict_roots": sum(b2_j_ok),
            "comp_strict_roots": sum(b2_c_ok),
            S22A_V2_OFFICIAL_ROOT_GATE_METRIC: sum(b2_c_ok),
            "jump_legal_rate": b2j_leg / float(max(1, b2j_tot)),
        },
        "CF64": {"included": bool(include_cf64), "n_roots": len(cf_ok_l), "strict_roots": sum(cf_ok_l)},
        "b2_comp_field_diagnostics_only": field_diag,
    }


@torch.no_grad()
def evaluate_s22a_v2_independent_t12(
    bundle: S20HostBundle,
    b2_roots: Sequence[S20B2Root],
    *,
    split: str = "a_s2_val64",
    max_items: int = 16,
    one_per_root: bool = True,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
    codec_name: str = "base352",
    suffix_version: str | None = None,
    use_prefix_cache: bool = True,
) -> dict[str, Any]:
    """Build and free-run evaluate an independent `T12` set from `B2` roots (never aliases `CF64`)."""
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    eval_4view, _ = build_4view_sum_items_from_b2_roots(b2_roots, split=split, verify_oracles=True)
    t12_all = [it for it in eval_4view if it.view_op == "T12" and not it.is_forced_b2_stratum]
    if one_per_root:
        by_root: dict[str, list[S22AV2SumEvalItem]] = defaultdict(list)
        root_order: list[str] = []
        for it in t12_all:
            if it.root_id not in by_root:
                root_order.append(it.root_id)
            by_root[it.root_id].append(it)
        chosen: list[S22AV2SumEvalItem] = []
        for idx, rid in enumerate(root_order[: max(0, int(max_items))]):
            cands = by_root[rid]
            chosen.append(cands[idx % len(cands)])
        t12_items = chosen
    else:
        t12_items = t12_all[: max(0, int(max_items))]

    lru = _S22AV2CodecParentLRU(
        max_entries=(8 if bundle.device.type == "cuda" else 16),
        codec_name=eff_codec,
        use_prefix_cache=use_prefix_cache,
    )
    records: list[dict[str, Any]] = []
    strict_cnt = 0
    cf64_shift_match_count = 0
    try:
        for it in t12_items:
            st_c, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(it.page, mode=mode))
            parent = lru.get_or_prefill(bundle, st_c, gate_mode=gate_mode, page_hash=page_sha256(it.page))
            res = _eval_free_run_query(bundle, parent, _with_suffix_version(it.query, eff_suffix))
            ok_strict = int(bool(res["strict_correct"]))
            strict_cnt += ok_strict
            sf = res.get("sum_fields") or {}
            matches_cf64_shift = (int(it.t_step_1) == 1 and int(it.t_step_2) == -1)
            cf64_shift_match_count += int(matches_cf64_shift)
            records.append({
                "root_id": str(it.root_id),
                "query_id": str(it.query.query_id),
                "comp_name": str(it.comp_name),
                "view_op": str(it.view_op),
                "t_step_1": int(it.t_step_1),
                "t_step_2": int(it.t_step_2),
                "is_b_eq_2": bool(it.is_b_eq_2),
                "u_gt_v": _extract_u_gt_v(it.query),
                "strict_exact": ok_strict,
                "format_ok": int(bool(res["format_ok"])),
                "legal": int(bool(res["legal"])),
                "a_exact": int(bool(sf.get("a_ok", False))),
                "b_exact": int(bool(sf.get("b_ok", False))),
                "matches_cf64_shift": bool(matches_cf64_shift),
            })
    finally:
        cache_intact = lru.verify_and_clear()

    n_items = len(records)
    return {
        "panel": "T12_INDEPENDENT_FREE_RUN",
        "n_items": n_items,
        "n_unique_roots": len({r["root_id"] for r in records}),
        "strict_exact": strict_cnt,
        "strict_exact_count": strict_cnt,
        "strict_exact_rate": strict_cnt / float(max(1, n_items)),
        "strict_source": "build_4view_sum_items_from_b2_roots:view_op==T12",
        "independent_of_cf64_evaluator": True,
        "shares_base_val64_b2_roots": True,
        "cf64_shift_match_count": cf64_shift_match_count,
        "cache_intact_all": cache_intact,
        "records": records,
    }


def _summarize_control_panel_hits(ev: dict[str, Any], *, count_key: str) -> dict[str, Any]:
    b1_hits = int(ev["B1"]["strict_roots"])
    ab_hits = int(ev["B_ABST"]["strict_roots"])
    b2_comp_hits = int(ev["B2"]["comp_strict_roots"])
    b2_jump_hits = int(ev["B2"]["jump_strict_roots"])
    b2_full_hits = int(ev["B2"]["strict_roots"])
    total_hits = b1_hits + ab_hits + b2_comp_hits + b2_jump_hits
    return {
        "mode": str(ev["mode"]),
        count_key: total_hits,
        "hit_count": total_hits,
        "b1_strict_roots": b1_hits,
        "b_abst_strict_roots": ab_hits,
        "b2_comp_strict_roots": b2_comp_hits,
        "b2_jump_strict_roots": b2_jump_hits,
        "b2_strict_roots": b2_full_hits,
        "ctrl_twin_identical_all": bool(ev["ctrl_twin_identical_all"]),
        "cache_intact_all": bool(ev["cache_intact_all"]),
        "panel_eval": ev,
    }


@torch.no_grad()
def evaluate_s22a_v2_1_val64_stress(
    bundle: S20HostBundle,
    val64_stress: dict[str, Any],
    *,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
    codec_name: str = "base352",
    suffix_version: str | None = None,
    use_prefix_cache: bool = True,
) -> dict[str, Any]:
    """Evaluate `a_s2_val64_stress` (0/5/10-offaxis/20 dB) reporting overall & per-slice `B2_comp_strict_roots`."""
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    lru = _S22AV2CodecParentLRU(
        max_entries=(8 if bundle.device.type == "cuda" else 16),
        codec_name=eff_codec,
        use_prefix_cache=use_prefix_cache,
    )
    slice_map: dict[str, str] = dict(val64_stress.get("slice_by_root_id", {}))
    per_slice: dict[str, dict[str, int]] = defaultdict(lambda: {"n_roots": 0, "comp_strict_roots": 0})
    total_roots = 0
    total_comp_strict = 0
    try:
        for r in val64_stress["B2"]:
            pg = r.pages_by_tag["CLEAN"]
            st_c, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(pg, mode=mode))
            parent = lru.get_or_prefill(bundle, st_c, gate_mode=gate_mode, page_hash=page_sha256(pg))
            q_c1 = _with_suffix_version(r.queries_by_page["CLEAN"][1], eff_suffix)
            q_c2 = _with_suffix_version(r.queries_by_page["CLEAN"][2], eff_suffix)
            r1 = _eval_free_run_query(bundle, parent, q_c1)
            r2 = _eval_free_run_query(bundle, parent, q_c2)
            ok = int(bool(r1["strict_correct"]) and bool(r2["strict_correct"]))
            sname = slice_map.get(r.root_id, "unknown")
            per_slice[sname]["n_roots"] += 1
            per_slice[sname]["comp_strict_roots"] += ok
            total_roots += 1
            total_comp_strict += ok
    finally:
        cache_intact = lru.verify_and_clear()
    hol_smoke = per_slice.get("hol_a_10db_33p54deg_hetero", {"n_roots": 0, "comp_strict_roots": 0})
    gate_min_total = int(math.ceil(0.90625 * total_roots)) if total_roots >= 64 else total_roots
    gate_min_hol = int(math.ceil(0.875 * hol_smoke["n_roots"])) if hol_smoke["n_roots"] >= 16 else hol_smoke["n_roots"]
    return {
        "panel": "A_S2_VAL64_STRESS",
        "split": str(val64_stress.get("split", "a_s2_val64_stress")),
        "is_promotion_gate": False,
        "evaluation_role": "DIAGNOSTIC_STRESS_TELEMETRY_ONLY_NOT_TRAINING_PROMOTION_GATE",
        "n_roots": total_roots,
        "comp_strict_roots": total_comp_strict,
        S22A_V2_OFFICIAL_ROOT_GATE_METRIC: total_comp_strict,
        "per_slice": {k: dict(v) for k, v in sorted(per_slice.items())},
        "gate_thresholds": {"total_min": gate_min_total, "hol_a_smoke_min": gate_min_hol},
        "passed_stress_gate": bool(
            total_comp_strict >= gate_min_total and hol_smoke["comp_strict_roots"] >= gate_min_hol
        ),
        "cache_intact_all": cache_intact,
    }


@torch.no_grad()
def evaluate_s22a_v2_b2_nondeg64(
    bundle: S20HostBundle,
    roots: Sequence[S22AB2NonDegRoot],
    *,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
    codec_name: str = "base352",
    suffix_version: str | None = None,
    use_prefix_cache: bool = True,
) -> dict[str, Any]:
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    lru = _S22AV2CodecParentLRU(
        max_entries=(8 if bundle.device.type == "cuda" else 16),
        codec_name=eff_codec,
        use_prefix_cache=use_prefix_cache,
    )
    root_strict = 0
    try:
        for r in roots:
            st_c, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(r.page, mode=mode))
            parent = lru.get_or_prefill(bundle, st_c, gate_mode=gate_mode, page_hash=page_sha256(r.page))
            r1 = _eval_free_run_query(bundle, parent, _with_suffix_version(r.queries[0], eff_suffix))
            r2 = _eval_free_run_query(bundle, parent, _with_suffix_version(r.queries[1], eff_suffix))
            root_strict += int(bool(r1["strict_correct"]) and bool(r2["strict_correct"]))
    finally:
        cache_intact = lru.verify_and_clear()
    return {
        "panel": "B2_NONDEG64",
        "n_roots": len(roots),
        "strict_roots_both_queries": root_strict,
        "cache_intact_all": cache_intact,
    }


@torch.no_grad()
def _evaluate_s22a_v2_pair_metrics(
    bundle: S20HostBundle,
    pair_roots: Sequence[S22APairRoot],
    *,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    mode: S20Mode = "full",
    codec_name: str = "base352",
    suffix_version: str | None = None,
    use_prefix_cache: bool = True,
) -> dict[str, Any]:
    """Codec-aware paired anti-shortcut evaluator matching `evaluate_s22a_pair_metrics`."""
    from research.stage22_codecs_v2 import S22V2_SUFFIX_V1_SPEC_ID

    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    if eff_codec == "base352" and eff_suffix == S22V2_SUFFIX_V1_SPEC_ID and use_prefix_cache:
        from research.stage22_host_1a.train_eval_s22a import evaluate_s22a_pair_metrics

        return evaluate_s22a_pair_metrics(bundle, pair_roots, gate_mode=gate_mode, mode=mode)
    lru = _S22AV2CodecParentLRU(
        max_entries=(8 if bundle.device.type == "cuda" else 16),
        codec_name=eff_codec,
        use_prefix_cache=use_prefix_cache,
    )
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
            qa = _with_suffix_version(pr.query_a, eff_suffix)
            qb = _with_suffix_version(pr.query_b, eff_suffix)
            ra = _eval_free_run_query(bundle, pa, qa)
            rb = _eval_free_run_query(bundle, pb, qb)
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
def run_s22a_v2_anti_shortcut_audit(
    bundle: S20HostBundle,
    pair_roots: Sequence[S22APairRoot],
    *,
    ref_bypass_snapshots: Sequence[dict[str, Any]],
    tail16_single_ans: float,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    codec_name: str = "base352",
    suffix_version: str | None = None,
    use_prefix_cache: bool = True,
) -> dict[str, Any]:
    """Run paired anti-shortcut audit + POWER_68 + NULL_68 + bypass == 0.0 for `A-S1 v2`."""
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    full_m = _evaluate_s22a_v2_pair_metrics(bundle, pair_roots, gate_mode=gate_mode, mode="full", codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache)
    pow_m = _evaluate_s22a_v2_pair_metrics(bundle, pair_roots, gate_mode=gate_mode, mode="power_68", codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache)
    null_m = _evaluate_s22a_v2_pair_metrics(bundle, pair_roots, gate_mode=gate_mode, mode="null_68", codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache)
    side0_records = full_m.pop("_side0_records")
    pow_m.pop("_side0_records", None)
    null_m.pop("_side0_records", None)

    lru = _S22AV2CodecParentLRU(
        max_entries=(8 if bundle.device.type == "cuda" else 16),
        codec_name=eff_codec,
        use_prefix_cache=use_prefix_cache,
    )
    buckets: dict[tuple[str, int, float], list[tuple[S22APairRoot, dict[str, Any], QuantizedOperatorState]]] = defaultdict(list)
    for pr, res0 in side0_records:
        st0, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(pr.page_a, mode="full"))
        buckets[(pr.query_a.task_type, int(pr.num_slots), round(float(pr.snr_db), 1))].append((pr, res0, st0))

    shuf_checked = shuf_orig_ok = shuf_acc_ok = shuf_same_pred = 0
    try:
        for items in buckets.values():
            m = len(items)
            if m < 2:
                continue
            for i in range(m):
                pr_i, res_i, _ = items[i]
                pr_j, _, st_j = items[(i + 1) % m]
                p_sw = lru.get_or_prefill(bundle, st_j, gate_mode=gate_mode, page_hash=page_sha256(pr_j.page_a))
                res_sw = _eval_free_run_query(bundle, p_sw, _with_suffix_version(pr_i.query_a, eff_suffix))
                shuf_checked += 1
                shuf_orig_ok += int(bool(res_i["strict_correct"]))
                shuf_acc_ok += int(bool(res_sw["strict_correct"]))
                shuf_same_pred += int(res_sw["raw_gen_ids"] == res_i["raw_gen_ids"])
    finally:
        lru_intact = lru.verify_and_clear()

    bypass_res = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass_snapshots
    )
    shuf_orig = shuf_orig_ok / float(max(1, shuf_checked))
    shuf_acc = shuf_acc_ok / float(max(1, shuf_checked))
    audit = {
        "full_pair_metrics": full_m,
        "strict_pair_acc": full_m["strict_pair_acc"],
        "gold_logit_delta": full_m["gold_logit_delta"],
        "tail16_single_ans": float(tail16_single_ans),
        "matched_signal_shuffle": {
            "n_checked": shuf_checked,
            "orig_side0_acc": shuf_orig,
            "shuffled_acc": shuf_acc,
            "signal_causal_drop": shuf_orig - shuf_acc,
            "same_pred_despite_shuffle_rate": shuf_same_pred / float(max(1, shuf_checked)),
        },
        "POWER_68": {
            "strict_pair_count": pow_m["strict_pair_count"],
            "ctrl_twin_identical_all": pow_m["ctrl_twin_identical_all"],
        },
        "NULL_68": {
            "strict_pair_count": null_m["strict_pair_count"],
            "ctrl_twin_identical_all": null_m["ctrl_twin_identical_all"],
        },
        "deceptive_text_bypass": bypass_res,
        "cache_intact_all": bool(full_m["cache_intact_all"] and pow_m["cache_intact_all"] and null_m["cache_intact_all"] and lru_intact),
    }
    audit["gate_verdict"] = evaluate_a_s1_gate_v2(audit)
    return audit


# ---------------------------------------------------------------------------
# 8. CLI Runner (`preflight`, `smoke`, `run_a_s1`, `run_a_d0r`, `run_a_s2`, `eval_val64`, `eval_public`)
# ---------------------------------------------------------------------------

def _move_optimizer_state_to_device(optimizer: torch.optim.Optimizer, device: torch.device) -> None:
    for st in optimizer.state.values():
        for k, v in list(st.items()):
            if torch.is_tensor(v):
                st[k] = v.to(device=device)


def _train_loop_with_ckpt(
    *,
    bundle: S20HostBundle,
    batches: Sequence[Sequence[S22APairRoot]],
    cfg: S22AV2TrainConfig,
    stage: StageV2Name,
    out_dir: Path,
    mock: bool,
    init_seed: int,
    eos_id: int,
    resume_path: Path | None = None,
    source_ckpt_sha: str | None = None,
    s_end_override: int | None = None,
    codec_name: str = "base352",
    suffix_version: str | None = None,
) -> tuple[list[dict[str, Any]], DynamicEMAFieldWeighter, WSDController, torch.optim.AdamW, str]:
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(
        codec_name, suffix_version if suffix_version is not None else cfg.suffix_version
    )
    total_steps = len(batches)
    opt = create_s22a_v2_optimizer(bundle.model, cfg, device_type=bundle.device.type)
    weighter = DynamicEMAFieldWeighter(
        decay=cfg.ema_decay, rebound_thresh=cfg.ema_rebound_thresh
    )
    wsd = WSDController(cfg, total_steps=total_steps, s_end=s_end_override)
    history: list[dict[str, Any]] = []
    start_step = 1

    if resume_path is not None:
        ck = load_verified_v2_checkpoint(
            resume_path, expected_stage=stage, expect_mock=mock,
            expected_config_fingerprint=cfg.fingerprint(), expected_codec_name=eff_codec,
        )
        load_s22a_v2_lora_weights(bundle.model, ck["lora_state"])
        if ck.get("optimizer_state") is not None:
            opt.load_state_dict(ck["optimizer_state"])
            _move_optimizer_state_to_device(opt, bundle.device)
        if ck.get("weighter_state") is not None:
            weighter.load_state_dict(ck["weighter_state"])
        if ck.get("wsd_state") is not None:
            wsd.load_state_dict(ck["wsd_state"])
        if ck.get("rng_torch_cpu") is not None:
            torch.set_rng_state(ck["rng_torch_cpu"])
        history = list(ck.get("history", ()))
        start_step = int(ck["step"]) + 1

    view_cache: dict[str, tuple[S22ATFViewSpec, S22ATFViewSpec]] = {}
    for step_idx in range(start_step, total_steps + 1):
        rec = run_s22a_v2_tf_train_step(
            bundle, batches[step_idx - 1], optimizer=opt, cfg=cfg,
            weighter=weighter, wsd=wsd, step_1based=step_idx, eos_id=eos_id,
            view_cache=view_cache, codec_name=eff_codec, suffix_version=eff_suffix,
        )
        history.append(rec)
        if step_idx % cfg.ckpt_every == 0 or step_idx == total_steps:
            ckpt_name = f"{stage}_step{step_idx:04d}.pt"
            save_verified_v2_checkpoint(
                out_dir / "checkpoints" / ckpt_name,
                model=bundle.model, stage=stage, step=step_idx, total_steps=total_steps,
                is_mock=mock, init_seed=init_seed, cfg=cfg,
                optimizer=opt, weighter=weighter, wsd=wsd, history=history,
                source_checkpoint_sha256=source_ckpt_sha, codec_name=eff_codec, suffix_version=eff_suffix,
            )

    final_path = out_dir / "checkpoints" / f"{stage}_final.pt"
    final_sha = save_verified_v2_checkpoint(
        final_path,
        model=bundle.model, stage=stage, step=total_steps, total_steps=total_steps,
        is_mock=mock, init_seed=init_seed, cfg=cfg,
        optimizer=opt, weighter=weighter, wsd=wsd, history=history,
        source_checkpoint_sha256=source_ckpt_sha, codec_name=eff_codec, suffix_version=eff_suffix,
    )
    return history, weighter, wsd, opt, final_sha


def cmd_preflight_v2(*, out_dir: Path, mock: bool = False) -> dict[str, Any]:
    t0 = time.monotonic()
    torch.manual_seed(S22A_V2_GLOBAL_TORCH_SEED)
    s1_n = 4 if mock else S22A_V2_S1_ROOTS_PER_TASK
    d0r_n = 2 if mock else S22A_V2_D0R_ROOTS_PER_PANEL
    s2_n = 192 if not mock else 6
    val_n = 4 if mock else 64
    dev_n = 4 if mock else 64
    nd_n = 4 if mock else 64

    s1_pools = build_s22a_v2_s1_pools("a_s1_fit", n_per_task=s1_n, verify_oracles=True)
    d0r_man = build_s22a_v2_d0r_manifest("a_d0r_fit", n_roots=d0r_n, random_z4_page_a=True, verify_oracles=True)
    s2_pools = build_s22a_v2_s2_pools("a_s2_fit", n_per_flow=s2_n, random_z4_page_a=True, verify_oracles=True)
    s2_v21_pools = build_s22a_v2_1_multisnr_offaxis_pools(
        codec_name="base352", split="a_s2_v2_1_fit", n_per_flow=s2_n, random_z4_page_a=True, verify_oracles=True
    )
    val64 = build_s22a_v2_s2_val64("a_s2_val64", n_roots=val_n, verify_oracles=True)
    val64_stress = build_s22a_v2_1_val64_stress("a_s2_val64_stress", n_roots=val_n, verify_oracles=True)
    dev64 = build_s22a_v2_dev_gate64("dev_gate64", n_roots=dev_n, verify_oracles=True)
    nd64 = build_s22a_v2_b2_nondeg64_panel("b2_nondeg64", n_roots=nd_n, verify_oracles=True)

    s1_cov = audit_s22a_s1_coverage(s1_pools)
    s2_bal = audit_s22a_v2_s2_balance(s2_pools)
    s2_v21_bal = audit_s22a_v2_s2_balance(s2_v21_pools)
    nd_aud = audit_b2_nondeg64_invariants(nd64)
    iso = audit_s22a_v2_isolation({
        **{f"s1_{k}": v for k, v in s1_pools.items()},
        **{f"s2_{k}": v for k, v in s2_pools.items()},
        **{f"s2_v21_{k}": v for k, v in s2_v21_pools.items()},
        "d0r_B1": d0r_man["eval_panels"]["B1"],
        "d0r_AB": d0r_man["eval_panels"]["B_ABST"],
        "d0r_B2": d0r_man["eval_panels"]["B2"],
        "val64_B1": val64["B1"], "val64_AB": val64["B_ABST"], "val64_B2": val64["B2"],
        "val64_stress_B2": val64_stress["B2"],
        "dev64_B1": dev64["B1"], "dev64_AB": dev64["B_ABST"], "dev64_B2": dev64["B2"],
        "b2_nondeg64": nd64,
    })
    passed = bool(
        (mock or s1_cov["passed"])
        and d0r_man["b2_comp_entropy_audit"]["passed"]
        and (mock or (s2_bal["passed"] and s2_v21_bal["passed"]))
        and nd_aud["passed"]
        and iso["passed"]
    )
    receipt = {
        "spec_id": S22A_V2_SPEC_ID,
        "domain_prefix": S22A_V2_DOMAIN_PREFIX,
        "v2_1_domain_prefix": S22A_V2_1_DOMAIN_PREFIX,
        "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
        "stage": "preflight",
        "status": "PASS" if passed else "FAIL",
        "is_mock": bool(mock),
        "wall_seconds": round(time.monotonic() - t0, 3),
        "d0r_b2_comp_entropy": d0r_man["b2_comp_entropy_audit"],
        "s2_balance": s2_bal,
        "s2_v2_1_balance": s2_v21_bal,
        "b2_nondeg64_audit": nd_aud,
        "isolation_audit": iso,
        "wsd_vs_cosine256_lr_mass": compare_wsd_vs_cosine256_lr_mass(),
    }
    write_json_lf_v2(out_dir / "preflight_v2_receipt.json", receipt)
    if not passed:
        raise RuntimeError("Stage 22A V2 preflight failed!")
    return receipt


def cmd_run_a_s1_v2(
    *, out_dir: Path, device: str = "cpu", dtype_str: str = "float32", mock: bool = True,
    ckpt_every: int | None = None, resume: Path | None = None,
    run_seed: int | None = None, codec_name: str = "base352",
    suffix_version: str | None = None, micro_batch_size: int | None = None,
    q_gate_mode: QGateMode | None = None, use_prefix_cache: bool = True,
) -> dict[str, Any]:
    if mock and device.startswith("cuda"):
        raise RuntimeError("--mock is strictly CPU-only and forbidden with CUDA")
    t0 = time.monotonic()
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    resolved_q_mode, eff_p0_act, eff_iso_q = resolve_q_gate_mode(q_gate_mode=q_gate_mode)
    eff_seed = int(run_seed) if run_seed is not None else S22A_V2_INIT_SEEDS["a_s1"]
    eff_mb = int(micro_batch_size) if micro_batch_size is not None else 4
    torch.manual_seed(eff_seed)
    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    frozen_before = _base_frozen_weights_sha256_v2(bundle.model)
    lora_aud = inject_s22a_v2_lora(
        bundle.model, init_seed=eff_seed, p0_act_active_q_only=eff_p0_act,
        isolate_q_gate=eff_iso_q, q_gate_mode=resolved_q_mode,
    )
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    n_per_task = 4 if mock else S22A_V2_S1_ROOTS_PER_TASK
    val_n = 2 if mock else 8
    epochs = S22A_V2_S1_EPOCHS
    s1_pools = build_s22a_v2_s1_pools("a_s1_fit", n_per_task=n_per_task, verify_oracles=True)
    batches = build_s22a_v2_s1_step_batches(s1_pools, split="a_s1_fit", epochs=epochs, pairs_per_step=S22A_V2_S1_PAIRS_PER_STEP)
    eff_ckpt = int(ckpt_every) if ckpt_every is not None else (2 if mock else 32)
    cfg = S22AV2TrainConfig(
        stage_name="a_s1", warmup_steps=(2 if mock else S22A_V2_WARMUP_STEPS),
        wsd_total_steps=len(batches), wsd_s_end=max(2, int(round(len(batches) * 0.8))),
        ckpt_every=eff_ckpt, cos_ab_every=(2 if mock else 16), micro_batch_size=eff_mb,
        p0_act_active_q_only=eff_p0_act, isolate_q_gate=eff_iso_q, q_gate_mode=resolved_q_mode,
        suffix_version=eff_suffix,
    )

    history, _, _, _, final_sha = _train_loop_with_ckpt(
        bundle=bundle, batches=batches, cfg=cfg, stage="a_s1", out_dir=out_dir,
        mock=mock, init_seed=eff_seed, eos_id=eos_id, resume_path=resume,
        codec_name=eff_codec, suffix_version=eff_suffix,
    )
    tail = history[-min(16, len(history)) :]
    s_ans_vals = [float(r["loss_by_output_field"]["single_ans"]) for r in tail if r["loss_by_output_field"].get("single_ans") is not None]
    tail16_s_ans = sum(s_ans_vals) / float(max(1, len(s_ans_vals)))

    s1_val = build_s22a_v2_s1_pools("a_s1_val", n_per_task=val_n, verify_oracles=True)
    val_flat = [r for k in sorted(s1_val.keys()) for r in s1_val[k]]
    audit = run_s22a_v2_anti_shortcut_audit(
        bundle, val_flat, ref_bypass_snapshots=ref_bypass["snapshots"], tail16_single_ans=tail16_s_ans,
        codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache,
    )
    frozen_after = _base_frozen_weights_sha256_v2(bundle.model)
    if frozen_before != frozen_after:
        raise RuntimeError("Base frozen weights mutated during A-S1 v2!")

    receipt = {
        "spec_id": S22A_V2_SPEC_ID, "domain_prefix": S22A_V2_DOMAIN_PREFIX,
        "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
        "stage": "run_a_s1", "codec_name": eff_codec, "suffix_version": eff_suffix,
        "q_gate_mode": resolved_q_mode, "run_seed": eff_seed,
        "status": audit["gate_verdict"]["status"],
        "equivariance_status": audit["gate_verdict"]["equivariance_status"],
        "is_mock": bool(mock), "wall_seconds": round(time.monotonic() - t0, 3),
        "lora_audit": lora_aud, "checkpoint_relpath": "checkpoints/a_s1_final.pt",
        "checkpoint_lora_sha256": final_sha, "config": cfg.to_dict(),
        "frozen_weights_unchanged": True, "val_audit": audit, "history": history,
    }
    write_json_lf_v2(out_dir / "a_s1_v2_receipt.json", receipt)
    gc.collect()
    return receipt


def cmd_run_a_d0r_v2(
    *, out_dir: Path, device: str = "cpu", dtype_str: str = "float32", mock: bool = True,
    ckpt_every: int | None = None, resume: Path | None = None,
    run_seed: int | None = None, codec_name: str = "base352",
    suffix_version: str | None = None, micro_batch_size: int | None = None,
    q_gate_mode: QGateMode | None = None, use_prefix_cache: bool = True,
) -> dict[str, Any]:
    if mock and device.startswith("cuda"):
        raise RuntimeError("--mock is strictly CPU-only and forbidden with CUDA")
    t0 = time.monotonic()
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    resolved_q_mode, eff_p0_act, eff_iso_q = resolve_q_gate_mode(q_gate_mode=q_gate_mode)
    eff_seed = int(run_seed) if run_seed is not None else S22A_V2_INIT_SEEDS["a_d0r"]
    eff_mb = int(micro_batch_size) if micro_batch_size is not None else 4
    stage_tag = f"D0R_s{eff_seed}" if run_seed is not None else "D0R"
    torch.manual_seed(eff_seed)
    s1_ckpt_path = out_dir / "checkpoints" / "a_s1_final.pt"
    s1_ckpt = load_verified_v2_checkpoint(
        s1_ckpt_path, expected_stage="a_s1", expect_mock=mock, expected_codec_name=eff_codec
    )

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s22a_v2_lora(
        bundle.model, init_seed=eff_seed, p0_act_active_q_only=eff_p0_act,
        isolate_q_gate=eff_iso_q, q_gate_mode=resolved_q_mode,
    )
    load_s22a_v2_lora_weights(bundle.model, s1_ckpt["lora_state"])
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    d0r_n = 2 if mock else S22A_V2_D0R_ROOTS_PER_PANEL
    total_steps = 4 if mock else S22A_V2_D0R_TOTAL_STEPS
    man = build_s22a_v2_d0r_manifest("a_d0r_fit", n_roots=d0r_n, random_z4_page_a=True, verify_oracles=True)
    batches = build_s22a_v2_four_flow_step_batches(
        man["train_pools"], split="a_d0r_fit", stage_tag=stage_tag, total_steps=total_steps,
        resample_page_a_z4_per_epoch=True,
    )
    eff_ckpt = int(ckpt_every) if ckpt_every is not None else (2 if mock else 32)
    cfg = S22AV2TrainConfig(
        stage_name="a_d0r", warmup_steps=(2 if mock else S22A_V2_WARMUP_STEPS),
        wsd_total_steps=total_steps, wsd_s_end=max(2, int(round(total_steps * 0.8))),
        ckpt_every=eff_ckpt, cos_ab_every=(2 if mock else 16), micro_batch_size=eff_mb,
        p0_act_active_q_only=eff_p0_act, isolate_q_gate=eff_iso_q, q_gate_mode=resolved_q_mode,
        suffix_version=eff_suffix,
    )

    history, _, _, _, final_sha = _train_loop_with_ckpt(
        bundle=bundle, batches=batches, cfg=cfg, stage="a_d0r", out_dir=out_dir,
        mock=mock, init_seed=eff_seed, eos_id=eos_id,
        resume_path=resume, source_ckpt_sha=s1_ckpt["lora_sha256"],
        codec_name=eff_codec, suffix_version=eff_suffix,
    )
    ev_full = evaluate_s22a_v2_main_panels(bundle, b1_roots=man["eval_panels"]["B1"], ab_roots=man["eval_panels"]["B_ABST"], b2_roots=man["eval_panels"]["B2"], include_cf64=False, codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache)
    ev_p68 = evaluate_s22a_v2_main_panels(bundle, b1_roots=man["eval_panels"]["B1"], ab_roots=man["eval_panels"]["B_ABST"], b2_roots=man["eval_panels"]["B2"], mode="power_68", include_cf64=False, codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache)
    ev_n68 = evaluate_s22a_v2_main_panels(bundle, b1_roots=man["eval_panels"]["B1"], ab_roots=man["eval_panels"]["B_ABST"], b2_roots=man["eval_panels"]["B2"], mode="null_68", include_cf64=False, codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache)
    pv_diag = evaluate_s22a_v2_per_view_ce(bundle, man["eval_4view_sum_items"] + man["forced_b2_sum_items"], micro_batch_size=eff_mb, codec_name=eff_codec, suffix_version=eff_suffix)
    sum_items = [(r.pages_by_tag["CLEAN"], r.queries_by_page["CLEAN"][1]) for r in man["eval_panels"]["B2"]]
    clamp_5 = evaluate_s22a_v2_5replay_clamp(bundle, sum_items, codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache)
    bypass_after = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"])

    verdict = classify_a_d0r_stop_status_v2(
        b1_strict=ev_full["B1"]["strict_roots"], b1_n=ev_full["B1"]["n_roots"], b1_legal_rate=ev_full["B1"]["legal_rate"],
        ab_strict=ev_full["B_ABST"]["strict_roots"], ab_n=ev_full["B_ABST"]["n_roots"], ab_legal_rate=ev_full["B_ABST"]["legal_rate"],
        b2_strict=ev_full["B2"]["strict_roots"], b2_jump_strict=ev_full["B2"]["jump_strict_roots"],
        b2_comp_strict=ev_full["B2"]["comp_strict_roots"], b2_n=ev_full["B2"]["n_roots"],
        b2_jump_legal_rate=ev_full["B2"]["jump_legal_rate"],
        field_diag=ev_full["b2_comp_field_diagnostics_only"],
        impl_checks={
            "nonfinite_grad_count": sum(int(r.get("nonfinite_grad_count", 0)) for r in history),
            "cache_intact_all": bool(ev_full["cache_intact_all"] and clamp_5["cache_intact_all"]),
            "bypass_passed": bypass_after["passed"],
            "d0r_weights_migrated": False,
            "teacher_forcing": True,
            "power_68_count": _summarize_control_panel_hits(ev_p68, count_key="power_68_count")["hit_count"],
            "null_68_count": _summarize_control_panel_hits(ev_n68, count_key="null_68_count")["hit_count"],
        },
        per_view_diag=pv_diag, clamp_5replay=clamp_5,
        pass_thresh=(0 if mock else S22A_V2_D0R_PASS_THRESH),
    )
    receipt = {
        "spec_id": S22A_V2_SPEC_ID, "domain_prefix": S22A_V2_DOMAIN_PREFIX,
        "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
        "stage": "run_a_d0r", "codec_name": eff_codec, "suffix_version": eff_suffix,
        "q_gate_mode": resolved_q_mode, "run_seed": eff_seed, "stage_tag": stage_tag,
        "status": verdict["status"], "is_mock": bool(mock),
        "wall_seconds": round(time.monotonic() - t0, 3),
        "resumed_from_checkpoint": "checkpoints/a_s1_final.pt",
        "source_a_s1_lora_sha256": s1_ckpt["lora_sha256"],
        "d0r_weights_migrated": False,
        "checkpoint_relpath": "checkpoints/a_d0r_final.pt",
        "checkpoint_lora_sha256": final_sha,
        "verdict": verdict, "eval_full": ev_full, "per_view_ce": pv_diag,
        "clamp_5replay": {k: v for k, v in clamp_5.items() if k != "records"},
        "deceptive_text_bypass": bypass_after, "history": history,
    }
    write_json_lf_v2(out_dir / "a_d0r_v2_receipt.json", receipt)
    gc.collect()
    return receipt


def cmd_run_a_s2_v2(
    *, out_dir: Path, device: str = "cpu", dtype_str: str = "float32", mock: bool = True,
    source_ckpt: Path | None = None, ckpt_every: int | None = None, resume: Path | None = None,
    run_seed: int | None = None, codec_name: str = "base352",
    suffix_version: str | None = None, micro_batch_size: int | None = None,
    curriculum_mode: CurriculumMode = S22A_V2_1_DEFAULT_CURRICULUM,
    delta_domain: DeltaDomain = "fin4",
    snr_range_db: tuple[float, float] = (0.0, 20.0),
    amp_range: tuple[float, float] = (0.7, 2.2),
    off_axis_max_deg: float = S22A_V2_1_OFF_AXIS_MAX_DEG,
    q_gate_mode: QGateMode | None = None,
    use_prefix_cache: bool = True,
) -> dict[str, Any]:
    if mock and device.startswith("cuda"):
        raise RuntimeError("--mock is strictly CPU-only and forbidden with CUDA")
    if curriculum_mode not in S22A_V2_1_CURRICULUM_MODES:
        raise ValueError(
            f"Unknown curriculum_mode={curriculum_mode!r}; expected one of {S22A_V2_1_CURRICULUM_MODES}"
        )
    t0 = time.monotonic()
    eff_codec, eff_suffix = _resolve_codec_and_suffix_v2(codec_name, suffix_version)
    resolved_q_mode, eff_p0_act, eff_iso_q = resolve_q_gate_mode(q_gate_mode=q_gate_mode)
    eff_seed = int(run_seed) if run_seed is not None else S22A_V2_INIT_SEEDS["a_s2"]
    eff_mb = int(micro_batch_size) if micro_batch_size is not None else 4
    stage_tag = f"S2_s{eff_seed}" if run_seed is not None else "S2"
    torch.manual_seed(eff_seed)
    # STRICT ISOLATION: A-S2 resumes ONLY from A-S1, NEVER from A-D0R!
    s1_ckpt_path = source_ckpt if source_ckpt is not None else (out_dir / "checkpoints" / "a_s1_final.pt")
    s1_ckpt = load_verified_v2_checkpoint(
        s1_ckpt_path,
        expected_stage="a_s1",
        expect_mock=mock,
        forbid_stage="a_d0r",
        expected_codec_name=eff_codec,
    )

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s22a_v2_lora(
        bundle.model, init_seed=eff_seed, p0_act_active_q_only=eff_p0_act,
        isolate_q_gate=eff_iso_q, q_gate_mode=resolved_q_mode,
    )
    load_s22a_v2_lora_weights(bundle.model, s1_ckpt["lora_state"])
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    n_per_flow = 6 if mock else S22A_V2_S2_ROOTS_PER_FLOW
    total_steps = 4 if mock else S22A_V2_WSD_TOTAL_STEPS
    val_n = 2 if mock else 64
    val64 = build_s22a_v2_s2_val64("a_s2_val64", n_roots=val_n, verify_oracles=True)

    val64_stress: dict[str, Any] | None = None
    dev_manifest: dict[str, Any] | None = None
    dev_manifest_relpath: str | None = None
    if curriculum_mode == "v2_1_multisnr_offaxis":
        train_split = "a_s2_v2_1_fit"
        s2_pools = build_s22a_v2_1_multisnr_offaxis_pools(
            codec_name=eff_codec,
            split=train_split,
            domain_prefix=S22A_V2_1_DOMAIN_PREFIX,
            n_per_flow=n_per_flow,
            snr_range_db=snr_range_db,
            amp_range=amp_range,
            off_axis_max_deg=off_axis_max_deg,
            delta_domain=delta_domain,
            random_z4_page_a=True,
            verify_oracles=True,
        )
        val64_stress = build_s22a_v2_1_val64_stress(
            split="a_s2_val64_stress",
            n_roots=(4 if mock else 64),
            domain_prefix=S22A_V2_1_DOMAIN_PREFIX,
            delta_domain=delta_domain,
            verify_oracles=True,
        )
        iso_check = audit_s22a_v2_isolation({
            **{f"train_{k}": v for k, v in s2_pools.items()},
            "val64_B1": val64["B1"], "val64_AB": val64["B_ABST"], "val64_B2": val64["B2"],
            "val64_stress_B2": val64_stress["B2"],
        })
        if not iso_check["passed"]:
            raise RuntimeError(f"A-S2-v2.1 train/val split isolation violation: {iso_check}")
        dev_manifest = build_a_s2_v2_1_dev_manifest(
            s2_pools,
            split=train_split,
            domain_prefix=S22A_V2_1_DOMAIN_PREFIX,
            codec_name=eff_codec,
            suffix_version=eff_suffix,
            val64_stress=val64_stress,
        )
        dev_manifest_relpath = "a_s2_v2_1_dev_manifest.json"
        write_json_lf_v2(out_dir / dev_manifest_relpath, dev_manifest)
    else:
        train_split = "a_s2_fit"
        s2_pools = build_s22a_v2_s2_pools(
            train_split, n_per_flow=n_per_flow, delta_domain=delta_domain,
            random_z4_page_a=True, verify_oracles=True,
        )

    batches = build_s22a_v2_four_flow_step_batches(
        s2_pools, split=train_split, stage_tag=stage_tag, total_steps=total_steps,
        resample_page_a_z4_per_epoch=True,
    )
    eff_ckpt = int(ckpt_every) if ckpt_every is not None else (2 if mock else 32)
    cfg = S22AV2TrainConfig(
        stage_name="a_s2",
        warmup_steps=(2 if mock else S22A_V2_WARMUP_STEPS),
        wsd_total_steps=total_steps,
        wsd_s_end=(2 if mock else S22A_V2_WSD_S_END),
        ckpt_every=eff_ckpt,
        cos_ab_every=(2 if mock else 16),
        micro_batch_size=eff_mb,
        p0_act_active_q_only=eff_p0_act,
        isolate_q_gate=eff_iso_q,
        q_gate_mode=resolved_q_mode,
        curriculum_mode=curriculum_mode,
        delta_domain=delta_domain,
        off_axis_max_deg=off_axis_max_deg,
        suffix_version=eff_suffix,
    )

    history, _, _, _, final_sha = _train_loop_with_ckpt(
        bundle=bundle, batches=batches, cfg=cfg, stage="a_s2", out_dir=out_dir,
        mock=mock, init_seed=eff_seed, eos_id=eos_id,
        resume_path=resume, source_ckpt_sha=s1_ckpt["lora_sha256"],
        codec_name=eff_codec, suffix_version=eff_suffix,
    )
    val_ev = evaluate_s22a_v2_main_panels(bundle, b1_roots=val64["B1"], ab_roots=val64["B_ABST"], b2_roots=val64["B2"], include_cf64=True, codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache)
    val_stress_ev = (
        evaluate_s22a_v2_1_val64_stress(
            bundle, val64_stress, codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache
        )
        if val64_stress is not None
        else None
    )
    t12_ev = evaluate_s22a_v2_independent_t12(
        bundle,
        val64["B2"],
        split="a_s2_val64",
        max_items=(4 if mock else 16),
        one_per_root=(not mock),
        codec_name=eff_codec,
        suffix_version=eff_suffix,
        use_prefix_cache=use_prefix_cache,
    )
    ev_p68 = evaluate_s22a_v2_main_panels(bundle, b1_roots=val64["B1"], ab_roots=val64["B_ABST"], b2_roots=val64["B2"], mode="power_68", include_cf64=False, codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache)
    ev_n68 = evaluate_s22a_v2_main_panels(bundle, b1_roots=val64["B1"], ab_roots=val64["B_ABST"], b2_roots=val64["B2"], mode="null_68", include_cf64=False, codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache)
    p68_eval = _summarize_control_panel_hits(ev_p68, count_key="power_68_count")
    n68_eval = _summarize_control_panel_hits(ev_n68, count_key="null_68_count")
    p68_count = int(p68_eval["power_68_count"])
    n68_count = int(n68_eval["null_68_count"])

    field_diag = val_ev["b2_comp_field_diagnostics_only"]
    a_exact_val = field_diag["A_exact"]
    u_gt_v_n_val = int(field_diag["u_gt_v_n"])
    u_gt_v_err_a_val = field_diag["u_gt_v_err_a"]

    nd64 = build_s22a_v2_b2_nondeg64_panel("b2_nondeg64", n_roots=(4 if mock else 64), verify_oracles=True)
    nd_ev = evaluate_s22a_v2_b2_nondeg64(bundle, nd64, codec_name=eff_codec, suffix_version=eff_suffix, use_prefix_cache=use_prefix_cache)
    a_s2_gate = evaluate_a_s2_gate_v2(
        b2_comp_strict=int(val_ev["B2"]["comp_strict_roots"]),
        cf64_strict=int(val_ev["CF64"]["strict_roots"]),
        nondeg64_strict=int(nd_ev["strict_roots_both_queries"]),
        t12_strict=int(t12_ev["strict_exact"]),
        power_68_count=p68_count,
        null_68_count=n68_count,
        b2_n=int(val_ev["B2"]["n_roots"]),
        t12_n=int(t12_ev["n_items"]),
        nondeg64_n=int(nd_ev["n_roots"]),
    )
    bypass_after = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"])
    integrity_ok = bool(
        bypass_after["passed"]
        and val_ev["cache_intact_all"]
        and (val_stress_ev is None or val_stress_ev["cache_intact_all"])
        and nd_ev["cache_intact_all"]
        and t12_ev["cache_intact_all"]
        and p68_eval["cache_intact_all"]
        and n68_eval["cache_intact_all"]
        and p68_eval["ctrl_twin_identical_all"]
        and n68_eval["ctrl_twin_identical_all"]
    )
    if not integrity_ok:
        status = "FAIL"
    elif mock:
        status = "PASS"
    else:
        status = str(a_s2_gate["status"])
    receipt = {
        "spec_id": S22A_V2_SPEC_ID, "domain_prefix": S22A_V2_DOMAIN_PREFIX,
        "train_domain_prefix": (S22A_V2_1_DOMAIN_PREFIX if curriculum_mode == "v2_1_multisnr_offaxis" else S22A_V2_DOMAIN_PREFIX),
        "official_root_gate_metric": S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
        "stage": "run_a_s2", "codec_name": eff_codec, "suffix_version": eff_suffix,
        "curriculum_mode": curriculum_mode, "delta_domain": delta_domain,
        "q_gate_mode": resolved_q_mode, "use_prefix_cache": bool(use_prefix_cache),
        "run_seed": eff_seed, "stage_tag": stage_tag,
        "status": status,
        "is_mock": bool(mock), "wall_seconds": round(time.monotonic() - t0, 3),
        "resumed_from_checkpoint": s1_ckpt_path.name,
        "source_a_s1_lora_sha256": s1_ckpt["lora_sha256"],
        "d0r_weights_migrated": False,
        "checkpoint_relpath": "checkpoints/a_s2_final.pt",
        "checkpoint_lora_sha256": final_sha,
        "dev_manifest_relpath": dev_manifest_relpath,
        "dev_manifest_sha256": (dev_manifest["manifest_sha256"] if dev_manifest is not None else None),
        "a_exact": a_exact_val,
        "u_gt_v_n": u_gt_v_n_val,
        "u_gt_v_err_a": u_gt_v_err_a_val,
        "power_68_count": p68_count,
        "null_68_count": n68_count,
        "a_s2_val64_eval": val_ev,
        "a_s2_val64_stress_eval": val_stress_ev,
        "b2_nondeg64_eval": nd_ev,
        "t12_independent_eval": t12_ev,
        "power_68_eval": p68_eval,
        "null_68_eval": n68_eval,
        "a_s2_gate_verdict": a_s2_gate,
        "deceptive_text_bypass": bypass_after, "history": history,
    }
    write_json_lf_v2(out_dir / "a_s2_v2_receipt.json", receipt)
    gc.collect()
    return receipt


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Stage 22A Track 1A Stack v2 Pure-TF Runner")
    sub = parser.add_subparsers(dest="cmd", required=True)
    for name in ("preflight", "run_a_s1", "run_a_d0r", "run_a_s2"):
        p = sub.add_parser(name)
        p.add_argument("--out-dir", type=Path, required=True)
        p.add_argument("--device", type=str, default="cpu")
        p.add_argument("--dtype", type=str, default="float32")
        p.add_argument("--mock", action="store_true")
        if name != "preflight":
            p.add_argument("--ckpt-every", type=int, default=32)
            p.add_argument("--resume", type=Path, default=None)
            p.add_argument("--codec-name", type=str, default="base352")
            p.add_argument("--suffix-version", type=str, default=None)
            p.add_argument("--micro-batch-size", type=int, default=None)
            p.add_argument("--run-seed", type=int, default=None)
            p.add_argument("--q-gate-mode", type=str, default=None, choices=tuple(Q_GATE_MODE_FLAGS.keys()))
            p.add_argument("--no-prefix-cache", action="store_true")
        if name == "run_a_s2":
            p.add_argument("--source-ckpt", type=Path, default=None)
            p.add_argument("--curriculum", type=str, default=S22A_V2_1_DEFAULT_CURRICULUM, choices=S22A_V2_1_CURRICULUM_MODES)
            p.add_argument("--delta-domain", type=str, default="fin4", choices=("fin4", "binary"))
            p.add_argument("--off-axis-max-deg", type=float, default=S22A_V2_1_OFF_AXIS_MAX_DEG)
    args = parser.parse_args(argv)
    if args.cmd == "preflight":
        cmd_preflight_v2(out_dir=args.out_dir, mock=args.mock)
    elif args.cmd == "run_a_s1":
        cmd_run_a_s1_v2(
            out_dir=args.out_dir, device=args.device, dtype_str=args.dtype, mock=args.mock,
            ckpt_every=args.ckpt_every, resume=args.resume, run_seed=args.run_seed,
            codec_name=args.codec_name, suffix_version=args.suffix_version,
            micro_batch_size=args.micro_batch_size, q_gate_mode=args.q_gate_mode,
            use_prefix_cache=(not args.no_prefix_cache),
        )
    elif args.cmd == "run_a_d0r":
        cmd_run_a_d0r_v2(
            out_dir=args.out_dir, device=args.device, dtype_str=args.dtype, mock=args.mock,
            ckpt_every=args.ckpt_every, resume=args.resume, run_seed=args.run_seed,
            codec_name=args.codec_name, suffix_version=args.suffix_version,
            micro_batch_size=args.micro_batch_size, q_gate_mode=args.q_gate_mode,
            use_prefix_cache=(not args.no_prefix_cache),
        )
    elif args.cmd == "run_a_s2":
        cmd_run_a_s2_v2(
            out_dir=args.out_dir, device=args.device, dtype_str=args.dtype, mock=args.mock,
            source_ckpt=args.source_ckpt, ckpt_every=args.ckpt_every, resume=args.resume,
            run_seed=args.run_seed, codec_name=args.codec_name, suffix_version=args.suffix_version,
            micro_batch_size=args.micro_batch_size, curriculum_mode=args.curriculum,
            delta_domain=args.delta_domain, off_axis_max_deg=args.off_axis_max_deg,
            q_gate_mode=args.q_gate_mode, use_prefix_cache=(not args.no_prefix_cache),
        )
    return 0


__all__ = [
    "CurriculumMode",
    "DynamicEMAFieldWeighter",
    "P0ActLoRALinear",
    "QGateMode",
    "Q_GATE_MODE_FLAGS",
    "S22AV2TrainConfig",
    "WSDController",
    "audit_s22a_v2_lora_whitelist",
    "build_s22a_v2_tf_view",
    "cap_and_sum_flow_grads",
    "classify_a_d0r_stop_status_v2",
    "cmd_preflight_v2",
    "cmd_run_a_d0r_v2",
    "cmd_run_a_s1_v2",
    "cmd_run_a_s2_v2",
    "collect_s22a_v2_lora_params",
    "compare_wsd_vs_cosine256_lr_mass",
    "compute_cos_ga_gb_from_sum_positions",
    "create_s22a_v2_optimizer",
    "evaluate_a_d0r_3seed_gate",
    "evaluate_a_s1_gate_v2",
    "evaluate_a_s2_gate_v2",
    "evaluate_s22a_v2_1_val64_stress",
    "evaluate_s22a_v2_5replay_clamp",
    "evaluate_s22a_v2_b2_nondeg64",
    "evaluate_s22a_v2_independent_t12",
    "evaluate_s22a_v2_main_panels",
    "evaluate_s22a_v2_per_view_ce",
    "evaluate_s22a_v2_sum_field_diagnostics",
    "fork_and_generate_sum_clamped_v2",
    "forward_s22a_v2_tf_logits_batched",
    "get_w2_for_stage",
    "inject_s22a_v2_lora",
    "load_s22a_v2_lora_weights",
    "load_verified_v2_checkpoint",
    "main",
    "normalized_w10_addr_weights",
    "platcos_lr_schedule",
    "reset_s22a_v2_lora_weights",
    "resolve_q_gate_mode",
    "rslora_scaling_v2",
    "run_s22a_v2_anti_shortcut_audit",
    "run_s22a_v2_tf_train_step",
    "save_verified_v2_checkpoint",
    "select_wsd_branch_blind",
    "snapshot_s22a_v2_lora_weights",
    "validate_q_gate_flags",
    "write_json_lf_v2",
    "wsd_lr_schedule",
]

if __name__ == "__main__":
    raise SystemExit(main())
