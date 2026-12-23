"""Stage 22C-v2 Track 1C-Conjugation Runner (`runner_1c_v2.py`).

Supports all 5 screening arms + conditional `C-Herm16`:
  - `c_qgate_bal` (`C-QGate-Bal`, `3.15M`, `isolate_q_gate=False`)
  - `m2_act` (`M2-act`, `4.88M`: `P0_act` + 8L FP32-fused SwiGLU `r=8`)
  - `m6_act` (`M6-act`, `4.92M`: `8L FA_act r=30`, `rsLoRA scaling=4.0/sqrt(r)`, `+0.67%`)
  - `c6_160_decoupled` (`C6-160-decoupled`, `2.62M + 80p` C4-equivariant orthogonal null baseline)
  - `c3_wsd_1024_wd` (`C3-WSD-1024-WD`, `wd=0.1`, `lr=5e-4`, `T=1024`, w/ s128 slingshot canary)
  - `c_herm16` (`C-Herm16`, `B-Cont-Fixed-Herm16`, 16 ordered pair rows, `22D <= 24D`)

Key upgrades over frozen Stage 22C v1:
  - Decoupled AdamW (`beta2=0.98`, `lora_clip=1.0`, `fe_clip in [0.25, 0.50]`, `wd_W=0`, `fused` on CUDA)
  - `WSD-80` LR schedule, cyclic option balance, space-padded `EMFF-S22A-SUFFIX-CANON-v1` aliases
  - `memory_safe_single_view=False` (2-graph pair-by-pair backward), `shared_lru=32`
  - FP32-fused SwiGLU `act_delta` eliminating BF16 +-3.91e-3 half-ULP deadzone
  - Split-locked `K=16` stratified `net=0` derangements + same-cache `u>v <-> v>u` flip
  - Full `per_root_predictions.jsonl` persistence (NO `_strip_raw_frames`)
  - Fixed `Reply:` full-depth `L0..L31` balanced probe (`256/128` real; scaled in `--mock`)
"""
from __future__ import annotations

import argparse
from collections import OrderedDict
import contextlib
from dataclasses import dataclass, replace
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import time
from types import SimpleNamespace
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F
from torch.utils.checkpoint import checkpoint as _torch_grad_ckpt

from research.stage20_rcg_rnd.data_s20 import (
    AT_CLASSES,
    QuantizedOperatorState,
    S20AtomicRoot,
    S20Mode,
    S20QuerySpec,
    _cyclic_left_shift_option_map,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    page_sha256,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    PrefilledParentRecord,
    S20HostBundle,
    S20MockTokenizer,
    _S20MockAttn,
    _extract_cache,
    _forward_accepts_cache_kw,
    _forward_accepts_logits_to_keep_kw,
    _locate_text_layers,
    build_causal_gate_mask,
    fork_and_generate_s20_strict,
    get_active_gate_state,
    load_s20_host_bundle,
    modality_gate_context,
    prefill_parent_page_s20,
    render_s20_chat_segments,
    resolve_primary_eos_id,
    verify_deceptive_text_native_bypass_s20,
    verify_parent_intact,
)
from research.stage20_rcg_rnd.losses_rollin_s20 import (
    S20CounterfactualPair,
    S20TrainViewSpec,
    encode_target_and_syntax_sets,
    weighted_view_ce,
)
from research.stage22_bcont_1c.data_s22c import (
    build_alias_equivariance_roots,
    build_option_remap_equivariance_roots,
    build_s22c_at_panel,
    build_s22c_b1_panel,
    build_s22c_ab_panel,
    build_s22c_b2_panel,
    build_s22c_dev32,
)

from . import (
    S22R2_ARM_SPECS,
    S22R2_BETA1,
    S22R2_BETA2,
    S22R2_CONFIRM_PER_CLASS,
    S22R2_CONFIRM_SPLIT_NAME,
    S22R2_DERANGEMENT_K,
    S22R2_DOMAIN_PREFIX,
    S22R2_EPS,
    S22R2_FE_CLIP_DEFAULT,
    S22R2_FE_CLIP_MAX,
    S22R2_FULL_ATTN_LAYERS,
    S22R2_HOST_HEAD_DIM,
    S22R2_HOST_HIDDEN_SIZE,
    S22R2_HOST_INTERMEDIATE_SIZE,
    S22R2_HOST_NUM_HEADS,
    S22R2_HOST_NUM_KV_HEADS,
    S22R2_LORA_CLIP,
    S22R2_LR_W_PEAK_DEFAULT,
    S22R2_M2_ACT_PARAMS,
    S22R2_M2_SWIGLU_RANK,
    S22R2_M6_ACT_PARAMS,
    S22R2_M6_FA_RANK,
    S22R2_MARGIN_TARGET,
    S22R2_MARGIN_WEIGHT,
    S22R2_P0_ACT_PARAMS,
    S22R2_QGATE_BAL_PARAMS,
    S22R2_RSLORA_ALPHA,
    S22R2_SHARED_LRU_SIZE,
    S22R2_SPEC_ID,
    S22R2_WARMUP_STEPS,
    S22R2_WD_W_LOCKED,
    S22R2_WSD_MIN_LR_FRAC,
    S22R2_WSD_STABLE_FRAC,
)
from .conjugation_gate_r2 import (
    bootstrap_ci_95,
    build_conjugation_flip_roots,
    build_locked_k16_derangements,
    build_stage22_r2_atomic_confirm128,
    compute_odd_parity_mcnemar,
    compute_pgf_null_suite,
    format_canon_v1_suffix,
    holm_bonferroni_adjust,
    summarize_confirm128_audit,
    write_per_root_predictions_jsonl,
)
from .frontend_1c_v2 import (
    S22R2BContFrontend,
    S22R2FrontendVariant,
    audit_anti_cheat_invariants_i1_i6,
)

_PLACEHOLDER_SUFFIX: str = "\n</iq_signal>\nBindings: Cedar = S0\nTask: JUMP\nA = CLEAN\nReply:"
_ORDERED_TARGETS: tuple[str, ...] = ("q_proj", "k_proj", "v_proj", "o_proj")


# ---------------------------------------------------------------------------
# Exact Qwen3.5-4B Active Parameter Accounting & H6 Flag Hygiene
# ---------------------------------------------------------------------------

def compute_qwen35_4b_active_param_counts() -> dict[str, Any]:
    """Closed-form verification of exact active unmasked LoRA params on `Qwen/Qwen3.5-4B`."""
    h = S22R2_HOST_HIDDEN_SIZE  # 2560
    inter = S22R2_HOST_INTERMEDIATE_SIZE  # 9216
    hd = S22R2_HOST_HEAD_DIM  # 256
    n_q = S22R2_HOST_NUM_HEADS  # 16
    n_kv = S22R2_HOST_NUM_KV_HEADS  # 4
    n_fa = len(S22R2_FULL_ATTN_LAYERS)  # 8

    q_act = n_q * hd  # 4096
    q_full = 2 * q_act  # 8192
    kv_dim = n_kv * hd  # 1024

    def _fa_layer(r: int, *, q_out: int) -> int:
        return r * ((h + q_out) + (h + kv_dim) + (h + kv_dim) + (q_act + h))

    def _swiglu_layer(r: int) -> int:
        return r * ((h + inter) + (h + inter) + (inter + h))

    p0_act = n_fa * _fa_layer(16, q_out=q_act)
    qgate_bal = n_fa * _fa_layer(16, q_out=q_full)
    m2_swiglu = n_fa * _swiglu_layer(S22R2_M2_SWIGLU_RANK)
    m2_act = p0_act + m2_swiglu
    m6_act = n_fa * _fa_layer(S22R2_M6_FA_RANK, q_out=q_act)
    ratio_m6_over_m2 = float(m6_act - m2_act) / float(m2_act)

    assert p0_act == S22R2_P0_ACT_PARAMS
    assert qgate_bal == S22R2_QGATE_BAL_PARAMS
    assert m2_act == S22R2_M2_ACT_PARAMS
    assert m6_act == S22R2_M6_ACT_PARAMS
    return {
        "P0_act": p0_act,
        "C-QGate-Bal": qgate_bal,
        "M2-act": m2_act,
        "M2-swiglu-delta": m2_swiglu,
        "M6-act": m6_act,
        "m6_minus_m2_rel_pct": 100.0 * ratio_m6_over_m2,
        "within_1pct": abs(ratio_m6_over_m2) <= 0.01,
    }


def validate_h6_lora_flags(*, compact_q_only: bool, isolate_q_gate: bool) -> None:
    """Enforce Harmonization Ruling H6: mutually exclusive `q_proj` gate flag hygiene."""
    if compact_q_only and not isolate_q_gate:
        raise ValueError(
            "H6 flag violation: compact_q_only=True requires isolate_q_gate=True "
            "(for C-QGate-Bal use compact_q_only=False, isolate_q_gate=False)."
        )


def compute_lora_scaling(rank: int, alpha: float, *, use_rslora: bool) -> float:
    """Exact rsLoRA scaling `alpha / sqrt(r)` (with locked `alpha=4.0`) vs standard `alpha / r`."""
    r = float(rank)
    if r <= 0.0:
        raise ValueError(f"rank must be > 0, got {rank}")
    if use_rslora:
        return float(alpha) / math.sqrt(r)
    return float(alpha) / r


# ---------------------------------------------------------------------------
# Lightweight SwiGLU Mock Host (`S22R2MockCausalLM`) for Full CPU E2E Tests
# ---------------------------------------------------------------------------

class _S22R2MockSwiGLUMLP(nn.Module):
    def __init__(self, hidden_size: int, intermediate_size: int) -> None:
        super().__init__()
        self.gate_proj = nn.Linear(hidden_size, intermediate_size, bias=False)
        self.up_proj = nn.Linear(hidden_size, intermediate_size, bias=False)
        self.down_proj = nn.Linear(intermediate_size, hidden_size, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.down_proj(F.silu(self.gate_proj(x)) * self.up_proj(x))


class _S22R2MockLayer(nn.Module):
    def __init__(self, hidden_size: int, intermediate_size: int, num_heads: int = 4) -> None:
        super().__init__()
        self.ln1 = nn.LayerNorm(hidden_size)
        self.self_attn = _S20MockAttn(hidden_size, num_heads=num_heads)
        self.ln2 = nn.LayerNorm(hidden_size)
        self.mlp = _S22R2MockSwiGLUMLP(hidden_size, intermediate_size)

    def forward(
        self,
        x: torch.Tensor,
        *,
        attention_mask: torch.Tensor,
        position_ids: torch.Tensor,
        past_kv: tuple[torch.Tensor, torch.Tensor] | None = None,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor]]:
        attn_out, new_kv = self.self_attn(
            self.ln1(x), attention_mask=attention_mask, position_ids=position_ids, past_kv=past_kv
        )
        x = x + attn_out
        x = x + self.mlp(self.ln2(x))
        return x, new_kv


class S22R2MockCausalLM(nn.Module):
    """Offline RoPE + interleaved gated-`q_proj` + SwiGLU MLP causal LM for CPU `--mock` E2E."""

    def __init__(
        self,
        hidden_size: int = 64,
        intermediate_size: int = 128,
        num_layers: int = 4,
        vocab_size: int = 256,
        seed: int = 22201,
    ) -> None:
        super().__init__()
        torch.manual_seed(int(seed))
        self.config = SimpleNamespace(
            hidden_size=int(hidden_size),
            intermediate_size=int(intermediate_size),
            num_hidden_layers=int(num_layers),
            num_attention_heads=4,
            head_dim=int(hidden_size) // 4,
            vocab_size=int(vocab_size),
            model_type="mock_qwen35_swiglu",
        )
        self.generation_config = SimpleNamespace(eos_token_id=6)
        self.embed_tokens = nn.Embedding(vocab_size, hidden_size)
        nn.init.normal_(self.embed_tokens.weight, mean=0.0, std=0.05)
        self.layers = nn.ModuleList(
            [_S22R2MockLayer(hidden_size, intermediate_size, num_heads=4) for _ in range(num_layers)]
        )
        self.norm = nn.LayerNorm(hidden_size)
        self.lm_head = nn.Linear(hidden_size, vocab_size, bias=False)
        self._gradient_checkpointing: bool = False
        self.last_logits_to_keep: int | None = None

    @property
    def is_gradient_checkpointing(self) -> bool:
        return bool(self._gradient_checkpointing)

    def gradient_checkpointing_enable(
        self,
        gradient_checkpointing_kwargs: dict[str, Any] | None = None,
    ) -> None:
        if gradient_checkpointing_kwargs is not None and gradient_checkpointing_kwargs.get("use_reentrant", False):
            raise ValueError("S22R2MockCausalLM requires non-reentrant checkpointing (use_reentrant=False)")
        self._gradient_checkpointing = True

    def gradient_checkpointing_disable(self) -> None:
        self._gradient_checkpointing = False

    def get_input_embeddings(self) -> nn.Embedding:
        return self.embed_tokens

    def forward(
        self,
        *,
        input_ids: torch.Tensor | None = None,
        inputs_embeds: torch.Tensor | None = None,
        attention_mask: torch.Tensor | None = None,
        position_ids: torch.Tensor | None = None,
        past_key_values: list[tuple[torch.Tensor, torch.Tensor]] | None = None,
        use_cache: bool = False,
        return_dict: bool = True,
        logits_to_keep: int = 0,
    ) -> SimpleNamespace:
        del return_dict
        self.last_logits_to_keep = int(logits_to_keep)
        if inputs_embeds is None:
            if input_ids is None:
                raise ValueError("Provide input_ids or inputs_embeds")
            inputs_embeds = self.embed_tokens(input_ids)
        bsz, seq_len, _ = inputs_embeds.shape
        offset = past_key_values[0][0].shape[2] if past_key_values is not None else 0
        if position_ids is None:
            position_ids = torch.arange(offset, offset + seq_len, device=inputs_embeds.device).unsqueeze(0).expand(bsz, -1)
        if attention_mask is None:
            attention_mask = torch.ones((bsz, offset + seq_len), dtype=torch.long, device=inputs_embeds.device)
        h = inputs_embeds
        next_past: list[tuple[torch.Tensor, torch.Tensor]] = []
        use_ckpt = bool(
            self._gradient_checkpointing
            and self.training
            and torch.is_grad_enabled()
            and past_key_values is None
            and not use_cache
        )
        for idx, layer in enumerate(self.layers):
            pkv = past_key_values[idx] if past_key_values is not None else None
            if use_ckpt:
                def _run_layer(h_in: torch.Tensor, _layer: nn.Module = layer) -> torch.Tensor:
                    h_out, _ = _layer(h_in, attention_mask=attention_mask, position_ids=position_ids, past_kv=None)
                    return h_out

                h = _torch_grad_ckpt(_run_layer, h, use_reentrant=False)
            else:
                h, nkv = layer(h, attention_mask=attention_mask, position_ids=position_ids, past_kv=pkv)
                if use_cache:
                    next_past.append(nkv)
        h_out = h[:, -int(logits_to_keep) :, :] if int(logits_to_keep) > 0 else h
        logits = self.lm_head(self.norm(h_out))
        return SimpleNamespace(logits=logits, past_key_values=next_past if use_cache else None)


def load_s22r2_host_bundle(
    *,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = True,
    hidden_size: int = 64,
    num_layers: int = 4,
) -> S20HostBundle:
    if mock:
        if str(device).startswith("cuda"):
            raise RuntimeError("--mock is strictly CPU-only and forbidden with CUDA")
        dt = torch.bfloat16 if dtype_str == "bfloat16" else torch.float32
        tok = S20MockTokenizer()
        model = S22R2MockCausalLM(
            hidden_size=hidden_size,
            intermediate_size=2 * hidden_size,
            num_layers=num_layers,
            vocab_size=256,
            seed=22201,
        ).to(device="cpu", dtype=dt)
        model.eval()
        for p in model.parameters():
            p.requires_grad_(False)
        return S20HostBundle(
            repo_id="mock/s22r2-qwen35-swiglu-cpu",
            revision="mock_v2",
            arch_name="S22R2MockCausalLM",
            model=model,
            tokenizer=tok,
            hidden_size=int(hidden_size),
            num_layers=int(num_layers),
            device=torch.device("cpu"),
            dtype=dt,
            is_mock=True,
        )
    return load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=False)


# ---------------------------------------------------------------------------
# Active-Only `P0_act` LoRA & FP32-Fused SwiGLU MLP Wrapper
# ---------------------------------------------------------------------------

class S22R2PrefixLatchedLoRALinear(nn.Module):
    """Prefix-latched FP32 LoRA with optional active-only `P0_act` `lora_B_q[q_act, r]` & `rsLoRA`."""

    def __init__(
        self,
        base_layer: nn.Linear,
        *,
        rank: int,
        alpha: float,
        use_rslora: bool = False,
        layer_idx: int = -1,
        proj_name: str = "",
        compact_q_only: bool = False,
        num_heads: int = 0,
        head_dim: int = 0,
        seed: int = 22100,
    ) -> None:
        super().__init__()
        self.base_layer = base_layer
        for p in self.base_layer.parameters():
            p.requires_grad_(False)
        self.in_features = int(base_layer.in_features)
        self.out_features = int(base_layer.out_features)
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.use_rslora = bool(use_rslora)
        self.scaling = compute_lora_scaling(self.rank, self.alpha, use_rslora=self.use_rslora)
        self.layer_idx = int(layer_idx)
        self.proj_name = str(proj_name)
        self.compact_q_only = bool(compact_q_only)
        self.num_heads = int(num_heads)
        self.head_dim = int(head_dim)

        if self.compact_q_only:
            if self.num_heads <= 0 or self.head_dim <= 0 or self.out_features != 2 * self.num_heads * self.head_dim:
                raise ValueError(f"Invalid compact_q_only geometry: out={self.out_features}, h={num_heads}, hd={head_dim}")
            b_out = self.num_heads * self.head_dim
        else:
            b_out = self.out_features

        dev = base_layer.weight.device
        gen = torch.Generator(device="cpu").manual_seed(int(seed))
        bound = 1.0 / math.sqrt(float(self.in_features))
        a_init = torch.empty((self.rank, self.in_features), dtype=torch.float32).uniform_(-bound, bound, generator=gen)
        b_init = torch.zeros((b_out, self.rank), dtype=torch.float32)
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
        x_fp32 = x.to(dtype=torch.float32)
        h = F.linear(x_fp32, self.lora_A)
        d_fp32 = F.linear(h, self.lora_B) * self.scaling
        if self.compact_q_only:
            d_view = d_fp32.view(*x.shape[:-1], self.num_heads, self.head_dim)
            d_full = torch.stack([d_view, torch.zeros_like(d_view)], dim=-2).reshape(*x.shape[:-1], self.out_features)
            delta = d_full.to(dtype=base_out.dtype)
        else:
            delta = d_fp32.to(dtype=base_out.dtype)
        if state.mode == "ungated":
            return base_out + delta
        g_bool = state.resolve_bool_mask(x)
        if g_bool is None:
            return base_out + delta
        return torch.where(g_bool, base_out + delta, base_out)


def fp32_fused_swiglu_delta(
    g0: torch.Tensor,
    u0: torch.Tensor,
    dg: torch.Tensor,
    du: torch.Tensor,
) -> torch.Tensor:
    """Exact FP32-fused SwiGLU activation delta:
      `F.silu(g0.float() + dg) * (u0.float() + du) - F.silu(g0.float()) * u0.float()`
    Eliminates BF16 half-ULP (`+-3.91e-3` at `|g0|=1`) deadzone on bilinear `dg * du` cross-terms!
    """
    g_f = g0.float()
    u_f = u0.float()
    dg_f = dg.float()
    du_f = du.float()
    return F.silu(g_f + dg_f) * (u_f + du_f) - F.silu(g_f) * u_f


def naive_bf16_swiglu_delta(
    g0: torch.Tensor,
    u0: torch.Tensor,
    dg: torch.Tensor,
    du: torch.Tensor,
) -> torch.Tensor:
    """Reference BF16-rounded SwiGLU delta demonstrating the `+-3.91e-3` deadzone (tests only)."""
    g_b = g0.to(dtype=torch.bfloat16)
    u_b = u0.to(dtype=torch.bfloat16)
    dg_b = dg.to(dtype=torch.bfloat16)
    du_b = du.to(dtype=torch.bfloat16)
    return (F.silu(g_b + dg_b) * (u_b + du_b) - F.silu(g_b) * u_b).to(dtype=torch.float32)


class FP32FusedSwiGLULoRAMLP(nn.Module):
    """Prefix-latched FP32-fused SwiGLU LoRA wrapper over `(gate_proj, up_proj, down_proj)`."""

    def __init__(
        self,
        base_mlp: nn.Module,
        *,
        rank: int = S22R2_M2_SWIGLU_RANK,
        alpha: float = 8.0,
        layer_idx: int = -1,
        seed: int = 22150,
    ) -> None:
        super().__init__()
        for attr in ("gate_proj", "up_proj", "down_proj"):
            if not hasattr(base_mlp, attr):
                raise TypeError(f"MLP missing {attr!r} for FP32-fused SwiGLU LoRA")
        self.base_mlp = base_mlp
        for p in self.base_mlp.parameters():
            p.requires_grad_(False)
        self.layer_idx = int(layer_idx)
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.scaling = float(alpha) / float(rank)

        h_in = int(base_mlp.gate_proj.in_features)
        inter = int(base_mlp.gate_proj.out_features)
        h_out = int(base_mlp.down_proj.out_features)
        dev = base_mlp.gate_proj.weight.device

        def _mk_ab(in_d: int, out_d: int, sd: int) -> tuple[nn.Parameter, nn.Parameter]:
            gen = torch.Generator(device="cpu").manual_seed(int(sd))
            bnd = 1.0 / math.sqrt(float(in_d))
            a = torch.empty((self.rank, in_d), dtype=torch.float32).uniform_(-bnd, bnd, generator=gen)
            b = torch.zeros((out_d, self.rank), dtype=torch.float32)
            return nn.Parameter(a.to(device=dev)), nn.Parameter(b.to(device=dev))

        self.gate_A, self.gate_B = _mk_ab(h_in, inter, seed + 0)
        self.up_A, self.up_B = _mk_ab(h_in, inter, seed + 1)
        self.down_A, self.down_B = _mk_ab(inter, h_out, seed + 2)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        state = get_active_gate_state()
        if state is None or state.mode == "frozen" or state.clean_bypass:
            return self.base_mlp(x)

        g0 = self.base_mlp.gate_proj(x)
        u0 = self.base_mlp.up_proj(x)
        act_fn = getattr(self.base_mlp, "act_fn", F.silu)
        base_out = self.base_mlp.down_proj(act_fn(g0) * u0)
        x_f = x.to(dtype=torch.float32)
        dg = F.linear(F.linear(x_f, self.gate_A), self.gate_B) * self.scaling
        du = F.linear(F.linear(x_f, self.up_A), self.up_B) * self.scaling

        act_delta_f32 = fp32_fused_swiglu_delta(g0, u0, dg, du)
        act_tot_f32 = F.silu(g0.float() + dg) * (u0.float() + du)
        # Cast act_delta_f32 (NOT full act_tot!) to base dtype entering down_proj so small 1e-4 deltas survive!
        down_from_delta = self.base_mlp.down_proj(act_delta_f32.to(dtype=g0.dtype))
        down_lora = (F.linear(F.linear(act_tot_f32, self.down_A), self.down_B) * self.scaling).to(dtype=base_out.dtype)
        delta_out = down_from_delta + down_lora

        if state.mode == "ungated":
            return base_out + delta_out
        g_bool = state.resolve_bool_mask(x)
        if g_bool is None:
            return base_out + delta_out
        return torch.where(g_bool, base_out + delta_out, base_out)


@dataclass(frozen=True)
class S22R2LoRASpec:
    rank: int = 16
    alpha: float = 16.0
    compact_q_only: bool = True
    isolate_q_gate: bool = True
    use_rslora: bool = False
    swiglu_mlp_rank: int | None = None
    init_seed: int = 22100


def inject_s22r2_adapters(model: nn.Module, spec: S22R2LoRASpec) -> dict[str, Any]:
    """Inject `S22R2LoRASpec` onto full-attention layers (strictly H6-validated)."""
    validate_h6_lora_flags(compact_q_only=spec.compact_q_only, isolate_q_gate=spec.isolate_q_gate)
    for p in model.parameters():
        p.requires_grad_(False)

    _, layers = _locate_text_layers(model)
    n_layers = len(layers)
    layer_whitelist = sorted(S22R2_FULL_ATTN_LAYERS) if n_layers == 32 else list(range(n_layers))
    cfg = getattr(getattr(model, "config", None), "text_config", None) or getattr(model, "config", None)
    cfg_hd = int(getattr(cfg, "head_dim", 0) or 0)
    cfg_nh = int(getattr(cfg, "num_attention_heads", 0) or 0)

    fa_count = 0
    mlp_count = 0
    mod_idx = 0
    for li in layer_whitelist:
        layer = layers[li]
        attn = getattr(layer, "self_attn", layer)
        hd = int(getattr(attn, "head_dim", cfg_hd) or cfg_hd)
        for cname in _ORDERED_TARGETS:
            child = getattr(attn, cname, None)
            if child is None or not isinstance(child, nn.Linear):
                continue
            use_compact = False
            nh_local = cfg_nh
            if cname == "q_proj" and spec.compact_q_only and hd > 0:
                o_proj = getattr(attn, "o_proj", None)
                q_act = int(o_proj.in_features) if o_proj is not None else cfg_nh * hd
                if child.out_features == 2 * q_act:
                    use_compact = True
                    nh_local = q_act // hd
            wrapped = S22R2PrefixLatchedLoRALinear(
                child,
                rank=spec.rank,
                alpha=spec.alpha,
                use_rslora=spec.use_rslora,
                layer_idx=li,
                proj_name=cname,
                compact_q_only=use_compact,
                num_heads=nh_local,
                head_dim=hd,
                seed=int(spec.init_seed) + mod_idx,
            )
            setattr(attn, cname, wrapped)
            fa_count += 1
            mod_idx += 1

        if spec.swiglu_mlp_rank is not None:
            mlp = getattr(layer, "mlp", None)
            if mlp is not None and not isinstance(mlp, FP32FusedSwiGLULoRAMLP):
                setattr(
                    layer,
                    "mlp",
                    FP32FusedSwiGLULoRAMLP(
                        mlp,
                        rank=int(spec.swiglu_mlp_rank),
                        alpha=float(spec.swiglu_mlp_rank),
                        layer_idx=li,
                        seed=int(spec.init_seed) + 1000 + li * 10,
                    ),
                )
                mlp_count += 1

    total_params = sum(int(p.numel()) for p in model.parameters() if p.requires_grad)
    return {
        "layers_wrapped": layer_whitelist,
        "fa_modules_wrapped": fa_count,
        "swiglu_mlps_wrapped": mlp_count,
        "compact_q_only": bool(spec.compact_q_only),
        "isolate_q_gate": bool(spec.isolate_q_gate),
        "use_rslora": bool(spec.use_rslora),
        "scaling": compute_lora_scaling(spec.rank, spec.alpha, use_rslora=spec.use_rslora),
        "total_trainable_params": total_params,
    }


def collect_r2_lora_params(model: nn.Module) -> list[tuple[str, nn.Parameter]]:
    return [(n, p) for n, p in model.named_parameters() if p.requires_grad]


def compute_ba_frobenius_norm(model: nn.Module) -> float:
    """Compute aggregate `||B A||_F` across wrapped LoRA modules (for C3-WSD-1024-WD canary)."""
    sq = 0.0
    for mod in model.modules():
        if isinstance(mod, S22R2PrefixLatchedLoRALinear):
            ba = mod.lora_B.detach().float() @ mod.lora_A.detach().float()
            sq += float(ba.pow(2).sum().item())
        elif isinstance(mod, FP32FusedSwiGLULoRAMLP):
            for a, b in ((mod.gate_A, mod.gate_B), (mod.up_A, mod.up_B), (mod.down_A, mod.down_B)):
                ba = b.detach().float() @ a.detach().float()
                sq += float(ba.pow(2).sum().item())
    return math.sqrt(sq)


# ---------------------------------------------------------------------------
# Schedule (`WSD-80`), Decoupled AdamW, S128 Canary & Fast Grad Norms
# ---------------------------------------------------------------------------

def wsd80_lr_schedule(
    step: int,
    total_steps: int,
    *,
    lr_peak: float = 2e-4,
    warmup_steps: int = S22R2_WARMUP_STEPS,
    stable_frac: float = S22R2_WSD_STABLE_FRAC,
    min_lr_frac: float = S22R2_WSD_MIN_LR_FRAC,
) -> float:
    """`WSD-80` Warmup-Stable-Decay LR schedule (80% plateau, 20% cosine decay)."""
    t = max(1, int(step))
    T = max(1, int(total_steps))
    W = min(max(1, int(warmup_steps)), T)
    S_end = max(W, int(round(float(stable_frac) * float(T))))
    lr_end = float(lr_peak) * float(min_lr_frac)
    if t <= W:
        return float(lr_peak) * (float(t) / float(W))
    if t <= S_end:
        return float(lr_peak)
    if T <= S_end:
        return lr_end
    progress = min(1.0, float(t - S_end) / float(T - S_end))
    return lr_end + 0.5 * (float(lr_peak) - lr_end) * (1.0 + math.cos(math.pi * progress))


def create_decoupled_adamw(
    lora_params: Sequence[nn.Parameter],
    fe_params: Sequence[nn.Parameter],
    *,
    lr_lora: float,
    wd_lora: float,
    lr_w: float = S22R2_LR_W_PEAK_DEFAULT,
    use_cuda_fused: bool = False,
) -> torch.optim.AdamW:
    groups: list[dict[str, Any]] = [
        {"params": list(lora_params), "lr": float(lr_lora), "weight_decay": float(wd_lora), "role": "lora"}
    ]
    if fe_params:
        groups.append(
            {"params": list(fe_params), "lr": float(lr_w), "weight_decay": S22R2_WD_W_LOCKED, "role": "frontend"}
        )
    return torch.optim.AdamW(
        groups,
        betas=(S22R2_BETA1, S22R2_BETA2),
        eps=S22R2_EPS,
        fused=bool(use_cuda_fused),
    )


def foreach_grad_l2_norm(params: Sequence[nn.Parameter]) -> float:
    grads = [p.grad.detach().float() for p in params if p.grad is not None]
    if not grads:
        return 0.0
    norms = torch._foreach_norm(grads, 2.0)
    return float(torch.linalg.vector_norm(torch.stack(norms), ord=2).item())


def evaluate_wd_canary(
    ba_norms: Sequence[float],
    losses: Sequence[float],
    max_grads: Sequence[float],
    *,
    min_step_after: int = 64,
    mono_drop_limit: int = 48,
    loss_thresh: float = 0.55,
    grad_spike_thresh: float = 100.0,
    spike_window: int = 16,
) -> dict[str, Any]:
    """Step-128+ slingshot/collapse canary for `C3-WSD-1024-WD` (`wd=0.1`)."""
    n = len(ba_norms)
    mono_drop_streak = 0
    max_drop_streak = 0
    collapse_abort = False
    for i in range(max(1, min_step_after), n):
        if ba_norms[i] < ba_norms[i - 1] and losses[i] > loss_thresh:
            mono_drop_streak += 1
            max_drop_streak = max(max_drop_streak, mono_drop_streak)
            if mono_drop_streak > mono_drop_limit:
                collapse_abort = True
        else:
            mono_drop_streak = 0

    spike_abort = False
    for end in range(1, len(max_grads) + 1):
        start = max(0, end - spike_window)
        spikes = sum(1 for g in max_grads[start:end] if g > grad_spike_thresh)
        if spikes >= 2:
            spike_abort = True
            break

    return {
        "abort": bool(collapse_abort or spike_abort),
        "collapse_abort": bool(collapse_abort),
        "spike_abort": bool(spike_abort),
        "max_mono_drop_streak": max_drop_streak,
    }


# ---------------------------------------------------------------------------
# Queue Builder (Cyclic Option Balance + Space-Padded SUFFIX-CANON-v1)
# ---------------------------------------------------------------------------

def _apply_cyclic_shift_to_query(q: S20QuerySpec, shift_k: int) -> S20QuerySpec:
    if not q.option_map or shift_k % len(q.option_map) == 0:
        return q
    om = q.option_map
    for _ in range(shift_k % len(om)):
        om = _cyclic_left_shift_option_map(om)
    v2l = {val: ltr for ltr, val in om}
    new_truth = v2l[str(q.truth_fields["label"])]
    return replace(q, option_map=om, truth_output=new_truth)


def build_r2_step_batches(
    tokenizer: Any,
    train_roots: Sequence[S20AtomicRoot],
    frontend: S22R2BContFrontend,
    *,
    pool_name: str,
    total_steps: int,
    eos_id: int,
    mode: S20Mode = "full",
) -> tuple[list[list[S20CounterfactualPair]], dict[str, Any]]:
    """Build deterministic balanced `total_steps x 8` pairs with cyclic option balance & canon suffix."""
    by_cls: dict[str, list[S20AtomicRoot]] = {c: [] for c in AT_CLASSES}
    for r in train_roots:
        by_cls[r.atom_class].append(r)

    def _mk_pair(r: S20AtomicRoot, cycle_idx: int) -> S20CounterfactualPair:
        st_a, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(r.page_a, mode=mode))
        st_b, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(r.page_b, mode=mode))
        rows_a = frontend.encode_state_rows(st_a)
        rows_b = frontend.encode_state_rows(st_b)

        qa = _apply_cyclic_shift_to_query(r.query_a, cycle_idx)
        qb = _apply_cyclic_shift_to_query(r.query_b, cycle_idx)
        suf = format_canon_v1_suffix(
            aliases=r.aliases, task_type=qa.task_type, expr_spec=qa.expr_spec, option_map=qa.option_map
        )
        qa = replace(qa, user_suffix=suf)
        qb = replace(qb, user_suffix=suf)
        p_ids, _, s_ids = render_s20_chat_segments(tokenizer, user_suffix=suf, signal_text=None)
        ta, wa, sxa = encode_target_and_syntax_sets(tokenizer, qa, eos_id=eos_id)
        tb, wb, sxb = encode_target_and_syntax_sets(tokenizer, qb, eos_id=eos_id)
        va = S20TrainViewSpec(
            p_ids=tuple(p_ids),
            s_ids=tuple(s_ids),
            sig_ids=None,
            rows_307=rows_a,
            target_ids=ta,
            weights=wa,
            syntax_sets=sxa,
            task_type=qa.task_type,
            query_id=qa.query_id,
            state_sha256=st_a.state_sha256,
        )
        vb = S20TrainViewSpec(
            p_ids=tuple(p_ids),
            s_ids=tuple(s_ids),
            sig_ids=None,
            rows_307=rows_b,
            target_ids=tb,
            weights=wb,
            syntax_sets=sxb,
            task_type=qb.task_type,
            query_id=qb.query_id,
            state_sha256=st_b.state_sha256,
        )
        return S20CounterfactualPair(
            pair_id=r.root_id,
            queue_name=f"AT_{r.atom_class}",
            root_id=r.root_id,
            pair_kind=r.atom_class,
            is_first_id_diff=(ta[0] != tb[0]),
            view_a=va,
            view_b=vb,
        )

    cursors = {c: 0 for c in AT_CLASSES}
    batches: list[list[S20CounterfactualPair]] = []
    h = hashlib.sha256()
    for step_idx in range(1, int(total_steps) + 1):
        step_pairs: list[S20CounterfactualPair] = []
        for c in AT_CLASSES:
            pool = by_cls[c]
            for j in range(2):
                pos = cursors[c] % len(pool)
                cyc = (step_idx + j) % 5
                pr = _mk_pair(pool[pos], cyc)
                step_pairs.append(pr)
                h.update(f"{step_idx}:{pr.pair_id}:c{cyc}\n".encode("utf-8"))
                cursors[c] += 1
        batches.append(step_pairs)

    return batches, {
        "domain_prefix": S22R2_DOMAIN_PREFIX,
        "pool_name": pool_name,
        "frontend_variant": frontend.variant,
        "total_steps": int(total_steps),
        "pairs_per_step": 8,
        "total_pair_exposures": int(total_steps) * 8,
        "cyclic_option_balance": True,
        "ordered_pair_ids_sha256": h.hexdigest(),
    }


# ---------------------------------------------------------------------------
# Forward / Two-Graph Pair-by-Pair Loss (`memory_safe_single_view=False`)
# ---------------------------------------------------------------------------

def _build_ctx_embeds(
    bundle: S20HostBundle,
    view: S20TrainViewSpec,
    frontend: S22R2BContFrontend,
    enable_fe_grad: bool,
) -> tuple[torch.Tensor, int, int]:
    dev, dt = bundle.device, bundle.dtype
    emb_l = bundle.model.get_input_embeddings()
    with torch.no_grad():
        p_emb = emb_l(torch.tensor([list(view.p_ids)], dtype=torch.long, device=dev)).to(dtype=dt)
        s_emb = emb_l(torch.tensor([list(view.s_ids)], dtype=torch.long, device=dev)).to(dtype=dt)
    assert view.rows_307 is not None
    if enable_fe_grad:
        sig = frontend.lift_rows(view.rows_307.to(device=dev), out_dtype=dt, state_sha256=(view.state_sha256 or None))
    else:
        with torch.no_grad():
            sig = frontend.lift_rows(view.rows_307.to(device=dev), out_dtype=dt, state_sha256=(view.state_sha256 or None))
    if sig.ndim == 2:
        sig = sig.unsqueeze(0)
    return torch.cat([p_emb, sig, s_emb], dim=1), len(view.p_ids), int(sig.shape[1])


def _cuda_grad_checkpointing_ctx(model: nn.Module, *, enable: bool):
    """Enable non-reentrant activation checkpointing + temporary `train()`, restored in `finally:`."""

    @contextlib.contextmanager
    def _cm():
        if not enable or not (
            hasattr(model, "activation_checkpointing_enable")
            or hasattr(model, "gradient_checkpointing_enable")
        ):
            yield False
            return
        was_training = bool(model.training)
        was_gc = bool(
            getattr(model, "is_gradient_checkpointing", False)
            or getattr(model, "is_activation_checkpointing", False)
        )
        try:
            if not was_gc:
                if hasattr(model, "activation_checkpointing_enable"):
                    model.activation_checkpointing_enable(
                        activation_checkpointing_kwargs={"use_reentrant": False}
                    )
                else:
                    model.gradient_checkpointing_enable(
                        gradient_checkpointing_kwargs={"use_reentrant": False}
                    )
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


def _prepare_r2_view_inputs(
    bundle: S20HostBundle,
    view: S20TrainViewSpec,
    rollin_prefix: Sequence[int],
    frontend: S22R2BContFrontend,
) -> tuple[torch.Tensor, torch.Tensor, int]:
    dev, dt = bundle.device, bundle.dtype
    k_len = len(view.target_ids)
    ctx_emb, sig_start, n_sig = _build_ctx_embeds(bundle, view, frontend, enable_fe_grad=torch.is_grad_enabled())
    if rollin_prefix:
        with torch.no_grad():
            r_emb = bundle.model.get_input_embeddings()(
                torch.tensor([list(rollin_prefix)], dtype=torch.long, device=dev)
            ).to(dtype=dt)
        seq_emb = torch.cat([ctx_emb, r_emb], dim=1)
    else:
        seq_emb = ctx_emb
    seq_len = int(seq_emb.shape[1])
    sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=dev)
    sig_mask[0, sig_start : sig_start + n_sig] = True
    return seq_emb, sig_mask, k_len


def forward_r2_view_logits(
    bundle: S20HostBundle,
    view: S20TrainViewSpec,
    rollin_prefix: Sequence[int],
    frontend: S22R2BContFrontend,
    *,
    use_active_gate_context: bool = False,
) -> torch.Tensor:
    dev = bundle.device
    seq_emb, sig_mask, k_len = _prepare_r2_view_inputs(bundle, view, rollin_prefix, frontend)
    seq_len = int(seq_emb.shape[1])
    attn = torch.ones((1, seq_len), dtype=torch.long, device=dev)
    pos = torch.arange(seq_len, dtype=torch.long, device=dev).unsqueeze(0)
    ltk_kw = {"logits_to_keep": k_len} if _forward_accepts_logits_to_keep_kw(bundle.model) else {}
    if use_active_gate_context:
        out = bundle.model(
            inputs_embeds=seq_emb,
            attention_mask=attn,
            position_ids=pos,
            use_cache=False,
            return_dict=True,
            **ltk_kw,
        )
    else:
        g_state, _ = build_causal_gate_mask(
            "prefix_latched", batch_size=1, seq_len=seq_len, signal_token_mask=sig_mask, device=dev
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
    return out.logits[0, -k_len:, :].to(dtype=torch.float32)


def compute_r2_pair_step_loss(
    bundle: S20HostBundle,
    pairs: Sequence[S20CounterfactualPair],
    *,
    frontend: S22R2BContFrontend,
    task_weights: dict[str, float],
    backward: bool = True,
    memory_safe_single_view: bool = False,
    enable_grad_checkpointing: bool | None = None,
) -> dict[str, Any]:
    """2-graph pair-by-pair backward (`memory_safe_single_view=False` default per Ruling 2.8).

    Keeps `loss_pair.backward()` strictly INSIDE `with modality_gate_context(g_state):`
    and enables non-reentrant activation checkpointing (`use_reentrant=False`) on CUDA
    (or when explicitly requested) with `logits_to_keep` whenever supported — preventing
    the silent SwiGLU LoRA zero-grad bug during checkpoint recomputation.
    """
    if memory_safe_single_view:
        raise ValueError("Stage 22C-v2 enforces memory_safe_single_view=False (2-graph pair-by-pair backward).")
    dev, dt = bundle.device, bundle.dtype
    accepts_ltk = _forward_accepts_logits_to_keep_kw(bundle.model)
    use_ckpt = (
        bool(backward and dev.type == "cuda")
        if enable_grad_checkpointing is None
        else bool(enable_grad_checkpointing)
    )

    n_pairs = len(pairs)
    w_sum = sum(float(task_weights.get(pr.view_a.task_type, 1.0)) for pr in pairs)
    n_diff = sum(1 for pr in pairs if pr.is_first_id_diff)
    ce_total = 0.0
    m_total = 0.0
    per_task_ce: dict[str, list[float]] = {c: [] for c in AT_CLASSES}
    flips = 0

    with _cuda_grad_checkpointing_ctx(bundle.model, enable=use_ckpt) as ckpt_active:
        for pr in pairs:
            tw = float(task_weights.get(pr.view_a.task_type, 1.0)) / max(w_sum, 1e-12)
            ra = [int(pr.view_a.syntax_sets[i][0]) for i in range(len(pr.view_a.syntax_sets))] if len(pr.view_a.syntax_sets) else []
            rb = [int(pr.view_b.syntax_sets[i][0]) for i in range(len(pr.view_b.syntax_sets))] if len(pr.view_b.syntax_sets) else []

            seq_a, sig_a, ka = _prepare_r2_view_inputs(bundle, pr.view_a, ra, frontend)
            seq_b, sig_b, kb = _prepare_r2_view_inputs(bundle, pr.view_b, rb, frontend)
            la_len = int(seq_a.shape[1])
            lb_len = int(seq_b.shape[1])
            same_gate_shape = (la_len == lb_len) and bool(torch.equal(sig_a, sig_b))

            if same_gate_shape:
                attn_1 = torch.ones((1, la_len), dtype=torch.long, device=dev)
                pos_1 = torch.arange(la_len, dtype=torch.long, device=dev).unsqueeze(0)
                g_state, _ = build_causal_gate_mask(
                    "prefix_latched", batch_size=1, seq_len=la_len, signal_token_mask=sig_a, device=dev
                )
                ltk_a = {"logits_to_keep": ka} if accepts_ltk else {}
                ltk_b = {"logits_to_keep": kb} if accepts_ltk else {}
                with modality_gate_context(g_state):
                    out_a = bundle.model(
                        inputs_embeds=seq_a,
                        attention_mask=attn_1,
                        position_ids=pos_1,
                        use_cache=False,
                        return_dict=True,
                        **ltk_a,
                    )
                    out_b = bundle.model(
                        inputs_embeds=seq_b,
                        attention_mask=attn_1,
                        position_ids=pos_1,
                        use_cache=False,
                        return_dict=True,
                        **ltk_b,
                    )
                    la = out_a.logits[0, -ka:, :].to(dtype=torch.float32)
                    lb = out_b.logits[0, -kb:, :].to(dtype=torch.float32)
                    ce_pair = 0.5 * (weighted_view_ce(la, pr.view_a) + weighted_view_ce(lb, pr.view_b))
                    loss_pair = tw * ce_pair
                    ce_val = float(ce_pair.detach().item())
                    ce_total += tw * ce_val
                    per_task_ce[pr.view_a.task_type].append(ce_val)
                    if pr.is_first_id_diff and n_diff > 0:
                        a0, b0 = pr.view_a.target_ids[0], pr.view_b.target_ids[0]
                        ma = la[0, a0] - la[0, b0]
                        mb = lb[0, a0] - lb[0, b0]
                        m_raw = float(S22R2_MARGIN_WEIGHT) * F.softplus(float(S22R2_MARGIN_TARGET) - 0.5 * (ma - mb))
                        m_term = (tw / max(1e-12, float(n_diff) / float(n_pairs))) * m_raw
                        loss_pair = loss_pair + m_term
                        m_total += float(m_term.detach().item())
                        with torch.no_grad():
                            c_a = list(pr.view_a.syntax_sets[0])
                            c_b = list(pr.view_b.syntax_sets[0])
                            pa = c_a[int(torch.argmax(la[0, c_a]).item())]
                            pb = c_b[int(torch.argmax(lb[0, c_b]).item())]
                            flips += int(pa != pb)
                    if backward:
                        if not loss_pair.requires_grad:
                            raise RuntimeError("Autograd disconnect in compute_r2_pair_step_loss")
                        loss_pair.backward()
            else:
                # Right-padded B=2 fallback so a single modality_gate_context wraps both forward and backward.
                max_len = max(la_len, lb_len)
                h_dim = int(seq_a.shape[2])
                seq_2 = torch.zeros((2, max_len, h_dim), dtype=dt, device=dev)
                seq_2[0, :la_len, :] = seq_a[0]
                seq_2[1, :lb_len, :] = seq_b[0]
                attn_2 = torch.zeros((2, max_len), dtype=torch.long, device=dev)
                attn_2[0, :la_len] = 1
                attn_2[1, :lb_len] = 1
                pos_2 = torch.arange(max_len, dtype=torch.long, device=dev).unsqueeze(0).expand(2, -1).contiguous()
                sig_2 = torch.zeros((2, max_len), dtype=torch.bool, device=dev)
                sig_2[0, :la_len] = sig_a[0]
                sig_2[1, :lb_len] = sig_b[0]
                min_start = min(la_len - ka, lb_len - kb)
                keep_b = max(1, max_len - min_start)
                eff_min_start = min_start if accepts_ltk else 0
                ltk_2 = {"logits_to_keep": keep_b} if accepts_ltk else {}
                g_state, _ = build_causal_gate_mask(
                    "prefix_latched", batch_size=2, seq_len=max_len, signal_token_mask=sig_2, device=dev
                )
                with modality_gate_context(g_state):
                    out_2 = bundle.model(
                        inputs_embeds=seq_2,
                        attention_mask=attn_2,
                        position_ids=pos_2,
                        use_cache=False,
                        return_dict=True,
                        **ltk_2,
                    )
                    la = out_2.logits[0, (la_len - ka) - eff_min_start : la_len - eff_min_start, :].to(dtype=torch.float32)
                    lb = out_2.logits[1, (lb_len - kb) - eff_min_start : lb_len - eff_min_start, :].to(dtype=torch.float32)
                    ce_pair = 0.5 * (weighted_view_ce(la, pr.view_a) + weighted_view_ce(lb, pr.view_b))
                    loss_pair = tw * ce_pair
                    ce_val = float(ce_pair.detach().item())
                    ce_total += tw * ce_val
                    per_task_ce[pr.view_a.task_type].append(ce_val)
                    if pr.is_first_id_diff and n_diff > 0:
                        a0, b0 = pr.view_a.target_ids[0], pr.view_b.target_ids[0]
                        ma = la[0, a0] - la[0, b0]
                        mb = lb[0, a0] - lb[0, b0]
                        m_raw = float(S22R2_MARGIN_WEIGHT) * F.softplus(float(S22R2_MARGIN_TARGET) - 0.5 * (ma - mb))
                        m_term = (tw / max(1e-12, float(n_diff) / float(n_pairs))) * m_raw
                        loss_pair = loss_pair + m_term
                        m_total += float(m_term.detach().item())
                        with torch.no_grad():
                            c_a = list(pr.view_a.syntax_sets[0])
                            c_b = list(pr.view_b.syntax_sets[0])
                            pa = c_a[int(torch.argmax(la[0, c_a]).item())]
                            pb = c_b[int(torch.argmax(lb[0, c_b]).item())]
                            flips += int(pa != pb)
                    if backward:
                        if not loss_pair.requires_grad:
                            raise RuntimeError("Autograd disconnect in compute_r2_pair_step_loss")
                        loss_pair.backward()

    return {
        "ce_loss": ce_total,
        "margin_loss": m_total,
        "total_loss": ce_total + m_total,
        "per_task_ce": {c: (sum(v) / float(len(v)) if v else 0.0) for c, v in per_task_ce.items()},
        "first_id_flip_rate": (float(flips) / float(n_diff)) if n_diff > 0 else 0.0,
        "n_pairs": n_pairs,
        "grad_checkpointing_active": bool(ckpt_active),
        "logits_to_keep_supported": bool(accepts_ltk),
    }


# ---------------------------------------------------------------------------
# Immutable Parent LRU (`shared_lru=32`, 1.791 GiB on L4) & Evaluation
# ---------------------------------------------------------------------------

class SharedParentLRU:
    def __init__(self, max_entries: int = S22R2_SHARED_LRU_SIZE) -> None:
        self._max = max(1, int(max_entries))
        self._cache: OrderedDict[tuple[str, str, str], PrefilledParentRecord] = OrderedDict()
        self.prefills = 0
        self.hits = 0
        self.all_intact = True
        self._p_ids_cache: dict[int, tuple[int, ...]] = {}
        self._s_ids_cache: dict[tuple[int, str], tuple[int, ...]] = {}
        self._state_cache: dict[tuple[str, str], QuantizedOperatorState] = {}

    def get_operator_state(self, page: np.ndarray, mode: S20Mode) -> tuple[QuantizedOperatorState, str]:
        ph = page_sha256(page)
        key = (ph, str(mode))
        st = self._state_cache.get(key)
        if st is None:
            st, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(page, mode=mode))
            self._state_cache[key] = st
        return st, ph

    def get_suffix_ids(self, tokenizer: Any, user_suffix: str) -> tuple[int, ...]:
        key = (id(tokenizer), user_suffix)
        cached = self._s_ids_cache.get(key)
        if cached is None:
            p_ids, _, s_ids = render_s20_chat_segments(tokenizer, user_suffix=user_suffix, signal_text=None)
            self._p_ids_cache.setdefault(id(tokenizer), tuple(p_ids))
            cached = tuple(s_ids)
            self._s_ids_cache[key] = cached
        return cached

    def get_or_prefill(
        self,
        bundle: S20HostBundle,
        state: QuantizedOperatorState,
        frontend: S22R2BContFrontend,
        page_hash: str,
    ) -> PrefilledParentRecord:
        key = (state.state_sha256, frontend.hash_trainable_state(), "prefix_latched")
        if key in self._cache:
            self._cache.move_to_end(key)
            self.hits += 1
            return self._cache[key]
        p_ids = self._p_ids_cache.get(id(bundle.tokenizer))
        if p_ids is None:
            p_raw, _, _ = render_s20_chat_segments(bundle.tokenizer, user_suffix=_PLACEHOLDER_SUFFIX, signal_text=None)
            p_ids = tuple(p_raw)
            self._p_ids_cache[id(bundle.tokenizer)] = p_ids
        with torch.no_grad():
            sig = frontend(state, out_dtype=bundle.dtype)
        parent = prefill_parent_page_s20(
            bundle.model,
            prefix_ids=list(p_ids),
            signal_embeds=sig,
            signal_text_ids=None,
            page_sha256=page_hash,
            state_sha256=state.state_sha256,
            device=bundle.device,
            dtype=bundle.dtype,
            gate_mode="prefix_latched",
        )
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


def _eval_panel_full_records(
    bundle: S20HostBundle,
    roots: Sequence[S20AtomicRoot],
    frontend: S22R2BContFrontend,
    lru: SharedParentLRU,
    *,
    mode: S20Mode = "full",
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    records: list[dict[str, Any]] = []
    per_cls_pass = {c: 0 for c in AT_CLASSES}
    per_cls_tot = {c: 0 for c in AT_CLASSES}
    ctrl_twin_ok = True
    for r in roots:
        st_a, ph_a = lru.get_operator_state(r.page_a, mode)
        st_b, ph_b = lru.get_operator_state(r.page_b, mode)
        pa = lru.get_or_prefill(bundle, st_a, frontend, ph_a)
        pb = lru.get_or_prefill(bundle, st_b, frontend, ph_b)
        sa_ids = list(lru.get_suffix_ids(bundle.tokenizer, r.query_a.user_suffix))
        sb_ids = list(lru.get_suffix_ids(bundle.tokenizer, r.query_b.user_suffix))
        ra = fork_and_generate_s20_strict(
            bundle.model, bundle.tokenizer, pa, query=r.query_a, suffix_ids=sa_ids, device=bundle.device, dtype=bundle.dtype, verify_parent_immutable=False
        )
        rb = fork_and_generate_s20_strict(
            bundle.model, bundle.tokenizer, pb, query=r.query_b, suffix_ids=sb_ids, device=bundle.device, dtype=bundle.dtype, verify_parent_immutable=False
        )
        if mode in ("power_68", "null_68", "text_struct"):
            if pa.cache_sha256 != pb.cache_sha256 or ra["raw_gen_ids"] != rb["raw_gen_ids"]:
                ctrl_twin_ok = False
        ok = bool(ra["strict_correct"]) and bool(rb["strict_correct"])
        per_cls_tot[r.atom_class] += 1
        per_cls_pass[r.atom_class] += int(ok)
        ta, tb = r.query_a.truth_output, r.query_b.truth_output
        ma = float(ra["first_choice_logits"][ta]) - float(ra["first_choice_logits"][tb])
        mb = float(rb["first_choice_logits"][ta]) - float(rb["first_choice_logits"][tb])
        delta = 0.5 * (ma - mb)
        bias = 0.5 * (ma + mb)
        records.append({
            "root_id": r.root_id,
            "atom_class": r.atom_class,
            "stratum": str(r.query_a.meta.get("stratum", r.atom_class)),
            "is_odd_parity": bool(r.query_a.meta.get("is_odd_parity", False)),
            "u_lt_v": bool(r.query_a.meta.get("u_lt_v", False)) if r.atom_class != "JUMP" else None,
            "a_parent_cache_sha256": pa.cache_sha256,
            "b_parent_cache_sha256": pb.cache_sha256,
            "a_ids": list(ra["raw_gen_ids"]),
            "b_ids": list(rb["raw_gen_ids"]),
            "a_parsed": ra["parsed"],
            "b_parsed": rb["parsed"],
            "a_legal": bool(ra["legal"]),
            "b_legal": bool(rb["legal"]),
            "strict_correct": ok,
            "margin_a": ma,
            "margin_b": mb,
            "delta": delta,
            "static_bias": bias,
        })
    n_tot = len(roots)
    n_pass = sum(per_cls_pass.values())
    return records, {
        "n_roots": n_tot,
        "strict_pass": n_pass,
        "strict_pair_acc": float(n_pass) / float(max(1, n_tot)),
        "per_class_pass": per_cls_pass,
        "per_class_total": per_cls_tot,
        "delta_mean": float(sum(x["delta"] for x in records)) / float(max(1, n_tot)),
        "ctrl_twin_identical_all": bool(ctrl_twin_ok),
    }


def evaluate_confirm128_gate_suite(
    bundle: S20HostBundle,
    roots: Sequence[S20AtomicRoot],
    *,
    frontend: S22R2BContFrontend,
    ref_bypass: Sequence[dict[str, Any]],
    out_jsonl_path: Path,
    derangement_k: int = S22R2_DERANGEMENT_K,
    split_tag: str = S22R2_CONFIRM_SPLIT_NAME,
    backend_tuple: str = "cpu_mock_f32",
) -> dict[str, Any]:
    """Full confirm128 evaluation writing unstripped `per_root_predictions.jsonl`."""
    lru = SharedParentLRU(max_entries=S22R2_SHARED_LRU_SIZE)
    try:
        full_recs, full_sum = _eval_panel_full_records(bundle, roots, frontend, lru, mode="full")
        deranged_sets, derange_manifest = build_locked_k16_derangements(roots, split_tag=split_tag, k=derangement_k)
        shuf_deltas_by_root: list[list[float]] = [[] for _ in range(len(roots))]
        shuf_hits_k0: list[bool] = []
        for k_i, sh_roots in enumerate(deranged_sets):
            sh_recs, _ = _eval_panel_full_records(bundle, sh_roots, frontend, lru, mode="full")
            for idx_r, srec in enumerate(sh_recs):
                shuf_deltas_by_root[idx_r].append(float(srec["delta"]))
                if k_i == 0:
                    shuf_hits_k0.append(bool(srec["strict_correct"]))

        # Same-cache u>v <-> v>u query-direction flip (0 extra prefills!)
        prefills_before_flip = lru.prefills
        flip_roots = build_conjugation_flip_roots(roots, verify_oracles=True)
        flip_recs, flip_sum = _eval_panel_full_records(bundle, flip_roots, frontend, lru, mode="full")
        flip_by_src = {r.provenance["source_root_id"]: rec for r, rec in zip(flip_roots, flip_recs)}
        flip_extra_prefills = lru.prefills - prefills_before_flip

        # Zero controls
        _, pow_sum = _eval_panel_full_records(bundle, roots, frontend, lru, mode="power_68")
        _, null_sum = _eval_panel_full_records(bundle, roots, frontend, lru, mode="null_68")
    finally:
        cache_intact = lru.verify_and_clear()

    bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass)

    # Assemble unstripped per-root records
    jsonl_records: list[dict[str, Any]] = []
    flip_cache_match = 0
    flip_ok_cnt = 0
    flip_tot_cnt = 0
    gap_by_cls: dict[str, list[float]] = {c: [] for c in AT_CLASSES}
    full_hits: list[bool] = []
    odd_mask: list[bool] = []
    for idx_r, rec in enumerate(full_recs):
        sh_list = shuf_deltas_by_root[idx_r]
        sh_mean = sum(sh_list) / float(max(1, len(sh_list)))
        gap = float(rec["delta"]) - sh_mean
        gap_by_cls[rec["atom_class"]].append(gap)
        full_hits.append(bool(rec["strict_correct"]))
        odd_mask.append(bool(rec["is_odd_parity"]))

        f_rec = flip_by_src.get(rec["root_id"])
        f_ok: bool | None = None
        if f_rec is not None:
            flip_tot_cnt += 1
            same_c = (
                f_rec["a_parent_cache_sha256"] == rec["a_parent_cache_sha256"]
                and f_rec["b_parent_cache_sha256"] == rec["b_parent_cache_sha256"]
            )
            flip_cache_match += int(same_c)
            f_ok = bool(f_rec["strict_correct"])
            flip_ok_cnt += int(f_ok)

        jsonl_records.append({
            **rec,
            "delta_full": float(rec["delta"]),
            "delta_shuf_k16": sh_list,
            "delta_shuf_mean": sh_mean,
            "delta_full_minus_shuf": gap,
            "flip_ok": f_ok,
            "backend_tuple": backend_tuple,
        })

    jsonl_sha = write_per_root_predictions_jsonl(out_jsonl_path, jsonl_records)
    pgf_suite = compute_pgf_null_suite(roots, full_sum["strict_pass"])
    odd_mcnemar_vs_shuf = compute_odd_parity_mcnemar(full_hits, shuf_hits_k0, is_odd_mask=odd_mask)

    cls_gap_ci = {}
    cls_pvals = {}
    for c in AT_CLASSES:
        mu, lo, hi = bootstrap_ci_95(gap_by_cls[c])
        cls_gap_ci[c] = {"mean": mu, "ci95_lo": lo, "ci95_hi": hi}
        # Exact uniform per-class PGF p-value for Holm-4 adjustment
        sub_r = [r for r in roots if r.atom_class == c]
        cls_pvals[c] = compute_pgf_null_suite(sub_r, full_sum["per_class_pass"][c])["nulls"]["global_blind"]["p_one_sided_ge"]

    return {
        "split_tag": split_tag,
        "full": full_sum,
        "derangement_manifest": derange_manifest,
        "delta_full_minus_shuf_ci95_by_class": cls_gap_ci,
        "pgf_null_suite": pgf_suite,
        "holm4_global_blind_pvals": holm_bonferroni_adjust(cls_pvals),
        "odd_parity_mcnemar_full_vs_shuf0": odd_mcnemar_vs_shuf,
        "uv_flip": {
            "n_directional": flip_tot_cnt,
            "flip_strict_pass": flip_ok_cnt,
            "flip_rate": float(flip_ok_cnt) / float(max(1, flip_tot_cnt)),
            "same_cache_matches": flip_cache_match,
            "extra_prefills": flip_extra_prefills,
            "summary": flip_sum,
        },
        "power_68": pow_sum,
        "null_68": null_sum,
        "bypass": bypass,
        "cache_intact_all": bool(cache_intact),
        "per_root_predictions_path": out_jsonl_path.name,
        "per_root_predictions_sha256": jsonl_sha,
    }


# ---------------------------------------------------------------------------
# Fixed `Reply:` Full-Depth `L0..L31` Balanced Probe (Nested-CV + Wilson CI)
# ---------------------------------------------------------------------------

def _wilson_ci_95(k: int, n: int) -> tuple[float, float]:
    if n <= 0:
        return 0.0, 0.0
    z = 1.959963984540054
    p = float(k) / float(n)
    denom = 1.0 + z * z / float(n)
    center = (p + z * z / (2.0 * float(n))) / denom
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * float(n))) / float(n)) / denom
    return max(0.0, center - half), min(1.0, center + half)


def _solve_ridge_dual_or_primal(x_tr: np.ndarray, y_tr: np.ndarray, x_te: np.ndarray, lam: float) -> np.ndarray:
    mu = np.mean(x_tr, axis=0, keepdims=True)
    ctr = x_tr - mu
    cte = x_te - mu
    scale = math.sqrt(float(np.mean(np.sum(ctr * ctr, axis=1)))) if ctr.size else 1.0
    if scale < 1e-8 or not math.isfinite(scale):
        scale = 1.0
    ztr = torch.from_numpy(np.ascontiguousarray(ctr / scale, dtype=np.float64))
    zte = torch.from_numpy(np.ascontiguousarray(cte / scale, dtype=np.float64))
    yt = torch.from_numpy(np.ascontiguousarray(y_tr, dtype=np.float64))
    ymu = yt.mean(dim=0, keepdim=True)
    yc = yt - ymu
    n_tr, d = int(ztr.shape[0]), int(ztr.shape[1])
    if d <= n_tr:
        g = ztr.T @ ztr
        g.diagonal().add_(lam)
        w = torch.linalg.solve(g, ztr.T @ yc)
        return (zte @ w + ymu).numpy()
    kern = ztr @ ztr.T
    kern.diagonal().add_(lam)
    alpha = torch.linalg.solve(kern, yc)
    return ((zte @ ztr.T) @ alpha + ymu).numpy()


def _nested_cv_ridge_clf(x_tr: np.ndarray, y_tr: np.ndarray, x_te: np.ndarray, y_te: np.ndarray, n_cls: int) -> dict[str, Any]:
    lam_grid = (0.01, 0.1, 1.0, 10.0, 100.0)
    n = len(x_tr)
    folds = min(4, max(2, n // 4)) if n >= 4 else 1
    best_lam = 1.0
    if folds >= 2:
        best_acc = -1.0
        idx_all = np.arange(n)
        for lam in lam_grid:
            corr = 0
            for f in range(folds):
                val_m = (idx_all % folds) == f
                tr_m = ~val_m
                if not np.any(tr_m) or not np.any(val_m):
                    continue
                oh = np.eye(n_cls, dtype=np.float64)[y_tr[tr_m]]
                sc = _solve_ridge_dual_or_primal(x_tr[tr_m], oh, x_tr[val_m], lam)
                corr += int(np.sum(np.argmax(sc, axis=1) == y_tr[val_m]))
            acc = float(corr) / float(n)
            if acc > best_acc:
                best_acc = acc
                best_lam = lam
    oh_full = np.eye(n_cls, dtype=np.float64)[y_tr]
    scores = _solve_ridge_dual_or_primal(x_tr, oh_full, x_te, best_lam)
    preds = np.argmax(scores, axis=1)
    k_ok = int(np.sum(preds == y_te))
    n_te = len(y_te)
    lo, hi = _wilson_ci_95(k_ok, n_te)
    vals, cnts = np.unique(y_te, return_counts=True)
    maj = float(np.max(cnts)) / float(max(1, n_te)) if vals.size else 0.0
    return {
        "best_lam": float(best_lam),
        "test_correct": k_ok,
        "test_n": n_te,
        "test_acc": float(k_ok) / float(max(1, n_te)),
        "wilson95_lo": lo,
        "wilson95_hi": hi,
        "majority_baseline": maj,
    }


@torch.no_grad()
def run_reply_full_depth_probe(
    bundle: S20HostBundle,
    frontend: S22R2BContFrontend,
    train_roots: Sequence[S20AtomicRoot],
    test_roots: Sequence[S20AtomicRoot],
) -> dict[str, Any]:
    """Fixed `Reply:` full-depth `L0..L(N-1)` probe balanced on `(u_lt_v, label)`."""
    _, layers = _locate_text_layers(bundle.model)
    n_layers = len(layers)

    def _extract_reply_reps(roots: Sequence[S20AtomicRoot]) -> tuple[dict[str, list[np.ndarray]], list[int], list[int]]:
        feats: dict[str, list[np.ndarray]] = {f"L{li}": [] for li in range(n_layers)}
        sign_y: list[int] = []
        u_lt_v: list[int] = []
        for r in roots:
            st, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(r.page_a, mode="full"))
            sig = frontend(st, out_dtype=bundle.dtype)
            if sig.ndim == 2:
                sig = sig.unsqueeze(0)
            suf = format_canon_v1_suffix(
                aliases=r.aliases, task_type=r.query_a.task_type, expr_spec=r.query_a.expr_spec, option_map=r.query_a.option_map
            )
            p_ids, _, s_ids = render_s20_chat_segments(bundle.tokenizer, user_suffix=suf, signal_text=None)
            emb_l = bundle.model.get_input_embeddings()
            p_emb = emb_l(torch.tensor([list(p_ids)], dtype=torch.long, device=bundle.device)).to(dtype=bundle.dtype)
            s_emb = emb_l(torch.tensor([list(s_ids)], dtype=torch.long, device=bundle.device)).to(dtype=bundle.dtype)
            in_emb = torch.cat([p_emb, sig, s_emb], dim=1)
            seq_len = int(in_emb.shape[1])
            sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=bundle.device)
            sig_mask[0, len(p_ids) : len(p_ids) + int(sig.shape[1])] = True
            attn = torch.ones((1, seq_len), dtype=torch.long, device=bundle.device)
            pos = torch.arange(seq_len, dtype=torch.long, device=bundle.device).unsqueeze(0)
            g_state, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=seq_len, signal_token_mask=sig_mask, device=bundle.device)

            captured: dict[str, np.ndarray] = {}
            handles = []

            def _mk_hook(lk: str) -> Any:
                def _hk(_m: Any, _i: Any, out: Any) -> None:
                    ht = out[0] if isinstance(out, tuple) else out
                    # Exact Reply: token position (last token of the complete late-query prompt!)
                    captured[lk] = ht[0, -1, :].detach().to(device="cpu", dtype=torch.float32).numpy().copy()
                return _hk

            try:
                for li in range(n_layers):
                    handles.append(layers[li].register_forward_hook(_mk_hook(f"L{li}")))
                ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(bundle.model) else {}
                with modality_gate_context(g_state):
                    bundle.model(inputs_embeds=in_emb, attention_mask=attn, position_ids=pos, use_cache=False, return_dict=True, **ltk_kw)
            finally:
                for h in handles:
                    h.remove()
            for li in range(n_layers):
                feats[f"L{li}"].append(captured[f"L{li}"])
            sign_y.append(int(r.query_a.truth_fields.get("label") == "POS"))
            u_lt_v.append(int(bool(r.query_a.meta.get("u_lt_v", False))))
        return feats, sign_y, u_lt_v

    tr_sign = [r for r in train_roots if r.atom_class == "SIGN"]
    te_sign = [r for r in test_roots if r.atom_class == "SIGN"]
    f_tr, y_tr, uv_tr = _extract_reply_reps(tr_sign)
    f_te, y_te, uv_te = _extract_reply_reps(te_sign)

    layer_results: dict[str, Any] = {}
    for li in range(n_layers):
        lk = f"L{li}"
        layer_results[lk] = _nested_cv_ridge_clf(
            np.stack(f_tr[lk], axis=0),
            np.asarray(y_tr, dtype=np.int64),
            np.stack(f_te[lk], axis=0),
            np.asarray(y_te, dtype=np.int64),
            n_cls=2,
        )

    return {
        "probe_position": "Reply:",
        "num_layers_probed": n_layers,
        "layers_probed": [f"L{li}" for li in range(n_layers)],
        "n_train_sign": len(tr_sign),
        "n_test_sign": len(te_sign),
        "train_u_lt_v_frac": float(sum(uv_tr)) / float(max(1, len(uv_tr))),
        "test_u_lt_v_frac": float(sum(uv_te)) / float(max(1, len(uv_te))),
        "by_layer": layer_results,
    }


# ---------------------------------------------------------------------------
# Arm Runner & CLI (`preflight`, `smoke`, `probe`, `run_arm`)
# ---------------------------------------------------------------------------

def get_r2_arm_spec(arm_key: str) -> dict[str, Any]:
    key = str(arm_key).strip().lower()
    if key not in S22R2_ARM_SPECS:
        raise ValueError(f"Unknown Stage 22C-v2 arm={arm_key!r}; expected one of {sorted(S22R2_ARM_SPECS)}")
    return dict(S22R2_ARM_SPECS[key])


def write_json_lf(path: Path, payload: dict[str, Any]) -> str:
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def run_r2_arm(
    *,
    arm_key: str,
    out_dir: Path,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = True,
    steps_override: int | None = None,
    confirm_per_class_override: int | None = None,
    derangement_k_override: int | None = None,
) -> dict[str, Any]:
    t0 = time.monotonic()
    spec = get_r2_arm_spec(arm_key)
    arm_id = str(spec["arm_id"])
    fe_variant: S22R2FrontendVariant = spec["frontend_variant"]  # type: ignore[assignment]
    arm_dir = out_dir / f"arm_{arm_key}"
    arm_dir.mkdir(parents=True, exist_ok=True)

    torch.manual_seed(int(spec["init_seed"]))
    bundle = load_s22r2_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)["snapshots"]

    lora_spec = S22R2LoRASpec(
        rank=int(spec["fa_rank"]),
        alpha=float(spec["fa_alpha"]),
        compact_q_only=bool(spec["compact_q_only"]),
        isolate_q_gate=bool(spec["isolate_q_gate"]),
        use_rslora=bool(spec["use_rslora"]),
        swiglu_mlp_rank=spec["swiglu_mlp_rank"],  # type: ignore[arg-type]
        init_seed=int(spec["init_seed"]),
    )
    adapter_audit = inject_s22r2_adapters(bundle.model, lora_spec)
    frontend = S22R2BContFrontend.from_model(bundle.model, variant=fe_variant, is_mock=mock).to(device=bundle.device)
    frontend.reset_trainable_weights()

    n_tr_per_cls = 4 if mock else 256
    n_cf_per_cls = int(confirm_per_class_override) if confirm_per_class_override is not None else (4 if mock else S22R2_CONFIRM_PER_CLASS)
    total_steps = int(steps_override) if steps_override is not None else (2 if mock else int(spec["total_steps"]))

    train_roots = build_s22c_at_panel("train_at", n_tr_per_cls, verify_oracles=True)
    confirm_roots = build_stage22_r2_atomic_confirm128(n_per_class=n_cf_per_cls, verify_oracles=True)
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    batches, q_manifest = build_r2_step_batches(
        bundle.tokenizer, train_roots, frontend, pool_name="train_256", total_steps=total_steps, eos_id=eos_id
    )

    lora_params = [p for _, p in collect_r2_lora_params(bundle.model)]
    fe_params = [p for _, p in frontend.trainable_parameters()]
    fe_clip = min(S22R2_FE_CLIP_MAX, float(spec["fe_clip"]))
    opt = create_decoupled_adamw(
        lora_params,
        fe_params,
        lr_lora=float(spec["lr_lora"]),
        wd_lora=float(spec["wd_lora"]),
        use_cuda_fused=(bundle.device.type == "cuda"),
    )

    history: list[dict[str, Any]] = []
    ba_norms: list[float] = []
    losses_hist: list[float] = []
    max_grads_hist: list[float] = []
    aborted_by_canary = False
    for step in range(1, total_steps + 1):
        lr = wsd80_lr_schedule(step, total_steps, lr_peak=float(spec["lr_lora"]), warmup_steps=min(S22R2_WARMUP_STEPS, total_steps))
        opt.param_groups[0]["lr"] = lr
        if fe_params:
            opt.param_groups[1]["lr"] = wsd80_lr_schedule(step, total_steps, lr_peak=S22R2_LR_W_PEAK_DEFAULT, warmup_steps=min(S22R2_WARMUP_STEPS, total_steps))
        opt.zero_grad(set_to_none=True)
        st_loss = compute_r2_pair_step_loss(
            bundle,
            batches[step - 1],
            frontend=frontend,
            task_weights=dict(spec["task_weights"]),  # type: ignore[arg-type]
            backward=True,
            memory_safe_single_view=False,
        )
        g_lora_pre = foreach_grad_l2_norm(lora_params)
        g_fe_pre = foreach_grad_l2_norm(fe_params)
        torch.nn.utils.clip_grad_norm_(lora_params, S22R2_LORA_CLIP)
        if fe_params:
            torch.nn.utils.clip_grad_norm_(fe_params, fe_clip)
        opt.step()
        opt.zero_grad(set_to_none=True)

        ba_n = compute_ba_frobenius_norm(bundle.model)
        ba_norms.append(ba_n)
        losses_hist.append(float(st_loss["total_loss"]))
        max_grads_hist.append(max(g_lora_pre, g_fe_pre))
        history.append({
            "step": step,
            "lr": lr,
            "total_loss": float(st_loss["total_loss"]),
            "ce_loss": float(st_loss["ce_loss"]),
            "margin_loss": float(st_loss["margin_loss"]),
            "lora_grad_preclip": g_lora_pre,
            "fe_grad_preclip": g_fe_pre,
            "ba_frobenius_norm": ba_n,
        })
        if bool(spec["wd_canary"]) and step >= 128:
            c_res = evaluate_wd_canary(ba_norms, losses_hist, max_grads_hist)
            if c_res["abort"]:
                aborted_by_canary = True
                break

    inv_audit = audit_anti_cheat_invariants_i1_i6(frontend)
    if derangement_k_override is not None:
        k_eval = int(derangement_k_override)
    else:
        k_eval = 4 if (mock and n_cf_per_cls < 8) else S22R2_DERANGEMENT_K
    confirm_suite = evaluate_confirm128_gate_suite(
        bundle,
        confirm_roots,
        frontend=frontend,
        ref_bypass=ref_bypass,
        out_jsonl_path=arm_dir / "per_root_predictions.jsonl",
        derangement_k=k_eval,
        split_tag=S22R2_CONFIRM_SPLIT_NAME,
        backend_tuple=("cpu_mock_f32" if mock else f"{device}_{dtype_str}"),
    )

    receipt = {
        "spec_id": S22R2_SPEC_ID,
        "domain_prefix": S22R2_DOMAIN_PREFIX,
        "arm_key": arm_key,
        "arm_id": arm_id,
        "regime": frontend.regime,
        "frontend_variant": frontend.variant,
        "frontend_trainable_params": frontend.trainable_param_count(),
        "adapter_audit": adapter_audit,
        "queue_manifest": q_manifest,
        "invariants_i1_i6": inv_audit,
        "aborted_by_canary": aborted_by_canary,
        "train_steps_completed": len(history),
        "final_step": history[-1] if history else None,
        "confirm128_audit": summarize_confirm128_audit(confirm_roots),
        "confirm128_suite": confirm_suite,
        "is_mock": bool(mock),
        "wall_seconds": round(time.monotonic() - t0, 3),
    }
    write_json_lf(arm_dir / f"{arm_key}_receipt.json", receipt)
    del bundle, frontend, opt
    gc.collect()
    return receipt


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Stage 22C-v2 Track 1C-Conjugation Runner")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_pre = sub.add_parser("preflight")
    p_pre.add_argument("--out-dir", type=Path, required=True)
    p_pre.add_argument("--mock", action="store_true")

    p_smk = sub.add_parser("smoke")
    p_smk.add_argument("--out-dir", type=Path, required=True)
    p_smk.add_argument("--device", default="cpu")
    p_smk.add_argument("--dtype", default="float32")
    p_smk.add_argument("--mock", action="store_true")

    p_prb = sub.add_parser("probe")
    p_prb.add_argument("--out-dir", type=Path, required=True)
    p_prb.add_argument("--frontend", default="bd_orth_constnorm")
    p_prb.add_argument("--device", default="cpu")
    p_prb.add_argument("--dtype", default="float32")
    p_prb.add_argument("--mock", action="store_true")

    p_run = sub.add_parser("run_arm")
    p_run.add_argument("--arm", required=True, choices=sorted(S22R2_ARM_SPECS))
    p_run.add_argument("--out-dir", type=Path, required=True)
    p_run.add_argument("--device", default="cpu")
    p_run.add_argument("--dtype", default="float32")
    p_run.add_argument("--mock", action="store_true")
    p_run.add_argument("--steps", type=int, default=None)

    args = parser.parse_args(argv)
    if args.cmd == "preflight":
        roots = build_stage22_r2_atomic_confirm128(n_per_class=(4 if args.mock else S22R2_CONFIRM_PER_CLASS))
        _, d_man = build_locked_k16_derangements(roots, split_tag=S22R2_CONFIRM_SPLIT_NAME, k=S22R2_DERANGEMENT_K)
        rep = {
            "spec_id": S22R2_SPEC_ID,
            "active_param_counts_4b": compute_qwen35_4b_active_param_counts(),
            "confirm128_audit": summarize_confirm128_audit(roots),
            "derangement_manifest_sha256": d_man["derangement_set_sha256"],
            "passed": True,
        }
        write_json_lf(args.out_dir / "preflight_v2.json", rep)
        return 0
    if args.cmd == "smoke":
        bundle = load_s22r2_host_bundle(device=args.device, dtype_str=args.dtype, mock=args.mock)
        fe = S22R2BContFrontend.from_model(bundle.model, variant="bd_orth_constnorm", is_mock=args.mock)
        inv = audit_anti_cheat_invariants_i1_i6(fe)
        write_json_lf(args.out_dir / "smoke_v2.json", {"spec_id": S22R2_SPEC_ID, "invariants": inv, "passed": inv["passed"]})
        return 0 if inv["passed"] else 1
    if args.cmd == "probe":
        bundle = load_s22r2_host_bundle(device=args.device, dtype_str=args.dtype, mock=args.mock)
        fe = S22R2BContFrontend.from_model(bundle.model, variant=args.frontend, is_mock=args.mock)
        tr = build_stage22_r2_atomic_confirm128(n_per_class=(8 if args.mock else 64), split_name="probe_train")
        te = build_stage22_r2_atomic_confirm128(n_per_class=(4 if args.mock else 32), split_name="probe_test")
        res = run_reply_full_depth_probe(bundle, fe, tr, te)
        write_json_lf(args.out_dir / "reply_probe_v2.json", res)
        return 0
    run_r2_arm(arm_key=args.arm, out_dir=args.out_dir, device=args.device, dtype_str=args.dtype, mock=args.mock, steps_override=args.steps)
    return 0


__all__ = [
    "FP32FusedSwiGLULoRAMLP",
    "S22R2LoRASpec",
    "S22R2MockCausalLM",
    "S22R2PrefixLatchedLoRALinear",
    "SharedParentLRU",
    "_cuda_grad_checkpointing_ctx",
    "collect_r2_lora_params",
    "compute_ba_frobenius_norm",
    "compute_lora_scaling",
    "compute_qwen35_4b_active_param_counts",
    "compute_r2_pair_step_loss",
    "create_decoupled_adamw",
    "evaluate_confirm128_gate_suite",
    "evaluate_wd_canary",
    "foreach_grad_l2_norm",
    "forward_r2_view_logits",
    "fp32_fused_swiglu_delta",
    "get_r2_arm_spec",
    "inject_s22r2_adapters",
    "load_s22r2_host_bundle",
    "main",
    "naive_bf16_swiglu_delta",
    "run_r2_arm",
    "run_reply_full_depth_probe",
    "validate_h6_lora_flags",
    "wsd80_lr_schedule",
]

if __name__ == "__main__":
    raise SystemExit(main())
