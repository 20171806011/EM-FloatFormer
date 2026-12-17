"""Route A: Explicit Per-Layer Whitelist Prefix-Latched Gated LoRA with Qwen3.5 q_proj Gate Isolation.

Design invariants (Dot x Astra 6.3 persistent Section 3):
- Read-only reuse of `research/stage14_open_signal/gated_lora.py` (`ModalityGateState`,
  `get_active_gate_state`, `modality_gate_context`, `build_causal_gate_mask`).
- Explicit per-layer whitelist: default targets ONLY full-attention layers (`{3,7,11,15,19,23,27,31}` on
  Qwen3.5-4B, or all attention layers on mock/pure-attention dev models) `q_proj, k_proj, v_proj, o_proj`
  at rank `r = 16, alpha = 16, dropout = 0.0` (FP32 LoRA weights).
- Explicit Qwen3.5 `q_proj` output-gate isolation: on Qwen3.5-4B, `q_proj` outputs interleaved
  `[num_heads, 2 * head_dim]` where the first `head_dim` channels per head are `query_states` and the second
  `head_dim` channels per head are `attn_output_gate`. Setting `isolate_q_gate=True` masks the LoRA delta on
  all gate channels to exact 0 so `q_proj` LoRA is a pure QK ablation (and never leaks through output gates!).
- Clean pure-text sessions bypass LoRA completely (ZERO `base+0`, bitwise-identical logits & cache).
- Fail-closed whitelist audit asserting ZERO non-whitelist trainable parameters.
"""
from __future__ import annotations

import math
from typing import Any, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage14_open_signal.gated_lora import (
    DELTANET_EXCLUDED,
    FORBIDDEN_SUBTREE_TOKENS,
    FULL_ATTN_TARGETS,
    QWEN35_FULL_ATTN_LAYER_INDICES,
    _locate_text_layers,
    get_active_gate_state,
)


def build_interleaved_q_only_mask(out_features: int, head_dim: int) -> torch.Tensor:
    """Build [out_features] FP32 mask with 1.0 on interleaved query_states and 0.0 on output gate channels."""
    stride = 2 * int(head_dim)
    if stride <= 0 or out_features % stride != 0:
        raise ValueError(f"out_features={out_features} is not divisible by 2*head_dim={stride}")
    num_heads = out_features // stride
    mask = torch.zeros((num_heads, stride), dtype=torch.float32)
    mask[:, : int(head_dim)] = 1.0
    return mask.reshape(-1)


class WhitelistPrefixLatchedLoRALinear(nn.Module):
    """Prefix-latched FP32 LoRA linear wrapper with optional interleaved output-channel isolation mask."""

    def __init__(
        self,
        base_layer: nn.Linear,
        *,
        rank: int = 16,
        alpha: float = 16.0,
        dropout: float = 0.0,
        module_role: str = "full_attn",
        layer_idx: int = -1,
        proj_name: str = "",
        output_channel_mask: torch.Tensor | None = None,
        seed: int = 17101,
    ) -> None:
        super().__init__()
        if not isinstance(base_layer, nn.Linear):
            raise TypeError(f"Expected nn.Linear, got {type(base_layer).__name__}")
        self.base_layer = base_layer
        for p in self.base_layer.parameters():
            p.requires_grad_(False)

        self.in_features = int(base_layer.in_features)
        self.out_features = int(base_layer.out_features)
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.scaling = float(alpha) / float(rank)
        self.module_role = str(module_role)
        self.layer_idx = int(layer_idx)
        self.proj_name = str(proj_name)
        self.dropout = nn.Dropout(p=float(dropout)) if dropout > 0.0 else nn.Identity()

        dev = base_layer.weight.device
        gen = torch.Generator(device="cpu").manual_seed(int(seed))
        a_init = torch.empty((self.rank, self.in_features), dtype=torch.float32)
        # Kaiming uniform matching standard LoRA init
        bound = 1.0 / math.sqrt(float(self.in_features))
        a_init.uniform_(-bound, bound, generator=gen)
        b_init = torch.zeros((self.out_features, self.rank), dtype=torch.float32)

        self.lora_A = nn.Parameter(a_init.to(device=dev))
        self.lora_B = nn.Parameter(b_init.to(device=dev))

        if output_channel_mask is not None:
            if tuple(output_channel_mask.shape) != (self.out_features,):
                raise ValueError(
                    f"output_channel_mask shape {tuple(output_channel_mask.shape)} != ({self.out_features},)"
                )
            self.register_buffer("output_channel_mask", output_channel_mask.to(device=dev, dtype=torch.float32))
            self.q_gate_isolated = True
        else:
            self.register_buffer("output_channel_mask", None)
            self.q_gate_isolated = False

    @property
    def weight(self) -> torch.Tensor:
        return self.base_layer.weight

    @property
    def bias(self) -> torch.Tensor | None:
        return self.base_layer.bias

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        base_out = self.base_layer(x)
        state = get_active_gate_state()
        # Strict clean-session bypass: NEVER compute base + 0!
        if state is None or state.mode == "frozen" or state.clean_bypass:
            return base_out

        x_fp32 = self.dropout(x.to(dtype=torch.float32))
        h = F.linear(x_fp32, self.lora_A)
        delta_fp32 = F.linear(h, self.lora_B) * self.scaling
        if self.output_channel_mask is not None:
            delta_fp32 = delta_fp32 * self.output_channel_mask
        delta = delta_fp32.to(dtype=base_out.dtype)

        if state.mode == "ungated":
            return base_out + delta

        g_bool = state.resolve_bool_mask(x)
        if g_bool is None:
            return base_out + delta
        return torch.where(g_bool, base_out + delta, base_out)


def inject_whitelist_full_attn_lora(
    model: nn.Module,
    *,
    rank: int = 16,
    alpha: float = 16.0,
    dropout: float = 0.0,
    allowed_layer_indices: Sequence[int] | None = None,
    allowed_projs: Sequence[str] = ("q_proj", "k_proj", "v_proj", "o_proj"),
    isolate_q_gate: bool = True,
    seed_base: int = 17100,
) -> dict[str, Any]:
    """Inject WhitelistPrefixLatchedLoRALinear strictly into whitelisted full-attention projections."""
    for p in model.parameters():
        p.requires_grad_(False)

    prefix, layers = _locate_text_layers(model)
    n_layers = len(layers)
    proj_set = set(allowed_projs)
    if not proj_set.issubset(FULL_ATTN_TARGETS):
        raise ValueError(f"allowed_projs {proj_set} must be subset of {FULL_ATTN_TARGETS}")

    if allowed_layer_indices is not None:
        layer_whitelist = set(int(i) for i in allowed_layer_indices)
    elif n_layers == 32:
        layer_whitelist = set(QWEN35_FULL_ATTN_LAYER_INDICES)
    else:
        layer_whitelist = set(range(n_layers))

    # Resolve head_dim for Qwen3.5 q_proj gate detection
    cfg = getattr(getattr(model, "config", None), "text_config", None) or getattr(model, "config", None)
    cfg_head_dim = getattr(cfg, "head_dim", None)
    cfg_num_heads = getattr(cfg, "num_attention_heads", None)

    injected_records: list[dict[str, Any]] = []
    q_gate_isolated_layers: list[int] = []
    mod_counter = 0

    for layer_idx, layer in enumerate(layers):
        if layer_idx not in layer_whitelist:
            continue
        attn_block = getattr(layer, "self_attn", None)
        if attn_block is None:
            # Support MockCausalLM where q_proj/k_proj/v_proj/o_proj live directly on block
            attn_block = layer
        block_head_dim = getattr(attn_block, "head_dim", cfg_head_dim)

        for child_name in sorted(proj_set):
            child_mod = getattr(attn_block, child_name, None)
            if child_mod is None or not isinstance(child_mod, nn.Linear):
                continue
            if isinstance(child_mod, WhitelistPrefixLatchedLoRALinear):
                continue

            out_mask: torch.Tensor | None = None
            if isolate_q_gate and child_name == "q_proj" and block_head_dim is not None:
                o_proj = getattr(attn_block, "o_proj", None)
                o_in = getattr(o_proj, "in_features", None) if o_proj is not None else None
                expected_q_dim = o_in if o_in is not None else (
                    int(cfg_num_heads) * int(block_head_dim) if cfg_num_heads is not None else None
                )
                if expected_q_dim is not None and child_mod.out_features == 2 * int(expected_q_dim):
                    out_mask = build_interleaved_q_only_mask(child_mod.out_features, int(block_head_dim))
                    q_gate_isolated_layers.append(layer_idx)

            wrapped = WhitelistPrefixLatchedLoRALinear(
                child_mod,
                rank=rank,
                alpha=alpha,
                dropout=dropout,
                module_role="full_attn",
                layer_idx=layer_idx,
                proj_name=child_name,
                output_channel_mask=out_mask,
                seed=seed_base + mod_counter,
            )
            setattr(attn_block, child_name, wrapped)
            mod_counter += 1
            injected_records.append(
                {
                    "name": f"{prefix}.{layer_idx}.self_attn.{child_name}",
                    "layer_idx": layer_idx,
                    "proj": child_name,
                    "in_features": wrapped.in_features,
                    "out_features": wrapped.out_features,
                    "rank": wrapped.rank,
                    "q_gate_isolated": wrapped.q_gate_isolated,
                    "lora_params": int(wrapped.lora_A.numel() + wrapped.lora_B.numel()),
                }
            )

    return audit_route_a_whitelist(model, injected_records=injected_records, q_gate_isolated_layers=q_gate_isolated_layers)


def audit_route_a_whitelist(
    model: nn.Module,
    *,
    injected_records: Sequence[dict[str, Any]] | None = None,
    q_gate_isolated_layers: Sequence[int] | None = None,
) -> dict[str, Any]:
    """Fail-closed audit verifying ONLY whitelisted LoRA parameters are trainable."""
    wrapped_names: list[str] = []
    forbidden_hits: list[str] = []
    non_lora_trainable: list[str] = []
    trainable_params = 0
    total_params = 0

    for name, mod in model.named_modules():
        if isinstance(mod, WhitelistPrefixLatchedLoRALinear):
            wrapped_names.append(name)
            low = name.lower()
            if any(tok in low for tok in FORBIDDEN_SUBTREE_TOKENS):
                forbidden_hits.append(name)
            if any(low.endswith("." + exc) for exc in DELTANET_EXCLUDED):
                forbidden_hits.append(name)

    for pname, p in model.named_parameters():
        n = int(p.numel())
        total_params += n
        if p.requires_grad:
            trainable_params += n
            if not (pname.endswith(".lora_A") or pname.endswith(".lora_B")):
                non_lora_trainable.append(pname)

    passed = (len(forbidden_hits) == 0) and (len(non_lora_trainable) == 0) and (len(wrapped_names) > 0)
    if not passed:
        raise RuntimeError(
            f"Route A whitelist audit failed: forbidden={forbidden_hits}, "
            f"non_lora_trainable={non_lora_trainable}, wrapped={len(wrapped_names)}"
        )

    return {
        "audit_passed": True,
        "num_wrapped_modules": len(wrapped_names),
        "total_trainable_params": trainable_params,
        "total_model_params": total_params,
        "q_gate_isolated_layers": sorted(set(q_gate_isolated_layers or ())),
        "forbidden_hits": forbidden_hits,
        "non_lora_trainable": non_lora_trainable,
        "wrapped_modules": list(injected_records or ()),
    }


def collect_route_a_lora_params(model: nn.Module) -> list[tuple[str, nn.Parameter]]:
    out: list[tuple[str, nn.Parameter]] = []
    for name, mod in model.named_modules():
        if isinstance(mod, WhitelistPrefixLatchedLoRALinear):
            out.append((f"{name}.lora_A", mod.lora_A))
            out.append((f"{name}.lora_B", mod.lora_B))
    return out


def reset_route_a_lora_weights(model: nn.Module, *, seed_base: int = 17100) -> None:
    """Deterministically re-initialize all LoRA weights (A kaiming uniform, B exact zeros) for clean control runs."""
    idx = 0
    for mod in model.modules():
        if isinstance(mod, WhitelistPrefixLatchedLoRALinear):
            gen = torch.Generator(device="cpu").manual_seed(int(seed_base + idx))
            bound = 1.0 / math.sqrt(float(mod.in_features))
            a_new = torch.empty((mod.rank, mod.in_features), dtype=torch.float32)
            a_new.uniform_(-bound, bound, generator=gen)
            with torch.no_grad():
                mod.lora_A.copy_(a_new.to(device=mod.lora_A.device))
                mod.lora_B.zero_()
            idx += 1
