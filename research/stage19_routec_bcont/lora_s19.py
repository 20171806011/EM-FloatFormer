"""Stage 19 Prefix-Latched Whitelist LoRA (`Attn` vs `AttnMLP`) and Stage-19 Hybrid Cache Helpers.

Contracts enforced (PREREG_CONTRACT.zh.md & SPEC.md Sections 4 & 5.1):
1. Primary (`attn`): 8 full-attention blocks `{3,7,11,15,19,23,27,31}` targets `("q_proj","k_proj","v_proj","o_proj")`,
   `rank=16, alpha=16.0, dropout=0.0`, `q_proj` gate isolated (`build_interleaved_q_only_mask`).
   Exact trainable count on Qwen3.5-4B: `3,145,728` params.
2. Sole pre-registered fallback (`attn_mlp`): same 8 blocks adding `("gate_proj","up_proj","down_proj")`
   (`~7,667,712` params on Qwen3.5-4B). CRITICAL: `q_proj` gate isolation applies ONLY to `self_attn.q_proj`,
   NEVER to MLP `gate_proj`! Prints exact wrapped module roster and trainable parameter count at injection.
3. Fail-closed whitelist audit asserting ZERO forbidden subtree hits (`visual`, `embed_tokens`, `lm_head`,
   DeltaNet `in_proj_a`/`in_proj_b`/`conv1d`, or non-whitelisted layers) and ZERO non-LoRA trainable params.
4. Stage 19-only hybrid cache cloning & hashing (`clone_s19_session_cache`, `extract_s19_cache_tensors`,
   `hash_cache_bytes`): handles `transformers 5.27+` `DynamicCache` / `Qwen3_5DynamicCache` with both
   `DynamicLayer` (8 full-attention KV layers) and `LinearAttentionLayer` (24 DeltaNet layers with
   `dict[int, Tensor]` `conv_states` / `recurrent_states` and `cumulative_length_linear`), as well as
   CPU mock list caches.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import inspect
import time
from typing import Any, Literal, Sequence
import uuid

import torch
import torch.nn as nn

from research.stage14_open_signal.gated_lora import (
    DELTANET_EXCLUDED,
    FORBIDDEN_SUBTREE_TOKENS,
    FULL_ATTN_TARGETS,
    GateMode,
    MLP_TARGETS,
    ModalityGateState,
    QWEN35_FULL_ATTN_LAYER_INDICES,
    _locate_text_layers,
    build_causal_gate_mask,
    modality_gate_context,
)
from research.stage17_route_ab.route_a_targets import (
    WhitelistPrefixLatchedLoRALinear,
    build_interleaved_q_only_mask,
    collect_route_a_lora_params,
    reset_route_a_lora_weights,
)
from research.stage18_operator_host.thinking_reader import (
    DECEPTIVE_BYPASS_PROMPTS,
    SYSTEM_PROMPT_S18_NOTHINK,
    render_chat_prefix_suffix,
    resolve_eos_token_ids,
    resolve_single_letter_choice_ids,
    resolve_special_token_ids,
    resolve_think_token_ids,
    validate_strict_raw_token_output,
)

ArchVariant = Literal["attn", "attn_mlp"]

SYSTEM_PROMPT_S19_NOTHINK: str = SYSTEM_PROMPT_S18_NOTHINK


# ---------------------------------------------------------------------------
# LoRA Injection, Audit & Snapshot Management
# ---------------------------------------------------------------------------

def inject_s19_lora(
    model: nn.Module,
    *,
    arch_variant: ArchVariant = "attn",
    rank: int = 16,
    alpha: float = 16.0,
    dropout: float = 0.0,
    allowed_layer_indices: Sequence[int] | None = None,
    isolate_q_gate: bool = True,
    seed_base: int = 19100,
    print_roster: bool = True,
) -> dict[str, Any]:
    """Inject Prefix-Latched LoRA strictly into Stage 19 whitelisted blocks (`attn` or `attn_mlp`)."""
    if arch_variant not in ("attn", "attn_mlp"):
        raise ValueError(f"Unknown arch_variant={arch_variant!r}; expected 'attn' or 'attn_mlp'")

    for p in model.parameters():
        p.requires_grad_(False)

    prefix, layers = _locate_text_layers(model)
    n_layers = len(layers)

    if allowed_layer_indices is not None:
        layer_whitelist = set(int(i) for i in allowed_layer_indices)
    elif n_layers == 32:
        layer_whitelist = set(QWEN35_FULL_ATTN_LAYER_INDICES)
    else:
        layer_whitelist = set(range(n_layers))

    cfg = getattr(getattr(model, "config", None), "text_config", None) or getattr(model, "config", None)
    cfg_head_dim = getattr(cfg, "head_dim", None)
    cfg_num_heads = getattr(cfg, "num_attention_heads", None)
    is_mock_qwen = (getattr(cfg, "model_type", None) == "mock_qwen")

    injected_records: list[dict[str, Any]] = []
    q_gate_isolated_layers: list[int] = []
    mod_counter = 0

    for layer_idx, layer in enumerate(layers):
        if layer_idx not in layer_whitelist:
            continue

        attn_block = getattr(layer, "self_attn", None)
        attn_prefix = f"{prefix}.{layer_idx}.self_attn"
        if attn_block is None:
            attn_block = layer
            attn_prefix = f"{prefix}.{layer_idx}"
        block_head_dim = getattr(attn_block, "head_dim", cfg_head_dim)

        for child_name in sorted(FULL_ATTN_TARGETS):
            child_mod = getattr(attn_block, child_name, None)
            if child_mod is None or not isinstance(child_mod, nn.Linear):
                continue
            if isinstance(child_mod, WhitelistPrefixLatchedLoRALinear):
                continue

            out_mask: torch.Tensor | None = None
            # CRITICAL: q_proj gate isolation applies ONLY to self_attn.q_proj, NEVER to MLP gate_proj!
            if isolate_q_gate and child_name == "q_proj" and block_head_dim is not None:
                o_proj = getattr(attn_block, "o_proj", None)
                o_in = getattr(o_proj, "in_features", None) if o_proj is not None else None
                expected_q_dim = (
                    o_in
                    if o_in is not None
                    else (int(cfg_num_heads) * int(block_head_dim) if cfg_num_heads is not None else None)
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
                    "name": f"{attn_prefix}.{child_name}",
                    "role": "full_attn",
                    "layer_idx": layer_idx,
                    "proj": child_name,
                    "in_features": wrapped.in_features,
                    "out_features": wrapped.out_features,
                    "rank": wrapped.rank,
                    "q_gate_isolated": wrapped.q_gate_isolated,
                    "lora_params": int(wrapped.lora_A.numel() + wrapped.lora_B.numel()),
                }
            )

        if arch_variant == "attn_mlp":
            mlp_block = getattr(layer, "mlp", None)
            if mlp_block is None:
                raise RuntimeError(f"arch_variant='attn_mlp' requested but layer {layer_idx} has no `mlp`")
            mlp_targets_found = 0
            for child_name in sorted(MLP_TARGETS):
                child_mod = getattr(mlp_block, child_name, None)
                if child_mod is None or not isinstance(child_mod, nn.Linear):
                    continue
                if isinstance(child_mod, WhitelistPrefixLatchedLoRALinear):
                    continue
                wrapped = WhitelistPrefixLatchedLoRALinear(
                    child_mod,
                    rank=rank,
                    alpha=alpha,
                    dropout=dropout,
                    module_role="mlp",
                    layer_idx=layer_idx,
                    proj_name=child_name,
                    output_channel_mask=None,
                    seed=seed_base + mod_counter,
                )
                setattr(mlp_block, child_name, wrapped)
                mod_counter += 1
                mlp_targets_found += 1
                injected_records.append(
                    {
                        "name": f"{prefix}.{layer_idx}.mlp.{child_name}",
                        "role": "mlp",
                        "layer_idx": layer_idx,
                        "proj": child_name,
                        "in_features": wrapped.in_features,
                        "out_features": wrapped.out_features,
                        "rank": wrapped.rank,
                        "q_gate_isolated": False,
                        "lora_params": int(wrapped.lora_A.numel() + wrapped.lora_B.numel()),
                    }
                )
            if mlp_targets_found == 0 and is_mock_qwen and isinstance(mlp_block, nn.Sequential):
                for seq_idx, child_mod in list(mlp_block.named_children()):
                    if not isinstance(child_mod, nn.Linear):
                        continue
                    wrapped = WhitelistPrefixLatchedLoRALinear(
                        child_mod,
                        rank=rank,
                        alpha=alpha,
                        dropout=dropout,
                        module_role="mlp",
                        layer_idx=layer_idx,
                        proj_name=f"seq_{seq_idx}",
                        output_channel_mask=None,
                        seed=seed_base + mod_counter,
                    )
                    mlp_block[int(seq_idx)] = wrapped
                    mod_counter += 1
                    mlp_targets_found += 1
                    injected_records.append(
                        {
                            "name": f"{prefix}.{layer_idx}.mlp.{seq_idx}",
                            "role": "mlp",
                            "layer_idx": layer_idx,
                            "proj": f"seq_{seq_idx}",
                            "in_features": wrapped.in_features,
                            "out_features": wrapped.out_features,
                            "rank": wrapped.rank,
                            "q_gate_isolated": False,
                            "lora_params": int(wrapped.lora_A.numel() + wrapped.lora_B.numel()),
                        }
                    )
            if mlp_targets_found == 0:
                raise RuntimeError(
                    f"arch_variant='attn_mlp' found 0 MLP projections at layer {layer_idx}"
                )

    audit = audit_s19_lora_whitelist(
        model,
        arch_variant=arch_variant,
        allowed_layer_indices=sorted(layer_whitelist),
        injected_records=injected_records,
        q_gate_isolated_layers=q_gate_isolated_layers,
    )
    if print_roster:
        print(
            f"[inject_s19_lora] variant={arch_variant} wrapped_modules={audit['num_wrapped_modules']} "
            f"trainable_params={audit['total_trainable_params']:,} "
            f"q_gate_isolated_layers={audit['q_gate_isolated_layers']}",
            flush=True,
        )
        for rec in injected_records:
            print(
                f"  - {rec['name']} ({rec['in_features']}->{rec['out_features']}, r={rec['rank']}, "
                f"q_gate_isolated={rec['q_gate_isolated']}, params={rec['lora_params']:,})",
                flush=True,
            )
    return audit


def audit_s19_lora_whitelist(
    model: nn.Module,
    *,
    arch_variant: ArchVariant,
    allowed_layer_indices: Sequence[int],
    injected_records: Sequence[dict[str, Any]] | None = None,
    q_gate_isolated_layers: Sequence[int] | None = None,
) -> dict[str, Any]:
    """Fail-closed whitelist audit verifying ONLY allowed Stage 19 LoRA parameters exist & are trainable."""
    allowed_set = set(int(i) for i in allowed_layer_indices)
    wrapped_names: list[str] = []
    forbidden_hits: list[str] = []
    role_counts = {"full_attn": 0, "mlp": 0, "other": 0}
    role_params = {"full_attn": 0, "mlp": 0, "other": 0}
    gate_proj_isolation_error = False

    for name, mod in model.named_modules():
        if isinstance(mod, WhitelistPrefixLatchedLoRALinear):
            wrapped_names.append(name)
            role = mod.module_role if mod.module_role in role_counts else "other"
            role_counts[role] += 1
            role_params[role] += int(mod.lora_A.numel() + mod.lora_B.numel())
            low = name.lower()
            if any(tok in low for tok in FORBIDDEN_SUBTREE_TOKENS):
                forbidden_hits.append(name)
            if any(low.endswith("." + exc) for exc in DELTANET_EXCLUDED):
                forbidden_hits.append(name)
            if "linear_attn" in low:
                forbidden_hits.append(name)
            if mod.layer_idx not in allowed_set:
                forbidden_hits.append(name)
            if role == "mlp" and mod.q_gate_isolated:
                gate_proj_isolation_error = True
            if arch_variant == "attn" and role != "full_attn":
                forbidden_hits.append(name)

    trainable_params = 0
    total_params = 0
    non_lora_trainable: list[str] = []
    for pname, p in model.named_parameters():
        n = int(p.numel())
        total_params += n
        if p.requires_grad:
            trainable_params += n
            if not (pname.endswith(".lora_A") or pname.endswith(".lora_B")):
                non_lora_trainable.append(pname)

    passed = (
        len(forbidden_hits) == 0
        and len(non_lora_trainable) == 0
        and len(wrapped_names) > 0
        and not gate_proj_isolation_error
        and (arch_variant == "attn" or role_counts["mlp"] > 0)
    )
    if not passed:
        raise RuntimeError(
            f"Stage 19 LoRA whitelist audit failed: variant={arch_variant}, forbidden={forbidden_hits}, "
            f"non_lora_trainable={non_lora_trainable}, gate_proj_iso_err={gate_proj_isolation_error}, "
            f"role_counts={role_counts}"
        )

    return {
        "audit_passed": True,
        "arch_variant": arch_variant,
        "num_wrapped_modules": len(wrapped_names),
        "role_module_counts": role_counts,
        "role_lora_params": role_params,
        "total_trainable_params": trainable_params,
        "total_model_params": total_params,
        "q_gate_isolated_layers": sorted(set(q_gate_isolated_layers or ())),
        "forbidden_hits": forbidden_hits,
        "non_lora_trainable": non_lora_trainable,
        "wrapped_modules": list(injected_records or ()),
    }


def collect_s19_lora_params(model: nn.Module) -> list[tuple[str, nn.Parameter]]:
    return collect_route_a_lora_params(model)


def reset_s19_lora_weights(model: nn.Module, *, seed_base: int = 19100) -> None:
    reset_route_a_lora_weights(model, seed_base=seed_base)


def snapshot_s19_lora_weights(model: nn.Module) -> dict[str, torch.Tensor]:
    """Snapshot all LoRA parameters onto CPU so GPU holds zero redundant checkpoint copies."""
    return {name: p.detach().cpu().clone() for name, p in collect_s19_lora_params(model)}


def load_s19_lora_weights(model: nn.Module, snap: dict[str, torch.Tensor]) -> None:
    with torch.no_grad():
        for name, p in collect_s19_lora_params(model):
            p.copy_(snap[name].to(device=p.device, dtype=p.dtype))


# ---------------------------------------------------------------------------
# Stage 19-Only Hybrid Cache Extraction, Hashing & Deep-Cloning
# ---------------------------------------------------------------------------

def _tensor_raw_bytes(t: torch.Tensor) -> bytes:
    return t.detach().cpu().contiguous().reshape(-1).view(torch.uint8).numpy().tobytes()


def _append_tensor_or_collection(val: Any, out: list[torch.Tensor]) -> None:
    if torch.is_tensor(val):
        out.append(val)
    elif isinstance(val, dict):
        for k in sorted(val.keys()):
            item = val[k]
            if torch.is_tensor(item):
                out.append(item)
    elif isinstance(val, (list, tuple)):
        for item in val:
            if torch.is_tensor(item):
                out.append(item)


def extract_s19_cache_tensors(cache: Any) -> list[torch.Tensor]:
    """Extract ALL state tensors from DynamicCache/Qwen3_5DynamicCache (full-attn + DeltaNet dicts) or mocks."""
    tensors: list[torch.Tensor] = []
    if cache is None:
        return tensors
    if hasattr(cache, "layers"):
        for layer in cache.layers:
            for attr in ("keys", "values", "conv_states", "recurrent_states"):
                val = getattr(layer, attr, None)
                if val is not None:
                    _append_tensor_or_collection(val, tensors)
        if tensors:
            return tensors
    for attr in ("key_cache", "value_cache", "conv_states", "recurrent_states"):
        val = getattr(cache, attr, None)
        if val is not None:
            _append_tensor_or_collection(val, tensors)
    if tensors:
        return tensors
    if isinstance(cache, (list, tuple)):
        for entry in cache:
            _append_tensor_or_collection(entry, tensors)
    return tensors


def hash_cache_bytes(cache: Any) -> str:
    """Compute full raw-byte SHA-256 over ALL full-attn KV and DeltaNet conv/recurrent tensors."""
    tensors = extract_s19_cache_tensors(cache)
    h = hashlib.sha256()
    h.update(f"n_tensors={len(tensors)}\n".encode("ascii"))
    for idx, t in enumerate(tensors):
        h.update(f"{idx}:{tuple(t.shape)}:{t.dtype}:".encode("ascii"))
        h.update(_tensor_raw_bytes(t))
    return h.hexdigest()


def clone_s19_session_cache(
    src_cache: Any,
    *,
    text_config: Any | None = None,
    full_attn_layers: frozenset[int] = QWEN35_FULL_ATTN_LAYER_INDICES,
    expected_num_layers: int | None = None,
) -> Any:
    """Deep-clone Stage 19 hybrid cache (DynamicCache / LinearAttentionLayer + DynamicLayer or mock lists).

    Properly preserves `LinearAttentionLayer.cumulative_length_linear` and all `dict[int, Tensor]`
    `conv_states` / `recurrent_states` with zero storage aliasing.
    """
    if src_cache is None:
        raise ValueError("Cannot clone None cache")

    if isinstance(src_cache, (list, tuple)):
        if not src_cache:
            raise ValueError("Cannot clone empty mock cache")
        if expected_num_layers is not None and len(src_cache) != int(expected_num_layers):
            raise ValueError(f"Expected {expected_num_layers} layers, got {len(src_cache)}")
        cloned_list: list[tuple[torch.Tensor, torch.Tensor]] = []
        for idx, item in enumerate(src_cache):
            if not (isinstance(item, (list, tuple)) and len(item) == 2 and all(torch.is_tensor(t) for t in item)):
                raise ValueError(f"Unexpected mock cache layer[{idx}] layout: {type(item)}")
            c0 = item[0].detach().clone()
            c1 = item[1].detach().clone()
            assert c0.data_ptr() != item[0].data_ptr()
            assert c1.data_ptr() != item[1].data_ptr()
            cloned_list.append((c0, c1))
        return cloned_list

    if not hasattr(src_cache, "layers"):
        raise TypeError(f"Unsupported hybrid cache layout: {type(src_cache).__name__}")
    if bool(getattr(src_cache, "offloading", False)):
        raise ValueError("Offloaded DynamicCache cannot be cloned for Stage 19")

    cfg = text_config if text_config is not None else getattr(src_cache, "config", None)
    if cfg is None:
        raise ValueError("text_config is required to clone DynamicCache")

    n_layers = len(src_cache.layers)
    if expected_num_layers is not None and n_layers != int(expected_num_layers):
        raise ValueError(f"Expected {expected_num_layers} layers, got {n_layers}")
    cfg_layers = getattr(cfg, "num_hidden_layers", None)
    if cfg_layers is not None and n_layers != int(cfg_layers):
        raise ValueError(f"Cache layers {n_layers} != text_config.num_hidden_layers {cfg_layers}")

    layer_types = getattr(cfg, "layer_types", None)
    eff_full_attn = set(full_attn_layers)
    if layer_types is not None:
        if len(layer_types) != n_layers:
            raise ValueError(f"layer_types len {len(layer_types)} != {n_layers}")
        allowed_types = {"full_attention", "linear_attention"}
        bad_types = set(layer_types) - allowed_types
        if bad_types:
            raise ValueError(f"Unexpected layer types: {bad_types}")
        eff_full_attn = {i for i, lt in enumerate(layer_types) if lt == "full_attention"}

    try:
        from transformers.cache_utils import DynamicCache

        fork = DynamicCache(config=cfg, offloading=False)
    except ModuleNotFoundError:
        if hasattr(src_cache, "update") and hasattr(src_cache, "get_seq_length"):
            fork = type(src_cache)(config=cfg, offloading=False)
        else:
            raise

    if len(fork.layers) != n_layers:
        raise RuntimeError(f"Constructed fork has {len(fork.layers)} layers, expected {n_layers}")

    for i, src in enumerate(src_cache.layers):
        if i in eff_full_attn:
            if getattr(src, "keys", None) is None or getattr(src, "values", None) is None:
                raise ValueError(f"Uninitialized Full-Attn layer {i} in source DynamicCache")
            if src.keys.numel() == 0 or src.values.numel() == 0:
                raise ValueError(f"Empty KV tensors at Full-Attn layer {i}")
            if getattr(src, "conv_states", None) is not None:
                raise ValueError(f"Unexpected conv_states on Full-Attn layer {i}")
            fork.update(src.keys.detach().clone(), src.values.detach().clone(), i)
            dst_l = fork.layers[i]
            assert dst_l.keys.data_ptr() != src.keys.data_ptr()
            assert dst_l.values.data_ptr() != src.values.data_ptr()
            assert dst_l.keys.untyped_storage().data_ptr() != src.keys.untyped_storage().data_ptr()
            assert dst_l.values.untyped_storage().data_ptr() != src.values.untyped_storage().data_ptr()
        else:
            for req_attr in ("conv_states", "recurrent_states", "has_previous_state", "record_past", "conv_kernel_size"):
                if not hasattr(src, req_attr):
                    raise ValueError(f"Unexpected DeltaNet cache layout at layer {i}: missing {req_attr}")
            if bool(src.record_past):
                raise ValueError(f"Layer {i} invalid record_past={src.record_past}")

            dst = fork.layers[i]
            state_keys = sorted(src.conv_states.keys())
            if not state_keys or set(src.recurrent_states.keys()) != set(state_keys):
                raise ValueError(f"Unexpected DeltaNet state slots at layer {i}: conv={set(src.conv_states)}, rec={set(src.recurrent_states)}")

            for s_idx in state_keys:
                if not bool(src.has_previous_state[s_idx]):
                    raise ValueError(f"Layer {i} slot {s_idx} has_previous_state=False")
                c_t = src.conv_states[s_idx]
                r_t = src.recurrent_states[s_idx]
                if c_t is None or r_t is None:
                    raise ValueError(f"Uninitialized DeltaNet state tensor at layer {i} slot {s_idx}")
                dst.update_conv_state(
                    c_t.detach().clone(),
                    state_idx=s_idx,
                    conv_kernel_size=src.conv_kernel_size[s_idx],
                )
                dst.update_recurrent_state(r_t.detach().clone(), state_idx=s_idx)
                assert dst.conv_states[s_idx].data_ptr() != c_t.data_ptr()
                assert dst.recurrent_states[s_idx].data_ptr() != r_t.data_ptr()
                assert dst.conv_states[s_idx].untyped_storage().data_ptr() != c_t.untyped_storage().data_ptr()
                assert dst.recurrent_states[s_idx].untyped_storage().data_ptr() != r_t.untyped_storage().data_ptr()
                assert bool(dst.has_previous_state[s_idx]) and not bool(dst.record_past)

            if hasattr(src, "cumulative_length_linear") and hasattr(dst, "cumulative_length_linear"):
                dst_cl = dst.cumulative_length_linear
                src_cl = src.cumulative_length_linear
                if torch.is_tensor(dst_cl) and torch.is_tensor(src_cl):
                    dst_cl.copy_(src_cl.detach().to(device=dst_cl.device, dtype=dst_cl.dtype))
                else:
                    dst.cumulative_length_linear = src_cl

    if hasattr(src_cache, "get_seq_length") and hasattr(fork, "get_seq_length"):
        if int(fork.get_seq_length()) != int(src_cache.get_seq_length()):
            raise RuntimeError(
                f"Fork seq length {int(fork.get_seq_length())} != source {int(src_cache.get_seq_length())}"
            )
    return fork


# ---------------------------------------------------------------------------
# Stage 19 Prefill, Isolated Child Fork, Parity & Bypass Helpers
# ---------------------------------------------------------------------------

def _forward_accepts_cache_kw(model: nn.Module) -> bool:
    try:
        return "cache" in inspect.signature(model.forward).parameters
    except (TypeError, ValueError):
        return False


def _extract_cache(out: Any) -> Any:
    c = getattr(out, "cache", None)
    return c if c is not None else getattr(out, "past_key_values", None)


def _get_text_config(model: nn.Module) -> Any:
    cfg = getattr(model, "config", None)
    return getattr(cfg, "text_config", cfg)


def _resolve_full_attn_layers(model: nn.Module) -> frozenset[int]:
    cfg = _get_text_config(model)
    ltypes = getattr(cfg, "layer_types", None)
    if ltypes is not None:
        return frozenset(i for i, lt in enumerate(ltypes) if lt == "full_attention")
    n_layers = int(getattr(cfg, "num_hidden_layers", 0) or 0)
    if n_layers == 32:
        return QWEN35_FULL_ATTN_LAYER_INDICES
    return frozenset(range(n_layers))


@dataclass
class PrefilledParentRecord:
    """Immutable parent prefill state for a single physical observation page."""

    parent_id: str
    page_sha256: str
    parent_seq_len: int
    gate_mode: GateMode
    gate_latched: bool
    cache: Any
    cache_sha256: str
    n_signal_tokens: int


def verify_parent_intact(parent: PrefilledParentRecord) -> bool:
    after_hash = hash_cache_bytes(parent.cache)
    if after_hash != parent.cache_sha256:
        raise RuntimeError(
            f"Parent cache mutated! parent={parent.parent_id} before={parent.cache_sha256} after={after_hash}"
        )
    return True


@torch.no_grad()
def prefill_parent_page(
    model: nn.Module,
    tokenizer: Any,
    *,
    prefix_ids: Sequence[int],
    signal_embeds: torch.Tensor | None,
    page_sha256: str,
    device: torch.device,
    dtype: torch.dtype,
    gate_mode: GateMode = "frozen",
    signal_text_ids: Sequence[int] | None = None,
) -> PrefilledParentRecord:
    """Prefill a single physical page ONCE (continuous `signal_embeds` or text `signal_text_ids`)."""
    del tokenizer
    embed_layer = model.get_input_embeddings()
    p_t = torch.tensor([list(prefix_ids)], dtype=torch.long, device=device)
    p_emb = embed_layer(p_t).to(dtype=dtype)

    if signal_embeds is not None:
        sig = signal_embeds.to(device=device, dtype=dtype)
        if sig.ndim == 2:
            sig = sig.unsqueeze(0)
        n_sig = int(sig.shape[1])
        in_emb = torch.cat([p_emb, sig], dim=1)
        sig_mask = torch.zeros((1, int(in_emb.shape[1])), dtype=torch.bool, device=device)
        sig_mask[:, len(prefix_ids) : len(prefix_ids) + n_sig] = True
    elif signal_text_ids is not None:
        st_t = torch.tensor([list(signal_text_ids)], dtype=torch.long, device=device)
        st_emb = embed_layer(st_t).to(dtype=dtype)
        n_sig = int(st_emb.shape[1])
        in_emb = torch.cat([p_emb, st_emb], dim=1)
        sig_mask = torch.zeros((1, int(in_emb.shape[1])), dtype=torch.bool, device=device)
        sig_mask[:, len(prefix_ids) : len(prefix_ids) + n_sig] = True
    else:
        raise ValueError("Provide either signal_embeds or signal_text_ids")

    seq_len = int(in_emb.shape[1])
    attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
    pos_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)

    if gate_mode == "frozen":
        gate_state = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
        latched = False
    else:
        gate_state, new_latched = build_causal_gate_mask(
            gate_mode,
            batch_size=1,
            seq_len=seq_len,
            signal_token_mask=sig_mask,
            prev_latched=torch.zeros((1,), dtype=torch.bool, device=device),
            device=device,
        )
        latched = bool(new_latched[0].item())

    with modality_gate_context(gate_state):
        out = model(
            inputs_embeds=in_emb,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            use_cache=True,
            return_dict=True,
        )
    cache = _extract_cache(out)
    if cache is None:
        raise RuntimeError("Model did not return cache during parent prefill")

    return PrefilledParentRecord(
        parent_id=f"parent_{uuid.uuid4().hex[:12]}",
        page_sha256=str(page_sha256),
        parent_seq_len=seq_len,
        gate_mode=gate_mode,
        gate_latched=latched,
        cache=cache,
        cache_sha256=hash_cache_bytes(cache),
        n_signal_tokens=n_sig,
    )


@torch.no_grad()
def fork_and_generate_strict(
    model: nn.Module,
    tokenizer: Any,
    parent: PrefilledParentRecord,
    *,
    suffix_ids: Sequence[int],
    choice_token_ids: dict[str, int],
    device: torch.device,
    dtype: torch.dtype,
    enable_thinking: bool = False,
    max_think_tokens: int = 128,
    max_answer_tokens: int = 4,
    verify_parent_immutable: bool = False,
) -> dict[str, Any]:
    """Fork an isolated read-only child cache from `parent` and execute strict raw-token-ID greedy decode."""
    t0 = time.monotonic()
    child_id = f"child_{uuid.uuid4().hex[:12]}"
    assert child_id != parent.parent_id

    text_cfg = _get_text_config(model)
    full_attn_layers = _resolve_full_attn_layers(model)
    child_cache = clone_s19_session_cache(
        parent.cache,
        text_config=text_cfg,
        full_attn_layers=full_attn_layers,
    )

    embed_layer = model.get_input_embeddings()
    s_t = torch.tensor([list(suffix_ids)], dtype=torch.long, device=device)
    s_emb = embed_layer(s_t).to(dtype=dtype)
    suf_len = int(s_emb.shape[1])
    total_len = parent.parent_seq_len + suf_len

    attn_mask = torch.ones((1, total_len), dtype=torch.long, device=device)
    pos_ids = torch.arange(parent.parent_seq_len, total_len, dtype=torch.long, device=device).unsqueeze(0)
    use_cache_kw = _forward_accepts_cache_kw(model)
    cache_kwargs = {"cache": child_cache} if use_cache_kw else {"past_key_values": child_cache}

    if parent.gate_mode == "frozen":
        gate_state = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
        step_gate = gate_state
    else:
        prev_l = torch.tensor([parent.gate_latched], dtype=torch.bool, device=device)
        gate_state, new_l = build_causal_gate_mask(
            parent.gate_mode,
            batch_size=1,
            seq_len=suf_len,
            signal_token_mask=torch.zeros((1, suf_len), dtype=torch.bool, device=device),
            prev_latched=prev_l,
            device=device,
        )
        step_gate, _ = build_causal_gate_mask(
            parent.gate_mode,
            batch_size=1,
            seq_len=1,
            signal_token_mask=torch.zeros((1, 1), dtype=torch.bool, device=device),
            prev_latched=new_l,
            device=device,
        )

    with modality_gate_context(gate_state):
        out = model(
            inputs_embeds=s_emb,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            **cache_kwargs,
            use_cache=True,
            return_dict=True,
        )

    first_logits = out.logits[0, -1, :].to(torch.float32)
    choice_logits = {k: float(first_logits[tid].item()) for k, tid in choice_token_ids.items()}
    forced_pred_diag = max(choice_logits.items(), key=lambda kv: kv[1])[0]

    eos_ids = resolve_eos_token_ids(model, tokenizer)
    think_open_id, think_close_id = resolve_think_token_ids(tokenizer)
    special_ids = resolve_special_token_ids(tokenizer)

    max_total_steps = (
        (int(max_think_tokens) + 1 + int(max_answer_tokens) + 1)
        if enable_thinking
        else (int(max_answer_tokens) + 1)
    )

    past = _extract_cache(out)
    next_id = int(torch.argmax(first_logits).item())
    gen_ids: list[int] = []
    cur_len = total_len
    saw_close = not enable_thinking
    ans_count = 0

    for _ in range(max_total_steps):
        gen_ids.append(next_id)
        if next_id in eos_ids:
            break
        if enable_thinking and not saw_close:
            if think_close_id is not None and next_id == think_close_id:
                saw_close = True
            elif len(gen_ids) > int(max_think_tokens):
                break
        else:
            ans_count += 1
            if ans_count > int(max_answer_tokens):
                break

        if len(gen_ids) >= max_total_steps:
            break

        step_mask = torch.ones((1, cur_len + 1), dtype=torch.long, device=device)
        step_pos = torch.tensor([[cur_len]], dtype=torch.long, device=device)
        sc_kw = {"cache": past} if use_cache_kw else {"past_key_values": past}
        with modality_gate_context(step_gate):
            step_out = model(
                input_ids=torch.tensor([[next_id]], dtype=torch.long, device=device),
                attention_mask=step_mask,
                position_ids=step_pos,
                **sc_kw,
                use_cache=True,
                return_dict=True,
            )
        past = _extract_cache(step_out)
        cur_len += 1
        next_id = int(torch.argmax(step_out.logits[0, -1, :]).item())

    val = validate_strict_raw_token_output(
        gen_ids,
        tokenizer=tokenizer,
        valid_choices=list(choice_token_ids.keys()),
        enable_thinking=enable_thinking,
        eos_ids=eos_ids,
        think_open_id=think_open_id,
        think_close_id=think_close_id,
        special_ids=special_ids,
        max_think_tokens=max_think_tokens,
        max_answer_tokens=max_answer_tokens,
    )

    parent_intact = True
    if verify_parent_immutable:
        parent_intact = verify_parent_intact(parent)

    return {
        "parent_id": parent.parent_id,
        "child_id": child_id,
        "parent_cache_intact": parent_intact,
        "legal": val["legal"],
        "parsed": val["parsed"],
        "invalid_reason": val["invalid_reason"],
        "forced_pred_diagnostic": forced_pred_diag,
        "choice_logits": choice_logits,
        "n_think_tokens": val["n_think_tokens"],
        "n_answer_tokens": val["n_answer_tokens"],
        "total_gen_tokens": len(gen_ids),
        "answer_raw_ids": val["answer_raw_ids"],
        "latency_s": round(time.monotonic() - t0, 4),
    }


@torch.no_grad()
def verify_fork_vs_uncached_parity(
    model: nn.Module,
    tokenizer: Any,
    *,
    prefix_ids: Sequence[int],
    signal_embeds: torch.Tensor | None,
    suffix_ids: Sequence[int],
    choice_token_ids: dict[str, int],
    device: torch.device,
    dtype: torch.dtype,
    gate_mode: GateMode = "frozen",
    signal_text_ids: Sequence[int] | None = None,
    max_logit_tol: float = 0.125,
) -> dict[str, Any]:
    """Verify parent-prefill + child-fork logits match full uncached single-pass forward."""
    parent = prefill_parent_page(
        model,
        tokenizer,
        prefix_ids=prefix_ids,
        signal_embeds=signal_embeds,
        signal_text_ids=signal_text_ids,
        page_sha256="parity_check",
        device=device,
        dtype=dtype,
        gate_mode=gate_mode,
    )
    fork_res = fork_and_generate_strict(
        model,
        tokenizer,
        parent,
        suffix_ids=suffix_ids,
        choice_token_ids=choice_token_ids,
        device=device,
        dtype=dtype,
        enable_thinking=False,
        verify_parent_immutable=True,
    )

    embed_layer = model.get_input_embeddings()
    p_emb = embed_layer(torch.tensor([list(prefix_ids)], dtype=torch.long, device=device)).to(dtype=dtype)
    s_emb = embed_layer(torch.tensor([list(suffix_ids)], dtype=torch.long, device=device)).to(dtype=dtype)
    if signal_embeds is not None:
        sig = signal_embeds.to(device=device, dtype=dtype)
        if sig.ndim == 2:
            sig = sig.unsqueeze(0)
    else:
        assert signal_text_ids is not None
        sig = embed_layer(torch.tensor([list(signal_text_ids)], dtype=torch.long, device=device)).to(dtype=dtype)
    full_emb = torch.cat([p_emb, sig, s_emb], dim=1)
    seq_len = int(full_emb.shape[1])
    attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
    pos_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)

    if gate_mode == "frozen":
        g_full = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
    else:
        sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=device)
        sig_mask[:, len(prefix_ids) : len(prefix_ids) + int(sig.shape[1])] = True
        g_full, _ = build_causal_gate_mask(
            gate_mode,
            batch_size=1,
            seq_len=seq_len,
            signal_token_mask=sig_mask,
            device=device,
        )

    with modality_gate_context(g_full):
        out_full = model(
            inputs_embeds=full_emb,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            use_cache=False,
            return_dict=True,
        )
    full_logits = out_full.logits[0, -1, :].to(torch.float32)
    full_choices = {k: float(full_logits[tid].item()) for k, tid in choice_token_ids.items()}
    max_diff = max(abs(fork_res["choice_logits"][k] - full_choices[k]) for k in choice_token_ids)
    full_forced = max(full_choices.items(), key=lambda kv: kv[1])[0]

    return {
        "max_choice_logit_diff": float(max_diff),
        "argmax_match": (fork_res["forced_pred_diagnostic"] == full_forced),
        "parent_cache_intact": fork_res["parent_cache_intact"],
        "passed": (
            max_diff <= max_logit_tol
            and fork_res["forced_pred_diagnostic"] == full_forced
            and fork_res["parent_cache_intact"]
        ),
    }


@torch.no_grad()
def verify_deceptive_text_native_bypass(
    model: nn.Module,
    tokenizer: Any,
    *,
    device: torch.device,
    ref_snapshots: Sequence[dict[str, Any]] | None = None,
    prompts: Sequence[str] = DECEPTIVE_BYPASS_PROMPTS,
) -> dict[str, Any]:
    """Verify pure-text sessions (including deceptive `<iq_signal>` text) bypass adapters bit-exactly."""
    clean_state = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
    embed_layer = model.get_input_embeddings()
    snaps: list[dict[str, Any]] = []
    for text in prompts:
        ids = tokenizer.encode(text, add_special_tokens=False)
        t_ids = torch.tensor([ids], dtype=torch.long, device=device)
        seq_len = int(t_ids.shape[1])
        attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
        pos_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)
        with modality_gate_context(clean_state):
            out = model(
                inputs_embeds=embed_layer(t_ids),
                attention_mask=attn_mask,
                position_ids=pos_ids,
                use_cache=True,
                return_dict=True,
            )
        logits_last = out.logits[0, -1, :].detach().cpu()
        snaps.append(
            {
                "logits": logits_last,
                "logits_sha256": hashlib.sha256(_tensor_raw_bytes(logits_last)).hexdigest(),
                "cache_sha256": hash_cache_bytes(_extract_cache(out)),
            }
        )

    if ref_snapshots is None:
        return {"snapshots": snaps}

    max_abs = 0.0
    logits_exact = True
    cache_exact = True
    for ref, cur in zip(ref_snapshots, snaps):
        diff = float((cur["logits"].float() - ref["logits"].float()).abs().max().item())
        max_abs = max(max_abs, diff)
        logits_exact = logits_exact and (cur["logits_sha256"] == ref["logits_sha256"])
        cache_exact = cache_exact and (cur["cache_sha256"] == ref["cache_sha256"])

    return {
        "n_prompts": len(prompts),
        "max_abs_diff": float(max_abs),
        "logits_bytes_identical": logits_exact,
        "cache_bytes_identical": cache_exact,
        "passed": (max_abs == 0.0 and logits_exact and cache_exact),
    }


def inspect_cache_telemetry(model: nn.Module, parent: PrefilledParentRecord) -> dict[str, Any]:
    """Inspect cache cursor, layer types (`full_attention` vs `linear_attention`), tensor count, and SHA-256."""
    cache = parent.cache
    seq_len = int(cache.get_seq_length()) if hasattr(cache, "get_seq_length") else int(parent.parent_seq_len)
    cfg = getattr(getattr(model, "config", None), "text_config", None) or getattr(model, "config", None)
    layer_types = list(getattr(cfg, "layer_types", []) or [])
    n_layers = int(getattr(cfg, "num_hidden_layers", len(layer_types)) or 0)
    full_attn_count = sum(1 for lt in layer_types if lt == "full_attention")
    linear_attn_count = sum(1 for lt in layer_types if lt == "linear_attention")
    return {
        "parent_id": parent.parent_id,
        "cache_class": type(cache).__name__,
        "cache_seq_length": seq_len,
        "parent_seq_len": int(parent.parent_seq_len),
        "n_layers": n_layers,
        "n_hashed_cache_tensors": len(extract_s19_cache_tensors(cache)),
        "full_attention_layers_count": full_attn_count,
        "linear_attention_layers_count": linear_attn_count,
        "layer_types": layer_types,
        "gate_mode": parent.gate_mode,
        "gate_latched": bool(parent.gate_latched),
        "cache_sha256": parent.cache_sha256,
    }


__all__ = [
    "ArchVariant",
    "DECEPTIVE_BYPASS_PROMPTS",
    "PrefilledParentRecord",
    "SYSTEM_PROMPT_S19_NOTHINK",
    "audit_s19_lora_whitelist",
    "clone_s19_session_cache",
    "collect_s19_lora_params",
    "extract_s19_cache_tensors",
    "fork_and_generate_strict",
    "hash_cache_bytes",
    "inject_s19_lora",
    "inspect_cache_telemetry",
    "load_s19_lora_weights",
    "prefill_parent_page",
    "render_chat_prefix_suffix",
    "reset_s19_lora_weights",
    "resolve_eos_token_ids",
    "resolve_single_letter_choice_ids",
    "snapshot_s19_lora_weights",
    "verify_deceptive_text_native_bypass",
    "verify_fork_vs_uncached_parity",
    "verify_parent_intact",
]
