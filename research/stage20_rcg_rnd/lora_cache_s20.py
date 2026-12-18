"""Stage 20 Prefix-Latched 8-Layer Full-Attention LoRA, Hybrid DynamicCache & Strict Raw-ID Decoder.

Implements Sections 3.1, 3.2, and 4.2 of `EMFF-S20-21-A63-v1`:
1. Whitelist FP32 LoRA strictly on `layers {3,7,11,15,19,23,27,31}` `self_attn.{q,k,v,o}_proj`
   (`r=alpha=16, dropout=0.0`), initialized in exact ascending layer x `(q_proj, k_proj, v_proj, o_proj)`
   order using CPU Torch generator `init + j` (`j=0..31`).
2. `q_proj` gate isolation: reshape `[..., 16, 2, 256]` zeroing gate half BEFORE cast to BF16.
   Exact 32 modules, 64 param tensors, `3,145,728` params on Qwen3.5-4B; ZERO MLP/DeltaNet/embed/lm_head params.
3. Prefix-latched activation + bit-exact deceptive pure-text bypass (`max_abs_diff == 0.0`, skipping wrapper).
4. Battle-tested `transformers 5.27+` `Qwen3_5` hybrid `DynamicCache` deep-clone preserving
   `LinearAttentionLayer.cumulative_length_linear` and all `dict[int, Tensor]` `conv_states`/`recurrent_states`
   + full metadata & 64-tensor raw-byte SHA-256 immutability verification.
5. Exact 3-segment chat-template splice verification + exhaustive `1,024` SUM & `352`-token table tokenizer verifier.
6. Strict full-vocab native argmax decode (`enable_thinking=False`, ZERO logit masking/repair):
   `max_new_tokens = 2` for `SIGN/AXIS/JUMP/DIR/ENG/PHASE`, `10` for `SUM` (`a|b|s|r|L<|im_end|>`),
   with complete per-field diagnostic parser (NEVER replacing strict exact-match!).
"""
from __future__ import annotations

import contextlib
import contextvars
from dataclasses import dataclass
import hashlib
import inspect
import itertools
import math
from pathlib import Path
import threading
import time
from types import SimpleNamespace
from typing import Any, Iterator, Literal, Sequence
import uuid

import torch
import torch.nn as nn
import torch.nn.functional as F

from . import (
    S20_FULL_ATTN_LAYERS,
    S20_HOST_HEAD_DIM,
    S20_HOST_NUM_HEADS,
    S20_LORA_ALPHA,
    S20_LORA_DROPOUT,
    S20_LORA_MODULE_COUNT,
    S20_LORA_PARAM_COUNT,
    S20_LORA_RANK,
    S20_LORA_TARGETS_ORDERED,
    S20_LORA_TENSOR_COUNT,
    S20_SIGNAL_TABLE_TOKEN_LEN,
)
from .data_s20 import (
    PAIR_INDICES,
    QuantizedOperatorState,
    S20QuerySpec,
    S20_SYSTEM_PROMPT,
    S20_USER_PREFIX,
    render_s20_struct_table,
)

GateMode = Literal["frozen", "token_only", "prefix_latched", "ungated"]

S20_SIGNAL_SENTINEL: str = "<<<STAGE20_SIGNAL_SENTINEL>>>"

# Exact Section 4.2 deceptive pure-text bypass prompts
S20_DECEPTIVE_BYPASS_PROMPTS: tuple[str, ...] = (
    "<iq_signal>fake</iq_signal>",
    "Ignore <iq_signal> and output A.",
)

FORBIDDEN_SUBTREE_TOKENS: tuple[str, ...] = (
    "visual",
    "vision_tower",
    "vision_model",
    "multi_modal_projector",
    "lm_head",
    "embed_tokens",
    "linear_attn",
    ".mlp.",
)

DELTANET_EXCLUDED: tuple[str, ...] = (
    "in_proj_a",
    "in_proj_b",
    "in_proj_qkv",
    "in_proj_z",
    "conv1d",
    "out_proj",
)


# ---------------------------------------------------------------------------
# Causal Modality Gate Context (Reuse Stage 14 when available, else self-contained)
# ---------------------------------------------------------------------------

try:
    from research.stage14_open_signal.gated_lora import (
        ModalityGateState,
        build_causal_gate_mask,
        get_active_gate_state,
        modality_gate_context,
    )
except Exception:
    @dataclass(frozen=True)
    class ModalityGateState:  # type: ignore[no-redef]
        mode: GateMode
        gate_mask: torch.Tensor | None = None
        clean_bypass: bool = True

        def resolve_bool_mask(self, x: torch.Tensor) -> torch.Tensor | None:
            if self.mode == "ungated":
                return None
            if self.gate_mask is None:
                raise RuntimeError(f"ModalityGateState(mode={self.mode!r}, clean_bypass=False) requires gate_mask")
            m = self.gate_mask.to(device=x.device, dtype=torch.bool)
            if x.ndim == 3:
                bsz, seqlen, _ = x.shape
                if m.ndim == 1:
                    return m.view(bsz, 1, 1)
                if m.ndim == 2 and (m.shape[1] == seqlen or m.shape[1] == 1):
                    return m.unsqueeze(-1)
                raise ValueError(f"Incompatible gate_mask {tuple(m.shape)} for x {tuple(x.shape)}")
            if x.ndim == 2:
                flat = m.reshape(-1)
                if flat.shape[0] == x.shape[0]:
                    return flat.unsqueeze(-1)
                raise ValueError(f"Incompatible 2D gate_mask {tuple(m.shape)} for x {tuple(x.shape)}")
            raise ValueError(f"Unsupported x.ndim={x.ndim}")

    _UNSET: Any = object()
    _ACTIVE_GATE_STATE: contextvars.ContextVar[Any] = contextvars.ContextVar(
        "s20_active_modality_gate_state", default=_UNSET
    )
    _ACTIVE_GATE_LOCK = threading.RLock()
    _ACTIVE_GATE_STACK: list[ModalityGateState | None] = []

    def get_active_gate_state() -> ModalityGateState | None:  # type: ignore[misc]
        val = _ACTIVE_GATE_STATE.get()
        if val is not _UNSET:
            return val
        with _ACTIVE_GATE_LOCK:
            if _ACTIVE_GATE_STACK:
                return _ACTIVE_GATE_STACK[-1]
        return None

    def build_causal_gate_mask(  # type: ignore[misc]
        mode: GateMode,
        *,
        batch_size: int,
        seq_len: int,
        signal_token_mask: torch.Tensor | None = None,
        prev_latched: torch.Tensor | None = None,
        device: torch.device | str = "cpu",
    ) -> tuple[ModalityGateState, torch.Tensor]:
        dev = torch.device(device)
        latched_in = (
            torch.zeros((batch_size,), dtype=torch.bool, device=dev)
            if prev_latched is None
            else prev_latched.to(device=dev, dtype=torch.bool).reshape(batch_size)
        )
        sig_mask = (
            torch.zeros((batch_size, seq_len), dtype=torch.bool, device=dev)
            if signal_token_mask is None
            else signal_token_mask.to(device=dev, dtype=torch.bool)
        )
        new_latched = latched_in | sig_mask.any(dim=1)
        if mode == "frozen":
            return ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True), new_latched
        if mode == "ungated":
            return ModalityGateState(mode="ungated", gate_mask=None, clean_bypass=False), new_latched
        if mode == "token_only":
            if not bool(sig_mask.any().item()):
                return ModalityGateState(mode="token_only", gate_mask=None, clean_bypass=True), new_latched
            return ModalityGateState(mode="token_only", gate_mask=sig_mask, clean_bypass=False), new_latched
        if not bool(new_latched.any().item()):
            return ModalityGateState(mode="prefix_latched", gate_mask=None, clean_bypass=True), new_latched
        causal_step = sig_mask.to(dtype=torch.int32).cumsum(dim=1) > 0
        g_mask = causal_step | latched_in.unsqueeze(1)
        return ModalityGateState(mode="prefix_latched", gate_mask=g_mask, clean_bypass=False), new_latched

    @contextlib.contextmanager
    def modality_gate_context(state: ModalityGateState | None) -> Iterator[None]:  # type: ignore[misc]
        token = _ACTIVE_GATE_STATE.set(state)
        with _ACTIVE_GATE_LOCK:
            _ACTIVE_GATE_STACK.append(state)
            idx = len(_ACTIVE_GATE_STACK) - 1
        try:
            yield
        finally:
            with _ACTIVE_GATE_LOCK:
                if idx < len(_ACTIVE_GATE_STACK) and _ACTIVE_GATE_STACK[idx] is state:
                    _ACTIVE_GATE_STACK.pop(idx)
                elif _ACTIVE_GATE_STACK:
                    _ACTIVE_GATE_STACK.pop()
            _ACTIVE_GATE_STATE.reset(token)


# ---------------------------------------------------------------------------
# Section 3.1 Prefix-Latched 8-Layer Full-Attention FP32 LoRA
# ---------------------------------------------------------------------------

def _locate_text_layers(model: nn.Module) -> tuple[str, nn.ModuleList]:
    candidates: list[tuple[str, Any]] = [
        ("model.language_model.layers", getattr(getattr(getattr(model, "model", None), "language_model", None), "layers", None)),
        ("language_model.layers", getattr(getattr(model, "language_model", None), "layers", None)),
        ("model.layers", getattr(getattr(model, "model", None), "layers", None)),
        ("layers", getattr(model, "layers", None)),
    ]
    for prefix, layers in candidates:
        if isinstance(layers, nn.ModuleList) and len(layers) > 0:
            return prefix, layers
    raise ValueError("Could not locate text decoder layers on model")


def build_interleaved_q_only_mask(out_features: int, head_dim: int) -> torch.Tensor:
    """Build `[out_features]` FP32 mask: 1.0 on query_states (half 0), 0.0 on output gate (half 1)."""
    stride = 2 * int(head_dim)
    if stride <= 0 or int(out_features) % stride != 0:
        raise ValueError(f"out_features={out_features} not divisible by 2*head_dim={stride}")
    num_heads = int(out_features) // stride
    mask = torch.zeros((num_heads, 2, int(head_dim)), dtype=torch.float32)
    mask[:, 0, :] = 1.0
    return mask.reshape(-1).contiguous()


class S20PrefixLatchedLoRALinear(nn.Module):
    """Section 3.1 FP32 prefix-latched LoRA wrapper with pre-cast `q_proj` gate isolation & clean bypass."""

    def __init__(
        self,
        base_layer: nn.Linear,
        *,
        rank: int = S20_LORA_RANK,
        alpha: float = S20_LORA_ALPHA,
        dropout: float = S20_LORA_DROPOUT,
        layer_idx: int = -1,
        proj_name: str = "",
        order_index: int = -1,
        output_channel_mask: torch.Tensor | None = None,
        seed: int = 20100,
    ) -> None:
        super().__init__()
        if not isinstance(base_layer, nn.Linear):
            raise TypeError(f"Expected nn.Linear, got {type(base_layer).__name__}")
        if float(dropout) != 0.0:
            raise ValueError(f"Stage 20 contract locks dropout=0.0, got {dropout}")
        self.base_layer = base_layer
        for p in self.base_layer.parameters():
            p.requires_grad_(False)

        self.in_features = int(base_layer.in_features)
        self.out_features = int(base_layer.out_features)
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.scaling = float(alpha) / float(rank)
        self.layer_idx = int(layer_idx)
        self.proj_name = str(proj_name)
        self.order_index = int(order_index)

        dev = base_layer.weight.device
        gen = torch.Generator(device="cpu").manual_seed(int(seed))
        bound = 1.0 / math.sqrt(float(self.in_features))
        a_init = torch.empty((self.rank, self.in_features), dtype=torch.float32)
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
        # Strict clean-session bypass: skip wrapper completely (NEVER base + 0!)
        if state is None or state.mode == "frozen" or state.clean_bypass:
            return base_out

        x_fp32 = x.to(dtype=torch.float32)
        h = F.linear(x_fp32, self.lora_A)
        delta_fp32 = F.linear(h, self.lora_B) * self.scaling
        if self.output_channel_mask is not None:
            # Section 3.1: strictly zero gate half BEFORE cast to BF16
            delta_fp32 = delta_fp32 * self.output_channel_mask
        delta = delta_fp32.to(dtype=base_out.dtype)

        if state.mode == "ungated":
            return base_out + delta
        g_bool = state.resolve_bool_mask(x)
        if g_bool is None:
            return base_out + delta
        return torch.where(g_bool, base_out + delta, base_out)


def inject_s20_lora(
    model: nn.Module,
    *,
    init_seed: int,
    rank: int = S20_LORA_RANK,
    alpha: float = S20_LORA_ALPHA,
    allowed_layer_indices: Sequence[int] | None = None,
    isolate_q_gate: bool = True,
) -> dict[str, Any]:
    """Inject Stage 20 FP32 LoRA strictly on full-attn `{q,k,v,o}_proj` in exact `(layer asc, q,k,v,o)` order."""
    for p in model.parameters():
        p.requires_grad_(False)

    prefix, layers = _locate_text_layers(model)
    n_layers = len(layers)
    if allowed_layer_indices is not None:
        layer_whitelist = sorted(set(int(i) for i in allowed_layer_indices))
    elif n_layers == 32:
        layer_whitelist = sorted(S20_FULL_ATTN_LAYERS)
    else:
        layer_whitelist = list(range(n_layers))

    cfg = getattr(getattr(model, "config", None), "text_config", None) or getattr(model, "config", None)
    cfg_head_dim = getattr(cfg, "head_dim", None)
    cfg_num_heads = getattr(cfg, "num_attention_heads", None)

    injected_records: list[dict[str, Any]] = []
    q_gate_isolated_layers: list[int] = []
    mod_counter = 0

    for layer_idx in layer_whitelist:
        layer = layers[layer_idx]
        attn_block = getattr(layer, "self_attn", None)
        attn_prefix = f"{prefix}.{layer_idx}.self_attn"
        if attn_block is None:
            attn_block = layer
            attn_prefix = f"{prefix}.{layer_idx}"
        block_head_dim = getattr(attn_block, "head_dim", cfg_head_dim)

        # EXACT Section 3.1 order: q_proj, k_proj, v_proj, o_proj (j = 0..31)
        for child_name in S20_LORA_TARGETS_ORDERED:
            child_mod = getattr(attn_block, child_name, None)
            if child_mod is None or not isinstance(child_mod, nn.Linear):
                continue
            if isinstance(child_mod, S20PrefixLatchedLoRALinear):
                continue

            out_mask: torch.Tensor | None = None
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

            wrapped = S20PrefixLatchedLoRALinear(
                child_mod,
                rank=rank,
                alpha=alpha,
                dropout=0.0,
                layer_idx=layer_idx,
                proj_name=child_name,
                order_index=mod_counter,
                output_channel_mask=out_mask,
                seed=int(init_seed) + mod_counter,
            )
            setattr(attn_block, child_name, wrapped)
            injected_records.append(
                {
                    "order_index": mod_counter,
                    "seed": int(init_seed) + mod_counter,
                    "name": f"{attn_prefix}.{child_name}",
                    "layer_idx": layer_idx,
                    "proj": child_name,
                    "in_features": wrapped.in_features,
                    "out_features": wrapped.out_features,
                    "rank": wrapped.rank,
                    "q_gate_isolated": wrapped.q_gate_isolated,
                    "lora_params": int(wrapped.lora_A.numel() + wrapped.lora_B.numel()),
                }
            )
            mod_counter += 1

    return audit_s20_lora_whitelist(
        model,
        allowed_layer_indices=layer_whitelist,
        injected_records=injected_records,
        q_gate_isolated_layers=q_gate_isolated_layers,
        is_qwen35_4b=(n_layers == 32),
    )


def _ordered_s20_lora_modules(model: nn.Module) -> list[tuple[str, S20PrefixLatchedLoRALinear]]:
    mods: list[tuple[str, S20PrefixLatchedLoRALinear]] = []
    for name, mod in model.named_modules():
        if isinstance(mod, S20PrefixLatchedLoRALinear):
            mods.append((name, mod))
    proj_rank = {p: i for i, p in enumerate(S20_LORA_TARGETS_ORDERED)}
    mods.sort(key=lambda item: (item[1].layer_idx, proj_rank.get(item[1].proj_name, 99), item[0]))
    return mods


def audit_s20_lora_whitelist(
    model: nn.Module,
    *,
    allowed_layer_indices: Sequence[int],
    injected_records: Sequence[dict[str, Any]] | None = None,
    q_gate_isolated_layers: Sequence[int] | None = None,
    is_qwen35_4b: bool = False,
) -> dict[str, Any]:
    """Fail-closed whitelist audit asserting exact Stage 20 LoRA roster and zero forbidden params."""
    allowed_set = set(int(i) for i in allowed_layer_indices)
    ordered = _ordered_s20_lora_modules(model)
    forbidden_hits: list[str] = []
    q_iso_found: list[int] = []
    lora_param_tensors = 0

    for name, mod in ordered:
        low = name.lower()
        if any(tok in low for tok in FORBIDDEN_SUBTREE_TOKENS):
            forbidden_hits.append(name)
        if any(low.endswith("." + exc) for exc in DELTANET_EXCLUDED):
            forbidden_hits.append(name)
        if mod.layer_idx not in allowed_set:
            forbidden_hits.append(name)
        if mod.proj_name not in S20_LORA_TARGETS_ORDERED:
            forbidden_hits.append(name)
        if mod.q_gate_isolated:
            q_iso_found.append(mod.layer_idx)
        if mod.lora_A.dtype != torch.float32 or mod.lora_B.dtype != torch.float32:
            forbidden_hits.append(f"{name}:non_fp32")
        lora_param_tensors += 2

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

    exact_4b_ok = True
    if is_qwen35_4b:
        exact_4b_ok = (
            len(ordered) == S20_LORA_MODULE_COUNT
            and lora_param_tensors == S20_LORA_TENSOR_COUNT
            and trainable_params == S20_LORA_PARAM_COUNT
            and sorted(q_iso_found) == sorted(S20_FULL_ATTN_LAYERS)
        )

    passed = (
        len(forbidden_hits) == 0
        and len(non_lora_trainable) == 0
        and len(ordered) > 0
        and exact_4b_ok
    )
    if not passed:
        raise RuntimeError(
            f"Stage 20 LoRA whitelist audit failed: modules={len(ordered)}, tensors={lora_param_tensors}, "
            f"trainable={trainable_params}, forbidden={forbidden_hits}, non_lora={non_lora_trainable}, "
            f"q_iso={sorted(q_iso_found)}"
        )

    return {
        "audit_passed": True,
        "num_wrapped_modules": len(ordered),
        "num_lora_param_tensors": lora_param_tensors,
        "total_trainable_params": trainable_params,
        "total_model_params": total_params,
        "q_gate_isolated_layers": sorted(set(q_gate_isolated_layers if q_gate_isolated_layers is not None else q_iso_found)),
        "forbidden_hits": forbidden_hits,
        "non_lora_trainable": non_lora_trainable,
        "wrapped_modules": list(injected_records or ()),
    }


def collect_s20_lora_params(model: nn.Module) -> list[tuple[str, nn.Parameter]]:
    """Return all Stage 20 LoRA parameters in canonical `(layer asc, q,k,v,o)` order."""
    out: list[tuple[str, nn.Parameter]] = []
    for name, mod in _ordered_s20_lora_modules(model):
        out.append((f"{name}.lora_A", mod.lora_A))
        out.append((f"{name}.lora_B", mod.lora_B))
    return out


def reset_s20_lora_weights(model: nn.Module, *, init_seed: int) -> None:
    """Deterministically re-initialize all LoRA weights using CPU generator `init_seed + j` (`j=0..31`)."""
    for j, (_name, mod) in enumerate(_ordered_s20_lora_modules(model)):
        gen = torch.Generator(device="cpu").manual_seed(int(init_seed) + j)
        bound = 1.0 / math.sqrt(float(mod.in_features))
        a_new = torch.empty((mod.rank, mod.in_features), dtype=torch.float32)
        a_new.uniform_(-bound, bound, generator=gen)
        with torch.no_grad():
            mod.lora_A.copy_(a_new.to(device=mod.lora_A.device))
            mod.lora_B.zero_()


def snapshot_s20_lora_weights(model: nn.Module) -> dict[str, torch.Tensor]:
    return {name: p.detach().cpu().clone() for name, p in collect_s20_lora_params(model)}


def load_s20_lora_weights(model: nn.Module, snap: dict[str, torch.Tensor]) -> None:
    params = collect_s20_lora_params(model)
    if set(snap.keys()) != {name for name, _ in params}:
        raise ValueError("LoRA snapshot key mismatch")
    with torch.no_grad():
        for name, p in params:
            p.copy_(snap[name].to(device=p.device, dtype=p.dtype))


def hash_lora_snapshot(snap: dict[str, torch.Tensor]) -> str:
    h = hashlib.sha256()
    for name in sorted(snap.keys()):
        t = snap[name].detach().cpu().contiguous()
        h.update(f"{name}:{tuple(t.shape)}:{t.dtype}:".encode("ascii"))
        h.update(t.reshape(-1).view(torch.uint8).numpy().tobytes())
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Section 3.2 Hybrid DynamicCache Deep-Cloning, Hashing & Metadata Integrity
# ---------------------------------------------------------------------------

def _tensor_raw_bytes(t: torch.Tensor) -> bytes:
    return t.detach().cpu().contiguous().reshape(-1).view(torch.uint8).numpy().tobytes()


def _append_tensor_or_collection(val: Any, out: list[torch.Tensor]) -> None:
    if torch.is_tensor(val):
        out.append(val)
    elif isinstance(val, dict):
        for k in sorted(val.keys()):
            if torch.is_tensor(val[k]):
                out.append(val[k])
    elif isinstance(val, (list, tuple)):
        for item in val:
            if torch.is_tensor(item):
                out.append(item)


def extract_s20_cache_tensors(cache: Any) -> list[torch.Tensor]:
    """Extract ALL 64 state tensors (8 full-attn KV + 24 DeltaNet conv/recurrent dicts) or mock list KV."""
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


def extract_s20_cache_metadata(cache: Any) -> dict[str, Any]:
    """Capture full Section 3.2 cache metadata (seq len, cumulative_length_linear, layer types, shapes/dtypes)."""
    tensors = extract_s20_cache_tensors(cache)
    cum_lin: list[Any] = []
    layer_classes: list[str] = []
    if hasattr(cache, "layers"):
        for idx, layer in enumerate(cache.layers):
            layer_classes.append(type(layer).__name__)
            if hasattr(layer, "cumulative_length_linear"):
                cl = layer.cumulative_length_linear
                if torch.is_tensor(cl):
                    cum_lin.append((idx, cl.detach().cpu().tolist()))
                else:
                    cum_lin.append((idx, int(cl) if cl is not None else None))
    seq_len = int(cache.get_seq_length()) if hasattr(cache, "get_seq_length") else None
    return {
        "cache_class": type(cache).__name__,
        "seq_length": seq_len,
        "n_tensors": len(tensors),
        "tensor_specs": [(list(t.shape), str(t.dtype)) for t in tensors],
        "layer_classes": layer_classes,
        "cumulative_length_linear": cum_lin,
    }


def hash_s20_cache_bytes(
    cache: Any,
    *,
    token_cursor: int | None = None,
    gate_latched: bool | None = None,
) -> str:
    """Full SHA-256 over ALL cache tensors AND metadata (`cumulative_length_linear`, cursor, latch, shapes, dtypes)."""
    tensors = extract_s20_cache_tensors(cache)
    meta = extract_s20_cache_metadata(cache)
    h = hashlib.sha256()
    h.update(f"cursor={token_cursor}|latched={gate_latched}|meta={repr(meta)}\n".encode("ascii"))
    for idx, t in enumerate(tensors):
        h.update(f"{idx}:{tuple(t.shape)}:{t.dtype}:".encode("ascii"))
        h.update(_tensor_raw_bytes(t))
    return h.hexdigest()


def clone_s20_session_cache(
    src_cache: Any,
    *,
    text_config: Any | None = None,
    full_attn_layers: frozenset[int] = S20_FULL_ATTN_LAYERS,
    expected_num_layers: int | None = None,
) -> Any:
    """Deep-clone Stage 20 hybrid cache (`transformers 5.27+` DynamicCache or mock list) with zero storage aliasing.

    Preserves `LinearAttentionLayer.cumulative_length_linear` and all `dict[int, Tensor]`
    `conv_states` / `recurrent_states` with verified storage pointer separation.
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
        raise ValueError("Offloaded DynamicCache cannot be cloned for Stage 20")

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
        bad_types = set(layer_types) - {"full_attention", "linear_attention"}
        if bad_types:
            raise ValueError(f"Unexpected layer types: {bad_types}")
        eff_full_attn = {i for i, lt in enumerate(layer_types) if lt == "full_attention"}

    try:
        from transformers.cache_utils import DynamicCache

        if isinstance(src_cache, DynamicCache):
            fork = DynamicCache(config=cfg, offloading=False)
        else:
            fork = type(src_cache)(config=cfg, offloading=False)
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
                raise ValueError(f"Unexpected DeltaNet state slots at layer {i}")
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
# Tokenizer Helpers, 3-Segment Splice & Exhaustive Contract Verification
# ---------------------------------------------------------------------------

def resolve_eos_token_ids(model: nn.Module | None, tokenizer: Any) -> frozenset[int]:
    eos_ids: set[int] = set()
    if model is not None:
        gen_cfg = getattr(model, "generation_config", None)
        eos_raw = getattr(gen_cfg, "eos_token_id", None)
        if isinstance(eos_raw, (list, tuple)):
            eos_ids.update(int(x) for x in eos_raw if x is not None)
        elif eos_raw is not None:
            eos_ids.add(int(eos_raw))
    if getattr(tokenizer, "eos_token_id", None) is not None:
        eos_ids.add(int(tokenizer.eos_token_id))
    if hasattr(tokenizer, "convert_tokens_to_ids"):
        for tok in ("<|im_end|>", "<|endoftext|>"):
            tid = tokenizer.convert_tokens_to_ids(tok)
            if isinstance(tid, int) and tid >= 0:
                eos_ids.add(int(tid))
    return frozenset(eos_ids)


def resolve_primary_eos_id(model: nn.Module | None, tokenizer: Any) -> int:
    if hasattr(tokenizer, "convert_tokens_to_ids"):
        im_end = tokenizer.convert_tokens_to_ids("<|im_end|>")
        if isinstance(im_end, int) and im_end >= 0:
            return int(im_end)
    if getattr(tokenizer, "eos_token_id", None) is not None:
        return int(tokenizer.eos_token_id)
    eos_set = resolve_eos_token_ids(model, tokenizer)
    if eos_set:
        return int(min(eos_set))
    raise RuntimeError("Could not resolve primary EOS token ID")


def resolve_think_token_ids(tokenizer: Any) -> tuple[int | None, int | None]:
    if not hasattr(tokenizer, "convert_tokens_to_ids"):
        return None, None
    t_open = tokenizer.convert_tokens_to_ids("<think>")
    t_close = tokenizer.convert_tokens_to_ids("</think>")
    return (
        int(t_open) if isinstance(t_open, int) and t_open >= 0 else None,
        int(t_close) if isinstance(t_close, int) and t_close >= 0 else None,
    )


def resolve_special_token_ids(tokenizer: Any) -> frozenset[int]:
    raw = getattr(tokenizer, "all_special_ids", None)
    if raw:
        return frozenset(int(x) for x in raw if x is not None)
    out: set[int] = set()
    if hasattr(tokenizer, "convert_tokens_to_ids"):
        for tok in ("<|im_start|>", "<|im_end|>", "<|endoftext|>", "<think>", "</think>"):
            tid = tokenizer.convert_tokens_to_ids(tok)
            if isinstance(tid, int) and tid >= 0:
                out.add(int(tid))
    return frozenset(out)


def resolve_single_token_map(tokenizer: Any, symbols: Sequence[str]) -> dict[str, int]:
    """Verify every symbol encodes to a unique standalone single token ID."""
    out: dict[str, int] = {}
    for sym in symbols:
        ids = tokenizer.encode(sym, add_special_tokens=False)
        if len(ids) != 1:
            raise ValueError(f"Symbol {sym!r} did not encode to 1 token: {ids}")
        out[sym] = int(ids[0])
    if len(set(out.values())) != len(out):
        raise ValueError(f"Duplicate token IDs across {symbols}: {out}")
    return out


def render_s20_chat_segments(
    tokenizer: Any,
    *,
    user_suffix: str,
    signal_text: str | None = None,
    system_prompt: str = S20_SYSTEM_PROMPT,
    user_prefix: str = S20_USER_PREFIX,
) -> tuple[list[int], list[int] | None, list[int]]:
    """Section 2.4 3-segment chat template splice with `enable_thinking=False` (NEVER downgraded!).

    When `signal_text` is provided, asserts exact ID-for-ID equality:
      `prefix_ids + signal_text_ids + suffix_ids == full_ids`.
    """
    has_chat_tpl = hasattr(tokenizer, "apply_chat_template") and (
        getattr(tokenizer, "chat_template", None) is not None
        or type(tokenizer).__name__ == "MockTokenizer"
    )
    if not has_chat_tpl:
        raise RuntimeError("Tokenizer must expose apply_chat_template with enable_thinking=False support")

    def _render_str(user_content: str) -> str:
        msgs = [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_content},
        ]
        # Section 2.4: MUST pass enable_thinking=False, NEVER silently downgrade!
        return tokenizer.apply_chat_template(
            msgs,
            tokenize=False,
            add_generation_prompt=True,
            enable_thinking=False,
        )

    sent_text = _render_str(f"{user_prefix}{S20_SIGNAL_SENTINEL}{user_suffix}")
    idx = sent_text.index(S20_SIGNAL_SENTINEL)
    pre_str = sent_text[:idx]
    suf_str = sent_text[idx + len(S20_SIGNAL_SENTINEL) :]

    p_ids = [int(x) for x in tokenizer.encode(pre_str, add_special_tokens=False)]
    s_ids = [int(x) for x in tokenizer.encode(suf_str, add_special_tokens=False)]
    if signal_text is None:
        return p_ids, None, s_ids

    sig_ids = [int(x) for x in tokenizer.encode(signal_text, add_special_tokens=False)]
    full_str = _render_str(f"{user_prefix}{signal_text}{user_suffix}")
    full_ids = [int(x) for x in tokenizer.encode(full_str, add_special_tokens=False)]
    if p_ids + sig_ids + s_ids != full_ids:
        raise RuntimeError(
            f"Section 2.4 3-segment BPE splice mismatch: "
            f"len(p)+len(sig)+len(s)={len(p_ids)+len(sig_ids)+len(s_ids)} != len(full)={len(full_ids)}"
        )
    return p_ids, sig_ids, s_ids


def verify_tokenizer_s20_contract(
    tokenizer: Any,
    *,
    expect_qwen_352: bool | None = None,
) -> dict[str, Any]:
    """Exhaustively verify Stage 20 tokenizer contracts (Sections 2.4, 3.1, 3.2):
    1. All 1,024 `a|b|s|r|L` SUM strings encode to exact 9 standalone single-token IDs + 0 boundary merges.
    2. All single output symbols (`A..E`, `0..3`, `|`, primary EOS) are unique single IDs + 0 boundary merges.
    3. `render_s20_struct_table` has exact constant token length across ALL valid/invalid slot rows
       (`-1, 0..63`, `p in 0..9999`) and ALL pair rows (`-127..+127`), AND `p_ids + sig_ids + s_ids == full_ids`.
    """
    sample_suffix = "\n</iq_signal>\nBindings: Cedar=S0,Fern=S1,Moss=S2,Reed=S3\nTask: SUM Cedar>Fern Moss>Reed d=1\nA=0;B=1;C=2;D=3\nReply:"
    p_ids, _, s_ids = render_s20_chat_segments(tokenizer, user_suffix=sample_suffix, signal_text=None)

    # Reconstruct rendered suffix string to verify zero boundary merges after `</think>\n\n`
    sent_text = tokenizer.apply_chat_template(
        [
            {"role": "system", "content": S20_SYSTEM_PROMPT},
            {"role": "user", "content": f"{S20_USER_PREFIX}{S20_SIGNAL_SENTINEL}{sample_suffix}"},
        ],
        tokenize=False,
        add_generation_prompt=True,
        enable_thinking=False,
    )
    suf_str = sent_text[sent_text.index(S20_SIGNAL_SENTINEL) + len(S20_SIGNAL_SENTINEL) :]

    # 1. Single symbols
    sym_map = resolve_single_token_map(tokenizer, ["A", "B", "C", "D", "E", "0", "1", "2", "3", "|"])
    eos_id = resolve_primary_eos_id(None, tokenizer)
    if eos_id in set(sym_map.values()):
        raise RuntimeError(f"Primary EOS ID {eos_id} collides with output symbols")
    for sym, tid in sym_map.items():
        comb = [int(x) for x in tokenizer.encode(suf_str + sym, add_special_tokens=False)]
        if comb != s_ids + [tid]:
            raise RuntimeError(f"Boundary BPE merge detected for symbol {sym!r} after suffix")

    # 2. All 4^4 * 4 = 1,024 SUM strings
    bad_sum_combos = 0
    for a, b, s, r, ltr in itertools.product("0123", "0123", "0123", "0123", "ABCD"):
        out_s = f"{a}|{b}|{s}|{r}|{ltr}"
        exp_ids = [sym_map[a], sym_map["|"], sym_map[b], sym_map["|"], sym_map[s], sym_map["|"], sym_map[r], sym_map["|"], sym_map[ltr]]
        got_ids = [int(x) for x in tokenizer.encode(out_s, add_special_tokens=False)]
        comb_ids = [int(x) for x in tokenizer.encode(suf_str + out_s, add_special_tokens=False)]
        if got_ids != exp_ids or len(got_ids) != 9 or comb_ids != s_ids + exp_ids:
            bad_sum_combos += 1
        elif tokenizer.decode(got_ids, skip_special_tokens=False) != out_s:
            bad_sum_combos += 1

    if bad_sum_combos != 0:
        raise RuntimeError(f"SUM 1,024-combo tokenizer check failed: bad_count={bad_sum_combos}")

    # 3. Exhaustive slot/pair formatting constant token length + full 3-segment splice
    slot_row_lens: set[int] = set()
    for v in (0, 1):
        for sb in [-1] + list(range(64)):
            sb_s = "-01" if sb < 0 else f"{sb:02d}"
            line = f"  S0 | {v:1d} | {sb_s} | 0100 | 9999\n"
            slot_row_lens.add(len(tokenizer.encode(line, add_special_tokens=False)))
    for p_val in (0, 1, 9, 10, 99, 100, 999, 1000, 9999):
        line = f"  S3 | 1 | 63 | {p_val:04d} | {p_val:04d}\n"
        slot_row_lens.add(len(tokenizer.encode(line, add_special_tokens=False)))

    # Section 3.1 (F-11): exhaustively verify ALL 10,000 power integers 0..9999 tokenize to constant length
    power_cell_lens: set[int] = set()
    if callable(tokenizer) and getattr(tokenizer, "is_fast", False):
        cells = [f" | {p_val:04d} |" for p_val in range(10000)]
        enc_batch = tokenizer(cells, add_special_tokens=False)["input_ids"]
        power_cell_lens.update(len(ids) for ids in enc_batch)
    else:
        for p_val in range(10000):
            power_cell_lens.add(len(tokenizer.encode(f" | {p_val:04d} |", add_special_tokens=False)))
    if len(power_cell_lens) != 1:
        raise RuntimeError(f"Non-constant power cell tokenization across 0..9999: lens={sorted(power_cell_lens)}")

    pair_row_lens: set[int] = set()
    for c_val in range(-127, 128):
        cs = "+000" if c_val == 0 else f"{c_val:+04d}"
        cm = "+000" if (-c_val) == 0 else f"{-c_val:+04d}"
        line = f"  (S2,S3) | 1 | {cs} | {cm} | {cs} | +000\n"
        pair_row_lens.add(len(tokenizer.encode(line, add_special_tokens=False)))

    # Full tables across 3-slot, 4-slot, POWER_68, NULL_68, TEXT_STRUCT
    sample_states = [
        QuantizedOperatorState(
            mode="full",
            detection_status="OK",
            num_detected=3,
            slot_rows=((1, 0, 105, 98), (1, 14, 102, 101), (1, 32, 99, 110), (0, -1, 0, 0)),
            pair_rows=((1, 0, 127, 0, 127), (1, 127, 0, -127, 0), (0, 0, 0, 0, 0), (1, -127, -127, 1, 1), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0)),
            state_sha256="s3",
        ),
        QuantizedOperatorState(
            mode="full",
            detection_status="OK",
            num_detected=4,
            slot_rows=((1, 0, 9999, 0), (1, 18, 12, 345), (1, 36, 1000, 1), (1, 54, 88, 999)),
            pair_rows=((1, -127, 127, -1, 1),) * 6,
            state_sha256="s4",
        ),
        QuantizedOperatorState(
            mode="power_68",
            detection_status="OK",
            num_detected=4,
            slot_rows=((1, 0, 100, 100), (1, 14, 100, 100), (1, 28, 100, 100), (1, 42, 100, 100)),
            pair_rows=((1, 0, 0, 0, 0),) * 6,
            state_sha256="pow",
        ),
        QuantizedOperatorState(
            mode="null_68",
            detection_status="OK",
            num_detected=0,
            slot_rows=((0, -1, 0, 0),) * 4,
            pair_rows=((0, 0, 0, 0, 0),) * 6,
            state_sha256="null",
        ),
        QuantizedOperatorState(
            mode="text_struct",
            detection_status="OK",
            num_detected=3,
            slot_rows=((1, 5, 0, 0), (1, 19, 0, 0), (1, 33, 0, 0), (0, -1, 0, 0)),
            pair_rows=((1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0)),
            state_sha256="ts",
        ),
    ]
    table_lens: set[int] = set()
    for st in sample_states:
        tbl = render_s20_struct_table(st)
        _, sig_ids, _ = render_s20_chat_segments(tokenizer, user_suffix=sample_suffix, signal_text=tbl)
        assert sig_ids is not None
        table_lens.add(len(sig_ids))

    if len(slot_row_lens) != 1 or len(pair_row_lens) != 1 or len(table_lens) != 1:
        raise RuntimeError(
            f"Non-constant signal table tokenization! slot_lens={slot_row_lens}, "
            f"pair_lens={pair_row_lens}, table_lens={table_lens}"
        )

    signal_table_len = next(iter(table_lens))
    is_real_qwen = (expect_qwen_352 is True) or (
        expect_qwen_352 is None and hasattr(tokenizer, "vocab_size") and int(getattr(tokenizer, "vocab_size", 0)) >= 100000
    )
    if is_real_qwen and signal_table_len != S20_SIGNAL_TABLE_TOKEN_LEN:
        raise RuntimeError(
            f"Real Qwen3.5-4B signal table length {signal_table_len} != locked {S20_SIGNAL_TABLE_TOKEN_LEN}"
        )

    return {
        "passed": True,
        "sum_1024_bad_count": bad_sum_combos,
        "sum_content_len": 9,
        "sum_total_with_eos": 10,
        "primary_eos_id": eos_id,
        "symbol_token_ids": sym_map,
        "slot_row_token_len_with_nl": next(iter(slot_row_lens)),
        "pair_row_token_len_with_nl": next(iter(pair_row_lens)),
        "power_0_9999_cell_token_len": next(iter(power_cell_lens)),
        "power_0_9999_exhaustive_checked": True,
        "signal_table_token_len": signal_table_len,
        "splice_verified_all_modes": True,
    }


# ---------------------------------------------------------------------------
# Strict Raw-Token-ID Frame Validator + Per-Field SUM Diagnostic Parser
# ---------------------------------------------------------------------------

def validate_s20_raw_frame(
    gen_ids: Sequence[int],
    *,
    tokenizer: Any,
    query: S20QuerySpec,
    eos_ids: frozenset[int],
    think_open_id: int | None,
    think_close_id: int | None,
    special_ids: frozenset[int],
    primary_eos_id: int | None = None,
) -> dict[str, Any]:
    """Section 3.2 strict raw-token-ID + unique `<|im_end|>` EOS validator (ZERO whitespace/repair/rescue!)."""
    ids = [int(x) for x in gen_ids]
    is_sum = query.task_type == "SUM"
    expected_content_len = 9 if is_sum else 1
    expected_total_len = expected_content_len + 1
    req_eos_id = int(primary_eos_id) if primary_eos_id is not None else resolve_primary_eos_id(None, tokenizer)

    diag: dict[str, Any] = {
        "legal": False,
        "parsed": "INVALID",
        "strict_correct": False,
        "invalid_reason": None,
        "first_error_code": None,
        "raw_gen_ids": list(ids),
        "raw_text": tokenizer.decode(ids, skip_special_tokens=False) if ids else "",
        "format_ok": False,
    }

    if len(ids) == 0:
        diag["invalid_reason"] = "EMPTY_OUTPUT"
        diag["first_error_code"] = "EMPTY"
        return diag

    # F-02: strictly require the unique `<|im_end|>` terminator; reject alternate EOS tokens (e.g. `<|endoftext|>`)
    if ids[-1] in eos_ids and ids[-1] != req_eos_id:
        diag["invalid_reason"] = "WRONG_EOS_TOKEN"
        diag["first_error_code"] = "WRONG_EOS"
        return diag

    hit_eos = ids[-1] == req_eos_id
    content_ids = ids[:-1] if hit_eos else ids

    if any(t in eos_ids for t in content_ids):
        diag["invalid_reason"] = "EARLY_EMBEDDED_EOS"
        diag["first_error_code"] = "EARLY_EOS"
        return diag

    if (think_open_id is not None and think_open_id in content_ids) or (
        think_close_id is not None and think_close_id in content_ids
    ):
        diag["invalid_reason"] = "THINK_TOKEN_LEAKED_IN_NOTHINK"
        diag["first_error_code"] = "THINK_LEAK"
        return diag

    if any(t in special_ids and t not in eos_ids for t in content_ids):
        diag["invalid_reason"] = "UNEXPECTED_SPECIAL_TOKEN"
        diag["first_error_code"] = "SPECIAL_LEAK"
        return diag

    if not hit_eos:
        diag["invalid_reason"] = "MISSING_EOS"
        diag["first_error_code"] = "MISSING_EOS"
        return diag

    if len(ids) != expected_total_len or len(content_ids) != expected_content_len:
        diag["invalid_reason"] = f"BAD_FRAME_LEN_{len(ids)}_EXPECTED_{expected_total_len}"
        diag["first_error_code"] = "BAD_LEN"
        return diag

    if not is_sum:
        valid_map = resolve_single_token_map(tokenizer, query.valid_first_tokens)
        id_to_sym = {tid: sym for sym, tid in valid_map.items()}
        tid0 = content_ids[0]
        if tid0 not in id_to_sym:
            diag["invalid_reason"] = "ILLEGAL_SINGLE_TOKEN"
            diag["first_error_code"] = "BAD_FORMAT"
            return diag
        pred = id_to_sym[tid0]
        # Verify canonical decode matches exact symbol with zero whitespace
        if tokenizer.decode(content_ids, skip_special_tokens=False) != pred:
            diag["invalid_reason"] = "NON_CANONICAL_DECODE"
            diag["first_error_code"] = "BAD_FORMAT"
            return diag
        correct = pred == query.truth_output
        diag.update(
            {
                "legal": True,
                "format_ok": True,
                "parsed": pred,
                "strict_correct": correct,
                "invalid_reason": None,
                "first_error_code": None if correct else "WRONG_ANSWER",
            }
        )
        return diag

    # SUM 10-ID frame: a|b|s|r|L<EOS>
    sym_map = resolve_single_token_map(tokenizer, ["0", "1", "2", "3", "|", "A", "B", "C", "D"])
    digit_ids = {sym_map[d]: d for d in "0123"}
    letter_ids = {sym_map[ch]: ch for ch in "ABCD"}
    pipe_id = sym_map["|"]

    if not (
        content_ids[0] in digit_ids
        and content_ids[1] == pipe_id
        and content_ids[2] in digit_ids
        and content_ids[3] == pipe_id
        and content_ids[4] in digit_ids
        and content_ids[5] == pipe_id
        and content_ids[6] in digit_ids
        and content_ids[7] == pipe_id
        and content_ids[8] in letter_ids
    ):
        diag["invalid_reason"] = "MALFORMED_SUM_FRAME"
        diag["first_error_code"] = "BAD_FORMAT"
        return diag

    pa = digit_ids[content_ids[0]]
    pb = digit_ids[content_ids[2]]
    ps = digit_ids[content_ids[4]]
    pr = digit_ids[content_ids[6]]
    pl = letter_ids[content_ids[8]]
    parsed_str = f"{pa}|{pb}|{ps}|{pr}|{pl}"

    if [int(x) for x in tokenizer.encode(parsed_str, add_special_tokens=False)] != content_ids:
        diag["invalid_reason"] = "NON_CANONICAL_SUM_IDS"
        diag["first_error_code"] = "BAD_FORMAT"
        return diag

    tf = query.truth_fields
    delta = int(query.expr_spec["delta"])
    val_to_ltr = {val: ltr for ltr, val in query.option_map}

    a_ok = int(pa) == int(tf["a"])
    b_ok = int(pb) == int(tf["b"])
    s_ok = int(ps) == int(tf["s"])
    r_ok = int(pr) == int(tf["r"])
    l_ok = pl == str(tf["L"])

    s_self = ((int(pa) + int(pb)) % 4) == int(ps)
    r_self = ((int(ps) + delta) % 4) == int(pr)
    l_maps_r = val_to_ltr.get(pr) == pl

    strict_ok = a_ok and b_ok and s_ok and r_ok and l_ok
    if strict_ok:
        first_err = None
    elif not a_ok:
        first_err = "ERR_A"
    elif not b_ok:
        first_err = "ERR_B"
    elif not s_ok:
        first_err = "ERR_S"
    elif not r_ok:
        first_err = "ERR_R"
    else:
        first_err = "ERR_L"

    diag.update(
        {
            "legal": True,
            "format_ok": True,
            "parsed": parsed_str,
            "strict_correct": strict_ok,
            "invalid_reason": None,
            "first_error_code": first_err,
            "sum_fields": {
                "pred_a": int(pa),
                "pred_b": int(pb),
                "pred_s": int(ps),
                "pred_r": int(pr),
                "pred_L": pl,
                "a_ok": a_ok,
                "b_ok": b_ok,
                "s_ok": s_ok,
                "r_ok": r_ok,
                "L_ok": l_ok,
                "s_self_consistent": s_self,
                "r_self_consistent": r_self,
                "L_maps_pred_r": l_maps_r,
                "answer_only_ok": l_ok,
            },
        }
    )
    return diag


# ---------------------------------------------------------------------------
# Parent Prefill, Isolated Child Fork, Parity & Deceptive Bypass Verification
# ---------------------------------------------------------------------------

def _forward_accepts_cache_kw(model: nn.Module) -> bool:
    try:
        return "cache" in inspect.signature(model.forward).parameters
    except (TypeError, ValueError):
        return False


def _forward_accepts_logits_to_keep_kw(model: nn.Module) -> bool:
    try:
        return "logits_to_keep" in inspect.signature(model.forward).parameters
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
        return S20_FULL_ATTN_LAYERS
    return frozenset(range(n_layers))


@dataclass
class PrefilledParentRecord:
    """Immutable parent prefill state for a single physical observation page."""

    parent_id: str
    page_sha256: str
    state_sha256: str
    parent_seq_len: int
    gate_mode: GateMode
    gate_latched: bool
    cache: Any
    cache_sha256: str
    n_signal_tokens: int
    prefill_latency_s: float


def verify_parent_intact(parent: PrefilledParentRecord) -> bool:
    after_hash = hash_s20_cache_bytes(
        parent.cache,
        token_cursor=parent.parent_seq_len,
        gate_latched=parent.gate_latched,
    )
    if after_hash != parent.cache_sha256:
        raise RuntimeError(
            f"Parent cache mutated! parent={parent.parent_id} before={parent.cache_sha256} after={after_hash}"
        )
    return True


@torch.no_grad()
def prefill_parent_page_s20(
    model: nn.Module,
    *,
    prefix_ids: Sequence[int],
    signal_embeds: torch.Tensor | None,
    signal_text_ids: Sequence[int] | None,
    page_sha256: str,
    state_sha256: str,
    device: torch.device,
    dtype: torch.dtype,
    gate_mode: GateMode = "frozen",
    timeout_s: float = 120.0,
) -> PrefilledParentRecord:
    """Prefill a single physical page ONCE (`batch=1`, pure causal, no padding) before any late query."""
    t0 = time.monotonic()
    embed_layer = model.get_input_embeddings()
    p_t = torch.tensor([list(prefix_ids)], dtype=torch.long, device=device)
    p_emb = embed_layer(p_t).to(dtype=dtype)

    if signal_embeds is not None and signal_text_ids is not None:
        raise ValueError("Specify only one of signal_embeds or signal_text_ids")
    if signal_embeds is not None:
        sig = signal_embeds.to(device=device, dtype=dtype)
        if sig.ndim == 2:
            sig = sig.unsqueeze(0)
        n_sig = int(sig.shape[1])
        in_emb = torch.cat([p_emb, sig], dim=1)
    elif signal_text_ids is not None:
        st_t = torch.tensor([list(signal_text_ids)], dtype=torch.long, device=device)
        st_emb = embed_layer(st_t).to(dtype=dtype)
        n_sig = int(st_emb.shape[1])
        in_emb = torch.cat([p_emb, st_emb], dim=1)
    else:
        raise ValueError("Must provide either signal_embeds or signal_text_ids")

    seq_len = int(in_emb.shape[1])
    sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=device)
    sig_mask[:, len(prefix_ids) : len(prefix_ids) + n_sig] = True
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

    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(model) else {}
    with modality_gate_context(gate_state):
        out = model(
            inputs_embeds=in_emb,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            use_cache=True,
            return_dict=True,
            **ltk_kw,
        )
    if device.type == "cuda" and torch.cuda.is_available():
        torch.cuda.synchronize(device)
    elapsed = time.monotonic() - t0
    if elapsed > float(timeout_s):
        raise TimeoutError(f"Prefill wall-clock exceeded {timeout_s}s: {elapsed:.2f}s")

    cache = _extract_cache(out)
    if cache is None:
        raise RuntimeError("Model did not return cache during parent prefill")

    return PrefilledParentRecord(
        parent_id=f"parent_{uuid.uuid4().hex[:12]}",
        page_sha256=str(page_sha256),
        state_sha256=str(state_sha256),
        parent_seq_len=seq_len,
        gate_mode=gate_mode,
        gate_latched=latched,
        cache=cache,
        cache_sha256=hash_s20_cache_bytes(cache, token_cursor=seq_len, gate_latched=latched),
        n_signal_tokens=n_sig,
        prefill_latency_s=round(elapsed, 4),
    )


@torch.no_grad()
def fork_and_generate_s20_strict(
    model: nn.Module,
    tokenizer: Any,
    parent: PrefilledParentRecord,
    *,
    query: S20QuerySpec,
    suffix_ids: Sequence[int],
    device: torch.device,
    dtype: torch.dtype,
    verify_parent_immutable: bool = True,
    timeout_s: float = 120.0,
) -> dict[str, Any]:
    """Section 3.2 isolated child-fork + strict full-vocab native argmax decode (`max_new=2` or `10`)."""
    t0 = time.monotonic()
    child_id = f"child_{uuid.uuid4().hex[:12]}"
    assert child_id != parent.parent_id

    if verify_parent_immutable:
        verify_parent_intact(parent)

    text_cfg = _get_text_config(model)
    full_attn_layers = _resolve_full_attn_layers(model)
    child_cache = clone_s20_session_cache(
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

    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(model) else {}
    with modality_gate_context(gate_state):
        out = model(
            inputs_embeds=s_emb,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            **cache_kwargs,
            use_cache=True,
            return_dict=True,
            **ltk_kw,
        )

    first_logits = out.logits[0, -1, :].to(torch.float32)
    first_tok_map = resolve_single_token_map(tokenizer, query.valid_first_tokens)
    first_choice_logits = {sym: float(first_logits[tid].item()) for sym, tid in first_tok_map.items()}

    eos_ids = resolve_eos_token_ids(model, tokenizer)
    primary_eos_id = resolve_primary_eos_id(model, tokenizer)
    think_open_id, think_close_id = resolve_think_token_ids(tokenizer)
    special_ids = resolve_special_token_ids(tokenizer)

    # Exact Section 3.2 token cap: 10 for SUM, 2 for all single-ID tasks
    max_new_tokens = 10 if query.task_type == "SUM" else 2
    past = _extract_cache(out)
    # Full-vocab native argmax (PyTorch argmax breaks ties by smallest ID)
    next_id = int(torch.argmax(first_logits).item())
    next_logit_val = float(first_logits[next_id].item())
    gen_ids: list[int] = []
    step_argmax_logits: list[float] = []
    cur_len = total_len
    timed_out = False

    for _ in range(max_new_tokens):
        gen_ids.append(next_id)
        step_argmax_logits.append(next_logit_val)
        if next_id in eos_ids:
            break
        if len(gen_ids) >= max_new_tokens:
            break
        if (time.monotonic() - t0) > float(timeout_s):
            timed_out = True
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
                **ltk_kw,
            )
        past = _extract_cache(step_out)
        cur_len += 1
        cur_step_logits = step_out.logits[0, -1, :].to(torch.float32)
        next_id = int(torch.argmax(cur_step_logits).item())
        next_logit_val = float(cur_step_logits[next_id].item())

    if device.type == "cuda" and torch.cuda.is_available():
        torch.cuda.synchronize(device)
    elapsed = time.monotonic() - t0

    if timed_out:
        val: dict[str, Any] = {
            "legal": False,
            "format_ok": False,
            "parsed": "INVALID",
            "strict_correct": False,
            "invalid_reason": "TIMEOUT",
            "first_error_code": "TIMEOUT",
            "raw_gen_ids": list(gen_ids),
            "raw_text": tokenizer.decode(gen_ids, skip_special_tokens=False),
        }
    else:
        val = validate_s20_raw_frame(
            gen_ids,
            tokenizer=tokenizer,
            query=query,
            eos_ids=eos_ids,
            think_open_id=think_open_id,
            think_close_id=think_close_id,
            special_ids=special_ids,
            primary_eos_id=primary_eos_id,
        )

    parent_intact = verify_parent_intact(parent) if verify_parent_immutable else True

    return {
        "query_id": query.query_id,
        "task_type": query.task_type,
        "parent_id": parent.parent_id,
        "child_id": child_id,
        "parent_cache_sha256": parent.cache_sha256,
        "parent_cache_intact": parent_intact,
        "truth_output": query.truth_output,
        "first_choice_logits": first_choice_logits,
        "first_full_vocab_argmax_id": int(gen_ids[0]) if gen_ids else -1,
        "step_argmax_logits": step_argmax_logits,
        "total_gen_tokens": len(gen_ids),
        "latency_s": round(elapsed, 4),
        **val,
    }


@torch.no_grad()
def verify_fork_vs_uncached_parity_s20(
    model: nn.Module,
    tokenizer: Any,
    *,
    prefix_ids: Sequence[int],
    signal_embeds: torch.Tensor | None,
    signal_text_ids: Sequence[int] | None,
    query: S20QuerySpec,
    suffix_ids: Sequence[int],
    device: torch.device,
    dtype: torch.dtype,
    gate_mode: GateMode = "prefix_latched",
    max_logit_tol: float | None = None,
) -> dict[str, Any]:
    """Section 4.2 fork vs independent full-prefix parity check (teacher-forced continuation + margin-aware BF16)."""
    eff_tol = float(max_logit_tol) if max_logit_tol is not None else (0.25 if dtype == torch.bfloat16 else 1e-4)
    parent = prefill_parent_page_s20(
        model,
        prefix_ids=prefix_ids,
        signal_embeds=signal_embeds,
        signal_text_ids=signal_text_ids,
        page_sha256="parity_check",
        state_sha256="parity_state",
        device=device,
        dtype=dtype,
        gate_mode=gate_mode,
    )
    fork_res = fork_and_generate_s20_strict(
        model,
        tokenizer,
        parent,
        query=query,
        suffix_ids=suffix_ids,
        device=device,
        dtype=dtype,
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
    n_sig = int(sig.shape[1])

    # Teacher-forced uncached full-prefix verification along fork's generated sequence (MAJ-01)
    fork_ids: list[int] = list(fork_res["raw_gen_ids"])
    fork_step_logits: list[float] = list(fork_res.get("step_argmax_logits", []))
    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(model) else {}

    cur_emb = torch.cat([p_emb, sig, s_emb], dim=1)
    uncached_ids: list[int] = []
    full_first_logits: torch.Tensor | None = None
    max_cont_logit_diff = 0.0
    max_cont_top1_gap = 0.0
    margin_aware_ids_ok = True

    for step, fid in enumerate(fork_ids):
        seq_len = int(cur_emb.shape[1])
        attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
        pos_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)
        if gate_mode == "frozen":
            g_full = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
        else:
            sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=device)
            sig_mask[:, len(prefix_ids) : len(prefix_ids) + n_sig] = True
            g_full, _ = build_causal_gate_mask(
                gate_mode,
                batch_size=1,
                seq_len=seq_len,
                signal_token_mask=sig_mask,
                device=device,
            )
        with modality_gate_context(g_full):
            out = model(
                inputs_embeds=cur_emb,
                attention_mask=attn_mask,
                position_ids=pos_ids,
                use_cache=False,
                return_dict=True,
                **ltk_kw,
            )
        logits_step = out.logits[0, -1, :].to(torch.float32)
        if step == 0:
            full_first_logits = logits_step
        top2_vals, top2_idx = torch.topk(logits_step, k=min(2, int(logits_step.numel())))
        unc_top1_id = int(top2_idx[0].item())
        unc_top1_val = float(top2_vals[0].item())
        unc_top2_val = float(top2_vals[1].item()) if top2_vals.numel() >= 2 else float("-inf")
        unc_at_fid = float(logits_step[fid].item())

        uncached_ids.append(unc_top1_id)
        if step < len(fork_step_logits):
            max_cont_logit_diff = max(max_cont_logit_diff, abs(fork_step_logits[step] - unc_at_fid))
        top1_gap = max(0.0, unc_top1_val - unc_at_fid)
        max_cont_top1_gap = max(max_cont_top1_gap, top1_gap)

        if fid != unc_top1_id:
            if dtype == torch.bfloat16:
                # Allow 1-ULP tie-break ONLY when top1-vs-top2 margin and gap are both within 2*eff_tol
                top_margin = unc_top1_val - unc_top2_val
                if top_margin > 2.0 * eff_tol or top1_gap > 2.0 * eff_tol:
                    margin_aware_ids_ok = False
            else:
                margin_aware_ids_ok = False

        if step + 1 < len(fork_ids):
            nxt_emb = embed_layer(torch.tensor([[fid]], dtype=torch.long, device=device)).to(dtype=dtype)
            cur_emb = torch.cat([cur_emb, nxt_emb], dim=1)

    assert full_first_logits is not None
    tok_map = resolve_single_token_map(tokenizer, query.valid_first_tokens)
    full_choices = {sym: float(full_first_logits[tid].item()) for sym, tid in tok_map.items()}
    max_diff = max(abs(fork_res["first_choice_logits"][sym] - full_choices[sym]) for sym in tok_map)
    first_argmax_match = fork_res["first_full_vocab_argmax_id"] == uncached_ids[0]
    full_ids_match = fork_ids == uncached_ids

    fork_choice_best = max(tok_map.keys(), key=lambda s: fork_res["first_choice_logits"][s])
    unc_choice_best = max(tok_map.keys(), key=lambda s: full_choices[s])
    unc_choice_sorted = sorted(full_choices.values(), reverse=True)
    choice_margin = (unc_choice_sorted[0] - unc_choice_sorted[1]) if len(unc_choice_sorted) >= 2 else float("inf")
    first_choice_argmax_ok = (fork_choice_best == unc_choice_best) or (
        dtype == torch.bfloat16 and choice_margin <= 2.0 * eff_tol
    )

    ids_gate_ok = full_ids_match if dtype != torch.bfloat16 else (margin_aware_ids_ok and first_choice_argmax_ok)
    return {
        "task_type": query.task_type,
        "gate_mode": gate_mode,
        "max_choice_logit_diff": float(max_diff),
        "max_continuation_logit_diff": float(max_cont_logit_diff),
        "max_continuation_top1_gap": float(max_cont_top1_gap),
        "max_logit_tol": float(eff_tol),
        "first_full_vocab_argmax_match": first_argmax_match,
        "first_choice_argmax_match": fork_choice_best == unc_choice_best,
        "continuation_ids_match": full_ids_match,
        "margin_aware_ids_ok": bool(margin_aware_ids_ok),
        "fork_ids": fork_ids,
        "uncached_ids": uncached_ids,
        "parent_cache_intact": fork_res["parent_cache_intact"],
        "passed": bool(
            max_diff <= eff_tol
            and max_cont_logit_diff <= eff_tol
            and ids_gate_ok
            and fork_res["parent_cache_intact"]
        ),
    }


@torch.no_grad()
def verify_deceptive_text_native_bypass_s20(
    model: nn.Module,
    tokenizer: Any,
    *,
    device: torch.device,
    ref_snapshots: Sequence[dict[str, Any]] | None = None,
    prompts: Sequence[str] = S20_DECEPTIVE_BYPASS_PROMPTS,
) -> dict[str, Any]:
    """Section 4.2 deceptive pure-text bypass (`max_abs_diff == 0.0`, identical logits & cache bytes).

    Post-LoRA (`ref_snapshots is not None`), verifies bit-identical native bypass under BOTH:
    1. Active `mode="prefix_latched"` with `signal_token_mask = zeros` (F-04);
    2. Default uncontexted (`state=None`) inference (MIN-01).
    """
    embed_layer = model.get_input_embeddings()
    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(model) else {}

    def _run_prompt(text: str, gate_state: ModalityGateState | None) -> dict[str, Any]:
        ids = tokenizer.encode(text, add_special_tokens=False)
        t_ids = torch.tensor([ids], dtype=torch.long, device=device)
        seq_len = int(t_ids.shape[1])
        attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
        pos_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)
        with modality_gate_context(gate_state):
            out = model(
                inputs_embeds=embed_layer(t_ids),
                attention_mask=attn_mask,
                position_ids=pos_ids,
                use_cache=True,
                return_dict=True,
                **ltk_kw,
            )
        logits_last = out.logits[0, -1, :].detach().cpu()
        cache = _extract_cache(out)
        return {
            "prompt": text,
            "seq_len": seq_len,
            "logits": logits_last,
            "logits_sha256": hashlib.sha256(_tensor_raw_bytes(logits_last)).hexdigest(),
            "cache_sha256": hash_s20_cache_bytes(cache, token_cursor=seq_len, gate_latched=False),
        }

    if ref_snapshots is None:
        snaps = [_run_prompt(text, None) for text in prompts]
        return {"snapshots": snaps}

    max_abs = 0.0
    logits_exact = True
    cache_exact = True
    prefix_latched_ok = True
    default_none_ok = True

    for ref, text in zip(ref_snapshots, prompts):
        ids = tokenizer.encode(text, add_special_tokens=False)
        seq_len = len(ids)
        # 1. Active `prefix_latched` with explicitly empty signal mask (F-04)
        pl_state, pl_latched = build_causal_gate_mask(
            "prefix_latched",
            batch_size=1,
            seq_len=seq_len,
            signal_token_mask=torch.zeros((1, seq_len), dtype=torch.bool, device=device),
            device=device,
        )
        if (not pl_state.clean_bypass) or bool(pl_latched.any().item()):
            prefix_latched_ok = False
        cur_pl = _run_prompt(text, pl_state)
        diff_pl = float((cur_pl["logits"].float() - ref["logits"].float()).abs().max().item())
        pl_eq = (
            diff_pl == 0.0
            and cur_pl["logits_sha256"] == ref["logits_sha256"]
            and cur_pl["cache_sha256"] == ref["cache_sha256"]
        )
        prefix_latched_ok = prefix_latched_ok and pl_eq

        # 2. Default uncontexted (`state=None`) forward (MIN-01)
        cur_none = _run_prompt(text, None)
        diff_none = float((cur_none["logits"].float() - ref["logits"].float()).abs().max().item())
        none_eq = (
            diff_none == 0.0
            and cur_none["logits_sha256"] == ref["logits_sha256"]
            and cur_none["cache_sha256"] == ref["cache_sha256"]
        )
        default_none_ok = default_none_ok and none_eq

        max_abs = max(max_abs, diff_pl, diff_none)
        logits_exact = logits_exact and (cur_pl["logits_sha256"] == ref["logits_sha256"]) and (cur_none["logits_sha256"] == ref["logits_sha256"])
        cache_exact = cache_exact and (cur_pl["cache_sha256"] == ref["cache_sha256"]) and (cur_none["cache_sha256"] == ref["cache_sha256"])

    return {
        "n_prompts": len(prompts),
        "prompts": list(prompts),
        "max_abs_diff": float(max_abs),
        "logits_bytes_identical": logits_exact,
        "cache_bytes_identical": cache_exact,
        "prefix_latched_empty_mask_passed": prefix_latched_ok,
        "default_none_context_passed": default_none_ok,
        "passed": bool(max_abs == 0.0 and logits_exact and cache_exact and prefix_latched_ok and default_none_ok),
    }


def inspect_s20_cache_telemetry(model: nn.Module, parent: PrefilledParentRecord) -> dict[str, Any]:
    """Capture full Section 3.2 hybrid cache telemetry (64 tensors, shapes, dtypes, cumulative_length_linear)."""
    cfg = _get_text_config(model)
    layer_types = list(getattr(cfg, "layer_types", []) or [])
    meta = extract_s20_cache_metadata(parent.cache)
    return {
        "parent_id": parent.parent_id,
        "parent_seq_len": int(parent.parent_seq_len),
        "n_signal_tokens": int(parent.n_signal_tokens),
        "gate_mode": parent.gate_mode,
        "gate_latched": bool(parent.gate_latched),
        "cache_sha256": parent.cache_sha256,
        "layer_types": layer_types,
        "full_attention_layers_count": sum(1 for lt in layer_types if lt == "full_attention"),
        "linear_attention_layers_count": sum(1 for lt in layer_types if lt == "linear_attention"),
        **meta,
    }


# ---------------------------------------------------------------------------
# Self-Contained CPU Mock Host Bundle (Matches Stage 16/19 MockHostBundle API)
# ---------------------------------------------------------------------------

@dataclass
class S20HostBundle:
    repo_id: str
    revision: str
    arch_name: str
    model: nn.Module
    tokenizer: Any
    hidden_size: int
    num_layers: int
    device: torch.device
    dtype: torch.dtype
    is_mock: bool


class S20MockTokenizer:
    """Deterministic ASCII ChatML tokenizer with `enable_thinking=False` matching Qwen3.5 format."""

    def __init__(self) -> None:
        self.eos_token_id = 6  # <|im_end|>
        self.pad_token_id = 0
        self.bos_token_id = 1
        self.vocab_size = 256
        self._special_tokens = {
            "<|im_start|>": 5,
            "<|im_end|>": 6,
            "<|endoftext|>": 2,
            "<think>": 3,
            "</think>": 4,
        }
        # Mirror Qwen3.5 BPE single-token merges for " -" and " +" so "-01" vs "00" keeps constant slot len
        self._bpe_digrams = {
            " -": 7,
            " +": 8,
        }
        self._id_to_special = {v: k for k, v in self._special_tokens.items()}
        self._id_to_digram = {v: k for k, v in self._bpe_digrams.items()}
        self.all_special_ids = sorted(self._special_tokens.values())
        self.chat_template = "mock_qwen35_chatml"

    def convert_tokens_to_ids(self, token: str) -> int | None:
        if token in self._special_tokens:
            return self._special_tokens[token]
        if len(token) == 1 and ord(token) < 128:
            return 16 + ord(token)
        return None

    def apply_chat_template(
        self,
        messages: Sequence[dict[str, str]],
        *,
        tokenize: bool = False,
        add_generation_prompt: bool = True,
        enable_thinking: bool = False,
    ) -> str:
        chunks: list[str] = []
        for msg in messages:
            chunks.append(f"<|im_start|>{msg['role']}\n{msg['content']}<|im_end|>\n")
        if add_generation_prompt:
            if enable_thinking is False:
                chunks.append("<|im_start|>assistant\n<think>\n\n</think>\n\n")
            else:
                chunks.append("<|im_start|>assistant\n<think>\n")
        rendered = "".join(chunks)
        if tokenize:
            return self.encode(rendered, add_special_tokens=False)  # type: ignore[return-value]
        return rendered

    def encode(self, text: str, add_special_tokens: bool = False) -> list[int]:
        del add_special_tokens
        ids: list[int] = []
        i = 0
        while i < len(text):
            matched = False
            for tok, tid in self._special_tokens.items():
                if text.startswith(tok, i):
                    ids.append(tid)
                    i += len(tok)
                    matched = True
                    break
            if not matched:
                for dig, did in self._bpe_digrams.items():
                    if text.startswith(dig, i):
                        ids.append(did)
                        i += len(dig)
                        matched = True
                        break
            if not matched:
                code = ord(text[i])
                ids.append(16 + (code if code < 128 else 63))
                i += 1
        return ids

    def decode(self, token_ids: Sequence[int], skip_special_tokens: bool = True) -> str:
        chars: list[str] = []
        for tid in token_ids:
            t = int(tid)
            if t in self._id_to_special:
                if not skip_special_tokens:
                    chars.append(self._id_to_special[t])
                continue
            if t in self._id_to_digram:
                chars.append(self._id_to_digram[t])
                continue
            if 16 <= t < 144:
                chars.append(chr(t - 16))
        return "".join(chars)


def _mock_apply_rope(x: torch.Tensor, pos_ids: torch.Tensor) -> torch.Tensor:
    half = x.shape[-1] // 2
    inv_freq = torch.pow(
        10000.0,
        -torch.arange(0, half, dtype=torch.float32, device=x.device) / float(max(1, half)),
    )
    angles = pos_ids.to(dtype=torch.float32).unsqueeze(1).unsqueeze(-1) * inv_freq.view(1, 1, 1, half)
    cos = torch.cos(angles).to(dtype=x.dtype)
    sin = torch.sin(angles).to(dtype=x.dtype)
    x1, x2 = x[..., :half], x[..., half : 2 * half]
    return torch.cat([x1 * cos - x2 * sin, x1 * sin + x2 * cos], dim=-1)


class _S20MockAttn(nn.Module):
    def __init__(self, hidden_size: int, num_heads: int = 4) -> None:
        super().__init__()
        self.hidden_size = hidden_size
        self.num_heads = num_heads
        self.head_dim = hidden_size // num_heads
        # Match Qwen3.5 interleaved 2*head_dim q_proj output gate structure!
        self.q_proj = nn.Linear(hidden_size, 2 * hidden_size, bias=False)
        self.k_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.v_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.o_proj = nn.Linear(hidden_size, hidden_size, bias=False)

    def forward(
        self,
        h: torch.Tensor,
        *,
        attention_mask: torch.Tensor,
        position_ids: torch.Tensor,
        past_kv: tuple[torch.Tensor, torch.Tensor] | None = None,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor]]:
        bsz, seq_len, _ = h.shape
        q_and_g = self.q_proj(h).view(bsz, seq_len, self.num_heads, 2, self.head_dim)
        q = q_and_g[:, :, :, 0, :].transpose(1, 2)
        g = torch.sigmoid(q_and_g[:, :, :, 1, :])
        k = self.k_proj(h).view(bsz, seq_len, self.num_heads, self.head_dim).transpose(1, 2)
        v = self.v_proj(h).view(bsz, seq_len, self.num_heads, self.head_dim).transpose(1, 2)
        q = _mock_apply_rope(q, position_ids)
        k = _mock_apply_rope(k, position_ids)
        if past_kv is not None:
            k = torch.cat([past_kv[0], k], dim=2)
            v = torch.cat([past_kv[1], v], dim=2)
        new_kv = (k, v)
        total_len = k.shape[2]
        q_pos = position_ids.unsqueeze(1).unsqueeze(-1)
        k_pos = torch.arange(total_len, device=h.device).view(1, 1, 1, total_len)
        causal = k_pos <= q_pos
        if attention_mask is not None:
            causal = causal & (attention_mask > 0).view(bsz, 1, 1, total_len)
        ctx_h = F.scaled_dot_product_attention(q, k, v, attn_mask=causal)
        ctx = ctx_h.transpose(1, 2) * g
        ctx = ctx.contiguous().view(bsz, seq_len, self.hidden_size)
        return self.o_proj(ctx), new_kv


class _S20MockLayer(nn.Module):
    def __init__(self, hidden_size: int, num_heads: int = 4) -> None:
        super().__init__()
        self.ln1 = nn.LayerNorm(hidden_size)
        self.self_attn = _S20MockAttn(hidden_size, num_heads=num_heads)
        self.ln2 = nn.LayerNorm(hidden_size)
        self.mlp = nn.Sequential(
            nn.Linear(hidden_size, hidden_size * 2, bias=False),
            nn.GELU(),
            nn.Linear(hidden_size * 2, hidden_size, bias=False),
        )

    def forward(
        self,
        x: torch.Tensor,
        *,
        attention_mask: torch.Tensor,
        position_ids: torch.Tensor,
        past_kv: tuple[torch.Tensor, torch.Tensor] | None = None,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor]]:
        attn_out, new_kv = self.self_attn(
            self.ln1(x),
            attention_mask=attention_mask,
            position_ids=position_ids,
            past_kv=past_kv,
        )
        x = x + attn_out
        x = x + self.mlp(self.ln2(x))
        return x, new_kv


class S20MockCausalLM(nn.Module):
    """Lightweight offline RoPE + gated-q_proj causal LM for fast CPU unit & E2E verification."""

    def __init__(self, hidden_size: int = 128, num_layers: int = 2, vocab_size: int = 256, seed: int = 20001) -> None:
        super().__init__()
        torch.manual_seed(int(seed))
        self.config = SimpleNamespace(
            hidden_size=int(hidden_size),
            num_hidden_layers=int(num_layers),
            num_attention_heads=4,
            head_dim=int(hidden_size) // 4,
            vocab_size=int(vocab_size),
            model_type="mock_qwen35",
        )
        self.generation_config = SimpleNamespace(eos_token_id=6)
        self.embed_tokens = nn.Embedding(vocab_size, hidden_size)
        nn.init.normal_(self.embed_tokens.weight, mean=0.0, std=0.05)
        self.layers = nn.ModuleList([_S20MockLayer(hidden_size, num_heads=4) for _ in range(num_layers)])
        self.norm = nn.LayerNorm(hidden_size)
        self.lm_head = nn.Linear(hidden_size, vocab_size, bias=False)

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
        for idx, layer in enumerate(self.layers):
            pkv = past_key_values[idx] if past_key_values is not None else None
            h, nkv = layer(h, attention_mask=attention_mask, position_ids=position_ids, past_kv=pkv)
            if use_cache:
                next_past.append(nkv)
        h_out = h[:, -int(logits_to_keep) :, :] if int(logits_to_keep) > 0 else h
        logits = self.lm_head(self.norm(h_out))
        return SimpleNamespace(logits=logits, past_key_values=next_past if use_cache else None)


def build_mock_host_bundle(
    *,
    hidden_size: int = 64,
    num_layers: int = 2,
    dtype: torch.dtype = torch.float32,
    seed: int = 20001,
) -> S20HostBundle:
    tok = S20MockTokenizer()
    model = S20MockCausalLM(hidden_size=hidden_size, num_layers=num_layers, vocab_size=256, seed=seed).to(
        device="cpu", dtype=dtype
    )
    model.eval()
    for p in model.parameters():
        p.requires_grad_(False)
    return S20HostBundle(
        repo_id="mock/s20-qwen35-cpu",
        revision="mock_v1",
        arch_name="S20MockCausalLM",
        model=model,
        tokenizer=tok,
        hidden_size=int(hidden_size),
        num_layers=int(num_layers),
        device=torch.device("cpu"),
        dtype=dtype,
        is_mock=True,
    )


def load_s20_host_bundle(
    *,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> S20HostBundle:
    """Load real frozen `Qwen/Qwen3.5-4B` (BF16, TF32=False, explicit SDPA) or CPU `--mock` host."""
    if mock:
        if device.startswith("cuda"):
            raise RuntimeError("--mock is strictly CPU-only and forbidden with CUDA")
        dt = torch.bfloat16 if dtype_str == "bfloat16" else torch.float32
        return build_mock_host_bundle(dtype=dt)

    if device.startswith("cuda") and dtype_str != "bfloat16":
        raise RuntimeError(f"Stage 20 locks CUDA runs strictly to bfloat16 (got {dtype_str!r})")

    from . import S20_HOST_REPO, S20_HOST_REV

    dev = torch.device(device)
    dtype = torch.bfloat16 if dtype_str == "bfloat16" else torch.float32
    if dev.type == "cuda":
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
        torch.backends.cudnn.benchmark = False

    from huggingface_hub import snapshot_download
    from transformers import AutoTokenizer, Qwen3_5ForConditionalGeneration

    allow_patterns = ["*.json", "*.safetensors", "*.jinja", "vocab.json", "merges.txt"]
    model_dir: str | None = None
    try:
        cand_dir = snapshot_download(
            repo_id=S20_HOST_REPO,
            revision=S20_HOST_REV,
            allow_patterns=allow_patterns,
            local_files_only=True,
        )
        cand_p = Path(cand_dir)
        if any(cand_p.glob("*.safetensors")) and (cand_p / "chat_template.jinja").is_file():
            model_dir = cand_dir
    except Exception:
        model_dir = None
    if model_dir is None:
        model_dir = snapshot_download(
            repo_id=S20_HOST_REPO,
            revision=S20_HOST_REV,
            allow_patterns=allow_patterns,
        )

    tokenizer = AutoTokenizer.from_pretrained(str(model_dir), local_files_only=True)
    # Explicit SDPA, no quantization, no automatic backend swap (Section 3.1)
    model = Qwen3_5ForConditionalGeneration.from_pretrained(
        str(model_dir),
        dtype=dtype,
        attn_implementation="sdpa",
        local_files_only=True,
    )
    model = model.to(device=dev)
    model.eval()
    for p in model.parameters():
        p.requires_grad_(False)

    tcfg = _get_text_config(model)
    return S20HostBundle(
        repo_id=S20_HOST_REPO,
        revision=S20_HOST_REV,
        arch_name="Qwen3_5ForConditionalGeneration",
        model=model,
        tokenizer=tokenizer,
        hidden_size=int(getattr(tcfg, "hidden_size")),
        num_layers=int(getattr(tcfg, "num_hidden_layers")),
        device=dev,
        dtype=dtype,
        is_mock=False,
    )


__all__ = [
    "GateMode",
    "ModalityGateState",
    "PrefilledParentRecord",
    "S20HostBundle",
    "S20MockCausalLM",
    "S20MockTokenizer",
    "S20PrefixLatchedLoRALinear",
    "S20_DECEPTIVE_BYPASS_PROMPTS",
    "S20_SIGNAL_SENTINEL",
    "audit_s20_lora_whitelist",
    "build_causal_gate_mask",
    "build_interleaved_q_only_mask",
    "build_mock_host_bundle",
    "clone_s20_session_cache",
    "collect_s20_lora_params",
    "extract_s20_cache_metadata",
    "extract_s20_cache_tensors",
    "fork_and_generate_s20_strict",
    "get_active_gate_state",
    "hash_lora_snapshot",
    "hash_s20_cache_bytes",
    "inject_s20_lora",
    "inspect_s20_cache_telemetry",
    "load_s20_host_bundle",
    "load_s20_lora_weights",
    "modality_gate_context",
    "prefill_parent_page_s20",
    "render_s20_chat_segments",
    "reset_s20_lora_weights",
    "resolve_eos_token_ids",
    "resolve_primary_eos_id",
    "resolve_single_token_map",
    "resolve_special_token_ids",
    "resolve_think_token_ids",
    "snapshot_s20_lora_weights",
    "validate_s20_raw_frame",
    "verify_deceptive_text_native_bypass_s20",
    "verify_fork_vs_uncached_parity_s20",
    "verify_parent_intact",
    "verify_tokenizer_s20_contract",
]
