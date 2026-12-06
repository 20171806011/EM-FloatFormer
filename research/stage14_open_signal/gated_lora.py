"""Causal Prefix-Latched Gated Rank-32 LoRA & Cache Isolation for Qwen3.5-4B (Stage 14/15).

Supports all four experimental arms from the Stage 14-15 Master Plan:
  - ``frozen``:         adapters completely bypassed (bit-exact native Qwen3.5-4B)
  - ``token_only``:     g_t = 1 only on attached signal token positions
  - ``prefix_latched``: g_t = 1{signal began at or before t} (default primary architecture;
                        preserves native pre-signal prefix & clean conversations bit-exactly
                        while remaining causally consistent with Qwen3.5's 24 Gated DeltaNet
                        recurrent layers + 8 Full-Attention layers across multi-turn follow-ups)
  - ``ungated``:        g_t = 1 everywhere (Route B non-gated LoRA control)

Target scoping on Qwen/Qwen3.5-4B text backbone ONLY (vision tower, embed_tokens, lm_head excluded):
  - Full-Attention layers (self_attn):   q_proj, k_proj, v_proj, o_proj
  - Gated DeltaNet layers (linear_attn): in_proj_qkv, in_proj_z, out_proj
                                         (in_proj_a, in_proj_b explicitly excluded initially)
  - SwiGLU MLP layers (mlp):             gate_proj, up_proj, down_proj
"""
from __future__ import annotations

import contextlib
import contextvars
import hashlib
import inspect
import json
import math
import threading
from dataclasses import dataclass
from typing import Any, Iterator, Literal, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

GateMode = Literal["frozen", "token_only", "prefix_latched", "ungated"]
VALID_GATE_MODES: tuple[GateMode, ...] = ("frozen", "token_only", "prefix_latched", "ungated")

QWEN35_NUM_TEXT_LAYERS: int = 32
QWEN35_FULL_ATTN_LAYER_INDICES: frozenset[int] = frozenset({3, 7, 11, 15, 19, 23, 27, 31})

# Exact target leaf module names by parent block type
FULL_ATTN_TARGETS: frozenset[str] = frozenset({"q_proj", "k_proj", "v_proj", "o_proj"})
DELTANET_TARGETS: frozenset[str] = frozenset({"in_proj_qkv", "in_proj_z", "out_proj"})
DELTANET_EXCLUDED: frozenset[str] = frozenset({"in_proj_a", "in_proj_b", "conv1d"})
MLP_TARGETS: frozenset[str] = frozenset({"gate_proj", "up_proj", "down_proj"})

# Subtree prefixes strictly forbidden from LoRA injection
FORBIDDEN_SUBTREE_TOKENS: tuple[str, ...] = (
    "visual",
    "vision_tower",
    "vision_model",
    "multi_modal_projector",
    "lm_head",
    "embed_tokens",
)


@dataclass(frozen=True)
class CacheIdentityKey:
    """Explicit cache key guaranteeing strict KV/DeltaNet cache isolation."""

    model_revision: str
    adapter_revision: str
    gate_mode: GateMode
    attachment_hashes: tuple[str, ...]

    @staticmethod
    def hash_attachment_bytes(data: bytes) -> str:
        return hashlib.sha256(data).hexdigest()[:16]

    @staticmethod
    def hash_attachment_tensor(tensor: torch.Tensor) -> str:
        arr = tensor.detach().cpu().contiguous()
        h = hashlib.sha256()
        h.update(str(tuple(arr.shape)).encode("ascii"))
        h.update(str(arr.dtype).encode("ascii"))
        h.update(arr.view(torch.uint8).numpy().tobytes())
        return h.hexdigest()[:16]


@dataclass(frozen=True)
class ModalityGateState:
    """Active per-forward-pass causal modality gate specification."""

    mode: GateMode
    gate_mask: torch.Tensor | None = None  # bool tensor (B, S) or (B, 1)
    clean_bypass: bool = True

    def resolve_bool_mask(self, x: torch.Tensor) -> torch.Tensor | None:
        """Return broadcastable bool mask matching ``x`` shape, or None for all-active."""
        if self.mode == "ungated":
            return None
        if self.gate_mask is None:
            raise RuntimeError(
                f"ModalityGateState(mode={self.mode!r}, clean_bypass=False) requires explicit gate_mask"
            )
        m = self.gate_mask.to(device=x.device, dtype=torch.bool)
        if x.ndim == 3:
            bsz, seqlen, _ = x.shape
            if m.ndim == 1:
                if m.shape[0] != bsz:
                    raise ValueError(f"1D gate_mask batch {m.shape[0]} != x batch {bsz}")
                return m.view(bsz, 1, 1)
            if m.ndim == 2:
                if m.shape[0] != bsz:
                    raise ValueError(f"2D gate_mask batch {m.shape[0]} != x batch {bsz}")
                if m.shape[1] == seqlen:
                    return m.unsqueeze(-1)
                if m.shape[1] == 1:
                    return m.unsqueeze(-1)
                raise ValueError(f"2D gate_mask seq {m.shape[1]} incompatible with x seq {seqlen}")
            raise ValueError(f"Unsupported gate_mask ndim={m.ndim}")
        if x.ndim == 2:
            # Flattened (B * S, D)
            flat = m.reshape(-1)
            if flat.shape[0] == x.shape[0]:
                return flat.unsqueeze(-1)
            if m.ndim == 1 and x.shape[0] % m.shape[0] == 0:
                rep = x.shape[0] // m.shape[0]
                return m.unsqueeze(1).expand(m.shape[0], rep).reshape(-1, 1)
            raise ValueError(f"Cannot broadcast gate_mask {tuple(m.shape)} to 2D x {tuple(x.shape)}")
        raise ValueError(f"Unsupported input tensor ndim={x.ndim}")


_UNSET: Any = object()
_ACTIVE_GATE_STATE: contextvars.ContextVar[Any] = contextvars.ContextVar(
    "stage14_active_modality_gate_state",
    default=_UNSET,
)
_ACTIVE_GATE_LOCK = threading.RLock()
_ACTIVE_GATE_FALLBACK_STACK: list[ModalityGateState | None] = []


def get_active_gate_state() -> ModalityGateState | None:
    val = _ACTIVE_GATE_STATE.get()
    if val is not _UNSET:
        return val
    with _ACTIVE_GATE_LOCK:
        if _ACTIVE_GATE_FALLBACK_STACK:
            return _ACTIVE_GATE_FALLBACK_STACK[-1]
    return None


def build_causal_gate_mask(
    mode: GateMode,
    *,
    batch_size: int,
    seq_len: int,
    signal_token_mask: torch.Tensor | None = None,
    prev_latched: torch.Tensor | None = None,
    device: torch.device | str = "cpu",
) -> tuple[ModalityGateState, torch.Tensor]:
    """Compute causal gate mask & updated latched state for one prefill or decode step.

    Returns ``(gate_state, new_latched)`` where ``new_latched`` is a ``bool`` tensor of shape ``(B,)``.
    """
    if mode not in VALID_GATE_MODES:
        raise ValueError(f"Invalid gate mode {mode!r}; expected one of {VALID_GATE_MODES}")
    dev = torch.device(device)
    if prev_latched is None:
        latched_in = torch.zeros((batch_size,), dtype=torch.bool, device=dev)
    else:
        latched_in = prev_latched.to(device=dev, dtype=torch.bool).reshape(batch_size)

    if signal_token_mask is None:
        sig_mask = torch.zeros((batch_size, seq_len), dtype=torch.bool, device=dev)
    else:
        sig_mask = signal_token_mask.to(device=dev, dtype=torch.bool)
        if sig_mask.shape != (batch_size, seq_len):
            raise ValueError(
                f"signal_token_mask shape {tuple(sig_mask.shape)} != ({batch_size}, {seq_len})"
            )

    has_sig_in_step = sig_mask.any(dim=1)
    new_latched = latched_in | has_sig_in_step

    if mode == "frozen":
        return ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True), new_latched

    if mode == "ungated":
        return ModalityGateState(mode="ungated", gate_mask=None, clean_bypass=False), new_latched

    if mode == "token_only":
        if not bool(sig_mask.any().item()):
            return ModalityGateState(mode="token_only", gate_mask=None, clean_bypass=True), new_latched
        return ModalityGateState(mode="token_only", gate_mask=sig_mask, clean_bypass=False), new_latched

    # mode == "prefix_latched": g_t = 1{signal began at or before t}
    if not bool(new_latched.any().item()):
        return ModalityGateState(mode="prefix_latched", gate_mask=None, clean_bypass=True), new_latched

    causal_step = sig_mask.to(dtype=torch.int32).cumsum(dim=1) > 0
    g_mask = causal_step | latched_in.unsqueeze(1)
    return ModalityGateState(mode="prefix_latched", gate_mask=g_mask, clean_bypass=False), new_latched


@contextlib.contextmanager
def modality_gate_context(state: ModalityGateState | None) -> Iterator[None]:
    """Scope active causal modality gate for a forward pass (and backward when checkpointing).

    IMPORTANT: When activation / gradient checkpointing is enabled, ``loss.backward()`` MUST
    execute inside the same ``modality_gate_context(state)`` block so checkpoint recomputation
    observes the exact same gate mask as the original forward pass. Also maintains a thread-safe
    fallback stack so PyTorch CUDA autograd worker threads (which do not inherit Python
    ``contextvars``) observe the active gate state during checkpoint recomputation.
    """
    token = _ACTIVE_GATE_STATE.set(state)
    with _ACTIVE_GATE_LOCK:
        _ACTIVE_GATE_FALLBACK_STACK.append(state)
        stack_idx = len(_ACTIVE_GATE_FALLBACK_STACK) - 1
    try:
        yield
    finally:
        with _ACTIVE_GATE_LOCK:
            if stack_idx < len(_ACTIVE_GATE_FALLBACK_STACK) and _ACTIVE_GATE_FALLBACK_STACK[stack_idx] is state:
                _ACTIVE_GATE_FALLBACK_STACK.pop(stack_idx)
            elif _ACTIVE_GATE_FALLBACK_STACK:
                _ACTIVE_GATE_FALLBACK_STACK.pop()
        _ACTIVE_GATE_STATE.reset(token)


class PrefixLatchedLoRALinear(nn.Module):
    """Causal modality-gated LoRA wrapper around a frozen ``nn.Linear`` layer.

    Guarantees:
      1. Zero-initialized ``lora_B`` (exact identity at initialization even when g_t=1).
      2. True hardware bypass (zero extra ops) whenever ``clean_bypass=True`` or ``mode=='frozen'``.
      3. Bit-exact ``base_out`` preservation on every ``g_t == False`` position via ``torch.where``.
      4. FP32 trainable LoRA weights ``lora_A``, ``lora_B`` with exact scaling ``alpha / rank``.
    """

    def __init__(
        self,
        base_layer: nn.Linear,
        *,
        rank: int = 32,
        alpha: float = 32.0,
        dropout: float = 0.0,
        module_role: str = "unknown",
    ) -> None:
        super().__init__()
        if not isinstance(base_layer, nn.Linear):
            raise TypeError(f"Expected nn.Linear, got {type(base_layer)}")
        if rank <= 0:
            raise ValueError(f"rank must be positive, got {rank}")
        self.base_layer = base_layer
        for p in self.base_layer.parameters():
            p.requires_grad_(False)

        self.in_features = int(base_layer.in_features)
        self.out_features = int(base_layer.out_features)
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.scaling = float(alpha) / float(rank)
        self.module_role = str(module_role)
        self.dropout = nn.Dropout(p=float(dropout)) if dropout > 0.0 else nn.Identity()

        dev = base_layer.weight.device
        self.lora_A = nn.Parameter(torch.empty((self.rank, self.in_features), dtype=torch.float32, device=dev))
        self.lora_B = nn.Parameter(torch.zeros((self.out_features, self.rank), dtype=torch.float32, device=dev))
        nn.init.kaiming_uniform_(self.lora_A, a=math.sqrt(5.0))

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

        x_fp32 = self.dropout(x.to(dtype=torch.float32))
        h = F.linear(x_fp32, self.lora_A)
        delta = (F.linear(h, self.lora_B) * self.scaling).to(dtype=base_out.dtype)

        if state.mode == "ungated":
            return base_out + delta

        g_bool = state.resolve_bool_mask(x)
        if g_bool is None:
            return base_out + delta
        return torch.where(g_bool, base_out + delta, base_out)


def _locate_text_layers(model: nn.Module) -> tuple[str, nn.ModuleList]:
    """Locate the text decoder layer ModuleList on Qwen3.5-4B or compatible mocks."""
    candidates: list[tuple[str, Any]] = [
        ("model.language_model.layers", getattr(getattr(getattr(model, "model", None), "language_model", None), "layers", None)),
        ("language_model.layers", getattr(getattr(model, "language_model", None), "layers", None)),
        ("model.layers", getattr(getattr(model, "model", None), "layers", None)),
        ("layers", getattr(model, "layers", None)),
    ]
    for prefix, layers in candidates:
        if isinstance(layers, nn.ModuleList) and len(layers) > 0:
            return prefix, layers
    raise ValueError("Could not locate text decoder layers (expected model.language_model.layers / model.layers)")


def _classify_target_linear(parent_name: str, child_name: str) -> str | None:
    if parent_name == "self_attn" and child_name in FULL_ATTN_TARGETS:
        return "full_attn"
    if parent_name == "linear_attn" and child_name in DELTANET_TARGETS:
        return "deltanet"
    if parent_name == "mlp" and child_name in MLP_TARGETS:
        return "mlp"
    return None


def inject_gated_lora_qwen35(
    model: nn.Module,
    *,
    rank: int = 32,
    alpha: float = 32.0,
    dropout: float = 0.0,
    freeze_base: bool = True,
) -> dict[str, Any]:
    """Inject ``PrefixLatchedLoRALinear`` strictly into Qwen3.5 text backbone target projections.

    Explicitly freezes all base parameters (if ``freeze_base=True``), skips vision tower /
    ``embed_tokens`` / ``lm_head`` / DeltaNet ``in_proj_a`` & ``in_proj_b``, and returns an
    injection audit summary.
    """
    if freeze_base:
        for p in model.parameters():
            p.requires_grad_(False)

    prefix, layers = _locate_text_layers(model)
    injected: list[dict[str, Any]] = []
    skipped_deltanet_ab: list[str] = []

    for layer_idx, layer in enumerate(layers):
        for block_name in ("self_attn", "linear_attn", "mlp"):
            block = getattr(layer, block_name, None)
            if block is None:
                continue
            for child_name, child_mod in list(block.named_children()):
                full_name = f"{prefix}.{layer_idx}.{block_name}.{child_name}"
                if block_name == "linear_attn" and child_name in DELTANET_EXCLUDED:
                    skipped_deltanet_ab.append(full_name)
                    continue
                role = _classify_target_linear(block_name, child_name)
                if role is None:
                    continue
                if isinstance(child_mod, PrefixLatchedLoRALinear):
                    continue
                if not isinstance(child_mod, nn.Linear):
                    continue
                wrapped = PrefixLatchedLoRALinear(
                    child_mod,
                    rank=rank,
                    alpha=alpha,
                    dropout=dropout,
                    module_role=role,
                )
                setattr(block, child_name, wrapped)
                injected.append(
                    {
                        "name": full_name,
                        "role": role,
                        "in_features": wrapped.in_features,
                        "out_features": wrapped.out_features,
                        "rank": wrapped.rank,
                        "lora_params": int(wrapped.lora_A.numel() + wrapped.lora_B.numel()),
                    }
                )

    return audit_injected_modules(model, injected_hint=injected, skipped_deltanet_hint=skipped_deltanet_ab)


def audit_injected_modules(
    model: nn.Module,
    *,
    injected_hint: Sequence[dict[str, Any]] | None = None,
    skipped_deltanet_hint: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Audit all LoRA modules, trainable parameter counts, and strict exclusion invariants."""
    role_counts: dict[str, int] = {"full_attn": 0, "deltanet": 0, "mlp": 0, "other": 0}
    role_params: dict[str, int] = {"full_attn": 0, "deltanet": 0, "mlp": 0, "other": 0}
    wrapped_names: list[str] = []
    forbidden_hits: list[str] = []

    for name, mod in model.named_modules():
        if isinstance(mod, PrefixLatchedLoRALinear):
            wrapped_names.append(name)
            role = mod.module_role if mod.module_role in role_counts else "other"
            role_counts[role] += 1
            role_params[role] += int(mod.lora_A.numel() + mod.lora_B.numel())
            lower = name.lower()
            if any(tok in lower for tok in FORBIDDEN_SUBTREE_TOKENS):
                forbidden_hits.append(name)
            if any(lower.endswith("." + exc) for exc in DELTANET_EXCLUDED):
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

    return {
        "num_wrapped_modules": len(wrapped_names),
        "role_module_counts": role_counts,
        "role_lora_params": role_params,
        "total_lora_params": sum(role_params.values()),
        "total_trainable_params": trainable_params,
        "total_model_params": total_params,
        "forbidden_wrapped_hits": forbidden_hits,
        "non_lora_trainable_params": non_lora_trainable,
        "skipped_deltanet_excluded": list(skipped_deltanet_hint or ()),
        "wrapped_module_names_sample": wrapped_names[:12],
        "audit_passed": (len(forbidden_hits) == 0 and len(non_lora_trainable) == 0 and len(wrapped_names) > 0),
    }


def lora_parameters(model: nn.Module) -> list[nn.Parameter]:
    """Return all trainable ``lora_A`` and ``lora_B`` parameters in deterministic order."""
    params: list[nn.Parameter] = []
    for mod in model.modules():
        if isinstance(mod, PrefixLatchedLoRALinear):
            params.append(mod.lora_A)
            params.append(mod.lora_B)
    return params


@dataclass(frozen=True)
class EBQSnapshotKey:
    """Complete Astra Q1 snapshot identity key for Encode-Before-Question hybrid cache forks."""

    model_revision: str
    frontend_revision: str
    adapter_revision: str
    gate_mode: GateMode
    dtype: str
    backend: str
    prefix_template_hash: str
    attachment_hashes: tuple[str, ...]
    metadata_hashes: tuple[str, ...]

    @staticmethod
    def hash_text(text: str) -> str:
        return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]

    @staticmethod
    def hash_metadata(meta: Any) -> str:
        d = meta.to_allowlist_dict() if hasattr(meta, "to_allowlist_dict") else dict(meta)
        canon = json.dumps(d, sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(canon.encode("utf-8")).hexdigest()[:16]


def _module_accepts_kwarg(mod: Any, kwarg: str) -> bool:
    try:
        return kwarg in inspect.signature(mod.forward).parameters
    except Exception:
        return False


def _backbone_hidden_and_cache(out: Any) -> tuple[torch.Tensor, Any]:
    if hasattr(out, "last_hidden_state"):
        h = out.last_hidden_state
    elif isinstance(out, dict) and "last_hidden_state" in out:
        h = out["last_hidden_state"]
    elif isinstance(out, dict) and "logits" in out:
        h = out["logits"]
    elif isinstance(out, (tuple, list)) and len(out) > 0:
        h = out[0]
    else:
        raise TypeError(f"Unsupported backbone output type: {type(out)}")

    if hasattr(out, "cache"):
        c = out.cache
    elif hasattr(out, "past_key_values"):
        c = out.past_key_values
    elif isinstance(out, dict):
        c = out.get("cache", out.get("past_key_values"))
    elif isinstance(out, (tuple, list)) and len(out) > 1:
        c = out[1]
    else:
        c = None
    return h, c


def clone_session_cache(
    src_cache: Any,
    *,
    text_config: Any | None = None,
    full_attn_layers: frozenset[int] = QWEN35_FULL_ATTN_LAYER_INDICES,
    expected_num_layers: int | None = None,
) -> Any:
    """Deep-clone hybrid Full-Attn KV + DeltaNet conv/recurrent state caches with zero buffer aliasing.

    Supports both:
      1. ``transformers==5.24.0`` ``DynamicCache`` (32 layers: Full-Attn ``{3,7,11,15,19,23,27,31}``
         + 24 Gated DeltaNet layers with ``conv_states`` and ``recurrent_states``).
      2. CPU ``TinyHybridQwen35`` list caches (``list[tuple[Tensor, Tensor]]``).
    """
    if src_cache is None:
        raise ValueError("Cannot clone None cache")

    # Path A: CPU TinyHybridQwen35 mock cache (list/tuple of 2-tensor layer tuples)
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

    # Path B: HuggingFace transformers==5.24.0 DynamicCache (or faithful mock)
    if not hasattr(src_cache, "layers"):
        raise TypeError(f"Unsupported hybrid cache layout: {type(src_cache).__name__}")
    if bool(getattr(src_cache, "offloading", False)):
        raise ValueError("Offloaded DynamicCache cannot be cloned for EBQ")

    cfg = text_config if text_config is not None else getattr(src_cache, "config", None)
    if cfg is None:
        raise ValueError("text_config (model.config.text_config) is required to clone DynamicCache")

    n_layers = len(src_cache.layers)
    if expected_num_layers is not None and n_layers != int(expected_num_layers):
        raise ValueError(f"Expected {expected_num_layers} layers, got {n_layers}")
    cfg_layers = getattr(cfg, "num_hidden_layers", None)
    if cfg_layers is not None and n_layers != int(cfg_layers):
        raise ValueError(f"Cache layers {n_layers} != text_config.num_hidden_layers {cfg_layers}")

    layer_types = getattr(cfg, "layer_types", None)
    if layer_types is not None:
        if len(layer_types) != n_layers:
            raise ValueError(f"layer_types len {len(layer_types)} != {n_layers}")
        expected_attn = {i for i, lt in enumerate(layer_types) if lt == "full_attention"}
        allowed_types = {"full_attention", "linear_attention"}
        bad_types = set(layer_types) - allowed_types
        if bad_types or expected_attn != set(full_attn_layers):
            raise ValueError(
                f"Unexpected Qwen3.5 layer layout: full_attn={sorted(expected_attn)}, types={set(layer_types)}"
            )

    try:
        from transformers.cache_utils import DynamicCache  # lazy CPU-safe import

        fork = DynamicCache(config=cfg, offloading=False)
    except ModuleNotFoundError:
        if hasattr(src_cache, "update") and hasattr(src_cache, "get_seq_length"):
            fork = type(src_cache)(config=cfg, offloading=False)
        else:
            raise

    if len(fork.layers) != n_layers:
        raise RuntimeError(f"Constructed fork has {len(fork.layers)} layers, expected {n_layers}")

    for i, src in enumerate(src_cache.layers):
        if i in full_attn_layers:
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
            if set(src.conv_states) != {0} or set(src.recurrent_states) != {0}:
                raise ValueError(
                    f"Unexpected DeltaNet state slots at layer {i}: conv={set(src.conv_states)}, rec={set(src.recurrent_states)}"
                )
            if not bool(src.has_previous_state[0]) or bool(src.record_past):
                raise ValueError(
                    f"Layer {i} invalid flags: has_previous_state[0]={src.has_previous_state[0]}, record_past={src.record_past}"
                )
            if src.conv_states[0] is None or src.recurrent_states[0] is None:
                raise ValueError(f"Uninitialized DeltaNet state tensor at layer {i}")

            dst = fork.layers[i]
            dst.update_conv_state(
                src.conv_states[0].detach().clone(),
                state_idx=0,
                conv_kernel_size=src.conv_kernel_size[0],
            )
            dst.update_recurrent_state(src.recurrent_states[0].detach().clone(), state_idx=0)
            assert dst.conv_states[0].data_ptr() != src.conv_states[0].data_ptr()
            assert dst.recurrent_states[0].data_ptr() != src.recurrent_states[0].data_ptr()
            assert dst.conv_states[0].untyped_storage().data_ptr() != src.conv_states[0].untyped_storage().data_ptr()
            assert (
                dst.recurrent_states[0].untyped_storage().data_ptr()
                != src.recurrent_states[0].untyped_storage().data_ptr()
            )
            assert bool(dst.has_previous_state[0]) and not bool(dst.record_past)

    if hasattr(src_cache, "get_seq_length") and hasattr(fork, "get_seq_length"):
        if int(fork.get_seq_length()) != int(src_cache.get_seq_length()):
            raise RuntimeError(
                f"Fork seq length {fork.get_seq_length()} != source {src_cache.get_seq_length()}"
            )
    return fork


class ConversationSignalSession:
    """Explicit cache-isolated conversation session managing attachment hashes, causal latch & EBQ forks."""

    def __init__(
        self,
        *,
        model_revision: str,
        adapter_revision: str,
        gate_mode: GateMode = "prefix_latched",
        frontend_revision: str = "",
        dtype_name: str = "bfloat16",
        backend_name: str = "pytorch_ref",
        prefix_template_hash: str = "",
        text_config: Any | None = None,
    ) -> None:
        if gate_mode not in VALID_GATE_MODES:
            raise ValueError(f"Invalid gate_mode={gate_mode!r}")
        self.model_revision = str(model_revision)
        self.adapter_revision = str(adapter_revision)
        self.gate_mode: GateMode = gate_mode
        self.frontend_revision = str(frontend_revision)
        self.dtype_name = str(dtype_name)
        self.backend_name = str(backend_name)
        self.prefix_template_hash = str(prefix_template_hash)
        self.text_config = text_config
        self.attachment_hashes: list[str] = []
        self.metadata_hashes: list[str] = []
        self.latched: bool = False
        self.past_key_values: Any = None
        self.consumed_tokens: int = 0
        self.prefix_signal_mask: torch.Tensor | None = None
        self.pending_token_id: int | None = None
        self.cache_invalidations: int = 0

    @property
    def cache_key(self) -> CacheIdentityKey:
        return CacheIdentityKey(
            model_revision=self.model_revision,
            adapter_revision=self.adapter_revision,
            gate_mode=self.gate_mode,
            attachment_hashes=tuple(self.attachment_hashes),
        )

    @property
    def ebq_snapshot_key(self) -> EBQSnapshotKey:
        return EBQSnapshotKey(
            model_revision=self.model_revision,
            frontend_revision=self.frontend_revision,
            adapter_revision=self.adapter_revision,
            gate_mode=self.gate_mode,
            dtype=self.dtype_name,
            backend=self.backend_name,
            prefix_template_hash=self.prefix_template_hash,
            attachment_hashes=tuple(self.attachment_hashes),
            metadata_hashes=tuple(self.metadata_hashes),
        )

    def reset_cache(self) -> None:
        self.past_key_values = None
        self.latched = False
        self.consumed_tokens = 0
        self.prefix_signal_mask = None
        self.pending_token_id = None
        self.cache_invalidations += 1

    def append_attachment(self, attachment_hash: str, metadata_hash: str | None = None) -> CacheIdentityKey:
        """Append a new signal attachment in causal order (existing pre-signal prefix remains valid)."""
        self.attachment_hashes.append(str(attachment_hash))
        if metadata_hash is not None:
            self.metadata_hashes.append(str(metadata_hash))
        return self.cache_key

    def replace_attachment(self, index: int, new_attachment_hash: str) -> CacheIdentityKey:
        """Replace a previously attached signal; MUST invalidate KV/DeltaNet cache."""
        if not (0 <= index < len(self.attachment_hashes)):
            raise IndexError(f"Attachment index {index} out of range (len={len(self.attachment_hashes)})")
        self.attachment_hashes[index] = str(new_attachment_hash)
        self.reset_cache()
        return self.cache_key

    def set_gate_mode(self, new_mode: GateMode) -> CacheIdentityKey:
        if new_mode not in VALID_GATE_MODES:
            raise ValueError(f"Invalid gate_mode={new_mode!r}")
        if new_mode != self.gate_mode:
            self.gate_mode = new_mode
            self.reset_cache()
        return self.cache_key

    def fork(
        self,
        *,
        text_config: Any | None = None,
        full_attn_layers: frozenset[int] = QWEN35_FULL_ATTN_LAYER_INDICES,
        expected_num_layers: int | None = None,
    ) -> ConversationSignalSession:
        """Create a completely independent deep-cloned branch of this session's hybrid state."""
        if self.past_key_values is None or self.consumed_tokens <= 0:
            raise RuntimeError("Cannot fork ConversationSignalSession before prefill_root populates cache")
        cfg = text_config if text_config is not None else self.text_config
        cloned = ConversationSignalSession(
            model_revision=self.model_revision,
            adapter_revision=self.adapter_revision,
            gate_mode=self.gate_mode,
            frontend_revision=self.frontend_revision,
            dtype_name=self.dtype_name,
            backend_name=self.backend_name,
            prefix_template_hash=self.prefix_template_hash,
            text_config=cfg,
        )
        cloned.attachment_hashes = list(self.attachment_hashes)
        cloned.metadata_hashes = list(self.metadata_hashes)
        cloned.latched = bool(self.latched)
        cloned.consumed_tokens = int(self.consumed_tokens)
        cloned.pending_token_id = self.pending_token_id
        cloned.cache_invalidations = int(self.cache_invalidations)
        cloned.prefix_signal_mask = (
            None if self.prefix_signal_mask is None else self.prefix_signal_mask.detach().clone()
        )
        cloned.past_key_values = clone_session_cache(
            self.past_key_values,
            text_config=cfg,
            full_attn_layers=full_attn_layers,
            expected_num_layers=expected_num_layers,
        )
        return cloned

    def prefill_root(
        self,
        text_backbone: nn.Module,
        inputs_embeds: torch.Tensor,
        *,
        signal_token_mask: torch.Tensor | None = None,
        text_config: Any | None = None,
        gate_mode_override: GateMode | None = None,
    ) -> torch.Tensor:
        """Prefill question-free unpadded B=1 root prefix + signal embeddings and store hybrid cache."""
        if inputs_embeds.ndim != 3 or int(inputs_embeds.shape[0]) != 1:
            raise ValueError(f"EBQ requires unpadded B=1 inputs_embeds, got shape {tuple(inputs_embeds.shape)}")
        if self.past_key_values is not None or self.consumed_tokens != 0:
            raise RuntimeError("prefill_root requires an empty session; call reset_cache() first")

        seq_len = int(inputs_embeds.shape[1])
        if seq_len <= 0:
            raise ValueError("inputs_embeds sequence length must be > 0")
        dev = inputs_embeds.device
        if signal_token_mask is None:
            sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=dev)
        else:
            sig_mask = signal_token_mask.to(device=dev, dtype=torch.bool)
            if sig_mask.shape != (1, seq_len):
                raise ValueError(f"signal_token_mask shape {tuple(sig_mask.shape)} != (1, {seq_len})")

        eff_mode = gate_mode_override if gate_mode_override is not None else self.gate_mode
        st, new_lat = build_causal_gate_mask(
            eff_mode,
            batch_size=1,
            seq_len=seq_len,
            signal_token_mask=sig_mask,
            prev_latched=None,
            device=dev,
        )

        cfg = text_config if text_config is not None else self.text_config
        if cfg is not None:
            self.text_config = cfg

        kwargs: dict[str, Any] = {"inputs_embeds": inputs_embeds, "use_cache": True}
        if _module_accepts_kwarg(text_backbone, "attention_mask"):
            kwargs["attention_mask"] = torch.ones((1, seq_len), dtype=torch.int64, device=dev)
        if _module_accepts_kwarg(text_backbone, "position_ids"):
            kwargs["position_ids"] = torch.arange(0, seq_len, dtype=torch.int64, device=dev).unsqueeze(0)
        if cfg is not None and _module_accepts_kwarg(text_backbone, "cache"):
            from transformers.cache_utils import DynamicCache

            kwargs["cache"] = DynamicCache(config=cfg, offloading=False)

        with torch.inference_mode(), modality_gate_context(st):
            out = text_backbone(**kwargs)
        hidden, cache = _backbone_hidden_and_cache(out)
        if cache is None:
            raise RuntimeError("Backbone did not return a cache object when use_cache=True")
        self.past_key_values = cache
        self.latched = bool(new_lat[0].item())
        self.consumed_tokens = seq_len
        self.prefix_signal_mask = sig_mask.detach().cpu().clone()
        self.pending_token_id = None
        return hidden

    def advance_continuation(
        self,
        text_backbone: nn.Module,
        new_embeds: torch.Tensor,
        *,
        signal_token_mask: torch.Tensor | None = None,
        gate_mode_override: GateMode | None = None,
    ) -> torch.Tensor:
        """Advance an existing B=1 session/fork by U tokens using explicit position_ids and no cache_position."""
        if self.past_key_values is None:
            raise RuntimeError("Cannot advance_continuation before prefill_root")
        if new_embeds.ndim != 3 or int(new_embeds.shape[0]) != 1:
            raise ValueError(f"EBQ continuation requires unpadded B=1, got shape {tuple(new_embeds.shape)}")
        u_len = int(new_embeds.shape[1])
        if u_len <= 0:
            raise ValueError("new_embeds must have U >= 1 tokens")

        p_len = int(self.consumed_tokens)
        if hasattr(self.past_key_values, "get_seq_length"):
            cache_seq = int(self.past_key_values.get_seq_length())
            if cache_seq != p_len:
                raise RuntimeError(f"Cache seq length {cache_seq} != session.consumed_tokens {p_len}")

        dev = new_embeds.device
        if signal_token_mask is None:
            sig_mask = torch.zeros((1, u_len), dtype=torch.bool, device=dev)
        else:
            sig_mask = signal_token_mask.to(device=dev, dtype=torch.bool)
            if sig_mask.shape != (1, u_len):
                raise ValueError(f"signal_token_mask shape {tuple(sig_mask.shape)} != (1, {u_len})")

        eff_mode = gate_mode_override if gate_mode_override is not None else self.gate_mode
        prev_lat_t = torch.tensor([bool(self.latched)], dtype=torch.bool, device=dev)
        st, new_lat = build_causal_gate_mask(
            eff_mode,
            batch_size=1,
            seq_len=u_len,
            signal_token_mask=sig_mask,
            prev_latched=prev_lat_t,
            device=dev,
        )

        kwargs: dict[str, Any] = {"inputs_embeds": new_embeds, "use_cache": True}
        if _module_accepts_kwarg(text_backbone, "attention_mask"):
            kwargs["attention_mask"] = torch.ones((1, p_len + u_len), dtype=torch.int64, device=dev)
        if _module_accepts_kwarg(text_backbone, "position_ids"):
            kwargs["position_ids"] = torch.arange(p_len, p_len + u_len, dtype=torch.int64, device=dev).unsqueeze(0)
        if _module_accepts_kwarg(text_backbone, "cache"):
            kwargs["cache"] = self.past_key_values
        else:
            kwargs["past_key_values"] = self.past_key_values

        with torch.inference_mode(), modality_gate_context(st):
            out = text_backbone(**kwargs)
        hidden, new_cache = _backbone_hidden_and_cache(out)
        if new_cache is not None:
            self.past_key_values = new_cache
        self.latched = bool(new_lat[0].item())
        self.consumed_tokens = p_len + u_len
        if self.prefix_signal_mask is not None:
            self.prefix_signal_mask = torch.cat([self.prefix_signal_mask, sig_mask.detach().cpu()], dim=1)
        return hidden


def build_followup_turn_ids(
    session: ConversationSignalSession,
    tokenizer: Any,
    followup_prompt: str,
    *,
    enable_thinking: bool = False,
) -> list[int]:
    """Consume pending final generated token + EOS (if needed) once before next user/assistant turn."""
    ids: list[int] = []
    eos_id = getattr(tokenizer, "eos_token_id", None)
    if session.pending_token_id is not None:
        pend = int(session.pending_token_id)
        ids.append(pend)
        if eos_id is not None and pend != int(eos_id):
            ids.append(int(eos_id))
        session.pending_token_id = None
    think_block = "" if enable_thinking else "<think>\n\n</think>\n\n"
    turn_str = (
        f"\n<|im_start|>user\n{followup_prompt}<|im_end|>\n"
        f"<|im_start|>assistant\n{think_block}"
    )
    enc = tokenizer(turn_str, add_special_tokens=False)
    turn_ids = enc["input_ids"] if isinstance(enc, dict) else enc.input_ids
    ids.extend(int(x) for x in turn_ids)
    return ids


def greedy_decode_from_session(
    session: ConversationSignalSession,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    embed_layer: nn.Module,
    tokenizer: Any,
    continuation_embeds: torch.Tensor,
    *,
    max_new_tokens: int = 96,
    gate_mode_override: GateMode | None = None,
) -> tuple[str, dict[str, Any]]:
    """Continue an unpadded B=1 ConversationSignalSession with greedy decoding and pending-token tracking."""
    if session.pending_token_id is not None:
        pend_t = torch.tensor([[int(session.pending_token_id)]], dtype=torch.long, device=continuation_embeds.device)
        pend_e = embed_layer(pend_t).to(dtype=continuation_embeds.dtype)
        continuation_embeds = torch.cat([pend_e, continuation_embeds], dim=1)
        session.pending_token_id = None

    eos_id = getattr(tokenizer, "eos_token_id", None)
    with torch.inference_mode():
        h = session.advance_continuation(
            text_backbone,
            continuation_embeds,
            signal_token_mask=None,
            gate_mode_override=gate_mode_override,
        )
        logits = lm_head(h[:, -1:, :])[:, 0, :]
        next_tok = logits.argmax(dim=-1, keepdim=True)
        gen_ids: list[int] = [int(next_tok.item())]
        term_reason = "max_new_tokens"

        if eos_id is not None and gen_ids[-1] == int(eos_id):
            term_reason = "eos"
        else:
            for _ in range(int(max_new_tokens) - 1):
                step_e = embed_layer(next_tok).to(dtype=continuation_embeds.dtype)
                h = session.advance_continuation(
                    text_backbone,
                    step_e,
                    signal_token_mask=None,
                    gate_mode_override=gate_mode_override,
                )
                logits = lm_head(h)[:, 0, :]
                next_tok = logits.argmax(dim=-1, keepdim=True)
                tid = int(next_tok.item())
                gen_ids.append(tid)
                if eos_id is not None and tid == int(eos_id):
                    term_reason = "eos"
                    break

    session.pending_token_id = int(gen_ids[-1])
    clean_ids = gen_ids[:-1] if (term_reason == "eos" and eos_id is not None) else gen_ids
    txt = str(tokenizer.decode(clean_ids, skip_special_tokens=True)).strip()
    return txt, {
        "text": txt,
        "termination_reason": term_reason,
        "generated_tokens": len(gen_ids),
        "token_ids": gen_ids,
    }


def _snapshot_cache_tensors(
    cache: Any,
    *,
    full_attn_layers: frozenset[int] = QWEN35_FULL_ATTN_LAYER_INDICES,
) -> list[tuple[torch.Tensor, torch.Tensor]]:
    if isinstance(cache, (list, tuple)):
        return [(a.detach().clone(), b.detach().clone()) for a, b in cache]
    snaps: list[tuple[torch.Tensor, torch.Tensor]] = []
    for i, layer in enumerate(cache.layers):
        if i in full_attn_layers:
            snaps.append((layer.keys.detach().clone(), layer.values.detach().clone()))
        else:
            snaps.append((layer.conv_states[0].detach().clone(), layer.recurrent_states[0].detach().clone()))
    return snaps


def _collect_cache_ptrs(
    cache: Any,
    *,
    full_attn_layers: frozenset[int] = QWEN35_FULL_ATTN_LAYER_INDICES,
) -> list[int]:
    ptrs: list[int] = []
    if isinstance(cache, (list, tuple)):
        for a, b in cache:
            ptrs.append(int(a.untyped_storage().data_ptr()))
            ptrs.append(int(b.untyped_storage().data_ptr()))
        return ptrs
    for i, layer in enumerate(cache.layers):
        if i in full_attn_layers:
            ptrs.append(int(layer.keys.untyped_storage().data_ptr()))
            ptrs.append(int(layer.values.untyped_storage().data_ptr()))
        else:
            ptrs.append(int(layer.conv_states[0].untyped_storage().data_ptr()))
            ptrs.append(int(layer.recurrent_states[0].untyped_storage().data_ptr()))
    return ptrs


def _assert_cache_equal(
    cache: Any,
    snaps: Sequence[tuple[torch.Tensor, torch.Tensor]],
    *,
    full_attn_layers: frozenset[int] = QWEN35_FULL_ATTN_LAYER_INDICES,
) -> None:
    if isinstance(cache, (list, tuple)):
        assert len(cache) == len(snaps)
        for (a, b), (sa, sb) in zip(cache, snaps):
            assert torch.equal(a, sa) and torch.equal(b, sb)
        return
    assert len(cache.layers) == len(snaps)
    for i, (layer, (sa, sb)) in enumerate(zip(cache.layers, snaps)):
        if i in full_attn_layers:
            assert torch.equal(layer.keys, sa)
            assert torch.equal(layer.values, sb)
            assert layer.keys.dtype == sa.dtype and layer.keys.device == sa.device
        else:
            assert torch.equal(layer.conv_states[0], sa)
            assert torch.equal(layer.recurrent_states[0], sb)
            assert bool(layer.has_previous_state[0]) is True
            assert bool(layer.record_past) is False


def verify_ebq_hybrid_cache_fork(
    text_backbone: nn.Module,
    lm_head: nn.Module,
    *,
    root_embeds: torch.Tensor,
    root_signal_mask: torch.Tensor,
    cont_a_embeds: torch.Tensor,
    step_a_embeds: Sequence[torch.Tensor],
    cont_b_embeds: torch.Tensor,
    step_b_embeds: Sequence[torch.Tensor],
    text_config: Any | None = None,
    gate_mode: GateMode = "prefix_latched",
    full_attn_layers: frozenset[int] = QWEN35_FULL_ATTN_LAYER_INDICES,
    expected_num_layers: int | None = None,
) -> dict[str, Any]:
    """Execute the full Astra Q1 EBQ hybrid cache fork release gate.

    Verifies:
      1. Tensor, flag, seq_length, dtype, and device equality at fork time.
      2. Strict storage pointer disjointness across (root, fork_A, fork_B).
      3. Both advance orders (A->B and B->A) through multi-token + single-token decode steps
         with zero mutation of root or untouched sibling.
      4. Bitwise logit identity vs independent fresh prefills using identical chunking.
      5. Same-state native (`frozen`) vs adapted (`prefix_latched`) readout check from cloned root.
    """
    if len(step_a_embeds) < 2 or len(step_b_embeds) < 2:
        raise ValueError("Need at least 2 single-token decode steps per branch to test in-place conv updates")

    def _run_fresh_reference(chunks: Sequence[tuple[torch.Tensor, torch.Tensor | None]]) -> torch.Tensor:
        ref = ConversationSignalSession(
            model_revision="ref",
            adapter_revision="ref",
            gate_mode=gate_mode,
            text_config=text_config,
        )
        h = ref.prefill_root(
            text_backbone,
            chunks[0][0],
            signal_token_mask=chunks[0][1],
            text_config=text_config,
        )
        for ch_emb, ch_mask in chunks[1:]:
            h = ref.advance_continuation(text_backbone, ch_emb, signal_token_mask=ch_mask)
        with torch.inference_mode():
            return lm_head(h[:, -1:, :])[:, 0, :].detach().clone()

    fresh_a_logits = _run_fresh_reference(
        [(root_embeds, root_signal_mask), (cont_a_embeds, None)] + [(s, None) for s in step_a_embeds]
    )
    fresh_b_logits = _run_fresh_reference(
        [(root_embeds, root_signal_mask), (cont_b_embeds, None)] + [(s, None) for s in step_b_embeds]
    )

    def _run_order(first: str) -> dict[str, Any]:
        root = ConversationSignalSession(
            model_revision="ebq",
            adapter_revision="ebq",
            gate_mode=gate_mode,
            text_config=text_config,
        )
        root.prefill_root(
            text_backbone,
            root_embeds,
            signal_token_mask=root_signal_mask,
            text_config=text_config,
        )
        root_snap = _snapshot_cache_tensors(root.past_key_values, full_attn_layers=full_attn_layers)

        fork_a = root.fork(
            text_config=text_config,
            full_attn_layers=full_attn_layers,
            expected_num_layers=expected_num_layers,
        )
        fork_b = root.fork(
            text_config=text_config,
            full_attn_layers=full_attn_layers,
            expected_num_layers=expected_num_layers,
        )
        _assert_cache_equal(fork_a.past_key_values, root_snap, full_attn_layers=full_attn_layers)
        _assert_cache_equal(fork_b.past_key_values, root_snap, full_attn_layers=full_attn_layers)
        assert fork_a.latched == root.latched and fork_b.latched == root.latched
        assert fork_a.consumed_tokens == root.consumed_tokens and fork_b.consumed_tokens == root.consumed_tokens

        ptrs = (
            _collect_cache_ptrs(root.past_key_values, full_attn_layers=full_attn_layers)
            + _collect_cache_ptrs(fork_a.past_key_values, full_attn_layers=full_attn_layers)
            + _collect_cache_ptrs(fork_b.past_key_values, full_attn_layers=full_attn_layers)
        )
        assert len(ptrs) == len(set(ptrs)), f"Aliased cache pointers detected: {len(ptrs)} vs {len(set(ptrs))}"

        def _advance_branch(branch: ConversationSignalSession, c_emb: torch.Tensor, s_embs: Sequence[torch.Tensor]) -> torch.Tensor:
            h = branch.advance_continuation(text_backbone, c_emb, signal_token_mask=None)
            for s in s_embs:
                h = branch.advance_continuation(text_backbone, s, signal_token_mask=None)
            with torch.inference_mode():
                return lm_head(h[:, -1:, :])[:, 0, :].detach().clone()

        if first == "A":
            b_pre_snap = _snapshot_cache_tensors(fork_b.past_key_values, full_attn_layers=full_attn_layers)
            logits_a = _advance_branch(fork_a, cont_a_embeds, step_a_embeds)
            _assert_cache_equal(root.past_key_values, root_snap, full_attn_layers=full_attn_layers)
            _assert_cache_equal(fork_b.past_key_values, b_pre_snap, full_attn_layers=full_attn_layers)

            a_post_snap = _snapshot_cache_tensors(fork_a.past_key_values, full_attn_layers=full_attn_layers)
            logits_b = _advance_branch(fork_b, cont_b_embeds, step_b_embeds)
            _assert_cache_equal(root.past_key_values, root_snap, full_attn_layers=full_attn_layers)
            _assert_cache_equal(fork_a.past_key_values, a_post_snap, full_attn_layers=full_attn_layers)
        else:
            a_pre_snap = _snapshot_cache_tensors(fork_a.past_key_values, full_attn_layers=full_attn_layers)
            logits_b = _advance_branch(fork_b, cont_b_embeds, step_b_embeds)
            _assert_cache_equal(root.past_key_values, root_snap, full_attn_layers=full_attn_layers)
            _assert_cache_equal(fork_a.past_key_values, a_pre_snap, full_attn_layers=full_attn_layers)

            b_post_snap = _snapshot_cache_tensors(fork_b.past_key_values, full_attn_layers=full_attn_layers)
            logits_a = _advance_branch(fork_a, cont_a_embeds, step_a_embeds)
            _assert_cache_equal(root.past_key_values, root_snap, full_attn_layers=full_attn_layers)
            _assert_cache_equal(fork_b.past_key_values, b_post_snap, full_attn_layers=full_attn_layers)

        diff_a = float((logits_a.float() - fresh_a_logits.float()).abs().max().item())
        diff_b = float((logits_b.float() - fresh_b_logits.float()).abs().max().item())
        assert torch.equal(logits_a, fresh_a_logits), f"Fork A logit mismatch vs fresh prefill: max_abs={diff_a}"
        assert torch.equal(logits_b, fresh_b_logits), f"Fork B logit mismatch vs fresh prefill: max_abs={diff_b}"

        # Readout separation test from identical cloned root
        f_nat = root.fork(text_config=text_config, full_attn_layers=full_attn_layers, expected_num_layers=expected_num_layers)
        f_adp = root.fork(text_config=text_config, full_attn_layers=full_attn_layers, expected_num_layers=expected_num_layers)
        with torch.inference_mode():
            h_nat = f_nat.advance_continuation(text_backbone, cont_a_embeds, gate_mode_override="frozen")
            h_adp = f_adp.advance_continuation(text_backbone, cont_a_embeds, gate_mode_override="prefix_latched")
            l_nat = lm_head(h_nat[:, -1:, :])[:, 0, :]
            l_adp = lm_head(h_adp[:, -1:, :])[:, 0, :]
        readout_diff = float((l_adp.float() - l_nat.float()).abs().max().item())
        return {
            "total_distinct_pointers": len(ptrs),
            "fork_a_vs_fresh_max_abs": diff_a,
            "fork_b_vs_fresh_max_abs": diff_b,
            "native_vs_adapted_readout_max_abs": readout_diff,
        }

    res_ab = _run_order("A")
    res_ba = _run_order("B")
    return {
        "passed": True,
        "total_distinct_pointers": res_ab["total_distinct_pointers"],
        "order_A_then_B": res_ab,
        "order_B_then_A": res_ba,
    }


# ---------------------------------------------------------------------------
# Stateful Hybrid Attention + Gated DeltaNet Mock for Exhaustive CPU Verification
# ---------------------------------------------------------------------------
class _StatefulMockFullAttn(nn.Module):
    """Causal multi-head self-attention with exact incremental KV cache."""

    def __init__(self, hidden_size: int, num_heads: int = 4) -> None:
        super().__init__()
        assert hidden_size % num_heads == 0
        self.hidden_size = hidden_size
        self.num_heads = num_heads
        self.head_dim = hidden_size // num_heads
        self.q_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.k_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.v_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.o_proj = nn.Linear(hidden_size, hidden_size, bias=False)

    def forward(
        self,
        x: torch.Tensor,
        past_kv: tuple[torch.Tensor, torch.Tensor] | None = None,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor]]:
        bsz, seqlen, _ = x.shape
        q = self.q_proj(x).view(bsz, seqlen, self.num_heads, self.head_dim).transpose(1, 2)
        k = self.k_proj(x).view(bsz, seqlen, self.num_heads, self.head_dim).transpose(1, 2)
        v = self.v_proj(x).view(bsz, seqlen, self.num_heads, self.head_dim).transpose(1, 2)
        past_len = 0
        if past_kv is not None:
            past_len = past_kv[0].shape[2]
            k = torch.cat([past_kv[0], k], dim=2)
            v = torch.cat([past_kv[1], v], dim=2)
        total_len = k.shape[2]
        scores = torch.matmul(q, k.transpose(-2, -1)) / math.sqrt(float(self.head_dim))
        # Strict causal mask for positions [past_len .. past_len + seqlen - 1]
        q_pos = torch.arange(past_len, past_len + seqlen, device=x.device).unsqueeze(1)
        k_pos = torch.arange(total_len, device=x.device).unsqueeze(0)
        causal_mask = k_pos <= q_pos
        scores = scores.masked_fill(~causal_mask.view(1, 1, seqlen, total_len), float("-inf"))
        attn = torch.softmax(scores.float(), dim=-1).to(dtype=x.dtype)
        ctx = torch.matmul(attn, v).transpose(1, 2).contiguous().view(bsz, seqlen, self.hidden_size)
        return self.o_proj(ctx), (k, v)


class _StatefulMockDeltaNet(nn.Module):
    """Stateful Gated DeltaNet mock with conv history + recurrent matrix state S_t + a/b decay gates."""

    def __init__(self, hidden_size: int, num_heads: int = 4, conv_kernel: int = 4) -> None:
        super().__init__()
        assert hidden_size % num_heads == 0
        self.hidden_size = hidden_size
        self.num_heads = num_heads
        self.head_dim = hidden_size // num_heads
        self.conv_kernel = conv_kernel
        self.in_proj_qkv = nn.Linear(hidden_size, 3 * hidden_size, bias=False)
        self.in_proj_z = nn.Linear(hidden_size, hidden_size, bias=False)
        self.in_proj_a = nn.Linear(hidden_size, num_heads, bias=False)
        self.in_proj_b = nn.Linear(hidden_size, num_heads, bias=False)
        self.out_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.conv1d = nn.Conv1d(
            3 * hidden_size,
            3 * hidden_size,
            kernel_size=conv_kernel,
            groups=3 * hidden_size,
            bias=False,
        )

    def forward(
        self,
        x: torch.Tensor,
        past_state: tuple[torch.Tensor, torch.Tensor] | None = None,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor]]:
        bsz, seqlen, _ = x.shape
        raw_qkv = self.in_proj_qkv(x)  # (B, S, 3D)
        z_gate = torch.sigmoid(self.in_proj_z(x))  # (B, S, D)
        alpha_decay = torch.sigmoid(self.in_proj_a(x))  # (B, S, H)
        beta_write = torch.sigmoid(self.in_proj_b(x))   # (B, S, H)

        if past_state is None:
            conv_buf = torch.zeros((bsz, 3 * self.hidden_size, self.conv_kernel - 1), dtype=x.dtype, device=x.device)
            rec_s = torch.zeros((bsz, self.num_heads, self.head_dim, self.head_dim), dtype=torch.float32, device=x.device)
        else:
            conv_buf, rec_s = past_state

        qkv_t = raw_qkv.transpose(1, 2)  # (B, 3D, S)
        conv_in = torch.cat([conv_buf, qkv_t], dim=2)
        conv_out = F.silu(self.conv1d(conv_in)).transpose(1, 2)  # (B, S, 3D)
        new_conv_buf = conv_in[:, :, -(self.conv_kernel - 1) :].contiguous()

        q_all, k_all, v_all = conv_out.chunk(3, dim=-1)
        q_all = F.normalize(q_all.view(bsz, seqlen, self.num_heads, self.head_dim).float(), dim=-1)
        k_all = F.normalize(k_all.view(bsz, seqlen, self.num_heads, self.head_dim).float(), dim=-1)
        v_all = v_all.view(bsz, seqlen, self.num_heads, self.head_dim).float()

        s_cur = rec_s
        outs: list[torch.Tensor] = []
        for t in range(seqlen):
            qt = q_all[:, t]  # (B, H, Dh)
            kt = k_all[:, t]
            vt = v_all[:, t]
            at = alpha_decay[:, t].float().view(bsz, self.num_heads, 1, 1)
            bt = beta_write[:, t].float().view(bsz, self.num_heads, 1, 1)
            # Delta rule update: S_t = a_t * S_{t-1} + b_t * (v_t - S_{t-1} k_t) k_t^T
            pred_v = torch.einsum("bhij,bhj->bhi", s_cur, kt)
            delta_v = vt - pred_v
            s_cur = at * s_cur + bt * torch.einsum("bhi,bhj->bhij", delta_v, kt)
            yt = torch.einsum("bhij,bhj->bhi", s_cur, qt)
            outs.append(yt.reshape(bsz, self.hidden_size))
        y_seq = torch.stack(outs, dim=1).to(dtype=x.dtype) * z_gate
        return self.out_proj(y_seq), (new_conv_buf, s_cur)


class _StatefulMockMLP(nn.Module):
    def __init__(self, hidden_size: int, intermediate_size: int) -> None:
        super().__init__()
        self.gate_proj = nn.Linear(hidden_size, intermediate_size, bias=False)
        self.up_proj = nn.Linear(hidden_size, intermediate_size, bias=False)
        self.down_proj = nn.Linear(intermediate_size, hidden_size, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.down_proj(F.silu(self.gate_proj(x)) * self.up_proj(x))


class _StatefulMockDecoderLayer(nn.Module):
    def __init__(self, hidden_size: int, intermediate_size: int, is_full_attn: bool) -> None:
        super().__init__()
        self.is_full_attn = is_full_attn
        self.input_layernorm = nn.RMSNorm(hidden_size, eps=1e-6)
        self.post_attention_layernorm = nn.RMSNorm(hidden_size, eps=1e-6)
        if is_full_attn:
            self.self_attn = _StatefulMockFullAttn(hidden_size)
        else:
            self.linear_attn = _StatefulMockDeltaNet(hidden_size)
        self.mlp = _StatefulMockMLP(hidden_size, intermediate_size)

    def forward(self, x: torch.Tensor, past_layer_state: Any = None) -> tuple[torch.Tensor, Any]:
        h = self.input_layernorm(x)
        if self.is_full_attn:
            attn_out, new_state = self.self_attn(h, past_kv=past_layer_state)
        else:
            attn_out, new_state = self.linear_attn(h, past_state=past_layer_state)
        x = x + attn_out
        x = x + self.mlp(self.post_attention_layernorm(x))
        return x, new_state


class _DummyVisionTower(nn.Module):
    """Dummy vision encoder verifying LoRA injection NEVER touches vision subtrees."""

    def __init__(self, hidden_size: int) -> None:
        super().__init__()
        self.q_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.gate_proj = nn.Linear(hidden_size, hidden_size, bias=False)


class TinyHybridQwen35(nn.Module):
    """Stateful 4-layer (3 DeltaNet + 1 Full-Attn) mock mirroring Qwen3_5ForConditionalGeneration."""

    def __init__(
        self,
        vocab_size: int = 512,
        hidden_size: int = 320,
        intermediate_size: int = 640,
        num_layers: int = 4,
    ) -> None:
        super().__init__()
        self.vocab_size = vocab_size
        self.hidden_size = hidden_size

        class _LanguageModel(nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.embed_tokens = nn.Embedding(vocab_size, hidden_size)
                # Mirror Qwen3.5 3:1 DeltaNet:FullAttn ratio -> last layer of each 4-block is FullAttn
                self.layers = nn.ModuleList(
                    [
                        _StatefulMockDecoderLayer(hidden_size, intermediate_size, is_full_attn=((i + 1) % 4 == 0))
                        for i in range(num_layers)
                    ]
                )
                self.norm = nn.RMSNorm(hidden_size, eps=1e-6)

        class _OuterModel(nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.language_model = _LanguageModel()
                self.visual = _DummyVisionTower(hidden_size)

        self.model = _OuterModel()
        self.lm_head = nn.Linear(hidden_size, vocab_size, bias=False)

    def get_input_embeddings(self) -> nn.Embedding:
        return self.model.language_model.embed_tokens

    def forward(
        self,
        *,
        input_ids: torch.Tensor | None = None,
        inputs_embeds: torch.Tensor | None = None,
        past_key_values: list[Any] | None = None,
        use_cache: bool = True,
    ) -> dict[str, Any]:
        if inputs_embeds is None:
            if input_ids is None:
                raise ValueError("Provide input_ids or inputs_embeds")
            h = self.model.language_model.embed_tokens(input_ids)
        else:
            h = inputs_embeds

        new_cache: list[Any] = []
        for idx, layer in enumerate(self.model.language_model.layers):
            pst = None if past_key_values is None else past_key_values[idx]
            h, nst = layer(h, past_layer_state=pst)
            if use_cache:
                new_cache.append(nst)
        h = self.model.language_model.norm(h)
        logits = self.lm_head(h)
        return {
            "logits": logits,
            "past_key_values": new_cache if use_cache else None,
        }
