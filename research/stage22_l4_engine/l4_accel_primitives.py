"""M14 Parity-Gated L4 Acceleration Primitives (`research/stage22_l4_engine/l4_accel_primitives.py`).

Additive, drop-in wrappers/subclasses & helpers engineered beside frozen
`research/stage20_rcg_rnd/lora_cache_s20.py` (ZERO edits to frozen files):
1. `lock_backend_tuple(device)`: locks `TF32=False` and captures exact provenance tuple
   `(torch, cuda, triton, fla, causal_conv1d, gpu_name, sm_arch)`.
2. `ActiveOnlyQProjLoRA` (`P0_act`): active-only `lora_B_q[4096, r]` saving `6.00 MiB`
   (param + AdamW `m/v` on 8-layer Qwen3.5-4B `r=16`) and halving `q_proj` B-GEMM, with
   mutually exclusive `compact_q_only` vs `isolate_q_gate` (Ruling H6) and fixed
   `rsLoRA scaling = 4.0 / sqrt(r)`.
3. `FP32FusedSwiGLULoRA`: computes `F.silu(g0.float()+dg)*(u0.float()+du) - F.silu(g0.float())*u0.float()`
   in strict FP32 before clean cast back, preventing BF16 `+-3.91e-3` half-ULP annihilation.
4. `keyed_splitmix_digest_128(tensor, key0, key1)`: keyed nonlinear 128-bit SplitMix/AR-mul
   cache eviction digest (ZERO plain XOR!) plus `frozen_weights_sha256(model)` for start+end audit.
5. `ImmutablePrefixKVCache`: immutable `S_sys` prefix KV cache wrapper + strict
   `repeat_interleave(Q, dim=0).contiguous()` fork decode (NEVER `.expand()`!), explicitly
   guarding against GDN `DynamicCache` mutation and accounting for `49.50 MiB/page` FP32
   `mamba_ssm_dtype`.
6. `build_right_padded_batch(...)`: right-padded micro-batcher for `B=4` (`1A`) / `B=8..16` (`1C`)
   that raises `ValueError` if left-padding is requested on a hybrid GDN model.
7. `fast_grad_norm_and_fused_adamw(...)`: `torch._foreach_norm` + `AdamW(fused=True)` helper
   cutting GPU syncs from `>500` to `~5`/step with fail-closed finite-norm gating.
"""
from __future__ import annotations

import contextlib
from dataclasses import dataclass
import hashlib
import importlib.metadata
import inspect
import json
import math
import os
import sys
from typing import Any, Callable, Iterator, Literal, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage20_rcg_rnd import (
    S20_FULL_ATTN_LAYERS,
    S20_LORA_DROPOUT,
    S20_LORA_RANK,
    S20_LORA_TARGETS_ORDERED,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    S20PrefixLatchedLoRALinear,
    _locate_text_layers,
    build_interleaved_q_only_mask,
    extract_s20_cache_metadata,
    extract_s20_cache_tensors,
    get_active_gate_state,
    hash_s20_cache_bytes,
)

from . import (
    S22_L4_GDN_CONV_MIB_PER_PAGE,
    S22_L4_GDN_PAGE_BYTES,
    S22_L4_GDN_PAGE_MIB,
    S22_L4_GDN_RECURRENT_MIB_PER_PAGE,
    S22_L4_NUM_GDN_LAYERS,
    S22_L4_RSLORA_NUMERATOR,
)


# ---------------------------------------------------------------------------
# 1. Backend Provenance Tuple Locking (TF32=False, Exact Kernel Versions)
# ---------------------------------------------------------------------------

def _safe_pkg_version(candidates: Sequence[str]) -> str | None:
    for dist_name in candidates:
        try:
            ver = importlib.metadata.version(dist_name)
            if ver:
                return str(ver)
        except importlib.metadata.PackageNotFoundError:
            continue
        except Exception:
            continue
    return None


@dataclass(frozen=True)
class BackendTuple:
    """Locked execution backend provenance tuple preventing cross-kernel McNemar/DiD."""

    torch: str
    cuda: str | None
    triton: str | None
    fla: str | None
    causal_conv1d: str | None
    gpu_name: str
    sm_arch: str

    def as_tuple(self) -> tuple[str, str | None, str | None, str | None, str | None, str, str]:
        return (
            self.torch,
            self.cuda,
            self.triton,
            self.fla,
            self.causal_conv1d,
            self.gpu_name,
            self.sm_arch,
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "torch": self.torch,
            "cuda": self.cuda,
            "triton": self.triton,
            "fla": self.fla,
            "causal_conv1d": self.causal_conv1d,
            "gpu_name": self.gpu_name,
            "sm_arch": self.sm_arch,
            "tf32_enabled": False,
        }

    def digest_sha256(self) -> str:
        payload = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"), allow_nan=False)
        return hashlib.sha256(payload.encode("utf-8")).hexdigest()

    def compute_abi_dict(self, *, dtype: str | None = None) -> dict[str, Any]:
        """Compute-ABI fingerprint for training resumes (excludes minor host driver patches)."""
        cudnn_ver: str | None = None
        if hasattr(torch.backends, "cudnn"):
            try:
                if torch.backends.cudnn.is_available():
                    raw_cudnn = torch.backends.cudnn.version()
                    cudnn_ver = str(raw_cudnn) if raw_cudnn is not None else None
            except Exception:
                cudnn_ver = None
        transformers_ver = _safe_pkg_version(("transformers",))
        return {
            "gpu_arch": self.sm_arch,
            "torch": self.torch,
            "cuda": self.cuda,
            "cudnn": cudnn_ver,
            "triton": self.triton,
            "transformers": transformers_ver,
            "fla": self.fla,
            "causal_conv1d": self.causal_conv1d,
            "tf32": False,
            "dtype": str(dtype) if dtype is not None else None,
        }

    def compute_abi_sha256(self, *, dtype: str | None = None) -> str:
        payload = json.dumps(
            self.compute_abi_dict(dtype=dtype),
            sort_keys=True,
            separators=(",", ":"),
            allow_nan=False,
        )
        return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def compute_abi_sha256(backend: BackendTuple, *, dtype: str | None = None) -> str:
    """Return canonical SHA-256 of the Compute-ABI tuple for `backend` (Ruling M-10 / D9)."""
    return backend.compute_abi_sha256(dtype=dtype)


def enforce_qwen35_torch_ref_gdn() -> dict[str, Any]:
    """Enforce exact IEEE FP32 PyTorch GDN reference on Qwen3.5 (workaround for fla#1598).

    On real Qwen/Qwen3.5-4B in BF16, `fla`'s Triton `chunk_gated_delta_rule` corrupts early-layer
    gradients (Layer 3 cos~0.47, rel_l2~1.21) while `transformers`' pure-PyTorch reference
    `torch_chunk_gated_delta_rule` executes UT solve & chunk recurrence in exact FP32 (`allow_tf32=False`).
    Set `EMFF_QWEN35_GDN_BACKEND=fla` explicitly only for diagnostic A/B comparisons.
    """
    os.environ.setdefault("TRITON_F32_DEFAULT", "ieee")
    requested = os.environ.get("EMFF_QWEN35_GDN_BACKEND", "torch_ref").strip().lower()
    use_fla = requested == "fla"
    unwrapped: list[str] = []
    if not use_fla:
        if "fla" not in sys.modules:
            sys.modules["fla"] = None  # type: ignore[assignment]
        mod = sys.modules.get("transformers.models.qwen3_5.modeling_qwen3_5")
        if mod is not None:
            for fn_name in ("torch_chunk_gated_delta_rule", "torch_recurrent_gated_delta_rule"):
                fn = getattr(mod, fn_name, None)
                if callable(fn):
                    raw_fn = inspect.unwrap(fn)
                    if raw_fn is not fn:
                        setattr(mod, fn_name, raw_fn)
                        unwrapped.append(fn_name)
    return {
        "gdn_backend": "fla" if use_fla else "torch_ref_fp32_acc",
        "triton_f32_default": os.environ.get("TRITON_F32_DEFAULT"),
        "fla_import_blocked": (not use_fla) and (sys.modules.get("fla") is None),
        "unwrapped_funcs": unwrapped,
    }


def lock_backend_tuple(device: torch.device | str | None = None) -> BackendTuple:
    """Lock `TF32=False` and return exact `(torch, cuda, triton, fla, causal_conv1d, gpu_name, sm_arch)`."""
    gdn_info = enforce_qwen35_torch_ref_gdn()
    if device is None:
        dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    else:
        dev = torch.device(device)

    # Strictly disable TF32 across CUDA matmul / cuDNN and enforce highest FP32 precision
    if hasattr(torch.backends, "cuda") and hasattr(torch.backends.cuda, "matmul"):
        torch.backends.cuda.matmul.allow_tf32 = False
    if hasattr(torch.backends, "cudnn"):
        torch.backends.cudnn.allow_tf32 = False
        torch.backends.cudnn.benchmark = False
    if hasattr(torch, "set_float32_matmul_precision"):
        try:
            torch.set_float32_matmul_precision("highest")
        except Exception:
            pass

    torch_ver = str(torch.__version__)
    cuda_ver = str(torch.version.cuda) if getattr(torch.version, "cuda", None) is not None else None
    triton_ver = _safe_pkg_version(("triton",))
    raw_fla_ver = _safe_pkg_version(("flash-linear-attention", "fla"))
    if gdn_info["gdn_backend"] == "torch_ref_fp32_acc":
        fla_ver: str | None = (
            f"torch_ref_fp32_acc(fla_disabled:{raw_fla_ver})"
            if raw_fla_ver is not None
            else "torch_ref_fp32_acc"
        )
    else:
        fla_ver = raw_fla_ver
    conv1d_ver = _safe_pkg_version(("causal-conv1d", "causal_conv1d"))

    if dev.type == "cuda" and torch.cuda.is_available():
        idx = int(dev.index) if dev.index is not None else int(torch.cuda.current_device())
        gpu_name = str(torch.cuda.get_device_name(idx))
        cap_major, cap_minor = torch.cuda.get_device_capability(idx)
        sm_arch = f"sm_{cap_major}{cap_minor}"
    else:
        gpu_name = "cpu"
        sm_arch = "cpu"

    return BackendTuple(
        torch=torch_ver,
        cuda=cuda_ver,
        triton=triton_ver,
        fla=fla_ver,
        causal_conv1d=conv1d_ver,
        gpu_name=gpu_name,
        sm_arch=sm_arch,
    )


def assert_backend_tuple_match(arm_a: BackendTuple, arm_b: BackendTuple) -> bool:
    """Forbid cross-backend paired statistical comparisons (Dispute D4)."""
    if arm_a.as_tuple() != arm_b.as_tuple():
        raise RuntimeError(
            f"Backend tuple mismatch forbids paired comparison: arm_a={arm_a.as_tuple()} != arm_b={arm_b.as_tuple()}"
        )
    return True


# ---------------------------------------------------------------------------
# 2. Active-Only q_proj LoRA (`P0_act`) with Ruling H6 Hygiene & rsLoRA 4/sqrt(r)
# ---------------------------------------------------------------------------

def compute_rslora_scaling(
    rank: int,
    *,
    use_rslora: bool = True,
    rslora_numerator: float = S22_L4_RSLORA_NUMERATOR,
    alpha: float | None = None,
    allow_legacy_scaling: bool = False,
) -> float:
    """Compute locked scaling (`4.0 / sqrt(r)` under rsLoRA; guards against `16.0 / sqrt(r)` bug)."""
    r_int = int(rank)
    if r_int <= 0:
        raise ValueError(f"rank must be positive, got {rank}")

    if use_rslora:
        num = float(rslora_numerator)
        if not math.isfinite(num) or num <= 0.0:
            raise ValueError(f"rslora_numerator must be positive finite, got {rslora_numerator}")
        if (not allow_legacy_scaling) and math.isclose(num, 16.0, rel_tol=0.0, abs_tol=1e-9):
            raise ValueError(
                "rslora_numerator=16.0 causes a silent 4x LR jump at r=16 (Ruling H6); "
                "use locked rslora_numerator=4.0 or pass allow_legacy_scaling=True explicitly"
            )
        if alpha is not None and not math.isclose(float(alpha), num, rel_tol=0.0, abs_tol=1e-9):
            raise ValueError(
                f"Ambiguous scaling: use_rslora=True with rslora_numerator={num} and alpha={alpha}; "
                "omit alpha or set use_rslora=False (Ruling H6)"
            )
        return num / math.sqrt(float(r_int))

    if alpha is None:
        raise ValueError("alpha must be specified when use_rslora=False")
    a_val = float(alpha)
    if not math.isfinite(a_val) or a_val <= 0.0:
        raise ValueError(f"alpha must be positive finite, got {alpha}")
    return a_val / float(r_int)


QGateMode = Literal[
    "p0_act_compact",
    "c_qgate_unmasked",
    "legacy_masked",
    "no_gate_pure_attn",
]

VALID_Q_GATE_MODES: tuple[str, ...] = (
    "p0_act_compact",
    "c_qgate_unmasked",
    "legacy_masked",
    "no_gate_pure_attn",
)


def resolve_q_gate_mode(
    q_gate_mode: str | None = None,
    *,
    compact_q_only: bool | None = None,
    isolate_q_gate: bool | None = None,
    p0_act_active_q_only: bool | None = None,
    has_interleaved_q_gate: bool = True,
) -> QGateMode:
    """Resolve canonical 4-way Ruling H6 `QGateMode` (Section 3.1 Contract #2).

    Reconciles legacy boolean conventions across Stage 22 packages while supporting
    explicit 4-way mode strings:
      - `"p0_act_compact"`: compact active-only `lora_B_q[4096, r]` (physically isolates output gate;
        accepts both `l4_engine`'s `(compact_q_only=True, isolate_q_gate=False)` and
        `host_1a_v2`/`runner_1c_v2`'s `(p0_act_active_q_only/compact_q_only=True, isolate_q_gate=True)`).
      - `"c_qgate_unmasked"`: full `lora_B_q[8192, r]` with unmasked output gate (`(False, False)`).
      - `"legacy_masked"`: full `lora_B_q[8192, r]` with interleaved `output_channel_mask` (`(False, True)`).
      - `"no_gate_pure_attn"`: pure-attention hosts without interleaved output gate (e.g. `Qwen2.5-3B`).
    """
    if (
        compact_q_only is not None
        and p0_act_active_q_only is not None
        and bool(compact_q_only) != bool(p0_act_active_q_only)
    ):
        raise ValueError(
            f"Conflicting compact_q_only={compact_q_only} and p0_act_active_q_only={p0_act_active_q_only}"
        )

    if q_gate_mode is not None:
        mode_norm = str(q_gate_mode).strip()
        if mode_norm not in VALID_Q_GATE_MODES:
            raise ValueError(
                f"Unsupported q_gate_mode={q_gate_mode!r}; expected one of {VALID_Q_GATE_MODES}"
            )
        if not has_interleaved_q_gate and mode_norm != "no_gate_pure_attn":
            raise ValueError(
                f"q_gate_mode={mode_norm!r} requires an interleaved output gate "
                "(when has_interleaved_q_gate=False, only 'no_gate_pure_attn' is valid)"
            )
        c_flag = compact_q_only if compact_q_only is not None else p0_act_active_q_only
        if c_flag is not None:
            if mode_norm == "p0_act_compact" and not bool(c_flag):
                raise ValueError("q_gate_mode='p0_act_compact' conflicts with compact_q_only=False")
            if mode_norm != "p0_act_compact" and bool(c_flag):
                raise ValueError(f"q_gate_mode={mode_norm!r} conflicts with compact_q_only=True")
        if isolate_q_gate is not None:
            if mode_norm == "c_qgate_unmasked" and bool(isolate_q_gate):
                raise ValueError("q_gate_mode='c_qgate_unmasked' conflicts with isolate_q_gate=True")
            if mode_norm == "legacy_masked" and not bool(isolate_q_gate):
                raise ValueError("q_gate_mode='legacy_masked' conflicts with isolate_q_gate=False")
            if mode_norm == "no_gate_pure_attn" and bool(isolate_q_gate):
                raise ValueError("q_gate_mode='no_gate_pure_attn' conflicts with isolate_q_gate=True")
        return mode_norm  # type: ignore[return-value]

    if not has_interleaved_q_gate:
        if bool(compact_q_only) or bool(p0_act_active_q_only) or bool(isolate_q_gate):
            raise ValueError(
                "has_interleaved_q_gate=False (pure-attention host) forbids "
                "compact_q_only=True, p0_act_active_q_only=True, or isolate_q_gate=True"
            )
        return "no_gate_pure_attn"

    if p0_act_active_q_only is not None:
        p0 = bool(p0_act_active_q_only)
        iso = True if (isolate_q_gate is None and p0) else bool(isolate_q_gate or False)
        if p0 and not iso:
            raise ValueError(
                "p0_act_active_q_only=True requires isolate_q_gate=True under host_1a_v2 semantics "
                "(or pass q_gate_mode='p0_act_compact' directly)"
            )
        if p0:
            return "p0_act_compact"
        return "legacy_masked" if iso else "c_qgate_unmasked"

    comp = bool(compact_q_only or False)
    iso = bool(isolate_q_gate or False)
    if comp:
        return "p0_act_compact"
    return "legacy_masked" if iso else "c_qgate_unmasked"


def q_gate_mode_to_flags(mode: QGateMode) -> dict[str, Any]:
    """Translate canonical `QGateMode` to legacy L4-engine & host-1a-v2 boolean flags."""
    m = resolve_q_gate_mode(mode, has_interleaved_q_gate=(mode != "no_gate_pure_attn"))
    return {
        "q_gate_mode": m,
        "l4_compact_q_only": (m == "p0_act_compact"),
        "l4_isolate_q_gate": (m == "legacy_masked"),
        "host_p0_act_active_q_only": (m == "p0_act_compact"),
        "host_isolate_q_gate": (m in ("p0_act_compact", "legacy_masked")),
        "physically_isolates_q_gate": (m in ("p0_act_compact", "legacy_masked")),
        "has_interleaved_q_gate": (m != "no_gate_pure_attn"),
    }


def validate_qproj_flags(
    *,
    compact_q_only: bool,
    isolate_q_gate: bool,
    q_gate_mode: QGateMode | None = None,
) -> QGateMode:
    """Backward-compatible Ruling H6 validator returning canonical `QGateMode`.

    When `q_gate_mode` is omitted, preserves the strict mutual-exclusion check
    between `compact_q_only` and `isolate_q_gate` expected by existing callers.
    """
    if q_gate_mode is not None:
        return resolve_q_gate_mode(
            q_gate_mode,
            compact_q_only=compact_q_only,
            isolate_q_gate=isolate_q_gate,
            has_interleaved_q_gate=(q_gate_mode != "no_gate_pure_attn"),
        )
    if bool(compact_q_only) and bool(isolate_q_gate):
        raise ValueError(
            "compact_q_only and isolate_q_gate are mutually exclusive (Ruling H6): "
            "use compact_q_only=True, isolate_q_gate=False for P0_act; "
            "compact_q_only=False, isolate_q_gate=False for C-QGate; "
            "compact_q_only=False, isolate_q_gate=True for legacy masked LoRA"
        )
    return resolve_q_gate_mode(compact_q_only=compact_q_only, isolate_q_gate=isolate_q_gate)


class RSLaRAS20LoRALinear(S20PrefixLatchedLoRALinear):
    """Drop-in subclass of `S20PrefixLatchedLoRALinear` enforcing `rsLoRA scaling = 4.0 / sqrt(r)`."""

    def __init__(
        self,
        base_layer: nn.Linear,
        *,
        rank: int = S20_LORA_RANK,
        use_rslora: bool = True,
        rslora_numerator: float = S22_L4_RSLORA_NUMERATOR,
        alpha: float | None = None,
        dropout: float = S20_LORA_DROPOUT,
        layer_idx: int = -1,
        proj_name: str = "",
        order_index: int = -1,
        output_channel_mask: torch.Tensor | None = None,
        seed: int = 22100,
        allow_legacy_scaling: bool = False,
    ) -> None:
        eff_scaling = compute_rslora_scaling(
            rank,
            use_rslora=use_rslora,
            rslora_numerator=rslora_numerator,
            alpha=alpha,
            allow_legacy_scaling=allow_legacy_scaling,
        )
        eff_alpha = float(rslora_numerator) if use_rslora else float(alpha)  # type: ignore[arg-type]
        super().__init__(
            base_layer,
            rank=rank,
            alpha=eff_alpha,
            dropout=dropout,
            layer_idx=layer_idx,
            proj_name=proj_name,
            order_index=order_index,
            output_channel_mask=output_channel_mask,
            seed=seed,
        )
        self.use_rslora = bool(use_rslora)
        self.rslora_numerator = float(rslora_numerator) if use_rslora else None
        self.scaling = float(eff_scaling)
        self.compact_q_only = False
        self.isolate_q_gate = bool(output_channel_mask is not None)


class ActiveOnlyQProjLoRA(S20PrefixLatchedLoRALinear):
    """Active-only `q_proj` LoRA (`P0_act`) allocating `lora_B[out_features // 2, r]`.

    For Qwen3.5-4B (`8` full-attention layers, `q_proj: 2560 -> 8192 = 16 heads * 2 * 256`, `r=16`):
    - Allocates `lora_B` of shape `[4096, r]` instead of `[8192, r]`.
    - Halves `q_proj` B-GEMM FLOPs and saves `524,288` dead params
      (`2.00 MiB` FP32 weights + `4.00 MiB` FP32 AdamW `m/v` = **`6.00 MiB`**;
      `8.00 MiB` including FP32 grads).
    - Keeps the output gate half bit-exact with `base_out` (zero LoRA delta added).
    - Enforces Ruling H6 mutual exclusion: `compact_q_only` vs `isolate_q_gate`.
    - Locks `rsLoRA scaling = 4.0 / sqrt(r)` by default.
    """

    def __init__(
        self,
        base_layer: nn.Linear,
        *,
        rank: int = S20_LORA_RANK,
        head_dim: int = 256,
        compact_q_only: bool = True,
        isolate_q_gate: bool = False,
        q_gate_mode: QGateMode | None = None,
        use_rslora: bool = True,
        rslora_numerator: float = S22_L4_RSLORA_NUMERATOR,
        alpha: float | None = None,
        dropout: float = S20_LORA_DROPOUT,
        layer_idx: int = -1,
        proj_name: str = "q_proj",
        order_index: int = -1,
        seed: int = 22100,
        allow_legacy_scaling: bool = False,
    ) -> None:
        # Bypass S20PrefixLatchedLoRALinear.__init__ so dead [8192, r] is NEVER allocated
        nn.Module.__init__(self)
        if q_gate_mode is not None:
            resolved_mode = resolve_q_gate_mode(
                q_gate_mode,
                has_interleaved_q_gate=(q_gate_mode != "no_gate_pure_attn"),
            )
            compact_q_only = resolved_mode == "p0_act_compact"
            isolate_q_gate = resolved_mode == "legacy_masked"
        else:
            resolved_mode = validate_qproj_flags(
                compact_q_only=compact_q_only,
                isolate_q_gate=isolate_q_gate,
            )
        self.q_gate_mode: QGateMode = resolved_mode

        if not isinstance(base_layer, nn.Linear):
            raise TypeError(f"Expected nn.Linear, got {type(base_layer).__name__}")
        if float(dropout) != 0.0:
            raise ValueError(f"Stage 22 contract locks dropout=0.0, got {dropout}")

        eff_scaling = compute_rslora_scaling(
            rank,
            use_rslora=use_rslora,
            rslora_numerator=rslora_numerator,
            alpha=alpha,
            allow_legacy_scaling=allow_legacy_scaling,
        )

        self.base_layer = base_layer
        for p in self.base_layer.parameters():
            p.requires_grad_(False)

        self.in_features = int(base_layer.in_features)
        self.out_features = int(base_layer.out_features)
        self.head_dim = int(head_dim)
        self.rank = int(rank)
        self.use_rslora = bool(use_rslora)
        self.rslora_numerator = float(rslora_numerator) if use_rslora else None
        self.alpha = float(rslora_numerator) if use_rslora else float(alpha)  # type: ignore[arg-type]
        self.scaling = float(eff_scaling)
        self.layer_idx = int(layer_idx)
        self.proj_name = str(proj_name)
        self.order_index = int(order_index)
        self.compact_q_only = bool(compact_q_only)
        self.isolate_q_gate = bool(isolate_q_gate)

        stride = 2 * self.head_dim
        if self.compact_q_only or self.isolate_q_gate:
            if stride <= 0 or (self.out_features % stride) != 0:
                raise ValueError(
                    f"out_features={self.out_features} not divisible by 2*head_dim={stride}"
                )
            self.num_heads = self.out_features // stride
            self.active_out_features = self.num_heads * self.head_dim
        else:
            self.num_heads = self.out_features // self.head_dim if (self.head_dim > 0 and self.out_features % self.head_dim == 0) else 0
            self.active_out_features = self.out_features

        dev = base_layer.weight.device
        gen = torch.Generator(device="cpu").manual_seed(int(seed))
        bound = 1.0 / math.sqrt(float(self.in_features))
        a_init = torch.empty((self.rank, self.in_features), dtype=torch.float32)
        a_init.uniform_(-bound, bound, generator=gen)

        b_rows = self.active_out_features if self.compact_q_only else self.out_features
        b_init = torch.zeros((b_rows, self.rank), dtype=torch.float32)

        self.lora_A = nn.Parameter(a_init.to(device=dev))
        self.lora_B = nn.Parameter(b_init.to(device=dev))

        if self.compact_q_only:
            self.register_buffer("output_channel_mask", None)
            self.q_gate_isolated = True
        elif self.isolate_q_gate:
            mask = build_interleaved_q_only_mask(self.out_features, self.head_dim)
            self.register_buffer("output_channel_mask", mask.to(device=dev, dtype=torch.float32))
            self.q_gate_isolated = True
        else:
            self.register_buffer("output_channel_mask", None)
            self.q_gate_isolated = False

    @property
    def saved_param_count(self) -> int:
        if not self.compact_q_only:
            return 0
        return (self.out_features - self.active_out_features) * self.rank

    @property
    def saved_weight_mib(self) -> float:
        return (self.saved_param_count * 4.0) / (1024.0 * 1024.0)

    @property
    def saved_weight_plus_adam_mib(self) -> float:
        # FP32 param + AdamW first/second moments (m, v) = 3x weight bytes
        return (self.saved_param_count * 12.0) / (1024.0 * 1024.0)

    @property
    def saved_with_grad_mib(self) -> float:
        # FP32 param + grad + AdamW m/v = 4x weight bytes
        return (self.saved_param_count * 16.0) / (1024.0 * 1024.0)

    @torch.no_grad()
    def export_dense_lora_B(self) -> torch.Tensor:
        """Materialize equivalent dense `[out_features, rank]` tensor (zero on gate rows)."""
        if not self.compact_q_only:
            if self.output_channel_mask is not None:
                return self.lora_B.detach() * self.output_channel_mask.unsqueeze(-1)
            return self.lora_B.detach().clone()
        dense = torch.zeros(
            (self.num_heads, 2, self.head_dim, self.rank),
            dtype=self.lora_B.dtype,
            device=self.lora_B.device,
        )
        dense[:, 0, :, :] = self.lora_B.detach().view(self.num_heads, self.head_dim, self.rank)
        return dense.reshape(self.out_features, self.rank).contiguous()

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        base_out = self.base_layer(x)
        state = get_active_gate_state()
        # Strict clean-session bypass: NEVER compute base + 0
        if state is None or state.mode == "frozen" or state.clean_bypass:
            return base_out

        x_fp32 = x.to(dtype=torch.float32)
        h = F.linear(x_fp32, self.lora_A)
        delta_fp32 = F.linear(h, self.lora_B) * self.scaling

        if self.compact_q_only:
            delta_q = delta_fp32.to(dtype=base_out.dtype)
            lead_shape = base_out.shape[:-1]
            base_view = base_out.view(*lead_shape, self.num_heads, 2, self.head_dim)
            delta_q_view = delta_q.view(*lead_shape, self.num_heads, self.head_dim)
            # Out-of-place stack on dim=-2 preserves interleaved [head, 2, head_dim] layout
            # and leaves output-gate half bit-exact with base_out
            updated = torch.stack([base_view[..., 0, :] + delta_q_view, base_view[..., 1, :]], dim=-2)
            updated = updated.reshape(base_out.shape)
        else:
            if self.output_channel_mask is not None:
                delta_fp32 = delta_fp32 * self.output_channel_mask
            updated = base_out + delta_fp32.to(dtype=base_out.dtype)

        if state.mode == "ungated":
            return updated
        g_bool = state.resolve_bool_mask(x)
        if g_bool is None:
            return updated
        return torch.where(g_bool, updated, base_out)


ActiveOnlyQProjLoRALinear = ActiveOnlyQProjLoRA


def inject_l4_lora(
    model: nn.Module,
    *,
    init_seed: int,
    rank: int = S20_LORA_RANK,
    compact_q_only: bool = True,
    isolate_q_gate: bool = False,
    q_gate_mode: QGateMode | None = None,
    use_rslora: bool = True,
    rslora_numerator: float = S22_L4_RSLORA_NUMERATOR,
    alpha: float | None = None,
    allowed_layer_indices: Sequence[int] | None = None,
    allow_legacy_scaling: bool = False,
) -> dict[str, Any]:
    """Inject L4 LoRA (`ActiveOnlyQProjLoRA` on `q_proj`, `RSLaRAS20LoRALinear` on `k/v/o`)."""
    if q_gate_mode is not None:
        resolved_mode = resolve_q_gate_mode(
            q_gate_mode,
            has_interleaved_q_gate=(q_gate_mode != "no_gate_pure_attn"),
        )
        compact_q_only = resolved_mode == "p0_act_compact"
        isolate_q_gate = resolved_mode == "legacy_masked"
    else:
        resolved_mode = validate_qproj_flags(
            compact_q_only=compact_q_only,
            isolate_q_gate=isolate_q_gate,
        )
    eff_scaling = compute_rslora_scaling(
        rank,
        use_rslora=use_rslora,
        rslora_numerator=rslora_numerator,
        alpha=alpha,
        allow_legacy_scaling=allow_legacy_scaling,
    )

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

    records: list[dict[str, Any]] = []
    mod_counter = 0
    total_saved_params = 0
    total_saved_weight_plus_adam_mib = 0.0
    total_saved_with_grad_mib = 0.0
    q_mode = "compact_q_only" if compact_q_only else ("isolate_q_gate" if isolate_q_gate else "unmasked_q_gate")

    for layer_idx in layer_whitelist:
        layer = layers[layer_idx]
        attn_block = getattr(layer, "self_attn", None)
        attn_prefix = f"{prefix}.{layer_idx}.self_attn"
        if attn_block is None:
            attn_block = layer
            attn_prefix = f"{prefix}.{layer_idx}"
        block_head_dim = int(getattr(attn_block, "head_dim", cfg_head_dim or 256))

        for child_name in S20_LORA_TARGETS_ORDERED:
            child_mod = getattr(attn_block, child_name, None)
            if child_mod is None or not isinstance(child_mod, nn.Linear):
                continue
            if isinstance(child_mod, S20PrefixLatchedLoRALinear):
                continue

            if child_name == "q_proj":
                o_proj = getattr(attn_block, "o_proj", None)
                o_in = getattr(o_proj, "in_features", None) if o_proj is not None else None
                has_interleaved_gate = o_in is not None and child_mod.out_features == 2 * int(o_in)
                if has_interleaved_gate:
                    wrapped: S20PrefixLatchedLoRALinear = ActiveOnlyQProjLoRA(
                        child_mod,
                        rank=rank,
                        head_dim=block_head_dim,
                        compact_q_only=compact_q_only,
                        isolate_q_gate=isolate_q_gate,
                        use_rslora=use_rslora,
                        rslora_numerator=rslora_numerator,
                        alpha=alpha,
                        dropout=0.0,
                        layer_idx=layer_idx,
                        proj_name=child_name,
                        order_index=mod_counter,
                        seed=int(init_seed) + mod_counter,
                        allow_legacy_scaling=allow_legacy_scaling,
                    )
                    if isinstance(wrapped, ActiveOnlyQProjLoRA):
                        total_saved_params += wrapped.saved_param_count
                        total_saved_weight_plus_adam_mib += wrapped.saved_weight_plus_adam_mib
                        total_saved_with_grad_mib += wrapped.saved_with_grad_mib
                else:
                    wrapped = RSLaRAS20LoRALinear(
                        child_mod,
                        rank=rank,
                        use_rslora=use_rslora,
                        rslora_numerator=rslora_numerator,
                        alpha=alpha,
                        dropout=0.0,
                        layer_idx=layer_idx,
                        proj_name=child_name,
                        order_index=mod_counter,
                        output_channel_mask=None,
                        seed=int(init_seed) + mod_counter,
                        allow_legacy_scaling=allow_legacy_scaling,
                    )
            else:
                wrapped = RSLaRAS20LoRALinear(
                    child_mod,
                    rank=rank,
                    use_rslora=use_rslora,
                    rslora_numerator=rslora_numerator,
                    alpha=alpha,
                    dropout=0.0,
                    layer_idx=layer_idx,
                    proj_name=child_name,
                    order_index=mod_counter,
                    output_channel_mask=None,
                    seed=int(init_seed) + mod_counter,
                    allow_legacy_scaling=allow_legacy_scaling,
                )

            setattr(attn_block, child_name, wrapped)
            records.append(
                {
                    "order_index": mod_counter,
                    "name": f"{attn_prefix}.{child_name}",
                    "layer_idx": layer_idx,
                    "proj": child_name,
                    "lora_A_shape": list(wrapped.lora_A.shape),
                    "lora_B_shape": list(wrapped.lora_B.shape),
                    "scaling": float(wrapped.scaling),
                    "q_gate_isolated": bool(wrapped.q_gate_isolated),
                    "lora_params": int(wrapped.lora_A.numel() + wrapped.lora_B.numel()),
                }
            )
            mod_counter += 1

    trainable_params = sum(int(p.numel()) for p in model.parameters() if p.requires_grad)
    any_q_with_gate = any(r["proj"] == "q_proj" and r["q_gate_isolated"] for r in records)
    eff_q_gate_mode: QGateMode = (
        resolved_mode
        if (resolved_mode != "no_gate_pure_attn" and (any_q_with_gate or resolved_mode == "c_qgate_unmasked"))
        else ("no_gate_pure_attn" if not any_q_with_gate and resolved_mode == "no_gate_pure_attn" else resolved_mode)
    )
    return {
        "q_proj_mode": q_mode,
        "q_gate_mode": eff_q_gate_mode,
        "compact_q_only": bool(compact_q_only),
        "isolate_q_gate": bool(isolate_q_gate),
        "use_rslora": bool(use_rslora),
        "scaling": float(eff_scaling),
        "num_wrapped_modules": len(records),
        "total_trainable_params": int(trainable_params),
        "saved_dead_params": int(total_saved_params),
        "saved_weight_plus_adam_mib": float(total_saved_weight_plus_adam_mib),
        "saved_with_grad_mib": float(total_saved_with_grad_mib),
        "wrapped_modules": records,
    }


# ---------------------------------------------------------------------------
# 3. FP32-Fused SwiGLU LoRA (Prevents BF16 +-3.91e-3 Half-ULP Annihilation)
# ---------------------------------------------------------------------------

def fp32_fused_swiglu_delta(
    g0: torch.Tensor,
    u0: torch.Tensor,
    dg: torch.Tensor,
    du: torch.Tensor,
    *,
    out_dtype: torch.dtype | None = None,
) -> torch.Tensor:
    """Exact residual SwiGLU delta computed strictly in FP32 before clean cast back:

    `F.silu(g0.float() + dg.float()) * (u0.float() + du.float()) - F.silu(g0.float()) * u0.float()`.
    """
    g0_f = g0.to(dtype=torch.float32)
    u0_f = u0.to(dtype=torch.float32)
    dg_f = dg.to(dtype=torch.float32)
    du_f = du.to(dtype=torch.float32)
    base_act = F.silu(g0_f) * u0_f
    pert_act = F.silu(g0_f + dg_f) * (u0_f + du_f)
    delta_f = pert_act - base_act
    if out_dtype is None:
        return delta_f.to(dtype=g0.dtype)
    return delta_f.to(dtype=out_dtype)


class FP32FusedSwiGLULoRA(nn.Module):
    """Prefix-latched SwiGLU LoRA fusing `(g0+dg, u0+du)` minus base product in strict FP32.

    Prevents BF16 `+-3.91e-3` half-ULP annihilation of small quadratic `dg * du` cross-terms
    when `|g0| ~ 1` (e.g., `M2-act` / `P2-act` 8L/6L MLP adapters). When `down_proj` is provided,
    applies `down_proj(base_act) + down_proj(delta_cast)` so the residual cross-term is never
    absorbed into `O(1)` `base_act` before projection; clean bypass skips LoRA completely.
    """

    def __init__(
        self,
        gate_proj: nn.Linear,
        up_proj: nn.Linear,
        *,
        down_proj: nn.Linear | None = None,
        rank: int = 8,
        use_rslora: bool = True,
        rslora_numerator: float = S22_L4_RSLORA_NUMERATOR,
        alpha: float | None = None,
        seed: int = 22300,
        allow_legacy_scaling: bool = False,
    ) -> None:
        super().__init__()
        if not isinstance(gate_proj, nn.Linear) or not isinstance(up_proj, nn.Linear):
            raise TypeError("gate_proj and up_proj must be nn.Linear modules")
        if gate_proj.in_features != up_proj.in_features or gate_proj.out_features != up_proj.out_features:
            raise ValueError(
                f"Mismatched gate/up shapes: gate=({gate_proj.in_features},{gate_proj.out_features}) "
                f"up=({up_proj.in_features},{up_proj.out_features})"
            )
        if down_proj is not None and not isinstance(down_proj, nn.Linear):
            raise TypeError("down_proj must be nn.Linear or None")
        if down_proj is not None and down_proj.in_features != gate_proj.out_features:
            raise ValueError(
                f"down_proj.in_features={down_proj.in_features} != gate_proj.out_features={gate_proj.out_features}"
            )

        self.gate_proj = gate_proj
        self.up_proj = up_proj
        self.down_proj = down_proj
        for mod in (self.gate_proj, self.up_proj):
            for p in mod.parameters():
                p.requires_grad_(False)
        if self.down_proj is not None:
            for p in self.down_proj.parameters():
                p.requires_grad_(False)

        self.in_features = int(gate_proj.in_features)
        self.intermediate_size = int(gate_proj.out_features)
        self.rank = int(rank)
        self.scaling = compute_rslora_scaling(
            rank,
            use_rslora=use_rslora,
            rslora_numerator=rslora_numerator,
            alpha=alpha,
            allow_legacy_scaling=allow_legacy_scaling,
        )

        dev = gate_proj.weight.device
        bound = 1.0 / math.sqrt(float(self.in_features))

        gen_g = torch.Generator(device="cpu").manual_seed(int(seed))
        ag = torch.empty((self.rank, self.in_features), dtype=torch.float32).uniform_(-bound, bound, generator=gen_g)
        bg = torch.zeros((self.intermediate_size, self.rank), dtype=torch.float32)

        gen_u = torch.Generator(device="cpu").manual_seed(int(seed) + 1)
        au = torch.empty((self.rank, self.in_features), dtype=torch.float32).uniform_(-bound, bound, generator=gen_u)
        bu = torch.zeros((self.intermediate_size, self.rank), dtype=torch.float32)

        self.lora_A_g = nn.Parameter(ag.to(device=dev))
        self.lora_B_g = nn.Parameter(bg.to(device=dev))
        self.lora_A_u = nn.Parameter(au.to(device=dev))
        self.lora_B_u = nn.Parameter(bu.to(device=dev))

    def compute_delta(
        self,
        x: torch.Tensor,
        *,
        g0: torch.Tensor | None = None,
        u0: torch.Tensor | None = None,
        out_dtype: torch.dtype | None = torch.float32,
    ) -> torch.Tensor:
        """Compute exact FP32-fused SwiGLU LoRA delta without summing onto `base_act`."""
        g_base = self.gate_proj(x) if g0 is None else g0
        u_base = self.up_proj(x) if u0 is None else u0
        x_fp32 = x.to(dtype=torch.float32)
        dg = F.linear(F.linear(x_fp32, self.lora_A_g), self.lora_B_g) * self.scaling
        du = F.linear(F.linear(x_fp32, self.lora_A_u), self.lora_B_u) * self.scaling
        return fp32_fused_swiglu_delta(g_base, u_base, dg, du, out_dtype=out_dtype)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        g0 = self.gate_proj(x)
        u0 = self.up_proj(x)
        base_act = F.silu(g0) * u0
        state = get_active_gate_state()

        if state is None or state.mode == "frozen" or state.clean_bypass:
            return self.down_proj(base_act) if self.down_proj is not None else base_act

        delta_cast = self.compute_delta(x, g0=g0, u0=u0, out_dtype=base_act.dtype)
        g_bool = None if state.mode == "ungated" else state.resolve_bool_mask(x)
        if g_bool is not None:
            delta_cast = torch.where(g_bool, delta_cast, torch.zeros_like(delta_cast))

        if self.down_proj is not None:
            # Separate projection keeps small BF16 cross-terms alive until post-reduction sum
            base_y = self.down_proj(base_act)
            delta_y = self.down_proj(delta_cast)
            if g_bool is not None:
                return torch.where(g_bool, base_y + delta_y, base_y)
            return base_y + delta_y

        if g_bool is not None:
            return torch.where(g_bool, base_act + delta_cast, base_act)
        return base_act + delta_cast


# ---------------------------------------------------------------------------
# 4. Keyed 128-bit SplitMix/AR-mul Digest (ZERO Plain XOR) & Frozen SHA-256
# ---------------------------------------------------------------------------

def _to_signed_i64(val: int) -> int:
    v = int(val) & 0xFFFFFFFFFFFFFFFF
    return v - 0x10000000000000000 if v >= 0x8000000000000000 else v


def _to_u64(val: int) -> int:
    return int(val) & 0xFFFFFFFFFFFFFFFF


# Distinct odd 64-bit mixing constants (SplitMix / golden-ratio / PCG families)
_SM_C1: int = _to_signed_i64(0xBF58476D1CE4E5B9)
_SM_C2: int = _to_signed_i64(0x94D049BB133111EB)
_SM_C3: int = _to_signed_i64(0xD1B54A32D192ED03)
_SM_C4: int = _to_signed_i64(0x9FB21C651E98DF25)
_SM_GAMMA0: int = _to_signed_i64(0x9E3779B97F4A7C15)
_SM_GAMMA1: int = _to_signed_i64(0x6A09E667F3BCC909)
_SM_ADD0: int = _to_signed_i64(0xBB67AE8584CAA73B)
_SM_ADD1: int = _to_signed_i64(0x3C6EF372FE94F82B)
_MASK_LSR_30: int = _to_signed_i64((1 << 34) - 1)
_MASK_LSR_27: int = _to_signed_i64((1 << 37) - 1)
_MASK_LSR_31: int = _to_signed_i64((1 << 33) - 1)
_MASK_LSR_29: int = _to_signed_i64((1 << 35) - 1)

_DIGEST_CHUNK_WORDS: int = 1_048_576  # 8 MiB scratch workspace ceiling


def _mix_ar_mul_scalar(z: int, a: int, c1: int, c2: int) -> int:
    """Nonlinear 64-bit add-shift-multiply mixer with ZERO XOR operations."""
    m = 0xFFFFFFFFFFFFFFFF
    x = (z + a) & m
    x = ((x + (x >> 30)) * c1) & m
    x = ((x + (x >> 27)) * c2) & m
    x = (x + (x >> 31)) & m
    return x


def _mix_ar_mul_tensor(z: torch.Tensor, add_const: int, c1: int, c2: int) -> torch.Tensor:
    """Vectorized PyTorch `int64` mod-2^64 nonlinear SplitMix/AR-mul (ZERO XOR operations)."""
    x = z + add_const
    x = (x + ((x >> 30) & _MASK_LSR_30)) * c1
    x = (x + ((x >> 27) & _MASK_LSR_27)) * c2
    x = x + ((x >> 31) & _MASK_LSR_31)
    return x


def _cross_mix_lanes_u64(h0: int, h1: int, k0: int, k1: int) -> tuple[int, int]:
    """Cross-couple both 64-bit lanes nonlinearly with zero XOR."""
    c1 = 0xBF58476D1CE4E5B9
    c2 = 0x94D049BB133111EB
    c3 = 0xD1B54A32D192ED03
    c4 = 0x9FB21C651E98DF25
    a0 = _mix_ar_mul_scalar(h0 + h1 + k0, 0xBB67AE8584CAA73B, c1, c2)
    a1 = _mix_ar_mul_scalar(h1 + ((a0 >> 17) | ((a0 << 47) & 0xFFFFFFFFFFFFFFFF)) + k1, 0x3C6EF372FE94F82B, c3, c4)
    b0 = _mix_ar_mul_scalar(a0 + a1, 0x9E3779B97F4A7C15, c3, c4)
    b1 = _mix_ar_mul_scalar(a1 + b0, 0x6A09E667F3BCC909, c1, c2)
    return b0, b1


@torch.no_grad()
def keyed_splitmix_digest_128_tensor(
    tensor: torch.Tensor,
    key0: int,
    key1: int,
    *,
    chunk_words: int = _DIGEST_CHUNK_WORDS,
) -> torch.Tensor:
    """Compute keyed 128-bit SplitMix/AR-mul digest staying ON-DEVICE (`int64[2]`, 0 PCIe bytes).

    Properties:
    - ZERO plain XOR reduction and ZERO XOR operator anywhere in the hash.
    - Order-sensitive (position-tagged nonlinear mapping before folding).
    - Duplicate-sensitive (modifying equal pairs never cancels).
    - Header-sensitive (folds `ndim`, exact `shape`, `dtype`, and `byte_len`).
    - Exact IEEE-754 bit sensitivity (`-0.0` != `+0.0`).
    """
    if not torch.is_tensor(tensor):
        raise TypeError(f"Expected torch.Tensor, got {type(tensor).__name__}")
    if int(chunk_words) <= 0:
        raise ValueError(f"chunk_words must be positive, got {chunk_words}")

    k0_u = _to_u64(key0)
    k1_u = _to_u64(key1)
    k0_i = _to_signed_i64(k0_u)
    k1_i = _to_signed_i64(k1_u)
    c1_u = 0xBF58476D1CE4E5B9
    c2_u = 0x94D049BB133111EB
    c3_u = 0xD1B54A32D192ED03
    c4_u = 0x9FB21C651E98DF25

    raw_bytes = tensor.detach().contiguous().reshape(-1).view(torch.uint8)
    byte_len = int(raw_bytes.numel())

    # Fold shape, dtype, and exact byte length into initial 128-bit lane state
    header_bytes = f"ndim={tensor.ndim}|shape={tuple(tensor.shape)}|dtype={tensor.dtype}|nbytes={byte_len}".encode("ascii")
    h0 = _mix_ar_mul_scalar(k0_u + 0x9E3779B97F4A7C15, byte_len, c1_u, c2_u)
    h1 = _mix_ar_mul_scalar(k1_u + 0x6A09E667F3BCC909, len(header_bytes), c3_u, c4_u)
    for idx in range(0, len(header_bytes), 8):
        word = int.from_bytes(header_bytes[idx : idx + 8].ljust(8, b"\x00"), "little", signed=False)
        h0 = _mix_ar_mul_scalar(h0 + word + (idx + 1) * 0x9E3779B97F4A7C15, k0_u, c1_u, c2_u)
        h1 = _mix_ar_mul_scalar(h1 + word + (idx + 1) * 0x6A09E667F3BCC909, k1_u, c3_u, c4_u)

    h0_acc = torch.tensor(_to_signed_i64(h0), dtype=torch.int64, device=tensor.device)
    h1_acc = torch.tensor(_to_signed_i64(h1), dtype=torch.int64, device=tensor.device)

    n_full_words = byte_len // 8
    rem_bytes = byte_len % 8
    cw = int(chunk_words)

    if n_full_words > 0:
        words_u8 = raw_bytes[: n_full_words * 8]
        if (words_u8.data_ptr() % 8) != 0:
            words_u8 = words_u8.clone()
        words = words_u8.view(torch.int64)
        for start in range(0, n_full_words, cw):
            end = min(start + cw, n_full_words)
            chunk = words[start:end]
            pos = torch.arange(start + 1, end + 1, dtype=torch.int64, device=tensor.device)
            # Lane 0: position-tagged nonlinear SplitMix/AR-mul
            z0 = _mix_ar_mul_tensor(chunk + pos * _SM_GAMMA0 + k0_i, _SM_ADD0, _SM_C1, _SM_C2)
            # Lane 1: independent position-weighted quadratic/AR-mul lane
            w1 = pos * _SM_GAMMA1 + k1_i
            z1 = _mix_ar_mul_tensor(chunk + w1 + ((w1 >> 29) & _MASK_LSR_29), _SM_ADD1, _SM_C3, _SM_C4)
            s0 = z0.sum(dtype=torch.int64)
            s1 = (z1 * (pos * 2 + 1)).sum(dtype=torch.int64)
            # Fold chunk summaries with chunk index to keep order-sensitivity across chunk boundaries
            c_tag = _to_signed_i64((start + 1) * 0x9E3779B97F4A7C15 + (end - start))
            m0 = _mix_ar_mul_tensor(h0_acc + s0 + c_tag, _SM_ADD0, _SM_C1, _SM_C2)
            m1 = _mix_ar_mul_tensor(h1_acc + s1 + c_tag, _SM_ADD1, _SM_C3, _SM_C4)
            h0_acc = m0 + ((m1 >> 31) & _MASK_LSR_31)
            h1_acc = m1 + ((m0 >> 29) & _MASK_LSR_29)

    if rem_bytes > 0:
        tail_vals = raw_bytes[n_full_words * 8 :].to(dtype=torch.int64)
        shifts = torch.arange(rem_bytes, dtype=torch.int64, device=tensor.device) * 8
        tail_word = (tail_vals << shifts).sum(dtype=torch.int64)
        # Include exact rem_bytes marker so trailing 0x00 bytes always alter the digest
        tail_tag = _to_signed_i64((n_full_words + 1) * 0x6A09E667F3BCC909 + rem_bytes * 0x9FB21C651E98DF25)
        h0_acc = _mix_ar_mul_tensor(h0_acc + tail_word + tail_tag + k0_i, _SM_ADD0, _SM_C1, _SM_C2)
        h1_acc = _mix_ar_mul_tensor(h1_acc + tail_word * _SM_C3 + tail_tag + k1_i, _SM_ADD1, _SM_C3, _SM_C4)

    # Final on-device nonlinear cross-mix (two AR-mul rounds, ZERO XOR)
    f0 = _mix_ar_mul_tensor(h0_acc + h1_acc + k0_i, _SM_ADD0, _SM_C1, _SM_C2)
    f1 = _mix_ar_mul_tensor(h1_acc + ((f0 >> 27) & _MASK_LSR_27) + k1_i, _SM_ADD1, _SM_C3, _SM_C4)
    out0 = _mix_ar_mul_tensor(f0 + f1, _SM_GAMMA0, _SM_C3, _SM_C4)
    out1 = _mix_ar_mul_tensor(f1 + out0, _SM_GAMMA1, _SM_C1, _SM_C2)
    return torch.stack([out0, out1])


@torch.no_grad()
def keyed_splitmix_digest_128_pair(tensor: torch.Tensor, key0: int, key1: int) -> tuple[int, int]:
    """Return keyed 128-bit digest as `(lane0_uint64, lane1_uint64)`."""
    d = keyed_splitmix_digest_128_tensor(tensor, key0, key1).detach().cpu().tolist()
    return (_to_u64(d[0]), _to_u64(d[1]))


@torch.no_grad()
def keyed_splitmix_digest_128(tensor: torch.Tensor, key0: int, key1: int) -> str:
    """Return keyed 128-bit SplitMix/AR-mul digest as a 32-char lowercase hex string."""
    h0, h1 = keyed_splitmix_digest_128_pair(tensor, key0, key1)
    return f"{h0:016x}{h1:016x}"


@torch.no_grad()
def keyed_splitmix_cache_digest_128(
    cache: Any,
    key0: int,
    key1: int,
    *,
    token_cursor: int | None = None,
    gate_latched: bool | None = None,
) -> str:
    """Fast keyed 128-bit nonlinear digest across all hybrid cache tensors + metadata (ZERO plain XOR)."""
    tensors = extract_s20_cache_tensors(cache)
    meta = extract_s20_cache_metadata(cache)
    meta_bytes = f"cursor={token_cursor}|latched={gate_latched}|meta={repr(meta)}\n".encode("ascii")
    k0_u = _to_u64(key0)
    k1_u = _to_u64(key1)
    h0 = _mix_ar_mul_scalar(k0_u + len(tensors), 0x9E3779B97F4A7C15, 0xBF58476D1CE4E5B9, 0x94D049BB133111EB)
    h1 = _mix_ar_mul_scalar(k1_u + len(meta_bytes), 0x6A09E667F3BCC909, 0xD1B54A32D192ED03, 0x9FB21C651E98DF25)
    for idx in range(0, len(meta_bytes), 8):
        word = int.from_bytes(meta_bytes[idx : idx + 8].ljust(8, b"\x00"), "little", signed=False)
        h0, h1 = _cross_mix_lanes_u64(h0 + word + idx, h1 + (idx + 1), k0_u, k1_u)
    for idx, t in enumerate(tensors):
        t0, t1 = keyed_splitmix_digest_128_pair(t, h0 + idx + 1, h1 + idx * 3 + 7)
        h0, h1 = _cross_mix_lanes_u64(h0 + t0, h1 + t1, k0_u, k1_u)
    return f"{h0:016x}{h1:016x}"


@torch.no_grad()
def frozen_weights_sha256(model: nn.Module, *, include_frozen_buffers: bool = False) -> str:
    """Full CPU SHA-256 over every frozen (`requires_grad == False`) parameter for start+end audit."""
    h = hashlib.sha256()
    n_frozen = 0
    for name, p in sorted(
        ((n.replace(".base_layer.", "."), param) for n, param in model.named_parameters() if not param.requires_grad),
        key=lambda item: item[0],
    ):
        n_frozen += 1
        t = p.detach().cpu().contiguous()
        h.update(f"P:{name}:{tuple(t.shape)}:{t.dtype}:".encode("utf-8"))
        # Stream raw uint8 bytes without allocating unnecessary copies on large CPU buffers
        h.update(memoryview(t.reshape(-1).view(torch.uint8).numpy()))
    if include_frozen_buffers:
        for name, buf in sorted(model.named_buffers(), key=lambda item: item[0]):
            t = buf.detach().cpu().contiguous()
            h.update(f"B:{name}:{tuple(t.shape)}:{t.dtype}:".encode("utf-8"))
            h.update(memoryview(t.reshape(-1).view(torch.uint8).numpy()))
    h.update(f"|n_frozen={n_frozen}".encode("ascii"))
    return h.hexdigest()


# ---------------------------------------------------------------------------
# 5. Immutable S_sys Prefix KV Cache + repeat_interleave().contiguous() Fork
# ---------------------------------------------------------------------------

def qwen35_4b_hybrid_page_mib(seq_len: int) -> float:
    """Exact `Qwen/Qwen3.5-4B` hybrid page VRAM in MiB: `49.50 + L / 32.0` (`num_kv_heads=4`)."""
    l_val = int(seq_len)
    if l_val < 0:
        raise ValueError(f"seq_len must be >= 0, got {seq_len}")
    return float(S22_L4_GDN_PAGE_MIB) + float(l_val) / 32.0


def estimate_hybrid_page_memory_mib(
    *,
    num_gdn_layers: int = S22_L4_NUM_GDN_LAYERS,
    gdn_recurrent_mib_per_page: float = S22_L4_GDN_RECURRENT_MIB_PER_PAGE,
    gdn_conv_mib_per_page: float = S22_L4_GDN_CONV_MIB_PER_PAGE,
    mamba_ssm_dtype: str = "float32",
    num_full_attn_layers: int = 8,
    num_kv_heads: int = 4,
    head_dim: int = 256,
    seq_len: int = 187,
    kv_bytes_per_elem: int = 2,
) -> dict[str, Any]:
    """Explicitly account for hybrid GDN + Full-Attn VRAM per cached page.

    Qwen3.5-4B (`config.json` `mamba_ssm_dtype = "float32"`, `num_kv_heads = 4`,
    8 full-attention layers, `head_dim = 256`, BF16 KV = `32,768 B/tok = 1/32 MiB/tok`):
      `PageMiB(L) = 49.50 + L / 32.0`
    Yielding `55.34375 MiB @ L=187`, `57.3125 MiB @ L=250`, and `66.34375 MiB @ L=539`.
    """
    dtype_norm = str(mamba_ssm_dtype).lower()
    if dtype_norm == "float32":
        scale = 1.0
    elif dtype_norm in ("bfloat16", "float16"):
        scale = 0.5
    else:
        raise ValueError(f"Unsupported mamba_ssm_dtype: {mamba_ssm_dtype!r}")

    layer_scale = float(num_gdn_layers) / float(S22_L4_NUM_GDN_LAYERS)
    rec_mib = float(gdn_recurrent_mib_per_page) * layer_scale * scale
    conv_mib = float(gdn_conv_mib_per_page) * layer_scale
    gdn_mib = rec_mib + conv_mib
    kv_bytes_per_tok = int(num_full_attn_layers) * 2 * int(num_kv_heads) * int(head_dim) * int(kv_bytes_per_elem)
    kv_mib_per_tok = float(kv_bytes_per_tok) / (1024.0 * 1024.0)
    kv_mib = kv_mib_per_tok * float(int(seq_len))
    total_mib = gdn_mib + kv_mib
    is_qwen35_4b = bool(
        num_gdn_layers == S22_L4_NUM_GDN_LAYERS
        and dtype_norm == "float32"
        and int(num_full_attn_layers) == 8
        and int(num_kv_heads) == 4
        and int(head_dim) == 256
        and int(kv_bytes_per_elem) == 2
        and math.isclose(gdn_mib, S22_L4_GDN_PAGE_MIB, abs_tol=1e-6)
    )
    return {
        "mamba_ssm_dtype": dtype_norm,
        "seq_len": int(seq_len),
        "num_kv_heads": int(num_kv_heads),
        "gdn_recurrent_mib": float(rec_mib),
        "gdn_conv_mib": float(conv_mib),
        "gdn_total_mib": float(gdn_mib),
        "gdn_total_bytes": int(round(gdn_mib * 1024.0 * 1024.0)),
        "kv_mib_per_token": float(kv_mib_per_tok),
        "full_attn_kv_mib": float(kv_mib),
        "total_page_mib": float(total_mib),
        "formula": ("49.50 + L / 32.0" if is_qwen35_4b else f"{gdn_mib:.2f} + {kv_mib_per_tok:.6f} * L"),
        "matches_qwen35_4b_fp32_gdn": bool(
            num_gdn_layers == S22_L4_NUM_GDN_LAYERS
            and dtype_norm == "float32"
            and math.isclose(gdn_mib, S22_L4_GDN_PAGE_MIB, abs_tol=1e-6)
        ),
    }


def _assert_not_expanded_view(t: torch.Tensor, label: str) -> None:
    if t.ndim >= 1 and t.shape[0] > 1 and t.stride(0) == 0:
        raise ValueError(f"Forbidden .expand() zero-stride batch view detected on {label} shape={tuple(t.shape)}")


def _fork_tensor_strict(t: torch.Tensor, batch_size: int, label: str) -> torch.Tensor:
    _assert_not_expanded_view(t, label)
    q = int(batch_size)
    if q <= 0:
        raise ValueError(f"batch_size must be positive, got {batch_size}")
    if q == 1:
        # F5(a): explicitly .clone().contiguous() — never risk storage aliasing via repeat_interleave(1, 0)
        forked = t.detach().clone().contiguous()
    else:
        forked = t.detach().repeat_interleave(q, dim=0).contiguous()
    if not forked.is_contiguous():
        raise RuntimeError(f"Forked tensor is not contiguous: {label}")
    if forked.numel() > 0:
        if forked.data_ptr() == t.data_ptr():
            raise RuntimeError(f"Forked tensor aliases parent data_ptr: {label}")
        if forked.untyped_storage().data_ptr() == t.untyped_storage().data_ptr():
            raise RuntimeError(f"Forked tensor aliases parent storage: {label}")
    if forked.shape[0] != t.shape[0] * q:
        raise RuntimeError(f"Forked batch dimension mismatch on {label}")
    if forked.shape[0] > 1 and forked.stride(0) == 0:
        raise RuntimeError(f"Forked tensor unexpectedly has stride(0)==0 on {label}")
    return forked


def _actual_cache_bytes(cache: Any) -> int:
    total = 0
    for t in extract_s20_cache_tensors(cache):
        total += int(t.numel()) * int(t.element_size())
    return total


def _construct_empty_cache(src_cache: Any, cfg: Any | None) -> Any:
    """Construct an empty sibling cache instance cleanly even if `offloading` kwarg is absent (F5(b))."""
    cache_cls = type(src_cache)
    attempts: list[Callable[[], Any]] = []
    if cfg is not None:
        attempts.extend(
            [
                lambda: cache_cls(config=cfg, offloading=False),
                lambda: cache_cls(config=cfg),
                lambda: cache_cls(),
            ]
        )
    else:
        attempts.extend(
            [
                lambda: cache_cls(offloading=False),
                lambda: cache_cls(),
            ]
        )
    last_exc: Exception | None = None
    for ctor in attempts:
        try:
            return ctor()
        except TypeError as exc:
            last_exc = exc
            continue
    raise TypeError(
        f"Unable to instantiate empty {cache_cls.__name__} cache for fork: {last_exc}"
    ) from last_exc


def _check_gdn_has_previous_state(src: Any, slot_idx: int | None, layer_idx: int) -> None:
    if not hasattr(src, "has_previous_state"):
        return
    hps = src.has_previous_state
    if hps is None:
        return
    if isinstance(hps, bool):
        if not hps:
            raise ValueError(f"GDN layer {layer_idx} has_previous_state=False")
    elif isinstance(hps, dict):
        if slot_idx is not None and not bool(hps.get(slot_idx, False)):
            raise ValueError(f"GDN layer {layer_idx} slot {slot_idx} has_previous_state=False")
    elif isinstance(hps, (list, tuple)):
        if slot_idx is not None and slot_idx < len(hps) and not bool(hps[slot_idx]):
            raise ValueError(f"GDN layer {layer_idx} slot {slot_idx} has_previous_state=False")


def _resolve_gdn_conv_kernel_size(src: Any, slot_idx: int | None, forked_conv: torch.Tensor) -> int:
    ck = getattr(src, "conv_kernel_size", None)
    if isinstance(ck, dict) and slot_idx is not None and slot_idx in ck:
        return int(ck[slot_idx])
    if isinstance(ck, (list, tuple)) and slot_idx is not None and slot_idx < len(ck):
        return int(ck[slot_idx])
    if isinstance(ck, int) and not isinstance(ck, bool):
        return int(ck)
    return int(forked_conv.shape[-1]) if forked_conv.ndim >= 1 else 4


def fork_immutable_prefix_cache(
    src_cache: Any,
    *,
    batch_size: int = 1,
    text_config: Any | None = None,
    full_attn_layers: frozenset[int] | None = None,
) -> Any:
    """Deep-fork an immutable prefix cache (mock list, pure-attention or hybrid `DynamicCache`, or `ImmutablePrefixKVCache`).

    F5 invariants enforced:
      (a) `batch_size == 1` explicitly uses `.clone().contiguous()` (zero parent storage aliasing).
      (b) Handles absent `offloading` attribute/kwarg cleanly via `getattr` and constructor fallback.
      (c) Handles `dict`, `list`/`tuple`, and direct `torch.Tensor` `conv_states`/`recurrent_states`,
          as well as 0-GDN pure-attention models (`eff_full_attn == all layers`, e.g. `Qwen2.5-3B`).
      (d) Does NOT require `cumulative_length_linear` (absent in `transformers 5.24.1`), copying it
          only when present on both source and destination layers.
    """
    if isinstance(src_cache, ImmutablePrefixKVCache):
        return src_cache.fork(int(batch_size))

    q = int(batch_size)
    if q <= 0:
        raise ValueError(f"batch_size must be positive, got {batch_size}")

    if isinstance(src_cache, (list, tuple)):
        if not src_cache:
            raise ValueError("Cannot fork empty mock cache")
        out_list: list[tuple[torch.Tensor, torch.Tensor]] = []
        for idx, entry in enumerate(src_cache):
            if not (isinstance(entry, (list, tuple)) and len(entry) == 2 and all(torch.is_tensor(t) for t in entry)):
                raise ValueError(f"Unsupported mock cache layer[{idx}] layout")
            fk = _fork_tensor_strict(entry[0], q, f"mock[{idx}].k")
            fv = _fork_tensor_strict(entry[1], q, f"mock[{idx}].v")
            out_list.append((fk, fv))
        return out_list

    if not hasattr(src_cache, "layers"):
        raise TypeError(f"Unsupported cache type: {type(src_cache).__name__}")
    if bool(getattr(src_cache, "offloading", False)):
        raise ValueError("Offloaded DynamicCache is forbidden for immutable prefix cache forking")

    cfg = text_config if text_config is not None else getattr(src_cache, "config", None)
    n_layers = len(src_cache.layers)

    layer_types = getattr(cfg, "layer_types", None) if cfg is not None else None
    if layer_types is not None:
        eff_full_attn = {i for i, lt in enumerate(layer_types) if lt == "full_attention"}
    else:
        # F5(c): detect 0-GDN pure-attention caches (e.g. Qwen2.5-3B with no layer_types attr)
        gdn_layer_indices = {
            i
            for i, lyr in enumerate(src_cache.layers)
            if (hasattr(lyr, "conv_states") or hasattr(lyr, "recurrent_states"))
            and (getattr(lyr, "keys", None) is None and getattr(lyr, "values", None) is None)
        }
        if not gdn_layer_indices:
            eff_full_attn = set(range(n_layers))
        elif full_attn_layers is not None:
            eff_full_attn = set(full_attn_layers)
        else:
            eff_full_attn = set(range(n_layers)) - gdn_layer_indices

    has_gdn_layers = len(eff_full_attn) < n_layers
    if cfg is None and has_gdn_layers:
        raise ValueError("text_config is required to fork hybrid GDN DynamicCache")

    fork = _construct_empty_cache(src_cache, cfg)
    if has_gdn_layers and len(fork.layers) != n_layers:
        raise RuntimeError(f"Forked cache has {len(fork.layers)} layers, expected {n_layers}")

    for i, src in enumerate(src_cache.layers):
        if i in eff_full_attn:
            if getattr(src, "keys", None) is None or getattr(src, "values", None) is None:
                raise ValueError(f"Uninitialized full-attn layer {i}")
            fk = _fork_tensor_strict(src.keys, q, f"layer[{i}].keys")
            fv = _fork_tensor_strict(src.values, q, f"layer[{i}].values")
            fork.update(fk, fv, i)
            dst = fork.layers[i]
            if dst.keys.numel() > 0 and dst.keys.untyped_storage().data_ptr() == src.keys.untyped_storage().data_ptr():
                raise RuntimeError(f"Full-attn keys storage aliased at layer {i}")
            if dst.values.numel() > 0 and dst.values.untyped_storage().data_ptr() == src.values.untyped_storage().data_ptr():
                raise RuntimeError(f"Full-attn values storage aliased at layer {i}")
        else:
            for attr in ("conv_states", "recurrent_states"):
                if not hasattr(src, attr):
                    raise ValueError(f"GDN layer {i} missing required attribute {attr!r}")
            if bool(getattr(src, "record_past", False)):
                raise ValueError(f"GDN layer {i} invalid record_past=True")
            dst = fork.layers[i]
            src_conv = src.conv_states
            src_rec = src.recurrent_states

            if isinstance(src_conv, dict) and isinstance(src_rec, dict):
                keys = sorted(src_conv.keys())
                if not keys or set(src_rec.keys()) != set(keys):
                    raise ValueError(f"GDN layer {i} mismatched dict conv/recurrent state slots")
                for s_idx in keys:
                    _check_gdn_has_previous_state(src, s_idx, i)
                    fc = _fork_tensor_strict(src_conv[s_idx], q, f"layer[{i}].conv[{s_idx}]")
                    fr = _fork_tensor_strict(src_rec[s_idx], q, f"layer[{i}].recurrent[{s_idx}]")
                    ck_sz = _resolve_gdn_conv_kernel_size(src, s_idx, fc)
                    if hasattr(dst, "update_conv_state") and hasattr(dst, "update_recurrent_state"):
                        dst.update_conv_state(fc, state_idx=s_idx, conv_kernel_size=ck_sz)
                        dst.update_recurrent_state(fr, state_idx=s_idx)
                    else:
                        dst.conv_states[s_idx] = fc
                        dst.recurrent_states[s_idx] = fr
                        if isinstance(getattr(dst, "has_previous_state", None), dict):
                            dst.has_previous_state[s_idx] = True
                        if isinstance(getattr(dst, "conv_kernel_size", None), dict):
                            dst.conv_kernel_size[s_idx] = ck_sz
                    if dst.conv_states[s_idx].untyped_storage().data_ptr() == src_conv[s_idx].untyped_storage().data_ptr():
                        raise RuntimeError(f"GDN conv state storage aliased at layer {i} slot {s_idx}")
                    if dst.recurrent_states[s_idx].untyped_storage().data_ptr() == src_rec[s_idx].untyped_storage().data_ptr():
                        raise RuntimeError(f"GDN recurrent state storage aliased at layer {i} slot {s_idx}")
            elif isinstance(src_conv, (list, tuple)) and isinstance(src_rec, (list, tuple)):
                if not src_conv or len(src_conv) != len(src_rec):
                    raise ValueError(f"GDN layer {i} mismatched list conv/recurrent state slots")
                forked_convs: list[torch.Tensor | None] = []
                forked_recs: list[torch.Tensor | None] = []
                for s_idx, (c_t, r_t) in enumerate(zip(src_conv, src_rec)):
                    if c_t is None and r_t is None:
                        forked_convs.append(None)
                        forked_recs.append(None)
                        continue
                    if not (torch.is_tensor(c_t) and torch.is_tensor(r_t)):
                        raise ValueError(f"GDN layer {i} list slot {s_idx} must contain tensors")
                    _check_gdn_has_previous_state(src, s_idx, i)
                    fc = _fork_tensor_strict(c_t, q, f"layer[{i}].conv[{s_idx}]")
                    fr = _fork_tensor_strict(r_t, q, f"layer[{i}].recurrent[{s_idx}]")
                    forked_convs.append(fc)
                    forked_recs.append(fr)
                dst.conv_states = list(forked_convs)
                dst.recurrent_states = list(forked_recs)
                if hasattr(src, "has_previous_state"):
                    hps = src.has_previous_state
                    dst.has_previous_state = list(hps) if isinstance(hps, (list, tuple)) else hps
                if hasattr(src, "conv_kernel_size"):
                    cks = src.conv_kernel_size
                    dst.conv_kernel_size = list(cks) if isinstance(cks, (list, tuple)) else cks
                for s_idx, (c_src, r_src) in enumerate(zip(src_conv, src_rec)):
                    if torch.is_tensor(c_src) and torch.is_tensor(dst.conv_states[s_idx]):
                        if dst.conv_states[s_idx].untyped_storage().data_ptr() == c_src.untyped_storage().data_ptr():
                            raise RuntimeError(f"GDN conv state storage aliased at layer {i} slot {s_idx}")
                    if torch.is_tensor(r_src) and torch.is_tensor(dst.recurrent_states[s_idx]):
                        if dst.recurrent_states[s_idx].untyped_storage().data_ptr() == r_src.untyped_storage().data_ptr():
                            raise RuntimeError(f"GDN recurrent state storage aliased at layer {i} slot {s_idx}")
            elif torch.is_tensor(src_conv) and torch.is_tensor(src_rec):
                _check_gdn_has_previous_state(src, None, i)
                fc = _fork_tensor_strict(src_conv, q, f"layer[{i}].conv")
                fr = _fork_tensor_strict(src_rec, q, f"layer[{i}].recurrent")
                dst.conv_states = fc
                dst.recurrent_states = fr
                if hasattr(src, "has_previous_state"):
                    dst.has_previous_state = bool(src.has_previous_state)
                if hasattr(src, "conv_kernel_size"):
                    dst.conv_kernel_size = src.conv_kernel_size
                if dst.conv_states.untyped_storage().data_ptr() == src_conv.untyped_storage().data_ptr():
                    raise RuntimeError(f"GDN conv state storage aliased at layer {i}")
                if dst.recurrent_states.untyped_storage().data_ptr() == src_rec.untyped_storage().data_ptr():
                    raise RuntimeError(f"GDN recurrent state storage aliased at layer {i}")
            else:
                raise TypeError(
                    f"Unsupported GDN conv/recurrent state container types at layer {i}: "
                    f"{type(src_conv).__name__}, {type(src_rec).__name__}"
                )

            # F5(d): cumulative_length_linear is optional (absent in transformers 5.24.1)
            if hasattr(src, "cumulative_length_linear") and hasattr(dst, "cumulative_length_linear"):
                src_cl = src.cumulative_length_linear
                dst_cl = dst.cumulative_length_linear
                if torch.is_tensor(src_cl) and torch.is_tensor(dst_cl):
                    dst_cl.copy_(src_cl.detach().to(device=dst_cl.device, dtype=dst_cl.dtype))
                elif torch.is_tensor(src_cl):
                    dst.cumulative_length_linear = src_cl.detach().clone()
                else:
                    dst.cumulative_length_linear = src_cl

    if len(fork.layers) != n_layers:
        raise RuntimeError(f"Forked cache has {len(fork.layers)} layers, expected {n_layers}")

    if hasattr(src_cache, "get_seq_length") and hasattr(fork, "get_seq_length"):
        if int(fork.get_seq_length()) != int(src_cache.get_seq_length()):
            raise RuntimeError(
                f"Fork seq_length {fork.get_seq_length()} != parent {src_cache.get_seq_length()}"
            )
    return fork


def _clone_cache_for_fork(
    src_cache: Any,
    *,
    batch_size: int,
    text_config: Any | None = None,
    full_attn_layers: frozenset[int] | None = None,
) -> Any:
    """Backward-compatible internal alias for `fork_immutable_prefix_cache`."""
    return fork_immutable_prefix_cache(
        src_cache,
        batch_size=batch_size,
        text_config=text_config,
        full_attn_layers=full_attn_layers,
    )


class ImmutablePrefixKVCache:
    """Immutable `S_sys` prefix KV cache wrapper with GDN mutation guard & `49.50 MiB/page` accounting."""

    def __init__(
        self,
        cache: Any,
        *,
        prefix_seq_len: int,
        text_config: Any | None = None,
        full_attn_layers: frozenset[int] | None = None,
        mamba_ssm_dtype: str = "float32",
        digest_key0: int = 0x51A7F00DCAFE1234,
        digest_key1: int = 0xA9B3C7D5E1F20468,
        use_full_sha256: bool = True,
        gate_latched: bool = False,
        expected_gdn_page_mib: float = S22_L4_GDN_PAGE_MIB,
    ) -> None:
        self._text_config = text_config
        self._full_attn_layers = frozenset(full_attn_layers) if full_attn_layers is not None else None
        self.prefix_seq_len = int(prefix_seq_len)
        self.gate_latched = bool(gate_latched)
        self.mamba_ssm_dtype = str(mamba_ssm_dtype)
        self._digest_key0 = int(digest_key0)
        self._digest_key1 = int(digest_key1)
        self._use_full_sha256 = bool(use_full_sha256)

        # Own a strictly isolated, contiguous, batch=1-copied snapshot (rejects .expand() views!)
        self._cache = _clone_cache_for_fork(
            cache,
            batch_size=1,
            text_config=text_config,
            full_attn_layers=self._full_attn_layers,
        )
        self._meta_snapshot = extract_s20_cache_metadata(self._cache)
        self._parent_sha256 = hash_s20_cache_bytes(
            self._cache, token_cursor=self.prefix_seq_len, gate_latched=self.gate_latched
        )
        self._parent_digest_128 = keyed_splitmix_cache_digest_128(
            self._cache,
            self._digest_key0,
            self._digest_key1,
            token_cursor=self.prefix_seq_len,
            gate_latched=self.gate_latched,
        )
        self.actual_cache_bytes = _actual_cache_bytes(self._cache)
        self.actual_cache_mib = float(self.actual_cache_bytes) / (1024.0 * 1024.0)
        self.expected_gdn_page_mib = float(expected_gdn_page_mib)
        self.expected_gdn_page_bytes = int(round(self.expected_gdn_page_mib * 1024.0 * 1024.0))
        if math.isclose(self.expected_gdn_page_mib, S22_L4_GDN_PAGE_MIB, abs_tol=1e-6):
            self.expected_gdn_page_bytes = S22_L4_GDN_PAGE_BYTES

    @property
    def cache_sha256(self) -> str:
        return self._parent_sha256

    @property
    def cache_digest_128(self) -> str:
        return self._parent_digest_128

    @property
    def metadata_snapshot(self) -> dict[str, Any]:
        return dict(self._meta_snapshot)

    def memory_budget_report(self, *, num_lru_pages: int = 32, max_fork_batch: int = 4) -> dict[str, Any]:
        """Account explicitly for `49.50 + L / 32.0 MiB/page` FP32 GDN + KV state in L4 LRU & fork budgets."""
        est_4b = estimate_hybrid_page_memory_mib(
            mamba_ssm_dtype=self.mamba_ssm_dtype,
            seq_len=self.prefix_seq_len,
        )
        page_mib = max(self.actual_cache_mib, self.expected_gdn_page_mib)
        return {
            "mamba_ssm_dtype": self.mamba_ssm_dtype,
            "prefix_seq_len": int(self.prefix_seq_len),
            "actual_cache_mib": self.actual_cache_mib,
            "expected_gdn_page_mib": self.expected_gdn_page_mib,
            "expected_gdn_page_bytes": self.expected_gdn_page_bytes,
            "estimated_qwen35_4b_page_mib": float(est_4b["total_page_mib"]),
            "accounting_page_mib": page_mib,
            "lru_pages": int(num_lru_pages),
            "lru_total_mib": page_mib * float(num_lru_pages),
            "fork_batch": int(max_fork_batch),
            "fork_total_mib": page_mib * float(max_fork_batch),
            "total_cache_and_fork_gib": (page_mib * float(num_lru_pages + max_fork_batch)) / 1024.0,
        }

    def verify_intact(self, *, use_full_sha256: bool | None = None) -> bool:
        """Fail-closed integrity audit checking BOTH raw bytes and DynamicCache/GDN metadata."""
        full_sha = self._use_full_sha256 if use_full_sha256 is None else bool(use_full_sha256)
        cur_meta = extract_s20_cache_metadata(self._cache)
        if cur_meta != self._meta_snapshot:
            raise RuntimeError(
                f"ImmutablePrefixKVCache metadata mutated! before={self._meta_snapshot} after={cur_meta}"
            )
        if full_sha:
            cur_sha = hash_s20_cache_bytes(
                self._cache, token_cursor=self.prefix_seq_len, gate_latched=self.gate_latched
            )
            if cur_sha != self._parent_sha256:
                raise RuntimeError(
                    f"ImmutablePrefixKVCache mutated (SHA-256)! before={self._parent_sha256} after={cur_sha}"
                )
        else:
            cur_d = keyed_splitmix_cache_digest_128(
                self._cache,
                self._digest_key0,
                self._digest_key1,
                token_cursor=self.prefix_seq_len,
                gate_latched=self.gate_latched,
            )
            if cur_d != self._parent_digest_128:
                raise RuntimeError(
                    f"ImmutablePrefixKVCache mutated (128b digest)! before={self._parent_digest_128} after={cur_d}"
                )
        return True

    def fork(self, batch_size: int, *, verify_parent: bool = True) -> Any:
        """Fork `batch_size` isolated contiguous copies via `repeat_interleave(Q, dim=0).contiguous()`."""
        if verify_parent:
            self.verify_intact()
        return _clone_cache_for_fork(
            self._cache,
            batch_size=int(batch_size),
            text_config=self._text_config,
            full_attn_layers=self._full_attn_layers,
        )

    @contextlib.contextmanager
    def guarded_fork(self, batch_size: int, *, use_full_sha256: bool = True) -> Iterator[Any]:
        """Context-managed fork verifying parent immutability BOTH before and after caller execution."""
        self.verify_intact(use_full_sha256=use_full_sha256)
        child = _clone_cache_for_fork(
            self._cache,
            batch_size=int(batch_size),
            text_config=self._text_config,
            full_attn_layers=self._full_attn_layers,
        )
        try:
            yield child
        finally:
            self.verify_intact(use_full_sha256=use_full_sha256)


# ---------------------------------------------------------------------------
# 6. Right-Padded Micro-Batcher (Hard Ban on Left-Padding for Hybrid GDN)
# ---------------------------------------------------------------------------

@dataclass
class RightPaddedBatch:
    """Right-padded micro-batch (`B=4` for `1A`, `B=8..16` for `1C`) with pre-`lm_head` gather."""

    input_ids: torch.Tensor | None
    inputs_embeds: torch.Tensor | None
    attention_mask: torch.Tensor
    position_ids: torch.Tensor
    seq_lengths: torch.Tensor
    last_valid_indices: torch.Tensor
    signal_token_mask: torch.Tensor | None
    labels: torch.Tensor | None
    padding_side: str = "right"

    def gather_last_hidden(self, hidden_states: torch.Tensor) -> torch.Tensor:
        """Gather `[B, H]` final valid token hidden states BEFORE `lm_head`."""
        if hidden_states.ndim != 3:
            raise ValueError(f"Expected [B, L, H] hidden_states, got {tuple(hidden_states.shape)}")
        bsz = hidden_states.shape[0]
        row_idx = torch.arange(bsz, device=hidden_states.device)
        col_idx = self.last_valid_indices.to(device=hidden_states.device)
        return hidden_states[row_idx, col_idx, :]

    def assert_right_padded_invariant(self) -> bool:
        if self.padding_side != "right":
            raise AssertionError(f"Expected padding_side='right', got {self.padding_side!r}")
        for r in range(self.attention_mask.shape[0]):
            row = self.attention_mask[r]
            length = int(self.seq_lengths[r].item())
            if not bool((row[:length] == 1).all().item()):
                raise AssertionError(f"Row {r} has padding inside valid prefix [: {length}]")
            if length < row.shape[0] and not bool((row[length:] == 0).all().item()):
                raise AssertionError(f"Row {r} has non-zero mask past valid length {length}")
        return True


def build_right_padded_batch(
    sequences: Sequence[Sequence[int] | torch.Tensor],
    *,
    pad_token_id: int = 0,
    padding_side: str = "right",
    is_hybrid_gdn: bool = True,
    position_offset: int = 0,
    signal_token_masks: Sequence[Sequence[bool] | torch.Tensor] | None = None,
    labels_list: Sequence[Sequence[int] | torch.Tensor] | None = None,
    device: torch.device | str = "cpu",
    embed_dtype: torch.dtype | None = None,
) -> RightPaddedBatch:
    """Build a right-padded micro-batch (`B=4` `1A` / `B=8..16` `1C`).

    Explicitly raises `ValueError` if `padding_side == "left"` on a hybrid GDN model.
    """
    side = str(padding_side).lower()
    if side not in ("right", "left"):
        raise ValueError(f"Invalid padding_side={padding_side!r}; expected 'right' or 'left'")
    if side == "left" and is_hybrid_gdn:
        raise ValueError(
            "Left-padding is forbidden on hybrid GatedDeltaNet (GDN) models because recurrent "
            "conv/delta states corrupt under leading pad tokens; use padding_side='right'"
        )
    if side == "left":
        raise ValueError("build_right_padded_batch only supports padding_side='right'")
    if not sequences:
        raise ValueError("Cannot build batch from empty sequence list")

    dev = torch.device(device)
    bsz = len(sequences)
    first = sequences[0]
    is_embeds = torch.is_tensor(first) and first.ndim == 2

    lengths: list[int] = []
    for idx, seq in enumerate(sequences):
        if is_embeds:
            if not (torch.is_tensor(seq) and seq.ndim == 2):
                raise ValueError(f"Mixed sequence types at index {idx}: expected 2D embedding tensor")
            lengths.append(int(seq.shape[0]))
        else:
            lengths.append(len(seq))
    if any(n <= 0 for n in lengths):
        raise ValueError(f"All sequences must have length >= 1, got lengths={lengths}")

    max_len = max(lengths)
    if signal_token_masks is not None and len(signal_token_masks) != bsz:
        raise ValueError(f"signal_token_masks length {len(signal_token_masks)} != batch_size {bsz}")
    if labels_list is not None and len(labels_list) != bsz:
        raise ValueError(f"labels_list length {len(labels_list)} != batch_size {bsz}")

    attn_mask = torch.zeros((bsz, max_len), dtype=torch.long, device=dev)
    pos_ids = torch.full((bsz, max_len), int(position_offset), dtype=torch.long, device=dev)
    seq_lens = torch.tensor(lengths, dtype=torch.long, device=dev)
    last_idx = seq_lens - 1

    input_ids_t: torch.Tensor | None = None
    inputs_embeds_t: torch.Tensor | None = None
    if is_embeds:
        h_dim = int(first.shape[1])  # type: ignore[union-attr]
        dt = embed_dtype if embed_dtype is not None else first.dtype  # type: ignore[union-attr]
        inputs_embeds_t = torch.zeros((bsz, max_len, h_dim), dtype=dt, device=dev)
    else:
        input_ids_t = torch.full((bsz, max_len), int(pad_token_id), dtype=torch.long, device=dev)

    sig_mask_t: torch.Tensor | None = (
        torch.zeros((bsz, max_len), dtype=torch.bool, device=dev) if signal_token_masks is not None else None
    )
    labels_t: torch.Tensor | None = (
        torch.full((bsz, max_len), -100, dtype=torch.long, device=dev) if labels_list is not None else None
    )

    for i, seq in enumerate(sequences):
        n = lengths[i]
        attn_mask[i, :n] = 1
        pos_ids[i, :n] = torch.arange(int(position_offset), int(position_offset) + n, dtype=torch.long, device=dev)
        if is_embeds:
            assert inputs_embeds_t is not None and torch.is_tensor(seq)
            if seq.shape[1] != inputs_embeds_t.shape[2]:
                raise ValueError(f"Hidden dim mismatch at row {i}: {seq.shape[1]} != {inputs_embeds_t.shape[2]}")
            inputs_embeds_t[i, :n, :] = seq.to(device=dev, dtype=inputs_embeds_t.dtype)
        else:
            assert input_ids_t is not None
            if torch.is_tensor(seq):
                input_ids_t[i, :n] = seq.to(device=dev, dtype=torch.long)
            else:
                input_ids_t[i, :n] = torch.tensor(list(seq), dtype=torch.long, device=dev)
        if sig_mask_t is not None and signal_token_masks is not None:
            sm = signal_token_masks[i]
            sm_t = sm.to(device=dev, dtype=torch.bool) if torch.is_tensor(sm) else torch.tensor(list(sm), dtype=torch.bool, device=dev)
            if sm_t.numel() != n:
                raise ValueError(f"signal_token_masks[{i}] length {sm_t.numel()} != seq len {n}")
            sig_mask_t[i, :n] = sm_t
        if labels_t is not None and labels_list is not None:
            lb = labels_list[i]
            lb_t = lb.to(device=dev, dtype=torch.long) if torch.is_tensor(lb) else torch.tensor(list(lb), dtype=torch.long, device=dev)
            if lb_t.numel() != n:
                raise ValueError(f"labels_list[{i}] length {lb_t.numel()} != seq len {n}")
            labels_t[i, :n] = lb_t

    batch = RightPaddedBatch(
        input_ids=input_ids_t,
        inputs_embeds=inputs_embeds_t,
        attention_mask=attn_mask,
        position_ids=pos_ids,
        seq_lengths=seq_lens,
        last_valid_indices=last_idx,
        signal_token_mask=sig_mask_t,
        labels=labels_t,
        padding_side="right",
    )
    batch.assert_right_padded_invariant()
    return batch


# ---------------------------------------------------------------------------
# 7. Fast _foreach_norm + Fused AdamW Helper (~5 Syncs/Step Instead of >500)
# ---------------------------------------------------------------------------

def create_fused_adamw(
    params: Sequence[nn.Parameter],
    *,
    lr: float = 2e-4,
    betas: tuple[float, float] = (0.9, 0.98),
    eps: float = 1e-8,
    weight_decay: float = 0.01,
    try_fused: bool = True,
) -> tuple[torch.optim.AdamW, bool]:
    """Create `AdamW(fused=True)` when supported, reporting `fused_enabled` explicitly."""
    param_list = list(params)
    if not param_list:
        raise ValueError("Cannot create AdamW optimizer with empty parameter list")
    if try_fused:
        try:
            opt = torch.optim.AdamW(
                param_list,
                lr=float(lr),
                betas=(float(betas[0]), float(betas[1])),
                eps=float(eps),
                weight_decay=float(weight_decay),
                fused=True,
            )
            return opt, True
        except (TypeError, RuntimeError):
            pass
    opt = torch.optim.AdamW(
        param_list,
        lr=float(lr),
        betas=(float(betas[0]), float(betas[1])),
        eps=float(eps),
        weight_decay=float(weight_decay),
    )
    return opt, False


def fast_grad_norm_and_fused_adamw(
    params: Sequence[nn.Parameter],
    optimizer: torch.optim.AdamW,
    *,
    max_grad_norm: float = 1.0,
    eps: float = 1e-6,
    apply_step: bool = True,
    zero_grad: bool = False,
    raise_on_nonfinite: bool = True,
    per_task_caps: Sequence[tuple[Sequence[torch.Tensor], float]] | None = None,
) -> dict[str, Any]:
    """Compute global grad L2 norm via `torch._foreach_norm`, clip, and step `AdamW(fused=True)`.

    Reduces host/device synchronizations from `>500` per-param `.item()` polls to `~2-5`/step
    (single `total_norm` + finite check, zero `prev_weights` clone).
    """
    if float(max_grad_norm) <= 0.0 or not math.isfinite(float(max_grad_norm)):
        raise ValueError(f"max_grad_norm must be positive finite, got {max_grad_norm}")

    if per_task_caps is not None:
        for t_grads, tau in per_task_caps:
            tau_f = float(tau)
            if tau_f <= 0.0 or not math.isfinite(tau_f):
                raise ValueError(f"tau_flow must be positive finite, got {tau}")
            active_tg = [g for g in t_grads if g is not None]
            if not active_tg:
                continue
            t_norms = torch._foreach_norm(active_tg, 2.0)
            t_tot = torch.linalg.vector_norm(torch.stack([n.to(dtype=torch.float32) for n in t_norms]), 2.0)
            t_coef = torch.clamp(tau_f / (t_tot + float(eps)), max=1.0)
            torch._foreach_mul_(active_tg, t_coef)

    grads = [p.grad for p in params if p.grad is not None]
    if not grads:
        return {
            "num_tensors": 0,
            "total_norm": 0.0,
            "clip_coef": 1.0,
            "clipped": False,
            "nonfinite_grad": False,
            "step_applied": False,
            "fused_enabled": bool(optimizer.defaults.get("fused", False)),
            "sync_count_estimate": 0,
        }

    # Single vectorized multi-tensor norm pass across all parameter grads (0 Python per-param syncs)
    per_tensor_norms = torch._foreach_norm(grads, 2.0)
    stacked = torch.stack([n.to(dtype=torch.float32) for n in per_tensor_norms])
    total_norm_t = torch.linalg.vector_norm(stacked, 2.0)
    is_finite_t = torch.isfinite(total_norm_t)

    # Pull BOTH scalar checks together (2 scalar host reads total)
    total_norm = float(total_norm_t.item())
    is_finite = bool(is_finite_t.item())
    sync_count = 2

    if not is_finite:
        if raise_on_nonfinite:
            raise FloatingPointError(f"Non-finite gradient norm detected: {total_norm}")
        if zero_grad:
            optimizer.zero_grad(set_to_none=True)
        return {
            "num_tensors": len(grads),
            "total_norm": total_norm,
            "clip_coef": 0.0,
            "clipped": False,
            "nonfinite_grad": True,
            "step_applied": False,
            "fused_enabled": bool(optimizer.defaults.get("fused", False)),
            "sync_count_estimate": sync_count,
        }

    clip_coef_t = torch.clamp(float(max_grad_norm) / (total_norm_t + float(eps)), max=1.0)
    clipped = total_norm > float(max_grad_norm)
    clip_coef = float(min(1.0, float(max_grad_norm) / (total_norm + float(eps))))
    if clipped:
        torch._foreach_mul_(grads, clip_coef_t)

    step_applied = False
    if apply_step:
        optimizer.step()
        step_applied = True
        sync_count += 1
    if zero_grad:
        optimizer.zero_grad(set_to_none=True)

    return {
        "num_tensors": len(grads),
        "total_norm": total_norm,
        "clip_coef": clip_coef,
        "clipped": clipped,
        "nonfinite_grad": False,
        "step_applied": step_applied,
        "fused_enabled": bool(optimizer.defaults.get("fused", False)),
        "sync_count_estimate": sync_count,
    }


__all__ = [
    "ActiveOnlyQProjLoRA",
    "ActiveOnlyQProjLoRALinear",
    "BackendTuple",
    "FP32FusedSwiGLULoRA",
    "ImmutablePrefixKVCache",
    "QGateMode",
    "RSLaRAS20LoRALinear",
    "RightPaddedBatch",
    "VALID_Q_GATE_MODES",
    "assert_backend_tuple_match",
    "build_right_padded_batch",
    "compute_abi_sha256",
    "compute_rslora_scaling",
    "create_fused_adamw",
    "estimate_hybrid_page_memory_mib",
    "fast_grad_norm_and_fused_adamw",
    "fork_immutable_prefix_cache",
    "fp32_fused_swiglu_delta",
    "frozen_weights_sha256",
    "inject_l4_lora",
    "keyed_splitmix_cache_digest_128",
    "keyed_splitmix_digest_128",
    "keyed_splitmix_digest_128_pair",
    "keyed_splitmix_digest_128_tensor",
    "lock_backend_tuple",
    "q_gate_mode_to_flags",
    "qwen35_4b_hybrid_page_mib",
    "resolve_q_gate_mode",
    "validate_qproj_flags",
]
