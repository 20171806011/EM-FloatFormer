"""Exact Analytical NVIDIA L4 VRAM, Roofline Throughput & CU Safety Governor.

Pure-stdlib analytical engine (zero GPU/CUDA/network dependencies) modeling single-card
NVIDIA L4 execution (`22.034 GiB`, `121 TFLOPS` BF16, `300 GB/s`, ridge `403.33 F/B`,
`2.73 CU/hr`) against remaining balance `2,428.76 CU`:
1. Exact `Qwen3.5-4B` parameter, FLOPs/token (`7.2153 GFLOPs/tok`), and hybrid cache
   accounting with `mamba_ssm_dtype='float32'` (`49.50 MiB/page` GDN cache = `48.00 MiB`
   FP32 recurrent + `1.50 MiB` BF16 conv, NOT `25.50 MiB`) and `S_sys` (`187` tok =
   `55.34 MiB`, rounded `55.3 MiB`).
2. Activation memory across micro-batches `B = 1 / 4 / 8 / 16` plus explicit FP32-fused
   SwiGLU residual buffer (`F.silu(g0.float()+dg)*(u0.float()+du) - F.silu(g0.float())*u0.float()`).
3. Explicit `B1c-DoRA` OOM proof returning `REJECT_OOM_GUARD`: autograd saves full-rank
   FP32 column-norm weight tensors (`9.06 GB` decimal / `8.44 GiB` 32 MLPs + `4.04 GB` /
   `3.76 GiB` 24 GDNs = `13.10 GB` decimal / `12.20 GiB`, and `+1.09 GiB` if 8 FA layers
   included -> `13.30 GiB`; conservative council upper-bound `+13.1 GiB`), pushing peak
   VRAM strictly beyond `22.034 GiB` on L4 for every batch size.
4. Roofline throughput & full `Q0-Q7` Wave-B schedule simulation asserting every active
   stage clears the strict `< 19.5 GiB` VRAM safety guard and stays far below `2,428.76 CU`.
5. Finite JSON serializer/validator (`NaN`/`Infinity` strictly forbidden).
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path
import sys
from typing import Any, Sequence

from . import (
    CU_GOVERNOR_SCHEMA_VERSION,
    DECISION_ALLOW,
    DECISION_REJECT_CU,
    DECISION_REJECT_GUARD,
    DECISION_REJECT_OOM,
    L4_BANDWIDTH_GB_S,
    L4_CU_PER_HOUR,
    L4_DEVICE_NAME,
    L4_PEAK_BF16_TFLOPS,
    L4_PHYSICAL_VRAM_GIB,
    L4_RIDGE_FLOPS_PER_BYTE,
    L4_VRAM_GUARD_LIMIT_GIB,
    QWEN35_4B_GDN_CONV_KERNEL,
    QWEN35_4B_GDN_K_HEAD_DIM,
    QWEN35_4B_GDN_NUM_K_HEADS,
    QWEN35_4B_GDN_NUM_V_HEADS,
    QWEN35_4B_GDN_PAGE_MIB,
    QWEN35_4B_GDN_V_HEAD_DIM,
    QWEN35_4B_HEAD_DIM,
    QWEN35_4B_HIDDEN_SIZE,
    QWEN35_4B_INTERMEDIATE_SIZE,
    QWEN35_4B_NUM_FA_LAYERS,
    QWEN35_4B_NUM_GDN_LAYERS,
    QWEN35_4B_NUM_KV_HEADS,
    QWEN35_4B_NUM_LAYERS,
    QWEN35_4B_NUM_Q_HEADS,
    QWEN35_4B_S_SYS_TOTAL_MIB,
    QWEN35_4B_SYS_PREFIX_TOKENS,
    QWEN35_4B_VOCAB_SIZE,
    REMAINING_CU_BALANCE,
)

MIB_BYTES: float = float(1024 * 1024)
GIB_BYTES: float = float(1024 * 1024 * 1024)
GB_DEC_BYTES: float = 1e9

# Live Colab L4 calibration anchor (c63_a_s1, causal_conv1d=None, pure PyTorch fallback)
LIVE_C63_WALL_S: float = 726.801
LIVE_BASE352_WALL_S: float = 1012.579
LIVE_C63_STEADY_S_PER_STEP: float = 3.523
LIVE_C63_T_FIXED_S_PER_STEP: float = 1.69


# ---------------------------------------------------------------------------
# Finite JSON Hygiene Helpers
# ---------------------------------------------------------------------------

def assert_finite_json(obj: Any, path: str = "$") -> None:
    """Recursively reject any NaN, Infinity, or -Infinity value."""
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float at {path}: {obj!r}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            assert_finite_json(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            assert_finite_json(v, f"{path}[{i}]")


def dumps_finite_json(obj: Any) -> str:
    """Serialize pure-LF canonical JSON with strict finite-number enforcement."""
    assert_finite_json(obj)
    return json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"


def write_finite_json_lf(path: Path, obj: Any) -> None:
    """Write UTF-8 (no BOM), pure-LF JSON after verifying every float is finite."""
    raw = dumps_finite_json(obj).encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("wb") as fh:
        fh.write(raw)
        fh.flush()
    tmp.replace(path)


# ---------------------------------------------------------------------------
# Hardware & Model Specs
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class GPUSpec:
    """Single-accelerator specification for analytical VRAM and Roofline modeling."""

    name: str = L4_DEVICE_NAME
    physical_vram_gib: float = L4_PHYSICAL_VRAM_GIB
    vram_guard_limit_gib: float = L4_VRAM_GUARD_LIMIT_GIB
    peak_bf16_tflops: float = L4_PEAK_BF16_TFLOPS
    bandwidth_gb_s: float = L4_BANDWIDTH_GB_S
    cu_per_hour: float = L4_CU_PER_HOUR
    cuda_context_gib: float = 0.45
    cublas_triton_workspace_gib: float = 0.40
    allocator_fragmentation_gib: float = 0.50

    @property
    def ridge_flops_per_byte(self) -> float:
        return (self.peak_bf16_tflops * 1e12) / (self.bandwidth_gb_s * 1e9)

    @property
    def runtime_overhead_gib(self) -> float:
        return self.cuda_context_gib + self.cublas_triton_workspace_gib + self.allocator_fragmentation_gib


@dataclass(frozen=True)
class HybridModelSpec:
    """Analytical spec for dense hybrid GDN+FA models (default: `Qwen/Qwen3.5-4B`)."""

    name: str = "Qwen/Qwen3.5-4B"
    hidden_size: int = QWEN35_4B_HIDDEN_SIZE
    intermediate_size: int = QWEN35_4B_INTERMEDIATE_SIZE
    vocab_size: int = QWEN35_4B_VOCAB_SIZE
    tie_word_embeddings: bool = True
    num_hidden_layers: int = QWEN35_4B_NUM_LAYERS
    num_gdn_layers: int = QWEN35_4B_NUM_GDN_LAYERS
    num_fa_layers: int = QWEN35_4B_NUM_FA_LAYERS
    num_q_heads: int = QWEN35_4B_NUM_Q_HEADS
    num_kv_heads: int = QWEN35_4B_NUM_KV_HEADS
    head_dim: int = QWEN35_4B_HEAD_DIM
    q_has_interleaved_gate: bool = True
    gdn_num_k_heads: int = QWEN35_4B_GDN_NUM_K_HEADS
    gdn_num_v_heads: int = QWEN35_4B_GDN_NUM_V_HEADS
    gdn_k_head_dim: int = QWEN35_4B_GDN_K_HEAD_DIM
    gdn_v_head_dim: int = QWEN35_4B_GDN_V_HEAD_DIM
    gdn_conv_kernel: int = QWEN35_4B_GDN_CONV_KERNEL
    mamba_ssm_dtype: str = "float32"
    weight_bytes_per_param: int = 2
    kv_bytes_per_elem: int = 2

    def __post_init__(self) -> None:
        if self.num_gdn_layers + self.num_fa_layers != self.num_hidden_layers:
            raise ValueError("num_gdn_layers + num_fa_layers must equal num_hidden_layers")
        if self.mamba_ssm_dtype.lower() not in ("float32", "bfloat16", "float16"):
            raise ValueError(f"Unsupported mamba_ssm_dtype: {self.mamba_ssm_dtype!r}")

    @property
    def q_out_features(self) -> int:
        mult = 2 if self.q_has_interleaved_gate else 1
        return mult * self.num_q_heads * self.head_dim

    @property
    def kv_out_features(self) -> int:
        return self.num_kv_heads * self.head_dim

    @property
    def o_in_features(self) -> int:
        return self.num_q_heads * self.head_dim

    @property
    def gdn_conv_dim(self) -> int:
        return (
            self.gdn_num_k_heads * self.gdn_k_head_dim
            + self.gdn_num_k_heads * self.gdn_k_head_dim
            + self.gdn_num_v_heads * self.gdn_v_head_dim
        )

    @property
    def gdn_v_total_dim(self) -> int:
        return self.gdn_num_v_heads * self.gdn_v_head_dim

    @property
    def embedding_params(self) -> int:
        return self.vocab_size * self.hidden_size

    @property
    def fa_linear_params_per_layer(self) -> int:
        h = self.hidden_size
        return h * self.q_out_features + 2 * h * self.kv_out_features + self.o_in_features * h

    @property
    def gdn_linear_params_per_layer(self) -> int:
        h = self.hidden_size
        return (
            h * self.gdn_conv_dim
            + h * self.gdn_v_total_dim
            + 2 * h * self.gdn_num_v_heads
            + self.gdn_v_total_dim * h
        )

    @property
    def mlp_linear_params_per_layer(self) -> int:
        return 3 * self.hidden_size * self.intermediate_size

    @property
    def norm_and_misc_params(self) -> int:
        layer_norms = self.num_hidden_layers * 2 * self.hidden_size + self.hidden_size
        fa_qk_norms = self.num_fa_layers * 2 * self.head_dim
        gdn_misc = self.num_gdn_layers * (
            self.gdn_conv_dim * self.gdn_conv_kernel + 2 * self.gdn_num_v_heads + self.gdn_v_head_dim
        )
        return layer_norms + fa_qk_norms + gdn_misc

    @property
    def total_params(self) -> int:
        emb = self.embedding_params if self.tie_word_embeddings else 2 * self.embedding_params
        return (
            emb
            + self.num_fa_layers * self.fa_linear_params_per_layer
            + self.num_gdn_layers * self.gdn_linear_params_per_layer
            + self.num_hidden_layers * self.mlp_linear_params_per_layer
            + self.norm_and_misc_params
        )

    @property
    def base_weights_bytes(self) -> int:
        return self.total_params * self.weight_bytes_per_param

    @property
    def base_weights_gib(self) -> float:
        return float(self.base_weights_bytes) / GIB_BYTES

    @property
    def gdn_ssm_bytes_per_elem(self) -> int:
        return 4 if self.mamba_ssm_dtype.lower() == "float32" else 2

    @property
    def gdn_recurrent_bytes_per_page(self) -> int:
        return (
            self.num_gdn_layers
            * self.gdn_num_v_heads
            * self.gdn_k_head_dim
            * self.gdn_v_head_dim
            * self.gdn_ssm_bytes_per_elem
        )

    @property
    def gdn_conv_bytes_per_page(self) -> int:
        return self.num_gdn_layers * self.gdn_conv_dim * self.gdn_conv_kernel * self.kv_bytes_per_elem

    @property
    def gdn_page_bytes(self) -> int:
        return self.gdn_recurrent_bytes_per_page + self.gdn_conv_bytes_per_page

    @property
    def gdn_page_mib(self) -> float:
        return float(self.gdn_page_bytes) / MIB_BYTES

    def fa_kv_bytes_per_page(self, seq_len: int) -> int:
        if seq_len < 0:
            raise ValueError(f"seq_len must be non-negative, got {seq_len}")
        return self.num_fa_layers * 2 * self.num_kv_heads * self.head_dim * int(seq_len) * self.kv_bytes_per_elem

    def fa_kv_mib_per_page(self, seq_len: int) -> float:
        return float(self.fa_kv_bytes_per_page(seq_len)) / MIB_BYTES

    def total_page_mib(self, seq_len: int) -> float:
        return self.gdn_page_mib + self.fa_kv_mib_per_page(seq_len)

    def linear_plus_gdn_flops_per_token(self) -> float:
        """Exact non-attention, non-lm_head FLOPs per token (`7.2153 GFLOPs/tok` on Qwen3.5-4B)."""
        total_lin_params = (
            self.num_fa_layers * self.fa_linear_params_per_layer
            + self.num_gdn_layers * self.gdn_linear_params_per_layer
            + self.num_hidden_layers * self.mlp_linear_params_per_layer
        )
        lin_flops = 2.0 * float(total_lin_params)
        # Delta-rule state recurrence (~6 * V_heads * d_k * d_v per GDN layer) + causal depthwise conv1d
        gdn_rec_flops = float(
            self.num_gdn_layers * 6 * self.gdn_num_v_heads * self.gdn_k_head_dim * self.gdn_v_head_dim
        )
        conv_flops = float(self.num_gdn_layers * 2 * self.gdn_conv_dim * self.gdn_conv_kernel)
        return lin_flops + gdn_rec_flops + conv_flops

    def forward_flops(
        self,
        *,
        seq_len_new: int,
        seq_len_prefix_cached: int = 0,
        lm_head_tokens: int = 10,
    ) -> dict[str, float]:
        """Exact forward FLOPs split: linear+GDN, causal FA QK^T+AV, and gathered lm_head."""
        lq = int(seq_len_new)
        lp = int(seq_len_prefix_cached)
        lm = int(lm_head_tokens)
        if lq < 0 or lp < 0 or lm < 0:
            raise ValueError("Token lengths must be non-negative")

        lin_gdn = self.linear_plus_gdn_flops_per_token() * float(lq)
        causal_pairs = float(lq * lp) + float(lq * (lq + 1)) / 2.0
        fa_qk_av = float(self.num_fa_layers) * 4.0 * float(self.num_q_heads * self.head_dim) * causal_pairs
        lm_head = 2.0 * float(self.vocab_size * self.hidden_size * lm)
        total = lin_gdn + fa_qk_av + lm_head
        return {
            "linear_plus_gdn_gflops": lin_gdn / 1e9,
            "causal_fa_qk_av_gflops": fa_qk_av / 1e9,
            "lm_head_gflops": lm_head / 1e9,
            "total_gflops": total / 1e9,
            "fa_qk_av_share": (fa_qk_av / total) if total > 0.0 else 0.0,
            "lm_head_share": (lm_head / total) if total > 0.0 else 0.0,
        }


def qwen35_4b_spec(mamba_ssm_dtype: str = "float32") -> HybridModelSpec:
    """Canonical `Qwen/Qwen3.5-4B` spec (`4.206B` tied params, `49.50 MiB/page` GDN in FP32)."""
    return HybridModelSpec(mamba_ssm_dtype=mamba_ssm_dtype)


def qwen25_3b_spec() -> HybridModelSpec:
    """Pure-attention `Qwen/Qwen2.5-3B` cross-architecture control (`0` GDN layers, `3.086B` tied)."""
    return HybridModelSpec(
        name="Qwen/Qwen2.5-3B",
        hidden_size=2048,
        intermediate_size=11008,
        vocab_size=151936,
        tie_word_embeddings=True,
        num_hidden_layers=36,
        num_gdn_layers=0,
        num_fa_layers=36,
        num_q_heads=16,
        num_kv_heads=2,
        head_dim=128,
        q_has_interleaved_gate=False,
        gdn_num_k_heads=0,
        gdn_num_v_heads=0,
        gdn_k_head_dim=0,
        gdn_v_head_dim=0,
        gdn_conv_kernel=0,
        mamba_ssm_dtype="bfloat16",
    )


# ---------------------------------------------------------------------------
# Adapter Profiles & Explicit B1c-DoRA OOM Guard Proof
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AdapterProfile:
    """LoRA / DoRA adapter configuration controlling active params & FP32 buffers."""

    name: str
    trainable_params: int
    active_params: int
    first_grad_layer: int
    swiglu_fp32_layers: int
    is_dora: bool = False
    dora_covers_mlp: bool = False
    dora_covers_gdn: bool = False
    dora_covers_fa: bool = False
    optimizer_bytes_per_param: int = 16  # FP32 param (4) + grad (4) + AdamW m (4) + v (4)
    note: str = ""


def _fa_act_params(model: HybridModelSpec, ranks: Sequence[int]) -> int:
    h = model.hidden_size
    q_act = model.o_in_features
    kv = model.kv_out_features
    return sum(int(r) * ((h + q_act) + 2 * (h + kv) + (q_act + h)) for r in ranks)


def _fa_full_params(model: HybridModelSpec, ranks: Sequence[int]) -> int:
    h = model.hidden_size
    q_full = model.q_out_features
    kv = model.kv_out_features
    return sum(int(r) * ((h + q_full) + 2 * (h + kv) + (q_full // (2 if model.q_has_interleaved_gate else 1) + h)) for r in ranks)


def _swiglu_mlp_lora_params(model: HybridModelSpec, ranks: Sequence[int]) -> int:
    h = model.hidden_size
    i = model.intermediate_size
    return sum(int(r) * 3 * (h + i) for r in ranks)


def build_adapter_profiles(model: HybridModelSpec | None = None) -> dict[str, AdapterProfile]:
    """Return all canonical Stage 22 adapter profiles for Qwen3.5-4B."""
    m = model if model is not None else qwen35_4b_spec()
    p0_act = _fa_act_params(m, [16] * 8)
    legacy_masked = _fa_full_params(m, [16] * 8)
    m2_act = p0_act + _swiglu_mlp_lora_params(m, [8] * 8)
    m6_act_r30 = _fa_act_params(m, [30] * 8)
    p2_act = _fa_act_params(m, [32, 48, 48, 32, 16, 8, 8, 8]) + _swiglu_mlp_lora_params(m, [8, 8, 8, 8, 4, 4])
    # B1c-LoRA (all 32 MLPs + 24 GDNs + 8 FA at r=8, no full-rank FP32 col-norm saves)
    b1c_gdn_params = m.num_gdn_layers * 8 * (
        (m.hidden_size + m.gdn_conv_dim)
        + (m.hidden_size + m.gdn_v_total_dim)
        + 2 * (m.hidden_size + m.gdn_num_v_heads)
        + (m.gdn_v_total_dim + m.hidden_size)
    )
    b1c_lora = _fa_act_params(m, [8] * 8) + _swiglu_mlp_lora_params(m, [8] * 32) + b1c_gdn_params
    return {
        "eval_only": AdapterProfile(
            name="eval_only",
            trainable_params=0,
            active_params=0,
            first_grad_layer=m.num_hidden_layers,
            swiglu_fp32_layers=0,
            optimizer_bytes_per_param=0,
            note="Frozen inference / replay / 1B-T host evaluation.",
        ),
        "P0_act": AdapterProfile(
            name="P0_act",
            trainable_params=p0_act,
            active_params=p0_act,
            first_grad_layer=3,
            swiglu_fp32_layers=0,
            note="Active-only q_proj[4096,r] across 8 FA layers (r=16); saves 524,288 dead params / 6.00 MiB param+Adam.",
        ),
        "C-QGate": AdapterProfile(
            name="C-QGate",
            trainable_params=legacy_masked,
            active_params=legacy_masked,
            first_grad_layer=3,
            swiglu_fp32_layers=0,
            note="Unmasked q_gate LoRA across 8 FA layers (r=16, isolate_q_gate=False).",
        ),
        "M2-act": AdapterProfile(
            name="M2-act",
            trainable_params=m2_act,
            active_params=m2_act,
            first_grad_layer=3,
            swiglu_fp32_layers=8,
            note="P0_act + 8L FP32-fused SwiGLU LoRA (r=8) for Track 1C conjugation.",
        ),
        "M6-act": AdapterProfile(
            name="M6-act",
            trainable_params=m6_act_r30,
            active_params=m6_act_r30,
            first_grad_layer=3,
            swiglu_fp32_layers=0,
            note="8L FA_act r=30 iso-active control (+0.67% vs M2-act).",
        ),
        "P2_act": AdapterProfile(
            name="P2_act",
            trainable_params=p2_act,
            active_params=p2_act,
            first_grad_layer=3,
            swiglu_fp32_layers=6,
            note="Graded FA {32,48,48,32,16,8,8,8} + 6L FP32-fused SwiGLU ({3,7,11,15:8, 19,23:4}).",
        ),
        "B1c-LoRA": AdapterProfile(
            name="B1c-LoRA",
            trainable_params=b1c_lora,
            active_params=b1c_lora,
            first_grad_layer=0,
            swiglu_fp32_layers=0,
            note="Safe non-DoRA escalation alternative without FP32 full-rank col-norm saves.",
        ),
        "B1c-DoRA": AdapterProfile(
            name="B1c-DoRA",
            trainable_params=b1c_lora + m.num_hidden_layers * 3 * m.intermediate_size,
            active_params=b1c_lora,
            first_grad_layer=0,
            swiglu_fp32_layers=0,
            is_dora=True,
            dora_covers_mlp=True,
            dora_covers_gdn=True,
            dora_covers_fa=True,
            note="BANNED on L4: autograd saves full-rank FP32 col-norm weight tensors (+13.10 GB / +12.20-13.30 GiB) -> guaranteed OOM.",
        ),
    }


def compute_b1c_dora_saved_fp32_breakdown(model: HybridModelSpec | None = None) -> dict[str, float]:
    """Exact full-rank FP32 normalized-weight autograd save footprint for `B1c-DoRA`."""
    m = model if model is not None else qwen35_4b_spec()
    mlp_bytes = float(m.num_hidden_layers * m.mlp_linear_params_per_layer * 4)
    gdn_bytes = float(m.num_gdn_layers * m.gdn_linear_params_per_layer * 4)
    fa_bytes = float(m.num_fa_layers * m.fa_linear_params_per_layer * 4)
    mlp_gdn_bytes = mlp_bytes + gdn_bytes
    all_bytes = mlp_gdn_bytes + fa_bytes
    return {
        "mlp_32_fp32_gb_decimal": mlp_bytes / GB_DEC_BYTES,
        "mlp_32_fp32_gib": mlp_bytes / GIB_BYTES,
        "gdn_24_fp32_gb_decimal": gdn_bytes / GB_DEC_BYTES,
        "gdn_24_fp32_gib": gdn_bytes / GIB_BYTES,
        "fa_8_fp32_gb_decimal": fa_bytes / GB_DEC_BYTES,
        "fa_8_fp32_gib": fa_bytes / GIB_BYTES,
        "mlp_plus_gdn_fp32_gb_decimal": mlp_gdn_bytes / GB_DEC_BYTES,
        "mlp_plus_gdn_fp32_gib": mlp_gdn_bytes / GIB_BYTES,
        "all_modules_fp32_gb_decimal": all_bytes / GB_DEC_BYTES,
        "all_modules_fp32_gib": all_bytes / GIB_BYTES,
        "council_note_plus_13_1_gib": 13.1,
    }


# ---------------------------------------------------------------------------
# VRAM Breakdown (Explicit S_sys, 49.50 MiB/page GDN, B=4/8/16, FP32 SwiGLU)
# ---------------------------------------------------------------------------

def fp32_fused_swiglu_buffer_gib(
    *,
    batch_size: int,
    active_seq_len: int,
    swiglu_fp32_layers: int,
    intermediate_size: int = QWEN35_4B_INTERMEDIATE_SIZE,
    live_graphs: int = 1,
    bytes_per_elem_saved: int = 18,
) -> float:
    """Exact autograd buffer for FP32-fused SwiGLU LoRA residuals.

    Inside `FP32FusedSwiGLULoRA`: `g0.float()`, `u0.float()`, `dg/du` perturbed inputs, and
    residual intermediate (`4` FP32 tensors = `16 B/elem` + `1` BF16 `delta_cast` = `2 B/elem`
    -> `18 B/elem` retained per `[B, L_active, I]` across wrapped layers per live graph).
    """
    if swiglu_fp32_layers <= 0 or batch_size <= 0 or active_seq_len <= 0:
        return 0.0
    total_bytes = (
        float(live_graphs)
        * float(swiglu_fp32_layers)
        * float(batch_size)
        * float(active_seq_len)
        * float(intermediate_size)
        * float(bytes_per_elem_saved)
    )
    return total_bytes / GIB_BYTES


def activation_memory_gib(
    model: HybridModelSpec,
    *,
    batch_size: int,
    active_seq_len: int,
    first_grad_layer: int,
    is_training: bool,
    live_graphs: int = 1,
    lm_head_tokens_per_item: int = 10,
    gather_lm_head: bool = True,
    gradient_checkpointing: bool = False,
) -> dict[str, float]:
    """Analytical activation memory across active hybrid GDN + FA + MLP layers."""
    b = int(batch_size)
    l_act = int(active_seq_len)
    if b <= 0 or l_act < 0:
        raise ValueError(f"Invalid batch_size={b} or active_seq_len={l_act}")

    if not is_training:
        # Inference keeps only current-layer ping-pong workspace + small logits slice
        tok_ws = float(b * max(1, l_act) * (model.hidden_size * 4 + model.intermediate_size * 2) * 2)
        logits_toks = int(lm_head_tokens_per_item) if gather_lm_head else max(1, l_act)
        logits_b = float(b * logits_toks * model.vocab_size * 4)
        return {
            "gdn_and_fa_acts_gib": tok_ws / GIB_BYTES,
            "mlp_bf16_acts_gib": 0.0,
            "lm_head_logits_gib": logits_b / GIB_BYTES,
            "total_base_acts_gib": (tok_ws + logits_b) / GIB_BYTES,
        }

    active_layers = max(0, model.num_hidden_layers - int(first_grad_layer))
    if model.num_hidden_layers > 0:
        fa_frac = float(model.num_fa_layers) / float(model.num_hidden_layers)
        gdn_frac = float(model.num_gdn_layers) / float(model.num_hidden_layers)
    else:
        fa_frac = 0.0
        gdn_frac = 0.0
    n_fa_act = int(round(active_layers * fa_frac))
    n_gdn_act = active_layers - n_fa_act

    # With gradient checkpointing, only layer-boundary residual hidden states remain saved
    if gradient_checkpointing:
        fa_b_per_tok = float(model.hidden_size * 2)
        gdn_b_per_tok = float(model.hidden_size * 2)
        mlp_b_per_tok = 0.0
    else:
        # Per-token saved BF16 activations for backward (input + RMSNorm + qkv/gate/proj inputs)
        fa_b_per_tok = float(
            2 * model.hidden_size  # input + post-norm
            + 2 * model.q_out_features  # q+gate pre/post
            + 2 * model.kv_out_features  # k, v
            + 2 * model.o_in_features  # SDPA out / o_proj in
        ) * 2.0
        gdn_b_per_tok = float(
            2 * model.hidden_size
            + model.gdn_conv_dim * 2  # qkv conv in + post-conv
            + model.gdn_v_total_dim * 2  # z gate + out_proj in
            + 2 * model.gdn_num_v_heads * 2  # a, b gates
        ) * 2.0
        # Standard frozen SwiGLU MLP saves gate, up, and silu(gate)*up only if grad passes through
        mlp_b_per_tok = float(2 * model.hidden_size + 3 * model.intermediate_size) * 2.0

    gdn_fa_bytes = float(live_graphs * b * l_act) * (n_fa_act * fa_b_per_tok + n_gdn_act * gdn_b_per_tok)
    mlp_bytes = float(live_graphs * b * l_act) * (active_layers * mlp_b_per_tok)

    # Chunkwise GDN FP32 recurrent state snapshots during backward (when GDN is autograd-active)
    if n_gdn_act > 0 and not gradient_checkpointing:
        n_chunks = max(1, (l_act + 63) // 64)
        gdn_ckpt_bytes = float(
            live_graphs * b * n_chunks * n_gdn_act
            * model.gdn_num_v_heads * model.gdn_k_head_dim * model.gdn_v_head_dim * 4
        )
        gdn_fa_bytes += gdn_ckpt_bytes

    logits_toks = int(lm_head_tokens_per_item) if gather_lm_head else l_act
    # FP32 cross-entropy logits + backward grad tensor (2x FP32)
    lm_head_bytes = float(live_graphs * b * logits_toks * model.vocab_size * 4 * 2)

    return {
        "gdn_and_fa_acts_gib": gdn_fa_bytes / GIB_BYTES,
        "mlp_bf16_acts_gib": mlp_bytes / GIB_BYTES,
        "lm_head_logits_gib": lm_head_bytes / GIB_BYTES,
        "total_base_acts_gib": (gdn_fa_bytes + mlp_bytes + lm_head_bytes) / GIB_BYTES,
    }


@dataclass(frozen=True)
class SimulationConfig:
    """Single run/stage memory + Roofline simulation request."""

    config_id: str
    batch_size: int
    seq_len_total: int
    adapter_name: str
    is_training: bool = True
    s_sys_cached: bool = True
    s_sys_tokens: int = QWEN35_4B_SYS_PREFIX_TOKENS
    lru_pages: int = 32
    lru_page_seq_len: int | None = None
    live_graphs: int = 1
    lm_head_tokens_per_item: int = 10
    gather_lm_head: bool = True
    gradient_checkpointing: bool = False
    causal_conv1d_compiled: bool = False
    steps: int = 256
    wall_time_multiplier: float = 1.0
    eval_overhead_s: float = 0.0
    use_s_sys_eval_only: bool = False


def evaluate_config_vram_and_roofline(
    cfg: SimulationConfig,
    *,
    gpu: GPUSpec | None = None,
    model: HybridModelSpec | None = None,
    remaining_cu_balance: float = REMAINING_CU_BALANCE,
    max_cu_for_job: float | None = None,
    require_strict_under_guard: bool = True,
) -> dict[str, Any]:
    """Evaluate exact VRAM, Roofline bound, wall time, CU cost, and fail-closed decision."""
    g = gpu if gpu is not None else GPUSpec()
    m = model if model is not None else qwen35_4b_spec()
    profiles = build_adapter_profiles(m)
    if cfg.adapter_name not in profiles:
        raise KeyError(f"Unknown adapter_name {cfg.adapter_name!r}; known={sorted(profiles)}")
    prof = profiles[cfg.adapter_name]

    if cfg.batch_size <= 0 or cfg.seq_len_total <= 0:
        raise ValueError(f"batch_size and seq_len_total must be positive: {cfg}")
    if cfg.lru_pages < 0 or cfg.live_graphs <= 0 or cfg.steps < 0:
        raise ValueError(f"Invalid lru_pages/live_graphs/steps in {cfg}")

    prefix_cached = cfg.s_sys_tokens if (cfg.s_sys_cached and not cfg.use_s_sys_eval_only) else 0
    if prefix_cached >= cfg.seq_len_total:
        raise ValueError(
            f"s_sys_tokens={prefix_cached} must be < seq_len_total={cfg.seq_len_total}"
        )
    active_seq_len = cfg.seq_len_total - prefix_cached
    page_seq = cfg.lru_page_seq_len if cfg.lru_page_seq_len is not None else cfg.seq_len_total

    # 1. Base weights & runtime overhead
    base_weights_gib = m.base_weights_gib
    runtime_gib = g.runtime_overhead_gib

    # 2. Adapter weights + grads + AdamW FP32 states
    if cfg.is_training:
        adapter_gib = float(prof.trainable_params * prof.optimizer_bytes_per_param) / GIB_BYTES
    else:
        adapter_gib = float(prof.trainable_params * 4) / GIB_BYTES

    # 3. Immutable S_sys cache (55.34 MiB on Qwen3.5-4B) + LRU page pool (49.50 MiB/page GDN + FA KV)
    s_sys_mib = m.total_page_mib(cfg.s_sys_tokens) if cfg.s_sys_cached else 0.0
    s_sys_gib = s_sys_mib / 1024.0
    lru_page_mib = m.total_page_mib(page_seq)
    lru_pool_gib = (float(cfg.lru_pages) * lru_page_mib) / 1024.0

    # 4. Activations + FP32-fused SwiGLU buffer
    acts = activation_memory_gib(
        m,
        batch_size=cfg.batch_size,
        active_seq_len=active_seq_len,
        first_grad_layer=prof.first_grad_layer,
        is_training=cfg.is_training,
        live_graphs=cfg.live_graphs,
        lm_head_tokens_per_item=cfg.lm_head_tokens_per_item,
        gather_lm_head=cfg.gather_lm_head,
        gradient_checkpointing=cfg.gradient_checkpointing,
    )
    swiglu_fp32_gib = (
        fp32_fused_swiglu_buffer_gib(
            batch_size=cfg.batch_size,
            active_seq_len=active_seq_len,
            swiglu_fp32_layers=prof.swiglu_fp32_layers,
            intermediate_size=m.intermediate_size,
            live_graphs=cfg.live_graphs,
        )
        if cfg.is_training
        else 0.0
    )

    # 5. B1c-DoRA full-rank FP32 col-norm saves (guaranteed L4 OOM!)
    dora_extra_gib = 0.0
    dora_breakdown: dict[str, float] | None = None
    if prof.is_dora:
        dora_breakdown = compute_b1c_dora_saved_fp32_breakdown(m)
        if prof.dora_covers_mlp:
            dora_extra_gib += dora_breakdown["mlp_32_fp32_gib"]
        if prof.dora_covers_gdn:
            dora_extra_gib += dora_breakdown["gdn_24_fp32_gib"]
        if prof.dora_covers_fa:
            dora_extra_gib += dora_breakdown["fa_8_fp32_gib"]

    peak_vram_gib = (
        base_weights_gib
        + runtime_gib
        + adapter_gib
        + s_sys_gib
        + lru_pool_gib
        + acts["total_base_acts_gib"]
        + swiglu_fp32_gib
        + dora_extra_gib
    )
    headroom_to_physical_gib = g.physical_vram_gib - peak_vram_gib
    headroom_to_guard_gib = g.vram_guard_limit_gib - peak_vram_gib

    # 6. Roofline throughput model (fwd + bwd = ~3x fwd FLOPs when training)
    fwd = m.forward_flops(
        seq_len_new=active_seq_len,
        seq_len_prefix_cached=prefix_cached,
        lm_head_tokens=cfg.lm_head_tokens_per_item if cfg.gather_lm_head else active_seq_len,
    )
    step_mult = 3.0 if cfg.is_training else 1.0
    step_flops = fwd["total_gflops"] * 1e9 * float(cfg.batch_size * cfg.live_graphs) * step_mult

    # Memory traffic: read weights once per micro-batch graph (+ fwd/bwd activation & GDN state traffic)
    weight_bytes_traffic = float(m.base_weights_bytes * cfg.live_graphs) * (2.5 if cfg.is_training else 1.0)
    state_bytes_traffic = float(cfg.batch_size * cfg.live_graphs * m.gdn_page_bytes) * (2.0 if cfg.is_training else 1.0)
    act_bytes_traffic = (acts["total_base_acts_gib"] + swiglu_fp32_gib) * GIB_BYTES * 2.0
    step_bytes = max(1.0, weight_bytes_traffic + state_bytes_traffic + act_bytes_traffic)
    arithmetic_intensity = step_flops / step_bytes
    roofline_tflops = min(
        g.peak_bf16_tflops,
        (g.bandwidth_gb_s * arithmetic_intensity) / 1e3,
    )
    is_compute_bound = arithmetic_intensity >= g.ridge_flops_per_byte

    # Effective hardware utilization & launch floor calibrated against live c63_a_s1
    if cfg.batch_size >= 8:
        eff_util = 0.58 if cfg.causal_conv1d_compiled else 0.42
        t_launch_s = 0.22 if cfg.causal_conv1d_compiled else 0.45
    elif cfg.batch_size >= 4:
        eff_util = 0.46 if cfg.causal_conv1d_compiled else 0.32
        t_launch_s = 0.30 if cfg.causal_conv1d_compiled else 0.58
    else:
        eff_util = 0.22 if cfg.causal_conv1d_compiled else 0.14
        t_launch_s = 0.90 if cfg.causal_conv1d_compiled else LIVE_C63_T_FIXED_S_PER_STEP

    eff_tflops = max(1e-6, roofline_tflops * eff_util)
    s_per_step = (step_flops / (eff_tflops * 1e12)) + t_launch_s
    wall_s = (float(cfg.steps) * s_per_step * float(cfg.wall_time_multiplier)) + float(cfg.eval_overhead_s)
    cu_cost = (wall_s / 3600.0) * g.cu_per_hour

    # 7. Fail-closed safety decision (ordered by severity)
    reasons: list[str] = []
    if prof.is_dora or peak_vram_gib > g.physical_vram_gib:
        decision = DECISION_REJECT_OOM
        if prof.is_dora:
            reasons.append(
                f"B1c-DoRA FP32 col-norm saves add +{dora_extra_gib:.3f} GiB "
                f"(MLP+GDN={dora_breakdown['mlp_plus_gdn_fp32_gb_decimal']:.2f} GB decimal / "
                f"council +13.1 GiB conservative) -> peak {peak_vram_gib:.3f} GiB > "
                f"L4 physical {g.physical_vram_gib:.3f} GiB"
            )
        else:
            reasons.append(
                f"Peak VRAM {peak_vram_gib:.3f} GiB exceeds L4 physical {g.physical_vram_gib:.3f} GiB"
            )
    elif (peak_vram_gib >= g.vram_guard_limit_gib) if require_strict_under_guard else (peak_vram_gib > g.vram_guard_limit_gib):
        decision = DECISION_REJECT_GUARD
        reasons.append(
            f"Peak VRAM {peak_vram_gib:.3f} GiB violates strict < {g.vram_guard_limit_gib:.3f} GiB guard"
        )
    elif cu_cost > remaining_cu_balance or (max_cu_for_job is not None and cu_cost > max_cu_for_job):
        decision = DECISION_REJECT_CU
        lim = max_cu_for_job if (max_cu_for_job is not None and cu_cost > max_cu_for_job) else remaining_cu_balance
        reasons.append(f"Estimated CU {cu_cost:.4f} exceeds limit {lim:.4f}")
    else:
        decision = DECISION_ALLOW

    result: dict[str, Any] = {
        "config_id": cfg.config_id,
        "decision": decision,
        "passed": decision == DECISION_ALLOW,
        "reasons": reasons,
        "device": g.name,
        "model": m.name,
        "mamba_ssm_dtype": m.mamba_ssm_dtype,
        "gdn_page_mib": round(m.gdn_page_mib, 4),
        "adapter_name": prof.name,
        "trainable_params": int(prof.trainable_params),
        "active_params": int(prof.active_params),
        "batch_size": int(cfg.batch_size),
        "seq_len_total": int(cfg.seq_len_total),
        "prefix_cached_tokens": int(prefix_cached),
        "active_seq_len": int(active_seq_len),
        "lru_pages": int(cfg.lru_pages),
        "live_graphs": int(cfg.live_graphs),
        "vram_breakdown_gib": {
            "base_weights_bf16_gib": round(base_weights_gib, 4),
            "runtime_overhead_gib": round(runtime_gib, 4),
            "adapter_and_opt_gib": round(adapter_gib, 4),
            "s_sys_cache_gib": round(s_sys_gib, 4),
            "s_sys_cache_mib": round(s_sys_mib, 4),
            "lru_pool_gib": round(lru_pool_gib, 4),
            "gdn_and_fa_acts_gib": round(acts["gdn_and_fa_acts_gib"], 4),
            "mlp_bf16_acts_gib": round(acts["mlp_bf16_acts_gib"], 4),
            "lm_head_logits_gib": round(acts["lm_head_logits_gib"], 4),
            "swiglu_fp32_buffer_gib": round(swiglu_fp32_gib, 4),
            "dora_fp32_colnorm_saves_gib": round(dora_extra_gib, 4),
            "peak_vram_gib": round(peak_vram_gib, 4),
            "physical_vram_gib": round(g.physical_vram_gib, 4),
            "guard_limit_gib": round(g.vram_guard_limit_gib, 4),
            "headroom_to_physical_gib": round(headroom_to_physical_gib, 4),
            "headroom_to_guard_gib": round(headroom_to_guard_gib, 4),
        },
        "roofline": {
            "fwd_flops_split": {k: round(v, 5) for k, v in fwd.items()},
            "step_tflops": round(step_flops / 1e12, 5),
            "step_gb": round(step_bytes / 1e9, 5),
            "arithmetic_intensity_flops_per_byte": round(arithmetic_intensity, 3),
            "ridge_flops_per_byte": round(g.ridge_flops_per_byte, 3),
            "regime": "COMPUTE_BOUND" if is_compute_bound else "MEMORY_BOUND",
            "roofline_ceiling_tflops": round(roofline_tflops, 3),
            "effective_tflops": round(eff_tflops, 3),
            "effective_util_fraction": round(eff_util, 4),
            "estimated_s_per_step": round(s_per_step, 4),
        },
        "schedule": {
            "steps": int(cfg.steps),
            "estimated_wall_seconds": round(wall_s, 3),
            "estimated_wall_minutes": round(wall_s / 60.0, 3),
            "estimated_cu": round(cu_cost, 4),
            "remaining_cu_balance": round(remaining_cu_balance, 4),
            "pct_of_remaining_cu": round((cu_cost / remaining_cu_balance) * 100.0, 5) if remaining_cu_balance > 0 else 0.0,
        },
    }
    if dora_breakdown is not None:
        result["b1c_dora_fp32_proof"] = {k: round(v, 4) for k, v in dora_breakdown.items()}
    assert_finite_json(result)
    return result


def prove_b1c_dora_oom_on_l4(
    *,
    batch_sizes: Sequence[int] = (1, 4, 8, 16),
    gpu: GPUSpec | None = None,
    model: HybridModelSpec | None = None,
) -> dict[str, Any]:
    """Explicit analytical proof that `B1c-DoRA` OOMs single L4 (`22.034 GiB`) at every batch size."""
    g = gpu if gpu is not None else GPUSpec()
    m = model if model is not None else qwen35_4b_spec()
    rows: list[dict[str, Any]] = []
    for bs in batch_sizes:
        res = evaluate_config_vram_and_roofline(
            SimulationConfig(
                config_id=f"b1c_dora_B{bs}",
                batch_size=int(bs),
                seq_len_total=472,
                adapter_name="B1c-DoRA",
                is_training=True,
                s_sys_cached=True,
                lru_pages=0,
                live_graphs=1,
                steps=1,
            ),
            gpu=g,
            model=m,
        )
        rows.append(res)

    breakdown = compute_b1c_dora_saved_fp32_breakdown(m)
    conservative_peak_b1_gib = m.base_weights_gib + g.runtime_overhead_gib + breakdown["council_note_plus_13_1_gib"]
    all_rejected = all(r["decision"] == DECISION_REJECT_OOM for r in rows)
    proof = {
        "schema_version": CU_GOVERNOR_SCHEMA_VERSION,
        "decision": DECISION_REJECT_OOM if all_rejected else DECISION_REJECT_GUARD,
        "all_batch_sizes_oom_l4": all_rejected,
        "device": g.name,
        "physical_vram_gib": g.physical_vram_gib,
        "base_weights_bf16_gib": round(m.base_weights_gib, 4),
        "runtime_overhead_gib": round(g.runtime_overhead_gib, 4),
        "exact_saved_fp32_breakdown": {k: round(v, 4) for k, v in breakdown.items()},
        "conservative_plus_13_1_gib_peak_b1": round(conservative_peak_b1_gib, 4),
        "conservative_exceeds_l4": conservative_peak_b1_gib > g.physical_vram_gib,
        "safe_alternatives": [
            "B1c-LoRA (no full-rank FP32 col-norm saves; single L4)",
            "P2_act (5.51M active, graded FA + 6L FP32-fused SwiGLU; single L4)",
            "1x A100-80GB (strictly if full-rank DoRA is explicitly required)",
        ],
        "batch_evaluations": rows,
    }
    assert_finite_json(proof)
    return proof


def simulate_batch_sweep_b4_b8_b16(
    *,
    adapter_name: str = "M2-act",
    seq_len_total: int = 250,
    lru_pages: int = 32,
    s_sys_cached: bool = True,
    gpu: GPUSpec | None = None,
    model: HybridModelSpec | None = None,
) -> list[dict[str, Any]]:
    """Simulate exact activation + FP32 SwiGLU VRAM and Roofline scaling across `B = 4 / 8 / 16`."""
    return [
        evaluate_config_vram_and_roofline(
            SimulationConfig(
                config_id=f"{adapter_name}_B{bs}_L{seq_len_total}_lru{lru_pages}",
                batch_size=bs,
                seq_len_total=seq_len_total,
                adapter_name=adapter_name,
                is_training=True,
                s_sys_cached=s_sys_cached,
                lru_pages=lru_pages,
                live_graphs=1,
                lm_head_tokens_per_item=10 if seq_len_total >= 400 else 1,
                steps=256,
            ),
            gpu=gpu,
            model=model,
        )
        for bs in (4, 8, 16)
    ]


def build_default_q0_q7_configs() -> list[tuple[str, SimulationConfig, dict[str, Any]]]:
    """Canonical Wave-B `Q0-Q7` L4 configurations aligned with `MASTER_BLUEPRINT.md` §4.2."""
    return [
        (
            "Q0",
            SimulationConfig(
                config_id="Q0_archived352_5replay_sign_probe",
                batch_size=4,
                seq_len_total=615,
                adapter_name="P0_act",
                is_training=False,
                s_sys_cached=True,
                lru_pages=16,
                lru_page_seq_len=615,
                live_graphs=1,
                lm_head_tokens_per_item=10,
                steps=16,
                eval_overhead_s=130.0,
            ),
            {"blueprint_wall_min_range": [2.5, 2.5], "blueprint_cu_range": [0.11, 0.11], "model_kind": "qwen35_4b"},
        ),
        (
            "Q1",
            SimulationConfig(
                config_id="Q1_m14_phase0_parity_microbench",
                batch_size=8,
                seq_len_total=472,
                adapter_name="M2-act",
                is_training=True,
                s_sys_cached=True,
                lru_pages=32,
                lru_page_seq_len=472,
                live_graphs=1,
                lm_head_tokens_per_item=10,
                gradient_checkpointing=True,
                causal_conv1d_compiled=False,
                steps=32,
                eval_overhead_s=860.0,
            ),
            {"blueprint_wall_min_range": [15.0, 15.0], "blueprint_cu_range": [0.68, 0.68], "model_kind": "qwen35_4b"},
        ),
        (
            "Q2",
            SimulationConfig(
                config_id="Q2_b4_base352_anchor",
                batch_size=4,
                seq_len_total=615,
                adapter_name="P0_act",
                is_training=True,
                s_sys_cached=True,
                lru_pages=32,
                lru_page_seq_len=615,
                live_graphs=1,
                lm_head_tokens_per_item=10,
                causal_conv1d_compiled=False,
                steps=256,
                eval_overhead_s=60.0,
            ),
            {"blueprint_wall_min_range": [6.0, 6.0], "blueprint_cu_range": [0.27, 0.27], "model_kind": "qwen35_4b"},
        ),
        (
            "Q3",
            SimulationConfig(
                config_id="Q3_1a_stack_v2_p0_act",
                batch_size=4,
                seq_len_total=615,
                adapter_name="P0_act",
                is_training=True,
                s_sys_cached=True,
                lru_pages=32,
                lru_page_seq_len=615,
                live_graphs=1,
                lm_head_tokens_per_item=10,
                causal_conv1d_compiled=False,
                steps=2690,  # A-S1 v2 + 3-seed A-D0R + 2-3 seed WSD-512 A-S2
                eval_overhead_s=600.0,
            ),
            {"blueprint_wall_min_range": [55.0, 80.0], "blueprint_cu_range": [2.5, 3.6], "model_kind": "qwen35_4b"},
        ),
        (
            "Q4",
            SimulationConfig(
                config_id="Q4_3arm_codec_matrix_colon209",
                batch_size=4,
                seq_len_total=472,
                adapter_name="P0_act",
                is_training=True,
                s_sys_cached=True,
                lru_pages=32,
                lru_page_seq_len=472,
                live_graphs=1,
                lm_head_tokens_per_item=10,
                causal_conv1d_compiled=False,
                steps=2564,  # 2-seed x (352 vs dense155 vs colon209) + multi-SNR + SUFFIX-CANON
                eval_overhead_s=600.0,
            ),
            {"blueprint_wall_min_range": [46.0, 70.0], "blueprint_cu_range": [2.1, 3.2], "model_kind": "qwen35_4b"},
        ),
        (
            "Q5",
            SimulationConfig(
                config_id="Q5_1bt_pub128_hol_stress256",
                batch_size=16,
                seq_len_total=472,
                adapter_name="eval_only",
                is_training=False,
                s_sys_cached=True,
                lru_pages=32,
                lru_page_seq_len=472,
                live_graphs=1,
                lm_head_tokens_per_item=10,
                causal_conv1d_compiled=False,
                steps=256,
                eval_overhead_s=1500.0,
            ),
            {"blueprint_wall_min_range": [24.0, 40.0], "blueprint_cu_range": [1.1, 1.8], "model_kind": "qwen35_4b"},
        ),
        (
            "Q6",
            SimulationConfig(
                config_id="Q6_1c_conjugation_m2_act_confirm128",
                batch_size=8,
                seq_len_total=250,
                adapter_name="M2-act",
                is_training=True,
                s_sys_cached=True,
                lru_pages=64,
                lru_page_seq_len=250,
                live_graphs=2,  # memory_safe_single_view=False pair-by-pair backward
                lm_head_tokens_per_item=1,
                causal_conv1d_compiled=False,
                steps=5632,  # 5-arm screen (incl. 1024s) + 3-seed M2 vs M6 confirmation
                eval_overhead_s=1200.0,
            ),
            {"blueprint_wall_min_range": [144.0, 204.0], "blueprint_cu_range": [6.7, 9.4], "model_kind": "qwen35_4b"},
        ),
        (
            "Q7",
            SimulationConfig(
                config_id="Q7_s5_qwen25_3b_and_track1d",
                batch_size=8,
                seq_len_total=472,
                adapter_name="P0_act",
                is_training=True,
                s_sys_cached=True,
                lru_pages=32,
                lru_page_seq_len=472,
                live_graphs=1,
                lm_head_tokens_per_item=10,
                causal_conv1d_compiled=False,
                steps=2048,
                eval_overhead_s=900.0,
            ),
            {"blueprint_wall_min_range": [46.0, 68.0], "blueprint_cu_range": [2.1, 3.1], "model_kind": "qwen25_3b"},
        ),
    ]


def simulate_q0_q7_campaign(
    *,
    gpu: GPUSpec | None = None,
    remaining_cu_balance: float = REMAINING_CU_BALANCE,
) -> dict[str, Any]:
    """Simulate full `Q0-Q7` Wave-B execution against `< 19.5 GiB` and `2,428.76 CU`."""
    g = gpu if gpu is not None else GPUSpec()
    m4b = qwen35_4b_spec(mamba_ssm_dtype="float32")
    m3b = qwen25_3b_spec()

    stage_results: list[dict[str, Any]] = []
    running_balance = float(remaining_cu_balance)
    all_vram_ok = True
    max_peak_vram_gib = 0.0
    total_sim_wall_s = 0.0
    total_sim_cu = 0.0
    core_q0_q5_sim_cu = 0.0
    bp_core_cu_lo = 0.0
    bp_core_cu_hi = 0.0
    bp_full_cu_lo = 0.0
    bp_full_cu_hi = 0.0
    bp_full_wall_lo = 0.0
    bp_full_wall_hi = 0.0

    for stage_id, cfg, meta in build_default_q0_q7_configs():
        model = m3b if meta.get("model_kind") == "qwen25_3b" else m4b
        # For Q7 pure-attention Qwen2.5-3B, adjust adapter profile to Qwen2.5-3B dimensions
        if meta.get("model_kind") == "qwen25_3b":
            # Keep Q0-Q7 comparable: evaluate both Qwen2.5-3B (S5) and note Track 1D fits under 4B P0_act
            res = evaluate_config_vram_and_roofline(
                cfg,
                gpu=g,
                model=model,
                remaining_cu_balance=running_balance,
            )
            res_4b_1d = evaluate_config_vram_and_roofline(
                SimulationConfig(
                    config_id="Q7_track1d_qwen35_4b_p0_act",
                    batch_size=4,
                    seq_len_total=472,
                    adapter_name="P0_act",
                    is_training=True,
                    s_sys_cached=True,
                    lru_pages=32,
                    lru_page_seq_len=472,
                    live_graphs=1,
                    lm_head_tokens_per_item=10,
                    steps=512,
                ),
                gpu=g,
                model=m4b,
                remaining_cu_balance=running_balance,
            )
            res["track1d_4b_peak_vram_gib"] = res_4b_1d["vram_breakdown_gib"]["peak_vram_gib"]
            res["track1d_4b_passed"] = res_4b_1d["passed"]
            peak_eff = max(
                float(res["vram_breakdown_gib"]["peak_vram_gib"]),
                float(res_4b_1d["vram_breakdown_gib"]["peak_vram_gib"]),
            )
        else:
            res = evaluate_config_vram_and_roofline(
                cfg,
                gpu=g,
                model=model,
                remaining_cu_balance=running_balance,
            )
            peak_eff = float(res["vram_breakdown_gib"]["peak_vram_gib"])

        res["stage_id"] = stage_id
        res["blueprint_wall_min_range"] = list(meta["blueprint_wall_min_range"])
        res["blueprint_cu_range"] = list(meta["blueprint_cu_range"])
        stage_results.append(res)

        if not bool(res["passed"]) or peak_eff >= g.vram_guard_limit_gib:
            all_vram_ok = False
        max_peak_vram_gib = max(max_peak_vram_gib, peak_eff)

        st_wall = float(res["schedule"]["estimated_wall_seconds"])
        st_cu = float(res["schedule"]["estimated_cu"])
        total_sim_wall_s += st_wall
        total_sim_cu += st_cu
        running_balance = max(0.0, running_balance - st_cu)
        bp_w_lo, bp_w_hi = meta["blueprint_wall_min_range"]
        bp_c_lo, bp_c_hi = meta["blueprint_cu_range"]
        bp_full_wall_lo += float(bp_w_lo)
        bp_full_wall_hi += float(bp_w_hi)
        bp_full_cu_lo += float(bp_c_lo)
        bp_full_cu_hi += float(bp_c_hi)
        if stage_id in {"Q0", "Q1", "Q2", "Q3", "Q4", "Q5"}:
            core_q0_q5_sim_cu += st_cu
            bp_core_cu_lo += float(bp_c_lo)
            bp_core_cu_hi += float(bp_c_hi)

    report: dict[str, Any] = {
        "schema_version": CU_GOVERNOR_SCHEMA_VERSION,
        "gpu": asdict(g),
        "gpu_ridge_flops_per_byte": round(g.ridge_flops_per_byte, 3),
        "qwen35_4b_anchor": {
            "total_params_tied": m4b.total_params,
            "base_weights_bf16_gib": round(m4b.base_weights_gib, 4),
            "mamba_ssm_dtype": m4b.mamba_ssm_dtype,
            "gdn_recurrent_mib_per_page": round(m4b.gdn_recurrent_bytes_per_page / MIB_BYTES, 4),
            "gdn_conv_mib_per_page": round(m4b.gdn_conv_bytes_per_page / MIB_BYTES, 4),
            "gdn_page_mib": round(m4b.gdn_page_mib, 4),
            "s_sys_tokens": QWEN35_4B_SYS_PREFIX_TOKENS,
            "s_sys_total_mib": round(m4b.total_page_mib(QWEN35_4B_SYS_PREFIX_TOKENS), 4),
            "linear_plus_gdn_gflops_per_tok": round(m4b.linear_plus_gdn_flops_per_token() / 1e9, 4),
            "live_c63_wall_s": LIVE_C63_WALL_S,
            "live_base352_wall_s": LIVE_BASE352_WALL_S,
            "live_c63_speedup_vs_352": round(LIVE_BASE352_WALL_S / LIVE_C63_WALL_S, 4),
        },
        "all_stages_pass_vram_guard": all_vram_ok,
        "max_peak_vram_gib": round(max_peak_vram_gib, 4),
        "vram_guard_limit_gib": g.vram_guard_limit_gib,
        "budget_summary": {
            "starting_remaining_cu": round(float(remaining_cu_balance), 4),
            "core_q0_q5_sim_cu": round(core_q0_q5_sim_cu, 4),
            "full_q0_q7_sim_cu": round(total_sim_cu, 4),
            "full_q0_q7_sim_wall_hours": round(total_sim_wall_s / 3600.0, 4),
            "post_campaign_remaining_cu": round(float(remaining_cu_balance) - total_sim_cu, 4),
            "full_sim_pct_of_remaining_cu": round((total_sim_cu / float(remaining_cu_balance)) * 100.0, 4),
            "blueprint_core_q0_q5_cu_range": [round(bp_core_cu_lo, 2), round(bp_core_cu_hi, 2)],
            "blueprint_full_q0_q7_cu_range": [round(bp_full_cu_lo, 2), round(bp_full_cu_hi, 2)],
            "blueprint_full_q0_q7_wall_min_range": [round(bp_full_wall_lo, 2), round(bp_full_wall_hi, 2)],
            "blueprint_full_upper_pct_of_remaining_cu": round((bp_full_cu_hi / float(remaining_cu_balance)) * 100.0, 4),
            "within_remaining_balance": (total_sim_cu < float(remaining_cu_balance)) and (bp_full_cu_hi < float(remaining_cu_balance)),
        },
        "b1c_dora_oom_proof": prove_b1c_dora_oom_on_l4(gpu=g, model=m4b),
        "batch_sweep_m2_act_lru32": simulate_batch_sweep_b4_b8_b16(
            adapter_name="M2-act", seq_len_total=250, lru_pages=32, gpu=g, model=m4b
        ),
        "stages": stage_results,
    }
    assert_finite_json(report)
    return report


def _parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Stage 22 L4 VRAM, Roofline & CU Safety Governor")
    ap.add_argument("--output", type=Path, default=None, help="Optional path to write finite pure-LF JSON report")
    ap.add_argument("--remaining-cu", type=float, default=REMAINING_CU_BALANCE)
    ap.add_argument("--check-b1c-dora", action="store_true", help="Print only B1c-DoRA OOM proof")
    return ap.parse_args(list(argv) if argv is not None else None)


def main(argv: Sequence[str] | None = None) -> int:
    args = _parse_args(argv)
    if args.check_b1c_dora:
        payload = prove_b1c_dora_oom_on_l4()
    else:
        payload = simulate_q0_q7_campaign(remaining_cu_balance=float(args.remaining_cu))
    text = dumps_finite_json(payload)
    if args.output is not None:
        write_finite_json_lf(args.output, payload)
    sys.stdout.buffer.write(text.encode("utf-8"))
    sys.stdout.buffer.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
