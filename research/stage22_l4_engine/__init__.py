"""Stage 22 M14 Parity-Gated L4 Acceleration Engine & Wave-B Driver (`stage22_l4_engine`).

Implements strictly additive, fail-closed wrappers and drivers beside frozen
`research/stage20_rcg_rnd/lora_cache_s20.py` (never editing frozen historical files):
- `l4_accel_primitives`: backend tuple locking, `ActiveOnlyQProjLoRA` (`P0_act`),
  `FP32FusedSwiGLULoRA`, keyed 128-bit SplitMix/AR-mul cache eviction digest (zero plain XOR),
  `frozen_weights_sha256`, `ImmutablePrefixKVCache`, `build_right_padded_batch`, and
  `fast_grad_norm_and_fused_adamw`.
- `parity_microbench`: Phase-0 parity verification suite (`--mock` CPU and real CUDA L4).
- `wave_b_l4_plan`: resumable, fail-closed Wave-B Q0-Q7 execution manifest & validator.
"""
from __future__ import annotations

S22_L4_ENGINE_SPEC_ID: str = "EMFF-S22-L4-ENGINE-V1"

# Locked hardware & memory constants (Qwen3.5-4B on single NVIDIA L4, config.json mamba_ssm_dtype=float32)
S22_L4_DEVICE_VRAM_GIB: float = 22.034
S22_L4_VRAM_LIMIT_GIB: float = 19.5
S22_L4_CU_PER_HOUR: float = 2.73

S22_L4_NUM_GDN_LAYERS: int = 24
S22_L4_NUM_FULL_ATTN_LAYERS: int = 8
S22_L4_GDN_RECURRENT_MIB_PER_PAGE: float = 48.00
S22_L4_GDN_CONV_MIB_PER_PAGE: float = 1.50
S22_L4_GDN_PAGE_MIB: float = 49.50  # 48.00 MiB FP32 recurrent + 1.50 MiB BF16 conv (NOT 25.50 MiB)
S22_L4_GDN_PAGE_BYTES: int = 51_904_512  # 49.50 * 1024 * 1024 exact

# Locked parity & audit thresholds (Disputes D2, D4, Ruling H6)
S22_L4_RSLORA_NUMERATOR: float = 4.0  # scaling = 4.0 / sqrt(r), NOT 16.0 / sqrt(r)
S22_L4_BYPASS_MAX_ABS: float = 0.0
S22_L4_FP32_MAX_ABS_LOGIT: float = 1e-4
S22_L4_FP32_MIN_COS: float = 0.99999
S22_L4_BF16_MAX_ABS_LOGIT: float = 0.125
S22_L4_BF16_LARGE_LOGIT_THRESH: float = 24.0
S22_L4_BF16_LARGE_MAX_ABS_LOGIT: float = 0.25
S22_L4_BF16_MAX_ARGMAX_FLIPS: int = 0
S22_L4_TRAIN_GRAD_MIN_COS: float = 0.9999
S22_L4_FULL_SHA_MAX_SECONDS: float = 45.0
S22_L4_CAUSAL_CONV1D_TIMEOUT_S: float = 300.0  # 5-minute time-box

# Active-only q_proj savings on 8-layer Qwen3.5-4B at r=16 (FP32)
S22_L4_P0_ACT_SAVED_PARAMS: int = 524_288
S22_L4_P0_ACT_SAVED_WEIGHT_MIB: float = 2.00
S22_L4_P0_ACT_SAVED_ADAM_MIB: float = 4.00
S22_L4_P0_ACT_SAVED_WEIGHT_PLUS_ADAM_MIB: float = 6.00  # Param + AdamW m/v
S22_L4_P0_ACT_SAVED_WITH_GRAD_MIB: float = 8.00  # Param + grad + AdamW m/v

# Throughput targets (Phase-0 gate)
S22_L4_ARROW209_MAX_S_PER_STEP: float = 1.3
S22_L4_TRACK1C_MAX_S_PER_STEP: float = 1.5
S22_L4_1BT_N64_MAX_SECONDS: float = 360.0

__all__ = [
    "S22_L4_1BT_N64_MAX_SECONDS",
    "S22_L4_ARROW209_MAX_S_PER_STEP",
    "S22_L4_BF16_LARGE_LOGIT_THRESH",
    "S22_L4_BF16_LARGE_MAX_ABS_LOGIT",
    "S22_L4_BF16_MAX_ABS_LOGIT",
    "S22_L4_BF16_MAX_ARGMAX_FLIPS",
    "S22_L4_BYPASS_MAX_ABS",
    "S22_L4_CAUSAL_CONV1D_TIMEOUT_S",
    "S22_L4_CU_PER_HOUR",
    "S22_L4_DEVICE_VRAM_GIB",
    "S22_L4_ENGINE_SPEC_ID",
    "S22_L4_FP32_MAX_ABS_LOGIT",
    "S22_L4_FP32_MIN_COS",
    "S22_L4_FULL_SHA_MAX_SECONDS",
    "S22_L4_GDN_CONV_MIB_PER_PAGE",
    "S22_L4_GDN_PAGE_BYTES",
    "S22_L4_GDN_PAGE_MIB",
    "S22_L4_GDN_RECURRENT_MIB_PER_PAGE",
    "S22_L4_NUM_FULL_ATTN_LAYERS",
    "S22_L4_NUM_GDN_LAYERS",
    "S22_L4_P0_ACT_SAVED_ADAM_MIB",
    "S22_L4_P0_ACT_SAVED_PARAMS",
    "S22_L4_P0_ACT_SAVED_WEIGHT_MIB",
    "S22_L4_P0_ACT_SAVED_WEIGHT_PLUS_ADAM_MIB",
    "S22_L4_P0_ACT_SAVED_WITH_GRAD_MIB",
    "S22_L4_RSLORA_NUMERATOR",
    "S22_L4_TRACK1C_MAX_S_PER_STEP",
    "S22_L4_TRAIN_GRAD_MIN_COS",
    "S22_L4_VRAM_LIMIT_GIB",
]
