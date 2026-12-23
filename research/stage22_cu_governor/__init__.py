"""Stage 22 Wave-B NVIDIA L4 VRAM, Roofline & CU Safety Governor (`stage22_cu_governor`).

Pure-stdlib analytical memory/throughput/CU governor and dependency-injected Colab session
watchdog library engineered strictly for `research/stage22_cu_governor/`:
- `l4_vram_and_cu_model`: exact analytical model for single NVIDIA L4 (`22.034 GiB`,
  `121 TFLOPS` BF16, `300 GB/s`, `2.73 CU/hr`) running `Qwen3.5-4B` (`mamba_ssm_dtype='float32'`
  -> `49.50 MiB/page`, `S_sys` = `55.34 MiB`, `B=4/8/16` activations, FP32-fused SwiGLU buffer),
  explicit `B1c-DoRA` OOM rejection proof (`REJECT_OOM_GUARD`), and full `Q0-Q7` wall-time,
  VRAM (`< 19.5 GiB` guard), and CU balance (`2,428.76 CU`) simulation.
- `colab_session_watchdog`: reusable dependency-injected watchdog implementing `_kernel_probe`
  health checks, `conn_lost` auto-restart, idle-GPU auto-stop guard, and fail-closed
  `gpu_release_receipt.json` verification (`Active assignments: 0` & `0.00/hr`).
"""
from __future__ import annotations

CU_GOVERNOR_SCHEMA_VERSION: str = "EMFF-S22-CU-GOVERNOR-V1"

# Locked NVIDIA L4 hardware constants
L4_DEVICE_NAME: str = "NVIDIA L4"
L4_PHYSICAL_VRAM_GIB: float = 22.034
L4_VRAM_GUARD_LIMIT_GIB: float = 19.5
L4_PEAK_BF16_TFLOPS: float = 121.0
L4_BANDWIDTH_GB_S: float = 300.0
L4_RIDGE_FLOPS_PER_BYTE: float = (L4_PEAK_BF16_TFLOPS * 1e12) / (L4_BANDWIDTH_GB_S * 1e9)
L4_CU_PER_HOUR: float = 2.73
REMAINING_CU_BALANCE: float = 2428.76

# Qwen3.5-4B exact locked architecture constants (config.json mamba_ssm_dtype='float32')
QWEN35_4B_HIDDEN_SIZE: int = 2560
QWEN35_4B_INTERMEDIATE_SIZE: int = 9216
QWEN35_4B_VOCAB_SIZE: int = 248320
QWEN35_4B_NUM_LAYERS: int = 32
QWEN35_4B_NUM_GDN_LAYERS: int = 24
QWEN35_4B_NUM_FA_LAYERS: int = 8
QWEN35_4B_NUM_Q_HEADS: int = 16
QWEN35_4B_NUM_KV_HEADS: int = 4
QWEN35_4B_HEAD_DIM: int = 256
QWEN35_4B_GDN_NUM_K_HEADS: int = 16
QWEN35_4B_GDN_NUM_V_HEADS: int = 32
QWEN35_4B_GDN_K_HEAD_DIM: int = 128
QWEN35_4B_GDN_V_HEAD_DIM: int = 128
QWEN35_4B_GDN_CONV_KERNEL: int = 4
QWEN35_4B_SYS_PREFIX_TOKENS: int = 187

# Exact cache footprints
QWEN35_4B_GDN_RECURRENT_MIB_PER_PAGE: float = 48.00
QWEN35_4B_GDN_CONV_MIB_PER_PAGE: float = 1.50
QWEN35_4B_GDN_PAGE_MIB: float = 49.50
QWEN35_4B_GDN_PAGE_BYTES: int = 51_904_512
QWEN35_4B_S_SYS_TOTAL_MIB: float = 55.34375  # 49.50 MiB GDN + 5.84375 MiB FA KV (187 tok)

# Decisions emitted by the governor
DECISION_ALLOW: str = "ALLOW"
DECISION_REJECT_GUARD: str = "REJECT_VRAM_GUARD_19_5_GIB"
DECISION_REJECT_OOM: str = "REJECT_OOM_GUARD"
DECISION_REJECT_CU: str = "REJECT_CU_BUDGET"

__all__ = [
    "CU_GOVERNOR_SCHEMA_VERSION",
    "DECISION_ALLOW",
    "DECISION_REJECT_CU",
    "DECISION_REJECT_GUARD",
    "DECISION_REJECT_OOM",
    "L4_BANDWIDTH_GB_S",
    "L4_CU_PER_HOUR",
    "L4_DEVICE_NAME",
    "L4_PEAK_BF16_TFLOPS",
    "L4_PHYSICAL_VRAM_GIB",
    "L4_RIDGE_FLOPS_PER_BYTE",
    "L4_VRAM_GUARD_LIMIT_GIB",
    "QWEN35_4B_GDN_CONV_KERNEL",
    "QWEN35_4B_GDN_CONV_MIB_PER_PAGE",
    "QWEN35_4B_GDN_K_HEAD_DIM",
    "QWEN35_4B_GDN_NUM_K_HEADS",
    "QWEN35_4B_GDN_NUM_V_HEADS",
    "QWEN35_4B_GDN_PAGE_BYTES",
    "QWEN35_4B_GDN_PAGE_MIB",
    "QWEN35_4B_GDN_RECURRENT_MIB_PER_PAGE",
    "QWEN35_4B_GDN_V_HEAD_DIM",
    "QWEN35_4B_HEAD_DIM",
    "QWEN35_4B_HIDDEN_SIZE",
    "QWEN35_4B_INTERMEDIATE_SIZE",
    "QWEN35_4B_NUM_FA_LAYERS",
    "QWEN35_4B_NUM_GDN_LAYERS",
    "QWEN35_4B_NUM_KV_HEADS",
    "QWEN35_4B_NUM_LAYERS",
    "QWEN35_4B_NUM_Q_HEADS",
    "QWEN35_4B_S_SYS_TOTAL_MIB",
    "QWEN35_4B_VOCAB_SIZE",
    "REMAINING_CU_BALANCE",
]
