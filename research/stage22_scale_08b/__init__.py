"""Stage 22 P2-1 Controlled Scale & Depth-vs-Scale Ablation Harness (`stage22_scale_08b`).

Implements exact parameter-matched capacity escalation configs and conditional execution
harness for Track 1A (`Qwen3.5-4B` Rungs 0-3 + `Qwen3.5-0.8B` Rung 4 `B1a` vs family-baseline
FA LoRA, explicitly blocking L4 `B1c-DoRA` OOM), directly reusing `stage22_host_1a_v2` and
`stage22_l4_engine` without modifying any frozen historical directory.
"""
from __future__ import annotations

SCALE_08B_SPEC_ID: str = "EMFF-S22-P2-1-SCALE-LADDER-V1"
SCALE_08B_DOMAIN_PREFIX: str = "EMFF_STAGE22_SCALE_08B_V1"

# Trigger rule: P2-1 runs ONLY if P0_act + winning signed codec scores < 60/64 on A-S2
P0_ACT_TRIGGER_THRESH: int = 60
P0_ACT_TRIGGER_DENOM: int = 64
E3_MAX_REL_PARAM_DIFF: float = 0.001  # 0.1% exact param-matching gate (actual E3a vs E3b = 0.0735%)

# Locked rsLoRA numerator (Ruling H6: scaling = 4.0 / sqrt(r), NEVER 16.0 / sqrt(r))
SCALE_08B_RSLORA_NUMERATOR: float = 4.0

# Exact verified parameter counts (Qwen3.5-4B & Qwen3.5-0.8B)
P0_ACT_4B_ACTIVE_PARAMS: int = 2_621_440
P0_NOM_4B_PARAMS: int = 3_145_728
RUNG1_QGATE_4B_ACTIVE_PARAMS: int = 3_145_728
E3A_GDN_4B_ACTIVE_PARAMS: int = 2_787_328
E3B_FA18_4B_ACTIVE_PARAMS: int = 2_785_280
P2_ACT_4B_FA_PARAMS: int = 4_096_000
P2_ACT_4B_MLP_PARAMS: int = 1_413_120
P2_ACT_4B_ACTIVE_PARAMS: int = 5_509_120
P2_QGATE_EARLY_4B_ACTIVE_PARAMS: int = 6_164_480
P2_QGATE_ALL_4B_ACTIVE_PARAMS: int = 6_328_320
FA8_ACT_R30_4B_ACTIVE_PARAMS: int = 4_915_200
FA8_QGATE_R30_4B_ACTIVE_PARAMS: int = 5_898_240
B1A_4B_NOMINAL_PARAMS: int = 21_233_664
FA8_QGATE_R108_4B_NOMINAL_PARAMS: int = 21_233_664

QWEN08B_FA6_NOMINAL_PARAMS: int = 1_081_344
QWEN08B_FA6_ACT_PARAMS: int = 884_736
QWEN08B_MLP24_PARAMS: int = 5_308_416
QWEN08B_B1A_NOMINAL_PARAMS: int = 6_389_760
QWEN08B_B1A_ACT_PARAMS: int = 6_193_152

# L4 hardware guardrails (B1c-DoRA adds ~13.1 GiB FP32 col-norm autograd tensors -> OOM on 22.034 GiB L4)
B1C_DORA_EXTRA_AUTOGRAD_GIB: float = 13.1
B1C_DORA_MIN_VRAM_GIB: float = 40.0

__all__ = [
    "B1A_4B_NOMINAL_PARAMS",
    "B1C_DORA_EXTRA_AUTOGRAD_GIB",
    "B1C_DORA_MIN_VRAM_GIB",
    "E3A_GDN_4B_ACTIVE_PARAMS",
    "E3B_FA18_4B_ACTIVE_PARAMS",
    "E3_MAX_REL_PARAM_DIFF",
    "FA8_ACT_R30_4B_ACTIVE_PARAMS",
    "FA8_QGATE_R108_4B_NOMINAL_PARAMS",
    "FA8_QGATE_R30_4B_ACTIVE_PARAMS",
    "P0_ACT_4B_ACTIVE_PARAMS",
    "P0_ACT_TRIGGER_DENOM",
    "P0_ACT_TRIGGER_THRESH",
    "P0_NOM_4B_PARAMS",
    "P2_ACT_4B_ACTIVE_PARAMS",
    "P2_ACT_4B_FA_PARAMS",
    "P2_ACT_4B_MLP_PARAMS",
    "P2_QGATE_ALL_4B_ACTIVE_PARAMS",
    "P2_QGATE_EARLY_4B_ACTIVE_PARAMS",
    "QWEN08B_B1A_ACT_PARAMS",
    "QWEN08B_B1A_NOMINAL_PARAMS",
    "QWEN08B_FA6_ACT_PARAMS",
    "QWEN08B_FA6_NOMINAL_PARAMS",
    "QWEN08B_MLP24_PARAMS",
    "RUNG1_QGATE_4B_ACTIVE_PARAMS",
    "SCALE_08B_DOMAIN_PREFIX",
    "SCALE_08B_RSLORA_NUMERATOR",
    "SCALE_08B_SPEC_ID",
]
