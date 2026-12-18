"""Stage 22A (`stage22_host_1a`): B-Struct 100% Teacher-Forcing Curriculum, Field Diagnostics & BPE Audit.

Implements Astra 6.3 Max Audit Sections 2-5 on top of the frozen host contract
(`Qwen/Qwen3.5-4B @ 851bf6e8`, `enable_thinking=False`, 8-layer full-attention FP32 LoRA
with `q_proj` gate isolation, `int16/2048` ADC, bit-exact C4 `rot_q4`, prompt-blind `B0_phys`,
canonical ascending-start addressing, constant `352`-token table for Round 1 GPU, dual oracles O1+O2).

Key Stage 22A changes relative to Stage 20A:
- New disjoint public domain prefix: `EMFF_STAGE22_HOST_1A_V1`.
- STRICT 100% Teacher-Forcing training (`teacher_forcing=True`, `self_roll_in=False`,
  `scheduled_sampling=False`, `margin_loss=False`, pure unmasked full-vocab FP32 weighted CE).
- Mandatory `A-S1` 5-task atomic + addressing warmup (`SIGN, AXIS, JUMP, PHASE, SEL`,
  `5 x 128 = 640` pairs x 2 epochs / 8 pairs per step = `160` optimizer steps) with full 4-slot
  (`S0..S3`) support across ALL 5 tasks.
- Mandatory `A-D0R` 16-root recovery diagnostic starting from saved `A-S1` checkpoint (`256` steps,
  `step=128` diagnostic only, `step=256` gate `>= 15/16` per panel with separate `B2-jump` and
  `B2-comp` scores + structured stop taxonomy `STOP_ADDRESS | STOP_ARITHMETIC | STOP_OPTION_MAP |
  STOP_FORMAT | STOP_IMPLEMENTATION`).
- Mandatory `A-S2` balanced compositional training resuming from `A-S1` checkpoint (NEVER from
  overfitted `A-D0R`), `4 x 256` independent roots x 2 epochs / 8 pairs per step = `256` steps,
  explicitly balancing all `32` `(k1, k2, d)` combinations (`8` roots/combo) in `B2-comp`.
- New public diagnostic panel `B2_NONDEG64`: 64 roots exhaustively covering all `4^3 = 64`
  canonical Z4^4/Z4 phase states (`p_0 = 0`), strictly 4 physically distinct slots, strictly 2
  disjoint directed edges (`four_distinct` Case D non-degenerate), balanced `(k1, k2, d)`.
- Strictly separated conditional field-level `B2-comp` diagnostics (`A_exact`, `B_exact_given_gold_A`,
  `S_exact_given_gold_AB`, `R_exact_given_gold_prefix`, `L_exact_given_gold_prefix`, `FORMAT_exact`,
  `FREE_10ID_exact` — ONLY `FREE_10ID_exact` counts toward pass gates).
- Certified parallel CPU compact BPE lossless serialization (`results/compact_bpe_certificate.json`,
  reserved as future ablation while Round 1 GPU retains the locked `352`-token table).
"""
from __future__ import annotations

S22A_SPEC_ID: str = "EMFF-S22A-BSTRUCT-TF-v1"
S22A_DOMAIN_PREFIX: str = "EMFF_STAGE22_HOST_1A_V1"

# Frozen host specification (inherited identically from Stage 20)
S22A_HOST_REPO: str = "Qwen/Qwen3.5-4B"
S22A_HOST_REV: str = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
S22A_HOST_HIDDEN_SIZE: int = 2560
S22A_HOST_NUM_LAYERS: int = 32
S22A_FULL_ATTN_LAYERS: frozenset[int] = frozenset({3, 7, 11, 15, 19, 23, 27, 31})
S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1: int = 352

# Locked LoRA & determinism constants
S22A_GLOBAL_TORCH_SEED: int = 22000
S22A_LORA_RANK: int = 16
S22A_LORA_ALPHA: float = 16.0
S22A_LORA_DROPOUT: float = 0.0
S22A_LORA_TARGETS_ORDERED: tuple[str, ...] = ("q_proj", "k_proj", "v_proj", "o_proj")

S22A_INIT_SEEDS: dict[str, int] = {
    "smoke": 22100,
    "a_s1": 22200,
    "a_d0r": 22200,  # resumes from a_s1 checkpoint
    "a_s2": 22200,   # resumes from a_s1 checkpoint (NEVER from a_d0r!)
}

# Locked Stage 22A training schedule constants
S22A_S1_TASKS: tuple[str, ...] = ("SIGN", "AXIS", "JUMP", "PHASE", "SEL")
S22A_S1_ROOTS_PER_TASK: int = 128
S22A_S1_EPOCHS: int = 2
S22A_S1_PAIRS_PER_STEP: int = 8
S22A_S1_TOTAL_STEPS: int = 160  # (5 * 128 * 2) / 8 = 160

S22A_D0R_ROOTS_PER_PANEL: int = 16
S22A_D0R_PAIRS_PER_STEP: int = 8
S22A_D0R_DIAG_STEP: int = 128
S22A_D0R_TOTAL_STEPS: int = 256
S22A_D0R_PASS_THRESH: int = 15

S22A_S2_FLOWS: tuple[str, ...] = ("B1", "B_ABST", "B2-jump", "B2-comp")
S22A_S2_ROOTS_PER_FLOW: int = 256
S22A_S2_EPOCHS: int = 2
S22A_S2_PAIRS_PER_STEP: int = 8  # 2 pairs from each of the 4 flows
S22A_S2_TOTAL_STEPS: int = 256   # (4 * 256 * 2) / 8 = 256
S22A_S2_COMP_COMBO_COUNT: int = 32  # (k1, k2, d) in Z4 x Z4 x {0, 1}
S22A_S2_COMP_ROOTS_PER_COMBO: int = 8  # 32 * 8 = 256

# Locked optimizer & TF loss rules
S22A_LR_PEAK: float = 2e-4
S22A_LR_END: float = 2e-5
S22A_WARMUP_STEPS: int = 16
S22A_MAX_GRAD_NORM: float = 1.0
S22A_WEIGHT_DECAY: float = 0.01
S22A_ADAM_BETAS: tuple[float, float] = (0.9, 0.999)
S22A_ADAM_EPS: float = 1e-8

# Structured stop codes for A-D0R failure (NEVER bare STOP_D0)
S22A_STRUCTURED_STOP_CODES: tuple[str, ...] = (
    "STOP_ADDRESS",
    "STOP_ARITHMETIC",
    "STOP_OPTION_MAP",
    "STOP_FORMAT",
    "STOP_IMPLEMENTATION",
)

# Public splits (strictly public; zero sealed blind escrow splits in Stage 22A)
S22A_PUBLIC_SPLITS: tuple[str, ...] = (
    "preflight",
    "smoke",
    "a_s1_fit",
    "a_s1_val",
    "a_d0r_fit",
    "a_s2_fit",
    "dev_gate64",
    "b2_nondeg64",
    "eng_8_reg",
)

__all__ = [
    "S22A_ADAM_BETAS",
    "S22A_ADAM_EPS",
    "S22A_D0R_DIAG_STEP",
    "S22A_D0R_PAIRS_PER_STEP",
    "S22A_D0R_PASS_THRESH",
    "S22A_D0R_ROOTS_PER_PANEL",
    "S22A_D0R_TOTAL_STEPS",
    "S22A_DOMAIN_PREFIX",
    "S22A_FULL_ATTN_LAYERS",
    "S22A_GLOBAL_TORCH_SEED",
    "S22A_HOST_HIDDEN_SIZE",
    "S22A_HOST_NUM_LAYERS",
    "S22A_HOST_REPO",
    "S22A_HOST_REV",
    "S22A_INIT_SEEDS",
    "S22A_LORA_ALPHA",
    "S22A_LORA_DROPOUT",
    "S22A_LORA_RANK",
    "S22A_LORA_TARGETS_ORDERED",
    "S22A_LR_END",
    "S22A_LR_PEAK",
    "S22A_MAX_GRAD_NORM",
    "S22A_PUBLIC_SPLITS",
    "S22A_S1_EPOCHS",
    "S22A_S1_PAIRS_PER_STEP",
    "S22A_S1_ROOTS_PER_TASK",
    "S22A_S1_TASKS",
    "S22A_S1_TOTAL_STEPS",
    "S22A_S2_COMP_COMBO_COUNT",
    "S22A_S2_COMP_ROOTS_PER_COMBO",
    "S22A_S2_EPOCHS",
    "S22A_S2_FLOWS",
    "S22A_S2_PAIRS_PER_STEP",
    "S22A_S2_ROOTS_PER_FLOW",
    "S22A_S2_TOTAL_STEPS",
    "S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1",
    "S22A_SPEC_ID",
    "S22A_STRUCTURED_STOP_CODES",
    "S22A_WARMUP_STEPS",
    "S22A_WEIGHT_DECAY",
]
