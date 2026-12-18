"""Stage 22A Wave-2 Compact BPE Ablation (`stage22_host_1a_compact`).

Drop-in, strictly matched Round-2 GPU ablation package implementing Astra 6.3 §4.2:
reuses the EXACT same `EMFF_STAGE22_HOST_1A_V1` roots, step orders, LoRA init seeds,
`100% Teacher-Forcing` optimizer (`lr 2e-4 -> 2e-5`, warmup `16`, `max_grad_norm=1.0`,
`enable_thinking=False`), `A-S1` (`160` steps), `A-D0R` (`256` steps), `A-S2` (`256` steps),
`dev_gate64`, `CF64`, `B2_NONDEG64`, `ENG-8` regression stress set, and `matched_signal_shuffle`
as locked Round-1 `research/stage22_host_1a/`, swapping ONLY the signal-table serializer:
  - `render_s20_struct_table` (`352` tokens) ->
  - `space_alpha_bijective_63` (`63` tokens, `5.587x` signal reduction, default), OR
  - `dense_offset_digit_131` (`131` tokens, `2.687x` pure-numeric signal reduction).

Never mutates `research/stage22_host_1a/` or `research/stage20_rcg_rnd/`.
"""
from __future__ import annotations

from research.stage22_host_1a import (
    S22A_ADAM_BETAS,
    S22A_ADAM_EPS,
    S22A_D0R_DIAG_STEP,
    S22A_D0R_PAIRS_PER_STEP,
    S22A_D0R_PASS_THRESH,
    S22A_D0R_ROOTS_PER_PANEL,
    S22A_D0R_TOTAL_STEPS,
    S22A_DOMAIN_PREFIX,
    S22A_FULL_ATTN_LAYERS,
    S22A_GLOBAL_TORCH_SEED,
    S22A_HOST_HIDDEN_SIZE,
    S22A_HOST_NUM_LAYERS,
    S22A_HOST_REPO,
    S22A_HOST_REV,
    S22A_INIT_SEEDS,
    S22A_LORA_ALPHA,
    S22A_LORA_DROPOUT,
    S22A_LORA_RANK,
    S22A_LORA_TARGETS_ORDERED,
    S22A_LR_END,
    S22A_LR_PEAK,
    S22A_MAX_GRAD_NORM,
    S22A_PUBLIC_SPLITS,
    S22A_S1_EPOCHS,
    S22A_S1_PAIRS_PER_STEP,
    S22A_S1_ROOTS_PER_TASK,
    S22A_S1_TASKS,
    S22A_S1_TOTAL_STEPS,
    S22A_S2_COMP_COMBO_COUNT,
    S22A_S2_COMP_ROOTS_PER_COMBO,
    S22A_S2_EPOCHS,
    S22A_S2_FLOWS,
    S22A_S2_PAIRS_PER_STEP,
    S22A_S2_ROOTS_PER_FLOW,
    S22A_S2_TOTAL_STEPS,
    S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1,
    S22A_SPEC_ID,
    S22A_STRUCTURED_STOP_CODES,
    S22A_WARMUP_STEPS,
    S22A_WEIGHT_DECAY,
)

S22C_SPEC_ID: str = "EMFF-S22A-COMPACT-ABLATION-v1"
S22C_MATCHED_BASELINE_SPEC_ID: str = S22A_SPEC_ID
S22C_DOMAIN_PREFIX: str = S22A_DOMAIN_PREFIX
S22C_BASELINE_TABLE_TOKENS: int = S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1  # 352

S22C_DEFAULT_CODEC: str = "space_alpha_bijective_63"
S22C_SUPPORTED_CODECS: tuple[str, ...] = (
    "space_alpha_bijective_63",
    "dense_offset_digit_131",
)
S22C_CODEC_EXPECTED_TOKENS: dict[str, int] = {
    "space_alpha_bijective_63": 63,
    "dense_offset_digit_131": 131,
}

# Exact SHA-256 locks certified on `Qwen/Qwen3.5-4B @ 851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`
S22C_CERTIFIED_SPACE_ALPHA_255_SHA256: str = (
    "e41f50c3b3c4cd9a56fbd76c418b1806c8cc0484b62e496b79e6699b6a809fcd"
)
S22C_CERTIFIED_CHAT_TEMPLATE_SHA256: str = (
    "a4aee8afcf2e0711942cf848899be66016f8d14a889ff9ede07bca099c28f715"
)
S22C_CERTIFIED_TOKENIZER_JSON_SHA256: str = (
    "5f9e4d4901a92b997e463c1f46055088b6cca5ca61a6522d1b9f64c4bb81cb42"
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
    "S22C_BASELINE_TABLE_TOKENS",
    "S22C_CERTIFIED_CHAT_TEMPLATE_SHA256",
    "S22C_CERTIFIED_SPACE_ALPHA_255_SHA256",
    "S22C_CERTIFIED_TOKENIZER_JSON_SHA256",
    "S22C_CODEC_EXPECTED_TOKENS",
    "S22C_DEFAULT_CODEC",
    "S22C_DOMAIN_PREFIX",
    "S22C_MATCHED_BASELINE_SPEC_ID",
    "S22C_SPEC_ID",
    "S22C_SUPPORTED_CODECS",
]
