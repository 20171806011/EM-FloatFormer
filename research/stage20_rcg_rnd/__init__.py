"""Stage 20A/B (`stage20_rcg_rnd`): Locked Contracts & Constants (`EMFF-S20-21-A63-v1`).

Two-interface comparative study under a single frozen host (`Qwen/Qwen3.5-4B`,
`enable_thinking=False`, 8-layer full-attention FP32 LoRA with `q_proj` gate isolation):
- Arm 20A (`b_struct`): zero-padded fixed-token-length symbolic operator state table (`352` tokens).
- Arm 20B (`b_cont`): 10-row continuous `RND` orthogonal projection (`24 -> 64 -> 2560`, `seed=19201`).

Both arms share identical waveforms (`int16/2048` ADC + bit-exact C4 `rot_q4`), canonical
ascending-start addressing, unified prompt protocol, 10-ID structured `SUM` output (`a|b|s|r|L<EOS>`),
detached self roll-in + first-token counterfactual margin-softplus loss, exact training queues,
independent matched-budget `POWER_68` controls, and integer-arithmetic 30-slot Bonferroni gates.
"""
from __future__ import annotations

from fractions import Fraction

S20_SPEC_ID: str = "EMFF-S20-21-A63-v1"
S20_SPEC_SHA256: str = "158ff41a02776caf51e13ee6e64b8e85d075d8b744b8c54f34f5bafffd743f06"
S20_DOMAIN_PREFIX: str = "EMFF_STAGE20_RCG_RND_V1"

# Frozen host specification (Section 3.1)
S20_HOST_REPO: str = "Qwen/Qwen3.5-4B"
S20_HOST_REV: str = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
S20_HOST_HIDDEN_SIZE: int = 2560
S20_HOST_VOCAB_SIZE: int = 248320
S20_HOST_NUM_LAYERS: int = 32
S20_HOST_HEAD_DIM: int = 256
S20_HOST_NUM_HEADS: int = 16
S20_FULL_ATTN_LAYERS: frozenset[int] = frozenset({3, 7, 11, 15, 19, 23, 27, 31})

# Locked RND projection and embedding RMS constants (Section 3.1)
S20_LOCKED_EMBED_C: float = 0.6592190364684776
S20_EMBED_C_TOL: float = 1e-8
S20_Q_SEED: int = 19201
S20_PROJ_DIM: int = 64
S20_RAW_24_DIM: int = 24
S20_RAW_307_DIM: int = 307
S20_NUM_OP_ROWS: int = 10

# Locked symbolic table token length on real Qwen/Qwen3.5-4B tokenizer (Section 3.1)
S20_SIGNAL_TABLE_TOKEN_LEN: int = 352

# Locked LoRA & determinism constants (Sections 3.1, 3.4)
S20_GLOBAL_TORCH_SEED: int = 20000
S20_LORA_RANK: int = 16
S20_LORA_ALPHA: float = 16.0
S20_LORA_DROPOUT: float = 0.0
S20_LORA_TARGETS_ORDERED: tuple[str, ...] = ("q_proj", "k_proj", "v_proj", "o_proj")
S20_LORA_MODULE_COUNT: int = 32
S20_LORA_TENSOR_COUNT: int = 64
S20_LORA_PARAM_COUNT: int = 3_145_728

S20_INIT_SEEDS: dict[str, int] = {
    "smoke": 20100,
    "d0": 20200,
    "diag": 20300,
    "prod": 20400,
}

# Locked statistical gate constants (Section 5)
S20_TOTAL_BONFERRONI_SLOTS: int = 30
S20_FWER_NUM: int = 1
S20_FWER_DEN: int = 20
S20_ALPHA_SLOT_FRAC: Fraction = Fraction(1, 600)
S20_ALPHA_SLOT: float = 1.0 / 600.0
S20_TARGET_P0_FRAC: Fraction = Fraction(4, 5)
S20_TARGET_P0: float = 0.80
S20_MIN_MCNEMAR_ADVANTAGE: int = 8
S20_BLIND_N_ROOTS: int = 64
S20_ENG_N_ROOTS: int = 8

# Locked split taxonomy (Section 2.1)
S20_PUBLIC_SPLITS: tuple[str, ...] = (
    "fixture_cpu",
    "smoke",
    "d0_fit",
    "d0_atom",
    "d0_sel",
    "diag_atom_fit",
    "diag_atomic_val",
    "diag_fit",
    "diag_sel",
    "dev_gate",
    "dev_eng",
    "prod_atom_fit",
    "prod_atomic_val",
    "prod_fit",
    "prod_sel",
    "calib",
)
S20_SEALED_SPLITS: tuple[str, ...] = (
    "blind",
    "dir_64",
    "eng_8",
)
S20_ALL_SPLITS: tuple[str, ...] = S20_PUBLIC_SPLITS + S20_SEALED_SPLITS
S20_PANELS: tuple[str, ...] = ("B1", "AB", "B2", "AT", "SEL", "DIR", "ENG")

__all__ = [
    "S20_ALL_SPLITS",
    "S20_ALPHA_SLOT",
    "S20_ALPHA_SLOT_FRAC",
    "S20_BLIND_N_ROOTS",
    "S20_DOMAIN_PREFIX",
    "S20_EMBED_C_TOL",
    "S20_ENG_N_ROOTS",
    "S20_FULL_ATTN_LAYERS",
    "S20_FWER_DEN",
    "S20_FWER_NUM",
    "S20_GLOBAL_TORCH_SEED",
    "S20_HOST_HEAD_DIM",
    "S20_HOST_HIDDEN_SIZE",
    "S20_HOST_NUM_HEADS",
    "S20_HOST_NUM_LAYERS",
    "S20_HOST_REPO",
    "S20_HOST_REV",
    "S20_HOST_VOCAB_SIZE",
    "S20_INIT_SEEDS",
    "S20_LOCKED_EMBED_C",
    "S20_LORA_ALPHA",
    "S20_LORA_DROPOUT",
    "S20_LORA_MODULE_COUNT",
    "S20_LORA_PARAM_COUNT",
    "S20_LORA_RANK",
    "S20_LORA_TARGETS_ORDERED",
    "S20_LORA_TENSOR_COUNT",
    "S20_MIN_MCNEMAR_ADVANTAGE",
    "S20_NUM_OP_ROWS",
    "S20_PANELS",
    "S20_PROJ_DIM",
    "S20_PUBLIC_SPLITS",
    "S20_Q_SEED",
    "S20_RAW_24_DIM",
    "S20_RAW_307_DIM",
    "S20_SEALED_SPLITS",
    "S20_SIGNAL_TABLE_TOKEN_LEN",
    "S20_SPEC_ID",
    "S20_SPEC_SHA256",
    "S20_TARGET_P0",
    "S20_TARGET_P0_FRAC",
    "S20_TOTAL_BONFERRONI_SLOTS",
]
