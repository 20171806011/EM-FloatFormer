"""Stage 22C (`stage22_bcont_1c`): Pure Continuous `RND` Conditioning, 960-Param `3a-residual-orthogonal`,
Symmetric Geometry Audit & Early-Layer Offline Probes (`EMFF-S22C-BCONT-1C-V1`).

Preserves strict scientific distinction between:
- **`B-Cont-Fixed`** (`0` trainable interface params):
  - Arm `C1` (`rnd_raw`): Stage 20B unscaled 24D -> unit-norm -> `BF16(c * z @ Q_64^T)` (`train_256`, `256` steps / `2` epochs).
  - Arm `C2` (`rnd_bal_strong`): Fixed data-independent diagonal scaling
    `D = diag(anchor=1.0 [0:2], struct=0.65 [2:17], power=1.0 [17:20], phase=2.0 [20:24])`
    before unit-norm and frozen `Q_64` (`train_256`, `256` steps / `2` epochs, exact matched queue & init to `C1`).
  - Arm `C3` (`rnd_bal_strong`): `train_256`, `512` steps / `4` epochs (`4,096` pair exposures).
  - Arm `C4` (`rnd_bal_strong`): `train_512`, `512` steps / `2` epochs (`4,096` pair exposures matching `C3`).
- **`B-Cont-Adapt`** (`960` trainable FP32 interface params, NO symbolic teacher, NO discrete phase labels):
  - Conditional Arm `C5` (`rnd_bal_3a_orth`): `x'_i = x_i^{RND,bal} + m_i U W P_phi D z_i`,
    with `U = Q_64[:, 24:64]` (`[H, 40]`), `W` (`[40, 24]`, `960` FP32 params, `W_init = 0.0`, NO bias),
    `m_i = 1` strictly on the 10 signal token positions (`0` on all text tokens), and `P_phi` masking
    strictly continuous physical phase coordinates `cols 20:24` (`0` on all `cols 0:20`).

Permanently omits `3b` (Layers 0-2 LoRA) per Astra 6.3 NO-GO verdict.
"""
from __future__ import annotations

from research.stage20_rcg_rnd import (
    S20_EMBED_C_TOL,
    S20_FULL_ATTN_LAYERS,
    S20_GLOBAL_TORCH_SEED,
    S20_HOST_HEAD_DIM,
    S20_HOST_HIDDEN_SIZE,
    S20_HOST_NUM_HEADS,
    S20_HOST_NUM_LAYERS,
    S20_HOST_REPO,
    S20_HOST_REV,
    S20_HOST_VOCAB_SIZE,
    S20_LOCKED_EMBED_C,
    S20_LORA_ALPHA,
    S20_LORA_DROPOUT,
    S20_LORA_MODULE_COUNT,
    S20_LORA_PARAM_COUNT,
    S20_LORA_RANK,
    S20_LORA_TARGETS_ORDERED,
    S20_LORA_TENSOR_COUNT,
    S20_NUM_OP_ROWS,
    S20_PROJ_DIM,
    S20_Q_SEED,
    S20_RAW_24_DIM,
    S20_RAW_307_DIM,
)

S22C_SPEC_ID: str = "EMFF-S22C-BCONT-1C-V1"
S22C_DOMAIN_PREFIX: str = "EMFF_STAGE22_BCONT_1C_V1"

# Re-exported locked host & RND constants from Stage 20
S22C_HOST_REPO: str = S20_HOST_REPO
S22C_HOST_REV: str = S20_HOST_REV
S22C_HOST_HIDDEN_SIZE: int = S20_HOST_HIDDEN_SIZE
S22C_HOST_VOCAB_SIZE: int = S20_HOST_VOCAB_SIZE
S22C_HOST_NUM_LAYERS: int = S20_HOST_NUM_LAYERS
S22C_HOST_HEAD_DIM: int = S20_HOST_HEAD_DIM
S22C_HOST_NUM_HEADS: int = S20_HOST_NUM_HEADS
S22C_FULL_ATTN_LAYERS: frozenset[int] = S20_FULL_ATTN_LAYERS
S22C_LOCKED_EMBED_C: float = S20_LOCKED_EMBED_C
S22C_EMBED_C_TOL: float = S20_EMBED_C_TOL
S22C_Q_SEED: int = S20_Q_SEED
S22C_PROJ_DIM: int = S20_PROJ_DIM
S22C_RAW_24_DIM: int = S20_RAW_24_DIM
S22C_ORTH_40_DIM: int = S20_PROJ_DIM - S20_RAW_24_DIM  # 40
S22C_RAW_307_DIM: int = S20_RAW_307_DIM
S22C_NUM_OP_ROWS: int = S20_NUM_OP_ROWS

# Locked 8L full-attention LoRA constants (3b Layers 0-2 LoRA permanently forbidden)
S22C_LORA_RANK: int = S20_LORA_RANK
S22C_LORA_ALPHA: float = S20_LORA_ALPHA
S22C_LORA_DROPOUT: float = S20_LORA_DROPOUT
S22C_LORA_TARGETS_ORDERED: tuple[str, ...] = S20_LORA_TARGETS_ORDERED
S22C_LORA_MODULE_COUNT: int = S20_LORA_MODULE_COUNT
S22C_LORA_TENSOR_COUNT: int = S20_LORA_TENSOR_COUNT
S22C_LORA_PARAM_COUNT: int = S20_LORA_PARAM_COUNT
S22C_GLOBAL_TORCH_SEED: int = 22000

# Analytic conditioning diagonal `D` for `rnd_bal_strong` & `rnd_bal_3a_orth`:
# anchor [0:2]=1.0, struct [2:17]=0.65, power [17:20]=1.0, phase [20:24]=2.0
S22C_DIAG_ANCHOR_SCALE: float = 1.0
S22C_DIAG_STRUCT_SCALE: float = 0.65
S22C_DIAG_POWER_SCALE: float = 1.0
S22C_DIAG_PHASE_SCALE: float = 2.0
S22C_BAL_STRONG_DIAG: tuple[float, ...] = (
    (S22C_DIAG_ANCHOR_SCALE,) * 2
    + (S22C_DIAG_STRUCT_SCALE,) * 15
    + (S22C_DIAG_POWER_SCALE,) * 3
    + (S22C_DIAG_PHASE_SCALE,) * 4
)
S22C_RAW_DIAG: tuple[float, ...] = (1.0,) * S22C_RAW_24_DIM

# Phase-only mask `P_phi` for `rnd_bal_3a_orth`: strictly cols 20:24 (`0.0` on cols 0:20)
S22C_PHASE_MASK_COLS: tuple[int, ...] = (20, 21, 22, 23)
S22C_PHASE_MASK_24: tuple[float, ...] = (0.0,) * 20 + (1.0,) * 4
S22C_3A_ORTH_PARAM_COUNT: int = S22C_ORTH_40_DIM * S22C_RAW_24_DIM  # exact 960

# Locked orthogonality & BF16 recovery tolerances
S22C_ORTHO_TOL: float = 1e-5
S22C_BF16_RECOVERY_TOL: float = 0.05
S22C_FP32_RECOVERY_TOL: float = 1e-4

# Locked matched initialization seed across C1, C2, C3, C4, C5 (exact equality for C1/C2/C5)
S22C_MATCHED_INIT_SEED: int = 22100
S22C_SMOKE_INIT_SEED: int = 22050

# Locked training loss & optimization constants (exact match to Stage 20B)
S22C_MARGIN_WEIGHT: float = 0.25
S22C_MARGIN_TARGET: float = 0.5
S22C_MAX_GRAD_NORM: float = 1.0
S22C_WARMUP_STEPS: int = 16
S22C_PAIRS_PER_STEP: int = 8  # 2 per atomic class (SIGN, AXIS, JUMP, PHASE)

# Locked atomic validation gate criteria (`atomic_dev32` / `atomic_confirm32`)
S22C_DEV_ROOTS_PER_CLASS: int = 8
S22C_DEV_TOTAL_ROOTS: int = 32
S22C_DEV_GATE_TOTAL_MIN: int = 29
S22C_DEV_GATE_PER_CLASS_MIN: int = 7

# Locked arm specifications (`C1`..`C5`)
S22C_ARM_SPECS: dict[str, dict[str, object]] = {
    "c1": {
        "arm_id": "C1",
        "regime": "B-Cont-Fixed",
        "frontend_variant": "rnd_raw",
        "frontend_trainable_params": 0,
        "train_pool": "train_256",
        "roots_per_class": 256,
        "epochs": 2,
        "total_steps": 256,
        "total_pair_exposures": 2048,
        "init_seed": S22C_MATCHED_INIT_SEED,
        "eval_steps": (64, 128, 192, 256),
    },
    "c2": {
        "arm_id": "C2",
        "regime": "B-Cont-Fixed",
        "frontend_variant": "rnd_bal_strong",
        "frontend_trainable_params": 0,
        "train_pool": "train_256",
        "roots_per_class": 256,
        "epochs": 2,
        "total_steps": 256,
        "total_pair_exposures": 2048,
        "init_seed": S22C_MATCHED_INIT_SEED,
        "eval_steps": (64, 128, 192, 256),
    },
    "c3": {
        "arm_id": "C3",
        "regime": "B-Cont-Fixed",
        "frontend_variant": "rnd_bal_strong",
        "frontend_trainable_params": 0,
        "train_pool": "train_256",
        "roots_per_class": 256,
        "epochs": 4,
        "total_steps": 512,
        "total_pair_exposures": 4096,
        "init_seed": S22C_MATCHED_INIT_SEED,
        "eval_steps": (64, 128, 192, 256, 384, 512),
    },
    "c4": {
        "arm_id": "C4",
        "regime": "B-Cont-Fixed",
        "frontend_variant": "rnd_bal_strong",
        "frontend_trainable_params": 0,
        "train_pool": "train_512",
        "roots_per_class": 512,
        "epochs": 2,
        "total_steps": 512,
        "total_pair_exposures": 4096,
        "init_seed": S22C_MATCHED_INIT_SEED,
        "eval_steps": (64, 128, 192, 256, 384, 512),
    },
    "c5": {
        "arm_id": "C5",
        "regime": "B-Cont-Adapt",
        "frontend_variant": "rnd_bal_3a_orth",
        "frontend_trainable_params": S22C_3A_ORTH_PARAM_COUNT,
        "train_pool": "train_256",
        "roots_per_class": 256,
        "epochs": 2,
        "total_steps": 256,
        "total_pair_exposures": 2048,
        "init_seed": S22C_MATCHED_INIT_SEED,
        "eval_steps": (64, 128, 192, 256),
    },
}

S22C_PUBLIC_SPLITS: tuple[str, ...] = (
    "geom_audit",
    "smoke",
    "train_at",
    "atomic_dev32",
    "atomic_confirm32",
    "probe_train",
    "probe_test",
)

S22C_FORBIDDEN_VARIANTS: frozenset[str] = frozenset({
    "3b",
    "3b_lora",
    "layers_0_2_lora",
    "early_lora",
})

__all__ = [
    "S20_GLOBAL_TORCH_SEED",
    "S22C_3A_ORTH_PARAM_COUNT",
    "S22C_ARM_SPECS",
    "S22C_BAL_STRONG_DIAG",
    "S22C_BF16_RECOVERY_TOL",
    "S22C_DEV_GATE_PER_CLASS_MIN",
    "S22C_DEV_GATE_TOTAL_MIN",
    "S22C_DEV_ROOTS_PER_CLASS",
    "S22C_DEV_TOTAL_ROOTS",
    "S22C_DIAG_ANCHOR_SCALE",
    "S22C_DIAG_PHASE_SCALE",
    "S22C_DIAG_POWER_SCALE",
    "S22C_DIAG_STRUCT_SCALE",
    "S22C_DOMAIN_PREFIX",
    "S22C_EMBED_C_TOL",
    "S22C_FORBIDDEN_VARIANTS",
    "S22C_FP32_RECOVERY_TOL",
    "S22C_FULL_ATTN_LAYERS",
    "S22C_GLOBAL_TORCH_SEED",
    "S22C_HOST_HEAD_DIM",
    "S22C_HOST_HIDDEN_SIZE",
    "S22C_HOST_NUM_HEADS",
    "S22C_HOST_NUM_LAYERS",
    "S22C_HOST_REPO",
    "S22C_HOST_REV",
    "S22C_HOST_VOCAB_SIZE",
    "S22C_LOCKED_EMBED_C",
    "S22C_LORA_ALPHA",
    "S22C_LORA_DROPOUT",
    "S22C_LORA_MODULE_COUNT",
    "S22C_LORA_PARAM_COUNT",
    "S22C_LORA_RANK",
    "S22C_LORA_TARGETS_ORDERED",
    "S22C_LORA_TENSOR_COUNT",
    "S22C_MARGIN_TARGET",
    "S22C_MARGIN_WEIGHT",
    "S22C_MATCHED_INIT_SEED",
    "S22C_MAX_GRAD_NORM",
    "S22C_NUM_OP_ROWS",
    "S22C_ORTHO_TOL",
    "S22C_ORTH_40_DIM",
    "S22C_PAIRS_PER_STEP",
    "S22C_PHASE_MASK_24",
    "S22C_PHASE_MASK_COLS",
    "S22C_PROJ_DIM",
    "S22C_PUBLIC_SPLITS",
    "S22C_Q_SEED",
    "S22C_RAW_24_DIM",
    "S22C_RAW_307_DIM",
    "S22C_RAW_DIAG",
    "S22C_SMOKE_INIT_SEED",
    "S22C_SPEC_ID",
    "S22C_WARMUP_STEPS",
]
