"""Stage 22C-v2 (`stage22_bcont_1c_v2`): Track 1C-Conjugation v2 Package.

Formal scope: Continuous Pre-Correlated Operator Vector Injection (`Z_corr`) —
Level-2 Z2_rev multiplicative query-direction parity binding `s(u, v) * m_l`.
(Level-1 raw-I/Q Karatsuba conjugation is reserved for future `Track 1C-Raw`.)

Strictly additive beside frozen `research/stage22_bcont_1c/` (zero mutations to
Stage 20 / Stage 22C v1 / `blind64`). Marks `stage22_atomic_confirm32 = SPENT`.
"""
from __future__ import annotations

from research.stage20_rcg_rnd import (
    S20_EMBED_C_TOL,
    S20_FULL_ATTN_LAYERS,
    S20_HOST_HEAD_DIM,
    S20_HOST_HIDDEN_SIZE,
    S20_HOST_NUM_HEADS,
    S20_HOST_NUM_LAYERS,
    S20_HOST_REPO,
    S20_HOST_REV,
    S20_HOST_VOCAB_SIZE,
    S20_LOCKED_EMBED_C,
    S20_NUM_OP_ROWS,
    S20_PROJ_DIM,
    S20_Q_SEED,
    S20_RAW_24_DIM,
    S20_RAW_307_DIM,
)

S22R2_SPEC_ID: str = "EMFF-S22C-BCONT-1C-V2"
S22R2_DOMAIN_PREFIX: str = "EMFF_STAGE22_R2_CONFIRM128_V1"
S22R2_SUFFIX_CANON_ID: str = "EMFF-S22A-SUFFIX-CANON-v1"

# Frozen host geometry constants (Qwen/Qwen3.5-4B)
S22R2_HOST_REPO: str = S20_HOST_REPO
S22R2_HOST_REV: str = S20_HOST_REV
S22R2_HOST_HIDDEN_SIZE: int = S20_HOST_HIDDEN_SIZE
S22R2_HOST_INTERMEDIATE_SIZE: int = 9216
S22R2_HOST_VOCAB_SIZE: int = S20_HOST_VOCAB_SIZE
S22R2_HOST_NUM_LAYERS: int = S20_HOST_NUM_LAYERS
S22R2_HOST_HEAD_DIM: int = S20_HOST_HEAD_DIM
S22R2_HOST_NUM_HEADS: int = S20_HOST_NUM_HEADS
S22R2_HOST_NUM_KV_HEADS: int = 4
S22R2_FULL_ATTN_LAYERS: frozenset[int] = S20_FULL_ATTN_LAYERS
S22R2_LOCKED_EMBED_C: float = S20_LOCKED_EMBED_C
S22R2_EMBED_C_TOL: float = S20_EMBED_C_TOL
S22R2_Q_SEED: int = S20_Q_SEED
S22R2_PROJ_DIM: int = S20_PROJ_DIM  # 64
S22R2_RAW_24_DIM: int = S20_RAW_24_DIM  # 24
S22R2_PAD_COL_IDX: int = 24  # Q_64[:, 24] holds c_pad for BD-Orth-ConstNorm
S22R2_U39_DIM: int = S20_PROJ_DIM - 25  # 39 (Q_64[:, 25:64])
S22R2_U40_DIM: int = S20_PROJ_DIM - S20_RAW_24_DIM  # 40 (Q_64[:, 24:64])
S22R2_RAW_307_DIM: int = S20_RAW_307_DIM
S22R2_NUM_OP_ROWS: int = S20_NUM_OP_ROWS  # 10
S22R2_HERM16_NUM_ROWS: int = 16  # 4 slots + 12 ordered pairs
S22R2_HERM16_FEAT_DIM: int = 22  # <= 24D

# BD-Orth-ConstNorm locked geometry parameters
S22R2_BD_C_MAX: float = 2.0
S22R2_BD_GAMMA_DEFAULT: float = 0.80
S22R2_BD_GAMMA_HALF_SQRT2: float = 0.7071067811865476
S22R2_ORTHO_TOL: float = 1e-5
S22R2_BF16_RECOVERY_TOL: float = 0.05
S22R2_FP32_RECOVERY_TOL: float = 1e-4
S22R2_ADAPT_NORM_CAP_FRAC: float = 0.25  # ||Delta x_i||_2 <= 0.25 * embed_c
S22R2_CLIP_HIJACK_WARN_THRESH: float = 0.50

# Analytic conditioning diagonals (legacy compatibility for rnd_raw / rnd_bal_strong)
S22R2_RAW_DIAG: tuple[float, ...] = (1.0,) * S22R2_RAW_24_DIM
S22R2_BAL_STRONG_DIAG: tuple[float, ...] = (1.0,) * 2 + (0.65,) * 15 + (1.0,) * 3 + (2.0,) * 4

# Equivariant orthogonal bridge (`rnd_bal_eq_orth`): 20 planes x 4 FP32 scalars = 80 params
S22R2_EQ_ORTH_PLANES: int = 20
S22R2_EQ_ORTH_PARAM_COUNT: int = S22R2_EQ_ORTH_PLANES * 4  # exact 80

# Exact Qwen3.5-4B active parameter counts (verified by formula & unit test)
S22R2_P0_ACT_PARAMS: int = 2_621_440
S22R2_QGATE_BAL_PARAMS: int = 3_145_728
S22R2_M2_ACT_PARAMS: int = 4_882_432
S22R2_M6_ACT_PARAMS: int = 4_915_200  # +0.67% iso-active control (r=30)
S22R2_M2_SWIGLU_RANK: int = 8
S22R2_M6_FA_RANK: int = 30
S22R2_RSLORA_ALPHA: float = 4.0  # scaling = 4.0 / sqrt(r)

# Optimization & schedule defaults
S22R2_GLOBAL_TORCH_SEED: int = 22200
S22R2_MATCHED_INIT_SEED: int = 22100
S22R2_SMOKE_INIT_SEED: int = 22050
S22R2_CONFIRM_SEEDS: tuple[int, ...] = (22100, 22101, 22102)
S22R2_BETA1: float = 0.9
S22R2_BETA2: float = 0.98
S22R2_EPS: float = 1e-8
S22R2_WD_LORA_DEFAULT: float = 0.01
S22R2_WD_W_LOCKED: float = 0.0
S22R2_LORA_CLIP: float = 1.0
S22R2_FE_CLIP_DEFAULT: float = 0.25
S22R2_FE_CLIP_MAX: float = 0.50
S22R2_LR_LORA_DEFAULT: float = 2e-4
S22R2_LR_W_PEAK_DEFAULT: float = 3e-4
S22R2_WSD_STABLE_FRAC: float = 0.80
S22R2_WSD_MIN_LR_FRAC: float = 0.10
S22R2_WARMUP_STEPS: int = 16
S22R2_SHARED_LRU_SIZE: int = 64
S22R2_MARGIN_WEIGHT: float = 0.25
S22R2_MARGIN_TARGET: float = 0.5
S22R2_DEFAULT_TASK_WEIGHTS: dict[str, float] = {
    "SIGN": 2.0,
    "PHASE": 2.0,
    "AXIS": 0.5,
    "JUMP": 0.5,
}
S22R2_UNIFORM_TASK_WEIGHTS: dict[str, float] = {
    "SIGN": 1.0,
    "PHASE": 1.0,
    "AXIS": 1.0,
    "JUMP": 1.0,
}

# Spent split registry & fresh R2 confirm128 split specification
SPENT_SPLITS: dict[str, str] = {
    "stage22_atomic_confirm32": "SPENT",
    "atomic_confirm32": "SPENT",
}
S22R2_CONFIRM_SPLIT_NAME: str = "stage22_r2_atomic_confirm128"
S22R2_CONFIRM_PER_CLASS: int = 32
S22R2_CONFIRM_TOTAL: int = 128
S22R2_DERANGEMENT_K: int = 16
S22R2_ODD_PARITY_MCNEMAR_N: int = 64

# Reference PGF null expectations calibrated per 32 roots
S22R2_PGF_REF_PER_32: dict[str, tuple[float, float]] = {
    "uniform": (3.71, 3.71),
    "global_blind": (7.70, 8.10),
    "re_signed_im_blind": (11.20, 11.50),
}

# Forbidden frontends / legacy modes (fail-closed)
S22R2_FORBIDDEN_VARIANTS: frozenset[str] = frozenset({
    "3b",
    "3b_lora",
    "layers_0_2_lora",
    "early_lora",
    "b2_pure_k4",
    "bd_orth",
    "bd_orth_iso",
    "bd_orth_lin",
})

# Screening arms + conditional C-Herm16
S22R2_ARM_SPECS: dict[str, dict[str, object]] = {
    "c_qgate_bal": {
        "arm_id": "C-QGate-Bal",
        "regime": "B-Cont-Fixed",
        "frontend_variant": "bd_orth_constnorm",
        "frontend_trainable_params": 0,
        "expected_active_params_4b": S22R2_QGATE_BAL_PARAMS,
        "compact_q_only": False,
        "isolate_q_gate": False,
        "fa_rank": 16,
        "fa_alpha": 16.0,
        "use_rslora": False,
        "swiglu_mlp_rank": None,
        "train_pool": "train_256",
        "total_steps": 512,
        "lr_lora": S22R2_LR_LORA_DEFAULT,
        "wd_lora": S22R2_WD_LORA_DEFAULT,
        "fe_clip": S22R2_FE_CLIP_DEFAULT,
        "task_weights": dict(S22R2_DEFAULT_TASK_WEIGHTS),
        "init_seed": S22R2_MATCHED_INIT_SEED,
        "eval_steps": (64, 128, 256, 384, 512),
        "wd_canary": False,
    },
    "m2_act": {
        "arm_id": "M2-act",
        "regime": "B-Cont-Fixed",
        "frontend_variant": "bd_orth_constnorm",
        "frontend_trainable_params": 0,
        "expected_active_params_4b": S22R2_M2_ACT_PARAMS,
        "compact_q_only": True,
        "isolate_q_gate": True,
        "fa_rank": 16,
        "fa_alpha": 16.0,
        "use_rslora": False,
        "swiglu_mlp_rank": S22R2_M2_SWIGLU_RANK,
        "train_pool": "train_256",
        "total_steps": 512,
        "lr_lora": S22R2_LR_LORA_DEFAULT,
        "wd_lora": S22R2_WD_LORA_DEFAULT,
        "fe_clip": S22R2_FE_CLIP_DEFAULT,
        "task_weights": dict(S22R2_DEFAULT_TASK_WEIGHTS),
        "init_seed": S22R2_MATCHED_INIT_SEED,
        "eval_steps": (64, 128, 256, 384, 512),
        "wd_canary": False,
    },
    "m6_act": {
        "arm_id": "M6-act",
        "regime": "B-Cont-Fixed",
        "frontend_variant": "bd_orth_constnorm",
        "frontend_trainable_params": 0,
        "expected_active_params_4b": S22R2_M6_ACT_PARAMS,
        "compact_q_only": True,
        "isolate_q_gate": True,
        "fa_rank": S22R2_M6_FA_RANK,
        "fa_alpha": S22R2_RSLORA_ALPHA,
        "use_rslora": True,
        "swiglu_mlp_rank": None,
        "train_pool": "train_256",
        "total_steps": 512,
        "lr_lora": S22R2_LR_LORA_DEFAULT,
        "wd_lora": S22R2_WD_LORA_DEFAULT,
        "fe_clip": S22R2_FE_CLIP_DEFAULT,
        "task_weights": dict(S22R2_DEFAULT_TASK_WEIGHTS),
        "init_seed": S22R2_MATCHED_INIT_SEED,
        "eval_steps": (64, 128, 256, 384, 512),
        "wd_canary": False,
    },
    "c6_160_decoupled": {
        "arm_id": "C6-160-decoupled",
        "regime": "B-Cont-Adapt-Loc",
        "frontend_variant": "rnd_bal_eq_orth",
        "frontend_trainable_params": S22R2_EQ_ORTH_PARAM_COUNT,
        "expected_active_params_4b": S22R2_P0_ACT_PARAMS + S22R2_EQ_ORTH_PARAM_COUNT,
        "compact_q_only": True,
        "isolate_q_gate": True,
        "fa_rank": 16,
        "fa_alpha": 16.0,
        "use_rslora": False,
        "swiglu_mlp_rank": None,
        "train_pool": "train_256",
        "total_steps": 512,
        "lr_lora": S22R2_LR_LORA_DEFAULT,
        "wd_lora": S22R2_WD_LORA_DEFAULT,
        "fe_clip": S22R2_FE_CLIP_DEFAULT,
        "task_weights": dict(S22R2_UNIFORM_TASK_WEIGHTS),
        "init_seed": S22R2_MATCHED_INIT_SEED,
        "eval_steps": (64, 128, 256, 384, 512),
        "wd_canary": False,
    },
    "c3_wsd_1024_wd": {
        "arm_id": "C3-WSD-1024-WD",
        "regime": "B-Cont-Fixed",
        "frontend_variant": "bd_orth_constnorm",
        "frontend_trainable_params": 0,
        "expected_active_params_4b": S22R2_P0_ACT_PARAMS,
        "compact_q_only": True,
        "isolate_q_gate": True,
        "fa_rank": 16,
        "fa_alpha": 16.0,
        "use_rslora": False,
        "swiglu_mlp_rank": None,
        "train_pool": "train_256",
        "total_steps": 1024,
        "lr_lora": 5e-4,
        "wd_lora": 0.1,
        "fe_clip": S22R2_FE_CLIP_DEFAULT,
        "task_weights": dict(S22R2_UNIFORM_TASK_WEIGHTS),
        "init_seed": S22R2_MATCHED_INIT_SEED,
        "eval_steps": (64, 128, 256, 512, 768, 1024),
        "wd_canary": True,
    },
    "c_herm16": {
        "arm_id": "C-Herm16",
        "regime": "B-Cont-Fixed-Herm16",
        "frontend_variant": "herm16_diag",
        "frontend_trainable_params": 0,
        "expected_active_params_4b": S22R2_P0_ACT_PARAMS,
        "compact_q_only": True,
        "isolate_q_gate": True,
        "fa_rank": 16,
        "fa_alpha": 16.0,
        "use_rslora": False,
        "swiglu_mlp_rank": None,
        "train_pool": "train_256",
        "total_steps": 512,
        "lr_lora": S22R2_LR_LORA_DEFAULT,
        "wd_lora": S22R2_WD_LORA_DEFAULT,
        "fe_clip": S22R2_FE_CLIP_DEFAULT,
        "task_weights": dict(S22R2_DEFAULT_TASK_WEIGHTS),
        "init_seed": S22R2_MATCHED_INIT_SEED,
        "eval_steps": (64, 128, 256, 384, 512),
        "wd_canary": False,
    },
}

S22R2_PUBLIC_SPLITS: tuple[str, ...] = (
    "geom_audit",
    "smoke",
    "train_at",
    "atomic_dev32",
    S22R2_CONFIRM_SPLIT_NAME,
    "probe_train",
    "probe_test",
)
