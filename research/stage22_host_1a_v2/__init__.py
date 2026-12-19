"""Stage 22A Track 1A Stack v2 (`stage22_host_1a_v2`): Pure-TF Optimization & Diagnostic Package.

Disjoint versioned package (`EMFF-S22A-STACKV2-TF-v2`, domain `EMFF_STAGE22_HOST_1A_V2`)
fixing BOTH Helium-16 memorization loopholes and all Track 1A optimization/gate defects
without touching frozen `research/stage22_host_1a/` or `research/stage22_r2/`.
"""
from __future__ import annotations

S22A_V2_SPEC_ID: str = "EMFF-S22A-STACKV2-TF-v2"
S22A_V2_DOMAIN_PREFIX: str = "EMFF_STAGE22_HOST_1A_V2"
S22A_V2_1_DOMAIN_PREFIX: str = "EMFF_STAGE22_HOST_1A_V2_1_DEV"
S22A_V2_1_CURRICULUM_MODES: tuple[str, ...] = ("v2_1_multisnr_offaxis", "v2_fixed10")
S22A_V2_1_DEFAULT_CURRICULUM: str = "v2_1_multisnr_offaxis"
S22A_V2_1_OFF_AXIS_MAX_DEG: float = 35.0

# Frozen host specification (inherited identically from Stage 20 / Stage 22A)
S22A_V2_HOST_REPO: str = "Qwen/Qwen3.5-4B"
S22A_V2_HOST_REV: str = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
S22A_V2_HOST_HIDDEN_SIZE: int = 2560
S22A_V2_HOST_NUM_LAYERS: int = 32
S22A_V2_FULL_ATTN_LAYERS: frozenset[int] = frozenset({3, 7, 11, 15, 19, 23, 27, 31})
S22A_V2_SIGNAL_TABLE_TOKEN_LEN_ROUND1: int = 352

# Official root gate metric (fixed from legacy FREE_10ID_exact bug)
S22A_V2_OFFICIAL_ROOT_GATE_METRIC: str = "B2_comp_strict_roots"

# Locked LoRA & rsLoRA constants (fixed scaling = 4.0 / sqrt(r), NEVER 16.0 / sqrt(r)!)
S22A_V2_GLOBAL_TORCH_SEED: int = 22100
S22A_V2_LORA_RANK: int = 16
S22A_V2_RSLORA_ALPHA_BASE: float = 16.0
S22A_V2_LORA_DROPOUT: float = 0.0
S22A_V2_LORA_TARGETS_ORDERED: tuple[str, ...] = ("q_proj", "k_proj", "v_proj", "o_proj")
S22A_V2_P0_ACT_PARAM_COUNT_4B: int = 2_621_440

S22A_V2_INIT_SEEDS_3: tuple[int, int, int] = (22100, 22101, 22102)
S22A_V2_INIT_SEEDS: dict[str, int] = {
    "smoke": 22100,
    "a_s1": 22100,
    "a_d0r": 22100,  # resumes from a_s1 checkpoint
    "a_s2": 22100,   # resumes from a_s1 checkpoint (NEVER from a_d0r!)
}

# Tasks, flows, dual-flip counterfactual ops & 4-view evaluation tags
S22A_V2_S1_TASKS: tuple[str, ...] = ("SIGN", "AXIS", "JUMP", "PHASE", "SEL")
S22A_V2_S2_FLOWS: tuple[str, ...] = ("B1", "B_ABST", "B2-jump", "B2-comp")
S22A_V2_CF_OPS: tuple[str, ...] = ("T1", "T2", "T12")
S22A_V2_EVAL_VIEWS: tuple[str, ...] = ("CLEAN", "T1", "T2", "T12")

# Codec allowlist / banlist for optional g=0 multi-SNR training
S22A_V2_SIGNED_DECIMAL_CODECS: frozenset[str] = frozenset({
    "table_352",
    "base352",
    "base_352",
    "legacy_352",
    "dense_signed_no_delim_155",
    "arrow_colon_209",
    "leadspace_canon_219",
    "bang_signed_decimal_191",
})
S22A_V2_BANNED_MULTISNR_CODECS: frozenset[str] = frozenset({
    "space_alpha_bijective_63",
    "space_alpha_bijective_63_archived_negctrl",
    "alpha63",
    "compact63",
    "arrow_signed_aligned_209",
})

# Stack v2 optimization constants
S22A_V2_TAU_FLOW: float = 0.50
S22A_V2_MAX_GRAD_NORM: float = 1.0
S22A_V2_WARMUP_STEPS: int = 16
S22A_V2_LR_PEAK: float = 2e-4
S22A_V2_LR_END: float = 2e-5
S22A_V2_PLATCOS_MID_LR: float = 1e-4
S22A_V2_WSD_TOTAL_STEPS: int = 512
S22A_V2_WSD_S_END: int = 410
S22A_V2_WSD_DECAY_FRAC: float = 0.20
S22A_V2_WSD_BRANCHES: tuple[tuple[int, int], ...] = ((204, 256), (307, 384), (410, 512))
S22A_V2_ADAM_BETAS: tuple[float, float] = (0.9, 0.98)
S22A_V2_ADAM_EPS: float = 1e-8
S22A_V2_WEIGHT_DECAY: float = 0.01
S22A_V2_MAX_WEIGHT_DECAY: float = 0.30

# Dynamic EMA W_10^addr field weighting constants (a = b = 44.44%, rest = 11.11%)
S22A_V2_EMA_DECAY: float = 0.90
S22A_V2_EMA_REBOUND_THRESH: float = 0.05
S22A_V2_EMA_PIPES_READY_THRESH: float = 0.05
S22A_V2_EMA_L_READY_THRESH: float = 0.10
S22A_V2_PLATCOS_VAR_TRIGGER: float = 0.35
S22A_V2_W10_ADDR_RAW: tuple[float, ...] = (1.0, 0.02, 1.0, 0.02, 0.05, 0.02, 0.05, 0.02, 0.05, 0.02)
S22A_V2_W2_S2: tuple[float, float] = (0.5, 0.5)
S22A_V2_W2_S1: tuple[float, float] = (0.95, 0.05)

# Default V2 dataset sizes (384 = 64 * 6 = 128 * 3 = 16 * 24 -> exact 64-combo Fin-4 + exact 1:1:1 {T1,T2,T12}!)
S22A_V2_S1_ROOTS_PER_TASK: int = 128
S22A_V2_S1_EPOCHS: int = 2
S22A_V2_S1_PAIRS_PER_STEP: int = 8
S22A_V2_S1_TOTAL_STEPS: int = 160
S22A_V2_D0R_ROOTS_PER_PANEL: int = 16
S22A_V2_D0R_DIAG_STEP: int = 128
S22A_V2_D0R_TOTAL_STEPS: int = 256
S22A_V2_D0R_PASS_THRESH: int = 15
S22A_V2_S2_ROOTS_PER_FLOW: int = 384
S22A_V2_S2_PAIRS_PER_STEP: int = 8

# Strict fail-closed A-S1 / A-D0R / A-S2 status codes
S22A_V2_STRUCTURED_STOP_CODES: tuple[str, ...] = (
    "STOP_ADDRESS",
    "STOP_ARITHMETIC",
    "STOP_OPTION_MAP",
    "STOP_FORMAT",
    "STOP_IMPLEMENTATION",
    "STOP_EXPOSURE_BIAS",
    "STOP_MEMORIZER_TRAP",
)

# Public splits ONLY (a_s2_val64 / a_s2_val64_stress strictly disjoint from dev_gate64 & sealed blind64)
S22A_V2_PUBLIC_SPLITS: tuple[str, ...] = (
    "preflight",
    "smoke",
    "a_s1_fit",
    "a_s1_val",
    "a_d0r_fit",
    "a_s2_fit",
    "a_s2_v2_1_fit",
    "a_s2_val64",
    "a_s2_val64_stress",
    "dev_gate64",
    "b2_nondeg64",
    "eng_8_reg",
)

__all__ = [
    "S22A_V2_1_CURRICULUM_MODES",
    "S22A_V2_1_DEFAULT_CURRICULUM",
    "S22A_V2_1_DOMAIN_PREFIX",
    "S22A_V2_1_OFF_AXIS_MAX_DEG",
    "S22A_V2_ADAM_BETAS",
    "S22A_V2_ADAM_EPS",
    "S22A_V2_BANNED_MULTISNR_CODECS",
    "S22A_V2_CF_OPS",
    "S22A_V2_D0R_DIAG_STEP",
    "S22A_V2_D0R_PASS_THRESH",
    "S22A_V2_D0R_ROOTS_PER_PANEL",
    "S22A_V2_D0R_TOTAL_STEPS",
    "S22A_V2_DOMAIN_PREFIX",
    "S22A_V2_EMA_DECAY",
    "S22A_V2_EMA_L_READY_THRESH",
    "S22A_V2_EMA_PIPES_READY_THRESH",
    "S22A_V2_EMA_REBOUND_THRESH",
    "S22A_V2_EVAL_VIEWS",
    "S22A_V2_FULL_ATTN_LAYERS",
    "S22A_V2_GLOBAL_TORCH_SEED",
    "S22A_V2_HOST_HIDDEN_SIZE",
    "S22A_V2_HOST_NUM_LAYERS",
    "S22A_V2_HOST_REPO",
    "S22A_V2_HOST_REV",
    "S22A_V2_INIT_SEEDS",
    "S22A_V2_INIT_SEEDS_3",
    "S22A_V2_LORA_DROPOUT",
    "S22A_V2_LORA_RANK",
    "S22A_V2_LORA_TARGETS_ORDERED",
    "S22A_V2_LR_END",
    "S22A_V2_LR_PEAK",
    "S22A_V2_MAX_GRAD_NORM",
    "S22A_V2_MAX_WEIGHT_DECAY",
    "S22A_V2_OFFICIAL_ROOT_GATE_METRIC",
    "S22A_V2_P0_ACT_PARAM_COUNT_4B",
    "S22A_V2_PLATCOS_MID_LR",
    "S22A_V2_PLATCOS_VAR_TRIGGER",
    "S22A_V2_PUBLIC_SPLITS",
    "S22A_V2_RSLORA_ALPHA_BASE",
    "S22A_V2_S1_EPOCHS",
    "S22A_V2_S1_PAIRS_PER_STEP",
    "S22A_V2_S1_ROOTS_PER_TASK",
    "S22A_V2_S1_TASKS",
    "S22A_V2_S1_TOTAL_STEPS",
    "S22A_V2_S2_FLOWS",
    "S22A_V2_S2_PAIRS_PER_STEP",
    "S22A_V2_S2_ROOTS_PER_FLOW",
    "S22A_V2_SIGNAL_TABLE_TOKEN_LEN_ROUND1",
    "S22A_V2_SIGNED_DECIMAL_CODECS",
    "S22A_V2_SPEC_ID",
    "S22A_V2_STRUCTURED_STOP_CODES",
    "S22A_V2_TAU_FLOW",
    "S22A_V2_W10_ADDR_RAW",
    "S22A_V2_W2_S1",
    "S22A_V2_W2_S2",
    "S22A_V2_WARMUP_STEPS",
    "S22A_V2_WEIGHT_DECAY",
    "S22A_V2_WSD_BRANCHES",
    "S22A_V2_WSD_DECAY_FRAC",
    "S22A_V2_WSD_S_END",
    "S22A_V2_WSD_TOTAL_STEPS",
]
