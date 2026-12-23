"""Stage 22B v2 (`stage22_phys_1b_v2`): Hardened 1B-T Physical Frontend, GLRT Gate & 1B-T-HOL Suite.

Additive successor package to frozen `research/stage22_phys_1b/` implementing Round-3 Ruling H1,
D2-D4, D6, and D9 without modifying any historical directory:
- `frontend_1bt_v2.py`: 4-part SNR-normalized GLRT `MF` admission gate (H1), `Q4` deprecation,
  frozen `EM2 alpha=0.65` with raw-`G0` vs post-`EM2 G2` holonomy defect logging, all co-primary
  frontends (`T_EM2`, `T_EDGE`, `T_SINGER`, `T_RAW_F`, `T_B0_PHYS`, diagnostic `T_B0_PHYS_CAL`,
  diagnostic `T_ORACLE`), Row 0 `solve_sealed_table_rule_host`, and decoupled pre-render
  `canonical_table_sha256` vs codec `rendered_prompt_sha256`.
- `panels_1bt_hol.py`: Shared-root `stage22_1bt_pub128` (`base_split = "s22_1bt_pub128_v1"`)
  and 4-subpanel `1B-T-HOL` double-dissociation suite (A: sparse fade, B: non-closed loop
  anomaly, C: un-sliced `q127` `3blk-QPSK CURVED(+)/(-)` + mean-iso-radial aux `FLAT(0)`,
  D: `1.15*pi` / Witness H / Witness C admission rejection).
- `eval_1bt_frozen_host_v2.py`: Fail-closed frozen-host evaluator (`ctrl_n = 128`, stress `N=256`,
  `verify_parent_immutable = True`, `n_four_distinct_q == 1`, `C3` triangle-cut audit,
  `POWER_OOD_PERTURB`, `pr_semantic_state_differ_root`, Holm `K=2`, paired root-clustered
  bootstrap `10,000`, keyed 128-bit SplitMix/SipHash inner-loop digest + full CPU SHA-256 on
  seals/twins/weights, `--resume --jsonl-stream`, batched `repeat_interleave.contiguous()` decode,
  and full CPU `--mock` mode).
"""
from __future__ import annotations

STAGE22_1B_V2_DOMAIN_PREFIX: str = "EMFF_STAGE22_PHYS_1B_V2"
STAGE22_1B_V2_SPEC_ID: str = "EMFF-S22-1B-T-V2"
STAGE22_1B_V2_BASE_SPLIT: str = "s22_1bt_pub128_v1"
STAGE22_1B_V2_Q4_CALIB_SPLIT: str = "stage22_1bt_v2_q4_calib64"
STAGE22_1B_V2_Q5_CONFIRM_SPLIT: str = "stage22_1bt_v2_q5_pubconfirm128"
STAGE22_1B_V2_BLIND64_RESERVED_SPLIT: str = "stage22_1bt_v2_blind64_sealed"
STAGE22_1B_V2_HOST_REPO: str = "Qwen/Qwen3.5-4B"
STAGE22_1B_V2_HOST_REV: str = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
STAGE22_1B_V2_TABLE_TOKEN_LEN: int = 352

# Locked Ruling H1 GLRT MF admission constants
ABS_CFO_ADMISSION_RAD_V2: float = 0.05
MF_CONTRAST_FAILCLOSED_V2: float = 0.10
MF_CONTRAST_WARN_V2: float = 0.15
PILOT_FLATNESS_MIN_V2: float = 0.80
GLRT_PEAK_FLOOR_V2: float = 0.25
GLRT_SIGMA_MULT_V2: float = 3.0
GLRT_FFT_MULT_V2: int = 16
RAW_HOLONOMY_DEFECT_THRESHOLD_V2: float = 0.50

# Frozen EM2 hyperparameter (do not retune; detect loop defects on raw G0!)
EM2_ALPHA_FROZEN_V2: float = 0.65

# Locked E1 / pub128 statistical parameters (1-sided tail convention)
E1_HOLM_FAMILY_K_V2: int = 2
E1_HOLM_FWER_ALPHA_V2: float = 0.05  # 1-sided FWER -> worst-rank 0.025 (2-sided equiv 0.05)
E1_DELTA_MIN_ROOT_V2: float = 0.20
E1_DELTA_NI_PUB128_V2: float = -0.05
E1_DELTA_NI_BLIND64_V2: float = -0.08
E1_BOOTSTRAP_RESAMPLES_V2: int = 10_000
E1_C3_MAX_ACC_PUB128_V2: float = 0.33
E1_C3_MAX_ACC_N64_V2: float = 0.37
E1_DEFAULT_CTRL_N_V2: int = 128
E1_STRESS_CTRL_N_V2: int = 256
POWER_OOD_PERTURB_RANGE_V2: tuple[int, int] = (50, 9999)

# Roster definitions (strictly separating deployable, diagnostic, and oracle arms)
DEPLOYABLE_FRONTENDS_V2: tuple[str, ...] = (
    "T_EM2",
    "T_EDGE",
    "T_SINGER",
    "T_RAW_F",
    "T_B0_PHYS",
)
DIAGNOSTIC_FRONTENDS_V2: tuple[str, ...] = ("T_B0_PHYS_CAL", "T_ORACLE")
ALL_FRONTENDS_V2: tuple[str, ...] = (
    "T_EM2",
    "T_EDGE",
    "T_SINGER",
    "T_RAW_F",
    "T_B0_PHYS",
    "T_B0_PHYS_CAL",
    "T_ORACLE",
)
COPRIMARY_FRONTENDS_V2: tuple[str, ...] = (
    "T_ORACLE",
    "T_EM2",
    "T_EDGE",
    "T_SINGER",
    "T_RAW_F",
    "T_B0_PHYS",
    "T_B0_PHYS_CAL",
)
DEPRECATED_DEROTATORS_V2: tuple[str, ...] = ("Q4",)
PRIMARY_FRONTEND_V2: str = "T_EM2"

__all__ = [
    "ABS_CFO_ADMISSION_RAD_V2",
    "ALL_FRONTENDS_V2",
    "COPRIMARY_FRONTENDS_V2",
    "DEPLOYABLE_FRONTENDS_V2",
    "DEPRECATED_DEROTATORS_V2",
    "DIAGNOSTIC_FRONTENDS_V2",
    "E1_BOOTSTRAP_RESAMPLES_V2",
    "E1_C3_MAX_ACC_N64_V2",
    "E1_C3_MAX_ACC_PUB128_V2",
    "E1_DELTA_MIN_ROOT_V2",
    "E1_DELTA_NI_BLIND64_V2",
    "E1_DELTA_NI_PUB128_V2",
    "E1_DEFAULT_CTRL_N_V2",
    "E1_HOLM_FAMILY_K_V2",
    "E1_HOLM_FWER_ALPHA_V2",
    "E1_STRESS_CTRL_N_V2",
    "EM2_ALPHA_FROZEN_V2",
    "GLRT_FFT_MULT_V2",
    "GLRT_PEAK_FLOOR_V2",
    "GLRT_SIGMA_MULT_V2",
    "MF_CONTRAST_FAILCLOSED_V2",
    "MF_CONTRAST_WARN_V2",
    "PILOT_FLATNESS_MIN_V2",
    "POWER_OOD_PERTURB_RANGE_V2",
    "PRIMARY_FRONTEND_V2",
    "RAW_HOLONOMY_DEFECT_THRESHOLD_V2",
    "STAGE22_1B_V2_BASE_SPLIT",
    "STAGE22_1B_V2_BLIND64_RESERVED_SPLIT",
    "STAGE22_1B_V2_DOMAIN_PREFIX",
    "STAGE22_1B_V2_HOST_REPO",
    "STAGE22_1B_V2_HOST_REV",
    "STAGE22_1B_V2_Q4_CALIB_SPLIT",
    "STAGE22_1B_V2_Q5_CONFIRM_SPLIT",
    "STAGE22_1B_V2_SPEC_ID",
    "STAGE22_1B_V2_TABLE_TOKEN_LEN",
    "verify_disjoint_physical_root_splits",
    "verify_runtime_bundle_tokenizer_binding",
]


def __getattr__(name: str):
    if name == "verify_disjoint_physical_root_splits":
        from .panels_1bt_hol import verify_disjoint_physical_root_splits

        return verify_disjoint_physical_root_splits
    if name == "verify_runtime_bundle_tokenizer_binding":
        from .eval_1bt_frozen_host_v2 import verify_runtime_bundle_tokenizer_binding

        return verify_runtime_bundle_tokenizer_binding
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
