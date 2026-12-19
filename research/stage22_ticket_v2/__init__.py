"""Stage 22 Dot2API #58 Ticket V2, Gatekeeper & 8-Poison-Pill Suite (`research.stage22_ticket_v2`).

Implements Dot2API #58 (Astra 6.3 Persistent) Amendments #1 and #3 together with
E1 Packages #1 and #2 strictly under `research/stage22_ticket_v2/`, without mutating
frozen Round-1/Round-2 artifacts or touching sealed blind splits:
- `build_ticket_v2.py` / `R2_GATE_TICKET_V2.json`: deterministic machine-locked V2
  pre-registration ticket exporting live repo-locked constants plus exact Dot #58
  locked thresholds (never `null`), `T_ORACLE` dual gate, `A-S1` strict 6-condition
  INTERSECTION `PASS_SIGNAL_GROUNDED`, `a_s2_val64` `DEV_ONLY` lock, `confirm128`
  single frozen comparison lock, and strict `V1 blind64` vs `V2 blind` isolation.
- `gatekeeper_v2.py`: fail-closed downstream launch-ticket issuer (HMAC-SHA256 bound
  to ticket digest, stage, codec, artifact, and ledger) and E1 Six-Package completeness
  verifier returning `HOLD_E1 / HOLD_BLIND` whenever any package is missing or invalid.
- `dot58_8_poison_pills.py`: executable suite verifying all 8 Dot #58 poison pills
  block downstream eligibility and emit ZERO launch tickets.
"""
from __future__ import annotations

import math

S22_TICKET_V2_SCHEMA: str = "stage22_r2_gate_ticket_v2"
S22_TICKET_V2_SPEC_ID: str = "EMFF-S22-R2-DOT58-TICKET-V2"
S22_TICKET_V2_1_SCHEMA: str = "stage22_r2_gate_ticket_v2_1"
S22_TICKET_V2_1_SPEC_ID: str = "EMFF-S22-R2-DOT58-TICKET-V2.1-DORMANT"
S22_TICKET_V2_LAUNCH_SCHEMA: str = "stage22_r2_launch_ticket_v2"
SUPERSEDED_V1_SCHEMA: str = "stage22_r2_gate_ticket_v1"

DOT58_VERDICT_BANNER: str = "GO_WAVE0_CODE_AND_CLOUD_LEAN_CI / HOLD_WAVE_B_GPU / HOLD_E1 / HOLD_BLIND"
E1_HOLD_VERDICT: str = "HOLD_E1 / HOLD_BLIND"
E1_READY_VERDICT: str = "GO_E1_READY"

# Codec roles & ordering (Dot2API #58 Amendment #1)
V1_ARCHIVED_BASELINE_CODEC: str = "table_352"
ARCHIVED_NEG_CTRL_CODECS: tuple[str, ...] = ("space_alpha_bijective_63",)
V2_CANDIDATE_CODECS: tuple[str, ...] = (
    "dense_signed_no_delim_155",
    "arrow_colon_209",
)
V2_1_DORMANT_PATH_B_CODECS: tuple[str, ...] = ("leadspace_canon_219",)
V2_1_ALL_CANDIDATE_CODECS: tuple[str, ...] = (
    *V2_CANDIDATE_CODECS,
    *V2_1_DORMANT_PATH_B_CODECS,
)
V2_OPTIONAL_CLASH_CHECK_CODECS: tuple[str, ...] = ("arrow_signed_aligned_209",)
V2_CONDITIONAL_CODECS: tuple[str, ...] = ("dense_offset_digit_131",)
ALL_TICKET_V2_CODECS: tuple[str, ...] = (
    V1_ARCHIVED_BASELINE_CODEC,
    *V2_CANDIDATE_CODECS,
    *V2_OPTIONAL_CLASH_CHECK_CODECS,
    *V2_CONDITIONAL_CODECS,
    *ARCHIVED_NEG_CTRL_CODECS,
)

V1_SUFFIX_VERSION: str = "EMFF-S22A-SUFFIX-V1"
V2_SUFFIX_VERSION: str = "EMFF-S22A-SUFFIX-CANON-v1"
V1_BLIND_SPLIT: str = "stage22_blind64"
V2_BLIND_SPLIT: str = "stage22_blind128_v2"
PUB128_SPLIT: str = "stage22_1bt_pub128"
CONFIRM128_SPLIT: str = "stage22_r2_atomic_confirm128"
SPENT_CONFIRM32_SPLIT: str = "stage22_atomic_confirm32"
REGRESSION_ENG8_SPLIT: str = "eng_8_reg"
DEV_VAL64_SPLIT: str = "a_s2_val64"

# T_ORACLE dual gate (Dot2API #58 Amendment #1)
T_ORACLE_DENOM: int = 64
T_ORACLE_MIN_ABS_0DB: int = 58
T_ORACLE_MIN_ABS_5DB: int = 58
T_ORACLE_MAX_DROP_VS_MATCHED_10DB: int = 3
T_ORACLE_REQUIRED_SNRS_DB: tuple[int, ...] = (0, 5, 10)

# A-S1 strict 6-condition INTERSECTION gate (Dot2API #58 Amendment #3)
A_S1_PASS_STATUS: str = "PASS_SIGNAL_GROUNDED"
A_S1_FORMAT_ONLY_STATUS: str = "FORMAT_INIT_ONLY"
A_S1_DIAG_BRANCH_STATUS: str = "DIAGNOSTIC_FORMAT_INIT_BRANCH"
A_S1_FAIL_INTEGRITY_STATUS: str = "FAIL_INTEGRITY"
A_S1_VACUOUS_EQUIV_STATUS: str = "VACUOUS_SIGNAL_BLIND"
A_S1_GROUNDED_EQUIV_STATUS: str = "SIGNAL_GROUNDED"

A_S1_MIN_DROP: float = 0.30
A_S1_MIN_GOLD_LOGIT_DELTA: float = 1.0
A_S1_MAX_SAME_PRED_EXCLUSIVE: float = 0.50
A_S1_PHASE_MIN_CORRECT: int = 5
A_S1_PHASE_DENOM: int = 8
A_S1_STRICT_PAIR_MIN_CORRECT: int = 10
A_S1_STRICT_PAIR_DENOM: int = 40
A_S1_MAX_TAIL16_SINGLE_ANS: float = 0.45

# A-D0R 3-seed gate (Dot2API #58 Amendment #2)
A_D0R_SEEDS: tuple[int, ...] = (22100, 22101, 22102)
A_D0R_ROOTS_PER_SEED: int = 16
A_D0R_TOTAL_ROOT_DRAWS: int = 48
A_D0R_MIN_SUM_ROOTS: int = 44
A_D0R_MIN_SEED_ROOTS: int = 13
A_D0R_B_GIVEN_GOLD_A_MIN_PER_16: int = 15
A_D0R_INTERVENTIONS: tuple[str, ...] = ("T1", "T2", "T12")
A_D0R_MAX_ABS_FLIP_MINUS_CLEAN_CE: float = 0.25

# A-S2 engineering veto thresholds (NOT statistical significance)
A_S2_ENGINEERING_B2_COMP_MIN: int = 60
A_S2_ENGINEERING_B2_COMP_DENOM: int = 64
A_S2_ENGINEERING_CF64_MIN: int = 58
A_S2_ENGINEERING_CF64_DENOM: int = 64
A_S2_ENGINEERING_ND64_MIN: int = 58
A_S2_ENGINEERING_ND64_DENOM: int = 64
A_S2_ENGINEERING_T12_MIN: int = 14
A_S2_ENGINEERING_T12_DENOM: int = 16
A_S2_CONTROL_DENOM: int = 64

# 1B-T CFO & primary contrast thresholds (Dot2API #58 Amendment #4)
CFO_TWO_HALF_PERIOD_RAD: float = math.pi / 128.0
CFO_SAFE_HALF_WIDTH_RAD: float = math.pi / 256.0
ONE_BT_DEGRADED_DELTA_LB_GT: float = 0.20
ONE_BT_CLEAN_NI_PUB128_LB_GT: float = -0.05
ONE_BT_CLEAN_NI_BLIND64_LB_GT: float = -0.08
ONE_BT_HOLM_FIRST_ALPHA: float = 0.025
ONE_BT_HOLM_SECOND_ALPHA: float = 0.05
ONE_BT_BONFERRONI_ALPHA: float = 0.025

# Split roles for E1 Package #2 data ledger
LEDGER_ALLOWED_ROLES: frozenset[str] = frozenset({
    "TRAIN",
    "DEV_ONLY",
    "PUBLIC_BENCH",
    "CONFIRM_SINGLE_FROZEN",
    "BLIND_V1_SEALED",
    "BLIND_V2_SEALED",
    "SPENT_CONFIRM32",
    "REGRESSION_ONLY",
})

LEDGER_DATA_OBJECT_ROLES: tuple[str, ...] = (
    "root",
    "truth",
    "sealed_table",
    "prediction",
)

# E1 Six-Package canonical keys (Dot2API #58)
E1_SIX_PACKAGE_KEYS: tuple[str, ...] = (
    "pkg1_ticket_v2_and_poison_pills",
    "pkg2_role_and_data_ledger",
    "pkg3_track1a_runs",
    "pkg4_track1bt_public",
    "pkg5_recomputable_stats_replay_lean",
    "pkg6_independent_signoff_and_oneshot_rehearsal",
)

# Dot #58 8 poison pill IDs
DOT58_POISON_PILL_IDS: tuple[str, ...] = (
    "P1_STRICT9_FREE25_WRONG_METRIC",
    "P2_FORMAT_INIT_ONLY_FALSE_PASS",
    "P3_MISSING_FIELD_NAN_DENOM_TAMPER",
    "P4_TRAIN_EVAL_PARENT_ROOT_OVERLAP",
    "P5_BROKEN_TOKEN_EOS",
    "P6_CACHE_MASK_LEAK_OR_FORGED_TICKET",
    "P7_WRONG_ROOT_OR_TAMPERED_SEALED_TABLE",
    "P8_T12_SINGLE_FLIP_OR_UNCHANGED_ANSWER",
)

__all__ = [
    "ALL_TICKET_V2_CODECS",
    "ARCHIVED_NEG_CTRL_CODECS",
    "A_D0R_B_GIVEN_GOLD_A_MIN_PER_16",
    "A_D0R_INTERVENTIONS",
    "A_D0R_MAX_ABS_FLIP_MINUS_CLEAN_CE",
    "A_D0R_MIN_SEED_ROOTS",
    "A_D0R_MIN_SUM_ROOTS",
    "A_D0R_ROOTS_PER_SEED",
    "A_D0R_SEEDS",
    "A_D0R_TOTAL_ROOT_DRAWS",
    "A_S1_DIAG_BRANCH_STATUS",
    "A_S1_FAIL_INTEGRITY_STATUS",
    "A_S1_FORMAT_ONLY_STATUS",
    "A_S1_GROUNDED_EQUIV_STATUS",
    "A_S1_MAX_SAME_PRED_EXCLUSIVE",
    "A_S1_MAX_TAIL16_SINGLE_ANS",
    "A_S1_MIN_DROP",
    "A_S1_MIN_GOLD_LOGIT_DELTA",
    "A_S1_PASS_STATUS",
    "A_S1_PHASE_DENOM",
    "A_S1_PHASE_MIN_CORRECT",
    "A_S1_STRICT_PAIR_DENOM",
    "A_S1_STRICT_PAIR_MIN_CORRECT",
    "A_S1_VACUOUS_EQUIV_STATUS",
    "A_S2_CONTROL_DENOM",
    "A_S2_ENGINEERING_B2_COMP_DENOM",
    "A_S2_ENGINEERING_B2_COMP_MIN",
    "A_S2_ENGINEERING_CF64_DENOM",
    "A_S2_ENGINEERING_CF64_MIN",
    "A_S2_ENGINEERING_ND64_DENOM",
    "A_S2_ENGINEERING_ND64_MIN",
    "A_S2_ENGINEERING_T12_DENOM",
    "A_S2_ENGINEERING_T12_MIN",
    "CFO_SAFE_HALF_WIDTH_RAD",
    "CFO_TWO_HALF_PERIOD_RAD",
    "CONFIRM128_SPLIT",
    "DEV_VAL64_SPLIT",
    "DOT58_POISON_PILL_IDS",
    "DOT58_VERDICT_BANNER",
    "E1_HOLD_VERDICT",
    "E1_READY_VERDICT",
    "E1_SIX_PACKAGE_KEYS",
    "LEDGER_ALLOWED_ROLES",
    "LEDGER_DATA_OBJECT_ROLES",
    "ONE_BT_BONFERRONI_ALPHA",
    "ONE_BT_CLEAN_NI_BLIND64_LB_GT",
    "ONE_BT_CLEAN_NI_PUB128_LB_GT",
    "ONE_BT_DEGRADED_DELTA_LB_GT",
    "ONE_BT_HOLM_FIRST_ALPHA",
    "ONE_BT_HOLM_SECOND_ALPHA",
    "PUB128_SPLIT",
    "REGRESSION_ENG8_SPLIT",
    "S22_TICKET_V2_1_SCHEMA",
    "S22_TICKET_V2_1_SPEC_ID",
    "S22_TICKET_V2_LAUNCH_SCHEMA",
    "S22_TICKET_V2_SCHEMA",
    "S22_TICKET_V2_SPEC_ID",
    "SPENT_CONFIRM32_SPLIT",
    "SUPERSEDED_V1_SCHEMA",
    "T_ORACLE_DENOM",
    "T_ORACLE_MAX_DROP_VS_MATCHED_10DB",
    "T_ORACLE_MIN_ABS_0DB",
    "T_ORACLE_MIN_ABS_5DB",
    "T_ORACLE_REQUIRED_SNRS_DB",
    "V1_ARCHIVED_BASELINE_CODEC",
    "V1_BLIND_SPLIT",
    "V1_SUFFIX_VERSION",
    "V2_1_ALL_CANDIDATE_CODECS",
    "V2_1_DORMANT_PATH_B_CODECS",
    "V2_BLIND_SPLIT",
    "V2_CANDIDATE_CODECS",
    "V2_CONDITIONAL_CODECS",
    "V2_OPTIONAL_CLASH_CHECK_CODECS",
    "V2_SUFFIX_VERSION",
]
