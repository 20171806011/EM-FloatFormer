"""Stage 22 Post-1B-T Wave-B Q6 (`1C-Conjugation`) Execution Glue Package.

Strictly additive orchestration package under `research/stage22_1c_waveb_glue/`
binding four merged Stage 22 modules:
  - `research.stage22_bcont_1c_v2` (`BD-Orth-ConstNorm`, `I1-I6`, `confirm128`,
    split-locked `K=16` derangements, same-cache `u>v <-> v>u` flip, `C-Herm16`).
  - `research.stage22_l4_engine` (`backend_tuple` locking, active-only `P0_act` /
    Ruling H6 flags, Wave-B Q0-Q7 DAG manifest, `49.50 MiB/page` FP32 GDN budget,
    keyed 128-bit SplitMix cache digests, `GpuStopSafetyGuard`).
  - `research.stage22_stats_v2` (`Re`-signed `Im`-blind PGF null with
    independent-calibration guard, reproducible PCG64 `confirm128` Monte Carlo
    power simulator, Tango/unconditional non-zero margin inference, Holm-Bonferroni,
    Clopper-Pearson bounds, split-locked shuffle verifier).
  - `research.stage22_parity_strict` (matched-exit-dtype SwiGLU quadratic
    cross-term benchmark, 6-criterion batch-vs-serial gradient parity certifier,
    per-flow clip-order / WSD / rsLoRA diagnostics).

Hard epistemic guardrails (Dot2API #58, Dot2API #59 & Round-3 Council Rulings):
  - Track 1C (`Q6`) CANNOT preempt Track 1B-T (`Q5`), CANNOT run live without a
    verified post-Q5 / Checkpoint E1 authorization receipt (`e1_authorized==True`,
    `is_mock==False`, `confirm32==SPENT`, `blind64==SEALED_UNTOUCHED`), and CANNOT
    piggyback inside a `Q0-Q5` session (Dot #59 Choice A).
  - Exploratory `dev` screening runs strictly on `atomic_dev32` (never touches
    `stage22_r2_atomic_confirm128`).
  - Confirmation on `stage22_r2_atomic_confirm128` is strictly ONE-SHOT via an
    exclusive-create atomic lock ledger (checking both `confirm128_oneshot_lock.json`
    and `confirm128_lock.json`) and verifies all dev invariants before invoking the
    `confirm128` evaluator; `stage22_atomic_confirm32 = SPENT`.
  - Wires F1 certified BnB global supremum (`certified_global_supremum==True`) and
    root-ID-deduplicated `evaluate_independent_control_events` into the gate.
  - `K=16` split-locked balanced derangements NEVER inflate `n=128` to `2048`.
  - `blind64` remains `SEALED_UNTOUCHED`; zero Colab/GPU/network or Lean calls.
"""
from __future__ import annotations

GLUE_SPEC_ID: str = "EMFF-S22-Q6-1C-WAVEB-GLUE-V1"
GLUE_DOMAIN_PREFIX: str = "EMFF_STAGE22_Q6_1C_WAVEB_GLUE_V1"

# Exact 5 exploratory dev screening arms (MASTER_BLUEPRINT P1-3 / Q6)
DEV_SCREENING_ARMS: tuple[str, ...] = (
    "c_qgate_bal",
    "m2_act",
    "m6_act",
    "c6_160_decoupled",
    "c3_wsd_1024_wd",
)
DEFAULT_FROZEN_CONFIRM_PAIR: tuple[str, str] = ("m2_act", "m6_act")
CONDITIONAL_HERM16_ARM: str = "c_herm16"
HERM16_DIAG_SPLIT_NAME: str = "stage22_r2_herm16_diag"

# Hard scientific thresholds (Ruling M-3 / Round-3 A2_Track1C Rank 2 & Rank 3 / Dot2API #58 #5)
CONFIRM_SIGN_MIN_PASS_32: int = 15
CONFIRM_PHASE_IM_MIN_PASS_16: int = 7
CONFIRM_JUMP_LOC_MIN_PASS_16: int = 12
CONFIRM_UV_FLIP_MIN_RATE: float = 0.85
CONFIRM_ALIAS_EQ_MIN: float = 0.90
CONFIRM_OPT_REMAP_EQ_MIN: float = 0.90
CONFIRM_M2_MINUS_M6_LOGIT_MIN: float = 1.0
CONFIRM_M2_MINUS_M6_P_MAX: float = 0.025
HERM16_TRIGGER_STALL_SIGN_DELTA: float = 0.5
HERM16_TRIGGER_STALL_PHASE_IM_DELTA: float = 0.5
HERM16_TRIGGER_STALL_FLIP_RATE: float = 0.65
HERM16_KNOCKIN_STRONG_DELTA: float = 4.0
HERM16_REFUTE_SIGN_DELTA: float = 2.0
HERM16_REFUTE_PHASE_IM_8: int = 3
Q6_SHARED_LRU_SIZE: int = 32

# Disqualified codecs & sealed split guards
DISQUALIFIED_1BT_CODECS: frozenset[str] = frozenset({
    "space_alpha_bijective_63",
    "alpha63",
    "compact63",
})
SEALED_BLIND_MARKERS: tuple[str, ...] = ("blind64", "stage22_blind64", "stage22_blind128_v2")
ALLOWED_BLIND64_SEALED_STATUSES: tuple[str, ...] = ("SEALED_UNTOUCHED", "HOLD_BLIND_SEALED_UNTOUCHED")
ALLOWED_BLIND128_UNTOUCHED_STATUSES: tuple[str, ...] = (
    "NOT_CREATED",
    "NOT_CREATED_UNTOUCHED",
    "UNMINTED_UNTOUCHED",
    "SEALED_UNTOUCHED",
)
EXPECTED_1BT_SCHEMA: str = "stage22_1bt_frozen_host_eval_v2"
EXPECTED_Q5_WAVEB_SCHEMA: str = "stage22_waveb_q0_q5_v1"
EXPECTED_E1_AUTH_SCHEMA: str = "stage22_e1_post_q5_q6_authorization_v1"
EXPECTED_LIVE_PARITY_SCHEMA: str = "stage22_live_host_6criterion_parity_v1"
POST_E1_Q6_SESSION_SCOPE: str = "POST_E1_Q6_STANDALONE"
FORBIDDEN_Q0_Q5_SESSION_SCOPES: frozenset[str] = frozenset({
    "Q0-Q5",
    "Q0_Q5",
    "Q0_TO_Q5",
    "COMBINED_Q0_Q6",
    "WAVE_B_Q0_Q5",
})
CONFIRM128_LOCK_ALIAS_FILENAME: str = "confirm128_lock.json"
ONE_SHOT_LOCK_FILENAME: str = "confirm128_oneshot_lock.json"
FROZEN_DEV_SELECTION_FILENAME: str = "frozen_dev_selection.json"

__all__ = [
    "ALLOWED_BLIND128_UNTOUCHED_STATUSES",
    "ALLOWED_BLIND64_SEALED_STATUSES",
    "CONDITIONAL_HERM16_ARM",
    "CONFIRM128_LOCK_ALIAS_FILENAME",
    "CONFIRM_ALIAS_EQ_MIN",
    "CONFIRM_JUMP_LOC_MIN_PASS_16",
    "CONFIRM_M2_MINUS_M6_LOGIT_MIN",
    "CONFIRM_M2_MINUS_M6_P_MAX",
    "CONFIRM_OPT_REMAP_EQ_MIN",
    "CONFIRM_PHASE_IM_MIN_PASS_16",
    "CONFIRM_SIGN_MIN_PASS_32",
    "CONFIRM_UV_FLIP_MIN_RATE",
    "DEFAULT_FROZEN_CONFIRM_PAIR",
    "DEV_SCREENING_ARMS",
    "DISQUALIFIED_1BT_CODECS",
    "EXPECTED_1BT_SCHEMA",
    "EXPECTED_E1_AUTH_SCHEMA",
    "EXPECTED_LIVE_PARITY_SCHEMA",
    "EXPECTED_Q5_WAVEB_SCHEMA",
    "FORBIDDEN_Q0_Q5_SESSION_SCOPES",
    "FROZEN_DEV_SELECTION_FILENAME",
    "GLUE_DOMAIN_PREFIX",
    "GLUE_SPEC_ID",
    "HERM16_DIAG_SPLIT_NAME",
    "HERM16_KNOCKIN_STRONG_DELTA",
    "HERM16_REFUTE_PHASE_IM_8",
    "HERM16_REFUTE_SIGN_DELTA",
    "HERM16_TRIGGER_STALL_FLIP_RATE",
    "HERM16_TRIGGER_STALL_PHASE_IM_DELTA",
    "HERM16_TRIGGER_STALL_SIGN_DELTA",
    "ONE_SHOT_LOCK_FILENAME",
    "POST_E1_Q6_SESSION_SCOPE",
    "Q6_SHARED_LRU_SIZE",
    "SEALED_BLIND_MARKERS",
]
