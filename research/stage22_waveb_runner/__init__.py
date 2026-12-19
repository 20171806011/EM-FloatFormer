"""Stage 22 Wave-B L4 Master Orchestrator & Six-Package Checkpoint E1 Bundler.

Implements the resilient, fail-closed Wave-B Q0-Q7 driver and the six-package
Checkpoint E1 bundler required by Dot2API #58 (`GO_WAVE0_CODE_AND_CLOUD_LEAN_CI /
HOLD_WAVE_B_GPU / HOLD_E1 / HOLD_BLIND`).

Strictly non-mutating with respect to all historical research directories, frozen
contracts, Lean proofs, and sealed `blind64` splits.
"""
from __future__ import annotations

import math

WAVEB_SPEC_ID: str = "EMFF-S22-WAVEB-RUNNER-v1"
WAVEB_SCHEMA_VERSION: str = "stage22_waveb_v1"

GATE_TICKET_V2_SCHEMA: str = "stage22_r2_gate_ticket_v2"
GATE_TICKET_V2_SCOPE: str = "WAVE_B_L4_GPU_Q0_Q7"
E1_UNSEAL_TOKEN_SCHEMA: str = "stage22_e1_signed_unseal_token_v1"
E1_UNSEAL_TOKEN_SCOPE: str = "BLIND64_ONE_SHOT_UNSEAL"

BLIND64_HOLD_STATUS: str = "HOLD_BLIND_SEALED_UNTOUCHED"
E1_HOLD_VERDICT: str = "HOLD_E1 / HOLD_BLIND"
E1_READY_VERDICT: str = "READY_FOR_E1_INDEPENDENT_SIGNOFF"

# Hardware billing anchor from MASTER_BLUEPRINT.md (single NVIDIA L4, 22.034 GiB)
WAVEB_L4_CU_PER_HOUR: float = 2.73
WAVEB_DEFAULT_CORE_Q0_Q5_MAX_CU: float = 9.8
WAVEB_DEFAULT_FULL_Q0_Q7_MAX_CU: float = 22.3

# Exact CFO two-half aliasing boundary for W=512, H=256, delta_tau=128:
# period = pi / 128 rad/sample, strict zero-centered alias-free half-width < pi / 256.
CFO_TWO_HALF_PERIOD_RAD: float = math.pi / 128.0
CFO_TWO_HALF_SAFE_HALF_WIDTH_RAD: float = math.pi / 256.0

# Codec disqualified from 1B-T and blind64 under Dot2API #58 item #1.
DISQUALIFIED_1BT_CODECS: tuple[str, ...] = ("space_alpha_bijective_63",)

# Ordered Wave-B GPU execution phases (blind64 is strictly excluded from Q0-Q7).
WAVEB_PHASE_ORDER: tuple[str, ...] = (
    "Q0",
    "Q1",
    "Q2",
    "Q3",
    "Q4",
    "Q5",
    "Q6",
    "Q7",
)

# Exact 8 Dot2API #58 poison pills (item #3).
POISON_PILL_IDS: tuple[str, ...] = (
    "PP1_WRONG_METRIC_STRICT9_FREE25",
    "PP2_FORMAT_INIT_ONLY_FAKE_PASS",
    "PP3_MISSING_FIELD_NAN_DENOM_TAMPER",
    "PP4_TRAIN_EVAL_PARENT_ROOT_OVERLAP",
    "PP5_TOKEN_EOS_CORRUPTION",
    "PP6_CACHE_MASK_LEAK_OR_FORGED_TICKET",
    "PP7_WRONG_ROOT_OR_SEALED_TABLE_MUTATION",
    "PP8_T12_SINGLE_FLIP_OR_INVARIANT_LABEL",
)

# Exact 6 Dot2API #58 Checkpoint E1 packages.
E1_PACKAGE_NAMES: tuple[str, ...] = (
    "pkg_1_gate_ticket_and_poison_pills",
    "pkg_2_role_and_data_split_ledger",
    "pkg_3_track_1a_run_tickets_and_isolation",
    "pkg_4_track_1bt_pub128_glrt_hol",
    "pkg_5_reproducible_stats_replay_lean_ci",
    "pkg_6_oneshot_scorer_dryrun_signoff",
)

__all__ = [
    "BLIND64_HOLD_STATUS",
    "CFO_TWO_HALF_PERIOD_RAD",
    "CFO_TWO_HALF_SAFE_HALF_WIDTH_RAD",
    "DISQUALIFIED_1BT_CODECS",
    "E1_HOLD_VERDICT",
    "E1_PACKAGE_NAMES",
    "E1_READY_VERDICT",
    "E1_UNSEAL_TOKEN_SCHEMA",
    "E1_UNSEAL_TOKEN_SCOPE",
    "GATE_TICKET_V2_SCHEMA",
    "GATE_TICKET_V2_SCOPE",
    "POISON_PILL_IDS",
    "WAVEB_DEFAULT_CORE_Q0_Q5_MAX_CU",
    "WAVEB_DEFAULT_FULL_Q0_Q7_MAX_CU",
    "WAVEB_L4_CU_PER_HOUR",
    "WAVEB_PHASE_ORDER",
    "WAVEB_SCHEMA_VERSION",
    "WAVEB_SPEC_ID",
]
