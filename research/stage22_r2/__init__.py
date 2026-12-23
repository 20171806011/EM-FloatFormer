"""Stage 22 Round-2 Contract, Diagnostic Suite & Unified Runners (`research.stage22_r2`).

Implements Cloud Dot2API #57 engineering requirements cleanly without mutating
frozen Phase-1 artifacts or sealed blind64 splits:
- `build_gate_ticket.py` / `R2_GATE_TICKET.json`: deterministic machine-locked
  pre-registration ticket separating existing repo-locked constants from newly
  pre-registered Round-2 policy parameters.
- `d0r_4way_diag.py`: exact 4-way pure-causal KV-fork diagnostic replay on
  `a_d0r_fit` `B2-comp` with legal wrong-A suffix-recomputed counterfactuals
  and exact FP64 NLL legal-set decomposition.
- `r2_host_runner.py`: unified same-card runner across `table_352`,
  `space_alpha_bijective_63`, and `dense_offset_digit_131` supporting `256`/`512`
  steps, clean `256 -> 512` `A-D0R` continuation with explicit provenance, strict
  `A-S2` isolation from `A-D0R`, and full `eval_public` audits.
- `eval_1bt_strong_host_r2.py`: seal-first frozen strong-host `1B-T` evaluator
  supporting `table_352`, `space_alpha_bijective_63`, and `dense_offset_digit_131`
  with separate `canonical_table_sha256` vs `compact_prompt_sha256`, exact McNemar
  + paired root bootstrap + Holm-Bonferroni correction across primary degraded
  cells, clean non-inferiority, root-level paired DiD, oracle table recovery, and
  `POWER_68`/`NULL_68` twin cache identity.
"""
from __future__ import annotations

from research.stage22_host_1a import (
    S22A_D0R_PASS_THRESH,
    S22A_D0R_ROOTS_PER_PANEL,
    S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1,
)
from research.stage22_host_1a_compact import (
    S22C_CODEC_EXPECTED_TOKENS,
)

S22R2_SPEC_ID: str = "EMFF-S22-R2-CONTRACT-v1"
S22R2_SCHEMA_VERSION: str = "stage22_r2_v1"

S22R2_SUPPORTED_CODECS: tuple[str, ...] = (
    "table_352",
    "space_alpha_bijective_63",
    "dense_offset_digit_131",
)

S22R2_CODEC_EXPECTED_TOKENS: dict[str, int] = {
    "table_352": int(S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1),
    "space_alpha_bijective_63": int(S22C_CODEC_EXPECTED_TOKENS["space_alpha_bijective_63"]),
    "dense_offset_digit_131": int(S22C_CODEC_EXPECTED_TOKENS["dense_offset_digit_131"]),
}

# Newly pre-registered Round-2 policy constants (Cloud Dot2API #57)
S22R2_EXECUTION_ORDER: tuple[str, ...] = (
    "compact63_s1_160_d0r_256",
    "table352_s1_160_d0r_256_512",
    "conditional_dense131_s1_160_d0r_256",
    "a_s2_256_or_512_from_matching_a_s1",
    "frozen_strong_host_1bt",
    "checkpoint_e1_independent_signoff",
)

S22R2_A_D0R_ROOT_GATE_METRIC: str = "comp_strict_roots"
S22R2_A_D0R_PASS_THRESH_PER_16: int = int(S22A_D0R_PASS_THRESH)
S22R2_A_D0R_ROOTS_PER_PANEL: int = int(S22A_D0R_ROOTS_PER_PANEL)

S22R2_A_S2_ENGINEERING_CKPT_STEP: int = 256
S22R2_A_S2_FIXED_CEILING_STEP: int = 512

S22R2_STRONG_HOST_CANDIDATE_PRIORITY: tuple[str, ...] = (
    "table_352",
    "space_alpha_bijective_63",
    "dense_offset_digit_131",
)
S22R2_STRONG_HOST_PRIMARY_DEGRADED_CELLS: tuple[tuple[float, float], ...] = (
    (4.0, 0.0),
    (4.0, 5.0),
)
S22R2_STRONG_HOST_CLEAN_CELL: tuple[float, float] = (0.0, 10.0)
S22R2_STRONG_HOST_MIN_EFFECT_DELTA_ROOT: float = 0.25
S22R2_STRONG_HOST_CLEAN_NONINF_MARGIN: float = 0.05
S22R2_STRONG_HOST_ALPHA_ONE_SIDED: float = 0.025

S22R2_TRACK_1C_CONFIRM32_STATUS: str = "CONSUMED_IN_PHASE1"
S22R2_TRACK_1C_FUTURE_CONFIRM_SPLIT: str = "stage22_r2_atomic_confirm64"
S22R2_BLIND64_STATUS: str = "HOLD_BLIND_SEALED_UNTOUCHED"

__all__ = [
    "S22R2_A_D0R_PASS_THRESH_PER_16",
    "S22R2_A_D0R_ROOTS_PER_PANEL",
    "S22R2_A_D0R_ROOT_GATE_METRIC",
    "S22R2_A_S2_ENGINEERING_CKPT_STEP",
    "S22R2_A_S2_FIXED_CEILING_STEP",
    "S22R2_BLIND64_STATUS",
    "S22R2_CODEC_EXPECTED_TOKENS",
    "S22R2_EXECUTION_ORDER",
    "S22R2_SCHEMA_VERSION",
    "S22R2_SPEC_ID",
    "S22R2_STRONG_HOST_ALPHA_ONE_SIDED",
    "S22R2_STRONG_HOST_CANDIDATE_PRIORITY",
    "S22R2_STRONG_HOST_CLEAN_CELL",
    "S22R2_STRONG_HOST_CLEAN_NONINF_MARGIN",
    "S22R2_STRONG_HOST_MIN_EFFECT_DELTA_ROOT",
    "S22R2_STRONG_HOST_PRIMARY_DEGRADED_CELLS",
    "S22R2_SUPPORTED_CODECS",
    "S22R2_TRACK_1C_CONFIRM32_STATUS",
    "S22R2_TRACK_1C_FUTURE_CONFIRM_SPLIT",
]
