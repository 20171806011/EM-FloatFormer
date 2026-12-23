"""Stage 22 Track 1D: Open-Specification Natural-Language + RF Diagnostic Pilot.

Answers M16's Row-0 `RuleHost` Kill-Shot by moving from closed 5-task DSL queries
(`H(q_spec | S_train) == 0`, solved at 100% in <0.1 ms by `solve_sealed_table_rule_host`)
to compositional open-specification natural-language operational constraints
(`H(q_spec | S_train) > 0`) paired with prompt-blind sealed physical RF frontend tables
(`T_EM2`, `T_B0_PHYS`, `T_ORACLE`).

Locked benchmark size: `n = 128` (`64` dev + `64` held-out), disjoint rule compositions,
matched `POWER_68` & `NULL_68` anti-shortcut controls (`ctrl == 0` required), and strict
pass gate: `LLM >= 80%` vs `RuleHost < 20%` on `heldout64`, `ctrl == 0`.
"""
from __future__ import annotations

TRACK1D_SPEC_ID: str = "EMFF-S22-TRACK1D-OPENNL-RF-v1"
TRACK1D_DOMAIN_PREFIX: str = "EMFF_STAGE22_TRACK1D_V1"

TRACK1D_DEV_COUNT: int = 64
TRACK1D_HELDOUT_COUNT: int = 64
TRACK1D_TOTAL_COUNT: int = TRACK1D_DEV_COUNT + TRACK1D_HELDOUT_COUNT

TRACK1D_TASK_FAMILIES: tuple[str, ...] = (
    "CONDITIONAL_RELAY_ROUTING",
    "MULTI_CONSTRAINT_FAULT_TRIAGE",
    "PARITY_GUARDED_ABSTENTION",
    "COUNTERFACTUAL_JAMMING",
    "COMPOSITIONAL_NL_TIEBREAK",
)

TRACK1D_LLM_MIN_ACC: float = 0.80
TRACK1D_RULEHOST_MAX_ACC: float = 0.20

__all__ = [
    "TRACK1D_DEV_COUNT",
    "TRACK1D_DOMAIN_PREFIX",
    "TRACK1D_HELDOUT_COUNT",
    "TRACK1D_LLM_MIN_ACC",
    "TRACK1D_RULEHOST_MAX_ACC",
    "TRACK1D_SPEC_ID",
    "TRACK1D_TASK_FAMILIES",
    "TRACK1D_TOTAL_COUNT",
]
