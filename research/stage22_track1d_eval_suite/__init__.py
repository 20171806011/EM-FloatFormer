"""Stage 22 Track 1D Hardened Fairness & Strong-Rule Adversary Evaluation Suite.

Directly answers Dot2API #58 Amendment #7 strictly inside `research/stage22_track1d_eval_suite/`:
- Evaluates a genuinely strong, non-strawman multi-clause rule adversary (`StrongRuleHost`)
  against `research/stage22_track1d`'s `n = 128` open-spec tasks to expose every task that a
  strong keyword/regex/threshold/conditional/counterfactual/tie-break parser CAN solve
  (`leak_to_strong_rule`).
- Partitions out any surviving items from `stage22_track1d` alongside a brand-new hardened
  `Track1D-Hard` benchmark (`n = 100`: `20` per each of `5` novel compositional NL+RF families)
  where `StrongRuleHost` stays strictly `< 20%` while an independent oracle semantic interpreter
  hits `100%` under identical sealed evidence, identical abstention contract, matched
  `WRONG_ROOT` negative controls (`n = 64`), and matched `POWER_68` / `NULL_68` probes
  (`n = 64` each, `0` violations).
- Note per Dot2API #58 Amendment #7: `<20%` / `>=80%` are pre-specified engineering targets
  for the new task suite, NOT conference acceptance gates; canonical closed-DSL `RuleHost`
  (`100.0%`) is always disclosed alongside open-spec results.
"""
from __future__ import annotations

SUITE_SPEC_ID: str = "EMFF-S22-TRACK1D-HARDENED-EVAL-v1"
TRACK1D_HARD_SPEC_ID: str = "EMFF-S22-TRACK1D-HARD-v1"
TRACK1D_HARD_DOMAIN_PREFIX: str = "EMFF_STAGE22_TRACK1D_HARD_V1"

TRACK1D_HARD_TOTAL_COUNT: int = 100
TRACK1D_HARD_PER_FAMILY: int = 20
TRACK1D_HARD_TARGET_CTRL_COUNT: int = 64

TRACK1D_HARD_FAMILIES: tuple[str, ...] = (
    "TRIANGLE_HOLONOMY_DIAGNOSIS",
    "MULTI_HOP_PATH_ARBITRATION",
    "COUNTERFACTUAL_DYNAMIC_INTERVENTION",
    "QUANTIFIED_MAJORITY_CONSENSUS",
    "CROSS_WINDOW_DRIFT_POLICY",
)

STRONG_RULE_MAX_ACC: float = 0.20
ORACLE_REQUIRED_ACC: float = 1.00
LLM_ENGINEERING_TARGET_ACC: float = 0.80
ABSTAIN_GOLD_MAX_FRAC: float = 0.20

ABSTENTION_TOKENS: tuple[str, ...] = (
    "ABSTAIN",
    "NOMINAL",
    "NONE",
    "UNSTABLE",
    "INVALID",
    "CLOSED",
)

__all__ = [
    "ABSTENTION_TOKENS",
    "ABSTAIN_GOLD_MAX_FRAC",
    "LLM_ENGINEERING_TARGET_ACC",
    "ORACLE_REQUIRED_ACC",
    "STRONG_RULE_MAX_ACC",
    "SUITE_SPEC_ID",
    "TRACK1D_HARD_DOMAIN_PREFIX",
    "TRACK1D_HARD_FAMILIES",
    "TRACK1D_HARD_PER_FAMILY",
    "TRACK1D_HARD_SPEC_ID",
    "TRACK1D_HARD_TARGET_CTRL_COUNT",
    "TRACK1D_HARD_TOTAL_COUNT",
]
