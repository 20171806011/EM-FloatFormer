"""Stage 22 Post-E1 Wave-B Q7 Execution Glue Package (`research/stage22_q7_waveb_glue`).

Unifies Dot2API #59-hardened post-E1 `Q7` execution strictly inside this package
(read-only imports from `research.stage22_crossarch`, `research.stage22_track1d`,
`research.stage22_track1d_eval_suite`, and `research.stage22_stats_v2`):

- **Dot #59 Choice A gate**: live mode (`not mock`) requires a separate post-E1
  `q7_authorization_ticket` JSON (`host_change_acknowledged=True`,
  `task_contract_acknowledged=True`, `is_mock=False`,
  `blind64_status="SEALED_UNTOUCHED"`, separate positive `q7_cu_budget_cap`).
  A `Q0-Q5` (or `Q6`) ticket is strictly rejected.
- **S5 pure-attention arm (`Qwen/Qwen2.5-3B`)**: hard-bans `alpha63` and `piped186`
  (plus all `S5_BANNED_CODECS`), validates pure-attention architecture invariants
  (`assert_pure_attention_spec`), invokes `run_s5_crossarch`, and runs F1's certified
  branch-and-bound global supremum test (`exact_unconditional_paired_diff_test`).
- **Track 1D-Hard arm**: evaluates `StrongRuleHost` adversary (dev-only, full
  strict, and full+fallback), Row-0 `ClosedDSLRuleHost`, `HardOracleSemanticInterpreter`
  (plus `OracleSemanticInterpreter` on v1 leak/closed-DSL sanity checks), and
  frozen/trained LLM arms under equal sealed evidence and identical token budget on
  unseen compositional specs, abstention contracts, and `POWER_68`/`NULL_68`/
  `WRONG_ROOT` negative controls using F1's `evaluate_independent_control_events`
  and certified paired tests. Per Dot #58 #7, `<20%` vs `>=80%` is strictly framed
  as an engineering target, NOT a conference acceptance gate.
- **Blind isolation**: unconditionally keeps `blind64 = SEALED_UNTOUCHED` and
  refuses to mint, read, or touch `blind128_v2`.
"""
from __future__ import annotations

Q7_GLUE_SPEC_ID: str = "EMFF-S22-Q7-WAVEB-GLUE-V1"
Q7_DOMAIN_PREFIX: str = "EMFF_STAGE22_Q7_WAVEB_GLUE_V1"
Q7_AUTH_TICKET_SCHEMA: str = "EMFF-S22-Q7-AUTH-TICKET-V1"
Q7_AUTH_TICKET_TYPE: str = "q7_authorization_ticket"

Q7_REQUIRED_BLIND64_STATUS: str = "SEALED_UNTOUCHED"
Q7_REQUIRED_BLIND128_STATUS: str = "UNMINTED_UNTOUCHED"
Q7_SEALED_BLIND_MARKERS: tuple[str, ...] = (
    "blind64",
    "stage22_blind64",
    "blind128_v2",
    "stage22_blind128_v2",
)

Q7_DISALLOWED_CORE_STAGES: frozenset[str] = frozenset(
    {"Q0", "Q1", "Q2", "Q3", "Q4", "Q5", "Q6"}
)
Q7_ALLOWED_AUTH_STAGE_TAGS: frozenset[str] = frozenset(
    {"Q7", "Q7_S5", "Q7_TRACK1D"}
)

# Budget alignment with `research.stage22_l4_engine.wave_b_l4_plan` Q7 row (est=3.10, max=4.25).
Q7_EST_CU_BY_STAGE: dict[str, float] = {
    "s5": 1.60,
    "track1d": 1.50,
    "all": 3.10,
}
Q7_MAX_CU_REFERENCE: float = 4.25

# Equal-budget decoding contract for frozen/trained LLM arms on Track 1D-Hard.
Q7_DEFAULT_MAX_NEW_TOKENS: int = 2
Q7_DEFAULT_FEWSHOT_COUNT: int = 0

Q7_DOT59_RULING: str = (
    "HOLD_WAVE_B_GPU / HOLD_E1 / HOLD_BLIND — Choice A: release L4 immediately "
    "after Q5, submit E1 six-pack, no pre-authorization of Q6/Q7"
)
Q7_DOT58_7_FRAMING: str = "ENGINEERING_TARGET_ONLY_NOT_CONFERENCE_ACCEPTANCE_GATE"

__all__ = [
    "Q7_ALLOWED_AUTH_STAGE_TAGS",
    "Q7_AUTH_TICKET_SCHEMA",
    "Q7_AUTH_TICKET_TYPE",
    "Q7_DEFAULT_FEWSHOT_COUNT",
    "Q7_DEFAULT_MAX_NEW_TOKENS",
    "Q7_DISALLOWED_CORE_STAGES",
    "Q7_DOMAIN_PREFIX",
    "Q7_DOT58_7_FRAMING",
    "Q7_DOT59_RULING",
    "Q7_EST_CU_BY_STAGE",
    "Q7_GLUE_SPEC_ID",
    "Q7_MAX_CU_REFERENCE",
    "Q7_REQUIRED_BLIND128_STATUS",
    "Q7_REQUIRED_BLIND64_STATUS",
    "Q7_SEALED_BLIND_MARKERS",
]
