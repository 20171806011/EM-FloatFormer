# Stage 22 Post-E1 Wave-B Q7 Execution Glue (`research/stage22_q7_waveb_glue`)

Unified, Dot2API #59-hardened post-E1 `Q7` execution glue combining:

- **S5 pure-attention cross-architecture control (`Qwen/Qwen2.5-3B`)** from `research/stage22_crossarch/`
- **Track 1D-Hard open-spec NL+RF evaluation** with `StrongRuleHost` adversary, Row-0 `ClosedDSLRuleHost`, `HardOracleSemanticInterpreter` / `OracleSemanticInterpreter`, and frozen/trained LLM arms from `research/stage22_track1d/` and `research/stage22_track1d_eval_suite/`
- **F1 certified statistics and independent control accounting** from `research/stage22_stats_v2/` (`exact_unconditional_paired_diff_test` branch-and-bound global supremum and `evaluate_independent_control_events` logical-OR root deduplication)

All upstream packages are imported strictly read-only.

## Dot #59 Choice A & Epistemic Guardrails

1. **Separate post-E1 `q7_authorization_ticket` required in live mode (`not mock`)**:
   - Required JSON fields (`schema = "EMFF-S22-Q7-AUTH-TICKET-V1"`):
     - `"ticket_type": "q7_authorization_ticket"` (rejects `Q0-Q5` and `Q6` tickets)
     - `"e1_signoff_id"`: non-empty post-E1 sign-off reference (rejects mock/pending/hold placeholders)
     - `"authorized_stages"`: non-empty list using only `Q7`, `Q7_S5`, or `Q7_TRACK1D` (zero `Q0..Q6` tags)
     - `"rides_on_q0_q5_ticket": false` (when present)
     - `"host_change_acknowledged": true`
     - `"task_contract_acknowledged": true`
     - `"is_mock": false`
     - `"blind64_status": "SEALED_UNTOUCHED"`
     - `"blind128_v2_status": "UNMINTED_UNTOUCHED"` and `"blind128_v2_minted": false`
     - `"separate_cu_budget": true` and `"shared_with_q0_q5": false`
     - `"cu_budget_pool": "Q7_SEPARATE"`
     - `"q7_cu_budget_cap"`: finite positive CU cap covering the selected stage (`s5`: `1.60`, `track1d`: `1.50`, `all`: `3.10`; aligned with `wave_b_l4_plan.py` Q7 `est_cu=3.10`, `max_cu=4.25`)
2. **Hard S5 guardrails**: bans `alpha63` and `piped186` (and all `S5_BANNED_CODECS`, including substring matches) and enforces `assert_pure_attention_spec` (`0` GDN layers, `36/36` full-attention layers) before invoking `run_s5_crossarch`.
3. **Track 1D-Hard fairness (Dot #58 #7)**:
   - Discloses Row-0 `ClosedDSLRuleHost` (`100.0%` on canonical closed DSL) alongside open-spec results.
   - Frames `<20%` strong-rule vs `>=80%` LLM strictly as an **engineering target** (`ENGINEERING_TARGET_ONLY_NOT_CONFERENCE_ACCEPTANCE_GATE`, `is_conference_acceptance_gate: false`), NOT a conference acceptance gate.
   - Enforces equal sealed tables (`verify_seal() and sealed_before_query`), identical option maps, uniform abstention scoring (`PARSE_ABSTAIN` receives `0` credit even on gold-abstention items), zero-shot `fewshot_count=0`, and identical `max_new_tokens`.
   - Uses `evaluate_independent_control_events` to deduplicate `POWER_68`, `NULL_68`, and `WRONG_ROOT` events by `root_id` via logical OR (never double-counting twin modes across shared roots).
4. **Blind isolation & mode safety**: unconditionally keeps `blind64 = SEALED_UNTOUCHED`, refuses to mint or touch `blind128_v2`, rejects `--mock` combined with `--device cuda`, and halts `stage="all"` before Track 1D if S5 fails.

## CLI Usage

```text
python -B -m research.stage22_q7_waveb_glue.waveb_q7_pipeline \
  --stage s5|track1d|all \
  --out-dir <dir> \
  [--mock] \
  [--device cpu|cuda] \
  [--e1-auth-json <path>]
```

Optional flags: `--s5-codec`, `--s5-lora-mode`, `--s5-seeds`, `--s5-model-path`, `--track1d-model-path`, `--track1d-adapter-path`, `--track1d-trained-model-path`, `--max-new-tokens`, `--blind64-status`, `--requested-split`.

## Mock vs Live Disclosures

- In `--mock` mode, `S5` runs `run_s5_crossarch` with a 36-layer pure-attention CPU surrogate plus a clearly tagged synthetic BnB smoke fixture (`SYNTHETIC_PIPELINE_SMOKE_FIXTURE_NOT_LIVE_QWEN25_3B`); `Track 1D-Hard` runs real `int16/2048` RF generation and real `StrongRuleHost`/`ClosedDSLRuleHost`/`Oracle` scoring alongside clearly tagged synthetic mock LLM arms (`SYNTHETIC_MOCK_NOT_LIVE_LLM_EVIDENCE`).
- In live mode (`not mock`), missing paired S5 root outcomes are NOT fabricated (`AWAITING_LIVE_PAIRED_ROOT_OUTCOMES`, `passed=false`), and missing offline local HF model weights fail closed before any model call.

## Files

- [`__init__.py`](__init__.py): Spec constants, ticket schema constants, budget defaults, and policy labels.
- [`waveb_q7_pipeline.py`](waveb_q7_pipeline.py): Fail-closed Q7 orchestrator and CLI.
- [`tests/test_waveb_q7_glue.py`](tests/test_waveb_q7_glue.py): 10 unit tests covering full `--mock` E2E, 4 zero-GPU `unittest.mock.patch` spy negative controls, hybrid-spec rejection, valid-ticket / fail-closed live checks, stage-chaining halt, JSON hygiene, and logical-OR control deduplication.
- [`SHA256SUMS`](SHA256SUMS): Pure-LF sorted POSIX relative SHA-256 manifest.
