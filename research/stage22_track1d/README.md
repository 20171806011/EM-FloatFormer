# Stage 22 Track 1D: Open-Specification NL + RF Diagnostic Pilot (`research/stage22_track1d`)

Directly addresses M16's Row-0 `RuleHost` Kill-Shot (`solve_sealed_table_rule_host` solving 5/5 fixed-DSL tasks at 100% in `<0.1 ms`) by constructing a zero-leakage **`n = 128`** (`64` dev + `64` held-out) open-specification natural-language RF reasoning benchmark where **`H(q_spec | S_train) > 0`**.

## Five Open-Specification NL Task Families

Paired with real `int16/2048` ADC complex bursts and prompt-blind sealed frontend tables (`T_ORACLE`, `T_EM2`, `T_B0_PHYS`, sealed strictly BEFORE query attachment):

1. `CONDITIONAL_RELAY_ROUTING` — relay selection under SNR/power floor, half-window pi-flip veto, relative Z4 phase filter, and dynamic tie-breaking.
2. `MULTI_CONSTRAINT_FAULT_TRIAGE` — multi-clause `AND`/`OR` fault screening combining power drop and incident h1 pi-flip counts with dynamic prioritization.
3. `PARITY_GUARDED_ABSTENTION` — user-defined parity, L1 magnitude, and pi-flip guards gating mod-4 arithmetic (`+`/`-`, dynamic bias) vs `ABSTAIN`.
4. `COUNTERFACTUAL_JAMMING` — "what-if" station jamming deletion + optional LO phase rotation re-evaluation.
5. `COMPOSITIONAL_NL_TIEBREAK` — 3-tier filtering, sorting, and tie-breaking policies over directed edges.

`dev` and `held_out` have strictly **zero** canonical policy-signature overlap, **disjoint** alias pools, and **disjoint** slot-spacing supports (`{14, 18}` vs `{11, 13, 19, 20}`).

## Files

- [`__init__.py`](__init__.py): Locked spec constants and gate thresholds (`LLM >= 80%`, `RuleHost < 20%`, `ctrl == 0`).
- [`track1d_generator.py`](track1d_generator.py): Deterministic generator producing `n = 128` sealed RF + NL examples, `H(q_spec | S_train)` stats, and matched C4-twin `POWER_68` / `NULL_68` anti-shortcut probes.
- [`rule_host_baseline.py`](rule_host_baseline.py): Honest, non-strawman Row-0 `ClosedDSLRuleHost` (100% on canonical Stage 22 5-task DSL, `<20%` on open-spec Track 1D) and independent `OracleSemanticInterpreter` (100% on `T_ORACLE`).
- [`eval_track1d.py`](eval_track1d.py): Evaluator for offline local HF/LoRA models or `--mock-mode`, with Row-0 `RuleHost` side-by-side, `POWER_68`/`NULL_68` audits, exact 1-sided paired McNemar, 1-sided 95% Clopper-Pearson upper bounds, and finite pure-LF JSON receipts.
- [`tests/test_track1d.py`](tests/test_track1d.py): Fast single-thread CPU unit tests covering entropy, disjointness, seals, controls, `Oracle` vs `RuleHost`, CFO frontend gap, and pass/fail gates.
- [`SHA256SUMS`](SHA256SUMS): POSIX-sorted pure-LF integrity manifest.

## Quick Verification

```bash
python -B -m unittest -v research.stage22_track1d.tests.test_track1d
python -B -m research.stage22_track1d.eval_track1d --mock-mode oracle_mock
```
