# Stage 22 Track 1D Hardened Fairness & Strong-Rule Adversary Suite (`research/stage22_track1d_eval_suite`)

Directly answers **Dot2API #58 Amendment #7** without modifying `research/stage22_track1d/` or any frozen repository directory.

> **Epistemic Disclosure (Amendment #7):** Canonical closed-DSL `RuleHost` scores **100.0%** (`38/38`) and is retained as a strong Row-0 baseline. The `< 20%` strong-rule / `>= 80%` LLM thresholds are pre-specified **engineering targets** for the new task suite — **NOT** conference acceptance gates. All solvers, adversaries, and reference interpreters operate on **identical sealed operator-state evidence**, **identical option space**, and the **identical uniform abstention contract** (`zero` extra data, `zero` extra budget, `zero` `policy_ast` access for rule hosts).

## Key Audit Finding on `research/stage22_track1d` (`n = 128`)

Benchmarking a genuinely strong, non-strawman multi-clause adversary (`StrongRuleHost`) against the original `stage22_track1d` benchmark exposes a complete template leak:

| Evaluator | Closed DSL (38q) | `stage22_track1d` `dev64` | `stage22_track1d` `heldout64` | `stage22_track1d` `all128` | Leaks |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `ClosedDSLRuleHost` (Row 0) | 100.0% | 6.3% | 1.6% | 3.9% | — |
| `StrongRuleHost(dev_only_multiclause)` | 100.0% | **100.0%** | 1.6% | 50.8% | 65/128 |
| **`StrongRuleHost(full_adversary)`** | **100.0%** | **100.0%** | **100.0%** | **100.0%** | **128/128 (0 survivors)** |

The original `dev` vs `held_out` separation relied primarily on lexical synonym swaps (`Route from` vs `intermediate forwarding hop`, `Triage rule` vs `Maintenance screen`, `Policy guard` vs `Safety contract`, `What-if jamming` vs `Counterfactual scenario`, `3-tier ranking` vs `Ordered selection protocol`).

## Hardened `Track1D-Hard` Suite (`n = 100`, `20` x `5` Novel Compositional Families)

Because `0/128` items from `stage22_track1d` survived `StrongRuleHost`, this package introduces **`Track1D-Hard`** (`EMFF-S22-TRACK1D-HARD-v1`) over real `int16/2048` ADC complex bursts and prompt-blind sealed `PromptBlindPhysicalFrontend1BT` tables (`T_ORACLE`, `T_EM2`, `T_B0_PHYS`), with **zero overlap** against `stage22_track1d` (disjoint domain prefix, 16 fresh station aliases, disjoint slot-spacing step pool `{8, 12, 16, 21}`, and 5 novel compositional families):

1. `TRIANGLE_HOLONOMY_DIAGNOSIS` — closed 3-hop Z4 holonomy residual and broken-triangle station attribution (`h0`/`h1`).
2. `MULTI_HOP_PATH_ARBITRATION` — two-hop phase composition `(k(src,r) + k(r,dst)) mod 4` with relative cross-slot power thresholds and bottleneck ranking.
3. `COUNTERFACTUAL_DYNAMIC_INTERVENTION` — chained data-dependent node removal + transmit LO phase shift + surviving-graph query.
4. `QUANTIFIED_MAJORITY_CONSENSUS` — quantified all-pairs imaginary/real dominance and strict-majority branching under dynamic node exclusion.
5. `CROSS_WINDOW_DRIFT_POLICY` — early-vs-late (`h0` vs `h1`) Z4 phase drift and amplitude-drop screening.

### Verified Results (`fairness_audit_report.json`)

| Evaluator / Control | `Track1D-Hard` (`n = 100`) | Notes |
| :--- | :---: | :--- |
| `HardOracleSemanticInterpreter` | **100.0%** | Independent AST reference on `T_ORACLE` (`g=4`: `T_EM2` 74.2% vs `T_B0_PHYS` 63.6%, **+10.6 pp**) |
| `ClosedDSLRuleHost` (Row 0) | 2.0% | Canonical 5-task parser + single-task regexes |
| `StrongRuleHost(dev_only_multiclause)` | 2.0% | Strict regex superset of `ClosedDSLRuleHost` |
| **`StrongRuleHost(full_adversary)`** | **2.0%** | Full unrestricted parser bank (29 parse attempts, 0 blacklists); McNemar `98:0` (`p = 3.16e-30`) |
| `StrongRuleHost(full_adversary+Fallback)` | **15.0%** | RF-aware heuristic fallback on unparsed items; McNemar `85:0` (`p = 2.58e-26`) |
| `AlwaysAbstain` / `RandomUniform` / `OptionPrior` | 5.0% / 19.0% / 24.0% | Balanced gold option letters `{A:18, B:20, C:22, D:24, E:16}` |
| `POWER_68` / `NULL_68` controls | **0/63 & 0/63** | Pooled `0/126` (`2.35%` 1s-95% CP UB) for both Oracle and `StrongRuleHost` |
| `WRONG_ROOT` negative control | **64/64 (100% switch)** | Oracle tracks substituted root (`0/64` stale, `4.57%` UB); stale memorizer canary caught `64/64` |

Note: `TRIANGLE_HOLONOMY_DIAGNOSIS` (`20` items) is mathematically gauge-invariant under single-vertex `C4` rotation, so `POWER_68`/`NULL_68` twins (`n = 63` each) draw strictly from phase-variant non-abstention items while `WRONG_ROOT` covers `n = 64` distinct donor roots. `PARSE_ABSTAIN` receives `0` free credit on all gold abstention items (`5/100`).

## Package Files

- [`__init__.py`](__init__.py): Locked spec IDs, family names, and engineering thresholds.
- [`track1d_hard_suite.py`](track1d_hard_suite.py): `Track1D-Hard` real-RF generator, uniform abstention contract, `HardOracleSemanticInterpreter`, prose-completeness auditor, and `POWER_68`/`NULL_68`/`WRONG_ROOT` probes.
- [`strong_rule_host_adversary.py`](strong_rule_host_adversary.py): Non-strawman `StrongRuleHost` adversary, leak partitioner for `stage22_track1d` (`n = 128`), statistical tests, and JSON report CLI.
- [`fairness_audit_report.json`](fairness_audit_report.json): Reproducible finite pure-LF audit receipt (`overall_passed: true`).
- [`tests/test_track1d_hardened.py`](tests/test_track1d_hardened.py): Single-thread CPU unit tests covering leaks, disjointness, seals, tamper rejection, abstention rules, `StrongRuleHost` superset property, controls, and report hygiene.
- [`SHA256SUMS`](SHA256SUMS): POSIX-sorted pure-LF SHA-256 manifest (excluding `SHA256SUMS`).

## Quick Verification

```bash
python -B -m research.stage22_track1d_eval_suite.strong_rule_host_adversary
python -B -m unittest -v research.stage22_track1d_eval_suite.tests.test_track1d_hardened
```
