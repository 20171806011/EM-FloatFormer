# E2E Test Suite Ready

- **Status**: `READY`
- **Track**: M5 — EM-FloatFormer Stages 14B-16 E2E Testing (Iteration 4 — `NEW-7`..`NEW-10` & Proactive Gate Hardening + Live M1 Sync)
- **Infrastructure Spec**: [TEST_INFRA.md](TEST_INFRA.md)
- **Test Suite**: [e2e_tests/test_e2e_stage14_16_contracts.py](e2e_tests/test_e2e_stage14_16_contracts.py)
- **Gate & Integrity Auditor**: [e2e_tests/gate_auditor_e2e.py](e2e_tests/gate_auditor_e2e.py)
- **Fixtures & Resolver**: [e2e_tests/conftest.py](e2e_tests/conftest.py)

---

## Test Runner

Run the Stage 14B-16 E2E suite offline on Windows CPU:

```powershell
$env:KMP_DUPLICATE_LIB_OK="TRUE"
python -m pytest research/stage14_open_signal/e2e_tests -v
```

Run the Stage 14A & M1 unit regression suites:

```powershell
$env:KMP_DUPLICATE_LIB_OK="TRUE"
python -m pytest research/stage14_open_signal/tests -v
```

---

## Coverage Summary

- **Total E2E Tests Collected**: `111` (`106 passed, 5 skipped, 0 failed` in `111.39s`)
- **Stage 14A & M1 Unit Regression Suites**: `33 passed, 0 failed` in `65.13s` ([tests/test_stage14a.py](tests/test_stage14a.py), [tests/test_m1_datasets_and_utils.py](tests/test_m1_datasets_and_utils.py))
- **Pending Progressive Skips (`5`)**: `stage14b_align` (`M2`), `stage15_train` (`M3`), `stage15_eval` (`M3`), `stage16_eval` (`M4`), `plotting` (`M2-M4`) via `MilestoneResolver` (all absent on disk; `colab_utils` module and symbol contracts pass)
- **Remediation & Astra Lock Highlights**:
  - Closed all 17 Iteration 1 Challenger 1 gate-auditor bypasses/type bugs + Reviewer 1/2 minor hardenings (strict numeric/bool typing, no `-1.0` defaults, non-Mapping rejection, 4-cell & bootstrap cross-checks, `ebq_gain_over_frozen` cross-check, `selected_arm == winning_arm`, Stage 16 raw-vs-summary & Wilson cross-checks, exact Wilson endpoint clamping, permutation-invariant `grouped_paired_bootstrap`, narrowed Stage 14B fallback).
  - Closed all Iteration 2 Reviewer 2 & Challenger 1 findings (`NEW-1`/`NEW-2`/`NEW-3`/`NEW-6` + minor hardenings): locked Stage 15 retention bootstrap `alpha` (`<= 0.0125` confirmatory / `<= 0.05` otherwise) with strict-int `bootstrap_seed`/`n_boot >= 100`, prevented Stage 15 `ctx["confirmatory"]` downgrade (`confirmatory_downgrade_not_allowed`), upper-bounded Stage 16 `adverse_num_groups <= min_src_groups`, triggered Stage 16 zero-adverse binomial guard unconditionally on `unsupported_k == 0` or `adverse_groups == 0` with strict-bool `enforce_zero_adverse_binomial`/`enforce_pinned_judges`, hardened Stage 16 raw bootstrap validation (`ValueError`/`TypeError` -> `reasons`), and enforced strict-int spans & finite `offset_hz` in `match_mixture_events_hungarian`.
  - Closed all Iteration 3 Challenger 1 & proactive audit findings (`NEW-7`/`NEW-8`/`NEW-9`/`NEW-10` + shared helper & consistency checks): capped Stage 16 `adj["alpha_adj"]` unconditionally to `(0.0, 0.05]` (`alpha_eff = min(alpha_adj, 0.05)` while keeping `wilson_ci` at `alpha=0.05`), required valid `arms["frozen"]["ebq_unseen_trees_lcb95"]` (`frozen_ebq_baseline_invalid`), enforced strict binary `{0, 1}` outcomes via `_coerce_binary_vector` on Stage 16 `case_ok`/`control_ok`, rejected partial raw-array subsets in both Stage 15 (`retention_{ctx}_incomplete_paired_arrays`, catching `(ValueError, TypeError)`) and Stage 16 (`incomplete_raw_bootstrap_arrays`), rejected `Mapping`/`set`/`frozenset`/non-Sequence/non-1D inputs in `grouped_paired_bootstrap` and `_coerce_binary_vector`, and added Stage 14B `both_correct_exceeds_marginal_acc` plus Stage 16 `acquisition_groups > scored_cases`, `(adverse_groups == 0) <-> (unsupported_k == 0)` consistency, and optional `answerable_coverage >= 0.80` checks.
  - Closed both Challenger 2 vacuity gaps (`ReversibleIQFrontend.forward` `full` mode spec-token non-zero/divergence/reconstruction & `intra_band_chirality_pairs` forward check; explicit negative cross-split `verify_zero_group_overlap` test).
  - Integrated locked Astra Q1-Q7 contracts (`B=1` EBQ multi/single-token continuation & `MilestoneResolver.require_symbol`, Stage 16 zero-adverse binomial UCB & pinned dual-blind ledger validator, Stage 15 `alpha=0.0125` Tango paired noninferiority UCB & exact `299/368/437` concordant break guard, Q5 `8192/1024/7168` earliest-page ownership & `P<=16`/`P<=32` layout, Q6 strict JSON v1 + 7 frozen abstention reasons + Hungarian mixture matching + exact `torch.equal` BF16 C5 collision gate).
- **Repository Hygiene & Immutability**:
  - `research.stage10.common.contracts.check_hygiene` across filtered files under `research/stage14_open_signal/`: `hygiene_hits == 0`
  - `scripts.ci.verify_manifests_and_hygiene.scan_file_hygiene` across `research/stage14_open_signal/**` (including all `.md` relative links): `0` errors
  - Immutable tracked OIDs (`stage9a` `3ea7965fe6fc6add59525401cccd5c1f39ff05e5`, `stage10`, `stage12_pilot`, `stage12_math`, `stage13_pilot`, `.github/workflows/`), legacy manifests, and untracked `stage11_pilot` snapshot: all verified intact

| Tier | Scope | Tests | Passed | Skipped | Failed |
|---|---|---:|---:|---:|---:|
| Tier 1 | Feature Contracts (`>= 5` per group x 7 groups) | 44 | 44 | 0 | 0 |
| Tier 2 | Boundary & Negative Error Cases (`>= 5` per group x 7 groups) | 46 | 46 | 0 | 0 |
| Tier 3 | Cross-Feature Pairwise Interactions + Progressive Milestones | 14 | 9 | 5 | 0 |
| Tier 4 | Real-World E2E Scenarios, Q1 EBQ, & Anti-Cheating Audits | 7 | 7 | 0 | 0 |
| **Total** | [e2e_tests/test_e2e_stage14_16_contracts.py](e2e_tests/test_e2e_stage14_16_contracts.py) | **111** | **106** | **5** | **0** |

---

## Feature Checklist

| Group | `PROJECT.md` / Astra IDs | Tier 1 | Tier 2 | Tier 3 / Tier 4 | Status |
|---|---|---:|---:|---|---|
| `F-FE` | `F1.1`, `F1.4`, `Q6` | 7 | 6 | `T3_01`, `T3_02`, `T3_03`, `T3_07`, `T4_01`, `T4_02`, `T4_07` | Verified Passing |
| `F-DATA` | `F3.1`, `Q5` | 6 | 6 | `T3_04`, `T3_07`, `T4_05` | Verified Passing |
| `F-GATE` | `F2.1`, `F2.3`, `F2.4`, `Q1` | 6 | 5 | `T3_03`, `T4_01`, `T4_02`, `T4_07` | Verified Passing |
| `F-HYG` | `F4.1` | 5 | 5 | `T3_06`, `T4_06` | Verified Passing |
| `F-14B` | `F0.1`, `F0.2`, `F1.2`-`F1.5`, `Q6` | 6 | 6 | `T3_02`, `T3_08[colab_utils]`, `T3_09`, `T4_03` | Auditor & JSON v1 Passing; `stage14b_align` Pending M2 |
| `F-15` | `F2.2`-`F2.7`, `Q4`, `Q6` | 8 | 10 | `T3_05`, `T4_04` | Auditor, Tango, & Hungarian Passing; `stage15_train`/`stage15_eval` Pending M3 |
| `F-16` | `F3.2`, `F3.3`, `Q2` | 6 | 8 | `T4_05` | Auditor, Binomial Guard, & Dual-Blind Ledger Passing; `stage16_eval` Pending M4 |
