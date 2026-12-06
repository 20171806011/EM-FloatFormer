# Stage 13 E2E Test Readiness (`TEST_READY.md`)

- **Status**: `READY_WITH_OPEN_M1_DEFECT`
- **Track**: M0 E2E Testing Track (`research/stage13_pilot/tests_e2e/`)
- **Infrastructure Spec**: `research/stage13_pilot/TEST_INFRA.md`
- **Last Verified**: `2026-12-05T01:05:35Z` (Iteration 3)

---

## 1. Executive Summary

The full Stage 13 E2E test suite (`219` tests across Tiers 1–4) is verified in Iteration 3 against the latest M1 modules (including `00:24:52Z–00:32:39Z` updates), after fixing the inline `probe` `SyntaxError` in `test_t2_f16_05` and strengthening `idx_ans > idx_s1` / finiteness / `any_grad` checks in `test_t1_f04_03` and `test_t2_f04_03`. The suite is dual-runner compatible (`run_e2e.py` and `pytest`), hygiene-clean (`HYGIENE_HITS == 0`, `AST_MASKED_ASSERTS == 0`), and enforces `MilestoneResolver` strict absence-vs-broken gating across M1, M2, M3, and live GPU artifacts:

- All **144** self-contained and M1 mock/CPU/CLI E2E tests **PASS** (`0` test harness failures, `0` errors).
- **73** tests **SKIP** cleanly via `MilestoneResolver` (`55` `[Pending M2]` + `16` `[Pending M3]` + `2` `[Pending M2 GPU Run]`) because M2 (`query_heads`, `attribution_v13`, `neural_worker_v13`), M3 (`c5_channel_experiment`), and Phase 2/3 live GPU artifacts (`results_phase2_seed1/`, `results_phase3_seed1/`) are not yet present on disk.
- **2** live Phase 1 GPU report verifier tests (`test_t1_f08_05_live_phase1_report_gate_if_present` and `test_t4_s08_live_gpu_report_verifier_phase1`) un-skipped when `results_phase1_seed1/stage13_report.json` (`started_utc=2026-12-04T23:31:03Z`, `finished_utc=2026-12-04T23:40:51Z`, Colab `A100`) landed, and **genuinely FAILED** on the open M1 Phase 1 Arm O training gate defect (`status="STOP_FLAG_OR_FORMAT"`, `legal_rate=0.944 < 0.99`, `thresh_flip_both_acc=0.125 < 0.85`, `dir_flip_both_acc=0.344 < 0.85`, `promote_to_phase2=False`).

---

## 2. Exact Observed Test Runs

### 2.1 Iteration 3 `run_e2e.py` Full Run (Post-Edit, Live Phase 1 GPU Artifact Present)

Command:
```bash
python -B research/stage13_pilot/tests_e2e/run_e2e.py --tier all --verbose
```

Observed at `2026-12-05T01:03:45Z` (exit code `1` due to open M1 Phase 1 GPU gate failure, `685.256s`):

| Tier | File | Total | Passed | Skipped | Failed | Errors |
|---|---|---:|---:|---:|---:|---:|
| Tier 1 | `research/stage13_pilot/tests_e2e/test_tier1_features.py` | 95 | 63 | 31 | 1 | 0 |
| Tier 2 | `research/stage13_pilot/tests_e2e/test_tier2_boundaries.py` | 93 | 63 | 30 | 0 | 0 |
| Tier 3 | `research/stage13_pilot/tests_e2e/test_tier3_interactions.py` | 21 | 13 | 8 | 0 | 0 |
| Tier 4 | `research/stage13_pilot/tests_e2e/test_tier4_scenarios.py` | 10 | 5 | 4 | 1 | 0 |
| **Total** | `research/stage13_pilot/tests_e2e/` | **219** | **144** | **73** | **2** | **0** |

- Failing cases (both real M1 live-GPU Phase 1 Arm O gate failures):
  1. `TestTier1Features::test_t1_f08_05_live_phase1_report_gate_if_present` -> `AssertionError: 0.125 not greater than or equal to 0.85`
  2. `TestTier4Scenarios::test_t4_s08_live_gpu_report_verifier_phase1` -> `AssertionError: 0.125 not greater than or equal to 0.85`

### 2.2 Iteration 3 `pytest`, Strict Purity Gate, & Static Scans

Commands:
```bash
python -B -m pytest research/stage13_pilot/tests_e2e --collect-only -q
python -B -m pytest research/stage13_pilot/tests_e2e/test_tier2_boundaries.py research/stage13_pilot/tests_e2e/test_tier3_interactions.py -v
python -B research/stage13_pilot/tests_e2e/run_e2e.py --tier 4 --feature T4_S10 --strict-no-skip --verbose
```

Observed at `2026-12-05T01:05:35Z`:
- Collection: `219 tests collected in 5.20s` (`exit 0`).
- Tier 2 + Tier 3 `pytest`: `76 passed, 38 skipped in 99.92s` (`exit 0`).
- `T4_S10` strict-no-skip purity/hygiene check: `total=1 passed=1 skipped=0 failed=0 errors=0 duration_s=5.285` (`exit 0`).
- `test_t2_f16_05` AST `probe` compile + tempdir mock `neural_worker_v13.py` subprocess check: `PROBE_COMPILE_OK`, `SUBPROC_RC: 0`, `CAUGHT_BANNED_OK` (`Ran 1 test in 0.379s, OK`).
- AST masked-assertion scan across `test_tier{1,2,3,4}_*.py`: `AST_MASKED_ASSERTS: 0`.
- Hygiene scan (`contracts.check_hygiene` + CI `scan_file_hygiene`): `HYGIENE_HITS == 0` across all `32` non-ignored files under `research/stage13_pilot/` (including all `9` M0 files).

---

## 3. 18-Feature Coverage Matrix (`F01`–`F18`)

| ID | Feature | Milestone | Tier 1 | Tier 2 | Tier 3 / Tier 4 | Current Status |
|---|---|---|---|---|---|---|
| `F01` | Selective-Window RF Gating (`is_rf`, `P1/P2=0`) | M1 | 5 | 5 | `T3_01`, `T3_02`, `T3_07` | Passing |
| `F02` | Isometric `W_E` Init + `W_E` Whitening Guard (`kappa^2=1`) | M1 | 5 | 5 | `T3_03`, `T3_20` (M2) | M1 passing; M2 (`T3_20`) skipped |
| `F03` | Exact Pair-Consistency Scoring (`P1/P2/P3`) | M1 | 5 | 5 | `T3_01`, `T3_17` | Passing |
| `F04` | Symmetrized Loss Weighting (`1x`, no desync band) | M1 | 5 | 5 | `T3_02`, `T3_06` | Passing |
| `F05` | Constant-Norm `phi(E)` (`S^K` / `(K+1)`-dim + `sqrt(E)` + skew bilinear) | M1 | 5 | 5 | `T3_04`, `T3_05` | Passing |
| `F06` | Scaled Isometric Write (`W_E^T W_E = beta^2 I`) + RMSNorm Stability | M1 | 5 | 5 | `T3_03`, `T3_04` | Passing |
| `F07` | Phase 1 Warmup + `R_F` Depth Ablation Variants | M1 | 5 | 5 | `T3_05`, `T3_07` | Passing |
| `F08` | Oracle Arm O Gate (`>= 85%` on locked flips) | M1 | 6 | 5 | `T3_06`, `T3_18`, `T4_S01`, `T4_S06`, `T4_S08` | Mock passing; live GPU (`results_phase1_seed1/`) **FAILED** (`0.125 < 0.85`, `promote_to_phase2=False`) |
| `F09` | Equivariant Cross-Attention + Softmax Query Head `Q` | M2 | 5 | 5 | `T3_08`, `T3_09`, `T3_11`, `T3_12`, `T4_S02` | Pending M2 (`query_heads`) |
| `F10` | Decaying Reverse-KL Barrier (`0.5 -> 0.1` steps `33..64`, hold `0.1`) | M2 | 5 | 5 | `T3_08`, `T3_10`, `T4_S02` | Pending M2 (`query_heads`) |
| `F11` | Independent Optimizer Groups + Per-Group Gradient Clipping | M2 | 5 | 5 | `T3_09`, `T3_10`, `T4_S02` | Pending M2 (`query_heads`) |
| `F12` | Arm `B+` vs `B0` + Anti-Constant Certificate + G5 | M2 | 5 | 5 | `T3_11`, `T3_13`, `T3_17`, `T4_S02`, `T4_S04`, `T4_S09` | Pending M2 (`query_heads` / `attribution_v13`) |
| `F13` | U3 Multi-Channel Packet Protocol (`U3P0/U3P1` + `0x61` fallback) | M1 (`packet_codec`) + M2/M3 | 7 | 6 | `T3_12` (M2), `T3_14` (M3), `T3_15` (M1), `T4_S03` (M3), `T4_S04` (M2) | M1 `packet_codec` passing; M2/M3 skipped |
| `F14` | Coherent-Phase 4D `J` Channel Experiment (C5) | M3 | 6 | 6 | `T3_14`, `T4_S03`, `T4_S09` | Pending M3 (`c5_channel_experiment`) |
| `F15` | Gate 0 Pure-Text Bitwise-Exact Audit (`max KL == 0.0`) | M1 | 5 | 5 | `T3_16`, `T3_18`, `T4_S01`, `T4_S05`, `T4_S08` | Passing |
| `F16` | FP64 Kernel, Two-Sided Erased, 2x2 Attribution & Isolated Worker | M1 (+M2 worker/attr) | 6 | 6 | `T3_13` (M2), `T3_15`, `T3_16`, `T3_20` (M2), `T4_S01`, `T4_S04` (M2), `T4_S05`, `T4_S08` | M1 audits passing; M2 worker/attribution skipped |
| `F17` | Zero-Leak Colab BF16-Only Launcher & Cleanup | M1 | 5 | 5 | `T3_19`, `T4_S06`, `T4_S07` | Passing |
| `F18` | Hygiene (`HYGIENE_HITS == 0`), Purity & Frozen Immutability | Self-Contained + M1 | 5 | 5 | `T3_19`, `T3_21`, `T4_S07`, `T4_S08`, `T4_S09`, `T4_S10` | Passing |

---

## 4. Runner Commands & Milestone Gating

- Run all tiers via standalone runner:
  `python -B research/stage13_pilot/tests_e2e/run_e2e.py --tier all --verbose`
- Run strict mode (requires all M1–M3 modules and Phase 1–3 GPU reports, skips fail):
  `python -B research/stage13_pilot/tests_e2e/run_e2e.py --tier all --strict-no-skip --verbose`
- Run single tier or feature filter:
  `python -B research/stage13_pilot/tests_e2e/run_e2e.py --tier 1 --feature F05 --verbose`
- Run via `pytest`:
  `python -B -m pytest research/stage13_pilot/tests_e2e -v`

### Pending Skip Inventory (73 Tests When Live Phase 1 Exists)
- `[Pending M2]` (`55` tests: `23` Tier 1 + `23` Tier 2 + `7` Tier 3 + `2` Tier 4): awaiting `query_heads.py`, `attribution_v13.py`, and `neural_worker_v13.py` under `research/stage13_pilot/`.
- `[Pending M3]` (`16` tests: `7` Tier 1 + `7` Tier 2 + `1` Tier 3 + `1` Tier 4): awaiting `c5_channel_experiment.py` under `research/stage13_pilot/`.
- `[Pending M2 GPU Run]` (`2` tests): `test_t1_f12_05_live_phase2_calibrated_thresholds_if_present`, `test_t4_s09_live_gpu_report_verifier_phase2_and_phase3` awaiting `results_phase2_seed1/stage13_report.json` (and `results_phase3_seed1/stage13_report.json` for `T4_S09`).
- `test_t1_f08_05_live_phase1_report_gate_if_present` and `test_t4_s08_live_gpu_report_verifier_phase1` automatically activate whenever `results_phase1_seed1/` exists on disk and currently report the open M1 Phase 1 Arm O failure.
