# Stage 13 E2E Test Infrastructure (`research/stage13_pilot/tests_e2e/`)

## 1. Purpose & Opaque-Box Design
`tests_e2e/` is an independent, requirement-driven, opaque-box 4-tier E2E test suite verifying all 18 Stage 13 features (`F01`–`F18`) strictly against `.agents/teamwork/ORIGINAL_REQUEST.md` and `.agents/teamwork/orchestrator_1/PROJECT.md` Interface Contracts.

- **No implementation coupling**: Tests import only public contract symbols and invoke CLI entrypoints (`run_stage13_pilot.py`, `neural_worker_v13.py`, `launch_colab_stage13.py`) as subprocesses.
- **Safety & Isolation**: Zero reads of `stage10_private_truth/`, zero local Lean invocations, and zero live Colab GPU launches (launcher tests mock the `colab` CLI offline).
- **Hygiene Cleanliness**: Test source code and documentation maintain `HYGIENE_HITS == 0` (negative leak payloads are constructed dynamically at runtime rather than embedded as literal paths, emails, or token strings).

## 2. Directory Layout
- `research/stage13_pilot/TEST_INFRA.md` — this infrastructure specification
- `research/stage13_pilot/TEST_READY.md` — coverage summary, exact runner commands, and 18-feature checklist
- `research/stage13_pilot/tests_e2e/`
  - `__init__.py` — package marker for dual `unittest` and `pytest` discovery
  - `harness.py` — strict `MilestoneResolver`, allowlist/challenge/packet fixtures, mock backbone helpers, subprocess runners, and hygiene wrappers
  - `run_e2e.py` — standalone CLI runner (`--tier {1,2,3,4,all}`, `--feature`, `--verbose`, `--json-summary`, `--strict-no-skip`; exit `0` on pass/skip in progressive mode, nonzero on fail/error)
  - `test_tier1_features.py` — >= 93 Tier 1 tests (>= 5 per feature `F01`–`F18`)
  - `test_tier2_boundaries.py` — >= 93 Tier 2 tests (>= 5 per feature `F01`–`F18`, including boundary value analysis and negative error-handling tests)
  - `test_tier3_interactions.py` — >= 20 Tier 3 pairwise cross-feature interaction tests spanning `R1`–`R6`
  - `test_tier4_scenarios.py` — >= 10 Tier 4 real-world end-to-end pipeline scenarios

## 3. Feature Inventory (`F01`–`F18`)
| ID | Feature | Milestone | Phase |
|---|---|---|---|
| `F01` | `R_F` Primitive-Gated Routing (zero P3 flags in P1/P2) | M1 | Phase 1 |
| `F02` | `R_E` Equal-Norm Orthogonalization ($\kappa_2(G)=1$) | M1 | Phase 1 |
| `F03` | P2 Consistency Evaluator Fix (`S1:A ANS:B` illegal) | M1 | Phase 1 |
| `F04` | `1x` `S1`/`ANS` Decision Weight Symmetrization | M1 | Phase 1 |
| `F05` | Constant-Norm $(K+1)$-Dim Encoding $\varphi(E)$ | M1 | Phase 1 |
| `F06` | Scaled Isometric Disjoint Write $W_E^\top W_E = \beta^2 I$ | M1 | Phase 1 |
| `F07` | $\sqrt{E}$ vs $z(E)$ Unit Control & Depth Diagnostics | M1 | Phase 1 |
| `F08` | Oracle Arm O Promotion Gate (`thresh_flip >= 85%`, `dir_flip >= 85%`) | M1 | Phase 1 |
| `F09` | Pattern-Shared Cross-Token Softmax Query Head | M2 | Phase 2 |
| `F10` | Decaying Uniform Reverse-KL Barrier (tapered, no step-32 cliff) | M2 | Phase 2 |
| `F11` | Separate Readout vs Query Gradient Clipping | M2 | Phase 2 |
| `F12` | Labeled `B+` (`supervised_query_grounding`) & Pure `B0` Control | M2 | Phase 2 |
| `F13` | U3 Native `(Re, Im)` Readout & Per-Window Gating | M3 | Phase 3 |
| `F14` | Controlled Coherent $J$ & $3d-2$ Anchor-Star Channel Experiment | M3 | Phase 3 |
| `F15` | Gate 0 Pure-Text Invariance (`128` rows, `8` steps, `KL=0.0`) | M1–M3 | All |
| `F16` | FP64 Kernel Audit (`>=512` pts) & Subprocess Isolation Guard | M1–M3 | All |
| `F17` | Zero-Leak Colab Launcher & Guaranteed Cleanup (`Active assignments: 0`) | M1–M4 | Infra |
| `F18` | Repo Purity, Frozen-Path Immutability & Hygiene (`HYGIENE_HITS == 0`) | M4 | Final |

## 4. `MilestoneResolver` Skip vs Failure Semantics
`harness.MilestoneResolver` enforces strict milestone gating without namespace-package traps:
1. Module presence is checked directly via `(STAGE13_DIR / f"{mod_name}.py").is_file()` or `(STAGE13_DIR / mod_name / "__init__.py").is_file()` (no dependency on `research/stage13_pilot/__init__.py`).
2. If a target module file under `research/stage13_pilot/` **does not exist on disk yet**, `MilestoneResolver` emits a clean `unittest.SkipTest` (exit code `0`).
3. If the module file **exists on disk** yet raises `SyntaxError`, `ImportError`, runtime import errors, or omits required contract symbols, `MilestoneResolver` **FAILS** loudly via `AssertionError` (never silently masks broken code as a skip).
4. Live-GPU report verifiers (`results_phase{1,2,3}_seed1/`) skip cleanly when live Colab artifact directories are not yet present on disk, and FAIL if a directory exists without its expected report or fails calibrated thresholds.

## 5. Execution Commands
```bash
python -B research/stage13_pilot/tests_e2e/run_e2e.py --tier all --verbose
python -B -m pytest research/stage13_pilot/tests_e2e -v
```
