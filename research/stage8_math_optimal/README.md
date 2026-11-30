# Stage 8: Complete Mathematical Closure (`M1–M9`) & Pre-Registered Optimal Experimental Protocol

This directory contains the complete, numerically falsification-certified, and **Lean 4.36.0 + Mathlib4 kernel-verified** mathematical closure of all **9 open mathematical problems (`M1–M9`)** from `docs/OPEN_QUESTIONS.md` (and their coupled structural technical problems `T3–T13, T18–T20`), together with the resulting **pre-registered Stage 8 Optimal Experimental Protocol** (`Stage 8A` `$0`-GPU CPU/Real-SDR + `Stage 8B` single-L4 `<= 3.36 CU` GPU waterfall).

## Directory Map

| Path | Contents |
|---|---|
| [`REPORT.md`](REPORT.md) | Executive report: `M1–M9` closure matrix, Lean 4.36.0 audit ledger (`117` root theorems, `0` warnings, `0` `sorry`), explicit machine-checked vs written-bridge boundary, and `T3–T20` -> Stage 8A/8B optimal experimental mapping |
| [`theory/M8_MEMORY_TRADEOFF.md`](theory/M8_MEMORY_TRADEOFF.md) | Cluster alpha: `M8` + `T5/T6/T7/T8` (hybrid CVaR/KL leakage converse, alternating-sign dichotomy, binary Wyner-Ziv 4-tier hierarchy, 3-region Gaussian phase diagram, T7 hidden provenance & non-Gaussian 4th cumulant) |
| [`theory/M6_M7_T11_HOST_FRONTIER.md`](theory/M6_M7_T11_HOST_FRONTIER.md) | Cluster gamma: `M6` + `M7` + `T10/T11/T12/T19/T20` (ln-free master readout frontier, unrestricted `beta=7/8` obstruction, quantized deep ReLU, zero-sqrt BSS `r(sqrt(K)+1)^2` replay, uniform-prior Carleman separation, T11 5-term telescoping & strict host-advantage) |
| [`theory/M9_M5_FEEDBACK_IDENT.md`](theory/M9_M5_FEEDBACK_IDENT.md) | Cluster beta: `M9` + `M5` + `T3/T4/T9/T13/T18` (7-param confound operator, exact all-order QPSK/BPSK ambiguity curves, rank-1 `k`-probe Fisher attainment, minimax transfer cone & moments-only soft-thresholding, Huber-Chernoff anti-collapse, covariance-orthogonal surgical revision, exact `Theta(1)` M5 one-shot rate & fold floor) |
| [`theory/M1_M2_M3_M4_FRONTIER.md`](theory/M1_M2_M3_M4_FRONTIER.md) | Track B pure-math frontier: `M1` (All-Scale Arithmetic Packing & irrational row-space existence/noiseless equivalence), `M2` (continuum exact slope `1` & `(delta, sigma)` diagram + boundary constant trap), `M3` (unconditional `7/8` for every fixed finite real `Q`, zero Diophantine assumption), `M4` (`K`-uniform `O(1)` adaptive/preselected equivalence & irremovable `(1/2) log2 log2(1/eps)`) |
| [`lean4/Stage8Math/`](lean4/Stage8Math/) | All 5 final Lean 4.36.0 + Mathlib4 modules (`Prelude.lean` + 4 cluster modules = **`117` verified root theorems**, `6,541+` lines, `0` warnings, `0` `sorry`, strictly `[propext, Classical.choice, Quot.sound]`) |
| [`falsifier/`](falsifier/) | Independent reproducible Python numerical falsification suites (`test_m8_v2.py`, `test_m6_m7_t11_v2.py`, `test_m9_m5_v2.py`, `test_m1_m4_v2.py`) and JSON certification reports (`0` counterexamples across all 4 clusters) |
| [`protocol/`](protocol/) | Locked pre-registered Stage 8 Optimal Experimental Protocol (`STAGE8_OPTIMAL_PROTOCOL.md`), machine-readable specs (`stage8a_cpu_spec.json`, `stage8b_gpu_spec.json`), and verified power/VRAM/CU audit (`verify_protocol_math.py`, `protocol_math_audit.json`) |
| [`MANIFEST.sha256`](MANIFEST.sha256) | Cryptographic SHA-256 manifest covering every file in `research/stage8_math_optimal/` |

## Quick Verification Commands

```powershell
# 1. Verify protocol mathematics, sample sizes, BF16 shortcut footprint, and Colab L4 CU budgets
python research/stage8_math_optimal/protocol/verify_protocol_math.py

# 2. Re-run independent numerical falsification suites (pure CPU, 0 counterexamples)
python research/stage8_math_optimal/falsifier/test_m8_v2.py
python research/stage8_math_optimal/falsifier/test_m6_m7_t11_v2.py
python research/stage8_math_optimal/falsifier/test_m9_m5_v2.py
python research/stage8_math_optimal/falsifier/test_m1_m4_v2.py

# 3. Cold-verify all 5 Lean 4.36.0 + Mathlib4 modules (requires local Mathlib4 workspace)
powershell -ExecutionPolicy Bypass -File research/stage8_math_optimal/lean4/verify_stage8.ps1
```
