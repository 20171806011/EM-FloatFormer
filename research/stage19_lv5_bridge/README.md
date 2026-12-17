# Stage 19 LV5-to-EM-FloatFormer Bridge: Formal Lean 4.36.0 Proofs & Continuous Complex64 `B0` Verification

> **Quick Navigation & Provenance (Where Everything Lives on GitHub)**
> - **Original LV5 Prose Mathematics (Rounds 1–8+)**: branch [`research/dec17-lv5-open-cognition`](https://github.com/20171806011/EM-FloatFormer/tree/research/dec17-lv5-open-cognition/research/lv5-open-dec17) — path `research/lv5-open-dec17/` (Round 8 anchor commit: [`c927fb4d`](https://github.com/20171806011/EM-FloatFormer/tree/c927fb4d40959ea41a4a068765fd0fbc43712f73/research/lv5-open-dec17))
> - **This Package (92-Theorem Lean 4.36.0 Formalization + Continuous `complex64` `B0` Bridge)**: branch [`research/stage19-lv5-em-bridge-lean4`](https://github.com/20171806011/EM-FloatFormer/tree/research/stage19-lv5-em-bridge-lean4/research/stage19_lv5_bridge) — path `research/stage19_lv5_bridge/`
> - **1-to-1 Prose-Theorem $\leftrightarrow$ Lean 4 $\leftrightarrow$ Engineering Traceability Matrix**: **[`THEOREM_TRACEABILITY.md`](THEOREM_TRACEABILITY.md)** (maps every prose manuscript section & theorem to exact Lean 4 theorem names, honest kernel-vs-prose boundaries, and EM-FloatFormer modules)
> - **Cloud GitHub Actions Verification**: [Run `50056477520`](https://github.com/20171806011/EM-FloatFormer/actions/runs/50056477520) (5/5 green jobs: 4 Lean 4.36.0 matrix jobs + Continuous I/Q `B0` suite)

This package directly bridges the 8-round LV5 theoretical frontier ([`research/lv5-open-dec17`](https://github.com/20171806011/EM-FloatFormer/tree/c927fb4d40959ea41a4a068765fd0fbc43712f73/research/lv5-open-dec17)) into EM-FloatFormer's **Stage 18 $\to$ Stage 19** engineering mainline (`B0` prompt-blind $U(1)$ physical coherence operator + `B-Struct` 8L LoRA candidate on [`research/stage10-obs-to-operator-v2`](https://github.com/20171806011/EM-FloatFormer/tree/research/stage10-obs-to-operator-v2)), while closing the formalization gap with **92 machine-verified Lean 4.36.0 (`mathlib4 @ fc4f59e5`) public theorems** compiled under `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`/`unsafe`/custom `axiom`, and strict 3-axiom whitelist `{propext, Classical.choice, Quot.sound}`.

> All experiments use an isolated domain prefix `EMFF_STAGE19_LV5_BRIDGE_V1` (100% disjoint from Stage 15–18 holdouts and existing training/eval pipelines). Pre-registered predictions were frozen in [`PREREGISTERED_PREDICTIONS.json`](PREREGISTERED_PREDICTIONS.json) prior to executing simulations.

---

## 1. Machine-Verified Lean 4.36.0 Formalization Suite (`formal/`)

Every module passes `scripts/ci/stage19_lv5_lean_audit.py` locally and on GitHub Actions (`.github/workflows/stage19-lv5-bridge-lean.yml`) with 1:1 `#print axioms` coverage across all **92 public theorems**:

| Module | Theorems | Scope & Key Theorems |
|---|---:|---|
| [`LV5_01_ChannelFactorization.lean`](formal/LV5_01_ChannelFactorization.lean) | **14** | General adaptive multi-channel factorization $R_n(B,r) = \rho_r D_n(B)$ (all-miss tree collapse, conditional pushforward lower bound, independent mix upper bound, deterministic pigeonhole, 1-bit prior-cue breakdown); EM-FloatFormer `B0` global/local $U(1)$ gauge transform, **$k=3$ Bargmann triangle holonomy local $U(1)^3$ invariance**, `POWER_68` annihilation, and $k=2$-matched vs $k=3$-chirality non-equivalence witness. |
| [`LV5_02_HermiteMarginalLaw.lean`](formal/LV5_02_HermiteMarginalLaw.lean) | **39** | Core engine of Round 8 `MARGINALS.md`: exact Gaussian moment functional & Stein identity, **all-order Hermite orthogonality** ($\mathbb{E}[\mathrm{He}_m \mathrm{He}_n] = 0$, $\mathbb{E}[\mathrm{He}_n^2] = n!$), exact largest roots $0 < 1 < \sqrt{3} < \sqrt{3+\sqrt{6}}$ for $k=1..8$, Gauss–Hermite quadrature & halfspace strict positivity ($j=1,2,3$), $(X - r + \eta)T^2$ converse witness + finite moment-matching tail & counting bridge, and Section 6 $k \le 2$ oriented asymmetric-step covariance matching with KL cancellation. |
| [`LV5_03_MomentsAndCalibrationWall.lean`](formal/LV5_03_MomentsAndCalibrationWall.lean) | **20** | Core engine of Round 4 `MOMENTS.md`, Round 5 `COMPOSITION.md`, and Round 6 `METADATA.md`: symmetric constant-diagonal projection ($\|f\|_\infty \le \sqrt{D}\|f\|_2$, positive mass $\ge 1/(2D)$), deleted-distribution exact moment-hull repair ($\ell = 8D\delta$, $\mathrm{TV}(P_0, U) \le (1+8D)\delta$), adaptive cheap-preview $m$-reveal TV coupling & calibration wall, exact discrete piecewise-linear convex Jensen bound $L_a(\mathbb{E}[M]) \le \mathbb{E}[a^M]$, external metadata counting lower bound, and 3-world counterexample where an expensive perfect calibration is strictly infeasible while cheap 1-bit calibration succeeds. |
| [`LV5_04_FallibleReferenceAndTimingFlip.lean`](formal/LV5_04_FallibleReferenceAndTimingFlip.lean) | **19** | Core engine of Stage 19 engineering modules: continuous `0%..40%` (including `0%` vs `20%`) identical-log correlated-reference blind-spot family & auditor impossibility, locked `(primary, context)` row-space inversion & tight TV amplification bound, continuous-drift early-vs-late exact trichotomy, dual minimax-optimal private randomized timing breakthrough ($\alpha^* = (l_0-l_1)/((e_1-l_1)+(l_0-e_0))$) & exposed-coin collapse, and $\mathcal{F}_{t-1}$-predictable adaptive Horvitz–Thompson priced sequential blind audit conservative envelope. |
| **Total** | **92** | **100% Lean 4.36.0 Kernel Verified (`-DwarningAsError=true`, `{propext, Classical.choice, Quot.sound}` only)** |

---

## 2. Direct Engineering Feedback into EM-FloatFormer (`Stage 18 -> Stage 19`)

All three engineering suites execute directly on real **8192-sample `complex64`** pages processed by EM-FloatFormer's prompt-blind `B0` operator (`extract_prompt_blind_operator_state`) and Stage 18's `render_s18_struct_table`. Full production results are archived in [`results/stage19_lv5_bridge_report.json`](results/stage19_lv5_bridge_report.json) (**`19/19` pre-registered acceptance gates PASSED**; `pytest` **6/6 PASSED**):

### E1 · Shared-LO Drift Timing Reversal, Private Minimax Breakthrough & Multi-Query `B0` Reuse ([`drift_timing_flip.py`](drift_timing_flip.py))
- **Equal-SNR (`-12.0 dB/sample`), Equal-Total-Sample (`512` samples/burst) `B0` Timing Reversal** (`n = 2,000`/drift point, `100.0%` prompt-blind energy detector OK, `POWER_68` negative control `51.29%`):
  - Analytical crossover threshold: **`0.6784 rad`** vs empirical `B0` crossover: **`0.7042 rad`**.
  - Low drift (`0.00 rad`): Early `B0` **`2.60%`** (theory `2.85%`) vs Late `B0` **`8.85%`** (theory `8.93%`) — **Early wins**.
  - High drift (`1.40 rad`): Early `B0` **`30.45%`** (theory `30.23%`) vs Late `B0` **`9.25%`** (theory `8.93%`) — **complete reversal to Late**.
- **Two-World Unknown-Regime Private Randomized Timing Minimax** (`n = 3,000`/world, $\alpha^* = 0.3276$):
  - Pure Early worst-case error: **`23.23%`**; Pure Late worst-case error: **`15.37%`**;
  - **Private Randomized Timing worst-case error: `12.30%`** (`-10.93 pp` vs Early, `-3.07 pp` vs Late);
  - Exposing the timing coin collapses worst-case error back to **`17.94%`**.
- **Multi-Query Sealed `B0` Reuse with 1 Fresh Reread Credit** (`n = 3,000`, equal `512` sealed + `256` fresh samples):
  - Nonuniform sealed allocation + on-demand reread lowers joint 2-query error from **`15.13%`** (uniform) to **`13.10%`** (`-2.03 pp`).

### E2 · Stage 19 Production Three-Layer Audit Gate ([`fallible_audit_gate.py`](fallible_audit_gate.py))
- **Zero-Metadata-Leak Verifier for `B-Struct`**: Verifies `render_s18_struct_table` has exact byte-level parity with `B-Cont` (zero hidden `status=` / `detected=` tokens), catches injected-leak negative controls fail-closed, and reports the Round 6 external hint tax (`q=4: 19 bits`, `q=8: 151 bits`).
- **Correlated Fallible Reference `0%` vs `20%` Blind-Spot Audit** (`n = 8,000`/arm, `64/64` continuous `B0` clean verified):
  - Marginal observed logs are indistinguishable (`TV = 0.0086`, both arms show `~80%` agreement and `~80%` marginal reference accuracy).
  - Locked `(yhat, context)` row-space inversion + TV amplification (`tv = 0.01`, threshold `15%`) cleanly separates Healthy (conservative upper bound **`2.92%`**, `CERTIFIED_HEALTHY_BELOW_THRESHOLD`) from Broken (conservative lower bound **`16.65%`**, `CERTIFIED_BROKEN_ABOVE_THRESHOLD`).
- **Priced Sequential Blind Auditor** (`n = 2,000`, hard budget `400`): Freezes primary + fallback predictions via SHA-256 before sampling; when budget exhausts at request 1,618 (`382` uncovered), naive covered-only HT reports `5.44%` (missing post-exhaustion degradation to true `13.95%`), whereas the fail-closed envelope **`[0.00%, 32.47%]`** conservatively covers truth.

### E3 · Hermite-Root $k=2 \to k=3$ Storage Tax Mapped to `B0` $U(1)$ Bargmann Holonomy ([`holonomy_k2_vs_k3_budget.py`](holonomy_k2_vs_k3_budget.py))
- **Continuous 8192-Sample `complex64` `B0` Gauge Audit** (`n = 64` pages): Global $U(1)$ pairwise coherence error `1.78e-8`; independent local $U(1)^3$ Bargmann holonomy error `1.25e-8` (while pairwise phases shift by `>= 0.114`).
- **$k=2$-Modulus-Matched / $k=3$-Chirality-Opposite `B0` Twins**: Pure-imaginary $\mathbb{CP}^1$ twin pages have `0.0` pairwise modulus difference and byte-identical `POWER_68` hashes (`chirality_gap = 0.0`), yet quantized `B0` recovers normalized Bargmann chirality **`+1.000` vs `-1.000` (exact gap `2.000`)**.
- **Exact Rational `BSC(48, 1/4)` Witnesses & Stage 19 Streaming Slot Table**: Exact expectations **`-27/2`** ($k=3$) and **`-27/8`** ($k=4$) confirmed; stepping from $k=2$ pairwise coherence ($r_1=0$) to $k=3$ Bargmann holonomy closure ($r_2=1$) incurs an irreducible second-order dispersion tax of `+3.57 / +7.15 / +14.30 / +28.59 bits` across `16 / 64 / 256 / 1024` frames (`d_eff = 0.15`).

---

## 3. Offline Reproduction Commands

```bash
# 1. Unit & pre-registered continuous I/Q tests (fast CI mode)
PYTHONPATH=. python -B -m pytest research/stage19_lv5_bridge/tests/test_stage19_lv5_bridge.py -v

# 2. Full production pre-registered continuous I/Q report (19/19 gates)
PYTHONPATH=. python -B research/stage19_lv5_bridge/run_stage19_lv5_bridge.py

# 3. Strict Lean 4.36.0 kernel & axiom audit across all 4 modules (92 public theorems)
python -B scripts/ci/stage19_lv5_lean_audit.py --mathlib-dir <path-to-mathlib4-fc4f59e5>
```
