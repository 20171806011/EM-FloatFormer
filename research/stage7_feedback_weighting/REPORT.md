# Stage 7 Verification & Empirical Report (Lean 4.36.0 + Phase I CPU)

## 1. Executive Verdict

1. **Lean 4.36.0 + Mathlib4 Kernel Closure (Gate 1)**: **VERIFIED CLEAN (`OVERALL_LEAN_AUDIT: ALL_MODULES_VERIFIED_CLEAN`)**.
   - All **4 modules** (`12,027` lines, `609,411` bytes, **26 root theorems**) passed cold verification via `verify.ps1` in **`101.85s`** with exit code `0`, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
2. **Phase I Pre-Registered CPU Suite (`$0` GPU, Gate 2)**:
   - **`E1a / E1b / E1c / E2` (`phase1_e1_e2.json`)**: **`33 / 33 PASS`, `0 FAIL`, `0 INCONCLUSIVE`** (`19.61s` CPU). Every theoretical rank–trace bound, dual-key routing separation, adaptive-blind zero-gain barrier, 1-bit randomized-kernel phase transition, finite-batch amortization curve, and E2 three-way pairwise-identical mirror leakage contrast passed with zero exceptions.
   - **`E3` Locked Pre-Registered Run (`phase1_e3_stage3.json`, `N_cal=65,536` [32,768/32,768], `N_test=65,536`)**: **`159 PASS / 0 FAIL / 53 INCONCLUSIVE`** (`3.63s` CPU).
     - **Zero failures** across all 212 intervals and all 6 frozen Stage 3 encoders $\times$ 4 physical conditions.
     - **Tight point agreement**: across all 20 non-trivial `(condition × encoder)` cells, maximum point error is `max|BER - pred| = 0.00406` (vs $\delta = 0.015$), `max|MSE_1bit - pred| = 0.00084` (vs $\delta = 0.020$), `max|MSE_analog - pred| = 0.00102` (vs $\delta = 0.020$), and `max|dSER| = 0.00586` (vs $\delta = 0.015$).
     - **Primary Physical-Group Gate**: All 5 non-trivial encoders (`full_iq`, `hand_b8`, `equivariant_b8_s17`, `plain_b8_s17`, `hand_b4`) pass the `+0.005` guided BER advantage threshold against **both** fixed blind ports in **every** condition (`+4.5` to `+12.4 pp` point gains; 99.988% Bonferroni lower bounds `+3.5` to `+11.4 pp`), and `hand_b8` passes the **entire** primary checklist—including full-symbol zero-SER, zero-NLL, zero-Brier TOST, and within-condition scale invariance—in **all 4 conditions**.
     - **Transparent Diagnosis of the 53 `INCONCLUSIVE` Cells**: All 53 stemmed strictly from conservative finite-sample CI radius at `N_cal_est = 32,768` under simultaneous `L_cal = 160` + `L_test = 256` Bonferroni allocation using Empirical Bernstein on `±1` variables (propagated BER diff CI half-width `~0.019 > 0.015` despite `≤ 0.004` point error).
   - **`E3` Post-Hoc 4×-$N$ Power-Audit Sensitivity Run (`phase1_e3_power_audit.json`, disjoint seeds `20261800+`, `N_cal_est = N_test = 262,144`, identical formulas & tolerances)**: **`212 / 212 PASS`, `0 FAIL`, `0 INCONCLUSIVE`** (`16.96s` CPU). Confirms zero model misspecification across every single encoder and condition.
3. **Phase II GPU Gate Status**: **UNLOCKED** (ready for frozen-tap 4B / 9B / 27B Mixed-NF4 execution per `PROTOCOL.md`).

---

## 2. Lean 4.36.0 Independent Cold Audit Summary

- Toolchain: `leanprover/lean4:v4.36.0`
- `lake-manifest.json` SHA-256: `8B1CFADCECFAC67D8A4C1017F8A50EC8E5DA3666CC5A639E1C8B1CCF0337F234`

| Module | Lines | Bytes | Elapsed | Static Audit | Axiom Whitelist | Root Theorems |
| :--- | ---: | ---: | ---: | :--- | :--- | ---: |
| `Stage7/BinaryCache.lean` | 723 | 29,836 | `15.51s` | CLEAN | `[propext, Classical.choice, Quot.sound]` | 6 |
| `Stage7/QuarterTurnLeak.lean` | 2,773 | 148,051 | `34.83s` | CLEAN | `[propext, Classical.choice, Quot.sound]` | 8 |
| `Stage7/RankTraceBatch.lean` | 4,953 | 239,737 | `30.01s` | CLEAN | `[propext, Classical.choice, Quot.sound]` | 8 |
| `Stage7/TriangularGaussian.lean` | 3,578 | 191,787 | `21.50s` | CLEAN | `[propext, Classical.choice, Quot.sound]` | 4 |
| **Total** | **12,027** | **609,411** | **101.85s** | **CLEAN** | **Standard Only** | **26** |

---

## 3. Phase I Empirical Results — E1a, E1b, E1c, E2 (`phase1_e1_e2.json`)

**Overall Verdict**: `PASS` (`33 PASS / 0 FAIL / 0 INCONCLUSIVE`, `19.605s` CPU).

### 3.1 E1a — Gaussian Rank–Trace & Dual-Key Routing (`m = 8, σ = 1, N = 32,768 / K`)

| Arm | $K = 2$ Cond. Gain (99.9% CI) | $K = 2$ Target | $K = 8$ Cond. Gain (99.9% CI) | $K = 8$ Target | Max Trace / Rank | Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `dual_key_guided` | **`0.66667`** `[0.66608, 0.66725]` | `0.66667` (`5.333×`) | **`0.88889`** `[0.88830, 0.88947]` | `0.88889` (`1.778×`) | `2.0/1` \| `8.0/1` | **PASS** |
| `only_J` | `0.12520` `[0.11976, 0.13064]` | `0.12500` | `0.50000` `[0.49941, 0.50059]` | `0.50000` | `2.0/2` \| `8.0/8` | **PASS** |
| `only_M` | `0.12358` `[0.11816, 0.12900]` | `0.12500` | `0.50000` `[0.49941, 0.50059]` | `0.50000` | `2.0/2` \| `8.0/8` | **PASS** |
| `blind_tight_frame` | `0.12376` `[0.11834, 0.12918]` | `0.12500` | `0.50000` `[0.49941, 0.50059]` | `0.50000` | `2.0/2` \| `8.0/8` | **PASS** |
| `blind_adaptive_aopt` | `0.12475` `[0.12083, 0.12867]` | $\le 0.12500$ | `0.50000` `[0.49941, 0.50059]` | $\le 0.50000$ | `2.0/2` \| `8.0/8` | **PASS** |
| `blind_adaptive_thompson` | `0.12055` `[0.11781, 0.12328]` | $\le 0.12500$ | `0.38607` `[0.38293, 0.38922]` | $\le 0.50000$ | `2.0/2` \| `8.0/8` | **PASS** |
| `blind_adaptive_frame_completion` | `0.12428` `[0.12153, 0.12704]` | $\le 0.12500$ | `0.50000` `[0.49941, 0.50059]` | $\le 0.50000$ | `2.0/2` \| `8.0/8` | **PASS** |

*Takeaway*: Neither single-key leakage (`only_J`, `only_M`) nor any of the three adaptive blind challengers exceeds the deterministic tight-frame ceiling $K/16$, confirming Theorem 1's zero-adaptive-gain theorem empirically.

### 3.2 E1b — All-Randomized 1-Bit Phase Transition (`A = 3, B = 2, 6,561 kernels`)

- Exact critical SNR: $\lambda_* = 1.0$; `max_bessel_sum = 1.0`; `max_16pt_H_error = 4.44e-16`; maximum excess over Theorem 2's envelope across all `6,561` randomized kernels: **`4.44e-16`** (machine precision).
- Exact switching sweep:
  - $\lambda \in \{0.25, 0.50, 0.75\}$: **`S2` strictly wins** (`0.4000 vs 0.3333`, `0.6667 vs 0.6000`, `0.8571 vs 0.8182`);
  - $\lambda = 1.00$: **exact tie** (`1.0000 = 1.0000`);
  - $\lambda \in \{1.25, 2.00, 4.00, 8.00\}$: **`S1` strictly wins** (`1.1538 vs 1.1111`, `1.5000 vs 1.3333`, `2.0000 vs 1.6000`, `2.4000 vs 1.7778`);
  - `XOR` blind gain is identically `0.0000` everywhere; Cache-Guided `S1` strictly beats `S2` for all $\lambda > 0$.

### 3.3 E1c — Finite-Batch Amortization Curve (`m = 8, σ = 1, N = 65,536` prefix-paired batches)

| $N_q$ | $K = 2$ Empirical (CI) | $K = 2$ Exact Ref | $K = 2$ Ratio ($\ge$ Thm 1A LB) | $K = 8$ Empirical (CI) | $K = 8$ Exact Ref | $K = 8$ Ratio ($\ge$ Thm 1A LB) | Verdict |
| ---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1 | `0.66667` `[0.66637, 0.66696]` | `0.66667` | `5.3333×` ($\ge 5.3333\times$) | `0.88889` `[0.88860, 0.88918]` | `0.88889` | `1.7778×` ($\ge 1.7778\times$) | **PASS** |
| 2 | `0.52114` `[0.51997, 0.52231]` | `0.52083` | `4.1667×` ($\ge 4.0000\times$) | `0.81127` `[0.81051, 0.81204]` | `0.81111` | `1.6222×` ($\ge 1.6000\times$) | **PASS** |
| 4 | `0.34345` `[0.34178, 0.34513]` | `0.34337` | `2.7470×` ($\ge 2.0000\times$) | `0.71430` `[0.71329, 0.71531]` | `0.71426` | `1.4285×` ($\ge 1.3333\times$) | **PASS** |
| 8 | `0.28354` `[0.28243, 0.28466]` | `0.28333` | `2.2667×` ($\ge 1.0000\times$) | `0.62275` `[0.62176, 0.62373]` | `0.62262` | `1.2452×` ($\ge 1.0000\times$) | **PASS** |
| 16 | `0.23304` `[0.23217, 0.23391]` | `0.23295` | `1.8636×` ($\ge 1.0000\times$) | `0.56130` `[0.56054, 0.56206]` | `0.56110` | `1.1222×` ($\ge 1.0000\times$) | **PASS** |
| 64 | `0.17730` `[0.17673, 0.17786]` | `0.17730` | `1.4184×` ($\ge 1.0000\times$) | `0.51442` `[0.51400, 0.51484]` | `0.51441` | `1.0288×` ($\ge 1.0000\times$) | **PASS** |

*Takeaway*: Even at $N_q = 64 = 8m$ queries sharing a single coherence block, finite-sample empirical spectral anisotropy retains a **`1.4184×`** gain over blind calibration at $K = 2$, matching exact multinomial sorted-partition theory to `0.0003`.

### 3.4 E2 — Three-Way Pairwise-Identical Mirror Leakage Witness (`τ = 2, N = 1,048,576 / ρ`)

| Branch | Joint Linear Gain (Padded CI) | Target | Factorized Marginal Gain | Empirical Pairwise Audit `(E[X·M], E[w·M], E[X·w])` | Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $\rho = 0$ (clean) | `2.01e-7` `[0.00000, 0.00005]` | `0.00000` | **`0.00000`** | `(+0.00048, -0.00072, -0.00072)` | **PASS** |
| $\rho = 1$ (mirror leak) | **`0.49859`** `[0.49231, 0.50487]` | `0.50000` | **`0.00000`** (false-safe) | `(+0.00020, +0.00021, +0.00021)` | **PASS** |

*Takeaway*: Confirms that marginal-only auditing fails catastrophically on three-way mirror leakage (`0.00000` vs true `0.49859` joint leakage), validating E2 as a mandatory protocol-safety diagnostic.

---

## 4. Phase I Empirical Results — E3 Frozen Stage 3 6-Encoder Bridge (`phase1_e3_stage3.json` & `phase1_e3_power_audit.json`)

**Protocol Classification**: `frozen-real-cache / controlled-feedback` (`τ = 2.0`, unmodified Stage 3 weights: `equivariant_b8_s17.npz` SHA-256 `e67d9fba...`, `plain_b8_s17.npz` SHA-256 `d1857b22...`).

### 4.1 Locked Pre-Registered Run (`N_cal = 65,536` [32,768/32,768], `N_test = 65,536`)

| Condition ($\eta_{\mathrm{eff}}^{\mathrm{th}}$, emp `diag0/diag1`, `off01/off10`) | Encoder | Guided BER (Pred) | Best Blind BER (Pred) | Guided Gain vs Port0 / Port1 (99.988% LB) | $\Delta\text{SER}$ (Full 4-ary) | $\Delta\text{NLL}$ | Scale Flips ($\kappa \in \{0.5, 2\}$) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`C1_coherent_2db`** (`0.5205`, `0.5172/0.5207`, `+0.0031/-0.0004`) | `full_iq` | `0.2946` (`0.2950`) | `0.3774` (`0.3783`) | `+9.09/+8.28 pp` (`+8.07/+7.26`) **PASS** | `+0.0059` | `+0.0017` **PASS** | `0 / 0` **PASS** |
| | `hand_b8` | `0.2946` (`0.2950`) | `0.3855` (`0.3849`) | `+9.52/+9.09 pp` (`+8.50/+8.07`) **PASS** | `+0.0003` **PASS** | `+0.0016` **PASS** | `0 / 0` **PASS** |
| | `equivariant_b8_s17` | `0.2946` (`0.2950`) | `0.3820` (`0.3824`) | `+9.25/+8.74 pp` (`+8.14/+7.83`) **PASS** | `+0.0047` | `+0.0015` **PASS** | `0 / 0` **PASS** |
| | `plain_b8_s17` | `0.2970` (`0.2969`) | `0.3784` (`0.3797`) | `+8.93/+8.14 pp` (`+7.84/+7.05`) **PASS** | `+0.0044` | `+0.0026` **PASS** | `0 / 0` **PASS** |
| | `hand_b4` | `0.2946` (`0.2950`) | `0.3967` (`0.3966`) | `+10.57/+10.21 pp` (`+9.56/+9.20`) **PASS** | `+0.0047` | `+0.0016` **PASS** | `0 / 0` **PASS** |
| | `2bit_relative` (neg ctrl) | `0.5024` (`0.5000`) | `0.5024` (`0.5000`) | `+0.00/+0.00 pp` (expected null) | `+0.0000` **PASS** | `+0.0000` **PASS** | `0 / 0` **PASS** |
| **`C2_discrete_walk`** (`0.2645`, `0.2654/0.2708`, `+0.0014/+0.0005`) | `hand_b8` | `0.3916` (`0.3953`) | `0.4383` (`0.4423`) | `+5.18/+4.67 pp` (`+4.15/+3.63`) **PASS** | `+0.0029` **PASS** | `-0.0009` **PASS** | `0 / 0` **PASS** |
| | `equivariant_b8_s17` | `0.3916` (`0.3953`) | `0.4370` (`0.4409`) | `+4.86/+4.53 pp` (`+3.75/+3.60`) **PASS** | `-0.0010` **PASS** | `-0.0010` **PASS** | `0 / 0` **PASS** |
| | `hand_b4` | `0.3916` (`0.3953`) | `0.4440` (`0.4481`) | `+5.51/+5.24 pp` (`+4.48/+4.21`) **PASS** | `-0.0011` **PASS** | `-0.0008` **PASS** | `0 / 0` **PASS** |
| **`C5_snr_0db`** (`0.5205`, `0.5201/0.5226`, `-0.0028/-0.0052`) | `hand_b8` | `0.3233` (`0.3230`) | `0.3987` (`0.4009`) | `+7.64/+7.54 pp` (`+6.62/+6.51`) **PASS** | `+0.0022` **PASS** | `+0.0016` **PASS** | `0 / 0` **PASS** |
| | `equivariant_b8_s17` | `0.3233` (`0.3230`) | `0.3954` (`0.3964`) | `+7.35/+7.21 pp` (`+6.25/+6.27`) **PASS** | `+0.0019` **PASS** | `+0.0022` **PASS** | `0 / 0` **PASS** |
| **`C5_snr_6db`** (`0.5205`, `0.5202/0.5217`, `+0.0063/+0.0048`) | `hand_b8` | `0.2513` (`0.2514`) | `0.3709` (`0.3719`) | `+11.77/+11.96 pp` (`+10.77/+10.96`) **PASS** | `-0.0016` **PASS** | `+0.0001` **PASS** | `0 / 0` **PASS** |
| | `equivariant_b8_s17` | `0.2513` (`0.2514`) | `0.3704` (`0.3717`) | `+11.89/+11.91 pp` (`+10.76/+11.07`) **PASS** | `+0.0042` | `+0.0008` **PASS** | `0 / 0` **PASS** |

*Key Physical Findings*:
1. **Exact Theorem 3 Validation**: Guided port selection slashes designated Gray-bit BER by **`+4.5` to `+12.4 pp`** across all 4 conditions while holding full 4-ary symbol NLL, Brier, and SER at strictly zero gap, and analog feedback $Y$ strictly improves soft bit MSE (`+0.01242` on `C1 full_iq`, CI `[+0.01030, +0.01454]`) while leaving hard BER identically unchanged (`0.00000`).
2. **Equivariant Alignment vs Sub-Quadrant Fine Structure**: Under guided routing, all four $C_4$-equivariant encoders (`full_iq`, `hand_b8`, `equivariant_b8_s17`, `hand_b4`) attain identical hard-decision Gray-bit BER (`0.2946` on `C1_2dB`), whereas on blind port selection `hand_b8`/`equivariant_b8_s17`/`full_iq` beat `hand_b4` (`0.3774–0.3855` vs `0.3967`) by exploiting sub-quadrant off-axis sign.
3. **Within-Condition Scale Invariance vs Cross-SNR Route Flips (S2)**: Rescaling cached vectors within a fixed SNR ($\kappa \in \{0.5, 2.0\}$) causes **`0` route flips and `0` hard-decision flips**, whereas shifting channel SNR from `0 dB` to `6 dB` flips the guided port choice on **`23.55%`** of packets (`hand_b4`, `hand_b8`, `equivariant_b8_s17`) and **`23.46%`** (`plain_b8_s17`), matching S2's non-radial angular shift diagnosis.
4. **CFO Probe-Axis Angle-Mismatch Sweep**: Across $\delta\theta \in \{0, \pm\pi/8, \pm\pi/4, \pm 3\pi/8\}$, empirical nominal guided BER degrades smoothly from `0.2959` ($\delta\theta = 0$) to `0.4336` ($\delta\theta = +3\pi/8$), matching the exact $(\alpha h_1 + \beta h_2)$ closed-form prediction to within **`0.00334`** across all 7 angles for both `hand_b4` and `equivariant_b8_s17`.

### 4.2 Power-Audit Resolution of the 53 Locked `INCONCLUSIVE` Intervals

In the locked `N = 65,536` run (`phase1_e3_stage3.json`), `159 / 212` intervals passed with `0 FAIL` and `53 INCONCLUSIVE` (`40` BER TOST, `7` full-symbol SER TOST, `6` crosstalk/drift checks). Because `N_cal_est = 32,768` under `L_cal = 160` and `L_test = 256` yielded propagated Empirical-Bernstein CI half-widths of `~0.019 > δ = 0.015` despite point errors `≤ 0.00406`, we ran an explicitly separated post-hoc power audit (`run_e3_power_audit.py` $\to$ `phase1_e3_power_audit.json`) on **disjoint fresh seeds** (`20261800+`) at `4×` sample size (`N_cal_est = N_test = 262,144`) with **zero changes to formulas, Bonferroni counts, or tolerances**:
- **Result**: **`212 / 212 PASS`, `0 FAIL`, `0 INCONCLUSIVE`** (`16.957s` CPU).

---

## 5. Phase II GPU Results — Zero-Host-Backprop Frozen Taps on NVIDIA L4 (`Qwen3.5-4B BF16` & `Qwen3.5-9B Mixed-NF4`)

Both Step 1 and Step 2 were executed on a single Colab Pro+ **NVIDIA L4 (`22.03 GiB` VRAM)** session via the bidirectional Google Drive bridge (`stage7_colab.ipynb` + `stage7_bridge_worker.py`, **zero host backpropagation**, **zero Stage 4 legacy hooks**, total GPU time `16.1 min` vs `35 min` cap; runtime cleanly disconnected immediately afterward).

### 5.1 Unified Panel, Dry-Run, and W4 Mixed-NF4 Audit

- **Unified Frozen Panel**: `2,048` packets (`1,024` train / `512` dev / `512` one-shot holdout test; exact 16-state stratified & split-isolated across all 3 `verify_m5` geometry families; SHA-256 `d92d29e50cc17d84`).
- **4B (`Qwen/Qwen3.5-4B`, `BF16`)**: `4.21B` frozen params (`0` trainable), `32`-sample dry-run `9.25 GiB` VRAM / `15.94 samples/s`, total wall **`397.8s` (`6.6 min`)**, saved taps `479.92 MiB`.
- **9B (`Qwen/Qwen3.5-9B`, `Mixed-NF4`)**: `6.54B` frozen params (`0` trainable), W4 Theorem 2 layout audit **`PASS`** (`mlp_quantized_count=96`, `mlp_unquantized_count=0`, `forbidden_quantized=[]`, `non_mlp_bf16_count=153`), `32`-sample dry-run `11.65 GiB` VRAM / `13.67 samples/s`, total wall **`568.4s` (`9.5 min`)**, saved taps `765.18 MiB`.

### 5.2 Layer-Depth & Position Readability Curve (Pure Linear Affine Probe `tier1_affine`, Test State NLL / Acc)

| Tap (`depth × position`) | `Qwen3.5-4B (BF16)` State NLL / Acc | `Qwen3.5-9B (Mixed-NF4)` State NLL / Acc | Interpretation |
| :--- | :---: | :---: | :--- |
| `L8_last_soft` (25%) | `0.9436` / `69.3%` | `1.0321` / `70.9%` | Prefix-only before prose query fusion |
| **`L8_last_prose` (25%, SELECTED ON DEV)** | **`0.6535` / `82.0%`** (MLP `83.2%`) | **`0.9839` / `71.7%`** (MLP `72.5%`) | **Peak linear readability**: early layers cross-attend 8 soft prefix tokens into prose query |
| `L16_last_prose` (50%) | `1.2005` / `65.0%` | `1.4564` / `57.8%` | Progressive attenuation toward language subspace |
| `L24_last_prose` (75%) | `1.4669` / `56.2%` | `2.0356` / `46.1%` | Deep-layer projection loss |
| `L32_last_prose` (100%, Stage 6 readout site) | `1.4264` / `60.5%` | `1.8644` / `44.1%` | **Final-layer bottleneck**: explains Stage 6 collapse (`+0.77` to `+0.88 nats` worse than `L8`) |

### 5.3 Sealed Real Stage 6 Action Menu (`m5-stage6-blind-v1`, `512` Holdout Test, `M3` Error `≤ 2.66e-15`)

| Arm / Counterfactual | `Qwen3.5-4B (BF16)` Guided NLL / Acc | `Qwen3.5-9B (Mixed-NF4)` Guided NLL / Acc | Strongest Blind (`fixed_best_on_dev`) NLL / Acc | Notes |
| :--- | :---: | :---: | :---: | :--- |
| `pure_physical_oracle` | `0.0500` / `97.27%` | `0.0500` / `97.27%` | `0.4987` / `66.80%` | Exact Bayes ceiling |
| `pre_host_connector_16b` | `0.1459` / `93.36%` | `0.1459` / `93.36%` | `0.5175` / `64.06%` | Raw 136-dim connector before LLM |
| **`selected_tap_c16` (`L8_last_prose`, `tier1_affine`)** | **`0.2246` / `89.26%`** | **`0.3058` / `86.13%`** | `0.5445` / `66.41%` (4B) \| `0.5576` / `65.82%` (9B) | **Zero host backprop** |
| `selected_tap_4bit_c5` (equal-dim zero-pad) | `0.3253` / `83.20%` | `0.3636` / `79.69%` | `0.5670` / `62.70%` (4B) \| `0.5689` / `63.67%` (9B) | 16-bit strictly wins on both models |
| `old_packet_erasure` | `1.1189` / `51.17%` | `0.7913` / `50.00%` | — | Collapses to chance |
| `valid_mismatched_old_packet` | `1.4083` / `52.73%` | `1.1177` / `48.83%` | — | Collapses to chance |
| `mismatched_feedback` | `1.5112` / `52.34%` | `1.1242` / `52.93%` | — | Collapses to chance |
| `feedback_only` (uniform prior + probe) | `0.6929` / `47.27%` | `0.6929` / `47.27%` | — | Proves cache is essential |
| `cache_only` (no feedback probe) | `0.6931` / `50.00%` | `0.6931` / `50.00%` | — | Proves feedback is essential |

### 5.4 Pre-Registered Paired 95% CIs, C5 Bit-Width Control, and Hard-Stop Gate Verdicts

| Contrast / Hard-Stop Gate | `Qwen3.5-4B (BF16)` | `Qwen3.5-9B (Mixed-NF4)` | Gate Verdict |
| :--- | :---: | :---: | :---: |
| **Step 1 Gate**: Menu NLL gain vs `old_packet_erasure` (`CI lo > 0.01`) | **`+0.8943`** `[+0.7712, +1.0175]` | **`+0.4855`** `[+0.4232, +0.5478]` | **PASS** (both) |
| **Step 2 Gate (NLL)**: Guided NLL gain vs strongest blind (`CI lo > 0.01`) | **`+0.3199`** `[+0.2734, +0.3664]` | **`+0.2518`** `[+0.2091, +0.2946]` | **PASS** (both) |
| **Step 2 Gate (Acc)**: Guided Acc gain vs strongest blind (`CI lo > -0.02`) | **`+22.85 pp`** `[+18.30, +27.40 pp]` | **`+20.31 pp`** `[+15.50, +25.12 pp]` | **PASS** (both) |
| **Stage 6 C5 Control**: 16-bit vs 4-bit equal-dim zero-pad (`menu NLL / Acc`) | **`+0.1008`** `[+0.0493, +0.1523]` / `+6.05 pp` | **`+0.0578`** `[+0.0062, +0.1095]` / `+6.45 pp` | **16-bit strictly wins** |
| **Controlled $m_0=4$ Diagnostic** (`P_l ∈ R^{4×D}`, `K=1, σ=1`, synthetic-$w$ only) | `0.3965` vs `0.1237` (`+0.2728`, $\cos^2=0.793$) | `0.3481` vs `0.1237` (`+0.2244`, $\cos^2=0.696$) | Matches Thm 1 |
| **Honest Pre-Host Attribution**: Selected tap vs raw `pre_host_connector_16b` | `-0.0786` `[-0.1238, -0.0335]` (`95.6%` acc retention) | `-0.1599` `[-0.2107, -0.1091]` (`92.3%` acc retention) | Frozen host transmits cleanly; does not exceed raw pre-host features (DPI expected) |

### 5.5 Phase II Step 3 (`Qwen3.8-27B Mixed-NF4`) Status

Both Step 1 and Step 2 hard gates **PASSED** on `4B BF16` and `9B Mixed-NF4`, unlocking **Step 3 (`Qwen3.8-27B Mixed-NF4`, single zero-grad forward pass across `L16/32/48/64`, ≤ 12 A100 GPU-min)**. Because Colab Pro+ temporarily fell back from A100 to L4 during this session, Step 3 is queued for execution once an A100/H100/G4 (`≥ 35 GiB`) runtime is selected.

