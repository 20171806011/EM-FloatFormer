# Stage 7 Pre-Registration Protocol: Phase I (CPU) & Phase II (Frozen-Tap GPU)

This document locks the statistical contract, pre-registered experimental matrices, pass/fail/inconclusive rules, and hard-stop GPU gates for Stage 7.

---

## 1. Unified Statistical Contract (Locked Prior to Execution)

1. **Independent Block Unit**: All sample sizes $N$ count strictly independent coherence blocks (zero overlapping windows across blocks).
2. **Family-Wise Error Control**:
   - Calibration family error budget: $\alpha_{\mathrm{cal}} = 0.02$, Bonferroni-allocated across $L_{\mathrm{cal}}$ pre-declared calibration intervals.
   - Test family error budget: $\alpha_{\mathrm{test}} = 0.03$, Bonferroni-allocated across $L_{\mathrm{test}}$ pre-declared test intervals.
3. **Finite-Sample Exact / Non-Asymptotic Confidence Intervals**:
   - Binomial counts (BER, SER, discrete event rates): exact two-sided **Clopper–Pearson** intervals (`scipy.stats.beta.ppf`).
   - Paired binary differences: simultaneous Clopper–Pearson on discordant indicators $(n_{10}, n_{01})$ (`paired_binary_diff_ci`).
   - Bounded paired quantities: **Empirical Bernstein** intervals (`empirical_bernstein_ci`); unbounded Gaussian square residuals are never fed directly into Bernstein without explicit clamp and certified tail padding (e.g., E2 uses $\pm 36$ clamp plus certified tail width $\sqrt{12\Phi(-6)} = 1.088\times 10^{-4}$).
   - Calibration uncertainty propagation: simultaneous calibration interval arithmetic propagated into test difference intervals (`propagate_diff_interval`).
   - Analog scalar-gain $F(s)$: certified numerical quadrature over $[-10, 10]$ plus exact tail bound $2\Phi(-10) < 1.53 \times 10^{-23}$.
4. **Three-Way Decision Rules**:
   - **TOST Equivalence** (tolerance $\delta$): difference CI strictly inside $(-\delta, +\delta)$ $\Rightarrow$ **`PASS`**; completely outside $[-\delta, +\delta]$ $\Rightarrow$ **`FAIL`**; straddling boundary $\Rightarrow$ **`INCONCLUSIVE`**.
   - **Directional Gate** (margin $d_0$): CI lower bound $> d_0$ $\Rightarrow$ **`PASS`**; CI upper bound $\le d_0$ $\Rightarrow$ **`FAIL`**; straddling $d_0$ $\Rightarrow$ **`INCONCLUSIVE`**.
   - **Upper-Budget Bound** (ceiling $B + \delta$): CI upper bound $\le B + \delta$ $\Rightarrow$ **`PASS`**; CI lower bound $> B + \delta$ $\Rightarrow$ **`FAIL`**; straddling $\Rightarrow$ **`INCONCLUSIVE`**.
   - **Anti-Hacking Rule**: Locked pre-registered runs are never overwritten, re-seeded, or re-toleranced after inspection. Any follow-up power sensitivity check must be stored separately with disjoint fresh seeds and explicitly labeled as post-hoc power auditing.

---

## 2. Phase I — Pure-CPU Verification Suite (`$0` GPU)

**Execution Gate**: Phase I formal runs execute **only after** all 4 Lean 4.36.0 modules pass `verify.ps1` with `VERDICT: VERIFIED BY LEAN 4 KERNEL`.

| Experiment | Locked Parameters & Independent Blocks $N$ | Arms & Challengers | Primary Tolerances & Acceptance Criteria |
| :--- | :--- | :--- | :--- |
| **E1a: Gaussian Rank–Trace & Dual-Key Routing** | $m=8,\ K \in \{2, 8\},\ \sigma=1$; $N=32,768$ blocks per $K$; minimal dual-key fixture $J, M \stackrel{\mathrm{iid}}{\sim} \mathrm{Unif}(\mathbb{Z}_2^3),\ h = e_{J \oplus M}$ | Dual-key Guided ($K/(1+K)$), `only_J`, `only_M`, tight-frame Blind ($K/16$) + 3 adaptive blind challengers (A-opt greedy, Thompson tracking, residual-steered frame completion) | Conditional posterior risk gain TOST $\delta = 0.015$; pathwise trace $\le \lambda$ and rank $\le q$; no adaptive blind challenger exceeds blind ceiling $+\delta$; single-key & tight-frame hit $K/16$. |
| **E1b: Exact 1-Bit Phase Transition** | $A=3, B=2, K=2$; $\lambda \in \{1/4, 1/2, 3/4, 1, 5/4, 2, 4, 8\}$; exact 16-state enumeration over $9^4 = 6,561$ randomized kernels (incl. all 16 deterministic kernels) | `encS1`, `encS2`, `XOR`, all 6,561 randomized kernels; Guided vs Blind | Float tolerance $\le 10^{-10}$: $\lambda < 1 \Rightarrow S_2$ wins; $\lambda = 1 \Rightarrow$ exact tie; $\lambda > 1 \Rightarrow S_1$ wins; zero kernels exceed envelope; Guided `S1` always beats `S2`. |
| **E1c: Finite-Batch Amortization (S1)** | $m=8,\ K \in \{2, 8\},\ \sigma=1,\ N_q \in \{1, 2, 4, 8, 16, 64\}$; $N=65,536$ prefix-paired $N=64$ batches | Empirical batch water-filling vs exact multinomial sorted-partition reference vs blind baseline | TOST $\delta = 0.015$ against exact partition reference; exact reference satisfies Theorem 1A lower bound and monotone non-increasing curve. |
| **E2: Three-Way Mirror Leakage Positive Control** | Circular mirror witness $\tau=2,\ \rho \in \{0, 1\}$; $N=1,048,576$ blocks per $\rho$ ($\pm 36$ clamp + $\sqrt{12\Phi(-6)}$ tail pad) | Joint linear decoder ($\rho=0 \to 0,\ \rho=1 \to 0.5$) vs factorized marginal decoder (identically $0$ on both branches) | TOST $\delta = 0.03$; must simultaneously detect positive joint leakage `0.5` at $\rho=1$, zero at $\rho=0$, and false-safe `0.0` for factorized marginal decoder. |
| **E3: Frozen Stage 3 6-Encoder $C_4$ Bridge** | Unmodified frozen Stage 3 encoders (`full_iq`, `hand_b8`, `equivariant_b8_s17`, `plain_b8_s17`, `hand_b4`, `2bit_relative`) across `C1_coherent_2db`, `C2_discrete_walk`, `C5_snr_0db`, `C5_snr_6db`; $N_{\mathrm{cal}}=65,536$ (`32,768` fit / `32,768` est) + $N_{\mathrm{test}}=65,536$, $\tau=2$ | Port 0, Port 1, Uniform Blind, Calibrated Best Blind, Guided; 1-bit $V$ vs analog $Y$; within-condition scale $\kappa \in \{0.5, 2.0\}$; cross-SNR route-flip audit; CFO $\delta\theta \in \{0, \pm\pi/8, \pm\pi/4, \pm 3\pi/8\}$ | Protocol tag `frozen-real-cache / controlled-feedback`. BER/SER $\delta=0.015$, normalized bit MSE $\delta=0.02$, drift & zero-crosstalk $\delta=0.02$; physical group (`hand_b4`/`hand_b8`/`equivariant_b8_s17`) requires $\ge 1$ encoder passing $+0.005$ guided BER gain over both fixed blind ports AND full-symbol zero-gap TOST. |

---

## 3. Phase II — Zero-Host-Backprop Open-Source LLM Tap Protocol (GPU-Frugal)

**Unlock Gate**: Lean 4 four-module kernel audit CLEAN **and** Phase I verified with zero model failures.

### Core Design Principles (Eliminating Stage 5/6 Bottlenecks)
- **Zero 27B / Host Backpropagation**: GPU performs **exactly one `eval() / inference_mode()` forward pass** per model to extract mid-layer hidden taps to CPU, bypassing all legacy Stage 4 surgical hooks.
- **Unified Frozen Packet Panel**: `2,048` independent packets (`1,024` train / `512` layer-select / `512` one-shot holdout test, grouped by capture batch and 16-state stratified), shared across 4B / 9B / 27B.
- **Extracted Tap Tensor**: 4 relative layer depths (`25% / 50% / 75% / 100%`, i.e. `L16/32/48/64` on 64-layer 27B) $\times$ 2 token positions (`last-soft`, `last-prose`). All three-tier readouts (constant / affine / width-96 GELU), low-rank projections $P_\ell \in \mathbb{R}^{4 \times D}$, feedback calibration, and statistical testing run entirely on **CPU**.
- **Mandatory Counterfactual Controls** (at matched decoder privilege and budget $K$): `cache-guided`, strongest fixed/open-loop blind, random routing, `cache-only`, `feedback-only`, old-packet erasure, valid mismatched old packet, mismatched feedback, **pre-host connector features** (host transformation can be credited only if strictly outperforming pre-host features), and pure physical oracle head.

### Three-Step Hard-Stop GPU Schedule

| Step | Target Hardware & Hard Cap | Scope | Hard-Stop Gate |
| :--- | :--- | :--- | :--- |
| **Step 1: 4B Measurement Baseline** | T4 / L4, cap **20 GPU-min** | 32-sample label-blind throughput/VRAM dry-run; single pass collecting 4 depths $\times$ 2 positions + pre-host features; full CPU readout & counterfactual audit | Immediate stop if I/O or counterfactual audit fails; selected tap must beat old-packet erasure on test NLL with CI lower bound **$> 0.01$ nat/packet** to proceed. |
| **Step 2: 4B / 9B Controlled Menu Surgery** | Reuse Step 1 taps; optional L4 9B pass, cap **15 GPU-min** | Same tap, $m_0 = 4$, real Stage 6 action menu comparing no-feedback / strongest blind / guided; apply Stage 6 `C5` controls (`γ=0` warmup + zero-padded equal-dim control) for 4-bit vs 16-bit check | At least one model must beat strongest blind on the **real task** with test NLL gain lower bound **$> 0.01$ nat/packet** AND decision accuracy non-inferiority lower bound **$> -0.02$** (synthetic-$w$ wins alone do not unlock Step 3). |
| **Step 3: 27B Mixed-NF4 One-Pass Verdict** | **A100 only**, cap **12 GPU-min** | **Single zero-grad forward pass** collecting `L16/32/48/64 × {last-soft, last-prose}`; all 24 three-tier heads and feedback decoders trained/evaluated on CPU (zero 27B backprop) | Mid-layer beats erasure while final position lags $\Rightarrow$ supports readable mid-layer / weak final readout; feedback head beating equal-budget blind $\Rightarrow$ supports activating frozen 27B mid-layers via feedback. Stop unconditionally after Step 3. |

## 4. Red-Line Risk Boundary

**Protocol Mismatch** is the single non-negotiable failure mode: if a cache covertly inspects hidden state (tested via E2), if feedback actions diverge from the modeled channel, or if evaluation labels are generated by the readout itself, theoretical gain ratios do not establish native electromagnetic comprehension. Accordingly, E2 (three-way pairwise-identical leakage witness) in Phase I and the triplet `{pre-host baseline, old-packet erasure, independent real target}` in Phase II are hard veto gates.
