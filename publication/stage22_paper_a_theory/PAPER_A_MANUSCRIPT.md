# Formal Theory of Bounded-State Coherent Memory, Gauge-Invariant Phase Observation, and Exact Statistical Gate Certification

**EM-FloatFormer Stage 22 — Paper A (Formal Theory Monograph)**  
**Repository Base Commit:** `dad4d52c` (working branch `stage22/theory`)  
**Formal Verification Target:** Lean `4.36.0` + pinned `mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Strict Kernel Axiom Policy:** `{propext, Classical.choice, Quot.sound}` (zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `Lean.ofReduceBool`)

---

## Abstract

When a resource-bounded agent observes coherent physical signals, compresses history across a finite memory cut, and routes those observations into either an algebraic estimator or a frozen neural host, failures frequently stem from structural obstructions rather than insufficient training data. This monograph develops a unified, machine-checked mathematical theory spanning four coupled layers of that pipeline:

1. **Bounded-State Identifiability, Paired-Error Certification & Accounting (`Stage21_LV5.lean`, 5 theorems, Cloud CI Run `50237236911`)**: We prove that two conditionally independent binary reset witnesses with error rates strictly below $1/2$ cannot identify a latent regime-switching rate $d$—exhibiting an exact two-world pair at $d = 3/20$ versus $d = 1/2$ with identical joint law $(307, 333, 333, 627)/1600$ under all deterministic post-processings—whereas three conditionally independent views recover $d$ uniquely via the skewness identity $4 + z^2 = [d(1-d)]^{-1}$ and closed-form inverse $d = (1 - z/\sqrt{4+z^2})/2$. We establish sharp Fréchet paired-error bounds $|a-b'| \le q_d \le \min(a+b', 2-a-b')$ and exact variance $\operatorname{Var}(Y) = q_d - |a-b'|^2$, prove inductive budget conservation and causal nonce ordering for a non-refundable paid late-read ledger ($K_{\text{read}} = 16$), and prove $2b+1$ same-target majority decoding alongside finite-space coupling and total-variation (TV) two-arm loss-gap transport.
2. **Gauge-Invariant Phase Observation, Safe Complex Operator Shrinkage & Float-Free Statistical Gates (`Stage20_Locked.lean`, 7 theorems, Run `50237236911`; `Stage10TheoremSuite.lean`, 7 theorems, Run `50266044723`; `Stage19_20_EMTheorems.lean`, 7 static-only theorems)**: We prove exact integer $C_4$ quarter-turn power invariance on $\mathbb{Z}^2$ (including symmetric `int16` closure on $[-32767, 32767]^2$ and failure at $-32768$), complete 256-state $\mathbb{Z}_4^4$ composite fiber censuses exposing the edge $0 \to 3$ parity leak, 4-slot canonical ascending-start Hermitian relabeling with reversal conjugation, rooted-tree $U(1)$ gauge fixing with a non-collinear $1+i$ Wilson-loop witness, centered-window carrier-frequency-offset (CFO) perturbation bounds, gauge-covariant EM2 triangle updates paired with a Wilson-loop sign-blindness counterexample, complex-Hilbert-space safe operator shrinkage relative to fallback with zero negative transfer, and float-free exact integer tail certificates at $\alpha_{\text{slot}} = 1/600$ covering $\mathrm{Binom}(64, 4/5)$ (`60/61`, `40/41`), all feasible McNemar pairs ($w + l \le 64$), and all directional-panel sample sizes $f \in \{48,\dots,64\}$.
3. **Frozen Neural-Host Representation & Readout Bottlenecks (`Stage12Math.C1..C5`, 139 theorems, Cloud CI Run `47431585826`, SHA-256-verified JSON certificates in `docs/ci_certs/stage12_math/`)**: We formalize five orthogonal mechanisms governing continuous physical injection into frozen neural hosts: RMSNorm two-point sensitivity saturation and constant-norm multi-knot quadrature remedies (`C1`, 38 theorems), curved numeral-manifold $R/\sqrt{2}$ arbitrary-line obstructions and biorthogonal barycentric splines (`C2`, 9 theorems), spherical-square simplex $2^m$ sign-orthant non-convexity and zero-coordinate gradient spikes versus Softmax convexity and $S_d$-intertwiner equivariance (`C3`, 38 theorems), cross-primitive write collision, unequal-norm two-window Schur selective-readout collapse, and asymmetric field-weight desynchronization (`C4`, 37 theorems), and diagonal $U(1)^d$ Gram phase-blindness, exact $O(2)$ versus $U(1)$ observable quotients, and a sharp $3d-2$ fixed-intensity chart lower bound (`C5`, 17 theorems).
4. **Automated Static Provenance & Prior-Work Isolation**: An automated read-only mapper (`build_theorem_map.py`) audits all `28` `.lean` files (`27` unique) totaling `28,505` Lean LOC (`28,161` unique) on `dad4d52c`, strictly separating physical line counts from exact independent public declarations (`514` raw / `490` unique `theorem` and `lemma` declarations, `326` private helpers, `404` definitions), isolating the `172` declarations backed by green Cloud CI Run IDs from `342` raw (`318` unique) `STATIC_ONLY_NEEDS_CI_CHECK` declarations, establishing a strict non-duplication boundary against five prior Zenodo preprints (`01-online-memory` through `05-safe-revision`), and quarantining unverified autonomous output on separate branch `b4ef0414`.

---

## 1. Introduction & Exact Scope Boundaries

Modern cyber-physical and neural-symbolic signal pipelines frequently conflate three distinct questions: *(i)* what statistical or algebraic information is identifiable under a bounded-memory or gauge-invariant interface, *(ii)* what geometric and optimization obstructions arise when that representation is injected into a frozen pretrained neural backbone, and *(iii)* whether finite-sample statistical decisions across multiple pre-registered evaluation slots are certified without floating-point or post-hoc distortion.

This paper consolidates the machine-checked mathematical theory developed across Stages 10, 12, 19, 20, and 21 of the EM-FloatFormer research program at base commit `dad4d52c`. To meet strict archival and peer-review standards, we state four non-negotiable scope boundaries up front:

1. **Mathematical Theorems vs. Empirical LLM Claims**: Every theorem proved in Lean 4.36.0 establishes a deductive consequence of its explicit formal hypotheses (finite-dimensional complex/real vector spaces, deterministic state machines, exact probability laws, or exact integer arithmetic). None of our Lean theorems proves a universal impossibility result for all neural architectures or for unconstrained fine-tuning of large language models (LLMs). Empirical diagnostics on frozen `Qwen/Qwen2.5-0.5B`, `3B`, and `Qwen/Qwen3.5-4B` are cited strictly as *motivating observational context*, never as deductive corollaries of the formal proofs.
2. **Strict Separation of LOC and Theorem Counts**: The `28` `.lean` files on `dad4d52c` contain **`28,505` physical lines of Lean code** (`28,161` deduplicated across `27` unique files) and **`514` public `theorem`/`lemma` declarations** (`490` unique after removing one byte-identical dependency copy of `ForkCert.lean`), alongside `326` `private` proof helpers and `404` definitions (`def`, `abbrev`, `structure`, `inductive`, `class`). Line counts are never conflated with theorem counts.
3. **Strict Cloud CI vs. Static-Only Verification Boundary**: Across all `514` public declarations, **`172` theorems across `10` files** are classified `VERIFIED_IN_CLOUD_CI`, backed by explicit GitHub Actions Lean `4.36.0` (`mathlib4 @ fc4f59e5`) Run IDs (`50237236911`, `47431585826`, `50266044723`, `46439135970`) and strict `{propext, Classical.choice, Quot.sound}` auditing. The remaining **`342` raw (`318` unique) declarations across `18` files**—including `Stage19_20_EMTheorems.lean` (`7` theorems, workflow-wired without an archived in-repo Run ID), Stage 8–9A modules without archived Run IDs, and six Stage 14 `v2j_c_*` modules not wired into `.github/workflows/`—are transparently classified `STATIC_ONLY_NEEDS_CI_CHECK`. Zero local `lean`/`lake`/`elan` compilation is claimed by this Stage 22 audit.
4. **Offline Archive Verification vs. Fresh OTA Hardware**: Real-hardware SDR checks cited alongside Section 2 originate exclusively from `research/stage21_realrf_archive/results/stage21_o_results.json` (`00ef62a4`), which carries provenance `HISTORICAL_OFFLINE_ARCHIVE` / `ARCHIVE_REPLAY` (`IS_BLIND = false`, `FRESH_SHIELDED_OTA_8_4_8_PENDING`, `ZERO_FABRICATED_JOULES = true`). Zero fresh shielded over-the-air (OTA) captures and zero physical energy/joule claims are made.

---

## 2. Axiomatic Framework & Bounded-Memory Identifiability

### 2.1 Sealed-Memory Channel Context (`2-bit`, `2+1`, `3-bit`) and Operating-Point Reversal

In bounded-state coherent communication across a memory cut, an encoder compresses early physical observations into a sealed finite bit budget (e.g., `2-bit` sealed state vs. `2-bit + 1` paid late read vs. `3-bit` sealed state without a late read) before an adversary or stochastic environment either preserves or resets the phase regime at rate $d \in (0, 1)$. Independent sealed-channel CPU benchmarks (`research/stage15_track_ca/results/lv5_sealed_bench.json` and 4-process OS-isolated `research/stage16_three_tracks/results/track3_lv5_isolated_bench.json`, $N = 4{,}000$/condition, `is_hardware_rf = false`) illustrate the operational tradeoff at $p_{\text{old}} = 0.10$: at low late-read noise $q = 0.02$, strict `2b+1` (`J = 0.8030`) beats `3b` (`0.7370`, Holm $p = 7.29 \times 10^{-45}$); at $q = 0.10$, both are equivalent (`0.73325` vs. `0.73525`, TOST $\max p = 0.00141$); and at high late-read noise $q = 0.25$, `3b` (`0.72125`) beats `2b+1` (`0.5995`, Holm $p = 2.53 \times 10^{-57}$).

For early-pilot versus late-pilot timing at amplitude-to-noise ratio $A = 0.8$ (Stage 21-O Section 9.1 numerical verification in `research/stage21_realrf_archive/results/stage21_o_results.json`), the early strategy incurs risk $a_{\text{early}} = 0.149975$ versus late risk $b_{\text{late}} = 0.212251$ at low reset rate $d = 0.15$ ($\Delta = 0.062277$, early wins), crossing at $d^* = 0.366428$ so that at high reset rate $d = 0.50$, early risk rises to $a_{\text{early}} = 0.250687 > b_{\text{late}} = 0.212251$ ($\Delta = 0.038435$, late wins). Because the optimal pilot strategy reverses between $d = 0.15$ and $d = 0.50$, determining $d$ from noisy binary witnesses and certifying paired arm differences under arbitrary error coupling are foundational requirements. Theorems `21-A` through `21-E` in [`research/stage20_rcg_rnd/formal/Stage21_LV5.lean`](../../research/stage20_rcg_rnd/formal/Stage21_LV5.lean) (all 5 verified in Cloud CI Run `50237236911` at `109ed661`) establish the exact mathematical laws governing this regime.

### 2.2 Two-Witness Non-Identifiability (`21-A`)

Consider a latent binary reset indicator $D \sim \mathrm{Bernoulli}(d)$ observed through conditionally independent binary witnesses $W_i \in \{\text{false}, \text{true}\}$ with false-positive rate $\mathbb{P}(W_i = 1 \mid D = 0) = a_i$ and true-positive rate $\mathbb{P}(W_i = 1 \mid D = 1) = a_i + k_i$ ($k_i > 0$). Under homogeneous parameters $(d, a, k)$, the 4-cell joint law of $(W_1, W_2)$ is
$$
p(w_1, w_2) = (1 - d)\, b_a(w_1) b_a(w_2) + d\, b_{a+k}(w_1) b_{a+k}(w_2),
$$
where $b_p(\text{true}) = p$ and $b_p(\text{false}) = 1 - p$.

**Theorem 2.1 (`Stage21_LV5.two_witness_equal_law`, `21-A`, `Stage21_LV5.lean:L116`, Cloud CI Run `50237236911`).** *Define the low-reset world $L = (d_L, a_L, k_L) = \left(\frac{3}{20},\; \frac{13}{40},\; \frac{1}{2}\right)$ and the high-reset world $H = (d_H, a_H, k_H) = \left(\frac{1}{2},\; \frac{2}{5} - \frac{\sqrt{51}}{40},\; \frac{\sqrt{51}}{20}\right)$. Then:*
1. *Both worlds are strictly valid better-than-chance detectors: $d, a \in (0, 1)$, $a < \frac{1}{2} < a + k < 1$, and $k > 0$, with strictly distinct reset rates $d_L = 0.15 \neq 0.50 = d_H$.*
2. *Both worlds induce the exact same 4-cell probability distribution:*
   $$
   \bigl(p(1,1),\; p(1,0),\; p(0,1),\; p(0,0)\bigr) = \left(\frac{307}{1600},\; \frac{333}{1600},\; \frac{333}{1600},\; \frac{627}{1600}\right), \qquad \sum p = 1.
   $$
3. *For every type $\beta$, every deterministic post-processing $F : \mathrm{Bool}^2 \to \beta$, every observable $g : \beta \to \mathbb{R}$, and every output $y \in \beta$, the pushforward point masses and expectations are identically equal under $L$ and $H$.*

Thus no sample size, no estimator, and no deterministic rule acting on $(W_1, W_2)$ alone can distinguish $d = 0.15$ from $d = 0.50$—precisely the two regimes where early and late pilot timing reverse optimality.

### 2.3 Three-View Skewness Inversion & Trusted-Baseline Calibration (`21-B`)

Adding a third conditionally independent witness $W_3$ (or calibrating baseline false-positive rates $a_1, a_2$ from a trusted stable-state reference) completely breaks the 2-witness ambiguity.

**Theorem 2.2 (`Stage21_LV5.three_view_inverse`, `21-B`, `Stage21_LV5.lean:L230`, Cloud CI Run `50237236911`).** *Under the 2-state conditionally independent 3-witness mixture with $0 < d < 1$ and positive slopes $k_1, k_2, k_3 > 0$, let $v = d(1-d)$, $m_i = a_i + d k_i$, $C_{ij} = \mathbb{E}[(W_i - m_i)(W_j - m_j)]$, and $B = \mathbb{E}[\prod_{i=1}^3 (W_i - m_i)]$. Then:*
1. *Exact moments: $C_{ij} = v k_i k_j$ ($i < j$) and $B = v(1 - 2d) k_1 k_2 k_3$.*
2. *Exact skewness inversion: defining $z := B / \sqrt{C_{12} C_{13} C_{23}}$, we have*
   $$
   z = \frac{1 - 2d}{\sqrt{v}}, \qquad 4 + z^2 = \frac{1}{d(1-d)}, \qquad d = \frac{1}{2}\left(1 - \frac{z}{\sqrt{4 + z^2}}\right).
   $$
3. *Trusted-baseline 2-witness calibration: setting $h_i = m_i - a_i$ ($i \in \{1,2\}$), $h_1 h_2 + C_{12} > 0$ and $d = \frac{h_1 h_2}{h_1 h_2 + C_{12}}$.*
4. *Explicit separation of the `21-A` worlds: under a third conditionally independent witness, World $L$ satisfies $B_L = \frac{357}{32000}$ whereas World $H$ satisfies $B_H = 0$ ($B_L \neq B_H$).*

**Common-Fault Falsification Boundary (Stage 21-O Numerical & USRP X310 Archive Verification)**: Conditional independence of the three witnesses is not optional. In `research/stage21_realrf_archive/results/stage21_o_results.json`, duplicating a single noisy witness into three identical copies (`100.0%` three-way agreement under true $d = 0.50$) causes naive moment inversion to output a hallucinated $\hat{d} = 0.1485$, whereas the locked common-fault guard rejects it fail-closed as `MODEL_UNKNOWN`. On real historical CTTC Ettus USRP X310 captures (`ARCHIVE_REPLAY`), 2-witness distributions remain statistically indistinguishable ($\chi^2\ p = 0.556$) while 3-witness third-moment statistics cleanly separate the regimes ($\chi^2\ p = 0.0115$), and the 2-bit `SealedMemoryChannel` reproduces early-to-late reversal on `f433_snr0` (`EARLY_PILOT` $6.52\%$ vs. `LATE_PILOT` $11.00\%$ at $d = 0.00$, reversing to $26.93\%$ vs. $11.00\%$ at $d = 0.50$) and `f708_snr10` ($0.62\%$ vs. $0.73\%$ reversing to $26.00\%$ vs. $0.73\%$).

### 2.4 Sharp Fréchet Paired-Error Bounds & Exact Variance (`21-C`)

When comparing two decision arms (e.g., Early vs. Late pilot) on paired trials with marginal error probabilities $a = p_{10} + p_{11}$ and $b' = p_{01} + p_{11}$, the joint error overlap $t = p_{11}$ is unknown prior to running the experiment. Evaluating paired test power requires worst-case bounds over all admissible couplings.

**Theorem 2.3 (`Stage21_LV5.frechet_paired_error`, `21-C`, `Stage21_LV5.lean:L378`, Cloud CI Run `50237236911`).** *For any nonnegative 4-cell paired error distribution $(p_{00}, p_{01}, p_{10}, p_{11})$ summing to $1$ with marginals $a, b' \in [0,1]$, overlap $t = p_{11}$, disagreement mass $q_d = p_{10} + p_{01}$, and marginal gap $\Delta = |a - b'|$:*
1. *$q_d = a + b' - 2t$, $\max(0, a + b' - 1) \le t \le \min(a, b')$, and*
   $$
   \Delta = |a - b'| \le q_d \le \min(a + b',\; 2 - a - b') =: Q.
   $$
2. *For either sign orientation $s \in \{-1, +1\}$ ($s^2 = 1$), the paired indicator difference $Y \in \{-s, 0, +s\}$ has exact variance*
   $$
   \operatorname{Var}(Y) = q_d - \Delta^2.
   $$
3. *Sharpness: for every $(a, b') \in [0,1]^2$, explicit valid 4-cell couplings attain both the lower endpoint $q_d = \Delta$ (maximal overlap) and the upper endpoint $q_d = Q$ (minimal overlap).*

Because $\operatorname{Var}(Y)$ increases monotonically with $q_d$, worst-case paired-test variance occurs at the Fréchet upper bound $Q$. In `research/stage21_realrf_archive/results/stage21_o_results.json`, exact integer Pascal computation certifies Fréchet-interval infimum power $\ge 0.9992$ at the contract sample sizes: $N = 2{,}703$ ($d = 0.15$) and $N = 8{,}689$ ($d = 0.50$) at $\alpha = 0.025$ (with exact Fréchet McNemar $90\%$-power minimums $1{,}005$ and $3{,}339$), and $N = 3{,}630$ / $11{,}746$ at Bonferroni $\alpha = 1/600$ (exact minimums $1{,}681$ and $5{,}614$). Across all 9 real CTTC captures (`ARCHIVE_REPLAY`), empirical paired error couplings satisfy the Fréchet interval (`pooled rho_pair = +0.8289`).

### 2.5 Paid Late-Read Accounting Ledger (`21-D`) and Majority / Coupling-TV Transport (`21-E`)

To prevent hidden credit borrowing, free retries on failed reads, or retroactive timestamp forgery in paid late-read protocols, `Stage21_LV5.lean` formalizes the ledger state machine inductively over finite event sequences.

**Theorem 2.4 (`Stage21_LV5.receipt_charge_and_budget`, `21-D`, `Stage21_LV5.lean:L705`, Cloud CI Run `50237236911`).** *Starting from `initLedger` (`paid = 0`, `remaining = 16`) under the transition relation `LedgerStep`, every finite trace `LedgerTrace initLedger evs s` satisfies:*
1. *Every `request` event pre-charges exactly $1$ unit (`paid' = paid + 1`, `remaining' + 1 = remaining`), while `failOrReject` and `validRead` never refund (`paid' = paid`, `remaining' = remaining`).*
2. *Exact budget conservation `s.paid = requestCount evs`, `s.paid + s.remaining = 16`, `s.paid <= 16`, and `s.validReceipts.length <= s.paid`.*
3. *Causal integrity: every accepted valid receipt satisfies strict commitment precedence `tCommit < tStart` and pairwise unique nonces (`NoDupNat`).*
4. *Prefix and exhaustion safety: every trace prefix `p` obeys `sp.paid <= s.paid <= 16`, and reaching `requestCount evs = 16` forces `remaining = 0` and makes every subsequent `request` transition inadmissible.*

Finally, when bridging idealized two-arm models to physically perturbed or replicated binary observations, `21-E` certifies exact majority recovery and loss-gap transport:

**Theorem 2.5 (`Stage21_LV5.same_target_majority_and_transport`, `21-E`, `Stage21_LV5.lean:L894`, Cloud CI Run `50237236911`).**
1. *Same-target $2b+1$ majority: for any $b \in \mathbb{N}$, target bit $y \in \mathrm{Bool}$, and $2b+1$ binary reports $r$, if $\mathrm{errorCount}(y, r) \le b$ then $\mathrm{strictMajority}(r) = y$; conversely, if $\mathrm{errorCount}(y, r) \ge b + 1$ then $\mathrm{strictMajority}(r) = \neg y$.*
2. *Coupling & TV two-arm loss-gap transport: on any finite state space $\mathrm{Fin}\, N$ with $[0,1]$-bounded arm losses $\ell_E, \ell_L$, if ideal and physical arm distributions $(P_E, Q_E)$ and $(P_L, Q_L)$ admit couplings with disagreement masses $\le \varepsilon_E, \varepsilon_L$ (or directly satisfy $\mathrm{TV}(P_E, Q_E) \le \varepsilon_E$ and $\mathrm{TV}(P_L, Q_L) \le \varepsilon_L$), then*
   $$
   \bigl|(\mathbb{E}_{P_E}[\ell_E] - \mathbb{E}_{P_L}[\ell_L]) - (\mathbb{E}_{Q_E}[\ell_E] - \mathbb{E}_{Q_L}[\ell_L])\bigr| \le \varepsilon_E + \varepsilon_L,
   $$
   *so any ideal gap strictly exceeding $\varepsilon_E + \varepsilon_L$ strictly survives physical transport.*

---

## 3. Gauge Invariance, Canonical Relabeling, Safe Shrinkage & Exact Integer Gates

### 3.1 Multi-Anchor Complex Operator Updates & Safe Shrinkage (`Stage10TheoremSuite.lean`, Run `50266044723`)

Before injecting physical channels into a downstream host or decoder, an estimator must decide whether an old reference operator $W$ can safely be updated to a new target channel $C_E$ using $K$ disclosed complex anchor subcarriers $x \in \mathbb{C}^K$ and new anchor observations $y \in \mathbb{C}^K$. Seven public theorems in [`research/stage10/formal/Stage10TheoremSuite.lean`](../../research/stage10/formal/Stage10TheoremSuite.lean) (verified in Cloud CI Run `50266044723`, plus per-theorem axiom log `LEAN_LOCAL_PRECHECK.txt`, all strictly in `{propext, Classical.choice, Quot.sound}`) formalize the exact operator-update frontier:

- **`S10-T1` (`single_anchor_unidentifiability_and_counterexample`, `L85`)**: Under single-anchor disclosure ($K = 1$, bin $0 = 1$) on the two-world pair $C_0 = (1, 1)$ and $C_1 = (1, M)$ ($M \ge 1$), every predictor suffers worst-case unseen-bin error $\ge (M-1)/2$, while exact single-anchor scaling incurs relative $L_2$ error $(M-1)/\sqrt{2}$ on $C_0$ versus $0$ for `flatFromLate` (unbounded negative transfer).
- **`S10-T2` & `S10-T2c` (`projection_visibility_and_collinear_blindspot`, `L374`; `collinear_phase_jump_blindspot`, `L431`)**: For nonzero $x \in \mathbb{C}^K$, the complex projection residual $Q = \|y - c_0 x\|_2^2$ ($c_0 = \langle x, y\rangle / \|x\|_2^2$) satisfies $Q = 0 \iff y \in \operatorname{span}_{\mathbb{C}}\{x\}$, forcing $Q \equiv 0$ identically when $K = 1$. Moreover, for any $K \ge 1$ and whole-band phase jump $y = e^{i\theta} x$, $Q = 0$ remains completely blind whereas complex gain innovation satisfies $c_0 - 1 = e^{i\theta} - 1$ (explicitly $-2 \neq 0$ at $\theta = \pi$).
- **`S10-T3` (`robust_shrinkage_relative_to_fallback`, `L523`)**: Under bounded perturbations $\|e_A\|_2 \le B_A$ and $\|e_E\|_2 \le B_E$, anchor prediction $p = c_\lambda W_E$, fallback $b_E$, distance $d = \|p - b_E\|_2$, and radius $D = B_E + \|W_E\|_2(|c_\lambda - c_0| + \sqrt{B_A^2 - Q}/\|x\|_2)$, setting $\hat{\alpha}_{\text{safe}} = \max(0, 1 - D/d)$ (and $0$ at $d = 0$) and $\hat{C}_E = b_E + \hat{\alpha}_{\text{safe}}(p - b_E)$ guarantees $Q \le B_A^2$, $\|C_E - p\|_2 \le D$, exact zero negative transfer
  $$
  \|\hat{C}_E - C_E\|_2^2 - \|b_E - C_E\|_2^2 \le -(\hat{\alpha}_{\text{safe}}\, d)^2 \le 0,
  $$
  exact fallback reversion when $d \le D$, and exact boundary attainment on $C_E^{\text{bd}} = p + (D/d)(b_E - p)$.
- **`S10-T4` (`operator_error_to_discrete_decision_margin`, `L771`)**: Under left-closed tie-maps-up 3-class amplitude quantization ($t_1 < t_2$), complex operator error $\|z - \hat{z}\| \le \varepsilon$ preserves exact discrete class whenever $\min(|\|\hat{z}\| - t_1|, |\|\hat{z}\| - t_2|) > \varepsilon$, and preserves pairwise amplitude/class order whenever $\|\hat{z}_i\| - \|\hat{z}_j\| > 2\varepsilon$.
- **`S10-T5` & `S10-T5c` (`gated_state_operator_rank_separation`, `L892`; `gated_state_matrix_factorization_gap`, `L941`)**: On any reachable subspace $W$ of dimension $d > r$ with distinct scalar decay gates $g_1 \neq g_0$, the multiplicative operator difference $(g_1 - g_0)\operatorname{id}$ has full rank $d$ and cannot be matched by any rank-$\le r$ linear map $L$; for any factored matrix $U V^\top$ ($r < d$), there exists a unit kernel witness $u \in \ker(U V^\top)$ attaining exact Euclidean gap $|g_1 - g_0| > 0$.

### 3.2 Exact Integer `C4` Invariance, B2 Fiber Census & Canonical Relabeling (`20-E`, `20-F`, `20-G`, Run `50237236911`)

In hardware-grounded RF testing, floating-point phase rotations can leak subtle power or rounding artifacts across twin waveforms, while uncanonical slot ordering or parity leaks can create unintended shortcut baselines. Three theorems in [`research/stage20_rcg_rnd/formal/Stage20_Locked.lean`](../../research/stage20_rcg_rnd/formal/Stage20_Locked.lean) lock down these invariants in exact integer and finite arithmetic:

- **Theorem 3.1 (`Stage20_Locked.c4_exact_power`, `20-E`, `Stage20_Locked.lean:L215`)**: On $\mathbb{Z} \times \mathbb{Z}$, the quarter-turn action `c4Act` ($k = 0:(I,Q)$, $1:(-Q,I)$, $2:(-I,-Q)$, $3:(Q,-I)$) satisfies exact cyclic group-action axioms of order $4$, preserves both exact integer squared power $I^2 + Q^2$ and the ordered square pair $(\min(I^2, Q^2), \max(I^2, Q^2))$ identically, and preserves the symmetric signed 16-bit ADC box $[-32767, 32767]^2$. Conversely, the asymmetric `int16` minimum $-32768$ breaks closure under $k \in \{1, 2, 3\}$ (`(-32768, 0)` fails at $k = 2, 3$; `(0, -32768)` fails at $k = 1$), justifying the symmetric `[-32767, 32767]` clamping contract.
- **Theorem 3.2 (`Stage20_Locked.comp_fiber_and_interventions`, `20-F`, `Stage20_Locked.lean:L899`)**: Exhaustive formal census over all $4^4 = 256$ discrete 4-slot phase states $\phi : \mathrm{Fin}\, 4 \to \mathrm{Fin}\, 4$ proves:
  1. Every joint modular-sum pair $(x_1, x_2) = (k_{01} + k_{23} + \delta_1,\; k_{02} + k_{32} + \delta_2) \pmod 4$ has exact fiber cardinality `16`.
  2. Fixing any directed edge $u \to v$ ($u \neq v$) to any value $c \in \mathrm{Fin}\, 4$ leaves exactly `16` preimages for every $x_1$.
  3. For $x_2$, fixing edge $0 \to 3$ (or $3 \to 0$) yields **`32` parity-compatible / `0` parity-incompatible** preimages according to $x_2 \equiv c + \delta_2 \pmod 2$ (explaining the exact $1/2$ single-edge shortcut baseline), while fixing any of the other 10 directed edges yields `16`.
  4. Single-operand interventions `c1T1`, `c1T2`, `c2T1`, `c2T2` shift the targeted operand and composite sum by $+t \pmod 4$ while fixing the other operand; compensating $T_1(1) T_2(-1)$ mutates both operands while leaving the sum invariant; shared-endpoint slot-2 rotation `c2SharedPlus1` preserves edge $0 \to 3$ while shifting $x_2$ by $+2 \pmod 4$; and every option-map bijection `opt : FinPerm 4` inverts uniquely with cyclic label shifts changing the winning letter without altering the residue.
- **Theorem 3.3 (`Stage20_Locked.canonical_relabel_conjugate`, `20-G`, `Stage20_Locked.lean:L1305`)**: For any 4-slot permutation $\sigma : \mathrm{FinPerm}\, 4$, pairwise distinct start times $s : \mathrm{Fin}\, 4 \to \mathbb{Z}$, and upper-triangular Hermitian operator $U$ (real diagonal), canonical ascending-start relabeling with reversal conjugation yields strictly ascending canonical starts, a Hermitian canonical matrix, identical canonical starts and matrices, and identical ordered canonical query endpoints for every query $(u, v)$. An explicit counterexample (`nonDistinctStarts`, `swap01`, `nonDistinctOp`) proves that dropping distinctness permits identical start vectors to carry opposite edge phases ($+i \neq -i$).

### 3.3 Tree Gauge Fixing, Wilson Loops, CFO Envelope & EM2 Covariance (`20-H`, `20-I`, `20-J`, plus `Stage19_20` Context)

Four theorems in `Stage20_Locked.lean` (verified in Run `50237236911`) establish the exact gauge geometry of multi-slot complex coherent operators—complementing seven earlier algebraic theorems in [`research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean`](../../research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean) (`S19-A..C` text-prior cancellation and B2 parity; `S20-A..D` Hermitian symplectic $U(1)$ invariance, local $U(1)^3$ Wilson-loop CFO invariance, equidistant CFO cancellation, and rank-1 scalar Wilson-loop real-nonnegative collapse, currently tagged `STATIC_ONLY_NEEDS_CI_CHECK` pending archived Cloud CI Run ID):

- **Theorem 3.4 (`Stage20_Locked.tree_gauge_and_cycle`, `20-H`, `Stage20_Locked.lean:L1545`)**: On any finite rooted tree $T$ with unit-modulus Hermitian edge matrix $U$, the unit-modulus node potential $d = \mathrm{treePotential}(T, U)$ ($d_{\text{root}} = 1$) trivializes every tree edge in both directions (`matGauge d U (parent v) v = 1` and `matGauge d U v (parent v) = 1`) and places the fundamental cycle product on every chord $(a, b)$, which is strictly invariant under all local unit-modulus gauges $g$. While every collinear nonzero triple $(c_1 u, c_2 u, c_3 u)$ has normalized Wilson loop identically equal to $1$, the explicit non-collinear witness $z_1 = (1, 0)$, $z_2 = (1, 1)$, $z_3 = (1, i)$ attains unnormalized loop $1 + i$ ($\operatorname{Im} = 1 \neq 0$) and normalized loop with strictly positive imaginary part ($\neq 1$).
- **Theorem 3.5 (`Stage20_Locked.centered_phase_bound`, `20-I`, `Stage20_Locked.lean:L1744`)**: For burst length $L \ge 1$, sample index $0 \le t < L$, centered coordinate $\tau = t - (L-1)/2$, residual frequency error $\delta \in \mathbb{R}$, and complex sample $x \in \mathbb{C}$,
  $$
  |\delta \tau| \le |\delta| \frac{L - 1}{2}, \qquad \|e^{i\theta} - 1\| \le |\theta|, \qquad \|e^{i\delta\tau} x - x\| \le |\delta| \frac{L - 1}{2} \|x\|.
  $$
- **Theorem 3.6 (`Stage20_Locked.triangle_covariance`, `20-J`, `Stage20_Locked.lean:L1849`)**: Under any diagonal unit-modulus gauge $d$ ($|d_k|^2 = 1$), the degree-normalized 2-hop triangle product $G D_{\text{deg}}^{-1} G$, degree vector `emDeg`, support-masked update `emMaskedStep`, RMS denominator `rmsScaleDenom`, and full RMS-normalized EM2 layer `rmsNormMat` are strictly gauge-covariant ($H \mapsto D^* H D$) and preserve Hermitian symmetry for symmetric real masks $M$ and real scales $\alpha, s$. Crucially, every 3-point Wilson loop $G_{ij} G_{jk} G_{ki}$ is strictly gauge-invariant, and the explicit opposite-sign Hermitian states `loopWitnessGPos` ($\operatorname{Im}(G_{01}) = +1$) and `loopWitnessGNeg` ($\operatorname{Im}(G_{01}) = -1$, related by node-1 $\pi$ flip $d = (1, -1, 1)$) induce the **exact same** 3-point Wilson-loop tensor—proving that a `LOOP_ONLY` classifier cannot separate opposite-sign edge phases without gauge-covariant edge features (matching Stage 20C's CPU result `LOOP_ONLY = 0/64` across all 54 directional cells in `research/stage20_pairformer_cpu/README.md`).

### 3.4 Float-Free Exact Integer Statistical Gate Certification (`20-K`, Run `50237236911`)

Multi-arm pre-registered protocols are vulnerable to floating-point tail inaccuracies near strict Bonferroni boundaries. Stage 20 locks a 30-slot Bonferroni family with exact rational per-slot threshold $\alpha_{\text{slot}} = 0.05 / 30 = 1/600$ and certifies every discrete decision boundary in pure integer arithmetic inside Lean 4.36.0:

**Theorem 3.7 (`Stage20_Locked.integer_gate_certificates`, `20-K`, `Stage20_Locked.lean:L2427`, Cloud CI Run `50237236911`).** *Using exact Pascal-row natural-number arithmetic scaled by $600$:*
1. **$\mathrm{Binom}(64, 4/5)$ exact boundaries**: $600 \cdot \mathrm{upperBinom64}(61) \le 5^{64} < 600 \cdot \mathrm{upperBinom64}(60)$ (certifying `>= 61/64` PASS vs. `60/64` INCONCLUSIVE) and $600 \cdot \mathrm{lowerBinom64}(40) \le 5^{64} < 600 \cdot \mathrm{lowerBinom64}(41)$ (certifying `<= 40/64` FAIL vs. `41/64` INCONCLUSIVE).
2. **Complete exact McNemar characterization ($w + l \le 64$, $l \le w$)**: `11:0` passes while `10:0` fails; for every $l \in \{0,\dots,19\}$, `mcnemarPass w l <-> mcnemarThresh l <= w` with explicit pass/fail witnesses at `mcnemarThresh l` and `mcnemarThresh l - 1`; and for every $l \ge 20$ with $w + l \le 64$, `mcnemarPass w l` is strictly infeasible.
3. **Complete exact `DIR` threshold characterization**: For every $k \in \mathrm{Fin}\, 17$ ($f = 48 + k \in \{48,\dots,64\}$) and $y_2 \le f$, `dirPass f y2 <-> dirThresh k <= y2`, witnessing exact pass at `dirThresh k` and exact failure at `dirThresh k - 1`.

---

## 4. Representation & Readout Bottlenecks in Frozen Neural Hosts (`Stage12Math.C1..C5`)

When coherent physical quantities are injected as continuous vectors into a frozen pretrained Transformer/DeltaNet host, five mathematically distinct bottlenecks govern sensitivity, expressivity, optimization, multi-primitive interference, and phase visibility. All **139 public theorems** across [`C1_RMSNormSaturation.lean`](../../research/stage12_math/formal/C1_RMSNormSaturation.lean) through [`C5_PhaseBlindCoherentLift.lean`](../../research/stage12_math/formal/C5_PhaseBlindCoherentLift.lean) were verified in GitHub Actions Run `47431585826` (`f4a5ed8c`, `-DwarningAsError=true`) with committed per-theorem JSON certificates in [`docs/ci_certs/stage12_math/`](../../docs/ci_certs/stage12_math/) (every theorem strictly in `{Classical.choice, Quot.sound, propext}`).

### 4.1 C1: RMSNorm Ray Saturation & Constant-Norm Multi-Knot Basis (`38` Theorems)

For any affine scalar residual write $h(z) = h_0 + z r \in \mathbb{R}^D$ ($r \neq 0$, orthogonal or non-orthogonal to $h_0$) entering parameter-free RMSNorm $\gamma_\varepsilon(z) = \sqrt{D}\, h(z)/\sqrt{\|h(z)\|_2^2 + D\varepsilon}$ ($\varepsilon \ge 0$), `Stage12Math.C1` proves:
- **Universal Two-Point Sensitivity Tradeoff (`lagrange_two_point`, `ray_speed_product`, `readout_sensitivity_product`)**: For every pair $z_1 \neq z_2$ and every $L_{\text{read}}$-Lipschitz readout $f : \mathbb{R}^D \to \mathbb{R}$,
  $$
  \|\gamma_\varepsilon'(z_1)\|_2 \cdot \|\gamma_\varepsilon'(z_2)\|_2 \le \frac{D}{(z_1 - z_2)^2}, \qquad S(z_1) \cdot S(z_2) \le \frac{D\, L_{\text{read}}^2}{(z_1 - z_2)^2},
  $$
  paired with an explicit counterexample (`one_power_lipschitz_counterexample`) falsifying the dimensionally incorrect linear-$L$ bound $D L / (\Lambda \delta^2)$ for every $L > 1$. Non-orthogonality merely shifts the peak to $z_* = -\langle h_0, r\rangle / \|r\|_2^2$ without escaping saturation.
- **Calculus-Free Chord Compression, Threshold Collapse & Two-Column Crowding (`ray_chord_same_side`, `threshold_slope_and_tail`, `two_write_crowding`)**: On the same side of $z_*$, secant chords shrink as $O(1/(u_1 u_2))$. While a homogeneous linear head *can* place its zero crossing at any finite $\tau$, even the optimal head suffers $O(|\tau - z_*|^{-2})$ crossing-slope collapse and $O(|\tau - z_*|^{-1})$ outward tail-margin collapse. Two linear columns retain far-field ratios but suffer $O(1/|z_2|)$ cross-window crowding.
- **Constructive Remedy & Isometric Compression (`paired_sqnorm`, `paired_order_bound`, `augmented_step_gram`, `augmented_step_order`, `write_gain_perturbation`, `perturbed_step_margin`)**: Pure bipolar $\{-1, +1\}^K$ thermometers are defeated by every real skew-symmetric form (`bipolar_extremes_indistinguishable`: $(+\mathbf{1})^\top S (-\mathbf{1}) = 0$). By contrast, the paired quadrature basis $\psi_k(E) = \frac{c}{\sqrt{K}}(\sqrt{1 - u_k(E)}, \sqrt{u_k(E)}) \in \mathbb{R}^{2K}$ maintains exact constant norm $\|\psi(E)\|_2 = c$, eliminates RMSNorm saturation under scaled isometric writes ($R^\top R = \beta^2 I$, $R^\top h_0 = 0$), achieves uniform linear threshold margin $\pm c/\sqrt{2K}$, satisfies the unit-norm skew-bilinear order bound $\psi(E_1)^\top S \psi(E_2) \ge \frac{c^2}{K}\sum_k (u_k(E_1) - u_k(E_2))$, compresses **isometrically** from $2K \to K+1$ for hard step knots via $\phi(E) = \frac{c}{\sqrt{2}}(1, \sigma(E)/\sqrt{K})$, and obeys an explicit denominator-perturbation margin bound under non-orthogonal baseline leakage $|\langle h_0, R\psi(E)\rangle| \le \eta$.

### 4.2 C2: Curved Numeral Manifold Obstructions & Barycentric Alignment (`9` Theorems)

`Stage12Math.C2` rigorously separates geometric approximation lower bounds from readout obstructions:
- **Falsification of Naive Curvature-Implies-Failure (`rank1_monotone_threshold_counterexamples`)**: Curvature or arbitrarily high affine rank alone does *not* imply rank-1 threshold failure—explicitly witnessed by $e(x) = (1, x, R\cos\omega x, R\sin\omega x)$ vs. $L(x) = (1, x, 0, 0)$ under frozen zero-bias $w_\tau = (-\tau, 1, 0, 0)$ (reconstruction error $|R|$, readout error identically $0$).
- **Sharp Geometric Lower Bounds (`rank1_affine_three_knot_minimax_error`, `helical_three_knot_affine_lower_bound`, `arbitrary_line_quarter_turn_lower_bound`)**: On 3 knots, any rank-$\le 1$ affine map incurs exact minimax error $\kappa/2$ ($\ge R/2$ on a helix of radius $R$); even allowing an *arbitrary nonlinear scalar warp* $\phi(x)$ along any 1D line in $\mathbb{R}^D$, a quarter-turn quartet forces universal sharp error $\ge R/\sqrt{2}$.
- **Readout Obstructions & Constructive Splines (`rank1_band_indicator_impossibility`, `frozen_positive_dependence_readout_obstruction`, `zero_bias_semicircle_three_yes_four_no`, `barycentric_knot_interpolation_exact_and_quadratic_bound`, `barycentric_dual_linear_separability_and_band_realization`)**: No affine readout of a rank-1 line can realize a 2-threshold band indicator; any positive linear dependence among frozen readout normals defeats all affine writes; on a zero-bias semicircle tangent readout, every 3 interior thresholds are realizable while **no 4** are realizable. Piecewise-linear barycentric knot interpolation achieves exact knot recovery, sharp $\frac{L_2}{8}\Delta^2$ quadratic remainder, and exact continuous $x - \tau$ and signed band recovery under biorthogonal anchors.

### 4.3 C3: Spherical-Square Simplex Saddle, Vertex Gradient Death & $S_d$ Equivariance (`38` Theorems)

For the spherical-square simplex parametrization $\hat{p}_j(u) = u_j^2 / \|u\|_2^2$ used in Stage 12 query heads, `Stage12Math.C3` establishes:
- **Sign-Orthant Non-Convexity & KKT Optimum (`sqSimplex_fiber_card`, `smoothCE_min_iff_threshold`, `smoothCE_self_min_iff`, `sqCE_midpoint_gap`, `sqCE_flip_argmax_strict`, `sqCE_nonmax_flip_counterexample`)**: The unit-sphere fiber of target $t$ has exact cardinality $2^{|\operatorname{supp}(t)|}$. Under prediction-smoothed CE $L_\varepsilon(u) = H(t, (1-\varepsilon)\hat{p}(u) + \frac{\varepsilon}{d}\mathbf{1})$, $q^{\text{opt}} = t$ holds **iff** $t$ is uniform on its positive support; flipping a maximal-mass coordinate strictly increases $L_\varepsilon$ for all $\varepsilon \in (0,1)$, whereas flipping a non-maximal active coordinate can *decrease* $L_\varepsilon$ (explicit counterexample at $d=2, \varepsilon=1/2, t=(1/4, 3/4)$).
- **Zero-Coordinate Wall, Spike Scale & Sharp Frobenius Jacobians (`sqCE_partial`, `sqCE_spike_eval`, `sqCE_wall_positive_curv_counterexample`, `sqJac_frob_sq`, `sqJac_vertex_bound`, `softmaxJac_frob_sq`, `softmaxJac_vertex_bound`)**: At $u_k = 0$ under $\varepsilon > 0$, $\partial_k L_\varepsilon = 0$ identically (with normal curvature that can even be positive!), while at $|x_k| = \sqrt{\alpha}$ ($\alpha = \frac{\varepsilon}{d(1-\varepsilon)}$) the derivative exhibits a sharp gradient spike of leading coefficient $\alpha^{-1/2}$ ($= 894.42$ at $d = 8, \varepsilon = 10^{-5}$). Exact Frobenius Jacobians obey $\|J_{\hat{p}}(u)\|_F^2 = \frac{4}{\|u\|_2^2}(1 - \|\hat{p}\|_2^2)$ and $\|J_\sigma(u)\|_F^2 = S_2 - 2 S_3 + S_2^2 \le 4\eta^2(1-\eta)^2$ near any vertex $1-\eta$ ($\eta \in [0, 1/2]$)—explicitly falsifying the weaker draft bound $\sqrt{2}\eta$ via `softmaxJac_binary_counterexample_sqrt2`.
- **Softmax Convexity, Reverse-KL Barrier & $S_d$ Equivariance (`lse_strict_convex_mod_const`, `softmaxCE_firstOrderGap`, `softmaxCE_sparse_no_finite_stationary`, `uniformKL_stationary_floor`, `intertwiner_iff_rows`, `sharedScorer_reindex`, `sharedScorer_rename`)**: Softmax CE is globally convex in logits and linear heads (with exact KL first-order gap and no finite stationary point on sparse targets), Uniform Reverse-KL yields a convex non-vanishing restoring gradient and explicit stationary probability floor, and $S_d$ equivariance of linear heads holds iff $\rho(\pi)^\top w_{\pi(j)} = w_j$ while shared-weight scorers separate automatic key-reindexing equivariance from prompt-renaming covariance.

### 4.4 C4: Cross-Primitive Write Collision, Window Schur Collapse & Weight Desynchronization (`37` Theorems)

`Stage12Math.C4` decomposes multi-primitive write interference into three orthogonal laws:
- **RMSNorm Order Invariance & Cross-Primitive Knife-Edge (`rms_order_invariance`, `takeover_pos_iff`, `strict_grammar_vertex_iff`, `simultaneous_grammar_iff`, `knife_edge_intercept_counterexample`, `routed_write_separation`)**: Final pre-RMSNorm additive writes preserve every logit order identically, and all-$z$ grammar safety across two disjoint legal token pairs holds iff both endpoint slopes coincide **and** all four paired intercept inequalities hold (falsifying slope-only sufficiency via an explicit counterexample), whereas prompt-routed writes decouple slopes cleanly.
- **Unequal-Norm Window Schur Bound & Gram Optimality (`window_schur_decomposition`, `window_selective_readout_bound`, `window_nonidentifiable_iff`, `gram_condition_optimal_iff`)**: For two window write columns $r_1, r_2$ with cosine $\rho$, any distractor-rejecting linear readout ($\langle w, r_2\rangle = 0$) satisfies $|\langle w, r_1\rangle|^2 \le \|w\|^2\|r_1\|^2(1-\rho^2)$ with exact Gram-Schmidt attainment, non-identifiability holds iff $\rho^2 = 1$, and the $2\times 2$ Gram condition number reaches $\kappa_2(G) = 1$ **iff both** $\rho = 0$ **and** $\|r_1\| = \|r_2\|$.
- **Asymmetric Field-Weight Desynchronization (`decision_weight_ratio`, `weighted_gradient_sign_dominance`, `l2_reg_margin_sign_iff`, `twofield_desync_rectangle_iff`, `equal_prior_band_nonempty_iff`, `ball_min_from_multiplier`, `opposed_leverage_margin_iff`)**: Under weighted supervision $\ell_{S1} + \frac{\lambda}{T}\sum_t \ell_t$, the effective decision-field ratio is $1 + T/\lambda$ (`71x` at $T = 7$, `81x` at $T = 8$, $\lambda = 0.1$); under $L_2$-regularized (or Euclidean norm-ball constrained) logistic loss, the unique global minimizer obeys $\operatorname{sign}(b_i + t_i^*) = \operatorname{sign}(b_i + w_i / (2\mu))$, creating a nonempty common-prior $(+,-)$ desynchronization band $-w_1/(2\mu) < b < -w_2/(2\mu)$ **iff** $w_1 > w_2$.

### 4.5 C5: Diagonal Phase-Blindness, Exact $O(2)/U(1)$ Quotients & Sharp $3d-2$ Probe Minimality (`17` Theorems)

`Stage12Math.C5` provides the exact algebraic theory of phase visibility through diagonal channel operators $W = \operatorname{diag}(w)$ ($w \in \mathbb{C}^d$):
- **Diagonal Phase-Blindness & Matrix Boundary (`diagGram_eq_iff_coordU1Equiv`, `gram_factoring_readout_phase_blind`, `entrywise_phase_blind_iff_row_support_le_one`)**: Indexed diagonal Grams $\langle W q_1, W q_2\rangle$ agree iff mode powers $|w_j|^2$ agree iff $w' \in U(1)^d \cdot w$, rendering any Gram-factoring readout identically constant on every per-mode phase orbit. A general $m \times d$ matrix is Gram-invariant under independent entrywise phase rotations **iff** every row has support size $\le 1$.
- **Exact $O(2)$ vs. $U(1)$ Quotients (`coherent_scaling_and_u1_invariance`, `self_and_real_probe_exact_o2_quotient`, `symQuad_breaks_conjugation`, `mixed_probe_polarization_recovery`, `all_complex_intensity_eq_iff_globalU1Equiv`)**: Every $U(1)$-invariant real-linear functional vanishes (quadratic degree $2$ is minimal). Both self-probe intensities $I_w(u, u) = |\langle u, W u\rangle|^2$ and real-probe intensities $I_w(u, v)$ ($u, v \in \mathbb{R}^d$) induce the **exact** $O(2) = U(1) \rtimes \mathbb{Z}_2$ conjugation-blind quotient (witnessed by $e_0 + i e_1$ vs. $e_0 - i e_1$), whereas mixed complex probes $u \neq v$ recover $\operatorname{Re}(\overline{w_a} w_b)$ and $\operatorname{Im}(\overline{w_a} w_b)$ by polarization and achieve anchor-free global $U(1)$ completeness.
- **Support-Graph Connectivity, Sharp $3d-2$ Chart Bound & Dual-Simplex Collision (`star_intensity_and_u3_quotient_recovery`, `edge_graph_identifiability_and_zero_anchor_breakdown`, `fixed_intensity_chart_lower_bound`, `crossCoherent_basis_and_simplex_complete`, `fixed_dual_simplex_heads_projected_fiber_and_collision`)**: On chart $U_a = \{w : w_a \neq 0\}$, **`3d - 2`** fixed rank-1 scalar intensity probes are **both necessary and sufficient** (`3 * d <= m + 2`, proved for arbitrary dense complex linear forms), whereas `2d - 1` real scalars suffice for complex correlator $J_w$. On a symmetric edge graph $G$, global $U(1)$ recovery holds iff the induced subgraph on $S(w) = \{j : w_j \neq 0\}$ is connected (zero-anchor star breaks down at $d \ge 3$). Any fixed pair of real simplex heads $(p_1, p_2)$ identifies only the projected vector $P w \in \mathbb{C}^2 \bmod U(1)$ and inevitably collides on $\ker_{\mathbb{C}} P \neq \{0\}$ for all $d \ge 3$ (even given all $d$ mode powers: $(1,1,i)$ vs. $(1,1,-i)$).

### 4.6 Empirical Context Alignment (Strict Non-Overclaim Note)

Independent real-hardware GPU experiments archived on `dad4d52c` (Stages 10, 15, 16, 17, 18, 19, and 20) exhibit failure modes consistent with these geometric and algebraic obstructions while remaining empirically scoped to the tested frozen checkpoints: single-layer bounded gate bridging on frozen `Qwen/Qwen3.5-4B` stopped at blind Gate 1 (`24/256` vs. `25/256` swapped, McNemar $p = 0.7095$); frozen per-token `307D` residual bridges failed across `0.5B / 3B / Qwen3.5-4B` (`0/64` blind, `POWER_68 = 0/64`); Stage 19 symbolic Route C achieved `B1 = 64/64`, `B_ABST = 64/64`, `B2-jump = 63/64` on `dev_gate64` while failing 2-hop modular composition (`B2-comp = 3/64` and `4/64`) and pure continuous `19B` halted at Stage-1 atomic gate (`2/16`); and Stage 20 halted at pre-registered early gates (`20A STOP_D0`, `20B STOP_ATOMIC_ID 9/32` with `PHASE = 3/8` [`6x` chance], `JUMP = 2/8` [`6.25x` chance], `POWER_68 = 0/32`, `NULL_68 = 0/32`, `blind` untouched). These empirical runs confirm the practical relevance of the bottlenecks analyzed in Sections 3–4 without implying that any Lean theorem proves universal architectural impossibility.

---

## 5. Machine-Checked Lean 4.36.0 Verification & Axiom Audit

All repository-wide metrics below are auto-generated directly by [`build_theorem_map.py`](build_theorem_map.py) into [`THEOREM_TO_AXIOM_MAP.json`](THEOREM_TO_AXIOM_MAP.json) and [`THEOREM_TO_AXIOM_MAP.md`](THEOREM_TO_AXIOM_MAP.md) via read-only static inspection (zero local `lean`/`lake`/`elan` invocation).

### 5.1 Repository-Wide Separation of LOC vs. Independent Declarations (`HEAD @ dad4d52c`)

| Metric | Raw Count (`28` Files) | Deduplicated (`27` Unique Files) | Audit Interpretation |
|---|---:|---:|---|
| Physical Lean LOC | **28,505** | **28,161** | Total lines (`24,657` non-empty code LOC after stripping comments). |
| Public `theorem` declarations | **504** | **480** | Excludes `24` duplicated `ForkCert.lean` declarations in `v2j_c_fork_lean_tight/`. |
| Public `lemma` declarations | **10** | **10** | All 10 reside in `Stage8Math/Prelude.lean`. |
| Total public `theorem` + `lemma` | **514** | **490** | Exact independent public proposition count across `research/`. |
| Explicit `#print axioms` targets | **492** | **468** | 1:1 match with all public declarations in `27/28` files (`Stage8Math/Prelude.lean` prints 27 root theorems; 22 public helpers are transitively exercised). |
| `private` helper `theorem`/`lemma` | **326** | **326** | Internal proof helpers, never double-counted as public theorems. |
| Definitions (`def`/`abbrev`/`structure`/`inductive`/`class`) | **404** | **390** | `383` public + `21` private definitions (raw). |
| Banned tokens (`sorry`/`admit`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) | **0** | **0** | Zero occurrences across all 28 `.lean` files; zero UTF-8 BOMs. |

### 5.2 Strict Cloud CI vs. Static-Only Verification Tiers

| Verification Tier | Files | Public Decls (Unique) | Cloud CI Run ID(s) / Evidence | Axiom Audit Status |
|---|---:|---:|---|---|
| **Stage 20–21 Locked & LV5** (`Stage20_Locked`, `Stage21_LV5`) | 2 | **12** (12) | Run `50237236911` (`109ed661`, `.github/workflows/stage20-21-lean.yml`, `FORMAL_OK` in `s20_lock_manifest.json`) | **`VERIFIED_IN_CLOUD_CI`** (`-DwarningAsError=true`, strict `{propext, Classical.choice, Quot.sound}`) |
| **Stage 12 C1–C5 Bottlenecks** (`C1..C5`) | 5 | **139** (139) | Run `47431585826` (`f4a5ed8c`, `.github/workflows/stage12-math-lean.yml`, committed JSON certs `docs/ci_certs/stage12_math/stage12_math_C1..C5.json`) | **`VERIFIED_IN_CLOUD_CI`** (`-DwarningAsError=true`, 139/139 exact per-theorem axiom lists in 3-axiom whitelist, `CRLF_CHECKOUT_EXACT` SHA match) |
| **Stage 10 Suite & Baseline** (`Stage10TheoremSuite`, `ObservationOperator`) | 2 | **10** (10) | Run `50266044723` (`dad4d52c`, `.github/workflows/stage10-lean-and-audit.yml`; `LEAN_LOCAL_PRECHECK.txt` matches LF SHA `027b566d0eb0`) | **`VERIFIED_IN_CLOUD_CI`** (strict 3-axiom whitelist; legacy `ObservationOperator` permits deprecation warnings & empty axiom list) |
| **Stage 9 Q3 Prefix Routing** (`Routing.lean`) | 1 | **11** (11) | Run `46439135970` / Job `141919101950` (`9512732e`, `.github/workflows/lean-and-audit.yml`, `LEAN_CHECK.txt`) | **`VERIFIED_IN_CLOUD_CI`** (11/11 exact per-theorem axioms in 3-axiom whitelist) |
| **Subtotal: `VERIFIED_IN_CLOUD_CI`** | **10** | **172** (**172**) | **4 indexed green GitHub Actions Lean 4.36.0 runs** | **100% strict 3-axiom compliant** |
| Stage 19–20 EM Algebraic Suite (`Stage19_20_EMTheorems.lean`) | 1 | 7 (7) | Wired to `.github/workflows/stage19-em-lean.yml`; no Run ID archived on `dad4d52c` | `STATIC_ONLY_NEEDS_CI_CHECK` (`WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID`) |
| Stage 8–9A Supporting Modules (`Stage8Math/*`, `OneBit`, `CacheRouting`, `SharedRouting`, `FiniteEnvelope`, `U1Routing`, `M2M3Exact`) | 11 | 184 (184) | Wired to `.github/workflows/lean-and-audit.yml` (`162` `#print axioms` targets + `22` unprinted `Prelude` helpers); local logs in `stage9a/results/lean.json`, `u1_shared_evidence/*axioms.txt`, `m2_m3_exact_frontier/lean_verify.log` | `STATIC_ONLY_NEEDS_CI_CHECK` (no GitHub Actions Run ID committed on `dad4d52c`) |
| Stage 14 `v2j_c_*` Finite-State Witnesses (`ForkCert` x2, `ForkRank`, `RingPeriod`, `CacheColors`, `ProductWord`) | 6 | 151 (127) | **Not in `.github/workflows/*.yml`**; local Linux Lean 4.36.0 `AXIOMS*.txt` & `FRESH.log` only | `STATIC_ONLY_NEEDS_CI_CHECK` (`NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY`) |
| **Total Repository (`HEAD @ dad4d52c`)** | **28** (**27** unique) | **514** (**490** unique) | — | **0 banned tokens across all 28 files** |

---

## 6. Relationship to Prior Preprints & Exploratory Branches

Paper A's exact incremental novelty and non-duplication boundaries are documented in full in [`ZENODO_5PAPER_OVERLAP_MATRIX.md`](ZENODO_5PAPER_OVERLAP_MATRIX.md) and [`LV5_DEC17_BRANCH_STATUS.md`](LV5_DEC17_BRANCH_STATUS.md):

1. **Five Prior Zenodo Preprints (`origin/main:papers/lv5-dec13/`, commit `a603b948`, Zenodo published `2026-12-16`)**:
   - `01-online-memory.md` (`5011d597...`) establishes rank-2 recursive state-width separations on coin mixtures and write-once binary arrays; Paper A makes no claim over discrete stream state-width theorems.
   - `02-active-evidence.md` (`d0a2717d...`) establishes deterministic zero-error destructive-read Hall-matching bounds; Paper A's `21-D` instead formalizes an inductive non-refundable accounting and causal-nonce ledger for a noisy RF protocol.
   - `03-freshness-budgets.md` (`9e771920...`) studies discrete pre- vs. post-observation replacement budgets; Paper A's `21-A..21-C` instead prove latent reset-rate non-identifiability, 3-view skewness inversion, and sharp Fréchet paired-error variance bounds.
   - `04-causal-composition.md` (`42d6374d...`) characterizes serial module-table composition $A \diamond B$ and two-tolerance approximate substitution; Paper A fixes single-cut interfaces and focuses on statistical identifiability, complex phase geometry, and neural bottlenecks, adding `21-E` solely for direct paired-arm 0–1 loss-gap transport.
   - `05-safe-revision.md` (`25af147d...`) proves discrete bit-flip safe-revision scheduling and median-codebook theorems; Paper A's `S10-T1..T5` instead prove continuous complex-Hilbert-space projection visibility and norm-ball safe shrinkage relative to fallback.
   - Companion preprint `papers/reversible-clock/retention-recomputation.pdf` (`ccd53774`) addresses reversible-clock retention vs. recomputation and is strictly disjoint from Paper A.
2. **Quarantine of Exploratory Branch `lv5-open-dec17 @ b4ef0414`**:
   - Commit `b4ef0414` (`LV5 R30`, reachable via `origin/research/dec17-lv5-r200-law-address-milestone`, disjoint from `dad4d52c`) contains 314 files across 30 rounds (`R1–R30`) and 15 Lean `4.19.0` files (`1,954` LOC; 13 unique files, `1,444` unique LOC).
   - Forensic inspection reveals that `b4ef0414`'s `MatrixChain.lean` invokes `Std.Tactic.BVDecide` (`bv_decide`), introducing the prohibited compiler-trust axiom **`Lean.ofReduceBool`** into 8 of 10 audited theorems (`information/matrix-chain/lean.log`), and that `ROUND26..ROUND30.zh.md` explicitly note zero Lean formalization on `b4ef0414`.
   - Accordingly, Paper A admits **only** the R22/R26/R27 mechanisms independently re-formalized from scratch in Lean `4.36.0` inside `Stage21_LV5.lean` (Run `50237236911`, zero `Lean.ofReduceBool`) and independently verified numerically and on real USRP X310 archive in `research/stage21_realrf_archive/`. All remaining `b4ef0414` outputs (including the $\mathbb{Z}_5$ compound-channel and R28–R30 retrieval-locality/adaptive-3-read results) are strictly quarantined as unverified exploratory companion work.

---

## 7. Limitations & Physical Scope

1. **No Fresh Shielded OTA Hardware Claims**: All real-SDR verifications cited in Section 2 come from historical offline archives (`ADALM-PLUTO` 850 MHz and `CTTC USRP X310` 433/708/2450 MHz, `449,680,104` oversampled complex entries, `EVAL_MODE = ARCHIVE_REPLAY`). The fresh shielded 8-4-8 OTA bench remains `FRESH_SHIELDED_OTA_8_4_8_PENDING` / `BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS`.
2. **Zero Fabricated Energy / Joule Metrics**: All resource budgets in this work are expressed strictly in sealed bit counts, discrete paid-read counts, wall-clock seconds, and exact parameter/token counts (`ZERO_FABRICATED_JOULES = true`).
3. **Model-Hypothesis Boundaries**: `Stage21_LV5.three_view_inverse` requires conditionally independent witnesses with positive slopes ($k_i > 0$); common-fault failures violate conditional independence and must be caught by explicit fail-closed guards. `Stage20_Locked.centered_phase_bound` and `Stage10.TheoremSuite.robust_shrinkage_relative_to_fallback` hold under their stated linear-CFO and bounded-perturbation envelopes; time-domain CFO in OFDM induces dense inter-carrier interference ($\mathcal{F} D_\phi \mathcal{F}^*$), not independent per-bin scaling.
4. **Pending Cloud CI Certificate Archival for Static-Only Modules**: While `172` theorems (covering Paper A's core Stage 10, Stage 12 `C1–C5`, Stage 20 `20-E..20-K`, Stage 21 `21-A..21-E`, and Stage 9 Q3 theorems) carry green Cloud CI Run IDs, `Stage19_20_EMTheorems.lean` (`7` theorems), `11` Stage 8–9A modules (`184` declarations), and `6` Stage 14 `v2j_c_*` modules (`127` unique declarations) require archived Cloud CI JSON certificates before promotion from `STATIC_ONLY_NEEDS_CI_CHECK`.
5. **No Universal Neural Impossibility Claim**: Stage 12 `C1–C5` formalize exact geometric and optimization obstructions of *specific* interfaces (scalar/2-column writes into RMSNorm, rank-1 writes against curved manifolds, spherical-square simplex heads, unconditional late-layer writes, and diagonal-Gram readouts). They do not preclude end-to-end trained, gauge-equivariant, or hybrid architectures from solving coherent phase reasoning.

---

## References

1. EM-FloatFormer Stage 20–21 Locked Formalization & Cloud CI (`Run 50237236911`, commit `109ed661`): `research/stage20_rcg_rnd/formal/Stage20_Locked.lean`, `research/stage20_rcg_rnd/formal/Stage21_LV5.lean`, `research/stage20_rcg_rnd/locks/s20_lock_manifest.json`.
2. EM-FloatFormer Stage 12 Mathematical Bottlenecks `C1–C5` & Cloud CI Certificates (`Run 47431585826`, commit `f4a5ed8c`): `research/stage12_math/formal/C1_RMSNormSaturation.lean` .. `C5_PhaseBlindCoherentLift.lean`, `docs/ci_certs/stage12_math/stage12_math_C1..C5.json`.
3. EM-FloatFormer Stage 10 Formal Theorem Suite (`Run 50266044723`, commit `dad4d52c`): `research/stage10/formal/Stage10TheoremSuite.lean`, `research/stage10/verdict/STAGE10_VERDICT.json`.
4. EM-FloatFormer Stage 21-O Historical Offline Archive Verification (`00ef62a4`): `research/stage21_realrf_archive/lv5_identifiability_and_frechet.py`, `research/stage21_realrf_archive/results/stage21_o_results.json`.
5. EM-FloatFormer Stage 20C CPU Physical Operator Pre-Audit (`6c3d28ac`): `research/stage20_pairformer_cpu/README.md`, `research/stage20_pairformer_cpu/results/stage20c_results.json`.
6. EM-FloatFormer Five Commit-Pinned LV5 Preprints (`origin/main:papers/lv5-dec13/`, commit `a603b948`, Zenodo release `2026-12-16`): `01-online-memory.md`, `02-active-evidence.md`, `03-freshness-budgets.md`, `04-causal-composition.md`, `05-safe-revision.md`.
7. EM-FloatFormer Companion Preprint (`ccd53774`, Zenodo release `2026-12-16`): `papers/reversible-clock/retention-recomputation.pdf`.
8. Conca, A., Edidin, D., Hering, M., & Vinzant, C. (2015). An algebraic characterization of injectivity in phase retrieval. *Applied and Computational Harmonic Analysis*, 38(2), 346–356.
9. Vinzant, C. (2015). A small frame and a certificate of its injectivity. *Sampling Theory and Applications (SampTA)*, `arXiv:1502.04656`.
10. Cover, T. M. (1969). Hypothesis testing with finite statistics. *Annals of Mathematical Statistics*, 40(3), 828–835.
11. Rivest, R. L., & Shamir, A. (1982). How to reuse a "write-once" memory. *Information and Control*, 55(1–3), 1–19.
12. Hall, P. (1935). On representatives of subsets. *Journal of the London Mathematical Society*, s1-10(1), 26–30.
13. Harper, L. H. (1966). Optimal numberings and isoperimetric problems on graphs. *Journal of Combinatorial Theory*, 1(3), 385–393.
