# Conjecture 4 Joint Mathematical Audit (with GPT-6.2-Astra `ultra`)

- **Subject**: Conjecture 4 — *Late-Layer Unconditional Write Cross-Primitive Logit Collision, Window-Column Collinearity Collapse, and Asymmetric Field-Weight Desynchronization*
- **Audit Mode**: Adversarial mathematical critique & co-proving with GPT-6.2-Astra (`model_reasoning_effort="ultra"`), verified against Stage 12 A100 BF16 Seed 1 artifacts (`research/stage12_pilot/results_seed1/`) and formalized in Lean 4.36.0 (`research/stage12_math/formal/C4_WriteCollisionWindow.lean`, `namespace Stage12Math.C4`, pinned `mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `-DwarningAsError=true`, strict 3-axiom whitelist `{propext, Classical.choice, Quot.sound}`).

---

## 0. Executive Verdict: Proven, Sharpened, and Falsified Clauses

| Draft Conjecture 4 Clause | Verdict | Exact Mathematical & Empirical Resolution |
|---|---|---|
| **1A. RMSNorm order invariance of final additive write** | **PROVEN (Exact)** | For a bias-free linear head $W$ after diagonal-gain RMSNorm ($\varepsilon > 0, D > 0$), adding $z r$ to the final pre-RMSNorm vector $h$ multiplies the affine numerator $W\Gamma h + z W\Gamma r$ by a single token-independent positive scalar $s(z) > 0$. Every strict ordering, tie, and argmax set is **identically preserved** over $\mathbb{R}$ (though logit margin magnitude saturates at $\le \sqrt{D}\|\Gamma^\top (W_i - W_j)^\top\|_2$). |
| **1B. Late Layer-30 write acts as a direct logit shortcut (Seed 1 attribution)** | **SHARPENED / SEED-1 CLAIM RETRACTED** | In `bridge_v12.py`, Layer 30 is followed by **Layer 31** (full attention + MLP) before final RMSNorm. `R_{30,F}` has a same-position identity branch on decode tokens (alongside Block 31's nonlinear output), whereas `R_{30,E}` is injected only on RF slots `0..7` (no same-position identity branch to decode positions after the first generated token). Moreover, Seed 1's `erased` vs `erased_keep_flags` contrast toggles `R_F` across **L14, L22, and L30 simultaneously** on RF and decode tokens. Thus Seed 1 identifies a massive **combined `R_F` flag-path spillover**, NOT an isolated L30 identity-branch effect. |
| **1C. Cross-primitive knife-edge condition** | **FALSIFIED & CORRECTED** | The draft implied slope matching ($\delta_{y_1^+} = \delta_{y_2^+}$ or $\delta_{y_1^\pm} = \delta_{y_2^\pm}$) plus legality at $z=0$ suffices for all-$z$ grammar preservation. **Falsified by explicit counterexample**: legal scores $(2+z, -2-z)$ and foreign scores $(z, 1-z)$ share slopes $(+1, -1)$ and are strictly legal at $z=0$ ($2 > 1$), yet for $z < -3/2$ the foreign token $1-z$ beats both legal tokens. The **exact necessary and sufficient** criterion for two disjoint pairs across all $z \in \mathbb{R}$ is BOTH endpoint slope equalities ($d_{1+}=d_{2+}, d_{1-}=d_{2-}$) **AND** all four paired intercept inequalities ($a_{1,1+}>a_{1,2+}$, $a_{1,1-}>a_{1,2-}$, $a_{2,2+}>a_{2,1+}$, $a_{2,2-}>a_{2,1-}$). |
| **2A. Equal-norm common/differential decomposition & collinearity unidentifiability** | **PROVEN & GENERALIZED TO UNEQUAL NORMS** | Generalized via the exact Schur-complement identity $\|u r_1 + v r_2\|^2 = \|r_1\|^2(1-\rho^2)u^2 + (\rho\|r_1\|u + \|r_2\|v)^2$ in any real inner-product space, giving: (i) tight selective-readout upper bound $|\langle w, r_1\rangle|^2 \le \|w\|^2\|r_1\|^2(1-\rho^2)$ for $\langle w, r_2\rangle = 0$ with exact Gram-Schmidt attainment; (ii) strict non-identifiability iff $\rho^2 = 1$ (kernel witness $(\|r_2\|, -\rho\|r_1\|)$); (iii) exact Gram conditioning optimality $(\operatorname{tr} G)^2/\det G \ge 4$ with equality ($\kappa_2(G)=1$) **iff BOTH $\rho = 0$ AND $\|r_1\| = \|r_2\|$**. |
| **2B. Correlated inputs imply collinear columns; collinearity caused Arm O P3 "collapse to chance"** | **FALSIFIED / SCOPED** | **Mathematical counterexample**: centered correlated $(z_1, z_2)$ with positive-definite covariance trained by MSE against $z_1 e_1 + z_2 e_2$ has unique population optimum with **orthogonal columns** ($[e_1, e_2]$). Empirically, Arm O's P3 `opp_window_answer` drop is `-13.10 pp` on raw `ANS` match (`66.13%` vs `53.03%`) but only **`-4.25 pp`** on official legality-gated `ans_ok` (`45.16%` vs `40.91%`), and the strata are heavily confounded by target window (`OLD` is gold on `96/124` same-answer rows vs `32/132` opposite-answer rows). |
| **3A. Stage 12 `P1/P2` `71×`/`81×` field-weight asymmetry & regularized desynchronization band** | **PROVEN (Sharp)** | Exact Stage 12 `P1/P2` weights are $w_S = 1+\lambda/T$, $w_A = \lambda/T$, ratio $w_S/w_A = 1 + T/\lambda$ (`71×` at $T=7$, `81×` at $T=8$, $\lambda=0.1$). On a shared coordinate, $|w_A g_A| < |w_S g_S|$ enforces strict instantaneous sign dominance. In orthogonal two-field L2-regularized (and equivalent Euclidean norm-ball) logistic minimization, the unique global minimizer satisfies $\operatorname{sign}(b_i + \theta_i^*) = \operatorname{sign}(b_i + w_i/(2\mu))$ exactly; the common-prior $(+,-)$ desynchronization band $-\frac{w_1}{2\mu} < b < -\frac{w_2}{2\mu}$ is nonempty **iff $w_1 > w_2$** (sharpening "empty iff $w_1=w_2$", which requires $w_1 \ge w_2$). Exact opposing-leverage 1D threshold is also proved. |
| **3B. Seed 1 proves AdamW + `71×` asymmetry caused `P2` `S1:A ANS:B` flip** | **RETRACTED / SCOPED** | Paired B+ rows show `S1:A ANS:B` already occurred `107/256` times under `erased`; turning `R_F` on shifted `ANS:B` from `134 → 235/256` (`91.80%`) and `S1:A ANS:A` from `120 → 4`, including **83 rows** switching `A→B` under identical generated prefixes through `ANS:`. Moreover, of `123` normal B+ `S1:A ANS:B` rows, `60` have gold `A/A` and **`63` have gold `B/B`** (where `ANS` is right and `S1` is wrong). Seed 1 used zero weight decay, momentum (`β₁=0.9`), and no loss-weight ablation. Thus Clause 3 establishes a **verified mathematical mechanism** explaining why `71×` asymmetry can desynchronize shared parameters even under AdamW and why equalizing weights is mandatory in Stage 13, rather than claiming Seed 1 isolated the `71×` ratio from `R_F` bias. |

---

## 1. Ground-Truth A100 Seed 1 Empirical Audit (`results_seed1/`)

### 1.1 Paired B+ Intervention Table (`n = 256` challenge rows per primitive)

Paired by `example_id` across `worker_out_B+_cs_erased.jsonl` (`R_F` receives $f=(0,0)$, `R_E` receives $z(0)$), `worker_out_B+_cs_keep_flags.jsonl` (`R_F` receives real packet flags $f$, `R_E` still at $z(0)$), and `worker_out_B+_cs_normal.jsonl` (both `R_F` and `R_E` active):

| Arm B+ Emitted Outcome (`n = 256` / primitive) | `erased` (`R_F=0, z(0)`) | `erased_keep_flags` (`R_F` ON, `z(0)`) | `normal` (`R_F` ON, `R_E` ON) |
|---|---:|---:|---:|
| P1 `S1:NO ANS:NO` | `5` | **`92`** (`+87` gained, `0` lost) | `33` |
| P1 `ANS:NO` (raw field) | `116` (`45.31%`) | **`231`** (**`90.23%`**) | `215` (`83.98%`) |
| P2 `S1:A ANS:A` | **`120`** (`46.88%`) | **`4`** (`1.56%`) | `5` (`1.95%`) |
| P2 `S1:A ANS:B` | `107` (`41.80%`) | `120` (`46.88%`) | `123` (`48.05%`) |
| P2 `ANS:B` (raw field) | `134` (`52.34%`) | **`235`** (**`91.80%`**, `+113 / -12`) | `236` (`92.19%`) |

Key verified facts from the raw JSONL files and code:
1. **Unconditional Flag Leakage Scope**: Every single `P1` (`256/256`, `f0 ∈ [31, 43]`, `f1 ∈ [16, 47]`) and `P2` (`256/256`, `f0 ∈ [31, 97]`, `f1 ∈ [16, 47]`) packet carries nonzero flags. `R_F` was trained in Stage 2 **exclusively on `P3` rows** (`S1:{SAFE, OLD}`, `ANS:{YES, NO}`), then frozen and injected unconditionally on all three primitives at `L14, L22, L30` across `is_rf_or_after` (both RF slots and all decode positions).
2. **Direct Prefix-Matched Switch on P2**: On **83 of 256 P2 rows**, restoring `R_F` switched the emitted answer token from `A` to `B` under **identical generated token prefixes** up to the step immediately preceding the answer value. Thus changing `S1` alone cannot explain the `ANS:B` collapse.
3. **Truth Split & Parser Bug on P2**:
   - Across normal `A / O / B0 / B+`, P2 `ANS:B` counts are **`244 / 208 / 209 / 236`** (`81.25%–95.31%`), while `S1:A ANS:A` counts are only **`6 / 17 / 6 / 5`**.
   - P2 gold truth is strictly balanced (`128` `S1:A ANS:A`, `128` `S1:B ANS:B`). Among `S1:A ANS:B` predictions, the `(gold A/A, gold B/B)` splits are: Arm A `(61, 73)`, Arm O `(76, 48)`, Arm B0 `(66, 63)`, Arm B+ `(60, 63)`.
   - **Critical evaluation bug (`eval_v12.py:69-94`)**: `parse_atomic_prediction` checks `s1 in VALID_S1_BY_PRIM[prim]` and `ans in VALID_ANS_BY_PRIM[prim]` **independently**, so self-contradictory `S1:A ANS:B` is currently scored as **`legal = True`** on `P2` (and `S1:HI ANS:NO` as `legal = True` on `P1`), whereas `S1:NO ANS:NO` on `P1` is out-of-field at `S1:` even though `NO` is legal in `P1`'s `ANS:` field. Therefore, the mathematical vocabulary must be indexed by `(primitive, field, prefix)`.
4. **Why Seed 1 Cannot Isolate L30 or `R_E` Amplification**:
   - Restoring normal `R_E` reduced P1 `S1:NO ANS:NO` from `92 → 33` (and changed P2 `ANS:B` from `235 → 236`), disproving any blanket claim that `R_E` amplified both failures.
   - Because `erased_keep_flags` toggles L14, L22, and L30 `R_F` simultaneously across RF slots and decode tokens, isolating L30 decode writes requires the layer × mask ablation specified in Section 5.

### 1.2 Saved Checkpoint Geometry (`bridge_{A,O,B0,B+}.pt`) & P3 Stratification

| Arm | Layer | $\|r_{\text{old}}\|_2$ ($a$) | $\|r_{\text{safe}}\|_2$ ($b$) | Ratio $a/b$ | Cosine $\rho$ | Selective retention $1-\rho^2$ | Actual diff/comm $\frac{a^2+b^2-2ab\rho}{a^2+b^2+2ab\rho}$ | Normalized $\frac{1-\rho}{1+\rho}$ | Gram $\kappa_2(G)$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **A** | L14 | `3.0312` | `2.4545` | `1.235` | `+0.8508` | `0.2761` | `0.0916` (`1/10.92`) | `0.0806` (`1/12.41`) | **`13.066`** |
| **A** | L22 | `2.0393` | `2.5901` | `0.787` | `+0.8467` | `0.2831` | `0.0970` (`1/10.31`) | `0.0830` (`1/12.05`) | **`12.877`** |
| **A** | L30 | `2.6404` | `2.5915` | `1.019` | `+0.7566` | `0.4275` | `0.1386` (`1/7.21`) | `0.1385` (`1/7.22`) | `7.221` |
| **O** | L14 | `4.3387` | `3.4443` | `1.260` | `+0.6951` | `0.5168` | `0.1926` | `0.1798` | `5.993` |
| **O** | L22 | `3.7476` | `3.3632` | `1.114` | `+0.6980` | `0.5129` | `0.1807` | `0.1779` | `5.716` |
| **O** | L30 | `3.8070` | `4.6251` | `0.823` | `+0.7622` | `0.4191` | `0.1442` | `0.1350` | `7.782` |
| **B0** | L14 | `4.5368` | `2.1721` | **`2.089`** | `+0.3610` | `0.8697` | `0.5610` | `0.4695` | `5.394` |
| **B0** | L22 | `3.9367` | `1.7026` | **`2.312`** | `+0.4005` | `0.8396` | `0.5482` | `0.4281` | `6.826` |
| **B0** | L30 | `3.8595` | `1.9589` | `1.970` | `+0.6540` | `0.5723` | `0.3090` | `0.2092` | `8.611` |
| **B+** | L14 | `4.3805` | `3.8329` | `1.143` | `+0.6719` | `0.5486` | `0.2005` | `0.1963` | `5.231` |
| **B+** | L22 | `4.2682` | `2.3733` | `1.798` | `+0.5913` | `0.6504` | `0.3313` | `0.2568` | `6.367` |
| **B+** | L30 | `2.7683` | `2.4767` | `1.118` | `+0.7020` | `0.5072` | `0.1781` | `0.1751` | `5.812` |

- Shared frozen `R_F` (verified identical across all four checkpoints): `L14: (1.087, 0.994, cos=+0.225)`, `L22: (1.252, 1.175, cos=-0.270)`, `L30: (1.292, 1.250, cos=-0.523)`.
- All 12 `R_E` matrices have full column rank (`ρ ∈ [0.3610, 0.8508]`), yet suffer severe Gram ill-conditioning (`κ₂(G) ∈ [5.23, 13.07]`) from **both** collinearity (`A/O/B+`) and column-norm imbalance (`B0`: $a/b \approx 2.31$).
- **Arm O P3 window-agreement split**: raw `ANS` match is `82/124 (66.13%)` on `opp_window_answer=False` vs `70/132 (53.03%)` on `True` (`-13.10 pp`), whereas official legality-gated `ans_ok` is `56/124 (45.16%)` vs `54/132 (40.91%)` (`-4.25 pp`), with target-window confounding (`OLD` is gold on `96/124` same-answer rows vs `32/132` opposite-answer rows).

---

## 2. Clause-by-Clause Rigorous Mathematical Audit

### 2.1 Clause 1: Direct-Logit Cross-Primitive Spillover, Exact Vertex Criterion & Corrected Knife-Edge

1. **Exact RMSNorm Order Invariance (`rms_scale_pos`, `rms_affine_logits`, `rms_order_invariance`)**:
   Let $E$ be a real normed vector space, $D > 0$, $\varepsilon > 0$, and $\mathrm{head} : E \to_{\mathbb{R}} (\iota \to \mathbb{R})$ be any linear map representing $W \circ \Gamma$ (fixed diagonal RMSNorm gain $\Gamma$ composed with bias-free unembedding $W$). For any final pre-RMSNorm additive write $h + z r$,
   $$s(z) := \left(\varepsilon + \frac{\|h + z r\|^2}{D}\right)^{-1/2} > 0, \qquad \mathrm{rmsLogits}(z)_t = s(z)\bigl(\mathrm{head}(h)_t + z\,\mathrm{head}(r)_t\bigr).$$
   Because $s(z) > 0$ is token-independent, every strict comparison, tie, and argmax set agrees **identically** with the affine numerator $L_t(z) = a_t + d_t z$.
   - *Important distinction*: While **ordering** is exact over $\mathbb{R}$, **margin magnitude** saturates ($|\ell_i(z) - \ell_j(z)| \le \sqrt{D}\|\Gamma^\top (W_i - W_j)^\top\|_2$), and post-norm token-dependent biases or BF16 rounding near ties break exact invariance.
   - *Architectural honesty*: In Stage 12 (`bridge_v12.py`), Block 31 sits between Layer 30 and final RMSNorm. Thus the affine model is exact for any final pre-RMSNorm write and for the isolated identity-branch contribution of same-position decode writes (`R_{30,F}`), whereas full Stage 12 logits also include Block 31's nonlinear attention/MLP transformation.

2. **Exact Positive & Negative Foreign Takeover Thresholds (`takeover_pos_iff`, `takeover_neg_iff`)**:
   Let legal tokens have affine scores $a_- + d_- z$ and $a_+ + d_+ z$ with $d_- < d_+$, and let a foreign token have score $b + e z$.
   - If $e > d_+$, the foreign token strictly beats **both** legal tokens iff
     $$z > \max\!\left(\frac{a_- - b}{e - d_-},\; \frac{a_+ - b}{e - d_+}\right).$$
   - If $e < d_-$, the foreign token strictly beats **both** legal tokens iff
     $$z < -\max\!\left(\frac{a_- - b}{d_- - e},\; \frac{a_+ - b}{d_+ - e}\right).$$
   Both thresholds are tight (equality ties at least one legal token). Note that the critical value can be negative when $b$ already exceeds $a_\pm$.

3. **Exact All-$z$ Single-Foreign Vertex Criterion (`strict_grammar_vertex_iff`)**:
   Define the legal crossover point $k := \frac{a_- - a_+}{d_+ - d_-}$ and vertex height $H := a_- + d_- k = a_+ + d_+ k$. Then
   $$\bigl(\forall z \in \mathbb{R},\; b + e z < \max(a_- + d_- z,\; a_+ + d_+ z)\bigr) \iff \bigl(d_- \le e \le d_+ \;\land\; b + e k < H\bigr).$$

4. **Corrected Two-Sided Cross-Primitive Knife-Edge Theorem (`simultaneous_grammar_iff`, `knife_edge_equal_slope_and_mean`, `knife_edge_intercept_counterexample`)**:
   Consider two disjoint legal pairs with shared slopes $d_{1-} < d_{1+}$ and $d_{2-} < d_{2+}$ and prompt-specific intercepts $a_{1,\cdot}, b_{1,\cdot}$ (on Prompt 1) and $a_{2,\cdot}, b_{2,\cdot}$ (on Prompt 2). Strict grammar preservation on **both** prompts for **all** $z \in \mathbb{R}$ holds **if and only if**:
   $$d_{1-} = d_{2-} \;\land\; d_{1+} = d_{2+} \;\land\; b_{1-} < a_{1-} \;\land\; b_{1+} < a_{1+} \;\land\; b_{2-} < a_{2-} \;\land\; b_{2+} < a_{2+}.$$
   - In particular, the two slope equalities force identical within-pair decision slopes ($d_{1+} - d_{1-} = d_{2+} - d_{2-}$) and identical pair means ($\frac{d_{1-}+d_{1+}}{2} = \frac{d_{2-}+d_{2+}}{2}$), a codimension-2 constraint in free $\mathbb{R}^4$ slope space.
   - **Explicit counterexample falsifying slope-only sufficiency**: Legal lines $(2+z, -2-z)$ and foreign lines $(z, 1-z)$ share exact slopes $(+1, -1)$ and are strictly legal at $z = 0$ ($\max(2,-2) = 2 > \max(0,1) = 1$), yet at $z = -2$ the foreign score $1 - (-2) = 3$ strictly beats $\max(0, 0) = 0$.

5. **Constructive Prompt-Routed Separation (`routed_write_separation`)**:
   A prompt-conditioned write assigning own legal scores $(K_p z, -K_p z)$ ($K_p > 0$) and foreign score $-C$ ($C > 0$) achieves legal maximum $K_p |z| > -C$ (strict grammar gap $C + K_p |z|$) and binary decision gap $2 K_p |z|$ for **all** $z \in \mathbb{R}$, with **independent** slopes $K_1 \ne K_2$ — strictly impossible in the shared-slope four-token model.

### 2.2 Clause 2: Unequal-Norm Window Geometry, Selective Readout & Gram Conditioning

In any real inner-product space $E$, let $r_1, r_2 \in E$ with norms $a = \|r_1\|, b = \|r_2\|$ and inner product $\langle r_1, r_2\rangle = \rho a b$ ($|\rho| \le 1$ by Cauchy–Schwarz):

1. **General Schur-Complement Decomposition (`window_schur_decomposition`)**:
   $$\|u r_1 + v r_2\|^2 = \|r_1\|^2 (1 - \rho^2) u^2 + \bigl(\rho \|r_1\| u + \|r_2\| v\bigr)^2.$$
2. **Equal-Norm Common/Differential Energy Decomposition (`window_common_differential_equal_norm`)**:
   When $\|r_2\| = \|r_1\| = \beta$,
   $$\|u r_1 + v r_2\|^2 = \beta^2 \left[\frac{1 + \rho}{2}(u + v)^2 + \frac{1 - \rho}{2}(u - v)^2\right].$$
   Notice the three distinct empirical numbers on Arm A L14 ($a=3.0312, b=2.4545, \rho=0.8508$): actual unequal-norm differential/common energy ratio `0.09157` (`1/10.92`), unit-normalized `(1-ρ)/(1+ρ) = 0.08060` (`1/12.41`), and selective distractor-rejected readout retention `1 - ρ² = 0.27610`. Calling any of these an "SNR loss" requires specifying a noise model and readout.
3. **Selective-Readout Upper Bound & Exact Gram-Schmidt Attainment (`window_selective_readout_bound`, `window_selective_readout_attained`)**:
   For any linear readout $w \in E$ rejecting the distractor window ($\langle w, r_2\rangle = 0$, $\|r_2\| > 0$),
   $$|\langle w, r_1\rangle|^2 \le \|w\|^2 \|r_1\|^2 (1 - \rho^2),$$
   attained identically by $w^* = r_1 - \frac{\rho \|r_1\|}{\|r_2\|} r_2$ (which satisfies $\langle w^*, r_2\rangle = 0$ and is nonzero whenever $\|r_1\| > 0$ and $\rho^2 < 1$).
4. **Exact Kernel & Non-Identifiability Characterization (`window_kernel_iff`, `window_nonidentifiable_iff`)**:
   For $\|r_1\| > 0, \|r_2\| > 0, \rho^2 \le 1$,
   $$u r_1 + v r_2 = 0 \iff (1 - \rho^2) u^2 = 0 \;\land\; \rho\|r_1\| u + \|r_2\| v = 0,$$
   and a nontrivial kernel vector exists **iff $\rho^2 = 1$**, with explicit witness $(u, v) = (\|r_2\|, -\rho\|r_1\|)$. Note that single-layer collinearity establishes unidentifiability of that single write $h + u r_1 + v r_2$; whole-network unidentifiability requires the invisible direction to survive all layers.
5. **Exact Gram Conditioning Optimality (`gram_trace_det_gap`, `gram_condition_optimal_iff`)**:
   For the Gram matrix $G = \begin{pmatrix} a^2 & \rho a b \\ \rho a b & b^2 \end{pmatrix}$ with $a, b > 0$ and $\rho^2 < 1$:
   $$(\operatorname{tr} G)^2 - 4\det G = (a^2 + b^2)^2 - 4 a^2 b^2 (1 - \rho^2) = (a^2 - b^2)^2 + (2 a b \rho)^2 \ge 0,$$
   hence $\frac{(\operatorname{tr} G)^2}{\det G} \ge 4$ with equality ($\lambda_{\max}(G) = \lambda_{\min}(G) \iff \kappa_2(G) = 1$) **if and only if BOTH $\rho = 0$ AND $a = b$**. Thus **orthogonality alone is insufficient** under norm imbalance (e.g., Arm B0 L22 has $\rho = 0.4005$ yet $a/b = 2.312 \implies \kappa_2(G) = 6.826$).
6. **Falsification of "Correlated Inputs Force Collinear Columns"**:
   In a linear regression $h = R z$ with centered positively correlated $(z_1, z_2)$ ($\operatorname{Cov}(z) \succ 0$) trained by MSE against target $z_1 e_1 + z_2 e_2$, the unique population optimum is $R = [e_1, e_2]$ (orthogonal columns!). Alignment depends on $\langle \mathbb{E}[z_1 g], \mathbb{E}[z_2 g] \rangle$, not $\mathrm{corr}(m_{\text{old}}, m_{\text{safe}})$ alone.

### 2.3 Clause 3: Asymmetric Field-Weight Desynchronization (`S1` vs `ANS`)

1. **Exact Effective Loss Coefficients (`decision_weight_ratio`, `equal_decision_weight_ratio`)**:
   In `train_v12.py:491-513`, for `P1` ($T = 8$) and `P2` ($T = 7$), $\mathcal{L} = \ell_{S1} + \frac{\lambda}{T}\sum_{t=1}^T \ell_t$ assigns $w_S = 1 + \lambda/T$ and $w_A = \lambda/T$, yielding exact weight ratio
   $$\frac{w_S}{w_A} = 1 + \frac{T}{\lambda} = \begin{cases} 71 & (T=7,\; \lambda=0.1,\; \text{P2}), \\ 81 & (T=8,\; \lambda=0.1,\; \text{P1}), \end{cases}$$
   versus exact ratio $1$ under equal decision supervision $\frac{1}{2}(\ell_{S1} + \ell_{ANS}) + \frac{\lambda}{T}\sum_{t=1}^T \ell_t$.
2. **Shared-Coordinate Sign Dominance & Honest AdamW Scope (`gradient_sign_dominance`, `weighted_gradient_sign_dominance`)**:
   For a shared coordinate $g_j = x + y$, $|y| < |x| \implies x(x+y) > 0$, and in general $x(x+y) > 0 \iff -x^2 < x y$. For a two-term shared gradient $w_1 g_1 + w_2 g_2$, $|g_1| > \frac{w_2}{w_1}|g_2|$ (merely $1/71 \approx 1.41\%$ of `ANS`'s gradient) strictly fixes the sign of the summed coordinate gradient before AdamW computes its moments.
   - *Honest scope*: While decoupled coordinate scaling cancels in idealized $\varepsilon=0$ Adam, reweighting **summands** of a shared parameter changes the gradient sign *before* Adam sees it. Instantaneous sign dominance governs SignSGD and step-1 Adam (from zero moments); at later Adam steps ($\beta_1 = 0.9$), momentum $m_t = \beta_1 m_{t-1} + (1-\beta_1) g_t^{\text{clip}}$ can temporarily override a single-step gradient sign.
3. **Derivative-Free Softplus Support & Global Minimizer Theorem (`sigNeg_range`, `sigNeg_strictAnti`, `softplus_support`, `kkt_exists_unique`, `l2_reg_min_gap`, `l2_reg_min_iff_kkt`, `l2_reg_margin_sign_iff`, `twofield_min_iff`)**:
   With $q(x) = (1 + e^x)^{-1}$ and $\phi(x) = \log(1 + e^{-x})$, the exact identity $\exp(\phi(x+s) - \phi(x) + q(x)s) = (1-q)e^{qs} + q e^{-(1-q)s} \ge 1$ yields the strict supporting inequality $\phi(x+s) - \phi(x) \ge -q(x)s$ (strict for $s \ne 0$) without any derivative API. For $J_i(t) = w_i \phi(b_i + t) + \frac{\mu}{2} t^2$ ($w_i, \mu > 0$), a unique global minimizer $t_i^*$ exists, satisfies $J_i(t_i^* + s) - J_i(t_i^*) \ge \frac{\mu}{2} s^2$, is uniquely characterized by $\mu t_i^* = w_i q(b_i + t_i^*) \in (0, w_i)$, and obeys the exact three-way sign law:
   $$\operatorname{sign}(b_i + t_i^*) = \operatorname{sign}\!\left(b_i + \frac{w_i}{2\mu}\right).$$
4. **Exact Desynchronization Rectangle, Common-Prior Band & Norm-Ball Equivalence (`twofield_desync_rectangle_iff`, `equal_prior_desync_band`, `equal_prior_band_nonempty_iff`, `ball_min_from_multiplier`)**:
   - The strict $(+,-)$ desynchronization region ($b_1 + t_1^* > 0 \land b_2 + t_2^* < 0$) is **exactly** the open rectangle $b_1 > -\frac{w_1}{2\mu} \land b_2 < -\frac{w_2}{2\mu}$.
   - Under a common prior $b_1 = b_2 = b$, the ordered band $-\frac{w_1}{2\mu} < b < -\frac{w_2}{2\mu}$ is nonempty **if and only if $w_1 > w_2$** (ratio of endpoint magnitudes $= w_1/w_2 = 71$, additive width $= (w_1 - w_2)/(2\mu)$). For $w_1 \ge w_2$, equal weights $w_1 = w_2$ uniquely collapse this band to $\varnothing$.
   - For any $\mu > 0$, the penalized minimizer $(t_1^*, t_2^*)$ is also the **unique strict global minimizer** of $w_1\phi(b_1+x_1) + w_2\phi(b_2+x_2)$ on the Euclidean ball $x_1^2 + x_2^2 \le (t_1^*)^2 + (t_2^*)^2$.
5. **Exact Opposing-Leverage 1D Logistic Threshold (`opposed_leverage_min_iff_kkt`, `opposed_leverage_exists_unique`, `opposed_leverage_margin_iff`)**:
   For $F(u) = w_1\phi(b_1 + c_1 u) + w_2\phi(b_2 - c_2 u)$ ($w_i, c_i > 0$), a unique global minimizer $u^*$ exists and satisfies $w_1 c_1 q(b_1 + c_1 u^*) = w_2 c_2 q(b_2 - c_2 u^*)$. With $U = \max(-b_1/c_1,\; b_2/c_2)$,
   $$\bigl(b_1 + c_1 u^* > 0 \;\land\; b_2 - c_2 u^* < 0\bigr) \iff \frac{1 + \exp(b_1 + c_1 U)}{1 + \exp(b_2 - c_2 U)} < \frac{w_1 c_1}{w_2 c_2}.$$

---

## 3. Lean 4.36.0 Formalization Summary (`Stage12Math.C4`)

Target file: `research/stage12_math/formal/C4_WriteCollisionWindow.lean` (verified on GitHub Actions CI via `.github/workflows/stage12-math-lean.yml` and `scripts/ci/stage12_math_lean_audit.py` against Lean 4.36.0, `mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `-DwarningAsError=true`, strict 3-axiom whitelist `{propext, Classical.choice, Quot.sound}`).

- **Section 1 (10 public theorems)**: `rms_scale_pos`, `rms_affine_logits`, `rms_order_invariance`, `takeover_pos_iff`, `takeover_neg_iff`, `strict_grammar_vertex_iff`, `simultaneous_grammar_iff`, `knife_edge_equal_slope_and_mean`, `knife_edge_intercept_counterexample`, `routed_write_separation`.
- **Section 2 (8 public theorems)**: `window_schur_decomposition`, `window_common_differential_equal_norm`, `window_selective_readout_bound`, `window_selective_readout_attained`, `window_kernel_iff`, `window_nonidentifiable_iff`, `gram_trace_det_gap`, `gram_condition_optimal_iff`.
- **Section 3 (19 public theorems)**: `decision_weight_ratio`, `equal_decision_weight_ratio`, `gradient_sign_dominance`, `weighted_gradient_sign_dominance`, `sigNeg_range`, `sigNeg_strictAnti`, `softplus_support`, `kkt_exists_unique`, `l2_reg_min_gap`, `l2_reg_min_iff_kkt`, `l2_reg_margin_sign_iff`, `twofield_min_iff`, `twofield_desync_rectangle_iff`, `equal_prior_desync_band`, `equal_prior_band_nonempty_iff`, `ball_min_from_multiplier`, `opposed_leverage_min_iff_kkt`, `opposed_leverage_exists_unique`, `opposed_leverage_margin_iff`.

---

## 4. Stage 13 Placement, Orthogonality, Loss & Discriminating Diagnostic Prescription

| Axis | Concrete Stage 13 Implementation & Acceptance Gate |
|---|---|
| **1. Zero-cost Seed-1 Disentanglement Audit First** | Before retraining, evaluate the existing Seed 1 checkpoints with separate masks for RF-slot vs decode-position `R_F` at `L14`, `L22`, and `L30`, and include the missing **`normal`-energy + flags-OFF** cell. Record teacher-forced `:A` vs `:B` and legal-vs-foreign margins at matched prefixes alongside free generation. |
| **2. Slot-Only Earlier Placement (Drop L30 Decode-Token Writes)** | Move physical writes (`R_E` and `R_F`) to **RF slots only** at **L14 and L22** (ahead of full-attention routing blocks 15 and 23), dropping `L30` physical writes in the baseline Stage 13 arm (keeping `FormatAdapterRank2` as a controlled factor and testing L30 slot-only add-back separately). Optionally insert an unwritten separator token after carrier slot 7 if eliminating the same-position identity path to the first generated token is desired. |
| **3. Scope-Matched Flag Path Training** | Either gate `R_F` via a prompt-conditioned routing gate (tested for zero leakage on held-out P1/P2 prompts) OR train `R_F` jointly across **all three primitives** with a prefix-matched flag-invariance KL/CE anchor on P1/P2 (while preserving Stage 12's `W=0` SAFE/OLD leverage gate on P3). |
| **4. Orthonormal & Norm-Balanced Window Geometry** | Parameterize $R_{\ell,E} = \beta_\ell Q_\ell$ with $Q_\ell^\top Q_\ell = I_2, \beta_\ell > 0$ (thin QR / Cayley / Gram-Schmidt with fixed sign convention), guaranteeing **both** $\rho = 0$ and $\|r_{\text{old}}\| = \|r_{\text{safe}}\|$ ($\kappa_2(G) = 1$, $1 - \rho^2 = 1$). Test position-disjoint window slots separately while preserving all `(query_head × window)` combinations for `O/B0/B+` and all 8 bins per window for `A`. |
| **5. Equal Field Supervision & Pair-Consistency Gates** | Extend `_locate_decision_tokens` (`idx_ans`) to **all three primitives** (`P1`, `P2`, `P3`, covering colon-fused BPE tokens) and train with $\frac{1}{2}(\mathrm{CE}_{S1} + \mathrm{CE}_{ANS}) + \lambda\,\mathrm{meanCE}$ plus a valid-prefix grammar anchor. Gate Stage 13 separately on: (i) unconstrained free-generation field legality `>= 99%`, (ii) **P1/P2 pair consistency** (`S1:A↔ANS:A`, `S1:B↔ANS:B`, `S1:HI↔ANS:YES`, `S1:LO↔ANS:NO` — fixing the `eval_v12.py` loophole), (iii) per-field accuracy, and (iv) source-record-grouped P3 `same` vs `opp_window_answer` accuracy (both raw and legality-gated). |
| **6. First Retraining Experiment (2×2 on Oracle Arm O)** | Run a matched-budget `2 × 2` on **Arm O** (frozen oracle queries) crossing `{original 71× weights, equal 1× weights}` × `{original decode+RF L14/22/30 flags, slot-only L14/22 flags}` to cleanly separate flag placement, field supervision weight, and window readout capacity. |
