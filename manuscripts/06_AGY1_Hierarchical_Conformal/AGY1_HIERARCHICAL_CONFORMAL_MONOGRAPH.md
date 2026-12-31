# Mission AGY-1 (Topic D): Non-Uniform Few-Shot Hierarchical Mondrian Conformal Prediction & Unsupervised Novel-Protocol Discovery Bounds

**Workspace**: `AGY1_Hierarchical_Conformal_Discovery`  
**Reference Implementation**: [hierarchical_conformal_gate.py](./hierarchical_conformal_gate.py)  
**Deterministic Verification Suite**: [repro/verify_agy1_conformal.py](./repro/verify_agy1_conformal.py)  
**Machine-Readable Evidence**: [repro/agy1_verification_results.json](./repro/agy1_verification_results.json)  
**Target Integration**: `Qwen3.5-4B-EM v4.0 / v5.0` Open-Spectrum Inference Pipeline  

---

## Abstract & Epistemic Scope

When an open-spectrum electromagnetic (EM) protocol recognition library expands to $C \in [50, 100+]$ protocol classes under heavy-tailed few-shot imbalance ($m_c \in [2, 10]$ independent SDR captures on tail classes) and non-exchangeable front-end/channel drift (SNR degradation, residual CFO, hardware aging), flat class-conditional Mondrian conformal prediction fails catastrophically: every class with $m_c < \lceil 1/\alpha \rceil - 1$ has infinite conformal quantile ($\widehat{q}_{1-\alpha}(c) = +\infty$), forcing $100\%$ false inclusion of genuinely unseen novel protocols.

This monograph establishes a mathematically complete, brutally honest open-spectrum conformal pillar consisting of:
1. **Theorem 1A (Exact Finite-Sample Impossibility & Shrinkage-Randomization Duality)**: Proves both the deterministic cutoff $m_c < \lceil 1/\alpha \rceil - 1$ and the sharp distribution-free randomized lower bound on false inclusion $\ge [1 - (m_c + 1)\alpha]_+$, and proves its exact algebraic duality with the minimum sibling weight fraction $\tilde{W}_{\mathrm{sib}}^{\min}(m_c, \alpha) = [1 - (m_c + 1)\alpha]_+$ required by any hierarchical shrinkage calibrator.
2. **Theorem 1B (Non-Exchangeable Weighted Conformal Bounds, One-Sided Tail Tightening & Exponential-Decay Ceiling)**: Derives self-contained proofs of the Barber et al. (2023) weighted non-exchangeable bound, tightens it to the one-sided positive tail shift $\Delta_{\mathrm{shift}}^{+}(Q_{\mathrm{new}} \| Q_0)$ (proving zero slack under favorable stochastic dominance), connects it to Tibshirani et al. (2019) likelihood-ratio error, and proves two operationally critical ceilings: the **Exponential-Decay Resolvability Ceiling** ($\rho > 1 - \alpha_\ell$ even as $m \to \infty$) and the **Inverse-Frequency Parent Collapse** ($\sum w_i \le K_m m_{\min}$).
3. **Theorem 1C (3-Level Hierarchical Mondrian Conformal Framework & Decoupled Open-Set Certificates)**: Constructs the 3-level hierarchy $\mathcal{F} \to \mathcal{M} \to (\mathcal{Y}, \theta_{\mathrm{phys}})$ with arbitrary-dependence depth-budgeted Bonferroni top-down gating, monotone-padded closed-testing Benjamini–Yekutieli (BY) Simes gating, and PRDS Simes gating. Crucially, it decouples **Hierarchical Coverage** from **Novelty False-Inclusion Control** via an explicit Background-Null Conformal Novelty Gate (Gate A), stating the unavoidable Neyman–Pearson tradeoff when an unseen protocol mimics a known class.
4. **Theorem 2A (Simultaneous Conformal Confidence Region for Unknown Physical Profiles)**: Constructs dimension-free-calibration-size $\ell_\infty$ max-normalized simultaneous confidence hyperrectangles clipped to the physical feasibility domain $\Omega_{\mathrm{phys}}$ without coverage loss, contrasting them with coordinate-wise Bonferroni boxes.
5. **Theorem 2B (Unsupervised Novel-Protocol Discovery & Explicit Minimax Separation Bounds)**: Derives fully explicit, zero-hidden-constant non-asymptotic achievability bounds for threshold-graph discovery (both general sub-Gaussian via Hsu–Kakade–Zhang + 1D projection and isotropic Gaussian via Laurent–Massart + Birgé non-central $\chi^2$, exhibiting a sharp geometric crossover from $d=6$ to $d=128$) alongside two-regime minimax lower bounds (Le Cam / Ingster unlabeled Gaussian-mixture $\chi^2$ + Bretagnolle–Huber KL existence bounds and Oracle-Bayes exact partition recovery bounds), with explicit hardware drift penalty $\epsilon_{\mathrm{drift}}$.

> **Epistemic Discipline**: Throughout this document, **Exact Mathematical Theorems** (proven symbolically and verified in exact rational arithmetic via `fractions.Fraction`) are strictly separated from **Finite Monte Carlo Simulations** (deterministic PCG64 empirical stress tests). Finite simulations confirm consistency and operational tightness; they never substitute for mathematical proofs.

---

## 1. Problem Setup, Taxonomy & Parent-Group Independence

### 1.1 Three-Level Open-Spectrum Protocol Hierarchy

Let $\mathcal{Y} = \{1, \dots, C\}$ denote the library of $C$ known leaf protocol classes (e.g., $C = 100$ in the default open-spectrum RF taxonomy). Each leaf $c \in \mathcal{Y}$ belongs to a deterministic rooted tree $\mathcal{T}$ of depth $D = 3$:
- **Level 1 — Protocol Super-Family ($\mathcal{F}$)**: Coarse physical waveform architecture ($|\mathcal{F}| = 8$: `OFDM_MULTI_CARRIER`, `SINGLE_CARRIER_PSK_QAM`, `CONTINUOUS_PHASE_FSK_GFSK`, `CHIRP_SPREAD_SPECTRUM`, `DIRECT_SEQUENCE_SPREAD_SPECTRUM`, `PULSE_POSITION_OOK_ASK`, `RADAR_FMCW_PULSE`, `ANALOG_FM_AM_SSB`).
- **Level 2 — Modulation Family ($\mathcal{M}$)**: Physical modulation and framing sub-family ($|\mathcal{M}| = 24$), with unique parent map $\pi_1 : \mathcal{M} \to \mathcal{F}$.
- **Level 3 — Leaf Protocol ($\mathcal{Y}$) & Physical-Attribute Coordinates ($\theta_{\mathrm{phys}} \in \Omega_{\mathrm{phys}} \subset \mathbb{R}^d$)**: Specific protocol standard $c \in \mathcal{Y}$ with unique parent map $\pi_2 : \mathcal{Y} \to \mathcal{M}$ and composite $\pi_{12} := \pi_1 \circ \pi_2 : \mathcal{Y} \to \mathcal{F}$, paired with a $d = 6$ dimensional continuous physical profile vector:
  $$\theta_{\mathrm{phys}} = \big(\log_{10}\mathrm{BW}_{\mathrm{occ}},\; \log_{10} R_{\mathrm{sym}},\; \widetilde{\log_2 M},\; \mathrm{SFM},\; \mathrm{DC}_{\mathrm{burst}},\; \mathrm{SNR}_{\mathrm{dB}}\big)^\top \in \Omega_{\mathrm{phys}},$$
  where $\Omega_{\mathrm{phys}} = [1.0, 9.5] \times [0.0, 9.0] \times [0.0, 12.0] \times [0.0, 1.0] \times [10^{-4}, 1.0] \times [-30.0, 60.0]$.

### 1.2 Calibration Data & Anti-Leakage Discipline

Let $\mathcal{D}_{\mathrm{cal}} = \{(X_i, Y_i, \Theta_i)\}_{i=1}^{n}$ be the calibration set of SDR captures, with leaf counts $m_c = |\{i \in [n] : Y_i = c\}|$, modulation-family counts $m_{\mathcal{M}}(m) = \sum_{c \in \pi_2^{-1}(m)} m_c$, and super-family counts $m_{\mathcal{F}}(f) = \sum_{c \in \pi_{12}^{-1}(f)} m_c$.

**Assumption A0 (Parent-Group Independence / Split Discipline)**: All scoring models $s_f^{(1)}, s_m^{(2)}, s_c^{(3)}$, knownness score $T_{\mathrm{known}}$, physical estimator $\widehat{\theta}$, and coordinate scales $\widehat{\sigma}_k$ are frozen on a training/pre-calibration split strictly disjoint from $\mathcal{D}_{\mathrm{cal}}$. Every calibration item $i \in [n]$ corresponds to a distinct independent parent capture group (recording session / emitter pass / device unit); slicing a single recording into overlapping IQ pages and treating slices as distinct $m_c$ captures violates exchangeability and is programmatically rejected by `require_unique_parent_groups=True`.

---

## 2. Theorem 1A: Exact Impossibility & Shrinkage-Randomization Duality

For any node $v$ with $m_v \ge 0$ calibration nonconformity scores $S_{v,1}, \dots, S_{v,m_v} \in \mathbb{R}$ (larger = more nonconforming) and test score $S_v(x)$, the deterministic split-conformal p-value is:
$$p_v(x) := \frac{1 + \sum_{j=1}^{m_v} \mathbb{I}\{S_{v,j} \ge S_v(x)\}}{m_v + 1}, \qquad \widehat{C}_{\mathrm{flat}}(x) := \{c \in \mathcal{Y} : p_c(x) > \alpha\}.$$

### Theorem 1A (Exact Finite-Sample Impossibility & Duality)

Let $\alpha \in (0, 1)$ and $m_c \in \mathbb{Z}_{\ge 0}$. Define the exact resolvability threshold
$$m_{\min}(\alpha) := \left\lceil \frac{1}{\alpha} \right\rceil - 1.$$

1. **(Exact Deterministic Impossibility)** For every $m_c \in \mathbb{Z}_{\ge 0}$ and $\alpha \in (0, 1)$:
   $$\inf_{x \in \mathcal{X}} p_c(x) = \frac{1}{m_c + 1} > \alpha \iff m_c < m_{\min}(\alpha) \iff \lceil (m_c + 1)(1 - \alpha) \rceil = m_c + 1 \iff \widehat{q}_{1-\alpha}(c) = +\infty.$$
   Consequently, letting $\mathcal{Y}_{\mathrm{unres}}(\alpha) := \{c \in \mathcal{Y} : m_c < m_{\min}(\alpha)\}$, for **every** input $x \in \mathcal{X}$ (including arbitrary unseen novel emitters $X \sim Q_{\mathrm{novel}}$ and pure thermal noise):
   $$\mathcal{Y}_{\mathrm{unres}}(\alpha) \subseteq \widehat{C}_{\mathrm{flat}}(x) \quad \text{identically}.$$
   Whenever $|\mathcal{Y}_{\mathrm{unres}}(\alpha)| \ge 1$, flat class-conditional Mondrian suffers $|\widehat{C}_{\mathrm{flat}}(x)| \ge |\mathcal{Y}_{\mathrm{unres}}(\alpha)|$ everywhere and **catastrophic open-set collapse**:
   $$\mathbb{P}_{Q_{\mathrm{novel}}}\big(\widehat{C}_{\mathrm{flat}}(X) \neq \emptyset\big) = 1 \qquad (\text{False Inclusion Rate} = 100\%).$$

2. **(Exact Rational Coverage Identity)** Under continuous (tie-free) exchangeable scores $(S_{c,1}, \dots, S_{c,m_c}, S_c(X_{n+1}))$, the exact finite-sample deterministic coverage probability is
   $$\mathbb{P}_{P_c}\big(c \in \widehat{C}_{\mathrm{flat}}(X_{n+1})\big) = 1 - \frac{\lfloor (m_c + 1)\alpha \rfloor}{m_c + 1} = \frac{\lceil (m_c + 1)(1 - \alpha) \rceil}{m_c + 1} \in \left[1 - \alpha,\; 1 - \alpha + \frac{1}{m_c + 1}\right).$$
   For $m_c < m_{\min}(\alpha)$, $\lfloor (m_c+1)\alpha \rfloor = 0$, giving vacuous coverage $1$ and zero exclusion power.

3. **(Distribution-Free Randomized Impossibility Lower Bound)** Allow arbitrary randomized class-inclusion tests $\phi(S_{c,1}, \dots, S_{c,m_c}; S_c(x)) \in [0, 1]$ (rejection probability) that guarantee exact distribution-free finite-sample class-conditional coverage $\mathbb{E}_{F^{m_c+1}}[\phi] \le \alpha$ for **every** continuous score distribution $F$. Then, even when a novel emitter's score strictly dominates all calibration scores ($S_c(x) > \max_{1 \le j \le m_c} S_{c,j}$), its maximum attainable rejection probability is bounded above by $(m_c + 1)\alpha$, so its **minimum attainable false-inclusion probability** satisfies:
   $$\mathbb{P}_{Q_{\mathrm{novel}}}(\text{class } c \text{ falsely included}) \ge \big[1 - (m_c + 1)\alpha\big]_+ \quad (> 0 \text{ whenever } m_c < m_{\min}(\alpha)).$$
   For $m_c = 5$ and $\alpha = 0.05$, even an oracle-scoring randomized test cannot reject an infinitely separated novel protocol with probability exceeding $6 \times 0.05 = 0.30$ (minimum false inclusion $= 70\%$).

4. **(Exact Shrinkage-Randomization Duality)** Suppose one attempts to restore deterministic level-$\alpha$ resolvability for leaf $c$ by pooling its $m_c$ scores (each of weight $1$, with test weight $w_{\mathrm{test}} = 1$) with sibling calibration scores of total weight $W_{\mathrm{sib}} \ge 0$ (each individual sibling weight $\le 1$). The minimum total normalized weight fraction $\tilde{W}_{\mathrm{sib}} = W_{\mathrm{sib}} / (m_c + 1 + W_{\mathrm{sib}})$ that must be ceded to siblings so that $\tilde{w}_{\mathrm{test}} \le \alpha$ is **identically equal** to the randomized false-inclusion lower bound:
   $$\tilde{W}_{\mathrm{sib}}^{\min}(m_c, \alpha) = \big[1 - (m_c + 1)\alpha\big]_+.$$

#### Proof of Theorem 1A
- **Part 1**: Since $m_c + 1 \in \mathbb{Z}_{>0}$, for any real $r = 1/\alpha > 1$, the integer inequality $m_c + 1 < r$ holds if and only if $m_c + 1 \le \lceil r \rceil - 1$ (if $r \in \mathbb{Z}$, $\lceil r \rceil = r$; if $r \notin \mathbb{Z}$, $\lceil r \rceil = \lfloor r \rfloor + 1$ so $\lceil r \rceil - 1 = \lfloor r \rfloor$). Subtracting $1$ yields $m_c < \lceil 1/\alpha \rceil - 1 \iff \frac{1}{m_c + 1} > \alpha$. Likewise, $(m_c + 1)(1 - \alpha) > m_c \iff (m_c+1)\alpha < 1 \iff \frac{1}{m_c+1} > \alpha$, so $\lceil (m_c+1)(1-\alpha) \rceil = m_c + 1$, making the empirical quantile over $\{S_{c,1},\dots,S_{c,m_c}, +\infty\}$ equal to $+\infty$. Because $p_c(x) \ge \frac{1}{m_c+1} > \alpha$ for all $x$, every $c \in \mathcal{Y}_{\mathrm{unres}}(\alpha)$ is included in $\widehat{C}_{\mathrm{flat}}(x)$ identically.
- **Part 2**: Under continuous exchangeable scores, the rank $R \in \{1, \dots, m_c+1\}$ of $S_c(X_{n+1})$ among the $m_c+1$ scores is uniform on $\{1, \dots, m_c+1\}$. Event $\{p_c(X_{n+1}) \le \alpha\}$ equals $\{m_c + 2 - R \le (m_c+1)\alpha\}$, which holds for exactly $\lfloor (m_c+1)\alpha \rfloor$ ranks. The identity $N - \lfloor N\alpha \rfloor = \lceil N(1-\alpha) \rceil$ holds for all $N \in \mathbb{Z}, \alpha \in \mathbb{R}$.
- **Part 3**: Over the nonparametric family of all continuous distributions $F$ on $\mathbb{R}$, the order statistics $S_{(\cdot)} = (S_{(1)} < \dots < S_{(m_c+1)})$ form a complete sufficient statistic (Lehmann–Scheffé). By completeness, $\mathbb{E}_{F^{m_c+1}}[\phi] \le \alpha$ for all continuous $F$ implies that for Lebesgue-a.e. $s_{(1)} < \dots < s_{(m_c+1)}$, the conditional expectation over the uniform permutation group satisfies
  $$\frac{1}{m_c + 1}\sum_{k=1}^{m_c+1} \bar{\phi}_k(s_{(\cdot)}) \le \alpha,$$
  where $\bar{\phi}_k(s_{(\cdot)}) \in [0, 1]$ is the symmetrized rejection probability when the test score occupies rank $k$. Since every $\bar{\phi}_k \ge 0$, the extremal rank $k = m_c + 1$ (test score strictly above all $m_c$ calibration scores) obeys $\bar{\phi}_{m_c+1}(s_{(\cdot)}) \le \sum_{k=1}^{m_c+1} \bar{\phi}_k(s_{(\cdot)}) \le (m_c + 1)\alpha$. Hence the false-inclusion probability is at least $1 - \min(1, (m_c+1)\alpha) = [1 - (m_c+1)\alpha]_+$.
- **Part 4**: Resolvability requires $\frac{1}{m_c + 1 + W_{\mathrm{sib}}} \le \alpha \iff W_{\mathrm{sib}} \ge \frac{1}{\alpha} - (m_c + 1)$. Taking the non-negative minimum $W_{\mathrm{sib}}^{\min} = [\frac{1}{\alpha} - (m_c+1)]_+$, when $m_c + 1 < 1/\alpha$ we obtain $\tilde{W}_{\mathrm{sib}}^{\min} = \frac{1/\alpha - (m_c+1)}{1/\alpha} = 1 - (m_c+1)\alpha$. $\blacksquare$

#### Exact Rational Diagnostics Table at $\alpha = 0.05 = 1/20$ ($m_{\min} = 19$, verified in Suite A via `fractions.Fraction`)

| $m_c$ | Min Possible $p_c$ | Resolvable at $\alpha = 0.05$? | Exact Det. Coverage | Max Randomized Rejection Prob. | Min Randomized False-Inclusion = $\tilde{W}_{\mathrm{sib}}^{\min}$ |
|---:|:---:|:---:|:---:|:---:|:---:|
| 2 | $1/3$ | No | $1$ | $3/20$ ($15\%$) | $17/20$ ($85\%$) |
| 3 | $1/4$ | No | $1$ | $1/5$ ($20\%$) | $4/5$ ($80\%$) |
| 4 | $1/5$ | No | $1$ | $1/4$ ($25\%$) | $3/4$ ($75\%$) |
| 5 | $1/6$ | No | $1$ | $3/10$ ($30\%$) | $7/10$ ($70\%$) |
| 6 | $1/7$ | No | $1$ | $7/20$ ($35\%$) | $13/20$ ($65\%$) |
| 7 | $1/8$ | No | $1$ | $2/5$ ($40\%$) | $3/5$ ($60\%$) |
| 8 | $1/9$ | No | $1$ | $9/20$ ($45\%$) | $11/20$ ($55\%$) |
| 9 | $1/10$ | No | $1$ | $1/2$ ($50\%$) | $1/2$ ($50\%$) |
| 10 | $1/11$ | No | $1$ | $11/20$ ($55\%$) | $9/20$ ($45\%$) |

---

## 3. Theorem 1B: Non-Exchangeable Weighted Conformal Bounds & Operational Ceilings

Let $Z = (Z_1, \dots, Z_m, Z_{m+1})$ be a sequence of random observations with frozen scalar scoring map $T : \mathcal{X} \to \mathbb{R}$, positive deterministic weights $w_1, \dots, w_m, w_{m+1} > 0$, and normalized weights $\tilde{w}_k = w_k / \sum_{j=1}^{m+1} w_j$. Let $Z^{(k)}$ denote $Z$ with $Z_k$ and $Z_{m+1}$ swapped, and define the weighted extreme-score event
$$E(Z) := \left\{\sum_{j=1}^{m+1} \tilde{w}_j \mathbb{I}\{T(Z_j) \ge T(Z_{m+1})\} \le \alpha\right\} \iff \big\{T(Z_{m+1}) > \widehat{q}_{1-\alpha}(Z_{1:m}; w)\big\}.$$

### Theorem 1B (Non-Exchangeable Weighted Bound, One-Sided Tightening & Ceilings)

1. **(Barber Monotone-Weight Non-Exchangeable Bound)** Suppose the weights satisfy the **Barber monotonicity condition** $0 < w_k \le w_{m+1}$ for all $k \in \{1, \dots, m\}$. Then for **any** joint distribution of $Z = (Z_1, \dots, Z_{m+1})$:
   $$\mathbb{P}\big(E(Z)\big) \le \alpha + \sum_{k=1}^{m} \tilde{w}_k \, d_{\mathrm{TV}}\!\left(T(Z),\; T(Z^{(k)})\right).$$
   If $Z_1, \dots, Z_{m+1}$ are mutually independent with $T(Z_k) \sim F_k$, then $d_{\mathrm{TV}}(T(Z), T(Z^{(k)})) = d_{\mathrm{TV}}(F_k \otimes F_{m+1}, F_{m+1} \otimes F_k) \le 2 d_{\mathrm{TV}}(F_k, F_{m+1}) - d_{\mathrm{TV}}(F_k, F_{m+1})^2$.

2. **(Tight One-Sided Tail Shift & Likelihood-Ratio Slack under Homogenous Calibration)** Suppose $Z_1, \dots, Z_m \stackrel{\text{i.i.d.}}{\sim} Q_0$ and $Z_{m+1} \sim Q_{\mathrm{new}}$ independently of $Z_{1:m}$, with Barber-monotone weights $0 < w_k \le w_{m+1}$. Define the **one-sided positive tail shift**
   $$\Delta_{\mathrm{shift}}^{+}(Q_{\mathrm{new}} \| Q_0; T) := \sup_{t \in \mathbb{R}} \Big[\mathbb{P}_{Q_{\mathrm{new}}}(T(X) > t) - \mathbb{P}_{Q_0}(T(X) > t)\Big]_+ \le d_{\mathrm{TV}}(T(Q_{\mathrm{new}}), T(Q_0)).$$
   Then:
   $$\mathbb{P}\big(E(Z)\big) \le \alpha + \Delta_{\mathrm{shift}}^{+}(Q_{\mathrm{new}} \| Q_0; T) \le \alpha + \frac{1}{2}\mathbb{E}_{Q_0}\!\left|\frac{dQ_{\mathrm{new}}}{dQ_0}(X) - 1\right|.$$
   In particular, **Stochastic Dominance Tightening**: if $T(Q_{\mathrm{new}})$ is first-order stochastically dominated by $T(Q_0)$ ($\forall t, \mathbb{P}_{Q_{\mathrm{new}}}(T > t) \le \mathbb{P}_{Q_0}(T > t)$), then $\Delta_{\mathrm{shift}}^{+} = 0$ and $\mathbb{P}(E(Z)) \le \alpha$ **even when $d_{\mathrm{TV}}(Q_{\mathrm{new}}, Q_0) = 1$**. Moreover, if approximate importance weights $\widehat{L}(x) > 0$ are used in Tibshirani et al. (2019) weighted conformal calibration (inducing density $\widehat{Q}(dx) \propto \widehat{L}(x) Q_0(dx)$), then
   $$\mathbb{P}_{Q_{\mathrm{new}}}\big(T(Z_{m+1}) > \widehat{q}_{1-\alpha}^{\widehat{L}}\big) \le \alpha + d_{\mathrm{TV}}(Q_{\mathrm{new}}, \widehat{Q}) = \alpha + \frac{1}{2}\mathbb{E}_{Q_0}\!\left|\frac{dQ_{\mathrm{new}}}{dQ_0}(X) - \frac{\widehat{L}(X)}{\mathbb{E}_{Q_0}[\widehat{L}(X)]}\right|.$$

3. **(Corollary 1.3 — Exponential-Decay Resolvability Ceiling)** Under geometric time-decay weights $w_j = \rho^{m + 1 - j}$ ($j = 1, \dots, m$, $w_{m+1} = 1$, $\rho \in (0, 1)$), the minimum attainable p-value obeys the sample-size-independent strict lower bound
   $$p_{\min}(\rho, m) = \frac{1}{1 + \sum_{j=1}^m \rho^j} = \frac{1 - \rho}{1 - \rho^{m+1}} > 1 - \rho \qquad \forall m \in \mathbb{Z}_{\ge 0}.$$
   Therefore, **any choice $\rho \le 1 - \alpha$ renders the node permanently unresolvable even as $m \to \infty$**. Resolvability on finite $m \ge m_{\min}(\alpha)$ requires $\rho \ge \rho_{\min}(m, \alpha) > 1 - \alpha$, where $\rho_{\min}$ solves $\frac{\rho(1 - \rho^m)}{1 - \rho} = \frac{1}{\alpha} - 1$.

4. **(Corollary 1.4 — Inverse-Frequency Parent Collapse under Monotone Weights)** Suppose a parent node $m \in \mathcal{M}$ aggregates $K_m$ leaf classes with counts $\{m_c\}_{c \in \pi_2^{-1}(m)}$, minimum count $m_{\min}$, and assigns inverse-frequency weights $w_i \propto 1/m_{Y_i}$ scaled so $\max_i w_i \le w_{\mathrm{test}} = 1$. Then $\sum_{i \in \mathcal{I}_m} w_i = K_m m_{\min}$. Whenever $K_m m_{\min} < \lceil 1/\alpha_2 \rceil - 1$ (e.g., $K_m = 4, m_{\min} = 2 \implies 8 < 66$ at $\alpha_2 = 0.015$), inverse-frequency reweighting collapses parent resolvability completely.

#### Proof of Theorem 1B
- **Part 1**: Fix any realization $t = (t_1, \dots, t_{m+1}) \in \mathbb{R}^{m+1}$ and set $\mathcal{B}(t) := \{i \in [m+1] : \sum_{j=1}^{m+1} \tilde{w}_j \mathbb{I}\{t_j \ge t_i\} \le \alpha\}$. If $\mathcal{B}(t) \neq \emptyset$, let $i^* \in \arg\min_{i \in \mathcal{B}(t)} t_i$. Then $t_i \ge t_{i^*}$ for all $i \in \mathcal{B}(t)$, hence $\sum_{i \in \mathcal{B}(t)} \tilde{w}_i \le \sum_{j=1}^{m+1} \tilde{w}_j \mathbb{I}\{t_j \ge t_{i^*}\} \le \alpha$ (**Weighted Strange-Point Mass Lemma**). Next, for any $k \in [m]$, swapping $Z_k$ and $Z_{m+1}$ yields
  $$\sum_{j=1}^{m+1} \tilde{w}_j \mathbb{I}\{T(Z^{(k)}_j) \ge T(Z^{(k)}_{m+1})\} - \sum_{j=1}^{m+1} \tilde{w}_j \mathbb{I}\{T(Z_j) \ge T(Z_k)\} = (\tilde{w}_{m+1} - \tilde{w}_k)\big(1 - \mathbb{I}\{T(Z_{m+1}) \ge T(Z_k)\}\big) \ge 0,$$
  because $\tilde{w}_{m+1} \ge \tilde{w}_k$ by Barber monotonicity. Thus $E(Z^{(k)}) \implies k \in \mathcal{B}(T(Z))$. Summing over $k$ with weights $\tilde{w}_k$ gives $\sum_{k=1}^{m+1} \tilde{w}_k \mathbb{I}\{E(Z^{(k)})\} \le \alpha$ pointwise. Taking expectations and applying $\mathbb{P}(E(Z)) - \mathbb{P}(E(Z^{(k)})) \le d_{\mathrm{TV}}(T(Z), T(Z^{(k)}))$ (with $Z^{(m+1)} = Z$) yields Part 1. For independent $T_k \sim F_k$, maximal coupling of $(F_k, F_{m+1})$ and $(F_{m+1}, F_k)$ independently gives mismatch probability $1 - (1 - \delta)^2 = 2\delta - \delta^2$.
- **Part 2**: Because $\widehat{q}_{1-\alpha}(Z_{1:m}; w)$ depends only on $Z_{1:m}$, conditioning on $Z_{1:m}$ and comparing $Z_{m+1} \sim Q_{\mathrm{new}}$ against an independent reference draw $Z' \sim Q_0$ gives
  $$\mathbb{P}(T(Z_{m+1}) > \widehat{q} \mid Z_{1:m}) - \mathbb{P}(T(Z') > \widehat{q} \mid Z_{1:m}) \le \Delta_{\mathrm{shift}}^{+}(Q_{\mathrm{new}} \| Q_0; T).$$
  Taking expectation over $Z_{1:m}$ and noting that $(Z_1, \dots, Z_m, Z')$ is exchangeable (so $\mathbb{P}(T(Z') > \widehat{q}) \le \alpha$ by Part 1 with $d_{\mathrm{TV}} = 0$) yields the tight one-sided bound. For approximate importance weights $\widehat{L}$, exact Tibshirani weighted conformal prediction achieves $\mathbb{P}_{\widehat{Q}}(T(Z') > \widehat{q}_{1-\alpha}^{\widehat{L}}) \le \alpha$ under $Z' \sim \widehat{Q}$, and changing the test measure from $\widehat{Q}$ to $Q_{\mathrm{new}}$ adds at most $d_{\mathrm{TV}}(Q_{\mathrm{new}}, \widehat{Q}) = \frac{1}{2}\mathbb{E}_{Q_0}|dQ_{\mathrm{new}}/dQ_0 - \widehat{L}/\mathbb{E}_{Q_0}[\widehat{L}]|$.
- **Parts 3 & 4**: Immediate from $\sum_{j=1}^m \rho^j = \frac{\rho(1-\rho^m)}{1-\rho} < \frac{\rho}{1-\rho}$ and $\sum_{c} m_c \cdot (m_{\min}/m_c) = K_m m_{\min}$. $\blacksquare$

---

## 4. Theorem 1C: 3-Level Hierarchical Mondrian Conformal Framework

### 4.1 Architecture & Tree-Adaptive Frontier Prediction Set

Assign tree depth error budgets $\alpha_1, \alpha_2, \alpha_3 > 0$ with $\alpha_{\mathrm{tree}} := \alpha_1 + \alpha_2 + \alpha_3 < 1$ (default: $\alpha_1 = 0.01, \alpha_2 = 0.015, \alpha_3 = 0.025 \implies \alpha_{\mathrm{tree}} = 0.05$), novelty FPR budget $\alpha_{\mathrm{nov}} = 0.05$, and physical-profile budget $\alpha_{\mathrm{phys}} = 0.05$. Note crucially that **$\alpha_{\mathrm{tree}}$ splits only across the fixed tree depth $D = 3$, independent of the number of classes $C \in [50, 1000+]$**.

1. **Gate A (Background-Null Conformal Novelty Gate)**: Calibrated on independent unregistered/held-out background captures $\mathcal{D}_{\mathrm{bg}} = \{Z_1, \dots, Z_{m_0}\} \sim Q_0$ using knownness statistic $T_{\mathrm{known}}(x)$ (larger = more consistent with known library). Accept into the known-library tree iff $p_{\mathrm{bg}}(x) \le \alpha_{\mathrm{nov}}$; otherwise immediately emit `UNKNOWN_NOVEL_EMITTER` together with the certified physical-profile box $\widehat{B}_{\mathrm{phys}}(x)$.
2. **Gate B (3-Level Hierarchical Tree Gating)**: Compute node-conditional weighted p-values $p_f^{(1)}(x), p_m^{(2)}(x), p_c^{(3)}(x)$ and resolvability masks $\mathcal{F}_{\mathrm{res}}, \mathcal{M}_{\mathrm{res}}, \mathcal{Y}_{\mathrm{res}}$.
   - **Mode 1 (`bonferroni_topdown`, default — valid under arbitrary dependence)**:
     - $\widehat{C}^{(1)}(x) = \{f \in \mathcal{F}_{\mathrm{res}} : p_f^{(1)}(x) > \alpha_1\} \cup \mathcal{F}_{\mathrm{unres}}$.
     - $\widehat{C}_{\mathrm{cert}}^{(2)}(x) = \{m \in \mathcal{M}_{\mathrm{res}} : \pi_1(m) \in \widehat{C}^{(1)}(x) \land p_m^{(2)}(x) > \alpha_2\}$.
     - $\widehat{C}_{\mathrm{cert}}^{(3)}(x) = \{c \in \mathcal{Y}_{\mathrm{res}} : \pi_2(c) \in \widehat{C}_{\mathrm{cert}}^{(2)}(x) \land p_c^{(3)}(x) > \alpha_3\}$.
   - **Mode 2 (`by_simes_path` — arbitrary dependence) & Mode 3 (`prds_simes_path` — PRDS assumption)**:
     Let $S_{\mathrm{BY}}(p_1, p_2, p_3) := H_3 \cdot \min_{k \in \{1,2,3\}} \frac{3}{k} p_{(k)}$ with $H_3 = 1 + \frac{1}{2} + \frac{1}{3} = \frac{11}{6}$ (for PRDS-Simes, omit $H_3$). To preserve **closed-testing monotonicity without multi-depth budget inflation**, pad unobserved child p-values with $1.0$:
     - Level 1 accepts $f$ iff $S_{\mathrm{BY}}(p_f^{(1)}, 1, 1) > \alpha_{\mathrm{tree}}$;
     - Level 2 accepts $m$ iff $\pi_1(m) \in \widehat{C}^{(1)}$ and $S_{\mathrm{BY}}(p_{\pi_1(m)}^{(1)}, p_m^{(2)}, 1) > \alpha_{\mathrm{tree}}$;
     - Level 3 accepts $c$ iff $\pi_2(c) \in \widehat{C}_{\mathrm{cert}}^{(2)}$ and $S_{\mathrm{BY}}(p_{\pi_{12}(c)}^{(1)}, p_{\pi_2(c)}^{(2)}, p_c^{(3)}) > \alpha_{\mathrm{tree}}$.
3. **Graceful Leaf Abstention & Frontier Prediction Set $\widehat{\mathcal{A}}(x)$**:
   Tail leaves $c \in \mathcal{Y}_{\mathrm{unres}}(\alpha_3)$ are **never** falsely leaf-certified. Instead, when $\pi_2(c) \in \widehat{C}_{\mathrm{cert}}^{(2)}(x)$, leaf $c$ is recorded in `abstained_tail_leaves`, and its certified parent modulation family $\pi_2(c)$ enters the **Tree-Adaptive Frontier Set**:
   $$\widehat{\mathcal{A}}(x) := \widehat{C}_{\mathrm{cert}}^{(3)}(x) \;\cup\; \big\{m \in \widehat{C}_{\mathrm{cert}}^{(2)}(x) : \pi_2^{-1}(m) \cap \mathcal{Y}_{\mathrm{unres}} \neq \emptyset\big\} \;\cup\; \big\{f \in \widehat{C}_{\mathrm{cert}}^{(1)}(x) : \pi_1^{-1}(f) \cap \mathcal{M}_{\mathrm{unres}} \neq \emptyset\big\}.$$
   A true leaf $c^*$ is **hierarchically covered** ($c^* \preceq \widehat{\mathcal{A}}(x)$) iff $c^*$ or one of its ancestors lies in $\widehat{\mathcal{A}}(x)$.

### Theorem 1C (Decoupled Open-Set & Hierarchical Coverage Guarantees)

Assume Assumption A0 and Barber-monotone weights $0 < w_i \le w_{\mathrm{test}} = 1$.

1. **(Certificate 1 — Hierarchical Frontier Coverage, Gate B Standalone)** Let $(X_{n+1}, Y_{n+1} = c^*)$ have true ancestor path $(f^*, m^*, c^*)$. Define the total non-exchangeable plus within-parent heterogeneity slack at each level:
   $$\Delta_3(c^*) = \Delta_{\mathrm{shift}}^{(3)}(c^*), \qquad \Delta_2(c^*) = \Delta_{\mathrm{shift}}^{(2)}(m^*) + \Delta_{\mathrm{within}}^{(2)}(c^* \to m^*), \qquad \Delta_1(c^*) = \Delta_{\mathrm{shift}}^{(1)}(f^*) + \Delta_{\mathrm{within}}^{(1)}(c^* \to f^*),$$
   where $\Delta_{\mathrm{within}}^{(\ell)}(c^* \to v) := \sup_t [\mathbb{P}_{P_{c^*}}(s_v^{(\ell)} > t) - \mathbb{P}_{P_{v,\mathrm{pool}}}(s_v^{(\ell)} > t)]_+$ vanishes identically ($\Delta_{\mathrm{within}}^{(\ell)} \equiv 0$) when averaged over the natural calibration mixture $P_{v,\mathrm{pool}}$ or whenever $s_v^{(\ell)}$ is leaf-invariant within $v$. Then under `bonferroni_topdown` (**no dependence assumptions across tree levels**):
   - If $c^* \in \mathcal{Y}_{\mathrm{res}}, m^* \in \mathcal{M}_{\mathrm{res}}, f^* \in \mathcal{F}_{\mathrm{res}}$ (head class):
     $$\mathbb{P}\big(c^* \in \widehat{C}_{\mathrm{cert}}^{(3)}(X_{n+1})\big) \ge 1 - (\alpha_1 + \alpha_2 + \alpha_3) - \big(\Delta_1(c^*) + \Delta_2(c^*) + \Delta_3(c^*)\big).$$
   - If $c^* \in \mathcal{Y}_{\mathrm{unres}}$ (tail few-shot class, $m_{c^*} \in [2, 10]$) while $m^* \in \mathcal{M}_{\mathrm{res}}, f^* \in \mathcal{F}_{\mathrm{res}}$: leaf level gracefully abstains, and $\widehat{\mathcal{A}}(X_{n+1})$ is non-empty and covers $c^*$ at Level 2 with strictly tighter bound
     $$\mathbb{P}\big(c^* \preceq \widehat{\mathcal{A}}(X_{n+1})\big) \ge 1 - (\alpha_1 + \alpha_2) - \big(\Delta_1(c^*) + \Delta_2(c^*)\big),$$
     accompanied by the certified physical-profile box $\widehat{B}_{\mathrm{phys}}(X_{n+1})$ (Theorem 2A).
   - Under `by_simes_path` (monotone-padded), the nested rejection events collapse identically into the single depth-3 event $\{S_{\mathrm{BY}}(p_{f^*}, p_{m^*}, p_{c^*}) \le \alpha_{\mathrm{tree}}\}$, yielding exact finite-sample miscoverage $\le \alpha_{\mathrm{tree}}$ under **arbitrary dependence** when $\Delta_1 = \Delta_2 = \Delta_3 = 0$ (and under `prds_simes_path` when $(p_{f^*}, p_{m^*}, p_{c^*})$ satisfies PRDS; without PRDS, unadjusted Simes can inflate miscoverage up to $H_3 \alpha_{\mathrm{tree}} = \frac{11}{6}\alpha_{\mathrm{tree}}$).

2. **(Certificate 2 — Strict Novel-Protocol False-Inclusion Control, Gate A)** For any unseen novel protocol $X_{\mathrm{new}} \sim Q_{\mathrm{new}}$ tested against background-null calibration $\mathcal{D}_{\mathrm{bg}} \sim Q_0$:
   $$\mathbb{P}_{Q_{\mathrm{new}}}\big(\text{accepted as known}\big) \le \mathbb{P}_{Q_{\mathrm{new}}}\big(p_{\mathrm{bg}}(X_{\mathrm{new}}) \le \alpha_{\mathrm{nov}}\big) \le \alpha_{\mathrm{nov}} + \Delta_{\mathrm{shift}}^{+}(Q_{\mathrm{new}} \| Q_0; T_{\mathrm{known}}).$$
   In particular, under $Q_{\mathrm{new}} = Q_0$ (or any $Q_{\mathrm{new}}$ stochastically dominated by $Q_0$ in knownness score), the false-inclusion rate is **strictly $\le \alpha_{\mathrm{nov}}$ regardless of how many tail classes have $m_c = 2$**.

3. **(Certificate 3 — Joint Open-Set Tradeoff & Brutal Honesty on Mimicry)** When Gate A and Gate B run in series (`accept iff Gate A passes AND frontier non-empty`):
   - Novel false-inclusion rate remains bounded by $\alpha_{\mathrm{nov}} + \Delta_{\mathrm{shift}}^{+}(Q_{\mathrm{new}} \| Q_0; T_{\mathrm{known}})$;
   - Known-class frontier coverage obeys
     $$\mathbb{P}_{P_{c^*}}\big(c^* \preceq \widehat{\mathcal{A}}(X) \land \text{Gate A passes}\big) \ge 1 - \alpha_{\mathrm{tree}} - \Delta_{\mathrm{tree}}(c^*) - \beta_{\mathrm{known}}(c^*),$$
     where $\beta_{\mathrm{known}}(c^*) := \mathbb{P}_{P_{c^*}}(p_{\mathrm{bg}}(X) > \alpha_{\mathrm{nov}})$ is Gate A's known-class miss rate.
   - **Fundamental Neyman–Pearson Limit**: No distribution-free conformal procedure can simultaneously guarantee $\mathbb{P}_{P_c}(\text{accept}) \ge 1 - \alpha$ and $\mathbb{P}_{Q_{\mathrm{novel}}}(\text{accept}) \le \alpha$ if $Q_{\mathrm{novel}}$ physically mimics $P_c$ ($d_{\mathrm{TV}}(T(Q_{\mathrm{novel}}), T(P_c)) \approx 0$). In that adversarial mimic regime, $\Delta_{\mathrm{shift}}^{+}(Q_{\mathrm{mimic}} \| Q_0) \to 1$, honestly quantifying the inevitable increase in FPR (explicitly verified in Suite B).

#### Proof of Theorem 1C
- **Certificate 1 (Bonferroni Top-Down)**: On the unique true path $(f^*, m^*, c^*)$, miscoverage occurs iff at least one resolvable ancestor or leaf rejects its true label: $\{p_{f^*}^{(1)} \le \alpha_1\} \cup \{p_{m^*}^{(2)} \le \alpha_2\} \cup \{p_{c^*}^{(3)} \le \alpha_3\}$. Applying the union bound (valid for any joint dependence) and bounding each term by Theorem 1B (adding the one-sided mixture discrepancy $\Delta_{\mathrm{within}}^{(\ell)}$ when conditioning on a specific leaf $c^*$ instead of the parent mixture) directly gives the stated bounds. When $c^* \in \mathcal{Y}_{\mathrm{unres}}$, leaf rejection is never performed, removing the third event entirely.
- **Certificate 1 (Monotone-Padded BY-Simes)**: Because $S_{\mathrm{BY}}(p_1, p_2, p_3)$ is coordinate-wise non-decreasing, $S_{\mathrm{BY}}(p_{f^*}, 1, 1) \ge S_{\mathrm{BY}}(p_{f^*}, p_{m^*}, 1) \ge S_{\mathrm{BY}}(p_{f^*}, p_{m^*}, p_{c^*})$. Therefore Level 1 rejection implies Level 2 rejection implies Level 3 rejection, so the cascaded rejection event equals $\{S_{\mathrm{BY}}(p_{f^*}, p_{m^*}, p_{c^*}) \le \alpha_{\mathrm{tree}}\}$ identically. By Hommel (1983) / Benjamini–Yekutieli (2001), for any super-uniform p-values $(p_1, p_2, p_3)$ with arbitrary joint dependence, $\mathbb{P}(\min_k \frac{3}{k} p_{(k)} \le \alpha_{\mathrm{tree}} / H_3) \le \alpha_{\mathrm{tree}}$.
- **Certificates 2 & 3**: Immediate from Gate A monotonicity ($\{\text{Gate A} \land \text{Gate B}\} \subseteq \{\text{Gate A}\}$), Theorem 1B Part 2, and the union bound $\mathbb{P}(A \cap B) \ge 1 - \mathbb{P}(A^c) - \mathbb{P}(B^c)$. $\blacksquare$

---

## 5. Theorem 2A: Certified Confidence Region for Unknown Physical Profiles

Given an incoming IQ capture $X$ (especially one classified as `UNKNOWN_NOVEL_EMITTER`), let $\widehat{\theta}(X) \in \mathbb{R}^d$ be a protocol-agnostic physical-profile estimator and $\widehat{\sigma}(X) \in \mathbb{R}_{>0}^d$ be a frozen heteroscedastic scale proxy (e.g., CRLB-like SNR scaling fixed prior to calibration). Define normalized coordinate residuals $u_k(X, \Theta) := |\Theta_k - \widehat{\theta}_k(X)| / (\widehat{\sigma}_k(X) s_k)$ (fixed positive coordinate scales $s_k$) and the $\ell_\infty$ max-residual score:
$$M(X, \Theta) := \max_{1 \le k \le d} u_k(X, \Theta).$$
Calibrating $\widehat{q}_{\infty} := \mathrm{Quantile}_{1 - \alpha_{\mathrm{phys}}}(\sum_{i=1}^{n_{\mathrm{phys}}} \tilde{w}_i \delta_{M_i} + \tilde{w}_{n_{\mathrm{phys}}+1}\delta_{+\infty})$ on $\mathcal{D}_{\mathrm{phys}}$, construct the domain-clipped simultaneous confidence hyperrectangle:
$$\widehat{B}_{\infty}(X) := \left(\prod_{k=1}^{d} \big[\widehat{\theta}_k(X) - \widehat{q}_{\infty}\widehat{\sigma}_k(X) s_k,\; \widehat{\theta}_k(X) + \widehat{q}_{\infty}\widehat{\sigma}_k(X) s_k\big]\right) \cap \Omega_{\mathrm{phys}}.$$

### Theorem 2A (Simultaneous Physical-Profile Coverage & Dimension-Free Calibration Size)

Assume $\Theta_{\mathrm{new}} \in \Omega_{\mathrm{phys}}$ deterministically and Barber-monotone weights $0 < w_i \le w_{n_{\mathrm{phys}}+1}$.

1. **(Exact Finite-Sample Simultaneous Coverage & Dimension-Free Resolvability)** $\widehat{B}_{\infty}(X)$ is finite and non-vacuous whenever $n_{\mathrm{phys}} \ge \lceil 1/\alpha_{\mathrm{phys}} \rceil - 1$ (**independent of dimension $d$**, requiring $n_{\mathrm{phys}} \ge 19$ at $\alpha_{\mathrm{phys}} = 0.05$, versus $n_{\mathrm{phys}} \ge \lceil d/\alpha_{\mathrm{phys}} \rceil - 1 = 119$ for coordinate-wise Bonferroni at $d = 6$). If $(X_{\mathrm{new}}, \Theta_{\mathrm{new}})$ has residual distribution $F_{M,\mathrm{unk}}$ and calibration residuals follow $F_{M,\mathrm{cal}}$, then:
   $$\mathbb{P}\!\left(\forall k \in \{1,\dots,d\},\; \Theta_{\mathrm{new},k} \in \widehat{I}_k(X_{\mathrm{new}})\right) = \mathbb{P}\big(\Theta_{\mathrm{new}} \in \widehat{B}_{\infty}(X_{\mathrm{new}})\big) \ge 1 - \alpha_{\mathrm{phys}} - \Delta_{\mathrm{phys}}^{+}(F_{M,\mathrm{unk}} \| F_{M,\mathrm{cal}}),$$
   where $\Delta_{\mathrm{phys}}^{+} = 0$ under exchangeable physical estimation errors (achieving exact coverage in $[1 - \alpha_{\mathrm{phys}}, 1 - \alpha_{\mathrm{phys}} + \frac{1}{n_{\mathrm{phys}}+1})$ for continuous unweighted residuals).
2. **(Zero Coverage Loss from Physical Domain Clipping)** Because $\Theta_{\mathrm{new}} \in \Omega_{\mathrm{phys}}$ holds with probability $1$, intersecting the box with $\Omega_{\mathrm{phys}}$ strictly reduces or preserves box volume while preserving $\{\Theta_{\mathrm{new}} \in \widehat{B}_{\infty}\} \equiv \{M(X_{\mathrm{new}}, \Theta_{\mathrm{new}}) \le \widehat{q}_{\infty}\}$.

#### Proof of Theorem 2A
Since $\Theta_{\mathrm{new}} \in \Omega_{\mathrm{phys}}$, $\Theta_{\mathrm{new}} \in \widehat{B}_{\infty}(X_{\mathrm{new}}) \iff \forall k \in [d], u_k(X_{\mathrm{new}}, \Theta_{\mathrm{new}}) \le \widehat{q}_{\infty} \iff M(X_{\mathrm{new}}, \Theta_{\mathrm{new}}) \le \widehat{q}_{\infty}$. Applying Theorem 1B Parts 1–2 directly to the scalar nonconformity score $M$ yields the exact finite-sample simultaneous guarantee. $\blacksquare$

---

## 6. Theorem 2B: Unsupervised Novel-Protocol Discovery & Minimax Separation Bounds

Consider a buffer of $N_{\mathrm{unk}}$ rejected captures $Z_1, \dots, Z_{N_{\mathrm{unk}}} \in \mathbb{R}^d$ (whitened/standardized physical-profile or RF embedding coordinates) containing $K_{\mathrm{new}} \ge 2$ genuinely new unknown emitter clusters $\mathcal{C}_1, \dots, \mathcal{C}_{K_{\mathrm{new}}}$ of sizes $r_a = |\mathcal{C}_a| \ge r_{\min} \ge 2$, plus $N_{\mathrm{out}} \ge 0$ isolated outlier/transient captures ($\sum_{a=1}^{K_{\mathrm{new}}} r_a + N_{\mathrm{out}} = N_{\mathrm{unk}}$).

Each capture $i \in \mathcal{C}_a$ follows
$$Z_i = \mu_{a, i} + \varepsilon_i, \qquad \|\mu_{a,i} - \mu_a\|_2 \le \epsilon_{\mathrm{drift}},$$
where $\mu_a \in \mathbb{R}^d$ is emitter $a$'s canonical center, $\epsilon_{\mathrm{drift}} \ge 0$ bounds bounded intra-emitter hardware/channel drift, and $\varepsilon_1, \dots, \varepsilon_{N_{\mathrm{unk}}}$ are independent zero-mean $\sigma^2$-sub-Gaussian random vectors:
$$\forall v \in \mathbb{R}^d, \quad \mathbb{E}\big[\exp(v^\top \varepsilon_i)\big] \le \exp\!\left(\frac{\sigma^2 \|v\|_2^2}{2}\right).$$
Let $\Delta_{\min} := \min_{1 \le a < b \le K_{\mathrm{new}}} \|\mu_a - \mu_b\|_2$ (and assume outliers are separated by at least $\Delta_{\min}$ from all clusters and each other). Define the **Two-Stage Threshold-Graph Discovery Algorithm**:
- **Stage 1**: Form undirected graph $G_\tau = ([N_{\mathrm{unk}}], E_\tau)$ with $(i, j) \in E_\tau \iff \|Z_i - Z_j\|_2 \le \tau$.
- **Stage 2**: Extract connected components; emit components of size $\ge r_{\min}$ as discovered novel protocol clusters and retain components of size $< r_{\min}$ as `SINGLETON_PENDING_RECURRENCE`.

### Theorem 2B (Explicit Non-Asymptotic Discovery Achievability & Minimax Lower Bounds)

Fix target false-split probability $\delta_{\mathrm{split}} \in (0, 1)$ and false-merge probability $\delta_{\mathrm{merge}} \in (0, 1)$ with $\delta_{\mathrm{tot}} := \delta_{\mathrm{split}} + \delta_{\mathrm{merge}} < 1$. Set
$$u_{\mathrm{split}} := \ln\!\left(\frac{N_{\mathrm{unk}} - K_{\mathrm{new}}}{\delta_{\mathrm{split}}}\right), \qquad v_{\mathrm{merge}} := \ln\!\left(\frac{M_{\mathrm{inter}}}{\delta_{\mathrm{merge}}}\right), \qquad A := 2\sqrt{d u_{\mathrm{split}}} + 2 u_{\mathrm{split}},$$
where $M_{\mathrm{inter}} \le \frac{N_{\mathrm{unk}}(N_{\mathrm{unk}}-1)}{2}$ counts inter-cluster (and outlier-incident) pairs, and choose the explicit distance threshold
$$\tau := \sqrt{2\sigma^2 (d + A)} + 2\epsilon_{\mathrm{drift}}.$$

1. **(False-Split Control — Arbitrary $\sigma^2$-Sub-Gaussian Noise)** Regardless of $\Delta_{\min}$, the probability that any true cluster $\mathcal{C}_a$ fails to form a connected component in $G_\tau$ obeys
   $$\mathbb{P}(\mathcal{E}_{\mathrm{split}}) \le \delta_{\mathrm{split}}.$$

2. **(False-Merge Control & Exact Recovery — Dual-Regime Achievability)**
   - **General $\sigma^2$-Sub-Gaussian Separation Bound** (zero Gaussianity assumption): If
     $$\Delta_{\min} \ge \Delta_{\mathrm{ach}}^{\mathrm{SG}} := \tau + 2\sigma\sqrt{v_{\mathrm{merge}}} + 2\epsilon_{\mathrm{drift}} = \sqrt{2\sigma^2(d + 2\sqrt{d u_{\mathrm{split}}} + 2 u_{\mathrm{split}})} + 2\sigma\sqrt{v_{\mathrm{merge}}} + 4\epsilon_{\mathrm{drift}},$$
     then $\mathbb{P}(\mathcal{E}_{\mathrm{merge}}) \le \delta_{\mathrm{merge}}$ and all $K_{\mathrm{new}}$ clusters are recovered with zero splits, zero merges, and $100\%$ singleton outlier rejection with probability $\ge 1 - \delta_{\mathrm{split}} - \delta_{\mathrm{merge}}$.
   - **Isotropic Gaussian Non-Central $\chi^2$ Separation Bound** ($\varepsilon_i \sim \mathcal{N}(0, \sigma^2 I_d)$): If
     $$\Delta_{\min} \ge \Delta_{\mathrm{ach}}^{\mathrm{Birge}} := \sqrt{2\sigma^2\!\left[A + 4v_{\mathrm{merge}} + 2\sqrt{v_{\mathrm{merge}}(d + 2A + 4v_{\mathrm{merge}})}\right]} + 4\epsilon_{\mathrm{drift}},$$
     then $\mathbb{P}(\mathcal{E}_{\mathrm{merge}}) \le \delta_{\mathrm{merge}}$. Consequently, for isotropic Gaussian noise, the tightest achievable separation is $\Delta_{\mathrm{ach}}^{\mathrm{Gauss,tight}} = \min(\Delta_{\mathrm{ach}}^{\mathrm{SG}}, \Delta_{\mathrm{ach}}^{\mathrm{Birge}})$, transitioning from the tighter 1D-projection regime at low dimension ($d < v_{\mathrm{merge}}$, e.g. $d = 6$) to the $O(\sigma d^{1/4} v^{1/4})$ non-central $\chi^2$ regime at high dimension ($d \gg v_{\mathrm{merge}}$, e.g. $d = 128$).

3. **(Explicit Non-Asymptotic Minimax Lower Bounds — Gaussian Model $\varepsilon_i \sim \mathcal{N}(0, \sigma^2 I_d), \epsilon_{\mathrm{drift}} = 0$)**
   - **Cluster Existence / Two-Protocol Detection Lower Bound** (distinguishing $K_{\mathrm{new}} = 1$ vs $K_{\mathrm{new}} = 2$ with $r_{\min}$ captures per emitter and $\mathbb{P}_{H_0}(\text{False-Split}) + \sup_{\|\mu_1-\mu_2\|=\Delta} \mathbb{P}_{H_1}(\text{False-Merge}) \le \delta_{\mathrm{tot}}$): **any** unsupervised discovery algorithm requires
     $$\Delta \ge \Delta_{\mathrm{minimax}}^{\mathrm{disc}}(d, r_{\min}, \sigma, \delta_{\mathrm{tot}}) := \max\!\left\{\; 2\sigma\sqrt{\frac{\ln(1 / (2\delta_{\mathrm{tot}}))}{r_{\min}}},\;\; \sigma\left[\frac{8 d}{r_{\min}}\left(1 - \frac{1}{\big(1 + 4(1 - \delta_{\mathrm{tot}})^2\big)^2}\right)\right]^{1/4}\;\right\},$$
     or equivalently, given signal separation $\Delta$, a minimum per-cluster recurrence sample complexity
     $$r_{\min} \ge \max\!\left\{\;\frac{4\sigma^2}{\Delta^2}\ln\!\left(\frac{1}{2\delta_{\mathrm{tot}}}\right),\;\; \frac{8 d \sigma^4}{\Delta^4}\left(1 - \frac{1}{\big(1 + 4(1 - \delta_{\mathrm{tot}})^2\big)^2}\right)\;\right\}.$$
   - **Exact Full-Stream Recovery Lower Bound** (recovering the exact label of all $N_{\mathrm{unk}}$ individual captures with total error $\le \delta_{\mathrm{tot}}$): even an Oracle given the exact unknown centroids $(\mu_1, \mu_2)$ incurs Bayes misclassification probability $\Phi(-\Delta/(2\sigma))$ per capture, requiring
     $$\Delta \ge \Delta_{\mathrm{minimax}}^{\mathrm{exact}}(N_{\mathrm{unk}}, \sigma, \delta_{\mathrm{tot}}) := 2\sigma \, \Phi^{-1}\!\Big((1 - \delta_{\mathrm{tot}})^{1 / N_{\mathrm{unk}}}\Big) = \Theta\!\left(\sigma\sqrt{\ln(N_{\mathrm{unk}}/\delta_{\mathrm{tot}})}\right).$$

#### Complete Self-Contained Proof of Theorem 2B
- **Step 1 (Sub-Gaussian Quadratic Form Tail — HKZ 2012)**: For independent $\varepsilon_i, \varepsilon_j$, $\xi := \varepsilon_i - \varepsilon_j$ satisfies $\mathbb{E}[e^{v^\top \xi}] \le e^{\sigma_{\mathrm{diff}}^2 \|v\|_2^2 / 2}$ with $\sigma_{\mathrm{diff}}^2 = 2\sigma^2$. Introducing independent $g \sim \mathcal{N}(0, I_d)$ and any $\lambda \in (0, 1/(2\sigma_{\mathrm{diff}}^2))$,
  $$\mathbb{E}_\xi[e^{\lambda \|\xi\|_2^2}] = \mathbb{E}_\xi \mathbb{E}_g[e^{\sqrt{2\lambda}\, g^\top \xi}] \le \mathbb{E}_g[e^{\lambda \sigma_{\mathrm{diff}}^2 \|g\|_2^2}] = (1 - 2\lambda \sigma_{\mathrm{diff}}^2)^{-d/2}.$$
  Applying Laurent–Massart's Chernoff optimization ($\frac{1}{2}\ln(1-2s)^{-1} - s \le \frac{s^2}{1-2s}$ for $s \in (0, 1/2)$) yields $\mathbb{P}(\|\xi\|_2^2 > 2\sigma^2(d + 2\sqrt{du} + 2u)) \le e^{-u}$ for all $u > 0$.
- **Step 2 (Star-Spanning-Tree False-Split Bound)**: In each true cluster $\mathcal{C}_a$, fix one deterministic anchor $i_a^* \in \mathcal{C}_a$ (e.g., earliest arrival, independent of $\varepsilon$). If every $j \in \mathcal{C}_a \setminus \{i_a^*\}$ connects to $i_a^*$, then $\mathcal{C}_a$ is connected in $G_\tau$ (zero false-split). For any such pair, $\|Z_j - Z_{i_a^*}\|_2 \le \|\varepsilon_j - \varepsilon_{i_a^*}\|_2 + 2\epsilon_{\mathrm{drift}}$. There are exactly $\sum_{a=1}^{K_{\mathrm{new}}} (r_a - 1) \le N_{\mathrm{unk}} - K_{\mathrm{new}}$ star edges across all clusters. By Step 1 and the union bound,
  $$\mathbb{P}(\mathcal{E}_{\mathrm{split}}) \le (N_{\mathrm{unk}} - K_{\mathrm{new}}) \exp(-u_{\mathrm{split}}) = \delta_{\mathrm{split}}.$$
- **Step 3 (General Sub-Gaussian False-Merge Bound)**: For any inter-cluster pair $(i, j) \in \mathcal{C}_a \times \mathcal{C}_b$ ($a \neq b$), let $u_{ab} = (\mu_a - \mu_b) / \|\mu_a - \mu_b\|_2$. By Cauchy–Schwarz and drift triangle inequality, $\|Z_i - Z_j\|_2 \ge \langle u_{ab}, Z_i - Z_j \rangle \ge \Delta_{\min} - 2\epsilon_{\mathrm{drift}} + \langle u_{ab}, \varepsilon_i - \varepsilon_j \rangle$. Since $\langle u_{ab}, \varepsilon_i - \varepsilon_j \rangle$ is scalar $2\sigma^2$-sub-Gaussian, $\mathbb{P}(\|Z_i - Z_j\|_2 \le \tau) \le \mathbb{P}(\langle u_{ab}, \varepsilon_i - \varepsilon_j \rangle \le -2\sigma\sqrt{v_{\mathrm{merge}}}) \le e^{-v_{\mathrm{merge}}}$. Union bound over $M_{\mathrm{inter}}$ pairs gives $\mathbb{P}(\mathcal{E}_{\mathrm{merge}}) \le \delta_{\mathrm{merge}}$.
- **Step 4 (Isotropic Gaussian Birgé Non-Central $\chi^2$ False-Merge Bound)**: Under $\varepsilon_i \sim \mathcal{N}(0, \sigma^2 I_d)$, $W := \|Z_i - Z_j\|_2^2 / (2\sigma^2) \sim \chi^2_d(\lambda_{ij})$ with $\lambda_{ij} = \|\mu_{a,i} - \mu_{b,j}\|_2^2 / (2\sigma^2) \ge (\Delta_{\min} - 2\epsilon_{\mathrm{drift}})^2 / (2\sigma^2)$. For any $s > 0$,
  $$\ln \mathbb{E}[e^{-s(W - d - \lambda)}] = -\frac{d}{2}(\ln(1+2s) - 2s) + \lambda \frac{2s^2}{1+2s} \le (d + 2\lambda) s^2,$$
  using the elementary inequality $\ln(1 + x) \ge x - x^2/2$ for all $x \ge 0$. Optimizing $s = t / (2(d + 2\lambda))$ gives $\mathbb{P}(W \le d + \lambda - 2\sqrt{(d + 2\lambda)v}) \le e^{-v}$. Solving $d + \lambda - 2\sqrt{(d + 2\lambda)v} \ge d + A$ for $\lambda \ge A$ yields the exact quadratic root $\lambda \ge A + 4v + 2\sqrt{v(d + 2A + 4v)}$. Accounting for the $2\epsilon_{\mathrm{drift}}$ inflation in $\tau$ and $2\epsilon_{\mathrm{drift}}$ contraction in $\|\mu_{a,i} - \mu_{b,j}\|_2$ via conservative triangle-inequality addition $+4\epsilon_{\mathrm{drift}}$ establishes Part 2.
- **Step 5 (Minimax Lower Bounds)**:
  - *KL Branch (Oracle Partition)*: Even if the partition into two groups of size $r_{\min}$ is revealed, distinguishing $\mu_1 = \mu_2$ from $\|\mu_1 - \mu_2\|_2 = \Delta$ via sufficient statistic $\bar{Z}_1 - \bar{Z}_2 \sim \mathcal{N}(\mu_1 - \mu_2, \frac{2\sigma^2}{r_{\min}} I_d)$ has exact KL divergence $\frac{r_{\min} \Delta^2}{4\sigma^2}$. Bretagnolle–Huber gives $\mathbb{P}_{H_0}(\text{split}) + \mathbb{P}_{H_1}(\text{merge}) \ge \frac{1}{2}\exp(-\frac{r_{\min}\Delta^2}{4\sigma^2})$, inverting to $\Delta \ge 2\sigma\sqrt{\ln(1/(2\delta_{\mathrm{tot}}))/r_{\min}}$.
  - *Unlabeled Mixture $\chi^2$ Branch*: Under $H_0$, $P_0 = \mathcal{N}(0, \sigma^2 I_d)^{\otimes 2r_{\min}}$. Under $H_1$, draw $\mu = \frac{\Delta}{2\sqrt{d}} \xi$ with $\xi \sim \mathrm{Unif}(\{\pm 1\}^d)$ (so $\|+\mu - (-\mu)\|_2 = \Delta$ deterministically) and $P_{\mathrm{mix}} = \mathbb{E}_\mu[(\frac{1}{2}\mathcal{N}(\mu, \sigma^2 I_d) + \frac{1}{2}\mathcal{N}(-\mu, \sigma^2 I_d))^{\otimes 2r_{\min}}]$. For a single draw $z \sim \mathcal{N}(0, \sigma^2 I_d)$ and independent copies $\mu, \mu'$, direct Gaussian integration yields $\mathbb{E}_z[\frac{dP_\mu^{(1)}}{dP_0^{(1)}}(z)\frac{dP_{\mu'}^{(1)}}{dP_0^{(1)}}(z)] = \cosh(\langle \mu, \mu' \rangle / \sigma^2)$. Hence with $S = \sum_{j=1}^d \xi_j \xi_j'$, using $\cosh(x) \le e^{x^2/2}$ and Gaussian linearization $\mathbb{E}[e^{c S^2}] \le (1 - 2cd)^{-1/2}$ for $c = \frac{r_{\min}\Delta^4}{16 d^2 \sigma^4} < \frac{1}{2d}$,
    $$1 + \chi^2(P_{\mathrm{mix}} \| P_0) = \mathbb{E}\!\left[\cosh^{2r_{\min}}\!\left(\frac{\Delta^2}{4d\sigma^2} S\right)\right] \le \left(1 - \frac{r_{\min} \Delta^4}{8 d \sigma^4}\right)^{-1/2}.$$
    Applying Le Cam's bound $\delta_{\mathrm{tot}} \ge 1 - d_{\mathrm{TV}}(P_{\mathrm{mix}}, P_0) \ge 1 - \frac{1}{2}\sqrt{\chi^2(P_{\mathrm{mix}} \| P_0)}$ and solving for $\Delta$ yields the $(8d / r_{\min})^{1/4}$ branch.
  - *Exact Partition Recovery Branch*: With oracle centroids $(\mu_1, \mu_2)$ at distance $\Delta$, the Bayes-optimal single-point error is $\Phi(-\Delta/(2\sigma))$, so exact recovery of all $N_{\mathrm{unk}}$ independent points has error $1 - (1 - \Phi(-\Delta/(2\sigma)))^{N_{\mathrm{unk}}} \le \delta_{\mathrm{tot}}$, inverting directly to $\Delta \ge 2\sigma \Phi^{-1}((1-\delta_{\mathrm{tot}})^{1/N_{\mathrm{unk}}})$. $\blacksquare$

---

## 7. Deterministic Verification & Empirical Stress-Test Summary

All results below are generated deterministically by [repro/verify_agy1_conformal.py](./repro/verify_agy1_conformal.py) (PCG64 seeded via SHA-256) and logged in [repro/agy1_verification_results.json](./repro/agy1_verification_results.json).

- **Resource Audit**: Elapsed `32.20 s`, real 64-bit Windows process **Peak RSS = `97.34 MB`** (strictly `< 150 MB` limit), `tracemalloc` peak = `20.67 MB`.

### 7.1 Suite A — Exact Rational Mathematical Identities (Zero Monte Carlo Error)
- **444** exact rational identities verified across $m_c \in \{2, \dots, 10\}$ and $\alpha \in \{1/20, 1/10, 3/50, 1/5, 1/4, 1/3\}$, confirming $m_{\min}(\alpha) = \lceil 1/\alpha \rceil - 1$, exact deterministic coverage, randomized lower bound, and shrinkage weight duality.
- **432** exhaustive rational checks of the Barber Weighted Strange-Point Mass Lemma and swap-monotonicity inequality across $\rho \in \{4/5, 9/10, 19/20, 1\}$ with tied and untied score vectors.
- **227** exact quantile $\leftrightarrow$ p-value equivalence and $O(\log m)$ suffix-cache parity checks (`< 1e-14` max error).

### 7.2 Suite B — 100-Class Heavy-Tailed Benchmark (60 Head $m_c \in [45, 70]$, 40 Tail $m_c \in [2, 10]$)

| Evaluation Arm / Stress Test | Metric | Observed Value | Theoretical Reference / Bound |
|---|---|---:|---|
| **Flat Mondrian ($\alpha=0.05$) on Novel $Q_0$** | False-Inclusion Rate / Min Set Size | **`1.0000`** / **`40`** | Theorem 1A exact collapse ($100\%$, $\ge 40$ tail leaves) |
| **AGY-1 Head Classes ($N=1200$)** | Frontier / Certified Leaf Coverage | `0.9817` / `0.9717` | $\ge 1 - \alpha_{\mathrm{tree}} = 0.9500$ (mean leaf set `2.55`) |
| **AGY-1 Tail Few-Shot ($m_c \in [2,10], N=1200$)** | Frontier Parent (L2) / L1 Coverage | **`0.9850`** / `0.9933` | $\ge 1 - (\alpha_1 + \alpha_2) = 0.9750$; **0** false leaf certs |
| **AGY-1 Tail Few-Shot ($N=1200$)** | 6D Physical Box Simultaneous Cov. | `0.9592` | $\ge 1 - \alpha_{\mathrm{phys}} = 0.9500$ |
| **AGY-1 Novel $Q_0$ Exchangeable ($N=1000$)** | Gate A Alone FPR / Joint System FPR | **`0.0390`** / **`0.0000`** | Gate A $\le \alpha_{\mathrm{nov}} = 0.0500$; Phys Box Cov `0.9440` |
| **AGY-1 Novel $Q_{\mathrm{far}}$ Dominated ($N=500$)** | Gate A FPR / Joint FPR ($\Delta_+ = 0.0$) | **`0.0000`** / **`0.0000`** | Stochastic Dominance Tightening ($\le 0.0500$) |
| **AGY-1 Adversarial Mimic $Q_{\mathrm{mimic}}$ ($N=500$)** | Gate A FPR / Joint FPR ($\Delta_+ = 1.0$) | `1.0000` / `0.7860` | Honest failure mode; bounded by $\alpha_{\mathrm{nov}} + \Delta_+ = 1.05$ |
| **SDR Shift (SNR $-3.5$ dB, CFO $1.35\times$, $N=800$)** | Unweighted vs. Barber ($\rho=0.992$) L2 Cov. | `0.9663` $\to$ **`0.9788`** | $\rho = 0.992 > \rho_{\min,L2} = 0.991652$ |
| **SDR Shift (same stream)** | Unweighted vs. Barber ($\rho=0.992$) Phys Cov. | `0.8900` $\to$ **`0.9600`** | Unweighted $\ge 1 - 0.05 - \Delta_+ = 0.7540$ ($\Delta_+=0.196$) |
| **Decay Ceiling Check ($\rho=0.96 \le 1-\alpha_2$)** | Resolvable L2 Nodes | `0 / 24` | Corollary 1.3 confirmed; graceful fallback to L1 |
| **Monotone-Padded BY-Simes ($N=300$)** | Head Frontier Coverage | `0.9833` | Exact arbitrary-dependence closed-testing bound $\ge 0.95$ |

### 7.3 Suite C — Theorem 2A Physical Box & Theorem 2B Novel-Protocol Discovery
- **Theorem 2A Simultaneous 6D Physical Profile Box** ($\alpha_{\mathrm{phys}} = 0.05$, correlated low-SNR noise):
  - At $n_{\mathrm{phys}} = 40$: `max_residual` is **finite-certified** (`True`), whereas `bonferroni_coord` is **unresolvable** (`False`, needs $n \ge 119$).
  - Across **50 independent splits** ($n_{\mathrm{cal}} = n_{\mathrm{test}} = 200$): mean simultaneous coverage is **`0.9544`** (`max_residual`) vs. `0.9802` (`bonferroni_coord`, over-conservative).
  - On $n_{\mathrm{cal}} = 400, N_{\mathrm{test}} = 1000$: `max_residual` achieves `0.9470` simultaneous coverage with **`1.29x` tighter 6D volume** than Bonferroni (`-0.294` vs. `-0.185` mean $\log_{10}$ volume).
- **Theorem 2B Discovery Bounds & Geometric Crossover** ($N_{\mathrm{unk}} = 45, K_{\mathrm{new}} = 5, \sigma = 1.0, \delta_{\mathrm{split}} = \delta_{\mathrm{merge}} = 0.025, r_{\min} = 2$):
  - At $d = 6$ (6D physical profile): $\Delta_{\mathrm{minimax}}^{\mathrm{disc}} = 2.187 < \Delta_{\mathrm{minimax}}^{\mathrm{exact}} = 6.103 < \Delta_{\mathrm{ach}}^{\mathrm{SG}} = 14.699 < \Delta_{\mathrm{ach}}^{\mathrm{Birge}} = 16.446$.
  - At $d = 128$ (high-D RF embedding): **Birgé crossover dominates**: $\Delta_{\mathrm{ach}}^{\mathrm{Birge}} = 21.606 < \Delta_{\mathrm{ach}}^{\mathrm{SG}} = 26.655$ (versus $\Delta_{\mathrm{minimax}}^{\mathrm{disc}} = 4.700$, $\Delta_{\mathrm{minimax}}^{\mathrm{exact}} = 6.103$).
  - **Monte Carlo Stress Regimes** (with $5$ isolated outlier bursts per stream):
    - Gaussian at $\Delta = 14.70$ (200 trials): False-Split `0.000`, False-Merge `0.000`, Exact Recovery **`1.000`**, Singleton Filter `1.000`.
    - Non-Gaussian Rademacher sub-Gaussian at $\Delta = 14.70$ (200 trials): False-Split `0.000`, False-Merge `0.000`, Exact Recovery **`1.000`**.
    - Drifted Gaussian ($\epsilon_{\mathrm{drift}} = 0.35\sigma$) at $\Delta = 16.10$ (150 trials): False-Split `0.000`, False-Merge `0.000`, Exact Recovery **`1.000`**.
    - Below Minimax Lower Bound ($\Delta = 0.5 \cdot \Delta_{\mathrm{minimax}}^{\mathrm{disc}} = 1.093$, 100 trials): False-Merge **`1.000`**, Exact Recovery **`0.000`** (honest collapse below information-theoretic limit).

---

## 8. Integration Contract for `Qwen3.5-4B-EM v4.0 / v5.0`

`QwenEMOpenSpectrumAdapter` in [hierarchical_conformal_gate.py](./hierarchical_conformal_gate.py) provides zero-dependency inference wrapping:
1. Pass raw head outputs `{"super_logits", "mod_logits", "leaf_logits", "phys_pred", "phys_local_sigma"}` (and optional custom `knownness_score`; defaults to LogSumExp energy of `super_logits`) to `adapter.infer(model_outputs)`.
2. Receive a strictly JSON-serializable decision dictionary emitting one of three fail-closed states:
   - `KNOWN_LEAF_CERTIFIED`: Gate A passed and every accepted frontier element is a certified leaf protocol (`m_c >= m_min(alpha_leaf)`).
   - `KNOWN_ANCESTOR_ABSTAIN_LEAF`: Gate A passed, tail leaf(ves) gracefully abstained (`abstained_tail_leaves`), certified ancestor Modulation/Super-Family emitted in `frontier_prediction_set`, plus certified 6D `physical_profile_box`.
   - `UNKNOWN_NOVEL_EMITTER`: Rejected by Gate A (or empty tree frontier); emits certified 6D `physical_profile_box` and forwards standardized feature vector to `NovelProtocolDiscoveryEngine` buffer.
3. **Deployment Mandates**:
   - Calibrate strictly on parent-group-unique SDR captures (`require_unique_parent_groups=True`).
   - Whenever setting exponential forgetting $\rho < 1$, verify $\rho \ge \text{min\_decay\_rho\_for\_resolvability}(m_v, \alpha_\ell)$ for every target node; never assume $\rho \le 1 - \alpha_\ell$ can remain resolvable.
   - Maintain a continuously refreshed held-out/unregistered background calibration buffer $\mathcal{D}_{\mathrm{bg}}$; audit $\Delta_{\mathrm{shift}}^{+}$ periodically against incoming SDR noise floor shifts.

---

## 9. Explicit Failure-Mode Catalog (Brutal Honesty)

| # | Failure Mode | Exact Mathematical Cause | Observable Diagnostic / Mitigation |
|---|---|---|---|
| 1 | **Adversarial Novel Mimicry** | Unseen protocol mimics a known class in feature space ($\Delta_{\mathrm{shift}}^{+}(Q_{\mathrm{mimic}} \| Q_0) \to 1$) | Theorem 1C Certificate 3 explicitly bounds FPR by $\alpha_{\mathrm{nov}} + \Delta_{\mathrm{shift}}^{+}$; mitigate only by enriching physical-layer observables (e.g., cyclostationary/phase features). |
| 2 | **Same-Recording Slice Leakage** | Treating correlated pages from 1 capture as $m_c$ independent points breaks exchangeability | Blocked programmatically by `require_unique_parent_groups=True`. |
| 3 | **Within-Parent Leaf Heterogeneity** | Tail leaf $c^*$ has strictly harder parent score than sibling mixture ($\Delta_{\mathrm{within}}^{(\ell)} > 0$) | Use leaf-invariant modulation/super-family physical features; report $\Delta_{\mathrm{within}}$ explicitly rather than claiming zero-slack leaf-conditional parent coverage. |
| 4 | **Exponential Decay Collapse** | Setting $\rho \le 1 - \alpha_\ell$ yields $p_{\min} > \alpha_\ell$ even at $m \to \infty$ | Guarded by `min_decay_rho_for_resolvability()` and automatic graceful fallback to higher tree level. |
| 5 | **Inverse-Frequency Parent Reweighting** | Under Barber monotonicity, $w_i \propto 1/m_{Y_i}$ caps parent mass at $K_m m_{\min}$ | Disabled by default (`class_balanced_parent_weights=False`). |
| 6 | **PRDS Violation in Unadjusted Simes** | Negatively correlated cross-level scores can inflate `prds_simes_path` error up to $\frac{11}{6}\alpha_{\mathrm{tree}}$ | Default gate is `bonferroni_topdown` (or `by_simes_path`), both valid under arbitrary dependence. |
| 7 | **Unmodeled Heavy-Tailed Noise in Discovery** | Non-sub-Gaussian impulsive interference (e.g., Pareto/Cauchy bursts) invalidates HKZ/Birgé tails | Pre-clip/Huberize feature estimators or use nonparametric conformal-radius graph calibration; within-cluster $\chi^2$ homogeneity flags over-merged clusters. |
| 8 | **Sub-Minimax Cluster Separation** | Two novel protocols separated by $\Delta < \Delta_{\mathrm{minimax}}^{\mathrm{disc}}$ are information-theoretically indistinguishable | Explicitly reported by `DiscoveryBoundReport`; collect more captures $r_{\min}$ or expand feature dimension/SNR. |
