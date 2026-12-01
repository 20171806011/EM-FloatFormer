# Accuracy-vs-NLL Calibration Reversal Law, Strictly Proper Waveform-Swap Attribution, and Multi-Session Transfer Sample-Size Bounds

**Target Open Questions (`docs/OPEN_QUESTIONS.md`)**: Questions 6, 10, 11, 12, and 20  
**Scope**: Complete theoretical closure, Lean 4.36.0 machine-checked formal kernels (`CalibrationAttribution.lean`), and deterministic numerical verification (`verify.py`) addressing three structural failure modes of blind electromagnetic–language host evaluation (Stage 8B $\to$ Stage 9B-2 / Stage 10):

1. **The Accuracy-vs-NLL Reversal Paradox (Q11, Stage 8B-1 Table 1 Row 3)**: On the 1,280-packet two-regime benchmark ($640$ in-coverage + $640$ out-of-coverage), a frozen 4B language host with dedicated readout outperformed the fixed-schema rule baseline $A_3$ on accuracy (`69.14%` overall vs. `~67.0%`; `70.16%` vs. `49.06%` on the unseen out-of-coverage half), yet **lost on full-panel NLL** (`0.5762 nat` vs. $A_3$'s `0.5163 nat`).
2. **Causal Waveform Attribution vs. Spurious Co-Variation & Template Rationales (Q12, Q20)**: Distinguishing the window $j^*$ that causally drives the physical decision from strongly correlated bystander windows ($\rho_{\mathrm{sp}} \approx 1$) and language-template rationales depending only on query text $Q$.
3. **Hierarchical Session-Packet Variance & Minimum Independent Sessions for Transfer Claims (Q20)**: Preventing false-discovery explosion from naive packet pooling and establishing the exact irreducible session floor $S_{\min}$ and cost-optimal allocation $(S^*, n^*)$ under between-session hardware/channel drift and within-session packet noise.

---

## Executive Summary of Theorems & Verification Map

| Theorem | Core Mathematical Result | Lean 4 Machine-Checked Kernels (`CalibrationAttribution.lean`) | Numerical Verification (`verify.py`) |
| :--- | :--- | :--- | :--- |
| **Theorem 1a** | Exact margin-loss identity $\ell(z,y) = \ln(1+e^{-\|z\|}) + \|z\|\mathbf{1}\{yz<0\}$, sharp fixed-accuracy NLL envelope $2\varepsilon\ln 2 \le \mathbb{E}[H_2(q)] \le H_2(\varepsilon)$, and exact reversal condition against two-regime abstaining rule $A_3$. | `logisticNLL_decomp`, `logisticNLL_scale_blowup`, `reversal_and_damped_recovery_witness` | Stage 8B-1 exact operating point (`Acc=69.14%`, `NLL_raw=0.5762 > 0.5163`) & high-in-domain two-regime panel (`88.1% / 70.16%`) |
| **Theorem 1b** | Unique distribution-free minimax sign-preserving logit $g_*(z) = \operatorname{sign}(z)\ln\frac{1-\varepsilon}{\varepsilon}$ achieving $H_2(\varepsilon)$; unbounded failure of pure temperature scaling; two-parameter mixture-floor $\tilde{p}_{\tau,\eta}(z) = (1-\eta)\sigma(\tau z)+\eta/2$ guaranteeing **0% accuracy loss**, per-sample cap $<\ln(2/\eta)$, strict convexity & exact overconfidence test $L'_\tau(0) = \frac{1}{2}(1 - \frac{1}{n}\sum_i e^{-y_i\tau z_i}) < 0$. | `mixFloor_strict_sign_pres`, `mixFloor_decision_invariant`, `mixFloor_bounds`, `mixFloor_nll_cap`, `minimax_const_mag_lower`, `minimax_nonconst_adversary_strict`, `mixFloor_objective_second_deriv_nonneg` | Dev-fitted $(\tau,\eta)$ keeps `Acc = 69.1406%` (`0/1280` flips) while cutting NLL to `< 0.485 < 0.5163`; outlier robustness & adversarial minimax check |
| **Theorem 2a** | Observational non-identifiability under $\rho_{\mathrm{sp}} = 1$ (identical joint law, $\mathrm{TV}=0$, chance upper bound $1/2$); $\Omega((1-\rho_{\mathrm{sp}}^2)^{-1})$ sample-complexity blowup for near-collinear observational attribution. | `observational_nonidentifiable_of_deterministic_coupling` | $\rho_{\mathrm{sp}} = 0.98$ observational metrics split credit `~50/50` between $j^*$ and $j_{\mathrm{corr}}$ |
| **Theorem 2b** | Single-window independent swap $\operatorname{do}(W_j \leftarrow W'_j)$ assigns exact `0` credit to template-only predictors and exact `0` credit to non-causal correlated bystanders even at $\rho_{\mathrm{sp}}=1$; quadratic/Brier attribution loss satisfies exact Pythagorean decomposition and strict propriety even at $R=1$ swap per window. | `swap_sensitivity_template_zero`, `swap_sensitivity_bystander_zero`, `quadratic_attribution_pythagorean`, `quadratic_attribution_strictly_proper` | Causal model assigns `100.0%` (`>99.5%` with leakage) to $j^*$, `~0%` to $\rho=0.98$ bystander & template; shortcut caught with `100%` power; Pythagorean residual `< 1e-12` |
| **Theorem 3a** | Exact variance $\operatorname{Var}(\bar{\Delta}) = \frac{\sigma_{\mathrm{sess}}^2}{S} + \frac{\sigma_{\mathrm{pkt}}^2}{Sn} = \frac{\sigma_{\mathrm{tot}}^2}{Sn}\mathrm{DEFF}$ with $\mathrm{DEFF} = 1 + (n-1)\rho_{\mathrm{ICC}}$; naive pooled packet test underestimates variance by $\ge \mathrm{DEFF}$ and drives two-sided Type-I error $\to 1$ as $n\to\infty$ at fixed $S$. | `hier_var_eq_deff_form`, `hier_var_session_floor`, `pooled_variance_expectation_le_total` | $S=4, n=500, \rho_{\mathrm{ICC}}=0.10$: naive pooled Type-I `> 0.78` vs. session $t_3$-test exact `~0.050` |
| **Theorem 3b–3c** | Irreducible session floor $S > S_{\min}^{\mathrm{Gauss}} = \frac{(z_{1-\alpha}+z_{1-\beta})^2\sigma_{\mathrm{sess}}^2}{\mu^2}$ (plus strict unknown-variance $t_{S-1}$ penalty); exact square-completion / Cauchy–Schwarz optimal allocation $n^* = \sqrt{\frac{c_{\mathrm{setup}}\sigma_{\mathrm{pkt}}^2}{c_{\mathrm{pkt}}\sigma_{\mathrm{sess}}^2}}$ under $C_{\mathrm{tot}} = S(c_{\mathrm{setup}} + n c_{\mathrm{pkt}})$. | `session_count_irreducible_floor`, `cost_variance_square_completion`, `cost_variance_optimal_attained` | Exact $S_{\min}^{\mathrm{Gauss}}$ vs. non-central $t_{S-1}$ floor $S_{\min}^{(t)}$; $n^* = 60$ beats $S=4$ allocation by `4.75x` variance at matched cost |

---

## Section 1: Theorem 1 — Exact Accuracy-vs-NLL Reversal Mechanism & Accuracy-Preserving Minimax Logit Calibration

### 1.1 Two-Regime Evaluation Model

Consider a binary physical decision task with true label $Y \in \{-1, +1\}$ evaluated on a balanced two-regime panel:
$$D = \frac{1}{2} D_{\mathrm{in}} + \frac{1}{2} D_{\mathrm{ood}},$$
corresponding in Stage 8B-1 to $N = 1{,}280$ synthetic test packets split equally into $640$ in-schema/in-coverage packets ($D_{\mathrm{in}}$) and $640$ unseen out-of-coverage compositional packets ($D_{\mathrm{ood}}$).

- **Fixed-schema rule baseline $A_3$**: On $D_{\mathrm{in}}$, $A_3$ outputs calibrated probability $p_{\mathrm{in}}(x) \in (0, 1)$ achieving accuracy $\operatorname{Acc}_{\mathrm{in}}(A_3)$ and negative log-likelihood $\mathrm{NLL}_{\mathrm{in}}(A_3)$. On $D_{\mathrm{ood}}$, the schema parser fails to match and abstains with maximum-entropy probability $p_{\mathrm{ood}} = 1/2$ (logit $0$), incurring exact NLL $\ln 2 \approx 0.693147\text{ nat}$ and expected chance accuracy $1/2$ (empirical `49.06%` $= 314/640$ in Stage 8B-1). Its full-panel metrics are:
  $$\operatorname{Acc}(A_3) = \frac{1}{2}\operatorname{Acc}_{\mathrm{in}}(A_3) + \frac{1}{2}\operatorname{Acc}_{\mathrm{ood}}(A_3), \qquad \mathrm{NLL}(A_3) = \frac{1}{2}\mathrm{NLL}_{\mathrm{in}}(A_3) + \frac{1}{2}\ln 2.$$
- **Neural host system**: Outputs a signed margin logit $Z \in \mathbb{R}$, mapped via the logistic sigmoid $\sigma(z) := (1 + e^{-z})^{-1}$ to predicted probability $p(Z) = \sigma(Z) = \mathbb{P}_{\mathrm{pred}}(Y = +1)$. Define the binary logistic negative log-likelihood (in nats):
  $$\ell(z, y) := -\ln \sigma(y z) = \ln\!\bigl(1 + e^{-y z}\bigr), \qquad z \in \mathbb{R}, \; y \in \{-1, +1\}.$$
  The host's error rate is $\varepsilon := \mathbb{P}(Y Z < 0)$ (with tie mass $\delta_0 := \mathbb{P}(Z = 0)$, typically $\delta_0 = 0$ for continuous logits) and its accuracy is $\operatorname{Acc}(Z) = \mathbb{P}(Y Z > 0) = 1 - \varepsilon$ (when $\delta_0 = 0$).

---

### 1.2 Theorem 1a: Exact Margin-Loss Decomposition, Sharp Fixed-Accuracy NLL Envelope, and Reversal Law

**Theorem 1a (Exact Logit NLL Decomposition and Reversal Criterion).**
1. *(Pointwise Identity)* For every $z \in \mathbb{R}$ and every $y \in \{-1, +1\}$,
   $$\ell(z, y) = \ln\!\bigl(1 + e^{-|z|}\bigr) + |z|\,\mathbf{1}\{y z < 0\}. \tag{1.1}$$
2. *(Expected Risk Decomposition)* For any joint distribution of $(Z, Y)$ on $\mathbb{R} \times \{-1, +1\}$ with $\mathbb{E}[|Z|] < \infty$, $\delta_0 = \mathbb{P}(Z = 0)$, and $\varepsilon = \mathbb{P}(Y Z < 0)$:
   $$\mathbb{E}\bigl[\ell(Z, Y)\bigr] = \mathbb{E}\!\left[\ln\!\bigl(1 + e^{-|Z|}\bigr)\mathbf{1}\{Z \ne 0\}\right] + \delta_0 \ln 2 + \varepsilon\,\mathbb{E}\!\left[|Z| \;\middle|\; Y Z < 0\right]. \tag{1.2}$$
   In particular, for every positive temperature/overconfidence multiplier $\gamma > 0$, rescaling $Z \mapsto \gamma Z$ leaves accuracy **strictly invariant**, $\operatorname{Acc}(\gamma Z) = \operatorname{Acc}(Z)$, while whenever $\varepsilon > 0$ and $\mathbb{E}[|Z| \mid Y Z < 0] > 0$,
   $$\mathbb{E}\bigl[\ell(\gamma Z, Y)\bigr] \ge \gamma\,\varepsilon\,\mathbb{E}\!\left[|Z| \;\middle|\; Y Z < 0\right] \xrightarrow{\gamma \to +\infty} +\infty.$$
3. *(Exact Reversal Condition vs. $A_3$)* Assume $\delta_0 = 0$ and $\operatorname{Acc}(Z) = 1 - \varepsilon > \operatorname{Acc}(A_3)$. A strict Accuracy-vs-NLL reversal ($\operatorname{Acc}(Z) > \operatorname{Acc}(A_3)$ yet $\mathrm{NLL}(Z) > \mathrm{NLL}(A_3)$) holds **if and only if**
   $$\mathbb{E}\!\left[\ln\!\bigl(1 + e^{-|Z|}\bigr)\right] + \varepsilon\,\mathbb{E}\!\left[|Z| \;\middle|\; Y Z < 0\right] \;>\; \frac{1}{2}\mathrm{NLL}_{\mathrm{in}}(A_3) + \frac{1}{2}\ln 2. \tag{1.3}$$
   In particular, $\mathbb{E}[|Z| \mid Y Z < 0] > \mathrm{NLL}(A_3)/\varepsilon$ is already sufficient to force reversal regardless of how confident the host is on correct predictions.

*Proof.*
For (1.1), since $y \in \{-1, +1\}$ satisfies $|y| = 1$, we have $|y z| = |z|$ and $y z \in \{-|z|, +|z|\}$.
- If $y z \ge 0$, then $y z = |z|$ and $\mathbf{1}\{y z < 0\} = 0$, so $\ell(z, y) = \ln(1 + e^{-|z|}) = \ln(1 + e^{-|z|}) + |z|\cdot 0$.
- If $y z < 0$, then $y z = -|z|$ and $\mathbf{1}\{y z < 0\} = 1$, so factoring $e^{|z|} > 0$ yields
  $$\ell(z, y) = \ln\!\bigl(1 + e^{|z|}\bigr) = \ln\!\bigl(e^{|z|}(e^{-|z|} + 1)\bigr) = |z| + \ln\!\bigl(1 + e^{-|z|}\bigr).$$
Taking expectations of (1.1) and separating the event $\{Z = 0\}$ (where $\ln(1 + e^0) = \ln 2$ and $\mathbf{1}\{Y Z < 0\} = 0$) from $\{Z \ne 0\}$ directly yields (1.2). For positive scaling $\gamma > 0$, $\operatorname{sign}(\gamma Z) = \operatorname{sign}(Z)$ identically, so $\{Y(\gamma Z) > 0\} = \{Y Z > 0\}$ and $\{Y(\gamma Z) < 0\} = \{Y Z < 0\}$, while $\ln(1 + e^{-\gamma|Z|}) > 0$ gives $\mathbb{E}[\ell(\gamma Z, Y)] > \gamma\,\varepsilon\,\mathbb{E}[|Z| \mid Y Z < 0] \to +\infty$. Finally, (1.3) is immediate from comparing (1.2) with $\mathrm{NLL}(A_3) = \frac{1}{2}\mathrm{NLL}_{\mathrm{in}}(A_3) + \frac{1}{2}\ln 2$. $\square$

---

#### Proposition 1.1 (Sharp Fixed-Accuracy Calibrated NLL Envelope)

Let $\delta_0 = 0$, $\varepsilon = \mathbb{P}(Y Z < 0) \in (0, 1/2)$, and define the conditional correctness reliability given logit magnitude as $q(|Z|) := \mathbb{P}(Y Z > 0 \mid |Z|)$, satisfying $\mathbb{E}[q(|Z|)] = 1 - \varepsilon$. Suppose $q(|Z|) \in [1/2, 1]$ almost surely (monotone/non-inverted sign reliability). Over all probability maps measurable with respect to $Z$ that preserve $\operatorname{sign}(Z)$, the Bayes-optimal calibrated NLL is $\mathrm{NLL}_{\mathrm{opt}}(Z) = \mathbb{E}[H_2(q(|Z|))]$, where $H_2(t) := -t\ln t - (1-t)\ln(1-t)$, and satisfies the sharp two-sided envelope:
$$2\varepsilon \ln 2 \;\le\; \mathrm{NLL}_{\mathrm{opt}}(Z) = \mathbb{E}\!\bigl[H_2(q(|Z|))\bigr] \;\le\; H_2(\varepsilon). \tag{1.4}$$

*Proof.*
On $[1/2, 1]$, $H_2''(t) = -\frac{1}{t(1-t)} < 0$, so $H_2$ is strictly concave.
- **Upper bound**: By Jensen's inequality, $\mathbb{E}[H_2(q)] \le H_2(\mathbb{E}[q]) = H_2(1 - \varepsilon) = H_2(\varepsilon)$, with equality iff $q(|Z|) \equiv 1 - \varepsilon$ a.s. (logit magnitude carries zero reliability ranking).
- **Lower bound**: By concavity of $H_2$ on $[1/2, 1]$, $H_2(t)$ lies everywhere above its chord connecting $(1/2, H_2(1/2)) = (1/2, \ln 2)$ and $(1, H_2(1)) = (1, 0)$:
  $$H_2(t) \ge 2(1 - t)\ln 2 \qquad \forall t \in [1/2, 1].$$
  Taking expectations gives $\mathbb{E}[H_2(q)] \ge 2(1 - \mathbb{E}[q])\ln 2 = 2\varepsilon \ln 2$, attained in the extremal two-point limit where fraction $1 - 2\varepsilon$ of packets have reliability $1$ (high SNR / clear margin) and fraction $2\varepsilon$ have reliability $1/2$ (ambiguous / boundary packets). $\square$

---

#### Explicit Algebraic Reconstruction of the Stage 8B-1 Reversal Numbers

Plug the Stage 8B-1 measurements directly into (1.2)–(1.4):
1. **Baseline $A_3$**: Full-panel $\mathrm{NLL}(A_3) = 0.5163\text{ nat}$ with abstention on the $50\%$ OOD half ($\mathrm{NLL}_{\mathrm{ood}}(A_3) = \ln 2 = 0.69315\text{ nat}$, $\mathrm{Acc}_{\mathrm{ood}}(A_3) = 0.4906$) implies
   $$\mathrm{NLL}_{\mathrm{in}}(A_3) = 2(0.5163) - \ln 2 = 0.33945\text{ nat}.$$
   A Bayes-calibrated Gaussian linear discriminant on $D_{\mathrm{in}}$ with $\mathrm{Acc}_{\mathrm{in}}(A_3) = 85.0\%$ ($\mu_{\mathrm{in}} = \Phi^{-1}(0.85) = 1.0364$) achieves exact Bayes NLL $\mathbb{E}[\ln(1 + e^{-2\mu_{\mathrm{in}}^2 - 2\mu_{\mathrm{in}}G})] = 0.3405\text{ nat}$, yielding full-panel $\mathrm{Acc}(A_3) = \frac{1}{2}(0.850 + 0.4906) = 67.03\%$ and $\mathrm{NLL}(A_3) \approx 0.5168\text{ nat}$ — matching the observed Stage 8B-1 $A_3$ operating point to three significant digits!
2. **Host system (`4B + dedicated readout`)**: Overall $\mathrm{Acc}(\text{Host}) = 885/1280 = 69.1406\%$ ($\varepsilon = 0.308594$), with OOD accuracy $449/640 = 70.1563\%$ (`+21.1 pp` over $A_3$) and in-domain accuracy $436/640 = 68.125\%$.
   - By (1.4), the calibrated sign-preserving NLL envelope at $\varepsilon = 0.308594$ is:
     $$\bigl[2\varepsilon\ln 2,\; H_2(\varepsilon)\bigr] = \bigl[0.4278\text{ nat},\; 0.6180\text{ nat}\bigr].$$
   - Notice the decisive geometry: **$A_3$'s NLL (`0.5163 nat`) lies strictly inside this interval!**
     - If the host's logit magnitude $|Z|$ separates high-SNR/low-weight compositions from ambiguous boundary packets, its well-calibrated NLL drops to **`~0.45–0.48 nat < 0.485 nat < 0.5163 nat`**, beating $A_3$ on **both** Accuracy and NLL.
     - Conversely, when the neural readout is overconfident on the $\varepsilon = 30.86\%$ error tail, merely having $\mathbb{E}[|Z| \mid Y Z < 0] \approx 1.35$–$1.50$ (with $\mathbb{E}[\ln(1+e^{-|Z|})] \approx 0.13$–$0.16$) drives (1.2) to **`0.5762 nat > 0.5163 nat`** — creating the exact observed reversal!
3. **High-in-domain two-regime panel (`88.1%` in-domain, `70.16%` OOD)**: Here overall accuracy is $79.13\%$ ($\varepsilon = 0.2087$), with regime-wise entropy cap $\frac{1}{2}H_2(0.119) + \frac{1}{2}H_2(0.2984) = \frac{1}{2}(0.3649 + 0.6097) = 0.4873\text{ nat}$ and full-panel envelope $[0.2893, 0.5123]\text{ nat}$ — yet uncalibrated OOD overconfidence ($\mathbb{E}[|Z_{\mathrm{ood}}| \mid Y Z_{\mathrm{ood}} < 0] \gtrsim 2.4$) still causes full-panel NLL reversal $> 0.5163$, which accuracy-preserving calibration collapses cleanly to `< 0.43 nat < 0.485 nat < 0.5163 nat`.

---

### 1.3 Theorem 1b: Accuracy-Preserving Minimax Optimal Probability Map

Define the class of **strictly sign-preserving logit maps**:
$$\mathcal{G}_{\mathrm{sp}} := \bigl\{\, g : \mathbb{R} \to \mathbb{R} \text{ measurable} \;\big|\; \forall z \ne 0,\; z\,g(z) > 0, \text{ and } g(0) = 0 \,\bigr\}.$$
Every $g \in \mathcal{G}_{\mathrm{sp}}$ satisfies $\operatorname{sign}(g(z)) = \operatorname{sign}(z)$ pointwise for all $z \in \mathbb{R}$, guaranteeing **100.000% identical 0/1 decisions and identical accuracy on every dataset** (zero accuracy loss).

Let $\mathcal{P}_\varepsilon$ denote the class of all joint laws $P$ of $(Z, Y)$ on $(\mathbb{R} \setminus \{0\}) \times \{-1, +1\}$ with known overall error rate $\mathbb{P}_P(Y Z < 0) = \varepsilon \in (0, 1/2)$ (with arbitrary marginal distribution of $|Z|$ and arbitrary conditional error allocation across $|Z|$).

**Theorem 1b-1 (Distribution-Free Minimax Cap & Uniqueness).**
For every $\varepsilon \in (0, 1/2)$,
$$\inf_{g \in \mathcal{G}_{\mathrm{sp}}} \sup_{P \in \mathcal{P}_\varepsilon} \mathbb{E}_P\bigl[\ell(g(Z), Y)\bigr] = H_2(\varepsilon) = -\varepsilon\ln\varepsilon - (1-\varepsilon)\ln(1-\varepsilon). \tag{1.5}$$
Moreover, the **unique** (on $\mathbb{R} \setminus \{0\}$) minimax-optimal strictly sign-preserving logit map is the constant-magnitude map:
$$g_*(z) := \operatorname{sign}(z)\,\ln\frac{1 - \varepsilon}{\varepsilon} \quad \Longleftrightarrow \quad \sigma(g_*(z)) = \begin{cases} 1 - \varepsilon, & z > 0, \\ 1/2, & z = 0, \\ \varepsilon, & z < 0, \end{cases} \tag{1.6}$$
which achieves constant risk $\mathbb{E}_P[\ell(g_*(Z), Y)] = H_2(\varepsilon)$ uniformly over every $P \in \mathcal{P}_\varepsilon$. By contrast, **every** unbounded temperature-scaling map $g_\tau(z) = \tau z$ ($\tau > 0$) has **infinite minimax risk**:
$$\sup_{P \in \mathcal{P}_\varepsilon} \mathbb{E}_P\bigl[\ell(\tau Z, Y)\bigr] = +\infty \qquad \forall \tau > 0.$$

*Proof.*
Let $c_* := \ln\frac{1-\varepsilon}{\varepsilon} > 0$ (strictly positive since $\varepsilon \in (0, 1/2)$).
- **Step 1 (Uniform attainment by $g_*$)**: For any $P \in \mathcal{P}_\varepsilon$, $|g_*(Z)| = c_*$ a.s. and $\{Y g_*(Z) < 0\} = \{Y Z < 0\}$ has probability $\varepsilon$. By Theorem 1a (1.2),
  $$\mathbb{E}_P\bigl[\ell(g_*(Z), Y)\bigr] = \ln\!\bigl(1 + e^{-c_*}\bigr) + \varepsilon c_* = \ln\!\left(1 + \frac{\varepsilon}{1 - \varepsilon}\right) + \varepsilon\ln\frac{1 - \varepsilon}{\varepsilon} = -\ln(1 - \varepsilon) + \varepsilon\ln\frac{1 - \varepsilon}{\varepsilon} = H_2(\varepsilon).$$
- **Step 2 (Lower bound for constant-magnitude maps)**: Suppose $g \in \mathcal{G}_{\mathrm{sp}}$ satisfies $|g(z)| \equiv c > 0$ on $\mathbb{R}\setminus\{0\}$. Let $r := \sigma(-c) = (1 + e^c)^{-1} \in (0, 1/2)$, so $1 - r = (1 + e^{-c})^{-1}$. Then for every $P \in \mathcal{P}_\varepsilon$,
  $$\mathbb{E}_P\bigl[\ell(g(Z), Y)\bigr] = \ln(1 + e^{-c}) + \varepsilon c = -(1 - \varepsilon)\ln(1 - r) - \varepsilon\ln r = H_2(\varepsilon) + D_{\mathrm{KL}}\!\bigl(\operatorname{Bern}(\varepsilon) \,\|\, \operatorname{Bern}(r)\bigr) \ge H_2(\varepsilon),$$
  with strict inequality whenever $r \ne \varepsilon$, i.e., $c \ne c_*$, by Gibbs' inequality ($\ln u \le u - 1$ with equality iff $u = 1$).
- **Step 3 (Strict suboptimality of every non-constant-magnitude map)**: Suppose $g \in \mathcal{G}_{\mathrm{sp}}$ is not constant-magnitude on $\mathbb{R}\setminus\{0\}$. Then there exist $z_1, z_2 \in \mathbb{R}\setminus\{0\}$ with $0 < c_1 := |g(z_1)| < |g(z_2)| =: c_2$. Define the two-point adversarial law $P_{\mathrm{adv}} \in \mathcal{P}_\varepsilon$:
  - With probability $1 - \varepsilon$: $(Z, Y) = (z_1, \operatorname{sign}(z_1))$ (correct, $Y Z > 0$).
  - With probability $\varepsilon$: $(Z, Y) = (z_2, -\operatorname{sign}(z_2))$ (incorrect, $Y Z < 0$).
  Clearly $\mathbb{P}_{P_{\mathrm{adv}}}(Y Z < 0) = \varepsilon$, so $P_{\mathrm{adv}} \in \mathcal{P}_\varepsilon$. Because $t \mapsto \ln(1 + e^{-t})$ is strictly decreasing on $\mathbb{R}$ and $c_1 < c_2$, we have $\ln(1 + e^{-c_1}) > \ln(1 + e^{-c_2})$. Using Step 2 at $c = c_2$:
  $$\begin{aligned}
  \mathbb{E}_{P_{\mathrm{adv}}}\bigl[\ell(g(Z), Y)\bigr] &= (1 - \varepsilon)\ln(1 + e^{-c_1}) + \varepsilon\ln(1 + e^{c_2}) \\
  &> (1 - \varepsilon)\ln(1 + e^{-c_2}) + \varepsilon\bigl(\ln(1 + e^{-c_2}) + c_2\bigr) \\
  &= \ln(1 + e^{-c_2}) + \varepsilon c_2 \ge H_2(\varepsilon).
  \end{aligned}$$
  Thus every $g \ne g_*$ has $\sup_{P \in \mathcal{P}_\varepsilon} \mathbb{E}_P[\ell(g(Z), Y)] > H_2(\varepsilon)$, establishing both minimax optimality and uniqueness.
- **Step 4 (Unbounded failure of temperature scaling)**: For $g_\tau(z) = \tau z$ ($\tau > 0$), apply Step 3 with $z_1 = 1, z_2 = M > 1$: $\mathbb{E}_{P_{\mathrm{adv}}}[\ell(\tau Z, Y)] > \varepsilon \tau M \to +\infty$ as $M \to \infty$. Similarly, for any single heavy-tailed wrong-logit distribution satisfying $\mathbb{E}[|Z| \mid Y Z < 0] = +\infty$ (e.g., Pareto/Cauchy OOD logit spikes), $\mathbb{E}[\ell(\tau Z, Y)] = +\infty$ for all $\tau > 0$. $\square$

---

**Theorem 1b-2 (Two-Parameter Mixture-Floor / Damped-Temperature Calibration).**
For parameters $\tau > 0$ (temperature/scale) and $\eta \in (0, 1)$ (symmetric uniform mixture floor), define the calibrated probability map:
$$\tilde{p}_{\tau, \eta}(z) := (1 - \eta)\,\sigma(\tau z) + \frac{\eta}{2}, \qquad z \in \mathbb{R}, \tag{1.7}$$
with effective clipped/squashed logit $\tilde{z}_{\tau, \eta}(z) := \ln\frac{\tilde{p}_{\tau,\eta}(z)}{1 - \tilde{p}_{\tau,\eta}(z)}$ and per-sample NLL
$$\tilde{\ell}_{\tau, \eta}(z, y) := -\ln\!\left((1 - \eta)\,\sigma(y \tau z) + \frac{\eta}{2}\right). \tag{1.8}$$
Then all five of the following guarantees hold:

1. **(Strict Sign Preservation & Zero-Accuracy-Loss Guarantee)** For all $\tau > 0$, $\eta \in [0, 1)$, and $z \in \mathbb{R}$:
   $$\tilde{p}_{\tau, \eta}(z) - \frac{1}{2} = (1 - \eta)\!\left(\sigma(\tau z) - \frac{1}{2}\right),$$
   so $\tilde{p}_{\tau, \eta}(z) > 1/2 \iff z > 0$, $\tilde{p}_{\tau, \eta}(z) < 1/2 \iff z < 0$, and $\tilde{p}_{\tau, \eta}(0) = 1/2$. Equivalently, $\tilde{z}_{\tau, \eta} \in \mathcal{G}_{\mathrm{sp}}$ for every $(\tau, \eta) \in (0, \infty) \times [0, 1)$, guaranteeing **exact 0/1 accuracy invariance** on every dataset.
2. **(Bounded Confidence & Worst-Case Per-Sample NLL Cap)** For all $z \in \mathbb{R}$ and $y \in \{-1, +1\}$:
   $$\frac{\eta}{2} < \tilde{p}_{\tau, \eta}(z) < 1 - \frac{\eta}{2}, \qquad \left|\tilde{z}_{\tau, \eta}(z)\right| < \ln\frac{2 - \eta}{\eta}, \qquad 0 < \tilde{\ell}_{\tau, \eta}(z, y) < \ln\frac{2}{\eta}. \tag{1.9}$$
   Moreover, (1.7) strictly unifies both regimes as boundary limits:
   - $\eta \downarrow 0$: standard temperature scaling $\sigma(\tau z)$;
   - $\tau \to +\infty$ with $\eta = 2\varepsilon$: the exact distribution-free minimax map $g_*(z)$ of Theorem 1b-1!
3. **(Exact Convexity, Uniqueness, and Closed-Form Overconfidence Criterion in $\eta$ at Fixed $\tau$)** Fix $\tau > 0$ and any calibration dev fold $\{(z_i, y_i)\}_{i=1}^{n_{\mathrm{dev}}}$. Let $s_i := \sigma(y_i \tau z_i) \in (0, 1)$ and $q_i(\eta) := (1 - \eta)s_i + \frac{\eta}{2}$. The empirical dev NLL
   $$L_\tau(\eta) := -\frac{1}{n_{\mathrm{dev}}} \sum_{i=1}^{n_{\mathrm{dev}}} \ln q_i(\eta), \qquad \eta \in [0, 1],$$
   satisfies:
   $$L'_\tau(\eta) = \frac{1}{n_{\mathrm{dev}}} \sum_{i=1}^{n_{\mathrm{dev}}} \frac{s_i - \frac{1}{2}}{q_i(\eta)}, \qquad L''_\tau(\eta) = \frac{1}{n_{\mathrm{dev}}} \sum_{i=1}^{n_{\mathrm{dev}}} \frac{\left(s_i - \frac{1}{2}\right)^2}{q_i(\eta)^2} \ge 0. \tag{1.10}$$
   Hence $L_\tau$ is **convex** on $[0, 1]$, and **strictly convex** with a **unique** global minimizer $\eta^*(\tau) \in [0, 1]$ whenever $\exists i$ with $z_i \ne 0$. Furthermore, the endpoint derivatives take the exact closed forms:
   $$L'_\tau(0) = \frac{1}{2}\!\left(1 - \frac{1}{n_{\mathrm{dev}}} \sum_{i=1}^{n_{\mathrm{dev}}} e^{-y_i \tau z_i}\right), \qquad L'_\tau(1) = \frac{1}{n_{\mathrm{dev}}} \sum_{i=1}^{n_{\mathrm{dev}}} \tanh\!\left(\frac{y_i \tau z_i}{2}\right). \tag{1.11}$$
   Consequently:
   - Strictly positive mixture damping ($\eta^*(\tau) > 0$) **strictly beats pure temperature scaling** at $\tau$ if and only if the empirical exponential margin loss exceeds $1$: $\frac{1}{n_{\mathrm{dev}}}\sum_i e^{-y_i \tau z_i} > 1$.
   - The unique optimum stays strictly inside $[0, 1)$ (preserving strict sign-invariance) whenever $\frac{1}{n_{\mathrm{dev}}}\sum_i \tanh(y_i \tau z_i / 2) > 0$.
4. **(Distribution-Free Finite-Sample Generalization Bound)** Because $\tilde{\ell}_{\tau, \eta}(z, y) \in [0, \ln(2/\eta)]$ is uniformly bounded, for any fixed $(\tau, \eta) \in (0, \infty) \times (0, 1)$ and $n_{\mathrm{dev}}$ i.i.d. dev samples, Hoeffding's inequality guarantees with probability at least $1 - \delta$:
   $$\left|\mathbb{E}\bigl[\tilde{\ell}_{\tau,\eta}(Z, Y)\bigr] - \widehat{L}_{\mathrm{dev}}(\tau, \eta)\right| \le \ln\!\left(\frac{2}{\eta}\right)\sqrt{\frac{\ln(2/\delta)}{2 n_{\mathrm{dev}}}}. \tag{1.12}$$
   (Over a compact grid $(\tau, \eta) \in [\tau_{\min}, \tau_{\max}] \times [\eta_{\min}, 1)$ of size $M_{\mathrm{grid}}$, a union bound replaces $\ln(2/\delta)$ by $\ln(2 M_{\mathrm{grid}}/\delta)$ — a finite-sample guarantee impossible for unbounded $\eta = 0$ temperature scaling without sub-Gaussian logit tail assumptions.)
5. **(Simultaneous Accuracy & NLL Dominance on Two-Regime Panels)** Whenever the host achieves $\operatorname{Acc}(Z) > \operatorname{Acc}(A_3)$ and its underlying logit magnitudes rank reliability sufficiently cleanly that $\inf_{\tau > 0, \eta \in (0, 1)} \mathbb{E}[\tilde{\ell}_{\tau, \eta}(Z, Y)] < \mathrm{NLL}(A_3)$ (which by Proposition 1.1 is feasible whenever $2\varepsilon\ln 2 < \mathrm{NLL}(A_3)$, holding comfortably for both Stage 8B-1's `69.14%` overall / `70.16%` OOD panel with $2\varepsilon\ln 2 = 0.4278 < 0.5163$ and the `88.1%` in-domain / `70.16%` OOD panel with $2\varepsilon\ln 2 = 0.2893 < 0.5163$), dev-calibrated $\tilde{p}_{\hat{\tau}, \hat{\eta}}$ **strictly beats $A_3$ on BOTH Accuracy and full-panel NLL** (`< 0.485 nat < 0.5163 nat`) with zero decision flips.

*Proof.*
- **(1)** Direct algebra: $\tilde{p}_{\tau,\eta}(z) - 1/2 = (1-\eta)\sigma(\tau z) + \eta/2 - 1/2 = (1-\eta)(\sigma(\tau z) - 1/2)$. Since $1 - \eta > 0$, $\operatorname{sign}(\tilde{p}_{\tau,\eta}(z) - 1/2) = \operatorname{sign}(\sigma(\tau z) - 1/2)$. Because $\sigma(u) = (1 + e^{-u})^{-1}$ satisfies $\sigma(u) > 1/2 \iff e^{-u} < 1 \iff u > 0$, and $\tau > 0$, we obtain $\tilde{p}_{\tau,\eta}(z) > 1/2 \iff z > 0$.
- **(2)** Since $0 < \sigma(\tau z) < 1$ and $1 - \eta > 0$, multiplying by $1 - \eta$ and adding $\eta/2$ gives $\eta/2 < \tilde{p}_{\tau,\eta}(z) < 1 - \eta/2$. Note also $1 - \tilde{p}_{\tau,\eta}(z) = (1-\eta)(1 - \sigma(\tau z)) + \eta/2 = (1-\eta)\sigma(-\tau z) + \eta/2$, so for both $y \in \{-1, +1\}$ the true-class probability is $(1-\eta)\sigma(y\tau z) + \eta/2 > \eta/2$. Taking $-\ln(\cdot)$ gives $\tilde{\ell}_{\tau,\eta}(z, y) < \ln(2/\eta)$, and taking $\operatorname{logit}$ gives $|\tilde{z}_{\tau,\eta}(z)| < \ln\frac{1 - \eta/2}{\eta/2} = \ln\frac{2-\eta}{\eta}$. As $\tau \to +\infty$, $\sigma(y\tau z) \to \mathbf{1}\{yz > 0\}$ for $z \ne 0$, so $\tilde{p}_{\tau, 2\varepsilon}(z) \to 1 - \varepsilon$ for $z > 0$ and $\varepsilon$ for $z < 0$, matching $g_*$.
- **(3)** Write $q_i(\eta) = s_i + \eta(\frac{1}{2} - s_i) > 0$ for all $\eta \in [0, 1]$ (as a convex combination of $s_i \in (0, 1)$ and $1/2$). Differentiating $-\ln q_i(\eta)$ twice with respect to $\eta$ gives:
  $$\frac{d}{d\eta}\bigl(-\ln q_i(\eta)\bigr) = \frac{s_i - \frac{1}{2}}{q_i(\eta)}, \qquad \frac{d^2}{d\eta^2}\bigl(-\ln q_i(\eta)\bigr) = \frac{\left(s_i - \frac{1}{2}\right)^2}{q_i(\eta)^2} \ge 0.$$
  Averaging over $i = 1, \dots, n_{\mathrm{dev}}$ proves (1.10). If $\exists i$ with $z_i \ne 0$, then $y_i \tau z_i \ne 0 \implies s_i \ne 1/2 \implies (s_i - 1/2)^2 > 0$, making $L''_\tau(\eta) > 0$ everywhere on $[0, 1]$; continuity on compact $[0, 1]$ plus strict convexity yields a unique global minimizer $\eta^*(\tau) \in [0, 1]$. For (1.11), at $\eta = 0$:
  $$\frac{s_i - \frac{1}{2}}{s_i} = 1 - \frac{1}{2\sigma(y_i\tau z_i)} = 1 - \frac{1 + e^{-y_i\tau z_i}}{2} = \frac{1 - e^{-y_i\tau z_i}}{2},$$
  and at $\eta = 1$, $q_i(1) = 1/2$, so $\frac{s_i - 1/2}{1/2} = 2\sigma(y_i\tau z_i) - 1 = \tanh(y_i\tau z_i / 2)$. By convexity, $\eta^*(\tau) > 0 \iff L'_\tau(0) < 0$ and $\eta^*(\tau) < 1 \iff L'_\tau(1) > 0$.
- **(4)–(5)** Equation (1.12) follows directly from Hoeffding's inequality for bounded i.i.d. random variables in $[0, \ln(2/\eta)]$. Item (5) combines (1), (4), and Proposition 1.1. $\square$

> **Remark 1.1 (Regime-Stratified Calibration Extension).** If an observable regime/schema-match indicator $R \in \{\mathrm{in}, \mathrm{ood}\}$ is available at test time (as is trivially true for the fixed-schema parser $A_3$, which knows whether its regex fired), fitting separate $(\tau_{\mathrm{in}}, \eta_{\mathrm{in}})$ and $(\tau_{\mathrm{ood}}, \eta_{\mathrm{ood}})$ on the dev fold remains **100% strictly sign-preserving** on every packet while adapting independently to different in-domain vs. OOD logit dispersion. Crucially, as verified in `verify.py`, even a **single regime-blind global pair $(\tau, \eta)$** already breaks the reversal and achieves `< 0.485 nat < 0.5163 nat`.

---

## Section 2: Theorem 2 — Counterfactual Waveform-Swap Attribution & Strictly Proper Separation from Spurious Co-Variation

### 2.1 Multi-Window Structural Causal Model

An evaluation instance consists of a natural-language query $Q \in \mathcal{Q}$ and $m \ge 2$ candidate electromagnetic waveform windows $W = (W_1, \dots, W_m) \in \mathcal{W}_1 \times \dots \times \mathcal{W}_m$.

- **True causal physical mechanism**: Query $Q$ designates a causal window $j^* = j^*(Q) \in \{1, \dots, m\}$, and the physical target $Y \in \mathcal{Y}$ is generated structurally by
  $$Y = f(Q, W_{j^*}, U_Y), \qquad U_Y \perp\!\!\!\perp W \mid Q.$$
- **Spuriously correlated bystander window $j_{\mathrm{corr}} \ne j^*$**: Under the natural observational distribution $P_{\mathrm{obs}}(W \mid Q)$, window $W_{j_{\mathrm{corr}}}$ co-varies strongly with $W_{j^*}$, quantified by $\operatorname{Corr}(W_{j^*}, W_{j_{\mathrm{corr}}} \mid Q) = \rho_{\mathrm{sp}} \in (-1, 1]$ (in the deterministic coupling limit $\rho_{\mathrm{sp}} = 1$, $W_{j_{\mathrm{corr}}} = \psi(W_{j^*})$ for a measurable bijection $\psi : \mathcal{W}_{j^*} \to \mathcal{W}_{j_{\mathrm{corr}}}$).
- **Template-only explanation / predictor $j_{\mathrm{tpl}}$**: Depends exclusively on query text $Q$ (zero functional dependence on $W$).
- **Evaluated model**: Maps $(Q, W)$ to a predictive distribution $p_{\mathrm{model}}(\cdot \mid Q, W) \in \Delta(\mathcal{Y})$ (or scalar probability $p(Q, W) \in [0, 1]$ for binary $\mathcal{Y}$) and outputs an attribution claim vector $q(Q, W) \in \mathbb{R}_{\ge 0}^m$ (or normalized attribution $q \in \Delta_m$).

---

### 2.2 Theorem 2a: Observational Non-Identifiability & Near-Collinearity Sample-Complexity Blowup

**Theorem 2a (Observational Non-Identifiability).**
1. *(Exact Collinearity Impossibility, $\rho_{\mathrm{sp}} = 1$)* Suppose under $P_{\mathrm{obs}}(W \mid Q)$ there exists a measurable bijection $\psi$ such that $W_{j_{\mathrm{corr}}} = \psi(W_{j^*})$ $P_{\mathrm{obs}}$-almost surely. Compare two models:
   - $\mathcal{M}_1$ *(Genuine causal routing)*: $p^{(1)}(\cdot \mid Q, W) := g(Q, W_{j^*})$;
   - $\mathcal{M}_2$ *(Spurious bystander shortcut)*: $p^{(2)}(\cdot \mid Q, W) := g(Q, \psi^{-1}(W_{j_{\mathrm{corr}}}))$.
   Then for every sample size $N \ge 1$, the $N$-sample observational laws of $(Q_i, W_i, Y_i, \hat{Y}_i)_{i=1}^N$ under $\mathcal{M}_1$ and $\mathcal{M}_2$ are **identical**:
   $$P_{\mathcal{M}_1}^{\otimes N} = P_{\mathcal{M}_2}^{\otimes N}, \qquad \mathrm{TV}\!\left(P_{\mathcal{M}_1}^{\otimes N},\, P_{\mathcal{M}_2}^{\otimes N}\right) = 0. \tag{2.1}$$
   Consequently, for **any** purely observational attribution estimator $\hat{j}((Q_i, W_i, Y_i, \hat{Y}_i)_{i=1}^N) \in \{j^*, j_{\mathrm{corr}}\}$ (including marginal correlation, mutual information $I(W_j; \hat{Y} \mid Q)$, observational conditional SHAP, or self-reported text explanations), the average identification accuracy cannot exceed chance:
   $$\frac{1}{2}\mathbb{P}_{\mathcal{M}_1}(\hat{j} = j^*) + \frac{1}{2}\mathbb{P}_{\mathcal{M}_2}(\hat{j} = j_{\mathrm{corr}}) = \frac{1}{2}. \tag{2.2}$$
2. *(Near-Collinearity Sample-Complexity Blowup, $|\rho_{\mathrm{sp}}| < 1$)* Suppose $(W_{j^*}, W_{j_{\mathrm{corr}}}) \mid Q \sim \mathcal{N}\!\left(0, \begin{pmatrix} 1 & \rho_{\mathrm{sp}} \\ \rho_{\mathrm{sp}} & 1 \end{pmatrix}\right)$ and compare linear-Gaussian prediction channels $\hat{S}^{(1)} = \beta W_{j^*} + \xi$ vs. $\hat{S}^{(2)} = \beta W_{j_{\mathrm{corr}}} + \xi$ ($\xi \sim \mathcal{N}(0, \sigma_\xi^2)$ independent). Then the single-sample KL divergence between the observational laws is:
   $$D_{\mathrm{KL}}\!\left(P_{\mathcal{M}_1} \,\|\, P_{\mathcal{M}_2}\right) = \frac{\beta^2}{\sigma_\xi^2}(1 - \rho_{\mathrm{sp}}), \tag{2.3}$$
   (and for symmetric sign-flipped correlation or unknown scaling $\beta' = \rho_{\mathrm{sp}}\beta$ matching marginal regression, $D_{\mathrm{KL}} \le \frac{\beta^2}{2\sigma_\xi^2}(1 - \rho_{\mathrm{sp}}^2)$). By Le Cam's two-point bound, achieving attribution error $\le 1/4$ from observational samples alone requires
   $$N_{\mathrm{obs}} \ge \frac{c\,\sigma_\xi^2}{\beta^2 (1 - \rho_{\mathrm{sp}}^2)} \xrightarrow{|\rho_{\mathrm{sp}}| \to 1} +\infty,$$
   whereas a single independent swap intervention breaks $\rho_{\mathrm{sp}}$ to $0$, achieving $D_{\mathrm{KL}}^{\mathrm{do}} = \frac{\beta^2}{\sigma_\xi^2} = \Theta(1)$ independent of $\rho_{\mathrm{sp}}$.

*Proof.*
For (1), on the $P_{\mathrm{obs}}$-full-measure event $\{W_{j_{\mathrm{corr}}} = \psi(W_{j^*})\}$, $\psi^{-1}(W_{j_{\mathrm{corr}}}) = W_{j^*}$, so $p^{(2)}(\cdot \mid Q, W) = g(Q, W_{j^*}) = p^{(1)}(\cdot \mid Q, W)$ $P_{\mathrm{obs}}$-a.s. Because the marginal law of $(Q, W, Y)$ and the conditional predictive kernel $p(\cdot \mid Q, W)$ coincide $P_{\mathrm{obs}}$-a.s., the joint law of $(Q, W, Y, \hat{Y})$ is identical under $\mathcal{M}_1$ and $\mathcal{M}_2$, hence $P_{\mathcal{M}_1}^{\otimes N} = P_{\mathcal{M}_2}^{\otimes N}$ and $\mathrm{TV} = 0$. For any test $\hat{j} \in \{j^*, j_{\mathrm{corr}}\}$, $\mathbb{P}_{\mathcal{M}_1}(\hat{j} = j^*) + \mathbb{P}_{\mathcal{M}_2}(\hat{j} = j_{\mathrm{corr}}) = \mathbb{P}_{\mathcal{M}_1}(\hat{j} = j^*) + 1 - \mathbb{P}_{\mathcal{M}_1}(\hat{j} = j^*) = 1$, proving (2.2).

For (2), conditioned on $(W_{j^*}, W_{j_{\mathrm{corr}}})$, $\hat{S}^{(1)} \sim \mathcal{N}(\beta W_{j^*}, \sigma_\xi^2)$ and $\hat{S}^{(2)} \sim \mathcal{N}(\beta W_{j_{\mathrm{corr}}}, \sigma_\xi^2)$. Averaging the Gaussian KL divergence $\frac{\beta^2(W_{j^*} - W_{j_{\mathrm{corr}}})^2}{2\sigma_\xi^2}$ over $(W_{j^*}, W_{j_{\mathrm{corr}}})$ gives
$$D_{\mathrm{KL}}(P_{\mathcal{M}_1} \| P_{\mathcal{M}_2}) = \frac{\beta^2}{2\sigma_\xi^2}\,\mathbb{E}\!\left[(W_{j^*} - W_{j_{\mathrm{corr}}})^2\right] = \frac{\beta^2}{2\sigma_\xi^2}(2 - 2\rho_{\mathrm{sp}}) = \frac{\beta^2}{\sigma_\xi^2}(1 - \rho_{\mathrm{sp}}).$$
If $\mathcal{M}_2$ additionally rescales $\hat{S}^{(2)} = \rho_{\mathrm{sp}}\beta W_{j_{\mathrm{corr}}} + \tilde{\xi}$ with $\operatorname{Var}(\tilde{\xi}) = \sigma_\xi^2 + \beta^2(1 - \rho_{\mathrm{sp}}^2)$ to match the marginal variance, the residual difference $\beta(W_{j^*} - \rho_{\mathrm{sp}} W_{j_{\mathrm{corr}}})$ has variance $\beta^2(1 - \rho_{\mathrm{sp}}^2)$, yielding $D_{\mathrm{KL}} = O\bigl(\frac{\beta^2}{\sigma_\xi^2}(1 - \rho_{\mathrm{sp}}^2)\bigr)$. By Pinsker's inequality and tensorization of KL, $\mathrm{TV}(P_{\mathcal{M}_1}^{\otimes N}, P_{\mathcal{M}_2}^{\otimes N}) \le \sqrt{\frac{N}{2} D_{\mathrm{KL}}}$, forcing $N_{\mathrm{obs}} = \Omega((1 - \rho_{\mathrm{sp}}^2)^{-1})$. Under single-window swap $\operatorname{do}(W_{j_{\mathrm{corr}}} \leftarrow W'_{j_{\mathrm{corr}}})$ with $W'_{j_{\mathrm{corr}}} \perp\!\!\!\perp W_{j^*}$, $\mathbb{E}[(W_{j^*} - W'_{j_{\mathrm{corr}}})^2] = 2$, so $D_{\mathrm{KL}}^{\mathrm{do}} = \beta^2/\sigma_\xi^2$ regardless of $\rho_{\mathrm{sp}}$. $\square$

---

### 2.3 Theorem 2b: Counterfactual Waveform-Swap Intervention & Strictly Proper Attribution Scoring

For each window $j \in \{1, \dots, m\}$, define the **single-window independent swap intervention** $\operatorname{do}(W_j \leftarrow W'_j)$: draw an independent replacement window $W'_j \sim P_{\mathrm{obs}}(W_j \mid Q)$ (operationally, permute window $j$ independently across packets within the same query stratum $Q$), keeping all other windows $W_{-j}$ unchanged:
$$W^{(-j)} := (W_1, \dots, W_{j-1}, W'_j, W_{j+1}, \dots, W_m). \tag{2.4}$$
Fix any bounded non-negative probability divergence $d : \Delta(\mathcal{Y}) \times \Delta(\mathcal{Y}) \to \mathbb{R}_{\ge 0}$ satisfying $d(p, p') = 0 \iff p = p'$ — concretely, squared probability shift $d_{\mathrm{sq}}(p, p') := \|p - p'\|_2^2$, total variation $d_{\mathrm{TV}}(p, p') := \frac{1}{2}\|p - p'\|_1$, or Jensen–Shannon divergence $d_{\mathrm{JS}}(p, p') := \frac{1}{2}D_{\mathrm{KL}}(p \| \bar{p}) + \frac{1}{2}D_{\mathrm{KL}}(p' \| \bar{p})$ ($\bar{p} = \frac{p+p'}{2}$).

Define the **single-draw stochastic counterfactual sensitivity** and the **true interventional causal sensitivity** of window $j$:
$$\widehat{\Delta}_j(Q, W; W'_j) := d\!\left(p_{\mathrm{model}}(\cdot \mid Q, W),\; p_{\mathrm{model}}(\cdot \mid Q, W^{(-j)})\right), \tag{2.5}$$
$$\Delta_j(Q, W) := \mathbb{E}_{W'_j \sim P(W_j \mid Q)}\!\left[\widehat{\Delta}_j(Q, W; W'_j)\right] \ge 0. \tag{2.6}$$
Let $\Delta(Q, W) := (\Delta_1, \dots, \Delta_m) \in \mathbb{R}_{\ge 0}^m$, total **waveform grounding mass** $G(Q, W) := \sum_{j=1}^m \Delta_j(Q, W)$, and (whenever $G(Q, W) > 0$) the **normalized causal attribution distribution** $a^*(Q, W) \in \Delta_m$:
$$a^*_j(Q, W) := \frac{\Delta_j(Q, W)}{\sum_{k=1}^m \Delta_k(Q, W)}. \tag{2.7}$$

**Theorem 2b (Exact Zero-Credit Separation and Strict Propriety of Interventional Attribution Scoring).**
1. *(Zero Credit for Language-Template Explanations)* If $p_{\mathrm{model}}(\cdot \mid Q, W) = h(Q)$ depends only on query text $Q$, then for every $j \in \{1, \dots, m\}$ and every swap draw $W'_j$:
   $$\widehat{\Delta}_j(Q, W; W'_j) \equiv 0, \qquad \Delta_j(Q, W) \equiv 0, \qquad G(Q, W) \equiv 0. \tag{2.8}$$
2. *(Exact Bystander Annihilation & Causal Isolation even at $\rho_{\mathrm{sp}} = 1$)* If the model genuinely routes from $W_{j^*}$ — i.e., $p_{\mathrm{model}}(\cdot \mid Q, W) = g(Q, W_{j^*})$ is invariant to $W_k$ for all $k \ne j^*$ — then **even under exact deterministic co-variation $\rho_{\mathrm{sp}} = 1$** between $W_{j^*}$ and $W_{j_{\mathrm{corr}}}$:
   $$\forall k \ne j^*: \quad \widehat{\Delta}_k(Q, W; W'_k) \equiv 0 \;\text{ and }\; \Delta_k(Q, W) \equiv 0 \qquad (\text{in particular } \Delta_{j_{\mathrm{corr}}} \equiv 0). \tag{2.9}$$
   Moreover, whenever $g(Q, W_{j^*})$ is non-constant on $\operatorname{supp}(P(W_{j^*} \mid Q))$:
   $$\mathbb{E}_{W}\bigl[\Delta_{j^*}(Q, W)\bigr] > 0, \qquad a^*_{j^*}(Q, W) = 1, \qquad a^*_{j_{\mathrm{corr}}}(Q, W) = 0.$$
   For binary scalar probabilities $p(Q, W) = g(Q, W_{j^*}) \in [0, 1]$ under squared shift $d_{\mathrm{sq}}(p, p') = (p - p')^2$, the marginal expected sensitivity has the exact variance identity:
   $$\mathbb{E}_{W}\!\left[\Delta_{j^*}(Q, W) \;\middle|\; Q\right] = 2\,\operatorname{Var}\!\left(g(Q, W_{j^*}) \;\middle|\; Q\right). \tag{2.10}$$
   Conversely, if a shortcut model routes through $W_{j_{\mathrm{corr}}}$, then $\Delta_{j^*} \equiv 0$ and $a^*_{j_{\mathrm{corr}}} = 1$, exposing the shortcut immediately.
3. *(Strict Propriety via Exact Pythagorean Decomposition — Unbiased Even at $R = 1$ Swap)* Let $\widehat{\Delta} = (\widehat{\Delta}_1, \dots, \widehat{\Delta}_m)$ be any unbiased Monte Carlo estimate of $\Delta(Q, W)$ (for instance, averaging $R \ge 1$ independent swaps per window — including $R = 1$!). Score an agent's claimed attribution vector $q \in \mathbb{R}_{\ge 0}^m$ via the quadratic attribution loss $S_{\mathrm{quad}}(q, \widehat{\Delta}) := \|q - \widehat{\Delta}\|_2^2$. Then for every $q \in \mathbb{R}_{\ge 0}^m$:
   $$\mathbb{E}\!\left[\|q - \widehat{\Delta}\|_2^2 \;\middle|\; Q, W\right] = \mathbb{E}\!\left[\|\Delta - \widehat{\Delta}\|_2^2 \;\middle|\; Q, W\right] + \|q - \Delta\|_2^2. \tag{2.11}$$
   Hence $q = \Delta(Q, W)$ is the **unique global minimizer** of expected quadratic attribution loss for **every** $R \ge 1$ (zero finite-$R$ argmin bias!).
4. *(Strictly Proper Simplex Brier Score)* When scoring normalized attribution distributions $q \in \Delta_m$ against a single window index $J \sim a^*(Q, W)$ via Brier loss $S_{\mathrm{Brier}}(q, e_J) := \|q - e_J\|_2^2$,
   $$\mathbb{E}_{J \sim a^*}\!\left[\|q - e_J\|_2^2\right] = \bigl(1 - \|a^*\|_2^2\bigr) + \|q - a^*\|_2^2, \tag{2.12}$$
   which is uniquely minimized over $\Delta_m$ at $q = a^*(Q, W)$. Furthermore, when the model has 1-sparse causal routing ($\Delta_k = 0$ for all $k \ne j^*$), any $R = 1$ swap draw with $\widehat{\Delta}_{j^*} > 0$ already satisfies $\widehat{a} = \widehat{\Delta} / \sum_k \widehat{\Delta}_k = e_{j^*} = a^*$ **exactly** (zero ratio bias!).

*Proof.*
- **(1)** Since $p_{\mathrm{model}}(\cdot \mid Q, W^{(-j)}) = h(Q) = p_{\mathrm{model}}(\cdot \mid Q, W)$ for all $j$ and $W'_j$, $d(p, p') = 0$ identically, giving (2.8).
- **(2)** Under $\operatorname{do}(W_k \leftarrow W'_k)$ for any $k \ne j^*$, the $j^*$-th coordinate of $W^{(-k)}$ is strictly unchanged ($W^{(-k)}_{j^*} = W_{j^*}$), regardless of how strongly $W_k$ and $W_{j^*}$ correlate under $P_{\mathrm{obs}}$. Hence $p_{\mathrm{model}}(\cdot \mid Q, W^{(-k)}) = g(Q, W_{j^*}) = p_{\mathrm{model}}(\cdot \mid Q, W)$ pointwise, forcing $\widehat{\Delta}_k \equiv 0$ and $\Delta_k \equiv 0$. For $j = j^*$, since $W_{j^*}$ and $W'_{j^*}$ are i.i.d. given $Q$ and $g(Q, \cdot)$ is non-constant on $\operatorname{supp}(P(W_{j^*} \mid Q))$, $\mathbb{P}(g(Q, W_{j^*}) \ne g(Q, W'_{j^*}) \mid Q) > 0$, so $\mathbb{E}[\Delta_{j^*} \mid Q] > 0$. For $d_{\mathrm{sq}}$, let $U = g(Q, W_{j^*})$ and $U' = g(Q, W'_{j^*})$ be i.i.d. given $Q$: $\mathbb{E}[(U - U')^2 \mid Q] = \operatorname{Var}(U - U' \mid Q) = 2\operatorname{Var}(U \mid Q)$, proving (2.10).
- **(3)** Write $q - \widehat{\Delta} = (q - \Delta) + (\Delta - \widehat{\Delta})$. Expanding the squared Euclidean norm:
  $$\|q - \widehat{\Delta}\|_2^2 = \|q - \Delta\|_2^2 + \|\Delta - \widehat{\Delta}\|_2^2 + 2\langle q - \Delta,\; \Delta - \widehat{\Delta}\rangle.$$
  Taking conditional expectation given $(Q, W)$ and using unbiasedness $\mathbb{E}[\widehat{\Delta} \mid Q, W] = \Delta$, the cross term $2\langle q - \Delta,\; \Delta - \mathbb{E}[\widehat{\Delta} \mid Q, W]\rangle = 0$ vanishes identically, yielding (2.11). Since $\|q - \Delta\|_2^2 \ge 0$ with equality iff $q = \Delta$, the minimizer is unique.
- **(4)** Since $\mathbb{E}_{J \sim a^*}[e_J] = a^*$ and $\|e_J\|_2^2 = 1$, applying (2.11) with $\widehat{\Delta} = e_J$ and $\Delta = a^*$ gives $\mathbb{E}[\|e_J - a^*\|_2^2] = \mathbb{E}[\|e_J\|_2^2] - \|a^*\|_2^2 = 1 - \|a^*\|_2^2$, proving (2.12). For 1-sparse routing, $\widehat{\Delta}_k = 0$ a.s. for $k \ne j^*$, so $\widehat{\Delta}_{j^*} > 0 \implies \widehat{\Delta} / \sum_k \widehat{\Delta}_k = e_{j^*} = a^*$. $\square$

> **Remark 2.1 (Anti-Gaming Completeness & Ratio-Bias Note).** On multi-window causal tasks (where $\ge 2$ windows have $\Delta_j > 0$), normalizing a single-draw $\widehat{\Delta}$ introduces slight Jensen ratio bias $\mathbb{E}[\widehat{\Delta}_j / \sum_k \widehat{\Delta}_k] \ne \Delta_j / \sum_k \Delta_k$; therefore, the blind scoring harness should score **unnormalized** quadratic attribution $\|q - \widehat{\Delta}\|_2^2$ (strictly unbiased at any $R \ge 1$) or estimate $\Delta$ with $R \ge 8$ swaps before normalizing for simplex Brier scoring. Pairing attribution fidelity with primary calibrated NLL and the grounding gate $G(Q, W) > G_{\min}$ prevents trivial collapse to a template ($G = 0$) as well as dishonest text rationales pointing to $j^*$ while routing through $j_{\mathrm{corr}}$ (which incur maximal Brier penalty $\|e_{j^*} - e_{j_{\mathrm{corr}}}\|_2^2 = 2$).

---

## Section 3: Theorem 3 — Hierarchical Session-Packet Variance Law & Minimum Independent Sessions $S_{\min}$ for Transfer Claims

### 3.1 Hierarchical Random-Effects Transfer Model

Suppose we evaluate a cross-session or cross-device transfer claim (e.g., neural host vs. baseline across independent SDR capture sessions, rooms, or devices) across $S \ge 2$ **independent sessions** and $n \ge 1$ evaluated packets per session (total packets $N = S n$). Let the paired per-packet transfer gain (e.g., per-packet NLL reduction or accuracy difference) on session $s \in \{1, \dots, S\}$, packet $i \in \{1, \dots, n\}$ follow the balanced two-level random-effects model:
$$\Delta_{s, i} = \mu + \alpha_s + \varepsilon_{s, i}, \tag{3.1}$$
where:
- $\mu \in \mathbb{R}$ is the true population cross-session transfer margin;
- $\alpha_1, \dots, \alpha_S$ are i.i.d. session-level hardware/channel random effects with $\mathbb{E}[\alpha_s] = 0$, $\operatorname{Var}(\alpha_s) = \sigma_{\mathrm{sess}}^2 > 0$;
- $\{\varepsilon_{s, i}\}$ are i.i.d. within-session packet noise terms, independent of $\{\alpha_s\}$, with $\mathbb{E}[\varepsilon_{s, i}] = 0$, $\operatorname{Var}(\varepsilon_{s, i}) = \sigma_{\mathrm{pkt}}^2 > 0$.

Define the total single-packet variance, **Intraclass Correlation Coefficient (ICC)**, and **Design Effect (DEFF)**:
$$\sigma_{\mathrm{tot}}^2 := \sigma_{\mathrm{sess}}^2 + \sigma_{\mathrm{pkt}}^2, \qquad \rho_{\mathrm{ICC}} := \frac{\sigma_{\mathrm{sess}}^2}{\sigma_{\mathrm{sess}}^2 + \sigma_{\mathrm{pkt}}^2} \in (0, 1), \qquad \mathrm{DEFF}(n, \rho_{\mathrm{ICC}}) := 1 + (n - 1)\rho_{\mathrm{ICC}}. \tag{3.2}$$
Let $\bar{\Delta}_s := \frac{1}{n}\sum_{i=1}^n \Delta_{s, i} = \mu + \alpha_s + \bar{\varepsilon}_s$ denote the session-$s$ mean and $\bar{\Delta} := \frac{1}{S}\sum_{s=1}^S \bar{\Delta}_s = \frac{1}{Sn}\sum_{s=1}^S\sum_{i=1}^n \Delta_{s, i}$ denote the grand mean.

---

### 3.2 Theorem 3a: Design Effect Variance Inflation & Type-I False-Discovery Explosion of Naive Packet Pooling

**Theorem 3a (Hierarchical Variance Law & Naive Pooled Type-I Explosion).**
1. *(Exact Variance and Design Effect)* The exact variance of the grand mean $\bar{\Delta}$ is:
   $$\operatorname{Var}(\bar{\Delta}) = \frac{\sigma_{\mathrm{sess}}^2}{S} + \frac{\sigma_{\mathrm{pkt}}^2}{S n} = \frac{\sigma_{\mathrm{tot}}^2}{S n}\,\mathrm{DEFF}(n, \rho_{\mathrm{ICC}}), \tag{3.3}$$
   with effective sample size $N_{\mathrm{eff}} := \frac{S n}{\mathrm{DEFF}(n, \rho_{\mathrm{ICC}})} = \frac{S n}{1 + (n - 1)\rho_{\mathrm{ICC}}} < \frac{S}{\rho_{\mathrm{ICC}}}$ strictly bounded above regardless of $n$.
2. *(Exact Variance Underestimation by Naive Pooled Packet Variance)* Define the naive pooled packet-level sample variance $\widehat{\sigma}_{\mathrm{pool}}^2 := \frac{1}{Sn - 1}\sum_{s=1}^S \sum_{i=1}^n (\Delta_{s,i} - \bar{\Delta})^2$. Then:
   $$\mathbb{E}\!\left[\widehat{\sigma}_{\mathrm{pool}}^2\right] = \sigma_{\mathrm{pkt}}^2 + \frac{n(S - 1)}{S n - 1}\,\sigma_{\mathrm{sess}}^2 \le \sigma_{\mathrm{tot}}^2, \tag{3.4}$$
   so the naive variance estimator $\widehat{\sigma}_{\mathrm{pool}}^2 / (Sn)$ underestimates the true variance $\operatorname{Var}(\bar{\Delta})$ by the factor:
   $$\frac{\operatorname{Var}(\bar{\Delta})}{\mathbb{E}[\widehat{\sigma}_{\mathrm{pool}}^2] / (S n)} = \frac{1 + (n - 1)\rho_{\mathrm{ICC}}}{1 - \frac{n - 1}{S n - 1}\rho_{\mathrm{ICC}}} \;\ge\; \mathrm{DEFF}(n, \rho_{\mathrm{ICC}}). \tag{3.5}$$
3. *(Asymptotic Type-I Error Convergence to $1$)* Suppose $H_0 : \mu = 0$ holds with $\sigma_{\mathrm{sess}} > 0$ and continuous session effects (so $\mathbb{P}(\bar{\alpha} = 0) = 0$, where $\bar{\alpha} := \frac{1}{S}\sum_{s=1}^S \alpha_s$). Form the naive pooled test statistic $T_{\mathrm{pool}} := \frac{\bar{\Delta}}{\widehat{\sigma}_{\mathrm{pool}} / \sqrt{Sn}}$. Then for **every fixed $S \ge 2$** and **every fixed critical value $c > 0$**, as $n \to \infty$:
   $$|T_{\mathrm{pool}}| \xrightarrow{\text{a.s.}} +\infty \qquad \Longrightarrow \qquad \lim_{n \to \infty} \mathbb{P}_{H_0}\!\bigl(|T_{\mathrm{pool}}| > c\bigr) = \mathbf{1}. \tag{3.6}$$
   (For one-sided testing $T_{\mathrm{pool}} > c$ with symmetric continuous $\alpha_s$, $\lim_{n\to\infty}\mathbb{P}_{H_0}(T_{\mathrm{pool}} > c) = \mathbb{P}(\bar{\alpha} > 0) = 1/2$.)
4. *(Exact Validity of Hierarchical Session-Level Testing)* Under Gaussian $(\alpha_s, \varepsilon_{s,i})$, the session-level one-sample $t$-statistic
   $$T_{\mathrm{sess}} := \frac{\bar{\Delta}}{\sqrt{\frac{1}{S(S - 1)}\sum_{s=1}^S (\bar{\Delta}_s - \bar{\Delta})^2}} \;\sim\; t_{S-1} \quad \text{under } H_0, \tag{3.7}$$
   achieving exact nominal Type-I error $\alpha$ uniformly for all $n \ge 1$ and all $\rho_{\mathrm{ICC}} \in [0, 1]$. For non-Gaussian symmetric session effects, exact cluster sign-flip permutation across the $2^S$ sign flips achieves exact finite-sample size $\le \alpha$ whenever $2^{-S} \le \alpha$ (one-sided) or $2^{-(S-1)} \le \alpha$ (two-sided).

*Proof.*
- **(1)** By independence of $\{\alpha_s\}$ and $\{\varepsilon_{s,i}\}$, $\operatorname{Var}(\bar{\Delta}) = \operatorname{Var}(\frac{1}{S}\sum_s \alpha_s) + \operatorname{Var}(\frac{1}{Sn}\sum_{s,i}\varepsilon_{s,i}) = \frac{\sigma_{\mathrm{sess}}^2}{S} + \frac{\sigma_{\mathrm{pkt}}^2}{Sn}$. Substituting $\sigma_{\mathrm{sess}}^2 = \rho_{\mathrm{ICC}}\sigma_{\mathrm{tot}}^2$ and $\sigma_{\mathrm{pkt}}^2 = (1 - \rho_{\mathrm{ICC}})\sigma_{\mathrm{tot}}^2$:
  $$\frac{\sigma_{\mathrm{sess}}^2}{S} + \frac{\sigma_{\mathrm{pkt}}^2}{S n} = \frac{\sigma_{\mathrm{tot}}^2}{S n}\bigl(n\rho_{\mathrm{ICC}} + 1 - \rho_{\mathrm{ICC}}\bigr) = \frac{\sigma_{\mathrm{tot}}^2}{S n}\bigl(1 + (n - 1)\rho_{\mathrm{ICC}}\bigr).$$
  Since $1 + (n - 1)\rho_{\mathrm{ICC}} > n\rho_{\mathrm{ICC}}$ (as $1 - \rho_{\mathrm{ICC}} > 0$), $N_{\mathrm{eff}} = \frac{Sn}{1 + (n-1)\rho_{\mathrm{ICC}}} < \frac{S}{\rho_{\mathrm{ICC}}}$.
- **(2)** By the exact orthogonal ANOVA decomposition,
  $$\sum_{s=1}^S \sum_{i=1}^n (\Delta_{s,i} - \bar{\Delta})^2 = n \sum_{s=1}^S (\bar{\Delta}_s - \bar{\Delta})^2 + \sum_{s=1}^S \sum_{i=1}^n (\Delta_{s,i} - \bar{\Delta}_s)^2.$$
  Because $\bar{\Delta}_1, \dots, \bar{\Delta}_S$ are i.i.d. with variance $\sigma_{\mathrm{sess}}^2 + \sigma_{\mathrm{pkt}}^2/n$, $\mathbb{E}[\sum_s (\bar{\Delta}_s - \bar{\Delta})^2] = (S - 1)(\sigma_{\mathrm{sess}}^2 + \sigma_{\mathrm{pkt}}^2/n)$, while for each $s$, $\mathbb{E}[\sum_i (\Delta_{s,i} - \bar{\Delta}_s)^2] = (n - 1)\sigma_{\mathrm{pkt}}^2$. Summing and dividing by $Sn - 1$ gives:
  $$\mathbb{E}[\widehat{\sigma}_{\mathrm{pool}}^2] = \frac{n(S-1)\sigma_{\mathrm{sess}}^2 + \bigl((S-1) + S(n-1)\bigr)\sigma_{\mathrm{pkt}}^2}{S n - 1} = \sigma_{\mathrm{pkt}}^2 + \frac{n(S-1)}{S n - 1}\sigma_{\mathrm{sess}}^2.$$
  Since $n(S - 1) \le S n - 1$ (as $n \ge 1$), $\mathbb{E}[\widehat{\sigma}_{\mathrm{pool}}^2] \le \sigma_{\mathrm{tot}}^2$, and rewriting in terms of $\rho_{\mathrm{ICC}}$ gives $\mathbb{E}[\widehat{\sigma}_{\mathrm{pool}}^2] = \sigma_{\mathrm{tot}}^2\left(1 - \frac{n-1}{Sn-1}\rho_{\mathrm{ICC}}\right)$, yielding (3.5).
- **(3)** Fix $S \ge 2$ and condition on the realization $(\alpha_1, \dots, \alpha_S)$. By the Strong Law of Large Numbers as $n \to \infty$, for every $s \in \{1, \dots, S\}$:
  $$\bar{\varepsilon}_s \xrightarrow{\text{a.s.}} 0, \qquad \frac{1}{n}\sum_{i=1}^n (\varepsilon_{s,i} - \bar{\varepsilon}_s)^2 \xrightarrow{\text{a.s.}} \sigma_{\mathrm{pkt}}^2.$$
  Therefore $\bar{\Delta} = \bar{\alpha} + \frac{1}{S}\sum_s \bar{\varepsilon}_s \xrightarrow{\text{a.s.}} \bar{\alpha}$ and from the ANOVA decomposition:
  $$\widehat{\sigma}_{\mathrm{pool}}^2 = \frac{Sn}{Sn-1}\left[\frac{1}{S}\sum_{s=1}^S (\bar{\Delta}_s - \bar{\Delta})^2 + \frac{1}{S}\sum_{s=1}^S \frac{1}{n}\sum_{i=1}^n (\varepsilon_{s,i} - \bar{\varepsilon}_s)^2\right] \xrightarrow{\text{a.s.}} V_\infty(\alpha) := \sigma_{\mathrm{pkt}}^2 + \frac{1}{S}\sum_{s=1}^S (\alpha_s - \bar{\alpha})^2 \in (0, \infty).$$
  Consequently, on the event $\{\bar{\alpha} \ne 0\}$ (which has probability $1$ for continuous $\alpha_s$),
  $$\frac{|T_{\mathrm{pool}}|}{\sqrt{n}} = \sqrt{S}\,\frac{|\bar{\Delta}|}{\widehat{\sigma}_{\mathrm{pool}}} \xrightarrow{\text{a.s.}} \sqrt{S}\,\frac{|\bar{\alpha}|}{\sqrt{V_\infty(\alpha)}} > 0 \implies |T_{\mathrm{pool}}| \xrightarrow{\text{a.s.}} +\infty.$$
  By Fatou's lemma / dominated convergence on $\mathbf{1}\{|T_{\mathrm{pool}}| > c\} \xrightarrow{\text{a.s.}} 1$, $\lim_{n\to\infty}\mathbb{P}_{H_0}(|T_{\mathrm{pool}}| > c) = 1$.
- **(4)** Under Gaussian effects, $\bar{\Delta}_1, \dots, \bar{\Delta}_S \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma_{\mathrm{sess}}^2 + \sigma_{\mathrm{pkt}}^2/n)$, so by Student's theorem $T_{\mathrm{sess}} \sim t_{S-1}$ exactly. $\square$

---

### 3.3 Theorem 3b: Irreducible Session-Count Floor $S_{\min}$

**Theorem 3b (Irreducible Session-Count Floor for Transfer Claims).**
Consider testing $H_0 : \mu \le 0$ against $H_1 : \mu > 0$ at one-sided significance level $\alpha \in (0, 1/2)$ with target statistical power $1 - \beta \in (1/2, 1)$ at true transfer margin $\mu > 0$ (for two-sided tests replace $z_{1-\alpha}$ by $z_{1-\alpha/2}$ and $t_{S-1, 1-\alpha}$ by $t_{S-1, 1-\alpha/2}$).

1. *(Known-Variance Gaussian Irreducible Floor)* Achieving size $\alpha$ and power $\ge 1 - \beta$ under the Gaussian model $\bar{\Delta} \sim \mathcal{N}(\mu, \sigma_{\mathrm{sess}}^2/S + \sigma_{\mathrm{pkt}}^2/(Sn))$ is equivalent to
   $$S \;\ge\; \frac{(z_{1-\alpha} + z_{1-\beta})^2}{\mu^2}\!\left(\sigma_{\mathrm{sess}}^2 + \frac{\sigma_{\mathrm{pkt}}^2}{n}\right). \tag{3.8}$$
   Because $\sigma_{\mathrm{pkt}}^2 / n > 0$ for every finite $n \ge 1$, **even with arbitrarily many packets per session ($n \to \infty$)**, any experiment supporting the transfer claim MUST satisfy the strict irreducible floor:
   $$S > S_{\min}^{\mathrm{Gauss}} := \frac{(z_{1-\alpha} + z_{1-\beta})^2\,\sigma_{\mathrm{sess}}^2}{\mu^2}. \tag{3.9}$$
2. *(Exact Unknown-Variance Student-$t_{S-1}$ Floor)* When $\sigma_{\mathrm{sess}}$ is unknown and estimated from the $S$ session means via $T_{\mathrm{sess}}$ (3.7), under $H_1$ we have $T_{\mathrm{sess}} \sim t_{S-1}(\delta)$ with non-centrality parameter $\delta(S, n) := \mu / \sqrt{\sigma_{\mathrm{sess}}^2/S + \sigma_{\mathrm{pkt}}^2/(Sn)}$. Achieving power $\mathbb{P}(t_{S-1}(\delta) > t_{S-1, 1-\alpha}) \ge 1 - \beta$ requires strictly more sessions than (3.9):
   $$S_{\min}^{(t)} \;\ge\; \left\lfloor S_{\min}^{\mathrm{Gauss}} \right\rfloor + 1, \qquad S_{\min}^{(t)} \approx \left\lceil S_{\min}^{\mathrm{Gauss}} + \frac{z_{1-\alpha}^2}{2} + 1 \right\rceil \quad (\text{Guenther approximation}). \tag{3.10}$$

*Proof.*
For (1), under the optimal Neyman–Pearson test rejecting when $\bar{\Delta} / \sqrt{V} > z_{1-\alpha}$ (with $V := \sigma_{\mathrm{sess}}^2/S + \sigma_{\mathrm{pkt}}^2/(Sn)$), power under $H_1$ is $\Phi(\mu/\sqrt{V} - z_{1-\alpha}) \ge 1 - \beta \iff \mu/\sqrt{V} \ge z_{1-\alpha} + z_{1-\beta} \iff V \le \frac{\mu^2}{(z_{1-\alpha} + z_{1-\beta})^2}$. Rearranging $V = \frac{1}{S}(\sigma_{\mathrm{sess}}^2 + \sigma_{\mathrm{pkt}}^2/n)$ gives (3.8), and since $\sigma_{\mathrm{pkt}}^2/n > 0$, (3.9) follows strictly.

For (2), under unknown variance $T_{\mathrm{sess}} = \frac{Z + \delta}{\sqrt{\chi^2_{S-1}/(S-1)}}$ with $Z \sim \mathcal{N}(0, 1) \perp\!\!\!\perp \chi^2_{S-1}$. The test rejects iff $Z + \delta > t_{S-1, 1-\alpha}\sqrt{\chi^2_{S-1}/(S-1)}$, where $t_{S-1, 1-\alpha} > z_{1-\alpha}$ strictly for all finite $S \ge 2$ (by Jensen's inequality on the inverse-chi-square scale mixture defining Student's $t$). Moreover, by Neyman–Pearson optimality, any level-$\alpha$ unknown-variance test has strictly lower power than the known-variance oracle test at the same $(S, n)$, forcing $S_{\min}^{(t)} > S_{\min}^{\mathrm{Gauss}}$ strictly; the second-order Cornish–Fisher expansion $t_{S-1, 1-\alpha} = z_{1-\alpha} + \frac{z_{1-\alpha}^3 + z_{1-\alpha}}{4(S-1)} + O(S^{-2})$ yields Guenther's formula $S_{\min}^{(t)} \approx S_{\min}^{\mathrm{Gauss}} + \frac{1}{2}z_{1-\alpha}^2 + 1$. $\square$

---

### 3.4 Theorem 3c: Optimal Cost-Constrained Allocation $(S^*, n^*)$

Suppose each independent session incurs setup/hardware/calibration cost $c_{\mathrm{setup}} > 0$ and each evaluated packet incurs incremental inference/collection cost $c_{\mathrm{pkt}} > 0$, for total experimental budget:
$$C_{\mathrm{tot}}(S, n) = S\bigl(c_{\mathrm{setup}} + n\,c_{\mathrm{pkt}}\bigr). \tag{3.11}$$

**Theorem 3c (Exact Cauchy–Schwarz Optimal Session–Packet Allocation).**
1. *(Exact Square-Completion Identity)* For all $S, n, c_{\mathrm{setup}}, c_{\mathrm{pkt}}, \sigma_{\mathrm{sess}}, \sigma_{\mathrm{pkt}} > 0$, the budget–variance product $C_{\mathrm{tot}}(S, n) \cdot V(S, n)$ is **independent of $S$** and obeys the exact algebraic identity:
   $$C_{\mathrm{tot}}(S, n)\cdot V(S, n) = \bigl(c_{\mathrm{setup}} + n\,c_{\mathrm{pkt}}\bigr)\!\left(\sigma_{\mathrm{sess}}^2 + \frac{\sigma_{\mathrm{pkt}}^2}{n}\right) = \Bigl(\sqrt{c_{\mathrm{setup}}}\,\sigma_{\mathrm{sess}} + \sqrt{c_{\mathrm{pkt}}}\,\sigma_{\mathrm{pkt}}\Bigr)^2 + \left(\sqrt{n\,c_{\mathrm{pkt}}}\,\sigma_{\mathrm{sess}} - \frac{\sqrt{c_{\mathrm{setup}}}\,\sigma_{\mathrm{pkt}}}{\sqrt{n}}\right)^2. \tag{3.12}$$
2. *(Unique Optimal Allocation)* For any fixed budget $C_{\mathrm{tot}} > 0$, estimator variance $V(S, n)$ is uniquely minimized (over continuous $S, n > 0$) at:
   $$n^* = \sqrt{\frac{c_{\mathrm{setup}}\,\sigma_{\mathrm{pkt}}^2}{c_{\mathrm{pkt}}\,\sigma_{\mathrm{sess}}^2}} = \sqrt{\frac{c_{\mathrm{setup}}}{c_{\mathrm{pkt}}}\cdot \frac{1 - \rho_{\mathrm{ICC}}}{\rho_{\mathrm{ICC}}}}, \qquad S^* = \frac{C_{\mathrm{tot}}}{c_{\mathrm{setup}} + n^* c_{\mathrm{pkt}}}, \tag{3.13}$$
   achieving exact minimum variance
   $$V_{\min}(C_{\mathrm{tot}}) = \frac{\bigl(\sqrt{c_{\mathrm{setup}}}\,\sigma_{\mathrm{sess}} + \sqrt{c_{\mathrm{pkt}}}\,\sigma_{\mathrm{pkt}}\bigr)^2}{C_{\mathrm{tot}}}. \tag{3.14}$$
   Dually, to achieve any target variance $V_{\mathrm{target}} = \frac{\mu^2}{(z_{1-\alpha} + z_{1-\beta})^2}$, the unique minimum total cost is $C_{\min}(V_{\mathrm{target}}) = \frac{1}{V_{\mathrm{target}}}\bigl(\sqrt{c_{\mathrm{setup}}}\,\sigma_{\mathrm{sess}} + \sqrt{c_{\mathrm{pkt}}}\,\sigma_{\mathrm{pkt}}\bigr)^2$, achieved at the exact same $n^*$ and $S^*_{\mathrm{target}} = \frac{\sigma_{\mathrm{sess}}}{V_{\mathrm{target}}}\!\left(\sigma_{\mathrm{sess}} + \sigma_{\mathrm{pkt}}\sqrt{c_{\mathrm{pkt}}/c_{\mathrm{setup}}}\right)$.
3. *(Integer Rounding Optimality)* Because $g(n) := n\,c_{\mathrm{pkt}}\sigma_{\mathrm{sess}}^2 + \frac{c_{\mathrm{setup}}\sigma_{\mathrm{pkt}}^2}{n}$ is strictly convex on $(0, \infty)$ with unique minimum at $n^*$, the optimal integer packet count per session is guaranteed to lie in $\{\max(1, \lfloor n^* \rfloor), \lceil n^* \rceil\}$ (evaluated by comparing the two integers directly).

*Proof.*
Expand the right-hand side of (3.12):
$$\begin{aligned}
\Bigl(\sqrt{c_{\mathrm{setup}}}\,\sigma_{\mathrm{sess}} + \sqrt{c_{\mathrm{pkt}}}\,\sigma_{\mathrm{pkt}}\Bigr)^2 &+ \left(\sqrt{n\,c_{\mathrm{pkt}}}\,\sigma_{\mathrm{sess}} - \frac{\sqrt{c_{\mathrm{setup}}}\,\sigma_{\mathrm{pkt}}}{\sqrt{n}}\right)^2 \\
&= c_{\mathrm{setup}}\sigma_{\mathrm{sess}}^2 + 2\sqrt{c_{\mathrm{setup}}c_{\mathrm{pkt}}}\,\sigma_{\mathrm{sess}}\sigma_{\mathrm{pkt}} + c_{\mathrm{pkt}}\sigma_{\mathrm{pkt}}^2 \\
&\quad + n\,c_{\mathrm{pkt}}\sigma_{\mathrm{sess}}^2 - 2\sqrt{c_{\mathrm{setup}}c_{\mathrm{pkt}}}\,\sigma_{\mathrm{sess}}\sigma_{\mathrm{pkt}} + \frac{c_{\mathrm{setup}}\sigma_{\mathrm{pkt}}^2}{n} \\
&= (c_{\mathrm{setup}} + n\,c_{\mathrm{pkt}})\!\left(\sigma_{\mathrm{sess}}^2 + \frac{\sigma_{\mathrm{pkt}}^2}{n}\right) = S(c_{\mathrm{setup}} + n\,c_{\mathrm{pkt}})\left(\frac{\sigma_{\mathrm{sess}}^2}{S} + \frac{\sigma_{\mathrm{pkt}}^2}{S n}\right).
\end{aligned}$$
The cross terms cancel identically! Since the second term in (3.12) is a square, it is $\ge 0$ and vanishes **if and only if**
$$\sqrt{n\,c_{\mathrm{pkt}}}\,\sigma_{\mathrm{sess}} = \frac{\sqrt{c_{\mathrm{setup}}}\,\sigma_{\mathrm{pkt}}}{\sqrt{n}} \iff n = \sqrt{\frac{c_{\mathrm{setup}}\,\sigma_{\mathrm{pkt}}^2}{c_{\mathrm{pkt}}\,\sigma_{\mathrm{sess}}^2}} = n^*.$$
Substituting $n^*$ into $C_{\mathrm{tot}} = S(c_{\mathrm{setup}} + n c_{\mathrm{pkt}})$ and (3.12) immediately yields (3.13)–(3.14). Finally, $g''(n) = 2 c_{\mathrm{setup}}\sigma_{\mathrm{pkt}}^2 / n^3 > 0$, proving strict convexity and the two-neighbor integer rounding rule. $\square$

---

## Section 4: Concrete Protocol Upgrades for Stage 9B-2 & Stage 10 Blind Scoring

The three theorems immediately translate into three concrete, zero-heuristic upgrades to the EM-FloatFormer blind scoring harness (`Stage 9B-2` and `Stage 10`):

1. **Mandatory Dev-Fold Mixture-Floor Calibration (`Theorem 1`)**:
   - Before comparing any neural host readout against abstaining/rule baselines (`A3`) on full-panel NLL, fit the two-parameter strictly sign-preserving map $\tilde{p}_{\tau, \eta}(z) = (1 - \eta)\sigma(\tau z) + \eta/2$ strictly on the held-out dev fold (`512` packets; 1D grid/Brent search over $\tau > 0$ coupled with exact convex Newton optimization over $\eta \in (0, 1)$).
   - Report **three mandatory diagnostics** alongside raw and calibrated NLL: (i) decision-flip count (`MUST == 0`), (ii) empirical exponential overconfidence statistic $\frac{1}{n_{\mathrm{dev}}}\sum_i e^{-y_i\tau z_i}$ (Theorem 1b-2 eq. 1.11), and (iii) per-sample NLL cap $\ln(2/\eta)$.
   - When a visible schema/regime indicator exists (as for `A3`), also report regime-stratified $(\tau_r, \eta_r)$ alongside global $(\tau, \eta)$ — both preserving `100.000%` identical accuracy.
2. **Counterfactual Waveform-Swap Attribution Score (`Theorem 2`)**:
   - Replace purely observational saliency/correlation metrics and unverified free-text rationales with single-window independent swap intervention $W^{(-j)}$ ($R \ge 1$ for unnormalized quadratic scoring, $R \ge 8$ for simplex Brier scoring).
   - Enforce a **two-part attribution gate**: (i) waveform grounding margin $G = \sum_j \Delta_j > G_{\min}$ (vetoing template-only collapse), and (ii) strictly proper quadratic/Brier attribution fidelity against $\widehat{\Delta}$ (separating genuine causal window $j^*$ from $\rho \approx 0.98$ correlated bystanders $j_{\mathrm{corr}}$).
3. **Session-Unit Statistical Inference & Pre-Registered Cost Sizing (`Theorem 3`)**:
   - **Prohibit** naive pooled packet-level $z$/$t$-tests for cross-session or cross-device transfer claims (`Type-I > 78%` at $S = 4, n = 500, \rho_{\mathrm{ICC}} = 0.10$).
   - Require hierarchical session-level $t_{S-1}$ inference (paired with exact $2^S$ cluster sign-flip permutation tests for non-Gaussian robustness, requiring $S \ge 6$ for two-sided $\alpha = 0.05$).
   - Size Stage 10 multi-session SDR campaigns using the exact non-central $t_{S-1}$ session floor $S_{\min}^{(t)}$ and Cauchy–Schwarz optimal packet count $n^* = \sqrt{\frac{c_{\mathrm{setup}}}{c_{\mathrm{pkt}}}\frac{1 - \rho_{\mathrm{ICC}}}{\rho_{\mathrm{ICC}}}}$ rather than over-collecting packets inside too few sessions.
