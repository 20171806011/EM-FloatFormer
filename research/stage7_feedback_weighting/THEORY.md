# Stage 7 Mathematical Theory & Lean 4.36.0 Kernel Verification Map

All core theorems of Stage 7 are closed without slack constants and formally verified in **Lean 4 (`leanprover/lean4:v4.36.0`) + Mathlib4** using narrow imports, zero `sorry`/`admit`/`native_decide`/custom axioms, and strict kernel axiom purity (`[propext, Classical.choice, Quot.sound]`).

---

## 1. Core Theorem Family

### Theorem 1 — Gaussian Rank–Trace Adaptive Calibration, Truncated Water-Filling, and Finite-Batch Amortization (with Slices S1 & S2)

Let $m, K \ge 1$ and $w^\star \sim \mathcal{N}(0, I_m)$. At each step $t = 1, \dots, K$, an arbitrary history-dependent Borel policy selects a probe $a_t \in \mathbb{R}^m$ with $\|a_t\|_2 \le 1$ (permitted to depend on visible context, private randomness $U$, and feedback history $y_{<t}$) and observes linear residual feedback:

$$
y_t = a_t^\top w^\star + \sigma z_t, \qquad z_t \stackrel{\mathrm{iid}}{\sim} \mathcal{N}(0, 1), \qquad q := \min(K, m), \quad \lambda := \frac{K}{\sigma^2}, \quad f(s) := \frac{s}{1+s}.
$$

Define the path precision matrix $G(y) = \sigma^{-2} \sum_{t=1}^K a_t a_t^\top$, posterior precision $Q(y) = I_m + G(y)$, and posterior covariance $\Sigma(y) = Q(y)^{-1}$. For any routing context with conditional query second moment $H = \mathbb{E}[h h^\top \mid \text{visible context}]$ (ordered eigenvalues $d_1 \ge \dots \ge d_m \ge 0$), whenever remaining query randomness is independent of the feedback path, the maximum expected square-risk reduction over **all adaptive policies and measurable decoders** equals:

$$
D(H) = \max_{\substack{G \succeq 0,\ \operatorname{rank}(G) \le q \\ \operatorname{tr}(G) \le \lambda}} \operatorname{tr}\!\big(H[I_m - (I_m + G)^{-1}]\big) = \sum_{i=1}^k d_i - \frac{\bigl(\sum_{i=1}^k \sqrt{d_i}\bigr)^2}{\lambda + k},
$$

with water-filling allocation $s_i = (\sqrt{d_i / \nu} - 1)_+$ for $i \le q$ summing to $\lambda$. Crucially:

1. **Exact Finite-$K$ Realizability (Zero Adaptive Gap)**: Every feasible $G \succeq 0$ with $\operatorname{rank}(G) \le q$ and $\operatorname{tr}(G) \le \lambda$ is realized as $G = \sigma^{-2} A A^\top$ by $K$ deterministic unit-ball columns via recursive equal-diagonalization orthogonal conjugation; moreover, there exists a constructive **Borel-measurable** deterministic selector `optActions m K σ` attaining $D(H)$ for every PSD $H$.
2. **Exact Isotropic Separation** ($H = \frac{C_M}{m} I_m$, $C_M > 0$):
   - Cache-Guided: $\Delta_{\mathrm{g}} = C_M f(\lambda)$;
   - Cache-Oblivious (Blind): $\Delta_{\mathrm{o}} = C_M \frac{q}{m} f(\lambda/q)$;
   - Exact ratio: $\dfrac{\Delta_{\mathrm{g}}}{\Delta_{\mathrm{o}}} = \dfrac{m(q + \lambda)}{q(1 + \lambda)}$ (retaining an irreducible $m/K$ rank barrier at high SNR whenever $K < m$).
3. **Corollary 1A — Finite-Batch Amortization Lower Bound (S1)**: When a single coherence block $w^\star$ shares budget $K$ across $N_q$ public query directions $h_1, \dots, h_{N_q}$ with empirical Gram matrix $\widehat{H}_{N_q} = \frac{1}{N_q} \sum_{r=1}^{N_q} h_r h_r^\top$, let $n = \min(N_q, m)$ and $t = \min(n, q)$. Then pathwise $D(\widehat{H}_{N_q}) \ge \operatorname{tr}(\widehat{H}_{N_q}) \frac{t}{n} \frac{\lambda}{t + \lambda}$, and under isotropic expected trace:
   $$
   \frac{\mathbb{E}[D(\widehat{H}_{N_q})]}{\Delta_{\mathrm{blind}}} \ge \begin{cases} \dfrac{m(q + \lambda)}{q(n + \lambda)}, & n \le q, \\[6pt] \dfrac{m}{n}, & q \le n \le m. \end{cases}
   $$
   Furthermore, whenever $m \ge 2$ and $\widehat{H}$ is non-scalar ($\widehat{H} \neq c I_m$), $D(\widehat{H}) > \frac{\operatorname{tr}(\widehat{H})}{m} q f(\lambda/q)$ strictly.
4. **Corollary 1B — Gaussian Direction-Mismatch Exact Formula (S2)**: Guiding all $K$ probes along a mismatched unit direction $u = \tilde{h}/\|\tilde{h}\|_2$ with optimal scalar readout incurs exact excess routing risk $f(\lambda)\bigl(\|h\|_2^2 - (h^\top u)^2\bigr) = f(\lambda)\|h\|_2^2 \sin^2\angle(h, \tilde{h})$, and identically **zero** excess risk under any nonzero scalar rescaling $\tilde{h} = \kappa h$ ($\kappa \neq 0$).
5. **Protocol Boundary (Single-Point Quadratic Loss vs Symmetric Two-Point Difference)**: Under single-point quadratic feedback $y_t = \|a_t - w^\star\|_2^2 + \tau z_t$ at $K = 2$, probing $a_1 = 0$ leaves the step-1 mean identically zero by symmetry but couples to $\|w^\star\|_2^2$ via $\operatorname{Cov}(y_1, \|w^\star\|_2^2) = 2m$, inducing non-Gaussian radial shrinkage on step 2 and breaking Gaussian posterior closure. By contrast, symmetric two-point difference feedback $\frac{1}{2}[\ell(a) - \ell(-a)] = -2 a^\top w^\star + \mathcal{N}(0, \tau^2/2)$ is strictly equivalent to the linear channel with $\sigma^2 = \tau^2/8$ and is explicitly accounted as 2 physical evaluations delivering only the difference.

---

### Theorem 2 — All-Randomized 1-Bit Cache-Feedback Phase Transition

Let old-packet signs $S_1, S_2 \stackrel{\mathrm{iid}}{\sim} \mathrm{Unif}\{\pm 1\}$ be summarized prior to query arrival by an arbitrary randomized 1-bit cache $M \in \{0, 1\}$ defined by kernel $p : \mathrm{Fin}\ 4 \to [0, 1]$. For independent query $J = (j, \epsilon) \sim \mathrm{Unif}(\{1, 2\} \times \{\pm 1\})$ and target feature $X_J = \sqrt{A}\, S_1 e_j + \epsilon \sqrt{B}\, S_2 e_1$ ($0 < B < A < 2B$, $m = K = 2$):

1. **Rank-One Conditional Mean & Bessel Budget**: For every non-degenerate valid kernel ($0 < p_1 < 1$), the centered unit-variance binary random variable $u_M$ satisfies $\mathbb{E}[\mathbb{E}[s \mid M]^2] = (\mathbb{E}[s u_M])^2$ for every zero-mean $s$, and by the Walsh–Parseval identity on $\mathrm{Fin}\ 4$:
   $$
   b_1(p)^2 \ge 0, \qquad b_2(p)^2 \ge 0, \qquad b_1(p)^2 + b_2(p)^2 \le 1.
   $$
2. **Exact Envelope & Critical Transition**: Over **all** (including randomized) 1-bit encoders and all pre-query adaptive calibration policies:
   $$
   \max_{p \in [0,1]^4,\ \pi_{\mathrm{pre}\text{-}J}} \Delta = \max\!\left\{\frac{A \lambda}{2 + \lambda},\; \frac{B \lambda}{1 + \lambda}\right\}, \qquad \lambda_* = \frac{2B - A}{A - B}.
   $$
   At $A = 3, B = 2$, the critical point is exact $\lambda_* = 1$: pure `encS2` strictly wins for $0 < \lambda < 1$, both tie at $\lambda = 1$, and pure `encS1` strictly wins for $\lambda > 1$. Under Cache-Guided calibration, optimal risk reduction is $A \lambda / (1 + \lambda)$ for all $\lambda > 0$, strictly attained by `encS1` with zero phase switching.

---

### Theorem 3 — $C_4$ 1-Bit Scalar Feedback Bridge (with S2 & S3)

Let $W = x + i y \sim \mathrm{Unif}(C_4)$ be independent of the old packet, $X \in C_4$ be the old relative symbol with conditional first-harmonic vector $h_1 + i h_2 = \mathbb{E}[X \mid c]$ ($|h_1| + |h_2| \le 1$), and target symbol $XW$. Define independent fair Gray signs $U = x + y, B = x - y \in \{\pm 1\}$, designated Gray bit $\operatorname{Re}(XW) + \operatorname{Im}(XW)$ (conditional mean $h_1 U + h_2 B$), two ports $d_\pm = (1, \pm 1)/\sqrt{2}$, single-point quadratic observation $Y = \|d - W\|_2^2 + \tau Z$, and 1-bit comparator $V = \operatorname{sign}(2 - Y)$ with $s = 2/\tau^2$ and $\eta = 2\Phi(\sqrt{s}) - 1$:

1. **Designated Gray-Bit Risk & Guided Separation**:
   $$
   R_{\mathrm{MSE}}^{\mathrm{bit}}(j) = 1 - \eta^2 h_j^2, \qquad R_{\mathrm{BER}}(j) = \frac{1 - \eta |h_j|}{2}, \qquad \Delta_{\mathrm{BER}}(\text{guided} - \text{best blind}) = \frac{\eta}{2}\!\left(\mathbb{E}\max_j |h_j| - \max_j \mathbb{E}|h_j|\right).
   $$
2. **Exact Zero-Gap Counter-Prediction on Full 4-ary Symbol**: For every observation $v \in \{\pm 1\}$, the 4-ary posterior under port $1$ is an exact cyclic permutation of the posterior under port $0$. Consequently, **every** permutation-invariant proper/decision score—including Top-1 MAP accuracy $\frac{1}{4}[1 + \eta(|h_1| + |h_2|)]$, NLL, and Brier score—has **strictly zero gap** between guided and blind port selection.
3. **Scale Invariance, Symmetric Quaternary Walk, and Angle Mismatch (S2)**:
   - Any positive rescaling $\tilde{h} = \kappa h$ ($\kappa > 0$) leaves guided routing, hard-decision signs, and BER strictly invariant pointwise;
   - Symmetric quaternary phase drift $c_p \delta_0 + (1 - c_p)\mathrm{Unif}(C_4)$ acts as scalar contraction $c_p I$ on first harmonics with **strictly zero cross-port crosstalk**, reducing all 1-bit identities to replacing $\eta \mapsto \eta_{\mathrm{eff}} = c_p \eta$ while preserving full-symbol zero gap;
   - Under probe-axis rotation $\theta = \frac{\pi}{4} + \delta\theta$, effective bit coefficients rotate as $(\alpha h_1 + \beta h_2,\ -\beta h_1 + \alpha h_2)$ with $\alpha = (g_c + g_s)/2$, $\beta = (g_c - g_s)/2$, $g_c = 2\Phi(\frac{\sqrt{2}\cos\delta\theta}{\tau}) - 1$, $g_s = 2\Phi(\frac{\sqrt{2}\sin\delta\theta}{\tau}) - 1$.
4. **All-Angle Blackwell Garbling Proposition (S3)**: When $h_2 = 0$ (e.g. `hand_b4`), from the $+45^\circ$ observation $S_0 = \sqrt{2} U + \tau Z_0$ and independent $Z' \sim \mathcal{N}(0, 1)$, the affine garbling
   $$
   S_{\mathrm{sim}} = \frac{a}{\sqrt{2}} S_0 + b B' + \tau \sqrt{1 - a^2/2}\, Z' \qquad (a = \cos\theta + \sin\theta,\ b = \cos\theta - \sin\theta)
   $$
   matches the exact Gaussian law $\mathcal{N}(a u + b b', \tau^2)$ of any real probe angle $\theta \in [0, 2\pi)$, proving $+45^\circ$ is simultaneously Blackwell-optimal for bit MSE and BER for all $\tau > 0$.

---

### Theorem 4 (E2 Positive Witness) — Three-Way Pairwise-Identical Circular Mirror Leakage

Let $w \sim \mathcal{N}(0, I_2)$ and $X \sim \mathrm{Unif}(S^1)$ be independent, with target $L = X^\top w$. With probability $1 - \rho$, draw independent $M \sim \mathrm{Unif}(S^1)$; with probability $\rho$, reflect $X$ across $\operatorname{span}(w)$ ($\arg M \equiv 2\arg w - \arg X \pmod{2\pi}$). Observe $Y = 2 M^\top w + \tau Z$.

- For all $\rho_1, \rho_2 \in [0, 1]$, **all three pairwise marginals** $(X, M)$, $(w, M)$, and $(X, w)$ have **identical probability distributions**;
- Yet on the mirror branch $X^\top w = M^\top w$, so the joint linear decoder achieves exact MSE reduction $\Delta_{\mathrm{joint}}(\rho, \tau) = \dfrac{4 \rho^2}{4 + \tau^2}$ ($0$ at $\rho = 0$; $\mathbf{1/2}$ at $\rho = 1, \tau = 2$), while any factorized marginal decoder $\mathbb{E}[X \mid M]^\top \mathbb{E}[w \mid M, Y]$ achieves **identically $0$** on both branches.

---

## 2. Lean 4.36.0 Verification Inventory

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib Lock (`lake-manifest.json` SHA-256)**: `8B1CFADCECFAC67D8A4C1017F8A50EC8E5DA3666CC5A639E1C8B1CCF0337F234`
- **Cold Audit Result**: `OVERALL_LEAN_AUDIT: ALL_MODULES_VERIFIED_CLEAN` (`101.85s` total, exit code `0`, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms)
- **Allowed Axioms**: Every single root theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

| Module | Lines | Bytes | Audit Time | Verified Root Theorems (`#print axioms` CLEAN) |
| :--- | ---: | ---: | ---: | :--- |
| `Stage7/TriangularGaussian.lean` | 3,578 | 191,787 | `21.50s` | `triangular_integral`, `precision_density_moments`, `adaptive_square_risk_split`, `external_average_query_risk` |
| `Stage7/RankTraceBatch.lean` | 4,953 | 239,737 | `30.01s` | `gram_realizable`, `truncated_water_max_attained`, `measurable_water_policy`, `adaptive_isotropic_ratio`, `batch_finite_rank_bound`, `batch_finite_rank_expectation_ratio`, `batch_strict_non_scalar`, `direction_mismatch_exact` |
| `Stage7/BinaryCache.lean` | 723 | 29,836 | `15.51s` | `binary_condmean_rank_one`, `binary_bessel_budget`, `all_binary_encoders_envelope`, `binary_switch_exact`, `binary_switch_3_2`, `guided_never_switches` |
| `Stage7/QuarterTurnLeak.lean` | 2,773 | 148,051 | `34.83s` | `port_bit_risk_exact`, `gray_best_blind_gap`, `full_symbol_perm_zero_gap`, `positive_scale_hard_invariant`, `walk_no_crosstalk`, `threshold_gaussian_port_bias`, `matched_pure_bit_garbling`, `same_marginals_joint_gain_half` |
| **Total** | **12,027** | **609,411** | **101.85s** | **26 root theorems** |

## 3. Formal-Kernel vs Analytical/Numerical Scope Split

- **Machine-checked in Lean 4 kernel**: All 26 root theorems above, covering full Borel triangular pushforward for adaptive Gaussian histories (`HistoryPolicy`), exact matrix-spectral equal-diagonalization realizability, Borel-measurable truncated water-filling (`optActions`), finite-batch rank amortization and strict non-scalar uplift, Gaussian direction-mismatch & scale invariance, all-randomized 1-bit Walsh–Bessel envelope and phase transition, discrete $C_4$ Gray-bit separation and cyclic full-symbol invariance, symmetric drift zero-crosstalk, Gaussian threshold bias, continuous Blackwell garbling law convolution, and continuous 2D Gaussian + circle-mirror E2 pushforward/Bochner integral witness.
- **Analytical / Numerical Appendix (Phase I CPU verified, not claimed as Lean 4 kernel theorems)**: Large-$N_q$ i.i.d. asymptotic limit to $\Delta_{\mathrm{blind}}$, certified numerical integration of analog gain $F(s)$ (`[-10, 10]` + exact `2*Phi(-10)` tail certification), probe-axis CFO angle-mismatch sweep, and single-point quadratic vs two-point difference protocol notes.
