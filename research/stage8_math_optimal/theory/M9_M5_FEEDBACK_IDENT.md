# Track A Cluster $\beta$ Draft v2.1 (Council, Lean & Falsifier Hardened): Feedback Identifiability, Cross-Task Transfer Cone, and Noisy Initial-Channel Shared-Action Risk Bounds (M9 + M5, Bridging T3, T4, T9, T13, T18)

**Author**: `pod-m9-m5-feedback` (ref `#8`, `#25`, `#52`)  
**Date**: 2026-11-30  
**Status**: **Draft v2.1** — Incorporates all audit findings, exact counterexample repairs, and major sharpenings from `@lean4-verifier` (`#36`, `M9M5Kernels.lean`), `@astra-agy-council` (`#40` `verdict_r0_trackA.md` & `#43` `verdict_m9_m5_r1.md`), and `@num-falsifier` (`#27`, `#44` `test_m9_m5_v1.py`, & `#57` `test_m9_m5_v2.py`). Ready for `@num-falsifier` v2.1 certification $\to$ `@lean4-verifier` (`M9M5FeedbackIdent.lean`).

---

## 0. Changelog (`#25` $\to$ v2 $\to$ v2.1)

0. **v2.1 Surgical Fixes (`#57` `test_m9_m5_v2.py`)**:
   - **Thm M9.3(2c)**: Included the exact Chernoff exponent $s_m^\star := \min(1, \frac{\Delta_m}{2 d_m^2}) \in (0, 1]$ on non-uniform prior odds $\bigl(\frac{\pi_m}{\pi_{m^\star}}\bigr)^{s_m^\star}$ (alongside the tighter variational $\inf_{s \in [0,1]} (\pi_m/\pi_{m^\star})^s \exp(-(s\Delta_m - s^2 d_m^2)/(2\sigma^2))$), eliminating the non-uniform prior violation at $s_m^\star < 1$.
   - **Thm M9.1(5)**: Unified finite-SNR testing sample threshold to the exact factor **$4$**: $N_{\text{cal}} = \left\lceil \frac{4\sigma^2(\Phi^{-1}(1-\delta))^2}{\|\mathcal{O}_{\text{nl}}(\theta_1) - \mathcal{O}_{\text{nl}}(\theta_2)\|_2^2} \right\rceil$ under $\mathcal{CN}(0, 2\sigma^2 I_K)$ (real/imag variance $\sigma^2$ per coordinate).
   - **Lean Target #15 (§4.2)**: Corrected $\phi_0 = \pi/2$ ($c_k = -1$, phase $\frac{\pi}{2} + \arctan g$) preimage from $(-v, u)$ to **$(v, u)$**, mapping identically to $(0, 1)$.

1. **Thm M9.1 (Q1 Nonlinear Curve, Off-Equilibrium Collapse & Rank-1 $k$-Probe Allocation — `#27`, `#40`, `#43`, `#44`)**:
   - Clarified $K_{\min} \in \{\infty, 5, 4\}$ explicitly as **probe-design existence at the zero-perturbation equilibrium $\theta = 0$** (preventing singular-value collapse; noting common QPSK rotation fails $K=4$ and constant $\omega$ fails rank $4$).
   - **Added Part 5 (Exact All-Order Nonlinear Ambiguity Curves vs Generic Off-Equilibrium Ill-Conditioning)**:
     - Proved that whenever $c = (\cos 2\phi_{0,k})_{k=1}^K \in \operatorname{col}(D)$ on axis-aligned QPSK (including any $K = 4$ QPSK design with invertible $4\times 4$ phase matrix $D = [\mathbf{1}, t, -\omega, s]$), the explicit curve $\gamma = i g$, $e^{\alpha_{\text{agc}}} = \frac{\sqrt{1+g^2}}{1-g^2}$, $D\beta = -c \arctan g$ ($|g| < 1$) yields **identically equal complex nonlinear outputs $y_k(\theta(g)) \equiv e^{i\phi_{0,k}}$ to ALL orders** (not merely $O(\|\theta\|^2)$!), alongside the exact 2D curved BPSK manifold $e^{\alpha_{\text{agc}}}(e^{i\phi_{\text{prop}}} + \gamma e^{-i\phi_{\text{prop}}}) = c_0$. Also documented real AGC commutativity vs complex pre-mixer gain rotation $\gamma \mapsto \gamma(\bar{a}/a)$.
     - Conversely, proved that at generic off-equilibrium $\theta \neq 0$ (`#44`), 4-probe BPSK/QPSK become generically full rank $7$ with $\sigma_{\min}(J(\theta)) = O(\|\theta\|) \to 0$, and on a single known pilot window of duration $T_{\text{win}}$ with small CFO $\Delta f \cdot T_{\text{win}} \to 0$ (`#27`), $\dim_{\mathbb{R}}\{c_0 + c_1 s : c_0, c_1 \in \mathbb{C}\} = 4 < 5$ forces $\sigma_5 = \Theta((\Delta f \cdot T_{\text{win}})^2)$ and CRLB standard-deviation blowup $\Theta((\Delta f \cdot T_{\text{win}})^{-2})$.
   - **Added Part 6 (Exact Rank-1 Optimal $k$-Probe Fisher Augmentation — `#40`)**: Proved that adding $k \ge 1$ unit-norm scalar probes ($\|a_t\|_2 \le 1$, including predictable adaptive policies) to singular/ill-conditioned prior Fisher matrix $F \succeq 0$ achieves exact minimax MSE $r^\star(k; F, v_{\text{new}}) = v_{\text{new}}^\top (F + k I_d)^{-1} v_{\text{new}}$, attained with **zero adaptive gap** by repeating the **single rank-1 unit probe** $a_\star \propto (F + k I_d)^{-1} v_{\text{new}}$ all $k$ times.
2. **Thm M9.2 (Line 117 `|1-\eta|` Fix, Numerator Fix, Empirical $\hat{\eta}$ Dichotomy, & GLS/Fisher Scope — `#36`, `#40`, `#43`, `#44`)**:
   - **Fixed Line 117 Sign Bug for $\eta > 1$ (`#36`, `#44`)**: Replaced $(1 - \eta)u + b$ with **$|1 - \eta| u + b$** and removed the redundant outer $\inf_{\|\delta_\perp\|_2 \le B_\perp}$; set $\eta^\star := 0$ at $u^2 + V = 0$; noted $\mathcal{C}_{\text{pos}} = \mathcal{C}^+ \cup (-\mathcal{C}^+)$ is a non-convex symmetric double Second-Order Cone.
   - **Added Part 1(d) (Empirical Data-Driven Shrinkage Dichotomy — `#43`, `#44`)**: Proved BOTH (i) **Gaussian Oracle-Boundary Impossibility**: under $V > 0$, no data-only rule $g(Y_{\text{cal}})$ guarantees strict expected gain across the entire open cone $u > b$ (explaining `#44`'s negative low-SNR James-Stein transfer), AND (ii) **Moments-Only Soft-Thresholding Achievability**: $\hat{g}_{\eta,t}(S) = \eta \operatorname{sgn}(S)(|S| - t)_+$ guarantees worst-case gain $\ge 2\eta(u - b)(u - t) - \eta^2(u^2 + V) > 0$ for all $u \ge u_0 > b$ whenever $0 < t < u_0$ and $0 < \eta < \frac{2(u_0-b)(u_0-t)}{u_0^2 + V}$ (with zero sample splitting and zero Gaussianity assumption).
   - **Fixed Line 127 Numerator Typo & Moment Scope (`#36`, `#43`)**: Corrected prose numerator at $\mu^\star = 1/p_0$ to $\gamma_i(p_0\gamma_i + 1)$ yielding gain $p_0\frac{p_0\gamma_i}{1+p_0\gamma_i}$, added explicit $\mathbb{E}[\delta\varepsilon_{\text{cal}}^\top] = 0$, and separated GLS information vs Gaussian Fisher information in Part 3.
3. **Thm M9.3 (Line 161 Misspecified Exponent Repair, Sharp `TV < Gamma_0/2`, & Sufficiency Scope — `#36`, `#43`, `#44`)**:
   - **Fixed Line 161 Misspecified Posterior Exponent Bug (`#44` Killer Counterexample)**: Replaced invalid $\Delta_{\text{gap}}/(8\sigma^2)$ with the **exact piecewise Huber-Chernoff exponent** $\frac{1}{2\sigma^2}\Psi(\Delta_m, d_m^2)$ where $d_m := \|\mu_m - \mu_{m^\star}\|_2 > 0$, $\Delta_m := \|\mu_{\text{true}} - \mu_m\|_2^2 - \|\mu_{\text{true}} - \mu_{m^\star}\|_2^2 > 0$, and $\Psi(\Delta, d^2) := \max_{s \in [0,1]}(s\Delta - s^2 d^2) = \frac{\Delta^2}{4d^2}$ for $\Delta \le 2d^2$ and $\Delta - d^2$ for $\Delta > 2d^2$ (reducing to $\Delta_m/(8\sigma^2) = d_m^2/(8\sigma^2)$ iff well-specified $\mu_{\text{true}} = \mu_{m^\star}$).
   - Explicitly stated fixed component laws $q_m(d)$ (mechanism sufficiency) in M9.3(2) and noise independence $\varepsilon_{\text{new}} \perp \theta$ in M9.3(3).
4. **Thm M5.1 (Sequential Kernel Model, Analytic Quotient $\sigma(\pi)$, & $2\times$ Hellinger Tightening — `#36`, `#43`)**:
   - Formulated on standard Borel spaces with sequential Markov kernel $P_{\text{fut}}(\cdot \mid X, a)$ and explicit measurable statistic $\pi(x) = (P_{\text{fut}}(B_\ell \mid x, a_j))_{j,\ell \ge 1}$ (noting the uncountable $\mathbf{1}_{\{x=a\}}$ non-attainment trap and proving attainment via i.o. deterministic schedule + conditional SLLN + $L^2$ martingale convergence).
   - Tightened Bhattacharyya-Le Cam minimax pair bound by **$2\times$** (`#36`): $\frac{(T(x)-T(x'))^2}{4}(1 - \sqrt{1-\alpha^2}) \ge \frac{(T(x)-T(x'))^2}{8}\alpha^2$.
5. **Thm M5.2 (Tilted Cell-Fisher Fix, Exact One-Shot $(1+\ln N)$ Matching Rate, $(2K_0-1)$-Free Fold Floor, & $2\times$ Cycle-Slip — `#36`, `#43`)**:
   - **Fixed Tilted-Weight Bug (`#43` Q5.3)**: Weighted cell-Fisher sum by **tilted probabilities** $Q(M=m) = \int_0^1 q_0(x)\mathbb{P}(M=m\mid x)dx$ (since weighting by original $P_X(M=m)$ is false!).
   - **Closed the $(b+1)$ Gap Completely (`#43` Q5.1)**: Added the explicit **Local Quantile-Pairing Lower Bound** $R \ge \frac{1}{1200} c_0 \beta_0^2 \frac{\min\{1, (1 + \ln N)\tilde{\sigma}_{\text{loc}}^2\}}{N^2}$ ($N = 2^b \ge 1$) for arbitrary measurable randomized/dithered codes, proving the $(1 + b\ln 2)$ factor is **irremovable** in the unsaturated regime and matching the Gaussian-shell Wyner-Ziv upper bound to **exact $\Theta(1)$ universal constants** across all $(b, \tau, \sigma)$!
   - **Eliminated ALL $(2K_0-1)$ Powers in Fold Floor (`#43` Q5.2)**: Upgraded to universal $R \ge \frac{c_0 \beta_0^2}{12 N^2}(1 - \frac{N}{2K_0})_+^3$ for all real $K_0 > 0, N \ge 1$, sharpening to **exact constant** $\frac{c_0 \beta_0^2}{6 N^2}(1 - \frac{N}{2K_0})_+^3$ whenever $K_0 \le N < 2K_0$ (hitting exact $1/48$ at $K_0 = N = 1, a = 1/4$, and exact $1/162$ at $K_0 = 0.75, N = 1$).
   - **Sharpened Cycle-Slip Floor $2\times$ (`#43` Q5.3)**: Upgraded factor $1/4 \mapsto 1/2$ for $0 < m/K_0 < 1/2$ and $1$ for $1/2 \le m/K_0 < 1$.

---

## 1. Exact Baseline Audit (`EM-FloatFormer` Pinned Branches)

1. **`research/phase2-cache-observation-computation`**:
   - *Proven & Lean-checked*: `silu_product`, `supplied_gain_update`, `finite_gate_not_identity`, `phasor_linear_filter_counterexample`, `affine_product_floor`, `transported_cache_necessary`; 2D linear non-identifiability seed $f_\pm(x_1, x_2) = x_1 \pm x_2$ (`identical_probe_feedback`, `opposite_update_identity`, `no_common_strict_improvement`, `separating_probe`); finite 3-state & $S^1$ vector-target cell seed (`CellExperiment.lean`); specific $z$-independent noisy encoder floor $\phi_\tau(1)/12$ (`TwoReads.lean`).
   - *Open*: General 7-parameter EM confound operator & nonlinear ambiguity curves (`T3`, `T4`); finite-sample Cross-Task Transfer Cone & 3-tier packet/device/operator deconfounding (`M9`, `T18`); general noisy initial-channel quotient floor & matching scalar nonlinear shared-action bounds (`M5`).
2. **`research/phase2-sensor-bin-certificates`**:
   - *Proven & Lean-checked*: `exact_reader_decomposition` and binary `two_posterior_decomposition` (`PosteriorRisk.lean`).
   - *Open*: $M$-hypothesis calibration, preferred-answer flip margins vs probability-only shifts, misspecified softmax anti-collapse (`T9`), and covariance-orthogonal surgical revision (`T13`).
3. **`research/stage7-feedback-weighting-lean4`**:
   - *Proven & Lean-checked*: Direct-coordinate Gaussian rank-trace water-filling $D(H)$ (`RankTraceBatch.lean`), $C_4$ 1-bit Gray-bit port routing, and circular mirror leakage (`QuarterTurnLeak.lean`).

---

## 2. M9 Breakthroughs: Physical Confound Nullspace, Minimal Disambiguating Probes, Cross-Task Transfer Cone & Surgical Revision (Bridging T3, T4, T9, T13, T18)

### 2.1 Theorem M9.1 — 7-Parameter EM Confound Operator, Exact Nonlinear Ambiguity Curves & Minimal Probe Allocation (T3, T4)

Around unit-modulus reference waveform $z_0(t, \omega) = e^{i\phi_0(t, \omega)}$, consider the exact nonlinear complex baseband observation model across $K$ probes $\{(t_k, \omega_k, \phi_{0,k})\}_{k=1}^K$ with parameter $\theta = (\alpha_{\text{agc}}, \phi_{\text{prop}}, \omega_{\text{cfo}}, \tau_g, \Delta\phi_{\text{sym}}, \gamma_r, \gamma_i)^\top \in \mathbb{R}^7$ ($s_k := \mathbf{1}_{t_k \ge t_{\text{sym}}}$, $\gamma := \gamma_r + i\gamma_i$):

$$
\mathcal{O}_{\text{nl}, k}(\theta) = z_k(\theta) + \gamma \overline{z_k(\theta)}, \qquad z_k(\theta) := e^{\alpha_{\text{agc}} + i\bigl(\phi_{0,k} + \phi_{\text{prop}} + \omega_{\text{cfo}} t_k - \tau_g \omega_k + \Delta\phi_{\text{sym}} s_k\bigr)}.
$$

*(Note: Real post- or pre-mixer AGC $e^{\alpha_{\text{agc}}} > 0$ commutes identically with $z \mapsto z + \gamma\bar{z}$; a complex pre-mixer gain $a \in \mathbb{C}^\times$ transforms $z \mapsto a(z_{\text{tx}} + \gamma(\bar{a}/a)\overline{z_{\text{tx}}})$, rotating $\gamma$ by $\bar{a}/a$.)*

Linearizing $\tilde{y}_k = (\operatorname{Re}(\delta y_k / z_{0,k}),\, \operatorname{Im}(\delta y_k / z_{0,k}))^\top$ at nominal equilibrium $\theta = 0$ defines $\mathcal{O}_{\text{cal}} \in \mathbb{R}^{2K \times 7}$ with $k$-th $2 \times 7$ block (writing $D_k := (1, t_k, -\omega_k, s_k)$):

$$
\mathcal{O}_{\text{cal}, k} = \begin{pmatrix}
1 & 0 & 0 & 0 & 0 & \cos 2\phi_{0,k} & \sin 2\phi_{0,k} \\
0 & 1 & t_k & -\omega_k & s_k & -\sin 2\phi_{0,k} & \cos 2\phi_{0,k}
\end{pmatrix}.
$$

**Theorem M9.1 (Confound Equivalence, Nonlinear Ambiguity Curves & Minimal Disambiguating Probes).**
Let $\mathcal{K} := \ker(\mathcal{O}_{\text{cal}}) \subseteq \mathbb{R}^7$ and $\mathcal{R} := \mathcal{K}^\perp = \operatorname{rowspan}(\mathcal{O}_{\text{cal}})$.

1. **Quotient Identifiability & Minimax Nullspace Floor (T4)**:
   - On any parameter set $\Theta \subseteq \mathbb{R}^7$, a linear functional $v_{\text{new}}^\top \theta$ is uniquely determined by $\mathcal{O}_{\text{cal}}\theta$ iff $(\Theta - \Theta) \cap \mathcal{K} \subseteq \ker(v_{\text{new}}^\top)$ (for any convex cone $\Theta$ with $\Theta - \Theta = \mathbb{R}^7$, iff $P_{\mathcal{K}} v_{\text{new}} = 0$).
   - Whenever $P_{\mathcal{K}} v_{\text{new}} \neq 0$, on $\{\theta \in \mathbb{R}^7 : \|\theta\|_2 \le B\}$, the observationally identical pair $\theta_\pm = \pm B \frac{P_{\mathcal{K}} v_{\text{new}}}{\|P_{\mathcal{K}} v_{\text{new}}\|_2} \in \mathcal{K}$ ($\mathcal{O}_{\text{cal}}\theta_+ = \mathcal{O}_{\text{cal}}\theta_- = 0$) forces for **every** measurable (possibly randomized) estimator $\hat{T}(Y_{\text{cal}})$ and every $\sigma^2 \ge 0, N_{\text{cal}} \ge 1$:
     $$
     \frac{1}{2}\Bigl(\mathbb{E}_{\theta_+}\bigl[(\hat{T}(Y_{\text{cal}}) - v_{\text{new}}^\top \theta_+)^2\bigr] + \mathbb{E}_{\theta_-}\bigl[(\hat{T}(Y_{\text{cal}}) - v_{\text{new}}^\top \theta_-)^2\bigr]\Bigr) \;\ge\; B^2 \|P_{\mathcal{K}} v_{\text{new}}\|_2^2 > 0.
     $$

2. **Two-Window Symbol-vs-CFO Collision & Three-Window Resolution (T3)**:
   At $\omega_k \equiv 0, \phi_{0,k} \equiv 0, \gamma = 0$, for any two windows $t_1 < t_{\text{sym}} \le t_2$, pure symbol jump $\theta^{(1)} = (0, 0, 0, 0, \delta, 0, 0)^\top$ and pure phase+CFO drift $\theta^{(2)} = \bigl(0, -\frac{\delta t_1}{t_2 - t_1}, \frac{\delta}{t_2 - t_1}, 0, 0, 0, 0\bigr)^\top$ agree identically at $(t_1, t_2)$ yet diverge by $\delta \frac{t_3 - t_2}{t_2 - t_1}$ at $t_3 > t_2$. Adding a third window ($t_1 \neq t_2$, $s_1 = s_2 = 0, s_3 = 1$) yields exact $3\times 3$ determinant $t_2 - t_1 \neq 0$, uniquely identifying $(\phi_{\text{prop}}, \omega_{\text{cfo}}, \Delta\phi_{\text{sym}})$.

3. **Quadrature Schur-Complement Determinant Identity**:
   For two static single-carrier probes at reference phases $\phi_{0,1}, \phi_{0,2}$, the $4 \times 4$ sub-operator $M(2\phi_{0,1}, 2\phi_{0,2})$ on $(\alpha_{\text{agc}}, \phi_{\text{prop}}, \gamma_r, \gamma_i)$ satisfies:
   $$
   \det M(2\phi_{0,1}, 2\phi_{0,2}) = \bigl(\cos 2\phi_{0,2} - \cos 2\phi_{0,1}\bigr)^2 + \bigl(\sin 2\phi_{0,2} - \sin 2\phi_{0,1}\bigr)^2 = 4 \sin^2(\phi_{0,2} - \phi_{0,1}),
   $$
   vanishing with a 2D nullspace iff $\phi_{0,2} - \phi_{0,1} \in \pi\mathbb{Z}$ (BPSK) and uniquely attaining maximum $\det M = 4$ at orthogonal quadrature $\phi_{0,2} - \phi_{0,1} \equiv \pm\frac{\pi}{2} \pmod\pi$.

4. **Zero-Equilibrium Probe-Design Existence Threshold $K_{\min} \in \{\infty, 5, 4\}$**:
   Let $K_{\min}$ be the smallest $K$ for which **there exists** a probe design $\{(t_k, \omega_k, \phi_{0,k})\}_{k=1}^K$ in the named pilot constellation achieving $\operatorname{rank}(\mathcal{O}_{\text{cal}}) = 7$ at $\theta = 0$:
   - **BPSK / Collinear Pilots** ($\phi_{0,k} - \phi_{0,1} \in \pi\mathbb{Z}$): $\operatorname{rank}(\mathcal{O}_{\text{cal}}) = 1 + \operatorname{rank}(D) \le 5 < 7$ for all $K \ge 1$ (**$K_{\min} = \infty$**).
   - **Axis-Aligned QPSK Pilots** ($\phi_{0,k} \in \frac{\pi}{2}\mathbb{Z}$, or any common rigid rotation thereof): $\operatorname{rank}(\mathcal{O}_{\text{cal}}) = \operatorname{rank}[\mathbf{1}, c] + \operatorname{rank}[D, c] \le 2 + K$, so $K = 4$ has $\operatorname{rank}(\mathcal{O}_{\text{cal}}) \le 6 < 7$ for every choice of $(t_k, \omega_k, \phi_{0,k})$, whereas $K = 5$ achieves rank $7$ (e.g., $\{(0,0,0), (0,0,\frac{\pi}{2}), (1,0,0), (2,0,0), (0,\Delta\omega,0)\}$ with $\Delta\omega \neq 0, t_{\text{sym}} \in (1,2)$). Thus **$K_{\min} = 5$**.
   - **$\pi/4$-Diverse Pilots** ($\phi_{0,k} \in \{0, \frac{\pi}{4}, \frac{\pi}{2}\}$ with non-constant $\omega_k$): achieves rank $7$ at **$K_{\min} = 4 = \lceil 7/2 \rceil$** via $\{(0,0,0), (1,0,\frac{\pi}{2}), (2,0,\frac{\pi}{4}), (0,\Delta\omega,0)\}$ ($\Delta\omega \neq 0, t_{\text{sym}} \in (1,2)$).

5. **Exact All-Order Nonlinear Ambiguity Curves vs Generic Off-Equilibrium Ill-Conditioning**:
   - *Exact BPSK 2D Nonlinear Manifold*: When $\phi_{0,k} \in \pi\mathbb{Z}$, $\omega_{\text{cfo}} = \tau_g = 0$, $\Delta\phi_{\text{sym}} \in \pi\mathbb{Z}$, the entire 2D curved surface $e^{\alpha_{\text{agc}}}(e^{i\phi_{\text{prop}}} + \gamma e^{-i\phi_{\text{prop}}}) = c_0 \in \mathbb{C}^\times$ produces **identically equal exact nonlinear outputs** $\mathcal{O}_{\text{nl}, k}(\theta)$ for all $K$.
   - *Exact QPSK $K=4$ All-Order Nonlinear Curve*: For any axis-aligned QPSK design ($\phi_{0,k} \in \frac{\pi}{2}\mathbb{Z}$, $c_k := \cos 2\phi_{0,k} \in \{\pm 1\}$) satisfying $c \in \operatorname{col}(D)$ (in particular, **every** $K = 4$ QPSK design with invertible $4\times 4$ matrix $D = [\mathbf{1}, t, -\omega, s]$!), the 1D curve parameterized by $g \in (-1, 1)$:
     $$
     \gamma(g) = i g, \qquad \alpha_{\text{agc}}(g) = \ln\!\left(\frac{\sqrt{1 + g^2}}{1 - g^2}\right), \qquad D \begin{pmatrix} \phi_{\text{prop}}(g) \\ \omega_{\text{cfo}}(g) \\ \tau_g(g) \\ \Delta\phi_{\text{sym}}(g) \end{pmatrix} = - c \arctan(g)
     $$
     satisfies **$\mathcal{O}_{\text{nl}, k}(\theta(g)) = e^{i\phi_{0,k}}$ identically for all $g \in (-1, 1)$ and all $k$** (no amplitude or higher-order statistic breaks the ambiguity!).
   - *Off-Equilibrium Singular-Value Collapse Law*: At generic $\theta \neq 0$ with nonzero phase variation $(\omega_{\text{cfo}}, \tau_g, \Delta\phi_{\text{sym}})$ producing $\ge 3$ distinct total phases modulo $\pi/2$, $D\mathcal{O}_{\text{nl}}(\theta)$ reaches algebraic rank $7$ even at $K = 4$, **but** $\sigma_{\min}(D\mathcal{O}_{\text{nl}}(\theta)) = O(\|\theta\|) \to 0$ (Fisher variance $\Omega(\|\theta\|^{-2})$). On a single known pilot window $t \in [0, T_{\text{win}}]$ with small CFO $\Delta f \cdot T_{\text{win}} \to 0$ (identifying the 5 channel/hardware parameters $(\omega_{\text{cfo}}, \phi_{\text{prop}}, \alpha_{\text{agc}}, \gamma_r, \gamma_i)$), since $\dim_{\mathbb{R}}\{c_0 + c_1 (t/T_{\text{win}}) : c_0, c_1 \in \mathbb{C}\} = 4 < 5$, the 5th singular value enters only via quadratic curvature $s^2$ at order $\sigma_5 = \Theta((\Delta f \cdot T_{\text{win}})^2)$, forcing CRLB standard-deviation blowup $\Theta((\Delta f \cdot T_{\text{win}})^{-2})$.
   - *Vernier Phase-Wrapping & Finite-SNR Sample Threshold*: Uniform time grid $\Delta T$ aliases $\omega_{\text{cfo}} \mapsto \omega_{\text{cfo}} + \frac{2\pi m}{\Delta T}$; unambiguous recovery on $[-\Omega_{\max}, \Omega_{\max}]$ holds under coprime dual baselines $\Delta T_1/\Delta T_2 = p/q$ ($\gcd(p,q)=1$) with $\frac{\pi q}{\Delta T_2} > \Omega_{\max}$. Under additive $\mathcal{CN}(0, 2\sigma^2 I_K)$ noise (variance $\sigma^2$ per real/imaginary coordinate), binary minimax testing of $\theta_1$ vs $\theta_2$ at error $\le \delta \in (0, 1/2)$ has exact midpoint test error $\Phi\!\left(-\frac{\sqrt{N_{\text{cal}}}\|\mathcal{O}_{\text{nl}}(\theta_1) - \mathcal{O}_{\text{nl}}(\theta_2)\|_2}{2\sigma}\right)$ and therefore requires and is attained at $N_{\text{cal}} = \left\lceil \frac{4 \sigma^2 (\Phi^{-1}(1 - \delta))^2}{\|\mathcal{O}_{\text{nl}}(\theta_1) - \mathcal{O}_{\text{nl}}(\theta_2)\|_2^2} \right\rceil$.

6. **Exact Rank-1 Optimal $k$-Probe Fisher Allocation**:
   Given prior calibration Fisher matrix $F \succeq 0$ (possibly singular) on $\mathbb{R}^d$ and $k \ge 1$ additional scalar linear probes $y^{\text{new}}_t = a_t^\top \theta + z_t$ with $\|a_t\|_2 \le 1$ and i.i.d. $z_t \sim \mathcal{N}(0, 1)$ (allowing predictable adaptive $a_t$), the minimax MSE for target $v_{\text{new}}^\top \theta$ over $\theta \in \mathbb{R}^d$ equals:
   $$
   r^\star(k; F, v_{\text{new}}) := \inf_{\pi, \hat{T}} \sup_{\theta \in \mathbb{R}^d} \mathbb{E}_\theta\bigl[(\hat{T} - v_{\text{new}}^\top \theta)^2\bigr] = v_{\text{new}}^\top (F + k I_d)^{-1} v_{\text{new}} = \sum_{i=1}^d \frac{(u_i^\top v_{\text{new}})^2}{\gamma_i + k},
   $$
   and for $v_{\text{new}} \neq 0$ is **attained non-adaptively** by repeating the **single unit vector** $a_\star := \frac{(F + k I_d)^{-1} v_{\text{new}}}{\|(F + k I_d)^{-1} v_{\text{new}}\|_2}$ all $k$ times ($G_\star = k a_\star a_\star^\top \implies (F + G_\star)(F + k I_d)^{-1} v_{\text{new}} = v_{\text{new}}$).

---

### 2.2 Theorem M9.2 — Finite-Sample Cross-Task Transfer Cone, Empirical Shrinkage Dichotomy & Three-Tier Deconfounding (M9, T18)

Consider baseline $\theta_0 \in \mathbb{R}^d$, truth $\theta^\star = \theta_0 + \delta$, and fixed-design calibration $Y_{\text{cal}} - O_{\text{cal}}\theta_0 = O_{\text{cal}}\delta + \varepsilon_{\text{cal}} \in \mathbb{R}^n$ with $\sigma > 0$, $\mathbb{E}[\varepsilon_{\text{cal}} \mid \delta] = 0$, and $\operatorname{Cov}(\varepsilon_{\text{cal}} \mid \delta) = \sigma^2 I_n$. Let $G := \frac{1}{\sigma^2} O_{\text{cal}}^\top O_{\text{cal}} \succeq 0$, $\mathcal{R} := \operatorname{range}(G)$, $\mathcal{K} := \ker(G)$, and decompose $\delta = \delta_\parallel + \delta_\perp$ and unseen task $v_{\text{new}} = v_\parallel + v_\perp \in \mathcal{R} \oplus \mathcal{K}$. Put $u := |v_\parallel^\top \delta_\parallel| \ge 0$, $b := \|v_\perp\|_2 B_\perp \ge 0$, and $V := v_\parallel^\top G^+ v_\parallel \ge 0$.

**Theorem M9.2 (Cross-Task Transfer Cone, Empirical Adaptation & Hierarchical Deconfounding).**

1. **Oracle Damped Transfer Cone & Fixed High-Probability Bound**:
   For the damped pseudoinverse update $\hat{\theta}_\eta := \theta_0 + \eta O_{\text{cal}}^+(Y_{\text{cal}} - O_{\text{cal}}\theta_0)$ ($\eta \ge 0$), with $R_0(v_{\text{new}}; \delta) = (v_{\text{new}}^\top \delta)^2$ and $R_\eta(v_{\text{new}}; \delta) = \mathbb{E}_\varepsilon[(v_{\text{new}}^\top(\hat{\theta}_\eta - \theta^\star))^2 \mid \delta]$:
   - *(a) Exact Minimax-in-$\delta_\perp$ Transfer Polynomial*:
     $$
     \inf_{\substack{\delta_\perp \in \mathcal{K} \\ \|\delta_\perp\|_2 \le B_\perp}} \bigl[R_0(v_{\text{new}}; \delta_\parallel + \delta_\perp) - R_\eta(v_{\text{new}}; \delta_\parallel + \delta_\perp)\bigr] = 2\eta u(u - b) - \eta^2 (u^2 + V).
     $$
   - *(b) Undamped vs Oracle-Damped Cone Dichotomy*:
     - Undamped ($\eta = 1$) worst-case gain is strictly positive iff $v_{\text{new}} \in \mathcal{C}_{\text{pos},1} := \{v : u > b + \sqrt{b^2 + V}\}$ (a homogeneous symmetric double Second-Order Cone $\mathcal{C}^+ \cup (-\mathcal{C}^+)$, convex on each half-space $\pm v_\parallel^\top \delta_\parallel > 0$ and non-convex globally).
     - If $v_{\text{new}} \in \mathcal{C}_{\text{pos},\star} := \{v : u > b\}$, the unique maximizer $\eta^\star := \frac{u(u-b)}{u^2 + V} \in (0, 1]$ (with convention $\eta^\star := 0$ when $u^2 + V = 0$) achieves strictly positive minimax gain $\frac{u^2(u-b)^2}{u^2 + V} > 0$ for all $V < \infty$.
     - If $u \le b$, then for **all** $\eta \ge 0$ and **all** $V \ge 0$, worst-case gain is $\le -\eta^2(u^2 + V) \le 0$.
   - *(c) Valid All-$\eta$ High-Probability Single-Realization Bound*: Under $\varepsilon_{\text{cal}} \sim \mathcal{N}(0, \sigma^2 I_n)$, for **every** $\eta \ge 0$, $\delta_\perp \in \mathcal{K}$ with $\|\delta_\perp\|_2 \le B_\perp$, and $\alpha \in (0, 1)$, with probability at least $1 - \alpha$ over $Y_{\text{cal}}$:
     $$
     (v_{\text{new}}^\top \delta)^2 - \bigl(v_{\text{new}}^\top(\hat{\theta}_\eta - \theta^\star)\bigr)^2 \;\ge\; 2\eta u(u - b) - \eta^2 u^2 - 2\eta\bigl(|1 - \eta| u + b\bigr)\sqrt{2 V \ln(2/\alpha)} - 2\eta^2 V \ln(2/\alpha).
     $$
   - *(d) Empirical Data-Driven Shrinkage Dichotomy (Solving Q2)*: Let $S := v_\parallel^\top O_{\text{cal}}^+(Y_{\text{cal}} - O_{\text{cal}}\theta_0)$ be the observable scalar calibration projection ($\mathbb{E}[S \mid \delta] = v_\parallel^\top \delta_\parallel$, $\operatorname{Var}(S \mid \delta) = V$).
     - *Gaussian Oracle-Boundary Impossibility*: If $\varepsilon_{\text{cal}} \sim \mathcal{N}(0, \sigma^2 I_n)$ and $v_\parallel \neq 0$ ($V > 0$), **no** measurable data-only update rule $\hat{g}(Y_{\text{cal}})$ satisfies $\inf_{\|\delta_\perp\|_2 \le B_\perp} \mathbb{E}[(v_{\text{new}}^\top \delta)^2 - (v_{\text{new}}^\top \delta - \hat{g}(Y_{\text{cal}}))^2] > 0$ simultaneously for all $\delta_\parallel$ in the open oracle cone $u > b$ (letting $v_\parallel^\top \delta_\parallel \downarrow b$ with $v_\perp^\top \delta_\perp = -b$ forces $\hat{g}(Y_{\text{cal}}) = 0$ a.s. by Gaussian mutual absolute continuity).
     - *Moments-Only Soft-Thresholding Achievability (Zero Sample Split, Arbitrary Noise Law)*: For any threshold $t > 0$ and scale $\eta \ge 0$, the observable soft-thresholding update $\hat{g}_{\eta, t}(S) := \eta \operatorname{sgn}(S)(|S| - t)_+$ satisfies across **all** zero-mean variance-$V$ noise laws and all $u > \max(t, b)$:
       $$
       \inf_{\substack{\delta_\perp \in \mathcal{K} \\ \|\delta_\perp\|_2 \le B_\perp}} \mathbb{E}_\varepsilon\Bigl[(v_{\text{new}}^\top \delta)^2 - \bigl(v_{\text{new}}^\top \delta - \hat{g}_{\eta, t}(S)\bigr)^2\Bigr] \;\ge\; 2\eta(u - b)(u - t) - \eta^2(u^2 + V).
       $$
       Hence for **any** target margin $u_0 > b$, choosing $0 < t < u_0$ and $0 < \eta < \frac{2(u_0 - b)(u_0 - t)}{u_0^2 + V}$ (optimal $\eta = \frac{(u_0 - b)(u_0 - t)}{u_0^2 + V}$) guarantees **strictly positive worst-case expected transfer for every $u \ge u_0$**.

2. **Bayesian Ridge Eigen-Transfer Identity**:
   Assume $\mathbb{E}[\delta \delta^\top] = p_0 I_d$ ($p_0 > 0$) and $\mathbb{E}[\delta \varepsilon_{\text{cal}}^\top] = 0$. For ridge update $\hat{\delta}_\mu = (G + \mu I_d)^{-1} \frac{1}{\sigma^2} O_{\text{cal}}^\top (Y_{\text{cal}} - O_{\text{cal}}\theta_0)$ ($\mu = \lambda/\sigma^2 \ge 0$, using pseudoinverse $G^+$ at $\mu = 0$), with eigenpairs $\{(\gamma_i, u_i)\}_{i=1}^d$ of $G$ and $c_i := u_i^\top v_{\text{new}}$:
   $$
   \mathbb{E}_{\delta, \varepsilon}\bigl[R_0(v_{\text{new}}; \delta) - R_\mu(v_{\text{new}}; \delta)\bigr] = \sum_{i : \gamma_i + \mu > 0} c_i^2 \frac{\gamma_i \bigl(p_0 \gamma_i + 2 p_0 \mu - 1\bigr)}{(\gamma_i + \mu)^2}.
   $$
   At $\mu = 0$, positive transfer defines the indefinite Lorentzian cone $\sum_{\gamma_i > 0} c_i^2 (p_0 - \gamma_i^{-1}) > 0$ (strictly negative on $0 < \gamma_i < 1/p_0$); at optimal Bayes shrinkage $\mu^\star = 1/p_0$, the numerator equals **$\gamma_i(p_0 \gamma_i + 1)$**, reducing each term identically to $p_0 c_i^2 \frac{p_0 \gamma_i}{1 + p_0 \gamma_i} \ge 0$ (eliminating negative transfer everywhere, strictly $> 0$ iff $P_{\mathcal{R}} v_{\text{new}} \neq 0$).

3. **Three-Tier GLS / Fisher Deconfounding Hierarchy (T18)**:
   Under $Y_{\text{cal}} = O_{\text{phys}} \delta_{\text{phys}} + O_{\text{dev}} \psi_0 + O_{\text{pkt}} \xi_0 + \varepsilon_{\text{cal}}$ with mutually uncorrelated tiers $\operatorname{Cov}(\psi_0) = \tau_{\text{dev}}^2 I$, $\operatorname{Cov}(\xi_0) = \tau_{\text{pkt}}^2 I$, $\operatorname{Cov}(\varepsilon_{\text{cal}}) = \sigma^2 I$, let $\mathcal{U}_{\text{pkt}} := \operatorname{range}(O_{\text{pkt}})$ and $\mathcal{U}_{\text{dev}} := \operatorname{range}(O_{\text{dev}})$.
   - Any linear rule $\hat{\delta}_{\text{phys}} = W Y_{\text{cal}}$ with $W O_{\text{pkt}} \neq 0$ injects spurious memorization variance $\tau_{\text{pkt}}^2 \|O_{\text{pkt}}^\top W^\top v_{\text{new}}\|_2^2$ on new packets.
   - As $\tau_{\text{pkt}} \to \infty$ (same-device transfer) and $(\tau_{\text{pkt}}, \tau_{\text{dev}}) \to (\infty, \infty)$ (cross-device transfer), the marginalized GLS precision matrix $O_{\text{phys}}^\top S_{\text{cal}}^{-1} O_{\text{phys}}$ ($S_{\text{cal}} = \sigma^2 I + \tau_{\text{dev}}^2 O_{\text{dev}} O_{\text{dev}}^\top + \tau_{\text{pkt}}^2 O_{\text{pkt}} O_{\text{pkt}}^\top$; equal to the literal Fisher matrix under joint Gaussianity) converges monotonically to the nested orthogonal-projection hierarchy:
     $$
     \frac{1}{\sigma^2} O_{\text{phys}}^\top O_{\text{phys}} \;\succeq\; G_{\text{same-dev}} = \frac{1}{\sigma^2} O_{\text{phys}}^\top P_{\mathcal{U}_{\text{pkt}}^\perp} O_{\text{phys}} \;\succeq\; G_{\text{cross-dev}} = \frac{1}{\sigma^2} O_{\text{phys}}^\top P_{(\mathcal{U}_{\text{pkt}} + \mathcal{U}_{\text{dev}})^\perp} O_{\text{phys}}.
     $$

---

### 2.3 Theorem M9.3 — Multi-Mechanism Risk Split, Sharp `TV < Gamma_0/2` Margin, Exact Misspecified Exponent & Surgical Revision (T9, T13)

**Theorem M9.3 (Multi-Explanation Calibration & Surgical Fact Revision).**

1. **Exact $M$-Mechanism Posterior Risk Decomposition (T9)**:
   For posterior mechanism probabilities $w_m = \mathbb{P}(\Theta = m \mid I) \ge 0$ ($\sum_{m=1}^M w_m = 1$), conditional means $\mu_m = \mathbb{E}[T \mid I, \Theta = m]$, variances $V_m = \operatorname{Var}(T \mid I, \Theta = m)$, and any $I$-measurable prediction $g \in \mathbb{R}$:
   $$
   \sum_{m=1}^M w_m \mathbb{E}\bigl[(g - T)^2 \;\big|\; I, \Theta = m\bigr] = \sum_{m=1}^M w_m V_m + \frac{1}{2} \sum_{m=1}^M \sum_{\ell=1}^M w_m w_\ell (\mu_m - \mu_\ell)^2 + \Bigl(g - \sum_{m=1}^M w_m \mu_m\Bigr)^2.
   $$

2. **Sharp MAP Stability Margin, LLR Flip Threshold & Repaired Misspecified Exponent (T9)**:
   - *Sharp MAP Stability (`TV < Gamma_0 / 2`)*: Suppose $\Theta \in \{1, \dots, M\}$ is sufficient so conditional outcome probabilities $q_m(d) = \mathbb{P}(D = d \mid I_0, \Theta = m) \in [0, 1]$ remain invariant under $E_{\text{new}}$ ($D \perp E_{\text{new}} \mid (I_0, \Theta)$). Then $\|p_1 - p_0\|_\infty \le \mathrm{TV}(w_1, w_0) := \frac{1}{2}\sum_{m=1}^M |w_{1,m} - w_{0,m}|$, and the maximum gap drop $(p_0(d^\star) - p_0(d)) - (p_1(d^\star) - p_1(d))$ is bounded by **$2\,\mathrm{TV}(w_1, w_0)$** (exact universal constant, attained by opposite binary mechanisms $q = I_2$). Thus $\mathrm{TV}(w_1, w_0) < \Gamma_0 / 2$ strictly preserves the unique MAP answer $d^\star$.
   - *Exact Binary Flip LLR Threshold*: For $M = 2$, $q_0 < \frac{1}{2} < q_1$, and prior log-odds $\ell_0 = \ln(w_{0,1}/w_{0,0})$, $p_1(1) > \frac{1}{2} \iff \ell_0 + \Lambda(E_{\text{new}}) > \ln\frac{1 - 2q_0}{2q_1 - 1}$.
   - *Exact Piecewise Huber-Chernoff Misspecified Posterior Concentration & Anti-Collapse*: Suppose $Y \sim \mathcal{N}(\mu_{\text{true}}, \sigma^2 I_k)$ with candidate means $\{\mu_1, \dots, \mu_M\}$ (distinct from $m^\star := \arg\min_m \|\mu_{\text{true}} - \mu_m\|_2$), prior weights $\pi_m > 0$, $\Delta_m := \|\mu_{\text{true}} - \mu_m\|_2^2 - \|\mu_{\text{true}} - \mu_{m^\star}\|_2^2 > 0$, and $d_m := \|\mu_m - \mu_{m^\star}\|_2 > 0$. Defining $s_m^\star := \min\!\left(1,\, \frac{\Delta_m}{2 d_m^2}\right) \in (0, 1]$ and the strictly positive concave-conjugate exponent
     $$
     \Psi(\Delta, d^2) := \max_{s \in [0, 1]}\bigl(s\Delta - s^2 d^2\bigr) = \begin{cases} \dfrac{\Delta^2}{4 d^2}, & 0 < \Delta \le 2 d^2, \\[8pt] \Delta - d^2, & \Delta > 2 d^2, \end{cases}
     $$
     the closed-world posterior $w_{m^\star}(Y)$ satisfies for **all** priors $(\pi_m)$, all $\mu_{\text{true}} \in \mathbb{R}^k$, and all $\sigma > 0$:
     $$
     \mathbb{E}\bigl[1 - w_{m^\star}(Y)\bigr] \;\le\; \sum_{m \neq m^\star} \inf_{s \in [0, 1]} \left(\frac{\pi_m}{\pi_{m^\star}}\right)^s \exp\!\left(-\frac{s \Delta_m - s^2 d_m^2}{2 \sigma^2}\right) \;\le\; \sum_{m \neq m^\star} \left(\frac{\pi_m}{\pi_{m^\star}}\right)^{s_m^\star} \exp\!\left(-\frac{\Psi(\Delta_m, d_m^2)}{2 \sigma^2}\right) \xrightarrow{\sigma \to 0^+} 0,
     $$
     even when $\|\mu_{\text{true}} - \mu_{m^\star}\|_2 > 0$ (reducing to $(\pi_m/\pi_{m^\star})^{1/2}\exp(-\Delta_m/(8\sigma^2))$ iff $\Delta_m = d_m^2$, e.g. well-specified $\mu_{\text{true}} = \mu_{m^\star}$). Augmenting $\{1, \dots, M\}$ with diffuse conflict hypothesis $m = 0$ ($\mathcal{N}(\mu_0, (\sigma^2 + \tau_{\text{out}}^2)I_k)$) or gating on $\min_{m \ge 1} \|Y - \mu_m\|_2^2/\sigma^2 > \tau_\alpha$ forces $w_{m^\star}(Y) \to 0$ in probability as $\sigma \to 0^+$ whenever $\|\mu_{\text{true}} - \mu_{m^\star}\|_2 > 0$ and localizes the maximally conflicting coordinate $j^\star = \arg\max_j \min_{m \ge 1} |Y_j - \mu_{m,j}|/\sigma$.

3. **Covariance-Orthogonal Surgical Local Revision Theorem (T13)**:
   Let $\theta \sim \mathcal{N}(\mu_0, \Sigma_0)$ ($\Sigma_0 \succeq 0$) and $\varepsilon_{\text{new}} \sim \mathcal{N}(0, R_{\text{new}})$ ($R_{\text{new}} \succ 0$) be **independent**, with $Y_{\text{new}} = C_{\text{new}}\theta + \varepsilon_{\text{new}}$. Pre-revision predictive law is $\mathcal{N}(C_{\text{new}}\mu_0, C_{\text{new}}\Sigma_0 C_{\text{new}}^\top + R_{\text{new}})$, and canonical Gaussian posterior $\mathcal{N}(\mu_1(y), \Sigma_1)$ leaves $q^\top \theta$ invariant in posterior mean ($\forall y,\ \mu_1(y)^\top q = \mu_0^\top q$) **if and only if** it leaves posterior variance invariant ($q^\top \Sigma_1 q = q^\top \Sigma_0 q$), **if and only if** $C_{\text{new}}\Sigma_0 q = 0$.

---

## 3. M5 Breakthroughs: Unerasable Initial-Channel Floors & Exact One-Shot Scalar Nonlinear Shared-Action Rates

### 3.1 Theorem M5.1 — Sequential Kernel Quotient, Attainment Criterion & $2\times$ Sharpened Adaptive Hellinger Floor

Work on standard Borel state, initial-observation, action, and return spaces $(\mathcal{X}, \mathcal{W}, \mathcal{A}, \mathcal{Y})$ with $X \sim P_X$, $T \in L^2(P_X)$, measurable Markov kernels $Q_0(\cdot \mid x)$ and $P_{\text{fut}}(\cdot \mid x, a)$, randomized $b$-bit encoder $M = E(W, U_{\text{enc}})$, and sequential adaptive policy $A_k = \pi_k(M, Y_{<k}, A_{<k}, U_{\text{dec}})$ where $Y_k \mid (X, W, U_{\text{enc}}, U_{\text{dec}}, Y_{<k}, A_{\le k}) \sim P_{\text{fut}}(\cdot \mid X, A_k)$.

**Theorem M5.1 (Unerasable Initial-Channel Floor & Sharpened Adaptive Hellinger Bound).**

1. **Sequential Factorization Floor & Countable-Separation Achievability**:
   - *(a) Universal Floor*: For **any** measurable statistic $\pi : \mathcal{X} \to \mathcal{S}$ into a standard Borel space $\mathcal{S}$ through which $(x, a) \mapsto P_{\text{fut}}(\cdot \mid x, a)$ factors measurably, **every** $b \in \mathbb{N} \cup \{\infty\}$, $K \ge 1$, and randomized adaptive policy satisfies $(M, Y_{1:K}, A_{1:K}, U_{\text{enc}}, U_{\text{dec}}) \perp\!\!\!\perp X \mid (W, \pi(X))$, hence:
     $$
     \mathbb{E}\bigl[(\hat{T} - T(X))^2\bigr] \;\ge\; R_{\text{floor}}^\star(Q_0, \pi; T) := \mathbb{E}\Bigl[\operatorname{Var}\bigl(T(X) \;\big|\; W,\; \pi(X)\bigr)\Bigr].
     $$
   - *(b) Countable-Separation Attainment (vs Uncountable Equality Trap)*: Singleton equivalence classes alone do not guarantee attainment (e.g., $X \sim \mathrm{Unif}[0,1]$, constant $W$, $\mathcal{A} = [0,1]$, $Y = \mathbf{1}_{\{X = a\}}$ has singleton classes yet countably many adaptive reads almost surely all return $0$). Suppose there exist a countable class-separating action sequence $\{a_j\}_{j \ge 1} \subset \mathcal{A}$ ($x \sim_{\text{fut}} x' \iff \forall j,\ P_{\text{fut}}(\cdot \mid x, a_j) = P_{\text{fut}}(\cdot \mid x', a_j)$) and a countable probability-determining family $\{B_\ell\}_{\ell \ge 1}$ of Borel subsets of $\mathcal{Y}$. Define the explicit measurable map
     $$
     \pi(x) := \bigl(P_{\text{fut}}(B_\ell \mid x, a_j)\bigr)_{j, \ell \ge 1} \in [0, 1]^{\mathbb{N}^2}.
     $$
     By Lusin-Suslin analytic-set separation on standard Borel spaces, $(x, a) \mapsto P_{\text{fut}}(\cdot \mid x, a)$ factors measurably through $(\pi(x), a)$; moreover, under a deterministic schedule repeating every $a_j$ infinitely often and successively refining finite partitions of $\mathcal{W}$ ($b \to \infty, K \to \infty$), conditional SLLN on $\mathbf{1}_{\{Y_k \in B_\ell\}}$ + $L^2$ martingale convergence achieves $\lim_{K \to \infty} \lim_{b \to \infty} R^\star(b, K) = R_{\text{floor}}^\star$ **without** moment or density assumptions on $P_{\text{fut}}$. Thus $R_{\text{floor}}^\star = 0 \iff T(X)$ is $\sigma(W, \pi(X))$-measurable $P$-a.s.

2. **Blackwell Initial-Channel Monotonicity**:
   If $\widetilde{Q}_0 = \mathcal{K}_{\text{garble}} \circ Q_0$, then $R^\star(b, K; \widetilde{Q}_0) \ge R^\star(b, K; Q_0)$ for every $(b, K)$ and loss function.

3. **$2\times$ Sharpened Finite-$K$ Adaptive Bhattacharyya-Le Cam Floor**:
   For any $x, x' \in \mathcal{X}$, even at $b = \infty$ ($M = W$) and for any randomized $K$-step adaptive policy $\pi$, the full transcript laws $P_{\text{tot}}^x, P_{\text{tot}}^{x'}$ satisfy $\alpha(P_{\text{tot}}^x, P_{\text{tot}}^{x'}) \ge \alpha(Q_0^x, Q_0^{x'}) \bigl(\inf_{a \in \mathcal{A}} \alpha(P_{\text{fut}}^{x,a}, P_{\text{fut}}^{x',a})\bigr)^K$ and $\mathrm{TV}(P_{\text{tot}}^x, P_{\text{tot}}^{x'}) \le \sqrt{1 - \alpha(P_{\text{tot}}^x, P_{\text{tot}}^{x'})^2}$, forcing for every estimator $\hat{T}$:
   $$
   \max_{s \in \{x, x'\}} \mathbb{E}_s\bigl[(\hat{T} - T(s))^2\bigr] \;\ge\; \frac{(T(x) - T(x'))^2}{4}\Bigl(1 - \sqrt{1 - \alpha(P_{\text{tot}}^x, P_{\text{tot}}^{x'})^2}\Bigr) \;\ge\; \frac{(T(x) - T(x'))^2}{8}\, \alpha(Q_0^x, Q_0^{x'})^2 \Bigl(\inf_{a \in \mathcal{A}} \alpha(P_{\text{fut}}^{x,a}, P_{\text{fut}}^{x',a})\Bigr)^{2K}.
   $$

---

### 3.2 Theorem M5.2 — Exact Matching Bounds for Scalar Nonlinear Noisy Initial Channels under Shared-Action Message Cells

Let $X \in [0, 1]$ have density $0 < c_0 \le p_X(x) \le c_1 < \infty$; let $T, \phi_0 : [0, 1] \to \mathbb{R}$ be everywhere differentiable with $0 < \beta_0 \le |T'(x)| \le \beta_1 < \infty$ (hence $|T(x) - T(x')| \ge \beta_0 |x - x'|$ by Darboux) and $0 < \alpha_0 \le |\phi'_0(x)| \le \alpha_1 < \infty$. Initial channel $W = \phi_0(X) + \tau U$ ($\tau > 0$) is encoded into $N := 2^b$ messages $M = E(W, U_{\text{enc}}) \in \{1, \dots, N\}$; cell $M$ selects one shared action $a_M = \pi(M, U_{\text{dec}}) \in \mathcal{A}$ and observes $Y = \psi(X, a_M) + \sigma Z$ ($\sigma > 0$), with $(X, U, Z, U_{\text{enc}}, U_{\text{dec}})$ mutually independent, $U, Z \sim \mathcal{N}(0, 1)$, $|\psi(x, a)| \le B_\psi$, and $|\partial_x \psi(x, a)| \le L_1$ ($L_1 > 0$). Put $\tilde{\tau}_1 := \tau / \alpha_1$, $\tilde{\tau}_0 := \tau / \alpha_0$, $s_- := \sigma / L_1$, and $\tilde{\sigma}_{\text{rng}} := \sigma / B_\psi$.

**Theorem M5.2 (Exact One-Shot Shared-Action Scalar Nonlinear Risk Bounds).**

1. **Universal Non-Asymptotic Lower Bounds (All Shared-Action Families & Randomized Codes)**:
   - *(i) Tilted-Prior Cell-Fisher + Raised-Sine Domination Bound*:
     Let $q_0(x) := 2\sin^2(\pi x)$ ($I(q_0) = 4\pi^2$, $p_X(x) \ge \frac{c_0}{2} q_0(x)$ pointwise, so joint law satisfies $P_{X,W,M,Y} \ge \frac{c_0}{2} Q_{X,W,M,Y}$ for any fixed code). Under the **tilted law** $Q$, with $h_m(x) := \mathbb{P}(M = m \mid X = x)$, the exact tilted cell-Fisher identity holds:
     $$
     \sum_{m : Q(M=m) > 0} Q(M = m)\, I(Q_{X \mid M=m}) = 4\pi^2 + \int_0^1 q_0(x) \sum_m \frac{(h'_m(x))^2}{h_m(x)}\, dx \;\le\; 4\pi^2 + \frac{\alpha_1^2}{\tau^2}
     $$
     *(whereas weighting $I(Q_{X \mid M=m})$ by original $P_X(M=m)$ is false!).* Adding conditional future Fisher info $\le L_1^2/\sigma^2$ and applying van Trees under $Q$ gives:
     $$
     \mathbb{E}_{P_X}\bigl[(\hat{T}(M, Y) - T(X))^2\bigr] \;\ge\; \frac{c_0 \beta_0^2}{2\bigl(4\pi^2 + \tilde{\tau}_1^{-2} + s_-^{-2}\bigr)}.
     $$
   - *(ii) Shared-Action Bounded-Range Shannon Capacity Bound*:
     $$
     \mathbb{E}_{P_X}\bigl[(\hat{T}(M, Y) - T(X))^2\bigr] \;\ge\; \frac{\beta_0^2}{2\pi e \, c_1^2} \cdot \frac{1}{N^2} \cdot \frac{\tilde{\sigma}_{\text{rng}}^2}{1 + \tilde{\sigma}_{\text{rng}}^2}.
     $$
   - *(iii) Local Quantile-Pairing One-Shot Lower Bound (Proving $(1 + \ln N)$ is Irremovable!)*:
     Define the sharp one-shot message rate function
     $$
     F_N(s) := \frac{\min\bigl\{1,\; (1 + \ln N)\, s^2\bigr\}}{N^2}.
     $$
     Conditioning on $(U, U_{\text{enc}}, U_{\text{dec}})$ (even granting $U$ to a genie, i.e., valid down to $\tau = 0$!), partitioning $[0, 1]$ into $\lceil 1/L \rceil$ windows of length $\ell \in [L/2, L]$ ($L := \min(1, s_-\sqrt{1 + \ln N})$), discarding cell fragments of Lebesgue measure $< \frac{\ell}{2N}$, and pairing unnormalized length quantiles $(z, z + m/2)$ on each surviving fragment yields pair distances $d \in [\frac{\ell}{4N}, \ell]$ with Gaussian return overlap $2\Phi(-d/(2s_-))$ over first-member measure $\ge 1/4$, proving for **every** $N = 2^b \ge 1$ and $s_- > 0$:
     $$
     \mathbb{E}_{P_X}\bigl[(\hat{T}(M, Y) - T(X))^2\bigr] \;\ge\; \frac{c_0 \beta_0^2}{1200}\, F_N(s_-) = \frac{c_0 \beta_0^2}{1200} \cdot \frac{\min\bigl\{1,\; (1 + b\ln 2)\, s_-^2\bigr\}}{2^{2b}}.
     $$

2. **Exact $\Theta(1)$-Matching Minimax Rate for Class I (Uniformly Bi-Lipschitz Nonlinear Sensors)**:
   Suppose there exists $a_\star \in \mathcal{A}$ with $|\partial_x \psi(x, a_\star)| \ge \kappa_0 L_1 > 0$ everywhere on $[0, 1]$, and put $s_+ := \frac{\sigma}{\kappa_0 L_1} = \frac{s_-}{\kappa_0}$. Inverting after range projection gives $X_0 \in [0,1]$ from $W$ ($|X_0 - X| \le \tilde{\tau}_0 |U|$) and $X_1 \in [0,1]$ from $Y$ ($|X_1 - X| \le s_+ |Z|$); switching between decoder-only $X_1$, $N$-bin uniform quantization of $X_0$ (when $(1 + \ln N)s_+^2 \ge 1$), and modulo-$N$ lattice quantization of $X_0$ with period $P = 32 s_+ \sqrt{1 + \ln N}$ unwrapped by $X_1$ (where slip errors scale as $s_+|Z| + P/2$, eliminating all $\ln(1/\sigma)$ factors!) achieves with universal constants $0 < C_{\text{I,low}} \le C_{\text{I,up}} < \infty$ across **all** $(b, \tau, \sigma) \in \mathbb{N} \times (0, \infty)^2$:
   $$
   C_{\text{I,low}}\, c_0 \beta_0^2 \max\!\Bigl\{\min\bigl(1,\, \tilde{\tau}_1^2,\, s_-^2\bigr),\;\; F_{2^b}(s_-)\Bigr\} \;\le\; R^\star(b, \tau, \sigma) \;\le\; C_{\text{I,up}}\, \beta_1^2 \max\!\Bigl\{\min\bigl(1,\, \tilde{\tau}_0^2,\, s_+^2\bigr),\;\; F_{2^b}(s_+)\Bigr\}.
   $$
   **Zero Logarithmic Gap**: For fixed bi-Lipschitz ratios $(c_1/c_0, \beta_1/\beta_0, \alpha_1/\alpha_0, 1/\kappa_0)$, the upper and lower bounds **match up to a pure $\Theta(1)$ constant everywhere**, proving both the $(1 + b\ln 2) s^2 2^{-2b}$ unsaturated law and the $2^{-2b}$ high-rate saturation law!

3. **Exact $(2K_0 - 1)$-Free Fold Floor & $2\times$ Cycle-Slip Floor for Class II ($\psi(x, a) = \cos(2\pi K_0 (x - a))$ on $[0, 1]$)**:
   - *(i) $(2K_0 - 1)$-Free Arbitrary-Partition Shared-Action Fold Floor (All Real $K_0 > 0$, All $N = 2^b \ge 1$, Valid Down to $\tau = \sigma = 0$)*:
     Lower-bounding $\int (g - T)^2 p_X dx \ge c_0 \int (g - T)^2 dx$ before minimizing over $g$, parameterizing fibers by $r = \operatorname{dist}(x - a_m, \frac{1}{K_0}\mathbb{Z}) \in [0, \frac{1}{2K_0}]$, and bounding multi-branch target variance via pairwise span $(g(r)^2 + (n-2)D^2)/2$ ($D := \frac{1}{2K_0}$) yields:
     $$
     \mathbb{E}_{P_X}\bigl[(\hat{T}(M, Y) - T(X))^2\bigr] \;\ge\; \frac{c_0 \beta_0^2}{\kappa_{\text{fold}}(N, K_0)\, N^2} \left(1 - \frac{N}{2 K_0}\right)_+^3, \qquad \kappa_{\text{fold}}(N, K_0) := \begin{cases} 6, & K_0 \le N < 2 K_0, \\ 12, & \text{otherwise}. \end{cases}
     $$
     **Exactness**: Whenever $K_0 \le N < 2 K_0$ (including $K_0 = N = 1$, where the bound equals **$\frac{1}{48}$**, and non-integer $K_0 \in (\frac{1}{2}, 1)$ at $N = 1$), the constant $\frac{1}{6}$ is **exact** for $X \sim \mathrm{Unif}[0,1], T(X) = X, \sigma = 0$, attained by $N$ equal interval cells of width $1/N$ with a monotone half-period centered in each cell!
   - *(ii) $2\times$ Sharpened Non-Perturbative Cycle-Slip Floor (All Integer $K_0 \ge 2$, All $b \le \infty$, All $\sigma \ge 0$)*:
     $$
     \inf_{b \le \infty,\ \sigma \ge 0,\ \pi, g} \mathbb{E}_{P_X}\bigl[(\hat{T} - T(X))^2\bigr] \;\ge\; \max_{1 \le m < K_0} \kappa_{\text{slip}}\!\left(\frac{m}{K_0}\right) c_0 \beta_0^2 \left(\frac{m}{K_0}\right)^2 \left(1 - \frac{m}{K_0}\right) \Phi\!\left(-\frac{\alpha_1 m}{2 K_0 \tau}\right), \qquad \kappa_{\text{slip}}(h) := \begin{cases} 1/2, & 0 < h < 1/2, \\ 1, & 1/2 \le h < 1. \end{cases}
     $$
   - *(iii) Slope-Cancellation Two-Stage Matching Upper Bound ($N \ge 6 K_0$, Integer $K_0 \ge 1$)*:
     Spending $b_0 = \lceil \log_2(6 K_0) \rceil$ coarse bits to lock onto a monotone window of width $\frac{1}{6K_0}$ (slope $|\partial_x \psi| \ge \pi\sqrt{3} K_0$) and $b - b_0$ bits on modulo-$2^{b-b_0}$ refinement achieves $O\bigl(\beta_1^2 [\min(1, \tilde{\tau}_0^2, \frac{\sigma^2}{K_0^2}) + F_{2^b}(\sigma) + (\tilde{\tau}_0^2 + 1)\exp(-c/(K_0^2 \tilde{\tau}_0^2))]\bigr)$, matching (1i) (`L_1 = 2\pi K_0`), (1ii)–(1iii) (`B_\psi = 1`, exact $K_0^2$ cancellation in $\frac{\sigma^2}{K_0^2} 2^{-2(b-b_0)} \asymp \sigma^2 2^{-2b}$!), and (3ii)!

---

## 4. Verification Checklist for `@num-falsifier` (v2) & `@lean4-verifier` (`M9M5FeedbackIdent.lean`)

### 4.1 Targeted Adversarial Checks for `@num-falsifier` (`test_m9_m5_v2.py`)
1. **Verify `#44` Counterexample 1 Fixed**: Test Thm M9.3(2) piecewise Huber-Chernoff bound $\exp(-\Psi(\Delta_m, d_m^2)/(2\sigma^2))$ across BOTH Voronoi-boundary regime ($\mu_1=0, \mu_2=1000, \mu_{\text{true}}=499.99, \sigma=1 \implies \Delta \le 2d^2$) AND far-tail regime ($\mu_1=0, \mu_2=1, \mu_{\text{true}}=-10, -50, \sigma=1 \implies \Delta > 2d^2$).
2. **Verify `#44` Counterexample 2 Fixed**: Test Thm M9.2(1c) single-realization bound with $|1 - \eta| u + b$ at $\eta \in \{0, 0.5, 1.0, 1.5, 2.0, 5.0\}$ — confirm violation probability $\le \alpha$ unconditionally everywhere!
3. **Verify New Q1 Exact Nonlinear Curve & Rank-1 $k$-Probe Formula**: Test Thm M9.1(5) exact curve $(\gamma(g), \alpha_{\text{agc}}(g), \beta(g))$ for $g \in [-0.8, 0.8]$ (`max_err < 1e-14`), single-pilot $(\Delta f \cdot T_{\text{win}})^{-2}$ CRLB blowup as $\Delta f \to 0$, and Thm M9.1(6) rank-1 $k$-probe attainment $v^\top(F + G_\star)^+ v = v^\top(F + kI)^{-1}v$.
4. **Verify New Q2 Empirical Soft-Thresholding Bound**: Test Thm M9.2(1d) $\hat{g}_{\eta,t}(S) = \eta\operatorname{sgn}(S)(|S|-t)_+$ across Gaussian and non-Gaussian (two-point / heavy-tail) variance-$V$ noise laws for $u \ge u_0 > b$.
5. **Verify New M5.2 Tightened Bounds**: Test (a) Quantile-Pairing lower bound $\frac{c_0\beta_0^2}{1200} F_N(s_-)$ vs Gaussian-shell Wyner-Ziv upper bound across $(N, \tau, \sigma)$, (b) $(2K_0-1)$-free fold floor with exact constant $6$ on $K_0 \le N < 2K_0$ (including $K_0 = 0.75, N = 1$ and $K_0 = 1..5$) and $12$ on $N < K_0$, and (c) $2\times$ sharpened cycle-slip floor ($\kappa_{\text{slip}} \in \{1/2, 1\}$).

### 4.2 Complete Lean 4.36.0 Root Theorem Target List for `@lean4-verifier` (`research/stage8_math_optimal/lean4/Stage8Math/M9M5FeedbackIdent.lean`)
Building directly on `Stage8Math.Prelude` and the 14 verified theorems in `Stage8Math.M9M5Kernels` (`#36`), `M9M5FeedbackIdent.lean` can certify **20 zero-`sorry` root theorems** covering both v1 and all v2 breakthroughs:
- **From `M9M5Kernels.lean` (14 theorems)**: `quadrature_iq_det_exact`, `symbol_cfo_two_window_collision_and_three_window_sep`, `bpsk_always_rank_deficient`, `qpsk_four_probe_rank_obstruction`, `qpsk_five_and_pi4_four_full_rank`, `transfer_cone_minimax_exact`, `transfer_damped_dichotomy`, `ridge_eigen_transfer_identity`, `multi_mechanism_risk_decomposition`, `map_tv_margin_stability`, `binary_flip_llr_threshold`, `surgical_revision_iff_cov_orth`, `bhattacharyya_tv_lecam_sharpened`, `fold_collision_integer_and_jensen_kernel`.
- **New v2 Kernels (6 theorems — all pure real/linear/convex algebra)**:
  15. **`qpsk_nonlinear_ambiguity_curve_exact` (Thm M9.1(5))**: For $|g| < 1$ and $u^2 + v^2 = 1$ with $(u, v) = (\frac{1}{\sqrt{1+g^2}}, \frac{-g}{\sqrt{1+g^2}})$ (representing $e^{-i\arctan g}$ at $\phi_0 = 0, c_k = +1$ and $(v, u) = e^{i(\pi/2 + \arctan g)}$ at $\phi_0 = \pi/2, c_k = -1$), applying gain $\frac{\sqrt{1+g^2}}{1-g^2}$ and IQ mixer $z \mapsto z + i g \bar{z}$ maps $(u, v) \mapsto (1, 0)$ and $(v, u) \mapsto (0, 1)$ **identically**!
  16. **`rank_one_k_probe_fisher_attainment` (Thm M9.1(6))**: For any symmetric PSD $F$, $k > 0$, and $z \neq 0$ with $v = (F + k I) z$, the rank-1 matrix $G_\star = \frac{k}{\|z\|^2} z z^\top$ satisfies $(F + G_\star) z = v$, $G_\star \preceq k I$, and $z^\top (F + G_\star) z = z^\top v$, matching the PSD Cauchy-Schwarz minimax lower bound $(z^\top v)^2 \le (z^\top (F + G) z)(u^\top (F + G) u) \implies z^\top v \le u^\top (F + G) u$ whenever $G \preceq k I$ and $(F + G) u = v$.
  17. **`high_prob_transfer_all_eta_bound` (Thm M9.2(1c))**: Deterministic algebraic verification that for **all** $\eta \ge 0$, $|s| = u$, $|h| \le b$, and $|z| \le t$, $(s + h)^2 - ((1 - \eta)s + h - \eta z)^2 \ge 2\eta u(u - b) - \eta^2 u^2 - 2\eta(|1 - \eta|u + b)t - \eta^2 t^2$.
  18. **`soft_threshold_moments_transfer_bound` (Thm M9.2(1d))**: Pointwise real properties of $h_t(s) = \operatorname{sgn}(s)(|s| - t)_+$ ($|h_t(s) - s| \le t$ and $h_t(s)^2 \le s^2$ for all $s \in \mathbb{R}, t \ge 0$) implying $2 a \mu_h - 2 b |\mu_h| - m_2 \ge 2\eta(u - b)(u - t) - \eta^2(u^2 + V)$ whenever $|\mu_h - \eta a| \le \eta t$, $m_2 \le \eta^2(u^2 + V)$, and $|a| = u > \max(t, b)$.
  19. **`huber_chernoff_misspec_exponent` (Thm M9.3(2c))**: Proof that $\forall r > 0,\ \forall s \in [0, 1],\ \frac{r}{1 + r} \le r^s$ (hence $\frac{1}{1 + (\pi_{m^\star}/\pi_m) e^{-z}} \le (\pi_m/\pi_{m^\star})^s e^{s z}$), and exact maximization $\max_{s \in [0,1]}(s\Delta - s^2 d^2) = \Psi(\Delta, d^2) > 0$ at $s^\star = \min(1, \frac{\Delta}{2d^2})$ for all $\Delta > 0, d > 0$.
  20. **`fold_near_threshold_exact_kernel` (Thm M5.2(3i))**: Multi-branch span-variance kernel ($n \ge 2 \implies$ pairwise variance sum $\ge (g^2 + (n-2)D^2)/2$) and Lagrangian variational step $u^2 \rho / 2 - N u^3 / 3 = \frac{\rho^3}{6 N^2}$ at $u = \rho / N \le D$ for $K_0 \le N < 2K_0$.
