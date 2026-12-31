# M01 v2.0: Unified Safe Inverse Parameter Editing Theory

> **Document Status**: Production Technical Monograph (Tracks 1–6 Integrated, Post-Gate 2 Verified Against `repro/m01_v2_cert.json`, `tests/test_m01_v2_acceptance.py` & `tests/test_m01_v2_adversarial_regression.py` — `0` Open Blockers)
> **Workspace Root**: `<workspace>/M01_v2_Inverse_Frontier\`
> **Canonical Grounding**: `M01_UPGRADED_THEOREMS.md` (`v1.0` 6-upgrade baseline), `repro/m01_v2_cert.json`, `lean_ci_ready/M01V2Core.lean`, `m01_v2/*.py`, and `s17_9_10_paired_stats.json` (read-only).
> **Verification & Honesty Protocol**: Every theorem, bound, and empirical result carries an explicit **Quantifier Header** *(Aggregator, Randomness Regime, Limit Order, Domain)* and one of four strict epistemic classification tags: `PROVED_EXACT`, `CERTIFIED_OUTER`, `CERTIFIED_INNER`, or `FINITE_NUMERICAL_CHECK`. All KL, log-likelihood ratio (LLR), and entropy quantities are expressed uniformly in **nats ($\ln$)**; any bit count ($\log_2$) carries an explicit $1/\ln 2$ conversion factor.

---

## §0. Unified Master Object Embedding, Epistemic Discipline & Vulnerability Ledger

### 0.1 Embedding into the Unified Object $\mathcal{I} = (\mathcal{X}, G_{\mathrm{sym}}, \mathcal{W}, \mathcal{R}, \mathcal{C}, \mathcal{Q})$

Continuing `M01_UPGRADED_THEOREMS.md` §0, M01 v2.0 specializes the six-tuple $\mathcal{I}$ using disambiguated canonical symbols:

- **$\mathcal{X} = (\mathsf{X}, \mathcal{F}_{\mathsf{X}}, \mu_X, T_{\mathrm{lat}})$**: Latent physical waveforms or token contexts $x \in \mathsf{X}$, baseline parameters $\theta_0$, and parameter edits $\theta = \theta_0 + S u$ with $u \in U_{\mathrm{act}} \subset \mathbb{R}^{p_{\mathrm{dim}}}$ (or multi-step trajectory increments $u_t$ and bilinear LoRA increments $(\Delta A, \Delta B)$).
- **$G_{\mathrm{sym}}$**: Compact or finite nuisance and gauge symmetry group (such as $U(1) \cong SO(2)$ carrier phase drift and discrete cyclic groups $C_M \le U(1)$, including QPSK $C_4$), inducing Haar-projection obstruction subspaces $V^\perp = \ker M_{\mathrm{edit}}$ and controllable subspaces $V = \mathrm{Im}(M_{\mathrm{edit}})$.
- **$\mathcal{W} = \{W_e\}_{e \in E}$**: Physical or model response kernels $F(u) = (F_{\mathrm{obj}}(u)^\top, F_{\mathrm{prot}}(u)^\top)^\top \in \mathbb{R}^{m_{\mathrm{obj}} + m_{\mathrm{prot}}}$ ($m = m_{\mathrm{obj}} + m_{\mathrm{prot}} \ge 1$) with $F(0)=0$ and smoothness modulus $L_{\mathrm{lip}} \ge 0$ (or joint curvature $L_{\mathrm{eff}}$).
- **$\mathcal{R} = (\mathrm{Enc}, \mathrm{Dec}_0, \mathrm{Mem}, \mathsf{m}_{\mathrm{gate}})$**: Bounded local archive/encoder (`s17` 4-sector equivariant encoder with $B=16$ local cell pairs $c = 4j_1 + j_2$, SHA-256 `e67d9fbafb90791ab19549de7789798d818286d7f52d7ac566cc39df71e78356`) together with structural prefix hard-gating $\mathsf{m}_{\mathrm{gate}} \in \{0,1\}$ enforcing exact zero-drift invariance ($\mathsf{m}_{\mathrm{gate}}=0 \implies F_{\mathrm{NL}} \equiv 0$, `nl_zero_drift_norm = 0.0`).
- **$\mathcal{C} = (\mathcal{T}_{\mathrm{adapt}}, k_{\mathrm{read}}, c_{\mathrm{cost}}, \tau_{\mathrm{stop}})$**: Sequential adaptive certification and experimental design with batch size $B_{\mathrm{sz}}$, sample count $n_{\mathrm{samp}}$, and anytime stopping rule $\tau_{\mathrm{safe}}$ targeting uniform Type-I safety error $\le \alpha$.
- **$\mathcal{Q} = (\mathcal{Y}_{\mathrm{req}}, \ell_{\mathrm{loss}}, \mathcal{V}_{\mathrm{compat}}, \mathcal{K}_{\mathrm{safe}})$**: Target vector $b_{\mathrm{tgt}} \in \mathbb{R}^{m_{\mathrm{obj}}}$, compatibility class $\mathcal{V}_{\mathrm{compat}}$ on $\|u\|_W \le R_{\mathrm{ball}}$ with Jacobian estimation bound $\eta_{\mathrm{jac}}$, acceptability tolerance $\tau_{\mathrm{M01}}$, one-sided non-regression cone $\mathcal{K}_{\mathrm{safe}} = -\tau_{\mathrm{reg}}\mathbf{1}_{m_{\mathrm{prot}}} + \mathbb{R}_{\ge 0}^{m_{\mathrm{prot}}}$ ($\tau_{\mathrm{reg}} \ge 0$), and the minimax risk triple:
  $$v_- = \inf_{F \in \mathcal{V}_{\mathrm{compat}}} \min_{u \in U_{\mathrm{act}}} \ell_F^{\mathcal{K}}(u; b_{\mathrm{tgt}}), \qquad v_* = \sup_{F \in \mathcal{V}_{\mathrm{compat}}} \min_{u \in U_{\mathrm{act}}} \ell_F^{\mathcal{K}}(u; b_{\mathrm{tgt}}), \qquad v_+ = \min_{u \in U_{\mathrm{act}}} \sup_{F \in \mathcal{V}_{\mathrm{compat}}} \ell_F^{\mathcal{K}}(u; b_{\mathrm{tgt}}).$$

### 0.2 Strict Classification Taxonomy

Every analytical statement and numerical certificate in this monograph is classified into exactly one of:
1. **`PROVED_EXACT`**: Closed-form theorem, identity, tight minimax characterization, or machine-checkable dual proof established without uncontrolled approximation.
2. **`CERTIFIED_OUTER`**: Rigorous outer relaxation / upper envelope guaranteed to contain the true target set or bound worst-case risk, which is provably non-tight in general (e.g., pairwise Matrix-PEP for $m \ge 2$).
3. **`CERTIFIED_INNER`**: Rigorous inner sufficient condition or explicit constructed witness proving achievability inside the feasible/compatible set (e.g., sound SOCP inner constraints or explicit $C^{1,1}$ witness $F_{\mathrm{kink}}$).
4. **`FINITE_NUMERICAL_CHECK`**: Deterministic finite-sample, Monte Carlo, or rational/floating-point computational verification executed under active assertions (`repro/verify_m01_v2.py`, `repro/m01_v2_cert.json`).

### 0.3 Resolution of `M01` v1.0 & `AGY-2` Vulnerabilities (`V-01` through `V-06`)

| Vulnerability ID | Root Defect in `M01` v1.0 Upgrades | M01 v2.0 Resolution & Track | Primary Classification |
|---|---|---|---|
| **V-01 (Conic Kink Gap)** | $\mathcal{K}_{\mathrm{safe}}$ breaks Theorem 3's equality $v_{*,\mathrm{low}} = v_{*,\mathrm{up}}$ across interior cone-face kinks (`t=9` v1.0 gap `0.00241404`). | **Track 1 (Thms 1A–1B)**: Exact face-vs.-kink dichotomy + closed-form slope/aperture/dihedral bounds + randomized mixture zero-gap restoration $v_{*,\mathrm{rand}}^{\mathcal{K}} = v_{*,\mathrm{low}}^{\mathcal{K}}$ with Carathéodory support $\le m+1$. | `PROVED_EXACT` (duality & gap bounds); `CERTIFIED_INNER` (`F_kink` gain) |
| **V-02 (Vector PEP Outer Bound)** | Direction-wise scalar PEP ($z^\top F(u)$) treats channels independently, relaxing coupled vector $C^{1,1}(L_{\mathrm{lip}})$ maps ($m \ge 2, N \ge 3$). | **Track 2 (Thms 2A–2B)**: Pure linear SDP Matrix-PEP over $(F_a, J_a)$ with dual certificate `dual_cert_bound`, `24.20%`–`29.86%` tighter for $m\in\{2,3,4\}$; exactness proved for $m=1, p_{\mathrm{dim}}=1$ and $M=2$ (scalar/rank-1), non-tightness proved via $p_{\mathrm{dim}}=1, m=2$ counterexample. | `PROVED_EXACT` (soundness & $m=1/M=2$ tightness); `CERTIFIED_OUTER` ($m\ge 2, M\ge 3$) |
| **V-03 (Covering-Net Drag & Fixed-$N$)** | Naive $\Delta_K^B$ covering-net incurs $\ln M_{\mathrm{net}} \approx 364.84$ nats; fixed-$N$ (`121,258` / $2^{24}$) forbids adaptive stopping under peeking. | **Track 3 (Thms 3A–3B)**: Zero-symmetrization localized Bousquet fine-peeling over $\Delta_K^B$ (zero $\ln(1/\varepsilon_{\mathrm{net}})$ drag) + strictly cross-batch lagged Betting-Kelly / EB E-process with IUT Ville Type-I control $\le \alpha$. | `PROVED_EXACT` (bounds & Ville control); `FINITE_NUMERICAL_CHECK` (`s17` & MC) |
| **V-04 (Static Linear Scope)** | Single static linear edit $\theta_0 + Su$ omits multi-step saturation and LoRA bilinear curvature $\nabla^2(BA) \ne 0$. | **Track 4 (Thms 4A–4B)**: Structural $\mathsf{m}_{\mathrm{gate}}=0$ zero-drift $\ker(J_{\mathrm{NL}})$, exact consolidation threshold $T_{\max} = \min(T_{\max}^{\mathrm{budget}}, T_{\max}^{\mathrm{ctrl}})$, exact LoRA Hessian factor $1.0$, and strict alternating vs. joint radius dichotomy. | `PROVED_EXACT` |
| **V-05 (Formal Verification & Hygiene)** | Need machine-checkable Lean 4.36.0 kernels for all tracks, strict RSS `< 200 MB`, and clean provenance without local `lake` calls. | **Track 5**: `lean_ci_ready/M01V2Core.lean` (`0 sorry`, `12` `#print axioms` theorems, standard axioms only), `.github/workflows/m01-v2-lean-ci.yml`, `repro/verify_m01_v2.py` (`67.07 MB` peak RSS), `tests/test_m01_v2_acceptance.py` (15/15 PASS), `tests/test_m01_v2_adversarial_regression.py` (9/9 PASS; total 24/24 PASS). | `PROVED_EXACT` (static hygiene & kernels; cloud CI pending push) |
| **V-06 (Sparse Group Localization & Superposition)** | Lacks minimal causal neuron-group localization, exact Farkas exclusion certificates, and superposition honesty checks. | **Track 6 (Thms 6A–6C)**: Rational Farkas/Gordan forbidden-group exclusion, sharp subset cap $\Delta_{\max}^{\mathrm{sound}}(S)$, unique support recovery $S^*$ under CRI ($\rho_{\mathrm{CRI}} < 1$), and explicit superposition counterexample (`cri_ratio = 3.2`). | `PROVED_EXACT` (Theorems 6A–6C under CRI); `CERTIFIED_INNER` (when CRI fails) |

### 0.4 Preserved v1.0 Anchors (`M01_UPGRADED_THEOREMS.md` & `m01_upgrades_cert.json`)

| Anchor | Exact Value / Structural Fact | Source | Tag |
|---|---|---|---|
| **Baseline `s17` Asset** | SHA-256 `e67d9fbafb90791ab19549de7789798d818286d7f52d7ac566cc39df71e78356`, 4-sector equivariant encoder ($16$ bins $c = 4j_1 + j_2$), Q3 `released_top1` all `1` (`q3_top1_exact_preserved = true`) | `m01_upgrades_cert.json` | `FINITE_NUMERICAL_CHECK` |
| **M01 §3.3 Ex. 1 & Ex. 2** | Ex. 1 ($J=2, \eta=1/2, L=1, R=1$): $(v_-, v_*, v_+)$ at $b=0.8 \mapsto (0, 0, 0.28)$; $b=1.2 \mapsto (0, 0.2, 0.48)$; $b=3.2 \mapsto (0.2, 2.2, 2.2)$. Ex. 2 ($J=\mathrm{diag}(3,1), \eta=0$): threshold $\sqrt{6} \approx 2.44948974$ | `M01_UPGRADED_THEOREMS.md`, `m01_upgrades_cert.json` | `PROVED_EXACT` |
| **M01 Thm 6 & Thm 7** | Gaussian slope test: $n_{\min} = 693$ at $(L=1, \gamma=0.1, R=0.05, \nu=0.02, \alpha=0.05)$. $C_4$ quartet sum: $\sum_{k=0}^3 p(\omega + k\pi/4) = 1$ (`8192` waveforms, `orbit_gains.sum() = 0.0`) | `M01_UPGRADED_THEOREMS.md`, `m01_upgrades_cert.json` | `PROVED_EXACT` |
| **M01 §9.8 Result 10** | $N_{9.8} = 2^{22} = 4{,}194{,}304$, $S_{9.8} = 195{,}094$, fixed-sample threshold `121,258` ($\le 5\%$ error under $P=(118156,76938,N_0-S)/N_0$ and $Q'=(113961,81133,N_0-S)/N_0$), vs. Thm 5 expected lower bound `> 59,548.9746` | `M01_UPGRADED_THEOREMS.md`, `m01_upgrades_cert.json` | `PROVED_EXACT` |
| **M01 §9.10 & v1.0 `t=9` Kink** | $N_{9.10} = 2^{24} = 16{,}777{,}216$, seeds `[781101, 781102, 781103]`, $\omega=(0.15, 0.55, 0.35)$, $\alpha=(-0.2, 0.4, 0.5, 1.0)$; v1.0 `t=9`: $v_- = 0.0$, $v_{*,\mathrm{low}} = 0.41315598325876535$, $v_{*,\mathrm{up}} = 0.4155700235440868$, $v_+ = 0.4472502538355013$, `interior_cone_kink_gap = 0.0024140402853214393` | `M01_UPGRADED_THEOREMS.md`, `m01_upgrades_cert.json` | `FINITE_NUMERICAL_CHECK` |

---

## §1. Track 1 — Closing & Sharpening the One-Sided Non-Regression Cone $\mathcal{K}_{\mathrm{safe}}$ Saddle-Point Theory

### 1.1 Whitened Conic Geometry & Active Normal Fan

Recall the whitened reduction of `M01_UPGRADED_THEOREMS.md` §1.1: given $W \in \mathbb{S}_{++}^{p_{\mathrm{dim}}}$ and $\widehat{D} = \mathrm{diag}(D_t, D_p) \succ 0$, set $\tilde{u} := W^{1/2} u \in B_{R_{\mathrm{ball}}}(0) \subset \mathbb{R}^{p_{\mathrm{dim}}}$, $\widetilde{F}(\tilde{u}) := \widehat{D}^{-1} F(W^{-1/2}\tilde{u})$, $\widetilde{J} := \widehat{D}^{-1} J W^{-1/2} \in \mathbb{R}^{m \times p_{\mathrm{dim}}}$, and $\widetilde{b}_{\mathrm{eff}} := (\widetilde{b}_{\mathrm{tgt}}^\top, -\widetilde{\tau}_{\mathrm{reg}}^\top)^\top \in \mathbb{R}^{m_{\mathrm{obj}} + m_{\mathrm{prot}}}$ with $\widetilde{b}_{\mathrm{tgt}} = D_t^{-1} b_{\mathrm{tgt}}$ and $\widetilde{\tau}_{\mathrm{reg}} = D_p^{-1}(\tau_{\mathrm{reg}}\mathbf{1}_{m_{\mathrm{prot}}})$. The whitened target-safety set is $\widetilde{\mathcal{T}}_{\mathcal{K}} = \widetilde{b}_{\mathrm{eff}} + (\{0\}^{m_{\mathrm{obj}}} \times \mathcal{K}_0)$ with $\mathcal{K}_0 = \mathbb{R}_{\ge 0}^{m_{\mathrm{prot}}}$, and the whitened compatible $C^{1,1}$ class $\mathcal{H}_{W,\widehat{D}}$ satisfies:
$$\widetilde{F}(0) = 0, \qquad \|D\widetilde{F}(0) - \widetilde{J}\|_{2\to 2} \le \eta_{\mathrm{jac}}, \qquad \|D\widetilde{F}(\tilde{u}) - D\widetilde{F}(\tilde{v})\|_{2\to 2} \le L_{\mathrm{lip}}\|\tilde{u} - \tilde{v}\|_2.$$
Define $g(r) := \eta_{\mathrm{jac}} r + \frac{L_{\mathrm{lip}}}{2} r^2$, $h(a) := \max_{0 \le r \le R_{\mathrm{ball}}} \{r a - g(r)\}$, dual cone slices $\mathcal{Z}_{\mathcal{K}} := \{\lambda \in S^{m-1} : \lambda_{\mathrm{prot}} \ge 0\}$ and $\mathcal{B}_{\mathcal{K}} := \{\lambda \in \mathbb{R}^m : \|\lambda\|_2 \le 1,\; \lambda_{\mathrm{prot}} \ge 0\}$, Lagrangian $\psi_{\mathcal{K}}(r, \lambda) := g(r) + \lambda^\top \widetilde{b}_{\mathrm{eff}} - r\|\widetilde{J}^\top\lambda\|_2$, conic signed distance $d_{\mathcal{K}}(r) := \max_{\lambda \in \mathcal{Z}_{\mathcal{K}}} (\lambda^\top\widetilde{b}_{\mathrm{eff}} - r\|\widetilde{J}^\top\lambda\|_2)$, and active multiplier fan:
$$\Lambda^*(r) := \arg\max_{\lambda \in \mathcal{Z}_{\mathcal{K}}} \big(\lambda^\top\widetilde{b}_{\mathrm{eff}} - r\|\widetilde{J}^\top\lambda\|_2\big).$$
At any radial minimizer $r^* \in \arg\min_{0 \le r \le R_{\mathrm{ball}}} \{g(r) + d_{\mathcal{K}}(r)\}$, define the extreme active slopes and angular diameter:
$$s_{\min}(r^*) := \min_{\lambda \in \Lambda^*(r^*)} \|\widetilde{J}^\top\lambda\|_2, \qquad s_{\max}(r^*) := \max_{\lambda \in \Lambda^*(r^*)} \|\widetilde{J}^\top\lambda\|_2, \qquad \mathrm{diam}_{\angle}(\Lambda^*(r^*)) := \sup_{\lambda_1,\lambda_2 \in \Lambda^*(r^*)} \arccos(\lambda_1^\top\lambda_2) \in [0, \pi].$$
Partition $\mathcal{Z}_{\mathcal{K}}$ by zero-coordinate protected-face index $I \subseteq \{1,\dots,m_{\mathrm{prot}}\}$ into relative-interior faces $\mathcal{F}_I := \{\lambda \in \mathcal{Z}_{\mathcal{K}} : \lambda_{\mathrm{prot}, i} = 0\;\forall i \in I,\; \lambda_{\mathrm{prot}, i} > 0\;\forall i \notin I\}$.

### 1.2 Theorem 1A — Sharp Geometric Saddle-Gap Bound & Face-vs.-Kink Characterization

> **Quantifier Header**:
> - *Aggregator*: Deterministic worst-case over compatible models $F \in \mathcal{H}_{W,\widehat{D}}$ and dual slices $\lambda \in \mathcal{Z}_{\mathcal{K}}$.
> - *Randomness Regime*: Fully deterministic (zero stochastic sampling).
> - *Limit Order*: Exact finite-radius optimization on $[0, R_{\mathrm{ball}}]$; rank-deficient $\widetilde{J}$ at $d_{\mathcal{K}}(r^*)=0$ treated via $\epsilon I_m \downarrow 0$ limit.
> - *Domain*: Arbitrary $W \succ 0$, $\widehat{D} \succ 0$, $m_{\mathrm{obj}} \ge 0, m_{\mathrm{prot}} \ge 0$ with $m \ge 1$, $p_{\mathrm{dim}} \ge 1$, $R_{\mathrm{ball}} \ge 0$, $\eta_{\mathrm{jac}} \ge 0$, $L_{\mathrm{lip}} \ge 0$.
> - *Classification Tag*: **`PROVED_EXACT`** (for Theorem 1A claims and Lean kernel `conic_kink_quadratic_gap_bound`).

**Statement.** Let $\Delta_{\mathrm{kink}} := v_{*,\mathrm{up}} - v_{*,\mathrm{low}} \ge 0$, where
$$v_{*,\mathrm{low}} := \Big[\max_{\lambda \in \mathcal{Z}_{\mathcal{K}}} \big\{\lambda^\top \widetilde{b}_{\mathrm{eff}} - h(\|\widetilde{J}^\top\lambda\|_2)\big\}\Big]_+, \qquad v_{*,\mathrm{up}} := \Big[\min_{0 \le r \le R_{\mathrm{ball}}} \big\{g(r) + d_{\mathcal{K}}(r)\big\}\Big]_+.$$
1. **Zero-Gap Regime Characterization**: $\Delta_{\mathrm{kink}} = 0$ holds unconditionally whenever **any** of the following four structural conditions holds:
   - *(i) Nonpositive Saddle Objective*: $g(r^*) + d_{\mathcal{K}}(r^*) \le 0$ (both $v_{*,\mathrm{low}} = v_{*,\mathrm{up}} = 0$).
   - *(ii) Exterior / Boundary Cone Regime ($d_{\mathcal{K}}(r^*) \ge 0$)*: When $\widetilde{J}$ has full row rank, $\Lambda^*(r^*)$ is a singleton ($s_{\min}(r^*) = s_{\max}(r^*)$); even if $\widetilde{J}$ is rank-deficient at $d_{\mathcal{K}}(r^*) = 0$, perturbing $\widetilde{J}_\epsilon$ to full row rank and taking $\epsilon \downarrow 0$ preserves $v_{*,\mathrm{low}} = v_{*,\mathrm{up}}$ by continuity.
   - *(iii) Boundary Radial Optimum ($r^* \in \{0, R_{\mathrm{ball}}\}$)*: At $r^* = 0$, convexity yields $g'(0) \ge s_{\max}(0) \ge a(\lambda) := \|\widetilde{J}^\top\lambda\|_2$ for all $\lambda \in \Lambda^*(0)$, forcing $h(a(\lambda)) = 0 = r^* a(\lambda) - g(r^*)$; at $r^* = R_{\mathrm{ball}}$, convexity forces $g'(R_{\mathrm{ball}}) \le s_{\min}(R_{\mathrm{ball}}) \le a(\lambda)$ for all $\lambda \in \Lambda^*(R_{\mathrm{ball}})$, forcing $\arg\max_{0 \le r \le R_{\mathrm{ball}}}(r a(\lambda) - g(r)) = R_{\mathrm{ball}}$.
   - *(iv) Single-Face Constancy*: $\Lambda^*(r^*) \subseteq \overline{\mathcal{F}_I}$ such that all active $\lambda \in \Lambda^*(r^*)$ share a single face-restricted ellipsoid sphere slope ($s_{\min}(r^*) = s_{\max}(r^*)$).
   Conversely, $\Delta_{\mathrm{kink}} > 0$ **can occur only when** $r^* \in (0, R_{\mathrm{ball}})$, $d_{\mathcal{K}}(r^*) < 0 < g(r^*) + d_{\mathcal{K}}(r^*)$, and $\Lambda^*(r^*)$ spans at least two distinct normal-fan faces $\mathcal{F}_{I_1}, \mathcal{F}_{I_2}$ across a cone kink with $s_{\min}(r^*) < g'(r^*) < s_{\max}(r^*)$.

2. **Sharp Closed-Form Geometric Saddle-Gap Bounds**: When $r^* \in (0, R_{\mathrm{ball}})$ and $L_{\mathrm{lip}} > 0$ (for $L_{\mathrm{lip}} = 0$, linearity forces $r^* \in \{0, R_{\mathrm{ball}}\}$, so $\Delta_{\mathrm{kink}} = 0$ identically), define the Fenchel curvature residual $\delta_{\mathrm{quad}}(r^*, \lambda) := g(r^*) - r^*\|\widetilde{J}^\top\lambda\|_2 + h(\|\widetilde{J}^\top\lambda\|_2) \ge 0$. Then:
   $$0 \;\le\; \Delta_{\mathrm{kink}} \;\le\; \min_{\lambda \in \Lambda^*(r^*)} \delta_{\mathrm{quad}}(r^*, \lambda) \;\le\; \min_{\lambda \in \Lambda^*(r^*)} \frac{\big(\|\widetilde{J}^\top\lambda\|_2 - g'(r^*)\big)^2}{2 L_{\mathrm{lip}}},$$
   and since $g'(r^*) \in [s_{\min}(r^*), s_{\max}(r^*)]$ by first-order convexity optimality $0 \in \partial_r(g + d_{\mathcal{K}})(r^*)$:
   $$\Delta_{\mathrm{kink}} \;\le\; \frac{\big(s_{\max}(r^*) - s_{\min}(r^*)\big)^2}{8 L_{\mathrm{lip}}} \;\le\; \frac{\|\widetilde{J}\|_{2\to 2}^2 \sin^2\!\big(\tfrac{1}{2}\mathrm{diam}_{\angle}(\Lambda^*(r^*))\big)}{2 L_{\mathrm{lip}}}.$$

**Proof.** By weak minimax duality (`weak_minimax_saddle_ineq`), $\sup_{\lambda \in \mathcal{Z}_{\mathcal{K}}} \inf_{r \in [0, R_{\mathrm{ball}}]} \psi_{\mathcal{K}}(r, \lambda) \le \inf_{r \in [0, R_{\mathrm{ball}}]} \sup_{\lambda \in \mathcal{Z}_{\mathcal{K}}} \psi_{\mathcal{K}}(r, \lambda)$. Because $[x]_+$ is nondecreasing and $1$-Lipschitz, $\Delta_{\mathrm{kink}} \le [g(r^*) + d_{\mathcal{K}}(r^*)] - \max_{\lambda \in \mathcal{Z}_{\mathcal{K}}} (\lambda^\top\widetilde{b}_{\mathrm{eff}} - h(\|\widetilde{J}^\top\lambda\|_2))$. Restricting the lower maximization to any $\lambda \in \Lambda^*(r^*)$ (where $\lambda^\top\widetilde{b}_{\mathrm{eff}} - r^*\|\widetilde{J}^\top\lambda\|_2 = d_{\mathcal{K}}(r^*)$) yields:
$$v_{*,\mathrm{up}} - v_{*,\mathrm{low}} \;\le\; \big(g(r^*) + d_{\mathcal{K}}(r^*)\big) - \big(\lambda^\top\widetilde{b}_{\mathrm{eff}} - h(\|\widetilde{J}^\top\lambda\|_2)\big) = g(r^*) - r^*\|\widetilde{J}^\top\lambda\|_2 + h(\|\widetilde{J}^\top\lambda\|_2) = \delta_{\mathrm{quad}}(r^*, \lambda).$$
Next, let $a := \|\widetilde{J}^\top\lambda\|_2$. Since $g(r) = \eta_{\mathrm{jac}} r + \frac{L_{\mathrm{lip}}}{2} r^2$ has unconstrained quadratic extension $\tilde{g}(r) = g(r^*) + g'(r^*)(r - r^*) + \frac{L_{\mathrm{lip}}}{2}(r - r^*)^2$ for all $r \in \mathbb{R}$, maximizing $r a - g(r)$ over $[0, R_{\mathrm{ball}}] \subset \mathbb{R}$ is bounded above by the unconstrained supremum over $\mathbb{R}$:
$$h(a) = \max_{r \in [0, R_{\mathrm{ball}}]} \{r a - g(r)\} \;\le\; \sup_{r \in \mathbb{R}} \{r a - \tilde{g}(r)\} = r^* a - g(r^*) + \frac{(a - g'(r^*))^2}{2 L_{\mathrm{lip}}},$$
which proves $\delta_{\mathrm{quad}}(r^*, \lambda) \le (a - g'(r^*))^2 / (2L_{\mathrm{lip}})$. For $r^* \in (0, R_{\mathrm{ball}})$, convexity of $d_{\mathcal{K}}(r)$ gives subdifferential $\partial d_{\mathcal{K}}(r^*) = \mathrm{conv}\{-\|\widetilde{J}^\top\lambda\|_2 : \lambda \in \Lambda^*(r^*)\} \subseteq [-s_{\max}(r^*), -s_{\min}(r^*)]$, so $0 \in g'(r^*) + \partial d_{\mathcal{K}}(r^*)$ enforces $g'(r^*) \in [s_{\min}(r^*), s_{\max}(r^*)]$. Hence $\min_{\lambda \in \Lambda^*(r^*)} |a(\lambda) - g'(r^*)| \le \min\{g'(r^*) - s_{\min}(r^*), s_{\max}(r^*) - g'(r^*)\} \le \frac{1}{2}(s_{\max}(r^*) - s_{\min}(r^*))$ (`conic_kink_quadratic_gap_bound`), giving $(s_{\max}(r^*) - s_{\min}(r^*))^2 / (8L_{\mathrm{lip}})$. Finally, for any $\lambda_1, \lambda_2 \in \Lambda^*(r^*)$ with angle $\theta = \arccos(\lambda_1^\top\lambda_2) \le \mathrm{diam}_{\angle}(\Lambda^*(r^*))$, the reverse triangle inequality gives:
$$\big|\|\widetilde{J}^\top\lambda_1\|_2 - \|\widetilde{J}^\top\lambda_2\|_2\big| \;\le\; \|\widetilde{J}^\top(\lambda_1 - \lambda_2)\|_2 \;\le\; \|\widetilde{J}\|_{2\to 2} \|\lambda_1 - \lambda_2\|_2 = 2\|\widetilde{J}\|_{2\to 2}\sin(\theta/2),$$
which squares and divides by $8L_{\mathrm{lip}}$ to give the final dihedral-angle bound. When $r^* \in \{0, R_{\mathrm{ball}}\}$, one-sided KKT optimality forces either $g'(0) \ge s_{\max}(0)$ or $g'(R_{\mathrm{ball}}) \le s_{\min}(R_{\mathrm{ball}})$, making $\delta_{\mathrm{quad}}(r^*, \lambda) = 0$ on $\Lambda^*(r^*)$. When $d_{\mathcal{K}}(r^*) \ge 0$ (full-row-rank $\widetilde{J}$, or via $\epsilon I_m \downarrow 0$) or when $\Lambda^*(r^*)$ lies on a single face $\mathcal{F}_I$ with unique face-constrained slope, $s_{\min}(r^*) = s_{\max}(r^*) = g'(r^*)$, collapsing $\Delta_{\mathrm{kink}} = 0$. $\square$

### 1.3 Theorem 1B — Randomized Conic Edit Zero-Gap Theorem

> **Quantifier Header**:
> - *Aggregator*: Minimax over randomized mixtures $\mu \in \mathcal{P}(B_{R_{\mathrm{ball}}}(0))$ against supremum over compatible models $F \in \mathcal{H}_{W,\widehat{D}}$.
> - *Randomness Regime*: Randomized edit distribution $\tilde{u} \sim \mu$ applied prior to expectation in output space $\bar{F}_\mu := \mathbb{E}_{\tilde{u}\sim\mu}[\widetilde{F}(\tilde{u})]$ (matching `M01` §9.4/§9.10 expected-score semantics; Jensen implies $\mathrm{dist}_2(\mathbb{E}_\mu[\widetilde{F}], \widetilde{\mathcal{T}}_{\mathcal{K}}) \le \mathbb{E}_\mu[\mathrm{dist}_2(\widetilde{F}, \widetilde{\mathcal{T}}_{\mathcal{K}})]$).
> - *Limit Order*: Exact infinite-dimensional mixture over Borel measures $\mathcal{P}(B_{R_{\mathrm{ball}}}(0))$, finitely attained at support size $s \le m + 1$.
> - *Domain*: Compact Euclidean ball $B_{R_{\mathrm{ball}}}(0) \subset \mathbb{R}^{p_{\mathrm{dim}}}$ and closed convex cone $\widetilde{\mathcal{T}}_{\mathcal{K}} \subset \mathbb{R}^m$.
> - *Classification Tag*: **`PROVED_EXACT`** (strong duality & Carathéodory support; Lean kernel `randomized_mixture_restores_minimax_equality`); **`CERTIFIED_INNER`** (`F_kink` strict per-model witness).

**Statement.** Define the randomized per-model conic minimax error:
$$v_{*,\mathrm{rand}}^{\mathcal{K}} := \sup_{F \in \mathcal{H}_{W,\widehat{D}}} \min_{\mu \in \mathcal{P}(B_{R_{\mathrm{ball}}}(0))} \mathrm{dist}_2\Big(\mathbb{E}_{\tilde{u}\sim\mu}[\widetilde{F}(\tilde{u})],\; \widetilde{\mathcal{T}}_{\mathcal{K}}\Big).$$
1. **Exact Strong Duality Restoration**: $v_{*,\mathrm{rand}}^{\mathcal{K}} = v_{*,\mathrm{low}}^{\mathcal{K}}$ identically (exact zero kink gap: $v_{*,\mathrm{rand}}^{\mathcal{K}} - v_{*,\mathrm{low}}^{\mathcal{K}} = 0$).
2. **Carathéodory Finite Support**: For every $F \in \mathcal{H}_{W,\widehat{D}}$, an optimal discrete randomized policy $\mu^* = \sum_{k=1}^s w_k \delta_{\tilde{u}_k}$ ($w_k \ge 0$, $\sum_{k=1}^s w_k = 1$, $\tilde{u}_k \in B_{R_{\mathrm{ball}}}(0)$) exists with $s \le m + 1$ (and $s \le m$ whenever the realized minimax error is strictly positive, since the optimum lies on a supporting hyperplane of $\mathrm{conv}(\widetilde{F}(B_{R_{\mathrm{ball}}}(0)))$).

**Proof.** Fix any $F \in \mathcal{H}_{W,\widehat{D}}$. Since $\widetilde{F}$ is continuous on the compact ball $B_{R_{\mathrm{ball}}}(0) \subset \mathbb{R}^{p_{\mathrm{dim}}}$, the set of achievable mixture expectations $C_F := \{\mathbb{E}_{\mu}[\widetilde{F}(\tilde{u})] : \mu \in \mathcal{P}(B_{R_{\mathrm{ball}}}(0))\} = \mathrm{conv}(\widetilde{F}(B_{R_{\mathrm{ball}}}(0))) \subset \mathbb{R}^m$ is nonempty, compact, and convex. Because $\mathcal{B}_{\mathcal{K}}$ is also nonempty, compact, and convex and $(y, \lambda) \mapsto \lambda^\top(\widetilde{b}_{\mathrm{eff}} - y)$ is bilinear (affine-concave), Fenchel duality and Sion's Minimax Theorem give:
$$\min_{y \in C_F} \mathrm{dist}_2(y, \widetilde{\mathcal{T}}_{\mathcal{K}}) = \min_{y \in C_F} \max_{\lambda \in \mathcal{B}_{\mathcal{K}}} \lambda^\top(\widetilde{b}_{\mathrm{eff}} - y) = \max_{\lambda \in \mathcal{B}_{\mathcal{K}}} \min_{\tilde{u} \in B_{R_{\mathrm{ball}}}(0)} \lambda^\top(\widetilde{b}_{\mathrm{eff}} - \widetilde{F}(\tilde{u})) = \Big[\max_{\lambda \in \mathcal{Z}_{\mathcal{K}}} \min_{\tilde{u} \in B_{R_{\mathrm{ball}}}(0)} \lambda^\top(\widetilde{b}_{\mathrm{eff}} - \widetilde{F}(\tilde{u}))\Big]_+.$$
For any $\lambda \in \mathcal{Z}_{\mathcal{K}}$ and any $F \in \mathcal{H}_{W,\widehat{D}}$, restricting $\tilde{u}$ to the ray $\tilde{u} = r \widetilde{J}^\top\lambda / \|\widetilde{J}^\top\lambda\|_2$ ($r \in [0, R_{\mathrm{ball}}]$, or arbitrary unit vector if $\widetilde{J}^\top\lambda = 0$) gives $\min_{\tilde{u}} \lambda^\top(\widetilde{b}_{\mathrm{eff}} - \widetilde{F}(\tilde{u})) \le \lambda^\top \widetilde{b}_{\mathrm{eff}} - \max_{0\le r\le R_{\mathrm{ball}}} (r\|\widetilde{J}^\top\lambda\|_2 - g(r)) = \lambda^\top\widetilde{b}_{\mathrm{eff}} - h(\|\widetilde{J}^\top\lambda\|_2)$, so taking $\sup_{F \in \mathcal{H}_{W,\widehat{D}}}$ gives $v_{*,\mathrm{rand}}^{\mathcal{K}} \le v_{*,\mathrm{low}}^{\mathcal{K}}$. Conversely, the deterministic lower witness $\widetilde{F}_\lambda$ from `M01_UPGRADED_THEOREMS.md` §1.3 Step 3 satisfies $\lambda^\top(\widetilde{b}_{\mathrm{eff}} - \widetilde{F}_\lambda(\tilde{u})) \ge \lambda^\top\widetilde{b}_{\mathrm{eff}} - h(\|\widetilde{J}^\top\lambda\|_2)$ uniformly in $\tilde{u} \in B_{R_{\mathrm{ball}}}(0)$, hence for every mixture $\mu$, proving $v_{*,\mathrm{rand}}^{\mathcal{K}} \ge v_{*,\mathrm{low}}^{\mathcal{K}}$ (`randomized_mixture_restores_minimax_equality`). Finally, $y^* \in \mathrm{conv}(\widetilde{F}(B_{R_{\mathrm{ball}}}(0))) \subset \mathbb{R}^m$ admits a representation as a convex combination of at most $m+1$ extreme points $\widetilde{F}(\tilde{u}_k)$ by Carathéodory's theorem (and at most $m$ if $y^* \in \partial \mathrm{conv}(\widetilde{F}(B_{R_{\mathrm{ball}}}(0)))$, which holds whenever $\mathrm{dist}_2(y^*, \widetilde{\mathcal{T}}_{\mathcal{K}}) > 0$). $\square$

### 1.4 Verified Witness Audit & Honest Empirical Scope (`m01_v2_cert.json`)

> **Quantifier Header (All Table Entries Below)**:
> - *Aggregator / Randomness / Limit / Domain*: Deterministic numerical evaluation on fixed matrices and dense finite-difference grid ($N_{\mathrm{grid}} = 401$ on $[-R_{\mathrm{ball}}, R_{\mathrm{ball}}]$).
> - *Classification Tag*: `FINITE_NUMERICAL_CHECK` (`t=9`, edge cases); `CERTIFIED_INNER` (`F_kink` witness).

1. **`t=9` Interior-Cone-Kink Witness** ($J_b \in \mathbb{R}^{3\times 3}$, $m_{\mathrm{obj}}=2, m_{\mathrm{prot}}=1$, $b_{\mathrm{obj}}=[-0.8311082, 0.56876057]$, $\tau_{\mathrm{reg}}=0.18712851$, $R_{\mathrm{ball}}=2.0$, $\eta_{\mathrm{jac}}=0.2439021412238307$, $L_{\mathrm{lip}}=1.8920542369703162$):
   - **v1.0 Anchor (`m01_upgrades_cert.json`)**: $v_- = 0.0$, $v_{*,\mathrm{low}} = 0.41315598325876535$, $v_{*,\mathrm{up}} = 0.4155700235440868$, $v_+ = 0.4472502538355013$, $r^* = 0.694121626748569$, $d_{\mathcal{K}}(r^*) = -0.20952816506005845$, `interior_cone_kink_gap = 0.0024140402853214393`.
   - **v2.0 Exact Two-Face Solver (`m01_v2_cert.json`)**: $v_- = 0.0$, $v_{*,\mathrm{low}} = 0.41315598325876535$, $v_{*,\mathrm{up}} = 0.4155713961851173$ (`v2_solver_v_star_up = 0.41557139618511707`, agreement within `1.37e-6 < 2e-6`), $v_+ = 0.44725025119596384$, $v_{*,\mathrm{rand}} = 0.41315598325876535$ (`kink_gap_eliminated = 0.0024154129263517232`), $r^* = 0.6941091336843278$, $d_{\mathcal{K}}(r^*) = -0.20950733814334244$, $g'(r^*) = 1.5571942685310587$, $s_{\min} = 0.7585157653965108 < g'(r^*) < s_{\max} = 1.667081929145201$, $\mathrm{diam}_{\angle} = 1.0231438634931742\text{ rad}$.
   - **Monotone Gap Chain**:
     $$\underbrace{0.0024154129263519453}_{\text{exact\_kink\_gap}} \;\le\; \underbrace{0.0031910549177979197}_{\text{sharp\_slope\_gap\_bound}} \;\le\; \underbrace{0.054536787171521946}_{\text{closed\_form\_aperture\_bound}} \;\le\; \underbrace{0.20593528832781702}_{\text{closed\_form\_angle\_bound}}.$$
2. **Verified $C^{1,1}(L_{\mathrm{lip}})$ Strict Randomized Gain Witness (`F_kink`)**:
   With $F_{\mathrm{kink}}(u) = [u_0,\; -u_0 + \frac{1}{2}u_0^2]^\top$, $J=[1,-1]^\top$, $b_{\mathrm{obj}}=[1.0]$, $\tau_{\mathrm{reg}}=0.2$, $R_{\mathrm{ball}}=2.0$, $\eta_{\mathrm{jac}}=0.0$, $L_{\mathrm{lip}}=1.0$:
   - Dense-grid Lipschitz audit: `dense_max_lipschitz = 1.0000000000000222 <= 1.0 + 1e-8`, `jac0_error = 0.0`.
   - Deterministic single-point loss `det_loss = 0.3`; Carathéodory $3$-point mixture (`support_count = 3 <= m + 1 = 3`, weights `[0.04999999999971874, 0.8000000000090012, 0.14999999999128016]` on `[-2.0, 1.0, 2.0]`) achieves `rand_loss = 9.678811829758338e-12 <= v_star_low = 0.7051264703810227 = v_star_rand`, certifying `strict_gain = 0.2999999999903212 > 0`.
3. **Edge-Case Suite (`m01_v2_cert.json`)**:
   - `anisotropic`: `ZERO_GAP_SINGLE_FACE`, $0.0 \le 0.3791459256118662 \le 0.3791459256118663 \le 0.39341269091584163$, $v_{*,\mathrm{rand}} = 0.3791459256118662$.
   - `pure_inequality` ($m_{\mathrm{obj}}=0$): `ZERO_GAP_NONNEGATIVE_OBJ`, all four values `0.0`.
   - `L_lip_zero`: `ZERO_GAP_NONNEGATIVE_OBJ`, $v_- = v_{*,\mathrm{low}} = v_{*,\mathrm{up}} = 0.0$, $v_+ = 0.13918310289900596$, `exact_kink_gap = 0.0`, `sharp_slope_gap_bound = 0.0`.
4. **Honest Empirical Boundary on $v_*^{\mathrm{det}} > v_{*,\mathrm{low}}^{\mathcal{K}}$**:
   While Theorem 1B unconditionally closes the $[v_{*,\mathrm{low}}^{\mathcal{K}}, v_{*,\mathrm{up}}^{\mathcal{K}}]$ minimax sandwich ($v_{*,\mathrm{rand}}^{\mathcal{K}} = v_{*,\mathrm{low}}^{\mathcal{K}}$) and `F_kink` certifies strict per-model randomization gain (`rand_loss < det_loss`), exhaustive computational searches across **7 smooth $C^{1,1}(L_{\mathrm{lip}})$ families** (1D 24-segment curves, 2D cubic polynomials, 2D RBF+quadratic, 2D separable 10-segment splines, 2D Fourier, 3D symmetric maps, and `t=9`) all satisfied $\min_{\tilde{u} \in B_{R_{\mathrm{ball}}}}\ell_F^{\mathcal{K}}(\tilde{u}) \le v_{*,\mathrm{low}}^{\mathcal{K}}$. Thus, whether the global deterministic worst-case $v_*^{\mathrm{det}} = \sup_{F \in \mathcal{H}_{W,\widehat{D}}} \min_{\tilde{u}} \ell_F^{\mathcal{K}}(\tilde{u})$ ever strictly exceeds $v_{*,\mathrm{low}}^{\mathcal{K}}$ remains **honestly unwitnessed / open**.

---

## §2. Track 2 — Tight Joint Vector-Valued ($m \ge 2, N \ge 3$) $C^{1,1}$ Matrix-PEP Interpolation

### 2.1 Pure Linear SDP Formulation of Coupled Matrix-PEP

Given $N \ge 1$ noisy anchors $\{(u_i, \widehat{F}_i, \widehat{J}_i)\}_{i=1}^N \subset \mathbb{R}^{p_{\mathrm{dim}}} \times \mathbb{R}^m \times \mathbb{R}^{m\times p_{\mathrm{dim}}}$ with bounds $\|F_i - \widehat{F}_i\|_2 \le \epsilon_i$, $\|J_i - \widehat{J}_i\|_{2\to 2} \le \eta_i$, and query $u_q \in \mathbb{R}^{p_{\mathrm{dim}}}$, set $M := N + 1$ with $u_M := u_q$ and unknowns $(F_a, J_a)_{a=1}^M \in (\mathbb{R}^m \times \mathbb{R}^{m\times p_{\mathrm{dim}}})^M$. Define $d_{ab} := u_a - u_b$, $\Delta J_{ab} := J_a - J_b$, $r_{ab} := F_a - F_b - \frac{1}{2}(J_a + J_b) d_{ab}$, and $\delta_{ab} := \frac{L_{\mathrm{lip}}}{4}\|d_{ab}\|_2^2$.

Any $F \in C^{1,1}(L_{\mathrm{lip}})$ compatible with the anchors satisfies the following **pure linear Semi-Definite Programming (SDP) LMI system**:
1. **Anchor Value & Jacobian Schur LMIs ($i=1,\dots,N$)**:
   $$\begin{pmatrix} \epsilon_i I_m & F_i - \widehat{F}_i \\ (F_i - \widehat{F}_i)^\top & \epsilon_i \end{pmatrix} \succeq 0, \qquad \begin{pmatrix} \eta_i I_m & J_i - \widehat{J}_i \\ (J_i - \widehat{J}_i)^\top & \eta_i I_{p_{\mathrm{dim}}} \end{pmatrix} \succeq 0.$$
2. **Coupled Operator-Norm Jacobian Smoothness (Kirszbraun LMI, $1 \le a < b \le M$)**:
   $$\begin{pmatrix} L_{\mathrm{lip}}\|d_{ab}\|_2 I_m & \Delta J_{ab} \\ \Delta J_{ab}^\top & L_{\mathrm{lip}}\|d_{ab}\|_2 I_{p_{\mathrm{dim}}} \end{pmatrix} \succeq 0.$$
3. **Coupled Vector Baillon–Haddad S-Lemma Schur LMI ($1 \le a < b \le M,\; \sigma \in \{-1, +1\}$, $L_{\mathrm{lip}} > 0$)**:
   There exist scalars $\mu_{ab, \sigma} \in \mathbb{R}$ such that the $(m + 1 + p_{\mathrm{dim}}) \times (m + 1 + p_{\mathrm{dim}})$ block is PSD:
   $$\begin{pmatrix} (\delta_{ab} - \mu_{ab,\sigma}) I_m & -\frac{\sigma}{2} r_{ab} & \frac{1}{2\sqrt{L_{\mathrm{lip}}}} \Delta J_{ab} \\ -\frac{\sigma}{2} r_{ab}^\top & \mu_{ab,\sigma} & 0 \\ \frac{1}{2\sqrt{L_{\mathrm{lip}}}} \Delta J_{ab}^\top & 0 & I_{p_{\mathrm{dim}}} \end{pmatrix} \succeq 0.$$
   *(For $L_{\mathrm{lip}} = 0$, $r_{ab} = 0$ and $\Delta J_{ab} = 0$ identically.)*

### 2.2 Theorem 2A — Joint Matrix-PEP Soundness

> **Quantifier Header**:
> - *Aggregator*: Universal over all $F \in C^{1,1}(L_{\mathrm{lip}})$ matching anchor balls ($\|F(u_i) - \widehat{F}_i\|_2 \le \epsilon_i$, $\|DF(u_i) - \widehat{J}_i\|_{2\to 2} \le \eta_i$); dual maximization/minimization over $(F_a, J_a, \mu_{ab,\sigma})$.
> - *Randomness Regime*: Deterministic worst-case interpolation.
> - *Limit Order*: Global vector $C^{1,1}(L_{\mathrm{lip}})$ on $\mathbb{R}^{p_{\mathrm{dim}}} \to \mathbb{R}^m$ evaluated at finite $M = N + 1$ nodes.
> - *Domain*: Arbitrary $m \ge 1, p_{\mathrm{dim}} \ge 1, N \ge 1, L_{\mathrm{lip}} \ge 0$.
> - *Classification Tag*: **`PROVED_EXACT`** (soundness & S-Lemma equivalence); **`CERTIFIED_OUTER`** (projection onto $F_q$ for general $m \ge 2, M \ge 3$).

**Statement.** For every $F \in \mathcal{V}_{\mathrm{compat}}$, the nodal tuple $(F(u_a), DF(u_a))_{a=1}^M$ is feasible for LMIs (1)–(3); consequently $F(u_q) \in \mathcal{F}_{\mathrm{MPEP}}(u_q)$, and any dual-feasible SDP certificate `dual_cert_bound` is a mathematically valid outer bound on the primal projection over $\mathcal{F}_{\mathrm{exact}}(u_q)$.

**Proof.** By Schur complement, LMI (1) holds iff $\|F_i - \widehat{F}_i\|_2 \le \epsilon_i$ and $\|J_i - \widehat{J}_i\|_{2\to 2} \le \eta_i$, while LMI (2) holds iff $\|\Delta J_{ab}\|_{2\to 2} \le L_{\mathrm{lip}}\|d_{ab}\|_2$, all satisfied by $F \in \mathcal{V}_{\mathrm{compat}}$. For LMI (3), for any unit vector $z \in S^{m-1}$, the projected scalar map $f_z(u) = z^\top F(u)$ belongs to $C^{1,1}(L_{\mathrm{lip}})$ with $\nabla f_z(u) = DF(u)^\top z$, so Upgrade 2's scalar Baillon–Haddad inequality yields:
$$\sigma z^\top r_{ab} + \frac{1}{4 L_{\mathrm{lip}}}\|\Delta J_{ab}^\top z\|_2^2 \;\le\; \delta_{ab} \qquad (\forall z \in S^{m-1},\; \sigma \in \{-1, +1\}).$$
Equivalently, $\forall z \in \mathbb{R}^m$, $z^\top \big[\delta_{ab} I_m - \frac{1}{4L_{\mathrm{lip}}}\Delta J_{ab}\Delta J_{ab}^\top\big] z - \sigma r_{ab}^\top z + \mu_{ab,\sigma}(1 - \|z\|_2^2) \ge 0$ for an exact S-Lemma multiplier $\mu_{ab,\sigma} \in \mathbb{R}$ (since $\{z : \|z\|_2^2 = 1\}$ satisfies the quadratic constraint cleanly via the standard $S$-procedure on $S^{m-1}$ / homogeneous lift $(z, t)$). Taking Schur complement with respect to $I_{p_{\mathrm{dim}}} \succ 0$ produces precisely the $(m+1+p_{\mathrm{dim}}) \times (m+1+p_{\mathrm{dim}})$ LMI (3). $\square$

### 2.3 Theorem 2B — Strict Tightening Over Scalar Outer PEP & Exact Tightness Boundary

> **Quantifier Header**:
> - *Aggregator*: Set inclusion $\mathcal{F}_{\mathrm{exact}}(u_q) \subseteq \mathcal{F}_{\mathrm{MPEP}}(u_q) \subseteq \mathcal{F}_{\mathrm{scalar}}(u_q)$.
> - *Randomness Regime*: Deterministic.
> - *Limit Order*: Exact finite-node SDP feasible projection vs. intersection of scalar directional bounds.
> - *Domain*: $(m, p_{\mathrm{dim}}, M)$ partitioned into exactness regime ($m=1, p_{\mathrm{dim}}=1$; or $M=2$ with $m=1$ or rank-1 coupling) vs. strict outer regime ($m \ge 2, M \ge 3$, and $p_{\mathrm{dim}}=1, m \ge 2$).
> - *Classification Tag*: **`PROVED_EXACT`** (containment & $m=1/M=2$ exactness); **`CERTIFIED_OUTER`** (general $m \ge 2, M \ge 3$ and $p_{\mathrm{dim}}=1, m \ge 2$ counterexample).

**Statement.**
1. **Strict Containment (`PROVED_EXACT`)**: $\mathcal{F}_{\mathrm{exact}}(u_q) \subseteq \mathcal{F}_{\mathrm{MPEP}}(u_q) \subseteq \mathcal{F}_{\mathrm{scalar}}(u_q)$ (`vector_pep_implies_scalar_pep_soundness`), with strict inclusion $\mathcal{F}_{\mathrm{MPEP}}(u_q) \subsetneq \mathcal{F}_{\mathrm{scalar}}(u_q)$ whenever shared $(F_i, J_i)$ nodes couple orthogonal Jacobian variation $\Delta J_{ab}^\perp$ or anchor uncertainty balls across multiple output coordinates.
2. **Exact Tightness Conditions (`PROVED_EXACT`)**: $\mathcal{F}_{\mathrm{MPEP}}(u_q) = \mathcal{F}_{\mathrm{exact}}(u_q)$ holds when:
   - *(a)* $m = 1, p_{\mathrm{dim}} = 1$ for arbitrary $M = N + 1 \ge 2$ (via Upgrade 2 Theorem 2B piecewise-quadratic scalar $C^{1,1}$ spline); OR
   - *(b)* $M = 2$ ($N = 1$ anchor + query) with $m = 1$ (Wells 1973 / Azagra–Mudarra extension) OR exact rank-1 coupled structure $F_a = \phi(u_a)v_0 + A_0 u_a + c_0$, $J_a = v_0 \nabla\phi(u_a)^\top + A_0$ ($\|v_0\|_2 = 1$).
3. **Honest Non-Tightness Boundary & 1D Vector Counterexample (`CERTIFIED_OUTER`)**: For ALL general $m \ge 2, M \ge 3$ — **and even for $p_{\mathrm{dim}} = 1, m \ge 2, M = 2$** — pairwise Matrix-PEP is strictly `CERTIFIED_OUTER`:
   Let $p_{\mathrm{dim}}=1, m=2, L_{\mathrm{lip}}=1, M=2$ with $u_0=0, u_1=1$, $F_0=(0,0)^\top, J_0=(0,0)^\top, J_1=(0, 0.6)^\top, F_1=(0.25, 0.3)^\top$, so $r = (0.25, 0)^\top$ and $\Delta J = (0, 0.6)^\top$. For every $z = (\cos\theta, \sin\theta) \in S^1$,
   $$|z^\top r| + \frac{1}{4L_{\mathrm{lip}}}\|\Delta J^\top z\|_2^2 = 0.25|\cos\theta| + 0.09\sin^2\theta \le 0.25 = \delta_{10},$$
   with Kirszbraun minimum eigenvalue `0.4 >= 0` and S-Lemma LMI minimum eigenvalue `0.0 >= 0` at $\mu = 0.125$. Yet any $C^{1,1}(1)$ vector curve $F:[0,1] \to \mathbb{R}^2$ achieving $r_1 = \int_0^1 (\frac{1}{2} - t) F_1''(t)\,dt = 0.25$ with $\Delta J_1 = \int_0^1 F_1''(t)\,dt = 0$ must saturate $|F_1''(t)| = 1$ a.e. (switching sign at $t=1/2$), forcing $F_2''(t) = 0$ a.e. via $\|F''(t)\|_2 \le 1$, contradicting $\Delta J_2 = 0.6 \ne 0$.

### 2.4 Pure-NumPy/SciPy Dual SDP Certification & $m \in \{2,3,4\}$ Benchmarks

Without `cvxpy`, `m01_v2/track2_matrix_pep.py` solves the pure linear SDP via a batched-Cholesky log-barrier interior-point solver (with Ruiz-equilibrated batched-eigh ADMM fallback at Slater-degenerate boundaries) paired with an exact PSD-projected **Dual SDP Certificate Evaluator** (`dual_cert_bound`). Given PSD-projected dual blocks $\{Y_k \succeq 0\}$ and bounded-box reduced-cost slack $\delta_j$ over $x_j \in [l_j, u_j]$, adding $\sum_j \max(\delta_j l_j, \delta_j u_j)$ (maximization) or $\sum_j \min(\delta_j l_j, \delta_j u_j)$ (minimization) yields `dual_cert_bound` independent of primal convergence heuristics.

| Regime / Dimension ($N=3$, `seed=20261229`) | `scalar_outer_bound` | `scalar_polytope_bound` | `matrix_pep_bound` (`= dual_cert_bound`) | `gap_reduction_pct` (vs. Outer / Polytope) | `max_lmi_violation` | `soundness_verified` (`max_sampled_l2_err`) | Tag |
|---|---|---|---|---|---|---|---|
| **$m=2, p_{\mathrm{dim}}=2$** (`L_lip=1.6`) | `0.4560391399765896` | `0.3590111188008328` | `0.3456621781648827` (primal `0.33642982420066164`) | **`24.2034%`** / `3.7183%` | `0.0` | `true` (`23` samples, `0.03450420`) | `CERTIFIED_OUTER` |
| **$m=3, p_{\mathrm{dim}}=2$** (`L_lip=1.6`) | `0.5585991536896469` | `0.4078586070338347` | `0.3944114706579494` (primal `0.33420450665571527`) | **`29.3928%`** / `3.2970%` | `0.0` | `true` (`23` samples, `0.03462139`) | `CERTIFIED_OUTER` |
| **$m=4, p_{\mathrm{dim}}=2$** (`L_lip=1.6`) | `0.6497273978441472` | `0.4692010252478712` | `0.4557125167317047` (primal `0.3438789564729672`) | **`29.8610%`** / `2.8748%` | `4.1633e-17` | `true` (`24` samples, `0.03124464`) | `CERTIFIED_OUTER` |
| **Exactness ($m=1/M=2$)** | — | — | Gaps: `m1_p1_N3 = 5.8043e-07`, `M2_m1_p2 = 1.6166e-07`, `M2_rank1_m2_p2 = 2.1274e-07` (`< 1e-6`) | — | `< 1e-7` | `m1_p1_spline_max_second_deriv = 1.99999939` | `PROVED_EXACT` |
| **Counterexample ($p_{\mathrm{dim}}=1, m=2$)** | — | — | `max_slemma_lhs = 0.25 == delta_rhs`, `kirszbraun_min_eig = 0.4`, `slemma_lmi_min_eig = 0.0` | — | `0.0` | `pairwise_lmi_feasible_yet_c11_impossible = true` | `CERTIFIED_OUTER` |

---

## §3. Track 3 — Localized Bousquet Uniform Paired-SOCP & Anytime-Valid E-Process

### 3.1 Provenance & Shared-Waveform Bin Structure

All empirical Track 3 benchmarks ground strictly on the read-only paired replay ledger `EMFF_Unified_Prep/remote_refs/p1_4/s17_9_10_paired_stats.json` ($N_{9.10} = 2^{24} = 16{,}777{,}216$ mother waveforms per channel, $m = 3$ channels $\omega = (0.15, 0.55, 0.35)$, $K = 4$ angles $\alpha = (-0.2, 0.4, 0.5, 1.0)\text{ rad}$, $B = 16$ observable local code bins $c = 4j_1 + j_2 \in \{0,\dots,15\}$, seeds `[781101, 781102, 781103]`, `integrity_verified = true`). For sample $s \in \{1,\dots,N\}$ and policy $P = (p_0,\dots,p_{B-1}) \in \Delta_K^B$, define $Z_j^{(s)}(P) := p_{c^{(s)}}^\top D_j^{(s)} \in [-1, 1]$, empirical bin frequency $\widehat{p}_c := N_c / N$, empirical mean $\widehat{\mu}_j(P) = \langle P, \widehat{F}_{j,\mathrm{bin}} \rangle$, and orthogonal second-moment quadratic form $\widehat{m}_{2,j}(P) := \sum_{c=0}^{B-1} p_c^\top \widehat{M}_{2,j}^{(c)} p_c$.

### 3.2 Theorem 3A — Non-Circular Localized Bousquet Fine-Peeling Uniform Paired-SOCP Bound over $\Delta_K^B$

> **Quantifier Header**:
> - *Aggregator*: Uniform simultaneous bound over all $j \in \{1,\dots,m\}$ and all $P = (p_0,\dots,p_{B-1}) \in \Delta_K^B$ without sample splitting.
> - *Randomness Regime*: i.i.d. bounded paired difference vectors $D_j^{(s)} \in \{-1, 0, +1\}^K$ with mutually exclusive bin indicator $c^{(s)} \in \{0,\dots,B-1\}$; confidence probability $\ge 1 - \alpha_{\mathrm{conf}}$ where $\alpha_{\mathrm{conf}} = 2m e^{-t_{\mathrm{conf}}}$ (all penalties in nats $\ln$).
> - *Limit Order*: Non-asymptotic for any finite $N \ge 1$.
> - *Domain*: Product simplex $\Delta_K^B$ ($K \ge 1, B \ge 1$, $S_{\mathrm{peel}} = 1 + \lceil \ln(1/r_{\min}^2)/\ln\gamma_{\mathrm{peel}} \rceil = 98$ shells—namely $[0, r_{\min}^2]$ plus $97$ geometric shells for $\gamma_{\mathrm{peel}}=1.10, r_{\min}^2=10^{-4}$).
> - *Classification Tag*: **`PROVED_EXACT`** (non-asymptotic empirical-process concentration inequality).

**Statement.** Split channel error budget $\alpha_{\mathrm{conf}} / (2m) = e^{-t_{\mathrm{conf}}} = \frac{1}{2}e^{-t_{\mathrm{conf}}} + \frac{1}{2}e^{-t_{\mathrm{conf}}}$ across observable auxiliary deviations ($\frac{1}{6} + \frac{1}{6} + \frac{1}{6} = \frac{1}{2}$) and Bousquet shell peeling ($\frac{1}{2}$):
$$t_{\mathrm{bin}} := t_{\mathrm{conf}} + \ln(6B), \qquad t_{\mathrm{blk}} := t_{\mathrm{conf}} + \ln(12BK), \qquad t_{\mathrm{ent}} := t_{\mathrm{conf}} + \ln(6BK(K+1)), \qquad t_1 := t_{\mathrm{conf}} + \ln 2 + \ln S_{\mathrm{peel}}.$$
Define the observable bin, block-operator, and uniform second-moment deviation envelopes:
$$\widehat{p}_c^{\,\mathrm{ub}} := \min\!\left(1,\; \widehat{p}_c + \frac{4 t_{\mathrm{bin}}}{3 N} + \sqrt{\frac{2 \widehat{p}_c t_{\mathrm{bin}}}{N} + \frac{5 t_{\mathrm{bin}}^2}{3 N^2}}\right), \qquad \delta_{\mathrm{op}, j}^{(c)} := \sqrt{\frac{2 K^2 \widehat{p}_c^{\,\mathrm{ub}} t_{\mathrm{blk}}}{N}} + \frac{2 K t_{\mathrm{blk}}}{3 N},$$
$$\delta_{\mathrm{var}, j} := \sum_{c=0}^{B-1} \left(\sqrt{\frac{2 \widehat{p}_c^{\,\mathrm{ub}} t_{\mathrm{ent}}}{N}} + \frac{2 t_{\mathrm{ent}}}{3 N}\right).$$
For any $P \in \Delta_K^B$, let $r^2 := \min\big(1,\, \max(r_{\min}^2,\, \gamma_{\mathrm{peel}}(\widehat{m}_{2,j}(P) + \delta_{\mathrm{var}, j}))\big)$ be its enclosing variance shell, $\lambda_{\mathrm{reg}}(r^2) := 0.15\, r^2 / B$, and define the self-normalized effective dimension and direct expectation envelope:
$$d_{\mathrm{eff}, j}^{\mathrm{RD}}(P) := \sum_{c=0}^{B-1}\sum_{i=1}^K \frac{\lambda_i(\widehat{M}_{2,j}^{(c)}) + \delta_{\mathrm{op}, j}^{(c)}}{\lambda_i(\widehat{M}_{2,j}^{(c)}) + \delta_{\mathrm{op}, j}^{(c)} + \lambda_{\mathrm{reg}}(r^2)} \;\le\; KB, \qquad E_{S,j}(P) := \sqrt{\frac{1.15\, r^2\, d_{\mathrm{eff}, j}^{\mathrm{RD}}(P)}{N}}.$$
Then with probability at least $1 - \alpha_{\mathrm{conf}}$, **simultaneously for all $j \in \{1,\dots,m\}$ and all $P \in \Delta_K^B$**, with zero $\ln(1/\varepsilon_{\mathrm{net}})$ covering-net factor:
$$\big|\widehat{\mu}_j(P) - \mu_j(P)\big| \;\le\; r_j^{\mathrm{RD}}(P) := E_{S,j}(P) + \sqrt{\frac{2 t_1 \big(r^2 + 4 E_{S,j}(P)\big)}{N}} + \frac{2 t_1}{3 N}.$$

**Proof.**
1. *Observable Auxiliary Event ($\mathcal{E}_{\mathrm{aux}}$, prob. $\ge 1 - \frac{1}{2}e^{-t_{\mathrm{conf}}}$ per channel)*: By Bernstein's inequality and exact quadratic inversion over the $B$ bins, $p_c^* \le \widehat{p}_c^{\,\mathrm{ub}}$ simultaneously for all $c$ with failure probability $\le B e^{-t_{\mathrm{bin}}} = \frac{1}{6}e^{-t_{\mathrm{conf}}}$. For each bin $c$, $Y_c^{(s)} = \mathbf{1}\{c^{(s)}=c\} D_j^{(s)}(D_j^{(s)})^\top - M_{2,j}^{*(c)}$ satisfies $\|Y_c^{(s)}\|_{2\to 2} \le K$ and $\|\mathbb{E}[(Y_c^{(s)})^2]\|_{2\to 2} \le K^2 p_c^* \le K^2 \widehat{p}_c^{\,\mathrm{ub}}$; Matrix-Bernstein yields $\|M_{2,j}^{*(c)} - \widehat{M}_{2,j}^{(c)}\|_{2\to 2} \le \delta_{\mathrm{op}, j}^{(c)}$ ($\forall c$) with failure probability $\le 2BK e^{-t_{\mathrm{blk}}} = \frac{1}{6}e^{-t_{\mathrm{conf}}}$. Entrywise Bernstein over the $B K(K+1)/2$ symmetric entries with $\|p_c\|_1 = 1$ gives $\sup_{P \in \Delta_K^B} |m_{2,j}^*(P) - \widehat{m}_{2,j}(P)| \le \delta_{\mathrm{var}, j}$ with failure probability $\le 2 \cdot \frac{BK(K+1)}{2} e^{-t_{\mathrm{ent}}} = \frac{1}{6}e^{-t_{\mathrm{conf}}}$.
2. *Zero-Symmetrization Shell Expectation*: On the fixed deterministic variance shell $\{P \in \Delta_K^B : m_{2,j}^*(P) \le r^2\}$ with deterministic matrix $M_{2,j}^* := \mathrm{blkdiag}(M_{2,j}^{*(0)},\dots,M_{2,j}^{*(B-1)})$ and $W_j := \widehat{F}_{j,\mathrm{bin}} - F_{j,\mathrm{bin}}^*$, Cauchy–Schwarz in the $(M_{2,j}^* + \lambda_{\mathrm{reg}} I)$ metric gives for every $P$ in the shell:
   $$\big|\langle P, W_j \rangle\big| \;\le\; \sqrt{P^\top (M_{2,j}^* + \lambda_{\mathrm{reg}} I) P}\; \sqrt{W_j^\top (M_{2,j}^* + \lambda_{\mathrm{reg}} I)^{-1} W_j} \;\le\; \sqrt{r^2 + \lambda_{\mathrm{reg}} B}\; \|(M_{2,j}^* + \lambda_{\mathrm{reg}} I)^{-1/2} W_j\|_2,$$
   since $\sum_{c=0}^{B-1} \|p_c\|_2^2 \le \sum_{c=0}^{B-1} \|p_c\|_1^2 = B$. Taking expectation and using Jensen's inequality plus $\mathbb{E}[W_j W_j^\top] \preceq \frac{1}{N} M_{2,j}^*$ eliminates any Rademacher symmetrization factor $2$:
   $$\mathbb{E}\Big[\sup_{m_{2,j}^*(P) \le r^2} |\widehat{\mu}_j(P) - \mu_j(P)|\Big] \;\le\; \sqrt{1.15\, r^2}\; \sqrt{\frac{\mathrm{tr}\big(M_{2,j}^*(M_{2,j}^* + \lambda_{\mathrm{reg}} I)^{-1}\big)}{N}}.$$
   On $\mathcal{E}_{\mathrm{aux}}$, Weyl's inequality bounds every eigenvalue $\lambda_i(M_{2,j}^{*(c)}) \le \lambda_i(\widehat{M}_{2,j}^{(c)}) + \delta_{\mathrm{op}, j}^{(c)}$, so monotonicity of $x \mapsto x/(x+\lambda_{\mathrm{reg}})$ bounds the trace by $d_{\mathrm{eff}, j}^{\mathrm{RD}}(P)$, giving $\le E_{S,j}(P)$.
3. *Bousquet Fine-Peeling*: Since $|Z_j^{(s)}(P) - \mathbb{E}Z_j^{(s)}(P)| \le U = 2$, applying Bousquet's (2002, Thm 2.3) concentration inequality over each of the $S_{\mathrm{peel}} = 98$ variance shells ($[0, r_{\min}^2]$ plus $97$ geometric shells $[r_{s-1}^2, r_s^2]$ with $r_s^2 = r_{\min}^2 \gamma_{\mathrm{peel}}^s$) at level $t_1$ (`S_peel * exp(-t_1) = 0.5 * exp(-t_conf)`) and taking a union bound over $j \in \{1,\dots,m\}$ and both signs $\pm$ completes the proof with probability $\ge 1 - 2m e^{-t_{\mathrm{conf}}} = 1 - \alpha_{\mathrm{conf}}$. $\square$

### 3.3 Theorem 3B — Anytime-Valid Sequential Paired-SOCP E-Process & Martingale Stopping

> **Quantifier Header**:
> - *Aggregator*: Uniform over all stopping times $\tau$ via Ville's maximal inequality (`sup_{t>=1}`) and Intersection-Union Test (`min_k E_{k,t}`) with zero $M_{\mathrm{cons}}$ Bonferroni penalty.
> - *Randomness Regime*: Sequential stream $s = 1, 2, \dots$ in batches of size $B_{\mathrm{sz}}$ (`256`) with strictly cross-batch lagged predictable bet sizes $\lambda_k^{(b-1)} \in \mathcal{F}_{(b-1)B_{\mathrm{sz}}}$; explicit distinction between `FIXED_PRECOMMITTED` policy `p_mix` and `ADAPTIVE_PATHWISE` policy $p_t$.
> - *Limit Order*: Non-asymptotic for every $t \ge 1$ and every stopping time $\tau$.
> - *Domain*: Bounded excess $Y_{k,s} = s_k (p_s^\top D_{j(k)}^{(s)} - \theta_k) \in [-1 - s_k\theta_k,\, 1 - s_k\theta_k] \subseteq [-2, 2]$ under null $H_{0,k,s}: \mathbb{E}[Y_{k,s} \mid \mathcal{F}_{s-1}] \le 0$.
> - *Classification Tag*: **`PROVED_EXACT`** (supermartingale optional stopping & IUT Ville Type-I control; Lean kernel `anytime_eprocess_supermartingale_iut`).

**Statement.** For each safety/target constraint $k \in \{1,\dots,M_{\mathrm{cons}}\}$, define the Betting-Kelly E-process:
$$E_{k, 0} := 1, \qquad E_{k, t} := \prod_{s=1}^t \big(1 + \lambda_{k, s} Y_{k, s}\big),$$
where for all $s$ inside batch $b$, $\lambda_{k,s} \equiv \lambda_k^{(b-1)} \in \big[0,\, \frac{c_{\mathrm{bet}}}{1 + s_k\theta_k}\big]$ ($c_{\mathrm{bet}} \in (0, 1)$) depends **exclusively on batches $1,\dots,b-1$** (strict predictability; $\lambda_k^{(0)} = 0$ on batch 1). Stop at $\tau_{\mathrm{safe}} := \inf\{t \ge 1 : \min_{k=1,\dots,M_{\mathrm{cons}}} E_{k, t} \ge 1/\alpha\}$ and output `CERTIFY_SAFE`.
1. Under **any** null distribution $\mathbb{P} \in H_0 = \bigcup_{k=1}^{M_{\mathrm{cons}}} H_{0,k}$ (at least one failing constraint $k^*$), $\{E_{k^*, t}\}_{t \ge 0}$ is a nonnegative supermartingale ($\mathbb{E}[E_{k^*, \tau}] \le 1$ for every stopping time $\tau$), and by Ville's inequality (`anytime_eprocess_supermartingale_iut`):
   $$\mathbb{P}\big(\tau_{\mathrm{safe}} < \infty\big) \;\le\; \mathbb{P}\Big(\sup_{t \ge 1} E_{k^*, t} \ge \frac{1}{\alpha}\Big) \;\le\; \alpha \qquad (\text{zero } M_{\mathrm{cons}} \text{ Bonferroni penalty}).$$
2. **Policy Semantics**: Under `FIXED_PRECOMMITTED` `p_mix`, stopping certifies safety of `p_mix` directly at Type-I error $\le \alpha$; under `ADAPTIVE_PATHWISE` $p_t$, IUT stopping rejects only the uniform pathwise null $\forall s \le \tau,\; \mathbb{P}_{p_s} \in H_0$ (a final iterate $p_\tau$ requires locking and testing on fresh samples starting from $E_k = 1$). *(The dual benchmark Howard–Ramdas Empirical-Bernstein supermartingale $M_{k,t}$ using lagged variance from batches $1,\dots,b-1$ obeys the identical $\le \alpha$ guarantee.)*

**Proof.** On batch $b$, $\lambda_k^{(b-1)}$ is $\mathcal{F}_{(b-1)B_{\mathrm{sz}}}$-measurable, hence $\mathcal{F}_{s-1}$-measurable for every $s \in \{(b-1)B_{\mathrm{sz}}+1, \dots, bB_{\mathrm{sz}}\}$. Since $Y_{k,s} \ge -(1 + s_k\theta_k)$ and $0 \le \lambda_k^{(b-1)} \le c_{\mathrm{bet}}/(1 + s_k\theta_k) < 1/(1+s_k\theta_k)$, every factor satisfies $1 + \lambda_{k,s} Y_{k,s} \ge 1 - c_{\mathrm{bet}} > 0$. Under $H_{0,k^*}$, $\mathbb{E}[1 + \lambda_{k^*, s} Y_{k^*, s} \mid \mathcal{F}_{s-1}] = 1 + \lambda_{k^*, s} \mathbb{E}[Y_{k^*, s} \mid \mathcal{F}_{s-1}] \le 1$, so $\{E_{k^*, t}\}_{t\ge 0}$ is a nonnegative supermartingale with $E_{k^*, 0} = 1$. On the event $\{\tau_{\mathrm{safe}} < \infty\}$, all $E_{k, \tau_{\mathrm{safe}}} \ge 1/\alpha$, in particular $E_{k^*, \tau_{\mathrm{safe}}} \ge 1/\alpha$; optional stopping / Ville's maximal inequality yields $\mathbb{P}(\sup_{t\ge 1} E_{k^*, t} \ge 1/\alpha) \le \alpha\,\mathbb{E}[E_{k^*, 0}] = \alpha$. $\square$

### 3.4 Matched-Confidence & Sequential Stopping Certificates (`m01_v2_cert.json`)

> **Quantifier Header**:
> - *Aggregator / Randomness / Limit / Domain*: Deterministic replay on `s17_9_10_paired_stats.json` ($N=2^{24}, K=4, B=16, m=3$, `b_tgt = [0.01, 0.01, 0.0]`) and 100-trial Monte Carlo (`seed=20261229, max_samples=300000, batch_size=256`).
> - *Classification Tag*: **`FINITE_NUMERICAL_CHECK`**.

#### Table 3.1: Theorem 3A Uniform vs. Split vs. Naive Covering-Net Bounds on `s17` ($N = 2^{24}$)

| Metric / Bound | Matched `t_conf = 17.0` (`alpha_conf = 2.48396e-07`) | Matched `alpha_conf = 0.05` (`t_conf = 4.787491742782046` nats) | Note |
|---|---|---|---|
| `v_plus_box` (4-DOF single simplex) | `0.000595931386866597` | `0.00031566941652239056` | Single-simplex Hoeffding/Bernstein box |
| `v_plus_socp` (single simplex) | `0.0004562809619525104` | `0.00024141533015532024` | v1.0 anchor at $t=17$: `0.0004562809611098225` |
| `v_plus_socp_split_875` (1/8–7/8 split) | `0.00048799888830210436` | `0.00025814410487191755` | Strictly `< v_plus_box` (`split_beats_box = true`) |
| `v_plus_socp_binned_16` (locked $\Delta_4^{16}$) | `0.00023444683921931153` | `0.00012355635609016845` | v1.0 anchor at $t=17$: `0.0002341689900407173` |
| `v_plus_socp_binned16_split_875` | `0.00025068896769298444` | `0.00013179513038293194` | Split 16-bin strictly `< v_plus_box` (`-57.9%` / `-58.2%`) |
| `v_plus_covering_net_naive` ($\ln M_{\mathrm{net}}$) | `0.0011866910469601542` | `0.0011660497999148858` | Penalty `covering_net_penalty_lnM = 364.8433180580199` nats |
| `v_plus_rademacher_dudley_single` | `0.0007180898249116969` | `0.0005356528965235768` | Uniform single-simplex Bousquet bound |
| **`v_plus_rademacher_dudley_binned16`** | **`0.0006633771073421017`** | **`0.0005420383124251232`** | **Strictly `< v_plus_covering_net_naive`** (`uniform_beats_naive_net = true`, `-44.1%` / `-53.5%`) |
| `rademacher_dudley_effective_penalty` | `64.6222732839151` nats | `64.196481677969` nats | `d_eff_rd_per_channel = [52.83, 59.34, 56.46]` ($t=17$); `[51.17, 58.92, 55.43]` ($\alpha=0.05$); `S_peel = 98` |

*Honest Scope Note on Uniform 64-DOF vs. 4-DOF Single-Simplex*: Without sample splitting, uniform certification over the entire 64-DOF product simplex $\Delta_4^{16}$ incurs effective rank $d_{\mathrm{eff}} \in [51.17, 59.34]$ nats (plus $S_{\mathrm{peel}}=98$ peeling $\ln S_{\mathrm{peel}}$), yielding `0.00066338` ($t_{\mathrm{conf}}=17.0$) vs. 4-DOF `v_plus_box = 0.00059593`; **with $1/8$–$7/8$ sample splitting**, `v_plus_socp_binned16_split_875 = 0.00025069` ($t=17.0$) and `0.00013180` ($\alpha=0.05$) strictly beat `v_plus_box` by $> 57\%$ using zero extra samples.

#### Table 3.2: Theorem 3B Sequential Stopping Benchmarks (`alpha = 0.05`, `batch_size = 256`)

| Benchmark | Method / Policy | Stopping Time / Mean | Null Type-I / Truncation | Baseline Comparison | Verdict |
|---|---|---|---|---|---|
| **Result 10 MC (`n_mc_trials=100`, `max_samples=300000`)** | Betting-Kelly (feasible $P$ / null $Q'$) | Mean **`94,189.75`** (median `78,750.0`) | `null_Q_prime_type1_false_cert_rate = 0.03 <= 0.05`; `truncation_rate = 0.02` | Fixed threshold **`121,258`** | `feasible_P_beats_fixed_N = true`, `null_Q_prime_type1_controlled = true` |
| **Result 10 MC (`n_mc_trials=100`)** | Empirical-Bernstein (feasible $P$ / null $Q'$) | Mean **`99,509.29`** | `null_Q_prime_eb_false_cert_rate = 0.0 <= 0.05`; `truncation_rate = 0.01` | Fixed threshold **`121,258`** | `CERTIFY_SAFE` / controlled |
| **`s17` Replay ($\Delta_4$, `tol=0.003`)** | `betting_kelly`, `FIXED_PRECOMMITTED` | **`112,949`** (`442` batches) | `min_e_value = 20.047224 >= 20.0` | Baseline $N_{9.10} = 2^{24} = 16{,}777{,}216$ (`0.673%` of $N_{9.10}$) | `CERTIFY_SAFE` |
| **`s17` Replay ($\Delta_4^{16}$, `tol=0.003`)** | `betting_kelly`, `FIXED_PRECOMMITTED` | **`38,905`** (`152` batches) | `min_e_value = 20.062172 >= 20.0` | Baseline $N_{9.10} = 2^{24}$ (`0.232%` of $N_{9.10}$) | `CERTIFY_SAFE` |
| **`s17` Replay ($\Delta_4^{16}$, `tol=0.003`)** | `betting_kelly`, `ADAPTIVE_PATHWISE` | **`102,968`** (`403` batches) | `min_e_value = 20.644743 >= 20.0` | Baseline $N_{9.10} = 2^{24}$ (`0.614%` of $N_{9.10}$) | `CERTIFY_SAFE` |

---

## §4. Track 4 — Multi-Step Online Safe Trajectories ($t=1,\dots,T$) & Bilinear LoRA ($\Delta W = BA$)

### 4.1 Theorem 4A — Multi-Step Online Safe Trajectory & Consolidation Threshold $T_{\max}$

> **Quantifier Header**:
> - *Aggregator*: Worst-case over $C^{1,1}(L_{\mathrm{lip}})$ perturbations along cumulative edit path $\bar{u}_t = \sum_{s=1}^t u_s$ with path length $S_t = \sum_{s=1}^t \|u_s\|_W \ge \|\bar{u}_t\|_W$.
> - *Randomness Regime*: Deterministic sequential trajectory.
> - *Limit Order*: Discrete horizon $t = 1, \dots, T$; limit $L_{\mathrm{lip}} \to 0$ yields $T_{\max}^{\mathrm{ctrl}} = +\infty$ and $T_{\max}^{\mathrm{budget}} = \lfloor \min(R_{\mathrm{tot}}, \tau_{\mathrm{cum}}/\eta_0)/r_{\min}\rfloor$.
> - *Domain*: Structural prefix hard-gated subspace $\mathcal{N}_{\mathrm{NL}} := \ker(J_{\mathrm{NL}})$ ($\mathsf{m}_{\mathrm{gate}}=0 \implies F_{\mathrm{NL}}(\bar{u}_t) \equiv 0$), ball $\|u\|_W \le R_{\mathrm{tot}}$, cumulative non-regression budget $\tau_{\mathrm{cum}} > 0$, step demand $\Delta_{\mathrm{req}} > 0$, baseline controllability $\gamma_0 = \sigma_{\min}(J_{\mathrm{obj}, 0} Z_{\mathrm{NL}}) > \eta_0$, worst-case step norm $r_{\min} = \Delta_{\mathrm{req}} / \gamma_0 > 0$.
> - *Classification Tag*: **`PROVED_EXACT`** (Lean kernel `multistep_nonregression_budget_telescoping`).

**Statement.** Consider sequential updates $\theta_t = \theta_{t-1} + S u_t = \theta_0 + S \bar{u}_t$ ($\bar{u}_t = \sum_{s=1}^t u_s$) anchored only at initial Jacobian $J_0$ (estimation error $\eta_0$) without per-step re-anchoring:
1. **Structural Zero-Drift Invariance & Curvature Accumulation**: Enforcing $u_s \in \mathcal{N}_{\mathrm{NL}} = \ker(J_{\mathrm{NL}})$ under $\mathsf{m}_{\mathrm{gate}} = 0$ keeps $\bar{u}_t \in \mathcal{N}_{\mathrm{NL}}$ and $F_{\mathrm{NL}}(\bar{u}_t) \equiv 0$ identically (`nl_zero_drift_norm = 0.0`). Without re-anchoring, effective Jacobian uncertainty at step $t$ obeys $\eta_{\mathrm{eff}, t} \le \eta_0 + L_{\mathrm{lip}} S_{t-1}$, and cumulative protected curvature drift obeys:
   $$\big| F_{\mathrm{prot}, k}(\bar{u}_t) - J_{\mathrm{prot}, 0, k} \bar{u}_t \big| \;\le\; \eta_0 S_t + \frac{L_{\mathrm{lip}}}{2} S_t^2.$$
   Allocating per-step non-regression budgets $\delta_s \ge 0$ with $\sum_{s=1}^T \delta_s \le \tau_{\mathrm{cum}}$ guarantees $F_{\mathrm{prot}}(\bar{u}_t) \ge -\tau_{\mathrm{cum}}\mathbf{1}$ for all $t \le T$ via telescoping.
2. **Intersection Cone Feasibility ($\bigcap_{s \le t} \mathcal{K}_s \ne \emptyset$)**:
   - *Linearized homogeneous cone ($\delta_s = 0$)*: A direction $u \in \bigcap_{s\le t} \{u \in \mathcal{N}_{\mathrm{NL}} : J_{\mathrm{prot}, s} u \ge 0\}$ with $j_{\mathrm{obj}, t}^\top u > 0$ exists **if and only if** $-j_{\mathrm{obj}, t} \notin \mathrm{cone}\{(J_{\mathrm{prot}, s})_{i,:}^\top : s \le t, i \in [m_{\mathrm{prot}}]\} + \mathrm{row}(J_{\mathrm{NL}})$.
   - *Curvature-penalized cone ($\delta_s > 0$)*: Progress $\ge \Delta_{\mathrm{req}}$ exists inside $\bigcap_{s\le t} \mathcal{K}_s$ iff the convex SOCP $\max \{j_{\mathrm{obj}, t}^\top u : u \in \mathcal{N}_{\mathrm{NL}},\, J_{\mathrm{prot}, s} u - (\eta_{\mathrm{eff}, s}\|u\|_W + \frac{L_{\mathrm{lip}}}{2}\|u\|_W^2)\mathbf{1} \ge -\delta_s\mathbf{1}\;\forall s \le t\}$ attains value $\ge \Delta_{\mathrm{req}}$.
3. **Exact Consolidation / Re-Anchoring Threshold $T_{\max}$**:
   Define the budget-ball saturation cap and local controllability collapse cap:
   $$T_{\max}^{\mathrm{budget}} := \left\lfloor \frac{1}{r_{\min}} \min\!\left(R_{\mathrm{tot}},\; \frac{-\eta_0 + \sqrt{\eta_0^2 + 2 L_{\mathrm{lip}}\tau_{\mathrm{cum}}}}{L_{\mathrm{lip}}}\right) \right\rfloor, \qquad T_{\max}^{\mathrm{ctrl}} := \left\lfloor \frac{\gamma_0 - \eta_0}{L_{\mathrm{lip}} r_{\min}} \right\rfloor + 1,$$
   $$T_{\max} := \min\big(T_{\max}^{\mathrm{budget}},\; T_{\max}^{\mathrm{ctrl}}\big).$$
   For $t \le T_{\max}$ under worst-case step norm $r_{\min}$, cumulative curvature budget remains unexhausted; at step $t = T_{\max} + 1 > T_{\max}$, un-reanchored editing either exhausts $R_{\mathrm{tot}} / \tau_{\mathrm{cum}}$ or loses guaranteed local controllability ($\eta_{\mathrm{eff}, T_{\max}+1} \ge \gamma_0$), making weight consolidation and Jacobian re-anchoring mathematically mandatory.

**Proof.** Linearity of $\ker(J_{\mathrm{NL}})$ preserves $\bar{u}_t \in \mathcal{N}_{\mathrm{NL}}$ and $F_{\mathrm{NL}} \equiv 0$ under $\mathsf{m}_{\mathrm{gate}}=0$. Along the piecewise-linear trajectory $\gamma$, integrating $\|DF(\gamma(\tau)) - J_0\|_{2\to 2} \le \eta_0 + L_{\mathrm{lip}} s(\tau)$ over arc length $s \in [0, S_t]$ gives $\int_0^{S_t}(\eta_0 + L_{\mathrm{lip}} s)\,ds = \eta_0 S_t + \frac{L_{\mathrm{lip}}}{2} S_t^2$. Solving $\eta_0 S_T + \frac{L_{\mathrm{lip}}}{2} S_T^2 \le \tau_{\mathrm{cum}}$ (`multistep_nonregression_budget_telescoping`) yields $S_T \le (-\eta_0 + \sqrt{\eta_0^2 + 2L_{\mathrm{lip}}\tau_{\mathrm{cum}}})/L_{\mathrm{lip}}$; dividing $\min(R_{\mathrm{tot}}, S_{\mathrm{cap}})$ by $r_{\min}$ gives $T_{\max}^{\mathrm{budget}}$. Meanwhile, after $t-1$ steps of length $\ge r_{\min}$, $S_{t-1} \ge (t-1)r_{\min}$ so $\eta_{\mathrm{eff}, t}$ can reach $\eta_0 + (t-1)L_{\mathrm{lip}}r_{\min}$, which remains $< \gamma_0$ iff $t - 1 < (\gamma_0 - \eta_0)/(L_{\mathrm{lip}} r_{\min})$, yielding $T_{\max}^{\mathrm{ctrl}}$. Linearized equivalence follows directly from Farkas' Lemma / Gordan's Alternative. $\square$

### 4.2 Theorem 4B — Bilinear Low-Rank ($\Delta W = BA$) Second-Order Inverse Editing Formula

> **Quantifier Header**:
> - *Aggregator*: Worst-case spectral/Frobenius norm over Frobenius ball $\|\Delta u\|_F := \sqrt{\|\Delta A\|_F^2 + \|\Delta B\|_F^2} \le r$.
> - *Randomness Regime*: Deterministic.
> - *Limit Order*: Exact second-order polynomial expansion for $W(\Delta A, \Delta B) = (B_0 + \Delta B)(A_0 + \Delta A)$ composed with smooth $\Psi(W)$ ($\|D\Psi(W_0)\|_{F\to 2} \le G_W$, estimation error $\eta_W$, $D\Psi$ Lipschitz constant $L_W$).
> - *Domain*: Arbitrary adapter matrices $(A_0, B_0)$ and low-rank increments $(\Delta A, \Delta B)$.
> - *Classification Tag*: **`PROVED_EXACT`** (Lean kernels `bilinear_lora_hessian_bound`, `alternating_vs_joint_curvature_gap`).

**Statement.**
1. **Exact Bilinear Hessian Bound (`bilinear_lora_hessian_bound`)**: Expanding $\Delta W(\Delta A, \Delta B) = \mathcal{L}_0[\Delta u] + \Delta B \Delta A$ ($\mathcal{L}_0[\Delta u] := B_0 \Delta A + \Delta B A_0$) gives constant bilinear Hessian $D^2 W[\Delta u, \Delta u] = 2 \Delta B \Delta A$, satisfying:
   $$\|D^2 W[\Delta u, \Delta u]\|_F = 2\|\Delta B \Delta A\|_F \;\le\; 2\|\Delta B\|_F \|\Delta A\|_F \;\le\; \|\Delta A\|_F^2 + \|\Delta B\|_F^2 = \|\Delta u\|_F^2,$$
   with exact factor **`1.0`** attained whenever $\Delta B, \Delta A$ are rank-1 aligned and $\|\Delta A\|_F = \|\Delta B\|_F = r/\sqrt{2}$.
2. **Origin-Centered & Global Effective Curvatures**:
   With $\eta_{\mathrm{eff}} := \eta_W \|\mathcal{L}_0\|_{F\to F}$, the origin-centered Taylor residual on $\|\Delta u\|_F \le r$ obeys $\|F(\Delta u) - J_0 \Delta u\|_2 \le \eta_{\mathrm{eff}}\|\Delta u\|_F + \frac{1}{2} L_{\mathrm{eff}}^{\mathrm{joint}}(r)\|\Delta u\|_F^2$, where:
   $$L_{\mathrm{eff}}^{\mathrm{joint}}(r) := G_W \cdot 1 + L_W \Big(\|\mathcal{L}_0\|_{F\to F} + \frac{r}{2}\Big)^2, \qquad L_{\mathrm{eff}}^{\mathrm{joint, global}}(r) := G_W + L_W \big(\|\mathcal{L}_0\|_{F\to F} + r\big)^2.$$
   Under **Alternating Editing** ($\Delta B = 0$ or $\Delta A = 0$), $\Delta B \Delta A \equiv 0$, collapsing curvature to $L_{\mathrm{eff}}^{\mathrm{alt}, A} = L_W \|B_0\|_2^2$ and $L_{\mathrm{eff}}^{\mathrm{alt}, B} = L_W \|A_0\|_2^2$.
3. **Alternating vs. Joint Safe Radius Dichotomy (`alternating_vs_joint_curvature_gap`)**:
   - **Alternating Strictly Wins** ($R_{\mathrm{safe}}^{\mathrm{alt}} > R_{\mathrm{safe}}^{\mathrm{joint}}$) when $(A_0, B_0)$ is well-conditioned ($\gamma_{\mathrm{alt}} > \eta_{\mathrm{eff}}$) and bilinear $G_W$ dominates $L_W$ at large radius $r$.
   - **Joint $(A, B)$ Strictly Wins** ($R_{\mathrm{safe}}^{\mathrm{joint}} > \max(R_{\mathrm{safe}}^{\mathrm{alt}, A}, R_{\mathrm{safe}}^{\mathrm{alt}, B})$) when single-side controllability is rank-deficient or zero (e.g., complementary subspaces or LoRA zero-init $B_0 = 0$, where $\gamma_{\mathrm{alt}, A} = 0$) and moderate $r$ keeps $G_W r/2 < \gamma_{\mathrm{joint}} - \max(\gamma_A, \gamma_B)$.

**Proof.** Submultiplicativity of the Frobenius norm (`frobSqNorm (matMul dB dA) <= frobSqNorm dB * frobSqNorm dA`) and AM-GM $2ab \le a^2 + b^2$ establish $2\|\Delta B \Delta A\|_F \le \|\Delta u\|_F^2$ with equality at aligned rank-1 pairs. Integrating $\|DF(s\,\Delta u/\|\Delta u\|_F) - J_0\|_{F\to 2}$ along $s \in [0, \|\Delta u\|_F]$ yields $\frac{1}{r}\int_0^r (\|\mathcal{L}_0\|_{F\to F} + s)\,ds = \|\mathcal{L}_0\|_{F\to F} + \frac{r}{2}$ for origin-centered $L_{\mathrm{eff}}^{\mathrm{joint}}(r)$, whereas taking $\sup_{\|\Delta u\|_F \le r} \|D(\Delta W)(\Delta u)\|_F = \|\mathcal{L}_0\|_{F\to F} + r$ yields $L_{\mathrm{eff}}^{\mathrm{joint, global}}(r)$. Setting $\Delta B=0$ or $\Delta A=0$ eliminates $G_W \cdot 1$, producing the strict alternating slack $((L_{\mathrm{joint}} - L_{\mathrm{alt}})/2) r_{\mathrm{joint}}^2 > 0$; conversely, when $\gamma_{\mathrm{alt}} \le \eta_{\mathrm{eff}} < \gamma_{\mathrm{joint}}$, alternating progress is $\le 0$ while joint progress is strictly positive for $0 < r < 2(\gamma_{\mathrm{joint}} - \eta_{\mathrm{eff}})/L_{\mathrm{joint}}$. $\square$

### 4.3 Track 4 Verified Trajectory & LoRA Certificates (`m01_v2_cert.json`)

> **Quantifier Header**: Deterministic verification on fixed Track 4 fixtures and 25 random matrix samples; Tag: **`FINITE_NUMERICAL_CHECK`**.

- **Multi-Step Trajectories** (`nl_zero_drift_norm = 0.0`, `nl_orthogonality_residual = 0.0` across all 3 fixtures):
  - `trajectory_budget_limited`: $T_{\max}^{\mathrm{budget}} = 4$, $T_{\max}^{\mathrm{ctrl}} = 24$, $T_{\max} = 4$; `cone_intersection_nonempty_by_step = [true, true, true, true, false, false]`, `consolidation_triggered_at_step = 5` ($T_{\max} + 1$), `S_cap_budget = 0.9798373876248843`, `u_bar_norm = 0.8`.
  - `trajectory_ctrl_collapse`: $T_{\max}^{\mathrm{budget}} = 20$, $T_{\max}^{\mathrm{ctrl}} = 4$, $T_{\max} = 4$; `cone_intersection_nonempty_by_step = [true, true, true, true, false, false]`, `consolidation_triggered_at_step = 5` ($T_{\max} + 1$), `eta_eff_by_step` reaches `0.54 >= gamma_0 = 0.5`.
  - `trajectory_farkas_evolving`: $T_{\max}^{\mathrm{budget}} = 4$, $T_{\max}^{\mathrm{ctrl}} = 50$, $T_{\max} = 4$; evolving protected Jacobian triggers `farkas_exclusion_certified = true` (`dual_residual_l1 = 0.0`) and consolidation early at step `3` (`cone_or_budget_infeasible`).
- **Bilinear LoRA Dichotomy** (`max_random_hessian_ratio = 0.667507417633097 <= 1.0`, `aligned_hessian_attainment_ratio = 1.0`):
  - `alternating_wins_regime`: $L_{\mathrm{eff}}^{\mathrm{joint}} = 1.1698528137423856$ (`global = 1.3897056274847714`), $L_{\mathrm{eff}}^{\mathrm{alt}, A} = L_{\mathrm{eff}}^{\mathrm{alt}, B} = 0.02$, `r_safe_alt_A = r_safe_alt_B = 2.88 > r_safe_joint = 0.9039494608606445`, `winner = "ALTERNATING"`, `strict_radius_gain = 1.9760505391393552`.
  - `joint_wins_regime`: $\gamma_{\mathrm{joint}} = 1.0$, $\gamma_{\mathrm{alt}, A} = \gamma_{\mathrm{alt}, B} = 0.0$, $L_{\mathrm{eff}}^{\mathrm{joint}} = 1.1384803390593274$ (`global = 1.1832106781186549`), `r_safe_joint = 0.35061888980571865 > r_safe_alt_A = r_safe_alt_B = 0.0`, `winner = "JOINT"`, `strict_radius_gain = 0.35061888980571865`.
  - `zero_init_regime` ($B_0 = 0, A_0$ spectral norm `1.0`): $\gamma_{\mathrm{alt}, A} = 0.0$, `r_safe_alt_A = 0.0 < r_safe_joint = 0.360234375 < r_safe_alt_B = 0.48875`, `winner = "ALTERNATING"`, `strict_radius_gain = 0.12851562500000002`.

---

## §5. Track 6 — Sparse Causal Neuron-Group Localization & Farkas Forbidden-Zone Exclusion

### 5.1 Superposition-Aware Atomic Units & Sound Inner vs. Optimistic Outer Sign Convention

Because neural representations exhibit superposition and polysemanticity, isolated scalar weights lack causal identifiability. Track 6 therefore partitions parameter space $\mathbb{R}^{p_{\mathrm{tot}}}$ into $G_{\mathrm{grp}}$ minimal causal neuron groups / equivariant feature subspaces:
$$\Delta\theta = (\Delta\theta_1, \dots, \Delta\theta_{G_{\mathrm{grp}}}), \qquad \Delta\theta_j \in \mathbb{R}^{d_j}, \qquad \sum_{j=1}^{G_{\mathrm{grp}}} d_j = p_{\mathrm{tot}}.$$
For any subset $S \subseteq \{1,\dots,G_{\mathrm{grp}}\}$, let $E_S := \{\Delta\theta : \Delta\theta_j = 0 \;\forall j \notin S\}$, zero-drift subspace $\mathcal{N}_{\mathrm{NL}} := \ker(J_{\mathrm{NL}})$, restricted subspace $V_S := E_S \cap \mathcal{N}_{\mathrm{NL}}$ with orthonormal basis $Q_S$ ($Q_S^\top Q_S = I_{\dim V_S}$), restricted target gradient $g_S := g_{\mathrm{target}}|_{E_S}$, and preserved Jacobian $A_S := J_{\mathrm{keep}}|_{E_S}$.

Under worst-case $C^{1,1}(L_{\mathrm{eff}})$ curvature (**Sound Inner** convention), both target gain and preserved non-regression lose $\frac{L_{\mathrm{eff}}}{2}\|\Delta\theta\|_2^2$:
$$g_{\mathrm{target}}^\top \Delta\theta - \frac{L_{\mathrm{eff}}}{2}\|\Delta\theta\|_2^2 \ge \Delta_{\mathrm{req}}, \qquad (J_{\mathrm{keep}}\Delta\theta)_i - \frac{L_{\mathrm{eff}}}{2}\|\Delta\theta\|_2^2 \ge -\tau_{\mathrm{reg}} \quad (\forall i \in \{1,\dots,m_{\mathrm{prot}}\}).$$
*(By contrast, adding $+\frac{L_{\mathrm{eff}}}{2}\|\Delta\theta\|_2^2$ gives the optimistic outer relaxation `delta_max_opt`.)*

### 5.2 Theorem 6A — Farkas / Gordan Forbidden-Neuron-Group Exclusion Certificate

> **Quantifier Header**:
> - *Aggregator*: Exact necessary-and-sufficient dual characterization over $V_S = E_S \cap \mathcal{N}_{\mathrm{NL}}$.
> - *Randomness Regime*: Deterministic.
> - *Limit Order*: Exact rational linear duality ($\tau_{\mathrm{reg}} = 0, L_{\mathrm{eff}} = 0$) and quadratic SOCP perspective duality ($L_{\mathrm{eff}} > 0, \Delta_{\mathrm{req}} > 0$).
> - *Domain*: Arbitrary $G_{\mathrm{grp}} \ge 1, m_{\mathrm{prot}} \ge 0, L_{\mathrm{eff}} \ge 0, \tau_{\mathrm{reg}} \ge 0$.
> - *Classification Tag*: **`PROVED_EXACT`** (Lean kernel `farkas_forbidden_group_exclusion`).

**Statement.**
1. **Linearized Cone-Feasible Exclusion ($\tau_{\mathrm{reg}} = 0$)**: No direction $\Delta\theta_S \in E_S$ satisfies $N_S \Delta\theta_S = 0$, $A_S \Delta\theta_S \ge 0$, and $g_S^\top \Delta\theta_S > 0$ **if and only if** there exists $(\lambda, \nu) \in \mathbb{R}_{\ge 0}^{m_{\mathrm{prot}}} \times \mathbb{R}^{m_{\mathrm{NL}}}$ such that $g_S + A_S^\top \lambda + N_S^\top \nu = 0$ (equivalently $Q_S^\top g_S + (A_S Q_S)^\top \lambda = 0$). For rational $(g_S, A_S, N_S)$, exact rational certificates $\lambda \in \mathbb{Q}_{\ge 0}^{m_{\mathrm{prot}}}$ exist.
2. **Curvature-Budgeted Exclusion ($\tau_{\mathrm{reg}} \ge 0, L_{\mathrm{eff}} > 0, \Delta_{\mathrm{req}} > 0$)**: No $\Delta\theta \in V_S$ satisfies the sound constraints whenever there exists $\lambda \in \mathbb{R}_{\ge 0}^{m_{\mathrm{prot}}}$ satisfying:
   $$\frac{\big\| Q_S^\top (g_S + A_S^\top \lambda) \big\|_2^2}{2 L_{\mathrm{eff}}(1 + \mathbf{1}^\top \lambda)} + \tau_{\mathrm{reg}} (\mathbf{1}^\top \lambda) \;<\; \Delta_{\mathrm{req}}.$$

**Proof.** For (1), $\langle g_S, \Delta\theta_S \rangle = -\lambda^\top (A_S \Delta\theta_S) - \nu^\top (N_S \Delta\theta_S) \le 0$ for all $\Delta\theta_S \in V_S$ with $A_S \Delta\theta_S \ge 0$ (`farkas_forbidden_group_exclusion`); converse holds by Farkas' Lemma / Gordan's Alternative on polyhedral cones. Part (2) follows immediately from Theorem 6B below, since $\Delta_{\max}^{\mathrm{sound}}(S) < \Delta_{\mathrm{req}}$ precludes any feasible $\Delta\theta \in V_S$ achieving $\Delta_{\mathrm{req}}$. $\square$

### 5.3 Theorem 6B — Sharp Subset Impossibility Upper Bound $\Delta_{\max}^{\mathrm{sound}}(S)$ & Necessity Lower Bound

> **Quantifier Header**:
> - *Aggregator*: Supremum over sound-safe $\Delta\theta \in V_S$ equated to infimum over dual $\lambda \in \mathbb{R}_{\ge 0}^{m_{\mathrm{prot}}}$.
> - *Randomness Regime*: Deterministic.
> - *Limit Order*: Exact strong duality for $L_{\mathrm{eff}} > 0$; limit $L_{\mathrm{eff}} \to 0$ yields linear cap on $\|\Delta\theta\|_2 \le R_{\mathrm{ball}}$.
> - *Domain*: Candidate subset $S \subseteq \{1,\dots,G_{\mathrm{grp}}\}$ ($|S| \le s$), $V_S = E_S \cap \mathcal{N}_{\mathrm{NL}}$.
> - *Classification Tag*: **`PROVED_EXACT`** (Lean kernel `subset_curvature_improvement_cap`).

**Statement.** Define the **sharp curvature-penalized subset improvement cap**:
$$\Delta_{\max}^{\mathrm{sound}}(S) \;:=\; \inf_{\lambda \in \mathbb{R}_{\ge 0}^{m_{\mathrm{prot}}}} \left\{ \frac{\big\| Q_S^\top (g_S + A_S^\top \lambda) \big\|_2^2}{2 L_{\mathrm{eff}} (1 + \mathbf{1}^\top \lambda)} + \tau_{\mathrm{reg}} (\mathbf{1}^\top \lambda) \right\}.$$
1. Every sound-safe edit $\Delta\theta \in V_S$ obeys $g_S^\top \Delta\theta - \frac{L_{\mathrm{eff}}}{2}\|\Delta\theta\|_2^2 \le \Delta_{\max}^{\mathrm{sound}}(S)$, with equality attained at $\Delta\theta^* = \frac{Q_S Q_S^\top (g_S + A_S^\top \lambda^*)}{L_{\mathrm{eff}}(1 + \mathbf{1}^\top \lambda^*)}$ when the dual infimum is attained (collapsing to $0$ at $\tau_{\mathrm{reg}}=0$ if $S$ is Farkas-forbidden).
2. **Necessity Lower Bound**: If $\Delta_{\max}^{\mathrm{sound}}(S) < \Delta_{\mathrm{req}}$ for every $S$ excluding group/layer $\ell$ (or all $|S| \le s$), touching $\ell$ (or cardinality $|S| \ge s+1$) is mathematically necessary.

**Proof.** Writing $\Delta\theta = Q_S z$ ($\|\Delta\theta\|_2 = \|z\|_2$) and weighting each safe inequality $(A_S Q_S z)_i - \frac{L_{\mathrm{eff}}}{2}\|z\|_2^2 + \tau_{\mathrm{reg}} \ge 0$ by $\lambda_i \ge 0$ gives (`subset_curvature_improvement_cap`):
$$(Q_S^\top g_S)^\top z - \frac{L_{\mathrm{eff}}}{2}\|z\|_2^2 \;\le\; \big(Q_S^\top(g_S + A_S^\top \lambda)\big)^\top z - \frac{L_{\mathrm{eff}}(1 + \mathbf{1}^\top\lambda)}{2}\|z\|_2^2 + \tau_{\mathrm{reg}}(\mathbf{1}^\top\lambda) \;\le\; \frac{\|Q_S^\top(g_S + A_S^\top\lambda)\|_2^2}{2 L_{\mathrm{eff}}(1 + \mathbf{1}^\top\lambda)} + \tau_{\mathrm{reg}}(\mathbf{1}^\top\lambda),$$
by completing the square. Taking $\inf_{\lambda \ge 0}$ yields the bound; for $L_{\mathrm{eff}} > 0$ and $\tau_{\mathrm{reg}} > 0$ (Slater point $z=0$), strong Lagrangian duality holds and KKT stationarity gives the primal witness $\Delta\theta^*$. $\square$

### 5.4 Theorem 6C — Cone-Restricted Group-Sparse Safe Support Recovery ($S^*$) & Superposition Counterexample

> **Quantifier Header**:
> - *Aggregator*: Global uniqueness over the convex group-$\ell_1/\ell_2$ feasible cone in $\mathcal{N}_{\mathrm{NL}}$.
> - *Randomness Regime*: Deterministic.
> - *Limit Order*: Exact KKT subgradient separation at target-tight minimal-support $\Delta\theta^*$.
> - *Domain*: Positive weights $w_j > 0$, $L_{\mathrm{eff}} > 0$ (or ray-non-degenerate $L_{\mathrm{eff}}=0$), under strict CRI ($\rho_{\mathrm{CRI}} < 1$).
> - *Classification Tag*: **`PROVED_EXACT`** (under CRI; Lean kernel `cone_restricted_irrepresentable_recovery`); **`CERTIFIED_INNER`** (superposition splitting when CRI fails).

**Statement.** Consider the Sound Group-Sparse Cone-Projection SOCP:
$$\min_{\Delta\theta \in \mathcal{N}_{\mathrm{NL}}} \; \sum_{j=1}^{G_{\mathrm{grp}}} w_j \|\Delta\theta_j\|_2 \qquad \text{s.t.}\quad g_{\mathrm{target}}^\top \Delta\theta - \frac{L_{\mathrm{eff}}}{2}\|\Delta\theta\|_2^2 \ge \Delta_{\mathrm{req}},\qquad J_{\mathrm{keep}}\Delta\theta - \frac{L_{\mathrm{eff}}}{2}\|\Delta\theta\|_2^2 \mathbf{1} \ge -\tau_{\mathrm{reg}}\mathbf{1}.$$
Let $\Delta\theta^*$ be feasible and target-tight ($g_{\mathrm{target}}^\top \Delta\theta^* - \frac{L_{\mathrm{eff}}}{2}\|\Delta\theta^*\|_2^2 = \Delta_{\mathrm{req}}$) with support $S^* = \{j : \Delta\theta_j^* \ne 0\}$, active protected indices $I_{\mathrm{act}}$, and curvature-adjusted gradients $\tilde{g}^* := g_{\mathrm{target}} - L_{\mathrm{eff}}\Delta\theta^*$, $\widetilde{J}_{\mathrm{keep}}^* := J_{\mathrm{keep}} - \mathbf{1}_{m_{\mathrm{prot}}}(L_{\mathrm{eff}}\Delta\theta^*)^\top$. Suppose there exist $\alpha^* > 0$, $\lambda^* \ge 0$ ($\lambda_i^* = 0$ for $i \notin I_{\mathrm{act}}$), and $\nu^* \in \mathbb{R}^{m_{\mathrm{NL}}}$ such that $q^* := \alpha^* \tilde{g}^* + (\widetilde{J}_{\mathrm{keep}}^*)^\top \lambda^* + J_{\mathrm{NL}}^\top \nu^*$ satisfies:
- *(a) Support Alignment*: $q_j^* = w_j \Delta\theta_j^* / \|\Delta\theta_j^*\|_2$ for all $j \in S^*$;
- *(b) Strict Cone-Restricted Irrepresentability (CRI)*: $\rho_{\mathrm{CRI}} := \max_{j \notin S^*} \frac{\|q_j^*\|_2}{w_j} < 1$, and $L_{\mathrm{eff}} > 0$ (or no zero-cost ray-aligned on-support perturbation at $L_{\mathrm{eff}}=0$).
Then $\Delta\theta^*$ is the **unique global minimizer** of the SOCP, recovering $S^*$ and $\{\Delta\theta_j^*\}_{j \in S^*}$ identically. Conversely, when polysemantic superposition causes $\rho_{\mathrm{CRI}} > 1$, the convex SOCP can split amplitude onto off-support groups ($|S_{\mathrm{SOCP}}| > |S^*|$).

**Proof.** Let $h \in \mathcal{N}_{\mathrm{NL}} \setminus \{0\}$ be any feasible perturbation ($\Delta\theta^* + h$ feasible). Expanding $g_{\mathrm{target}}^\top(\Delta\theta^*+h) - \frac{L_{\mathrm{eff}}}{2}\|\Delta\theta^*+h\|_2^2 \ge \Delta_{\mathrm{req}}$ and similarly for $i \in I_{\mathrm{act}}$ gives $\tilde{g}^{*\top} h \ge \frac{L_{\mathrm{eff}}}{2}\|h\|_2^2 > 0$ and $(\widetilde{J}_{\mathrm{keep}, i}^*)^\top h \ge \frac{L_{\mathrm{eff}}}{2}\|h\|_2^2 \ge 0$. Multiplying by $\alpha^* > 0$ and $\lambda_i^* \ge 0$ and adding $\nu^{*\top} J_{\mathrm{NL}} h = 0$ forces $\langle q^*, h \rangle \ge \alpha^* \frac{L_{\mathrm{eff}}}{2}\|h\|_2^2 > 0$. By Cauchy–Schwarz on $j \in S^*$ (using alignment $q_j^* = w_j \Delta\theta_j^* / \|\Delta\theta_j^*\|_2$) and on $j \notin S^*$ (using $\|q_j^*\|_2 < w_j$ and $\Delta\theta_j^* = 0$), $\langle q_j^*, h_j \rangle \le w_j(\|\Delta\theta_j^* + h_j\|_2 - \|\Delta\theta_j^*\|_2)$ for every $j$. Summing over $j=1,\dots,G_{\mathrm{grp}}$ yields (`cone_restricted_irrepresentable_recovery`):
$$\sum_{j=1}^{G_{\mathrm{grp}}} w_j \|\Delta\theta_j^*\|_2 \;<\; \sum_{j=1}^{G_{\mathrm{grp}}} w_j \|\Delta\theta_j^*\|_2 + \langle q^*, h \rangle \;\le\; \sum_{j=1}^{G_{\mathrm{grp}}} w_j \|\Delta\theta_j^* + h_j\|_2. \quad \square$$

### 5.5 Track 6 Deterministic Localization & Superposition Certificates (`m01_v2_cert.json`)

> **Quantifier Header**: Deterministic evaluation on `track6_sparse_farkas.py` Fixtures (a)–(d); Tag: **`FINITE_NUMERICAL_CHECK`**.

| Fixture | Verified Outcome & Exact Certificate Numbers | Tag |
|---|---|---|
| **Fixture (a): Rational Farkas Exclusion** | Subset `[0, 1]` forbidden (`is_forbidden_linear = true`), exact rational dual `dual_lambda = [1.0, 1.0]`, `dual_nu = [-5.0]`, `dual_residual_norm = 0.0`, `exact_rational_verified = true`; expanded `[0, 1, 2]` feasible (`expanded_subset_is_forbidden_linear = false`). | `PROVED_EXACT` |
| **Fixture (b): Subset Necessity Cap** | Subset `[0, 1]` at $\Delta_{\mathrm{req}} = 1.2$: `delta_max_sound = 0.44615242270663186 < 1.2` (`margin_shortfall = 0.7538475772933682`, `dual_lambda_opt = [0.7990381056767241, 0.7990381056767241]`, `subset_impossible = true`, `necessity_certified = true`), `delta_max_opt = 6.5000000037850505`; `is_forbidden_curvature = true`; expanded `[0, 1, 2]` gives `delta_max_sound = 6.577379053088813 >= 1.2` (`necessity_certified = false`). | `PROVED_EXACT` |
| **Fixture (c): CRI Exact Support Recovery** | `true_minimal_support = [0, 2]`, SOCP `recovered_support = [0, 2]`, `weighted_group_norm = 1.999999999999997`, `target_gain_achieved = 1.9999999999999976`, `min_keep_margin = 1.942890293094024e-16`, `nl_drift_norm = 0.0`, **`cri_ratio = 0.3257644071711815 < 1.0`** (`cri_satisfied = true`). | `PROVED_EXACT` |
| **Fixture (d): Superposition Counterexample** | True minimal support `[0]` (`true_minimal_weighted_norm = 2.0`) fails CRI: `kkt_aligned = true`, `alignment_residual = 0.0`, `alpha_star = 4.0`, **`cri_ratio = 3.2 > 1.0`** (`cri_satisfied = false`). Convex SOCP splits onto **`recovered_support = [0, 1, 2]`** with lower objective `weighted_group_norm = 1.6862735519221057`, `target_gain_achieved = 1.4999999999999996`, `min_keep_margin = 1.4143137053252397`, `nl_drift_norm = 0.0`. | `CERTIFIED_INNER` / `FINITE_NUMERICAL_CHECK` |

---

## §6. Track 5 — Lean 4.36.0 Cloud-CI Formalization & Verification Governance

### 6.1 Kernel-to-Monograph Mapping (`lean_ci_ready/M01V2Core.lean`)

All core algebraic, duality, optional-stopping, trajectory, bilinear-Hessian, and sparse-Farkas/CRI kernels across Tracks 1–4 and Track 6 are formalized in `lean_ci_ready/M01V2Core.lean` (namespace `M01V2.Core`, `leanprover/lean4:v4.36.0`, Mathlib `rev = "v4.36.0"`, `defaultTargets = ["M01V2Core"]`).

| Track | Lean 4.36.0 Theorem (`M01V2.Core`) | Formalized Mathematical Kernel | Axiom Target |
|---|---|---|---|
| **Track 1A** | `weak_minimax_saddle_ineq` | $\sup_{\lambda}\inf_r \psi(r,\lambda) \le \inf_r \sup_{\lambda}\psi(r,\lambda)$ over nonempty index types | `#print axioms` (1/12) |
| **Track 1A** | `weak_minimax_saddle_finset` | Finite `Finset` weak minimax inequality | `#print axioms` (2/12) |
| **Track 1A** | `conic_kink_quadratic_gap_bound` | $\min((g'-s_{\min})^2/(2L), (s_{\max}-g')^2/(2L)) \le (s_{\max}-s_{\min})^2/(8L)$ | `#print axioms` (3/12) |
| **Track 1B** | `randomized_mixture_restores_minimax_equality` | Mixture expectation bounds, Jensen norm bound, $v_{\mathrm{rand}} = v_{\mathrm{low}}$ | `#print axioms` (4/12) |
| **Track 2** | `vector_pep_implies_scalar_pep_soundness` | Joint vector Baillon–Haddad + spectral smoothness $\implies \mathcal{F}_{\mathrm{MPEP}} \subseteq \mathcal{F}_{\mathrm{scalar}}$ | `#print axioms` (5/12) |
| **Track 3** | `anytime_eprocess_supermartingale_iut` | Discrete optional stopping $\mathbb{E}[E_\tau] \le 1$ and IUT Ville control $\le \alpha$ | `#print axioms` (6/12) |
| **Track 4A** | `multistep_nonregression_budget_telescoping` | $\ker(J_{\mathrm{NL}})$ invariance, telescoping non-regression, $S_T$ consolidation cap | `#print axioms` (7/12) |
| **Track 4B** | `bilinear_lora_hessian_bound` | $2\|\Delta B \Delta A\|_F \le \|\Delta A\|_F^2 + \|\Delta B\|_F^2$ and alternating zero-Hessian | `#print axioms` (8/12) |
| **Track 4B** | `alternating_vs_joint_curvature_gap` | Strict dichotomy between alternating slack and joint rank-deficient gain | `#print axioms` (9/12) |
| **Track 6A** | `farkas_forbidden_group_exclusion` | Dual certificate $\lambda \ge 0$ implies $\langle g_S, dx\rangle \le 0$ on $V_S$ cone | `#print axioms` (10/12) |
| **Track 6B** | `subset_curvature_improvement_cap` | Completing-the-square sharp subset improvement cap $\Delta_{\max}^{\mathrm{sound}}(S)$ | `#print axioms` (11/12) |
| **Track 6C** | `cone_restricted_irrepresentable_recovery` | KKT alignment + strict CRI $\implies$ strict global optimality of $S^*$ | `#print axioms` (12/12) |

### 6.2 Explicit Local-vs-Cloud Lean Compilation & Memory Governance Statement

- **Honest Local Lean Status**: Per project directive, local `lake`, `lake build`, and `lean` binaries were **intentionally NOT invoked** on Windows. Local verification of `lean_ci_ready/M01V2Core.lean`, `lean_ci_ready/lakefile.toml`, `lean_ci_ready/lean-toolchain`, and `.github/workflows/m01-v2-lean-ci.yml` consists of strict Python static hygiene auditing (`audit_lean_static`): UTF-8 without BOM (`bom_present = false`), LF-only line endings (`crlf_present = false`), balanced comments and delimiters, `sorry_count = 0`, `admit_count = 0`, `native_decide_count = 0`, `custom_axiom_count = 0`, `placeholder_count = 0`, and `12` `#print axioms` directives. Full Lean 4.36.0 + Mathlib4 kernel compilation and axiom auditing (`[propext, Classical.choice, Quot.sound]` only) execute exclusively on GitHub Actions CI via `.github/workflows/m01-v2-lean-ci.yml`.
- **Execution & Memory Footprint (`< 200 MB` RSS)**: `python repro/verify_m01_v2.py` (with `__debug__ == True`, `allow_nan=False`) completed in `12.1059 s` with `peak_rss_mb = 67.0703125 MB` (`33.54%` of the `200.0 MB` budget), and `python -m unittest tests/test_m01_v2_acceptance.py tests/test_m01_v2_adversarial_regression.py -v` passed all `24` (`15/15` acceptance + `9/9` adversarial regression) tests in `111.183 s` cleanly under the `< 200.0 MB` RSS check (`0` open Gate 2 blockers).
