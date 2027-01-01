# Theorem XT-1: Cross-Pillar Quantitative Transfer & Phase-Cutoff Theorem

> **Status:** `MANUSCRIPT_PROOF` + `EXACT_CERTIFICATE_VERIFIED` (independent numerical/exact verification in [`theorem_xt1_and_museum_cert.json`](../certificates/exact/theorem_xt1_and_museum_cert.json) via [`verify_theorem_xt1_cross_pillar.py`](../certificates/independent_checkers/verify_theorem_xt1_cross_pillar.py)).
> **DAG Edge Type:** `QUANTITATIVELY_TRANSFERS` across Laws I, II, III, and V.

---

## 1. Motivation: Passing the Removal Test

As emphasized in our independent architectural audit, a unified framework must contain at least one **nontrivial cross-pillar quantitative theorem** whose conclusion cannot be obtained from any single pillar in isolation. **Theorem XT-1** couples three distinct quantitative results—finite-group Haar discretization (Law I), bounded-memory adaptive conditional-TC recovery (Laws II–III), and deterministic conic saddle collapse (Law V)—into one explicit minimax formula with a sharp zero-edit phase cutoff.

---

## 2. Assumptions & Exact Quantifier Order

Let $\mathfrak{E}$ be a resource-constrained statistical experiment equipped with:
1. **Law I (Compact $U(1)$ Symmetry Module):** A $2\pi$-periodic $C^{1,1}(L_\theta)$ phase-orbit response approximated by the $M$-point cyclic subgroup $C_M \subset U(1)$, with Haar averaging discrepancy $\Pi_{C_M} - \Pi_{U(1)}$.
2. **Laws II–III (Archive & Adaptive Acquisition Module):** A $b$-bit archive $S = E(X)$ and an admissible adaptive read policy $\pi$ of depth $L \le K$ satisfying $I(\Theta; H^\pi \mid X, S) = 0$, leaving residual conditional mutual information deficit $\Delta_I(b, K) := I(\Theta; X \mid S, H^\pi) \ge 0$ (measured in **nats**, with $b$ bits converted via $b \ln 2$) and observation sensitivity constant $A_{\mathrm{obs}} \ge 0$ such that the induced first-order model drift satisfies
   $$\eta_{\mathrm{info}}(b, K) \le A_{\mathrm{obs}} \sqrt{\tfrac{1}{2}\Delta_I(b, K)}.$$
3. **Law V (Whitened Conic Intervention Module):** A translated polyhedral safety cone $T_{\mathcal{K}} = \{ y \in \mathbb{R}^{m_{\mathrm{obj}}+m_{\mathrm{prot}}} : y_{\mathrm{obj}} = b_{\mathrm{obj}},\; y_{\mathrm{prot}} \ge -\tau_{\mathrm{reg}} \}$, edit trust ball $B_R = \{ u \in \mathbb{R}^p : \|u\|_2 \le R \}$, baseline Jacobian $J \in \mathbb{R}^{m \times p}$, baseline Jacobian uncertainty $\eta_0 \ge 0$, and second-order Lipschitz constant $L_{\mathrm{lip}} \ge 0$. Let $\mathcal{H}_{\mathrm{eff}}(M,b,K)$ denote all continuous maps $F : B_R \to \mathbb{R}^m$ obeying the coupled Taylor remainder envelope
   $$\|F(u) - F_0 - J u\|_2 \le \eta_{\mathrm{eff}}(M, b, K)\,\|u\|_2 + \frac{L_{\mathrm{lip}}}{2}\|u\|_2^2,$$
   where
   $$\eta_{\mathrm{eff}}(M, b, K) := \eta_0 + \underbrace{\frac{\pi^2}{8 M^2} L_\theta}_{\varepsilon_{\mathrm{Haar}}(M)\;(\text{Law I})} + \underbrace{A_{\mathrm{obs}}\sqrt{\tfrac{1}{2}\Delta_I(b, K)}}_{\eta_{\mathrm{info}}(b, K)\;(\text{Laws II--III})}.$$

---

## 3. Statement of Theorem XT-1

Define the radial conjugate $\Phi_R(s) := \max_{0 \le r \le R} \big(s r - \frac{L_{\mathrm{lip}}}{2} r^2\big)$ for $s \ge 0$ and the unit supporting-normal polar cone $\mathcal{K}^1 = \{ \lambda \in \mathbb{R}^{m_{\mathrm{obj}}} \times \mathbb{R}_+^{m_{\mathrm{prot}}} : \|\lambda\|_2 = 1 \}$.

1. **(Exact Sharpness of Component Budgets)**
   - *(Law I)* For every $M \ge 1$, $\sup_{f \in C^{1,1}_{2\pi}(L_\theta)} |(\Pi_{C_M} - \Pi_{U(1)}) f| = \frac{\pi^2}{8 M^2} L_\theta$, attained identically by the $2\pi/M$-periodic symmetric piecewise-parabolic Euler spline.
   - *(Laws II–III)* Every adaptive transcript obeys the exact conditional total-correlation peeling conservation identity
     $$\mathrm{TC}(Z \mid S) = \mathbb{E}\!\left[\sum_{t < L} \mathcal{J}(S, H_t)\right] + \mathbb{E}[\mathcal{C}(S, H_L)],$$
     governing how each adaptive read converts archive deficit into reduced $\Delta_I(b, K)$.
2. **(Exact Four-Pillar Minimax Transfer Equality)**
   Under the exact quantifier order $\sup_F \inf_u$ (and $\sup_F \inf_\mu$), the deterministic and randomized worst-case conic intervention residuals coincide identically and satisfy:
   $$v_{*,\mathrm{det}}^{\mathcal{K}}(M, b, K) = v_{*,\mathrm{rand}}^{\mathcal{K}}(M, b, K) = \beta\!\big(\eta_{\mathrm{eff}}(M,b,K)\big),$$
   where
   $$\beta(\eta) := \max\!\left(0,\; \sup_{\lambda \in \mathcal{K}^1} \left\{ \lambda^\top b_{\mathrm{eff}} - \Phi_R\!\Big(\big(\|J^\top \lambda\|_2 - \eta\big)_+\Big) \right\}\right).$$
3. **(Sharp Joint Phase Cutoff)**
   Whenever the combined discretization and information-deficit uncertainty crosses the spectral barrier
   $$\eta_0 + \frac{\pi^2}{8 M^2} L_\theta + A_{\mathrm{obs}}\sqrt{\tfrac{1}{2}\Delta_I(b, K)} \;\ge\; \|J\|_{\mathrm{op}},$$
   the group-soft-thresholding Brouwer fixed-point map $\Psi_\varepsilon(u) = \min\!\big(R, \frac{(\|J^\top \lambda(u)\|_2 - \eta_{\mathrm{eff}})_+}{L_{\mathrm{lip}}+\varepsilon}\big)\frac{J^\top \lambda(u)}{\|J^\top \lambda(u)\|_2}$ collapses identically to $u_\varepsilon \equiv 0$, forcing the exact worst-case risk to freeze at the zero-edit residual $\operatorname{dist}_2(F_0, T_{\mathcal{K}})$.

---

## 4. Proof Sketch

1. **Law I sharp bound:** Apply the second-order periodic Peano kernel representation to $(\Pi_{C_M} - \Pi_{U(1)}) f$ over period $h = 2\pi/M$; the $L^1$ norm of the shifted Bernoulli kernel equals $h^2 / 32 = \pi^2 / (8 M^2)$, attained by matching the sign of $f''$ to the kernel.
2. **Law II–III conservation & Pinsker transfer:** Telescoping $\mathrm{TC}(Z \mid S, H_t) - \mathbb{E}[\mathrm{TC}(Z \mid S, H_{t+1}) \mid S, H_t]$ yields the exact peeling conservation law; finite Pinsker in nats converts residual conditional divergence into the first-order model uncertainty $\eta_{\mathrm{info}}(b,K)$ (avoiding the false `/ln|G|` scaling refuted in [Museum M-017](../museum/INDEX.md)).
3. **Law V soft-thresholding Brouwer fixed-point closure:** If $F(B_R) \cap T_{\mathcal{K}} \neq \varnothing$, $v^*_{\mathrm{det}}(F) = 0 \le \beta(\eta_{\mathrm{eff}})$. Otherwise the projection normal $\lambda(u) = (P_{T_{\mathcal{K}}}(F(u)) - F(u)) / \|P_{T_{\mathcal{K}}}(F(u)) - F(u)\|_2$ is continuous on $B_R$. For any $\varepsilon > 0$, the unique minimizer of $-\langle J^\top \lambda(u), v \rangle + \eta_{\mathrm{eff}}\|v\|_2 + \frac{L_{\mathrm{lip}}+\varepsilon}{2}\|v\|_2^2$ on $B_R$ is the globally continuous group-soft-thresholding map $\Psi_\varepsilon : B_R \to B_R$. By Brouwer's fixed-point theorem, $\exists u_\varepsilon = \Psi_\varepsilon(u_\varepsilon)$, which gives $\operatorname{dist}_2(F(u_\varepsilon), T_{\mathcal{K}}) \le \beta(\eta_{\mathrm{eff}}) + \frac{\varepsilon R^2}{2}$. Letting $\varepsilon \downarrow 0$ matches the lower bound attained by aligned quadratic maps $F_{\lambda^*}(u) = F_0 + J u - (\eta_{\mathrm{eff}}\|u\|_2 + \frac{L_{\mathrm{lip}}}{2}\|u\|_2^2)\lambda^*$. $\square$

---

## 5. Independent Verification & Three Removal Tests

Executed via [`verify_theorem_xt1_cross_pillar.py`](../certificates/independent_checkers/verify_theorem_xt1_cross_pillar.py) on the exact M01 `t=9` interior-cone-kink witness (`sigma_max(J) = 1.8032`, `||b_obj||_2 = 1.007089581961`):

| Regime $(M, b\text{ bits}, K)$ | $\varepsilon_{\mathrm{Haar}}(M)$ | $\eta_{\mathrm{info}}(b,K)$ | $\eta_{\mathrm{eff}}$ | Exact $\beta(\eta_{\mathrm{eff}})$ | Old $v_{*,\mathrm{up}}$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| $(2,\; 0.5,\; 0)$ | `0.2467` | `0.5001` | `0.99072` | **`0.844975`** | `0.844975` |
| $(4,\; 1.0,\; 1)$ | `0.0617` | `0.3804` | `0.68601` | **`0.699100`** | `0.699100` |
| $(8,\; 2.0,\; 2)$ | `0.0154` | `0.0000` | `0.25932` | **`0.424487`** | `0.426275` |
| $(32,\; 3.0,\; 2)$ | `0.0010` | `0.0000` | `0.24487` | **`0.413867`** | `0.416240` |
| Phase Cutoff ($\eta_{\mathrm{eff}} > 1.8032$) | — | — | `1.8532` | **`1.007089581961`** | Exact match to $\|b_{\mathrm{obj}}\|_2$ |

### Removal Tests (Proving Every Pillar Is Indispensable)
1. **Drop Law I** ($\varepsilon_{\mathrm{Haar}}(2) \mapsto 0$ at $M=2, b=3.0, K=2$): strictly underestimates true worst-case risk by **`0.169818`**.
2. **Drop Laws II–III** ($\eta_{\mathrm{info}}(0.5, 0) \mapsto 0$ at $M=32, b=0.5, K=0$): strictly underestimates true worst-case risk by **`0.316879`**.
3. **Drop Law V Theorem 1C closure** (using old scalar envelope $v_{*,\mathrm{up}}$ at $M=32, b=3.0, K=2$): introduces a spurious relaxation gap of **`0.002373`**.
4. **Sharpness & Conservation Checks:**
   - Haar discretization Euler spline attains $\frac{\pi^2}{8M^2} L_{\mathrm{lip}}$ to $12$ significant digits across $M \in \{2,4,8,16,32\}$.
   - Adaptive conditional-TC peeling conservation verified to $1.11 \times 10^{-16}$ (machine epsilon).
