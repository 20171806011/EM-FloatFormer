# Quantifier Order Registry & Common Value Function

Quantifier swaps silently invalidate minimax and adaptive-recovery theorems. This registry pins the exact quantifier order of every flagship law and counterexample in EM-FloatFormer.

---

## 1. Unified Decision-Value Functional $\mathfrak{R}_{\mathcal{I}}$

Across all five pillars, a resource profile $(G, M, b, k, \delta, \tau)$ determines an optimal attainable risk on experiment $\mathfrak{E}$:

$$\mathfrak{R}_{\mathcal{I}}(M, b, k, \delta, \tau) := \inf_{\substack{E \in \mathcal{E}_b \\ \pi \in \Pi_k \\ d \in \mathcal{D}_{G, M}}} \; \sup_{F \in \mathcal{H}(\delta)} \; \mathcal{L}\big(\mathfrak{E},\, E,\, \pi,\, d,\, F;\, \tau\big)$$

where $\mathcal{L}$ is either worst-case loss (Laws II, V, Theorem U) or expected / high-probability Bayes risk (Laws I, III, IV).

---

## 2. Critical Quantifier Audit Table

| Theorem / Law | Exact Quantifier Order | Non-Interchangeability Witness |
| :--- | :--- | :--- |
| **Theorem 1C (Law V — M01 v2.1)** | $\displaystyle \sup_{F \in \mathcal{H}_{W,\widehat{D}}} \inf_{u \in B_R} \operatorname{dist}_2(F(u), T_{\mathcal{K}}) = \sup_{F \in \mathcal{H}_{W,\widehat{D}}} \inf_{\mu \in \mathcal{P}(B_R)} \operatorname{dist}_2(\mathbb{E}_\mu[F(u)], T_{\mathcal{K}}) = \beta$ | **Cannot swap $\sup_F$ and $\inf_\mu$!** Explicit witness ([M01 v2.1 §1.6](../../certificates/independent_checkers/verify_theorem_xt1_cross_pillar.py)): $p=1, m=2, T_{\mathcal{K}} = \mathbb{R}_-^2, R=3, L=1, F_0=(3/2,11/2), J=(1,3)^\top$ gives $\sup_F \inf_\mu = 1.362544 < \inf_\mu \sup_F = 1.500000$. |
| **Per-Map Randomized Gain (Law V — M01 v2.0)** | $\exists F \in C^{1,1}(L_{\mathrm{lip}}): \; \inf_{\mu} \operatorname{dist}_2(\mathbb{E}_\mu F, T_{\mathcal{K}}) < \inf_u \operatorname{dist}_2(F(u), T_{\mathcal{K}})$ | `F_kink(u) = [u, -u + 0.5 u^2]` achieves $\inf_\mu = 0.0 < \inf_u = 0.3 < \beta = 0.7051$. Consistent with Theorem 1C because equality holds for $\sup_F$, **not** pointwise for every $F$. |
| **Law II (UMT-2 Decidability)** | Fixed cutpoint $\lambda_0$ ($\forall \mathcal{M}$ vs. fixed $\lambda_0$) vs. Input cutpoint $(\mathcal{M}, \lambda)$ | Fixed cutpoint vs. input cutpoint changes the decidability / complexity boundary; never conflate the two quantifier scopes. |
| **Law III (R304-L2 Critical Scaling)** | $\forall \varepsilon > 0,\; \exists$ optimal $(E, \pi)$ vs. fixed $E$ then $\inf_\pi$ | Lower bounds proven over restricted column-multiplicity policies **do not** automatically transfer to unrestricted adaptive policies (see [M-006](../museum/INDEX.md#m-006) & [OC01](../open_challenges/OC01/README.md)). |
| **Law IV (Theory B Greedy Perturbation)** | $\inf_{\text{greedy tie-break}} \text{vs.} \sup_{\text{adversarial tie-break}}$ under $\delta$-KL ball | Weak approximation of $U(1)$ by $C_M$ does not automatically preserve adversarial greedy tie-breaking (see [Capsule 2](../bridges/bridge_status_matrix.md) & [OC02](../open_challenges/OC02/README.md)). |
| **Law V (CRI Uniqueness)** | $\rho_{\mathrm{CRI}} < 1 \implies$ unique support; $\rho_{\mathrm{CRI}} = 1 \not\implies$ non-uniqueness; $\rho_{\mathrm{CRI}} > 1 \not\implies$ non-unique minimal $\ell_0$ support | Explicit witnesses in `m01_v21_cert.json`: `CRI = 1.0` with unique optimizer (critical-face rank 3) and `CRI = 3.2` with unique 1-sparse support where $\ell_1$ relaxation fails. |
