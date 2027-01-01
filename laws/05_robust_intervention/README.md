# Law V — Robust Intervention Law

> **Operational Question:** *Which parameter interventions remain simultaneously valid across all compatible worlds inside a nonlinear Taylor envelope, and when can the minimal causal neuron support be uniquely localized?*
> **Primary Pillars:** [M01 v2.0 (Lean 4.36.0)](https://github.com/20171806011/EM-FloatFormer/tree/formalization/m01-v2-lean4) · [M01 v2.1 Frontier Closure](https://github.com/20171806011/EM-FloatFormer/tree/research/theory-manuscripts-and-negative-results-20261231/manuscripts/09_Astra63_Blitz_20261231/blitz_04_m01_kink_and_multilayer_cri.md)
> **Primary Verification Tiers:** `KERNEL_VERIFIED_FULL` (M01 v2.0 Run `52521997695`, 12/12 thms) · `MANUSCRIPT_PROOF` + `EXACT_CERTIFICATE_VERIFIED` (M01 v2.1 Theorem 1C & Theorems 6D–6F) · `OPEN_FRONTIER` ([OC05](../../open_challenges/OC05/README.md))

---

## 1. Major Breakthrough: Closure of M01 Frontier A (Theorem 1C)

M01 v2.0 established an exact anisotropic conic saddle theory (`v_minus <= v_star_low <= v_star_up <= v_plus`) and observed a small gap $\Delta_{\mathrm{kink}} = 0.002415$ on the `t=9` interior-cone-kink witness between $v_{*,\mathrm{low}}^{\mathcal{K}} = 0.41315598325876535$ and the scalar radius envelope $v_{*,\mathrm{up}}^{\mathcal{K}} = 0.41557139618511729$. Seven searched $C^{1,1}$ map families all failed to produce a deterministic loss exceeding $v_{*,\mathrm{low}}^{\mathcal{K}}$.

**M01 v2.1 Theorem 1C (`PROVED_EXACT`) proves why:** the deterministic conic kink gap is **identically zero**.

### Theorem V.1 (Theorem 1C — Continuous Taylor-Envelope Minimax Collapse)
Let $T_{\mathcal{K}} \subseteq \mathbb{R}^m$ be nonempty, closed, and convex, $B_R = \{ u \in \mathbb{R}^p : \|u\|_2 \le R \}$, and $\mathcal{H}_{W,\widehat{D}}$ be the class of continuous maps satisfying $\|F(u) - F_0 - J u\|_2 \le \eta_{\mathrm{jac}}\|u\|_2 + \frac{L_{\mathrm{lip}}}{2}\|u\|_2^2$ (containing all aligned quadratics $F_\lambda$). Then, under the exact quantifier order $\sup_F \inf_u$ (and $\sup_F \inf_\mu$),

$$\boxed{v_{*,\mathrm{det}}^{\mathcal{K}} \;=\; v_{*,\mathrm{rand}}^{\mathcal{K}} \;=\; v_{*,\mathrm{low}}^{\mathcal{K}} \;=\; \beta}$$

unconditionally—requiring neither full row rank of $J$, smooth cone boundary, nor unique active cone face.

- **Proof Mechanism:** Whenever $F(B_R) \cap T_{\mathcal{K}} = \varnothing$, the projection normal $\lambda(u) = (P_{T_{\mathcal{K}}}(F(u)) - F(u))/\|P_{T_{\mathcal{K}}}(F(u)) - F(u)\|_2$ is continuous on $B_R$, so the group-soft-thresholding best-response map $\Psi_\varepsilon : B_R \to B_R$ has a **Brouwer fixed point** $u_\varepsilon = \Psi_\varepsilon(u_\varepsilon)$ giving $\operatorname{dist}_2(F(u_\varepsilon), T_{\mathcal{K}}) \le \beta + \frac{\varepsilon R^2}{2}$.
- **Independent Verification (`m01_v21_cert.json`):** Verified on the exact `t=9` witness across 8 diverse continuous adversarial maps (including non-$C^1$ piecewise, dual-face switching, oscillatory, rotational, and worst-case aligned quadratic) with fixed-point residuals $\le 10^{-13}$ and global lower-bound attainment `0.41315598325876562 == beta`.
- **Critical Quantifier Warning:** $\sup_F \inf_\mu$ **cannot** be swapped with $\inf_\mu \sup_F$! Explicit 1D→2D witness verified: $\sup_F \inf_\mu = 1.362544 < \inf_\mu \sup_F = 1.500000$ ([Quantifier Registry](../../foundations/quantifier_registry.md)).

---

## 2. Depth-3 Coupled ReLU-LoRA Localization & Superposition Identifiability (Theorems 6D–6F)

### Theorem V.2 (Theorem 6D.1–6D.4 — Coupled Depth-3 Recovery)
For two-layer edited ReLU-LoRA networks inside a certified fixed-activation-mask ball, the exact coupled Hessian $D^2 f_i$ contains both within-layer LoRA curvature and cross-layer bilinear coupling $K_{\mathrm{depth3}} = \begin{pmatrix} c_2 \eta_1 & t_1 t_2 \\ t_1 t_2 & c_1 \eta_2 \end{pmatrix}$ (so affine edits in both layers still have nonzero curvature $\gamma_i t_1 t_2$). Both conservative SOCP recovery and direct nonconvex recovery certificates are proved and verified on an exact rational fixture ($\rho_{\mathrm{CRI}} = 103/300$, coupled Hessian norm $= 1$).

### Theorem V.3 (Theorems 6E–6F — Conditional Block Coherence & Minimal Superposition Quotients)
Characterizes competing minimum-cardinality causal supports via **conditional block coherence** $\mu_{\mathrm{cond}}(S, T)$ (projecting out $S \cap T$) and characterizes when a **unique finest identifiable superposition quotient** exists.

### Explicit Counterexamples Verified (`m01_v21_cert.json`)
1. **Strict CRI Is Not Necessary (`CRI = 1`):** Explicit 2-group witness with forced $\rho_{\mathrm{CRI}} = 1$ yet unique global optimizer (exposed critical-face rank $= 3$).
2. **Convex $\ell_1$ Failure Despite Unique Sparse Support (`CRI = 3.2`):** Unique 1-sparse causal support `{(1,)}` while convex SOCP achieves strictly lower value $5/16 < 1$ on support `{2, 3}`.
3. **No Unique Finest Superposition Quotient:** Support family `{(1,2), (3,4)}` admits 3 identifiable quotient partitions (`P1 = {{1,3},{2,4}}`, `P2 = {{1,4},{2,3}}`, and trivial) and **0** finest partitions.
4. **Pairwise Normalized Gram Is Insufficient:** Two dictionaries $A_+, A_-$ with **identical** absolute normalized Gram matrices ($\Delta = 0$) and identical $\rho_{\mathrm{CRI}} = 3.2$ have 1 vs. 3 minimum supports, cleanly separated by conditional coherence (`0.3333` vs. `1.0000`).

---

## 3. Cross-Pillar Connections & Open Frontier
- **Incoming `QUANTITATIVELY_TRANSFERS`:** Absorbs Law I $\varepsilon_{\mathrm{Haar}}(M)$ and Laws II–III $\eta_{\mathrm{info}}(b,K)$ inside **[Theorem XT-1](../../bridges/theorem_xt1_four_pillar_transfer.md)**.
- **Open Frontier:** [OC05](../../open_challenges/OC05/README.md) (robust rank-$r$ bilinear LoRA feasibility vs. convex nuclear-norm relaxation, [Museum M-010](../../museum/INDEX.md#m-010)).
- **Empirical Anchor:** `M01CRICausalRouter` operating inside `Qwen3.5-4B-EM v5.0` (enforcing zero-leakage hard gate `Gate E: byte_equal = True, max_abs_diff = 0.0`).
