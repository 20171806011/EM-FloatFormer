# Law III — Adaptive Recovery Law

> **Operational Question:** *When an archive compresses a source within $\varepsilon$ of its information-theoretic limit, how many adaptive observations $K^*(\varepsilon, \tau)$ are required to recover lost distinctions?*
> **Primary Pillars:** [R304-L2 (Memory vs. Active Re-Read Limit Law)](https://github.com/20171806011/EM-FloatFormer/tree/formalization/r304-l2-lean4-full) · [Capsule 3 (Adaptive Conditional-TC Peeling)](https://github.com/20171806011/EM-FloatFormer/tree/research/theory-manuscripts-and-negative-results-20261231/manuscripts/09_Astra63_Blitz_20261231/blitz_03_capsule3_l2_theory_b_duality_part2.md)
> **Primary Verification Tiers:** `KERNEL_VERIFIED_REDUCTION` (R304-L2 Green Run `52555646103`) · `MANUSCRIPT_PROOF` + `EXACT_CERTIFICATE_VERIFIED` (Capsule 3 Theorem 1) · `OPEN_FRONTIER` ([OC01](../../open_challenges/OC01/README.md), [OC03](../../open_challenges/OC03/README.md))

---

## 1. Flagship Problem & Honest Boundary

R304-L2 is one of EM-FloatFormer's strongest independent contributions: if an agent stores an archive $S = E(X)$ within slack $\varepsilon > 0$ of the optimal compression floor, how many adaptive re-reads $K^*(\varepsilon, \tau)$ must **any** architecture expend to achieve target prediction error $\tau$ after future partial erasure?

- **What is proved:** Finite-length leading-term structure, matching upper/lower bounds over structured adaptive trees (formalized in `formalization/r304_l2_lean4/`, Run `52555646103`, 0 `sorry`, 0 custom axioms), and the **exact adaptive conditional-TC peeling conservation law** (Capsule 3 Theorem 1).
- **What is explicitly open (NOT overstated as closed):**
  1. Removing column-multiplicity caps in full unrestricted adaptive trees near the critical regime $\tau \to \tau_{\mathrm{1-read}}$ ([Open Challenge OC01](../../open_challenges/OC01/README.md));
  2. Convergence vs. persistent oscillation of the second-order finite-length archive residual $R_n$ under dual-bank optimization ([Open Challenge OC03](../../open_challenges/OC03/README.md)).

---

## 2. Core Quantitative Results

### Theorem III.1 — Exact Adaptive Conditional-TC Peeling Conservation (`MANUSCRIPT_PROOF` + `EXACT_CERTIFICATE_VERIFIED`)
For any finite correlated source $Z = (Z_1, \dots, Z_d)$, any archive $S = E(Z)$, and any admissible adaptive read policy $\pi$ stopping at random depth $L$ with transcript $H_t$,

$$\mathrm{TC}(Z \mid S) \;=\; \mathbb{E}\!\left[\sum_{t < L} \mathcal{J}(S, H_t)\right] + \mathbb{E}[\mathcal{C}(S, H_L)],$$

where $\mathcal{J}(S, H_t) = \mathrm{TC}(Z \mid S, H_t) - \mathbb{E}[\mathrm{TC}(Z \mid S, H_{t+1}) \mid S, H_t] = \sum_{i \neq q_t} I(Z_{q_t}; Z_i \mid S, H_t)$ is the exact conditional mutual information peeled at step $t$ and $\mathcal{C}(S, H_L) = \mathrm{TC}(Z \mid S, H_L)$ is the terminal unrecovered residual.
- **Independent Verification:** Verified to machine precision ($1.11 \times 10^{-16}$) on an explicit adaptive branching policy in [`verify_theorem_xt1_cross_pillar.py`](../../certificates/independent_checkers/verify_theorem_xt1_cross_pillar.py).

### Theorem III.2 — No-Go Obstruction for Unrestricted Additive KL Charging (`MANUSCRIPT_PROOF` — Negative Result)
Proves (Capsule 3 Part II) that naive additive KL charging across multiple separately rooted adaptive filtrations fails in general without a column-multiplicity bound ([Museum M-005](../../museum/INDEX.md#m-005), [M-006](../../museum/INDEX.md#m-006)); exact incidence conditions and fractional transport replacements are established instead.

### Theorem III.3 — R304-L2 Formalized Adaptive Tree Bounds (`KERNEL_VERIFIED_REDUCTION`, Run `52555646103`)
Machine-checked Lean 4.36.0 proof covering the finite-length leading-term structure, structured adaptive-tree recovery bounds, and exact baseline failure records (`manuscripts/02_R304_L2_Memory_Reread/records/baseline_*fail.txt`).

---

## 3. Cross-Pillar Connections & Open Challenges
- **Outgoing `QUANTITATIVELY_TRANSFERS`:** Supplies residual deficit $\Delta_I(b,K)$ into **[Theorem XT-1](../../bridges/theorem_xt1_four_pillar_transfer.md)**.
- **Open Frontiers:** [OC01](../../open_challenges/OC01/README.md) (unrestricted adaptive recovery without column caps), [OC03](../../open_challenges/OC03/README.md) (convergence vs. oscillation of $R_n$), [OC04](../../open_challenges/OC04/README.md) (archive-to-information transfer under adaptive selection).
- **Refutations:** [M-005](../../museum/INDEX.md#m-005), [M-006](../../museum/INDEX.md#m-006), [M-011](../../museum/INDEX.md#m-011), [M-012](../../museum/INDEX.md#m-012).
