# Law II — Minimum Representation Law

> **Operational Question:** *How much finite memory is necessary and sufficient to preserve all decision-relevant distinctions without additional observations, and when is computing that minimum memory decidable?*
> **Primary Pillars:** [UMT-2 (Theory A Decidability & Minimum Memory)](https://github.com/20171806011/EM-FloatFormer/tree/formalization/umt2-lean4-full) · [Master Object Theorem U](../../foundations/master_object.md)
> **Primary Verification Tiers:** `KERNEL_VERIFIED_REDUCTION` (UMT-2 Cloud CI Run `53151825490`, 38 files, 94/94 kernel-audited theorems, 0 sorry/axioms/warnings) · `MANUSCRIPT_PROOF`

---

## 1. Precise Formulation & Distinctions

Law II studies the $k = 0$ (no-reread) slice of the unified decision-value functional $\mathfrak{R}_{\mathcal{I}}$: given a state space $\mathsf{X}$, query set $\mathcal{Q}$, loss $L$, and worst-case tolerance $D$, what is the minimum archive size $M^*(D, 0)$?

### Mandatory Distinctions
1. **Dimension Is Not Bit Capacity ([Museum M-003](../../museum/INDEX.md#m-003)):** A finite-dimensional real vector $v \in \mathbb{R}^d$ with unbounded precision encodes infinite Shannon bits. All Law II capacity bounds operate on **finite discrete alphabets** $[M]$ (capacity $\log_2 M$ bits) or explicitly quantized precision grids.
2. **Exact vs. Approximate Compatible Covers:** At $D = 0$ with unique optimal answers, minimum archive states correspond bijectively to distinct response profiles (Myhill-Nerode / Blackwell minimal quotient). At $D > 0$, fibers may overlap in feasible action sets $A_{x,q}(D)$, yielding a **hypergraph / compatibility-graph chromatic number** rather than a simple partition.
3. **Fixed Cutpoint vs. Input Cutpoint Decidability:** Computing minimum-memory representations under probabilistic or thresholded acceptance separates sharply depending on whether the cutpoint $\lambda_0$ is fixed or part of the problem input.

---

## 2. Core Quantitative & Complexity Results

### Theorem II.1 — Exact Compatible-Cover Characterization (`MANUSCRIPT_PROOF`)
For deterministic finite-state post-hoc decision problems without additional reads ($k=0$),

$$K^*(D) = \min \left\{ |\mathcal{B}| : \bigcup_{B \in \mathcal{B}} B = \mathsf{X},\; \forall B \in \mathcal{B},\; \forall q \in \mathcal{Q},\; \bigcap_{x \in B} A_{x,q}(D) \neq \varnothing \right\}.$$

### Theorem II.2 — Fixed-Cutpoint vs. Input-Cutpoint Decidability Separation & Hypergraph Reductions (`KERNEL_VERIFIED_REDUCTION`, UMT-2)
Formalized across Chapters 1–5 of `formalization/umt2_lean4/` (zero `sorry`, zero custom axioms):
- Exact dependency DAG of Theory A memory realizations;
- Sharp decidability vs. undecidability separation across cutpoint quantifiers;
- Exact conditional hypergraph-coloring and permutation-test rigidity soundness reductions (`Ch04_P4B`, `Ch04_P4C`, `Ch05_P4`).

---

## 3. Cross-Pillar Connections
- **Incoming `SPECIALIZES`:** Specializes [Theorem U](../../foundations/master_object.md) to $k = 0$.
- **Outgoing `QUANTITATIVELY_TRANSFERS`:** Feeds finite-archive bit deficit $H_0 - b \ln 2$ into [Law III](../03_adaptive_recovery/README.md) and [Theorem XT-1](../../bridges/theorem_xt1_four_pillar_transfer.md).
- **Refutations & Counterexamples:** [M-003](../../museum/INDEX.md#m-003) (parameter dimension $\neq$ bit capacity); referee critiques preserved verbatim in `manuscripts/04_UMT2_TheoryA_Decidability/stages/`.
