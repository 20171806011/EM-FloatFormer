# Law IV — Information Acquisition Law

> **Operational Question:** *Which sequential acquisition strategies recover decision-relevant information efficiently, and how sharply does greedy acquisition degrade under distributional perturbations?*
> **Primary Pillars:** [UMT-1 (Quotient-Restricted Learning)](https://github.com/20171806011/EM-FloatFormer/tree/formalization/umt1-lean4-full) · [Theory B-1780 Digest](https://github.com/20171806011/EM-FloatFormer/tree/research/theory-manuscripts-and-negative-results-20261231/manuscripts/08_Unified_Theory_Prep/THEORY_B_1780_DIGEST.md)
> **Primary Verification Tiers:** `KERNEL_VERIFIED_REDUCTION` (UMT-1 Green Run `52704236440`) · `MANUSCRIPT_PROOF` · `OPEN_FRONTIER` ([OC02](../../open_challenges/OC02/README.md), [OC04](../../open_challenges/OC04/README.md))

---

## 1. Precise Scope & Referee-Grade Boundaries

Law IV governs sequential information acquisition and quotient-restricted learning across two interacting tracks:
1. **UMT-1 (Quotient-Restricted Learning & Abstention):** Formalizes exact Bayes risk lower bounds, zero-information / phase-stripped abstention barriers, and information-capacity ceilings under quotient restrictions (Lean 4.36.0 Green Run `52704236440`, 0 `sorry`, 0 custom axioms; all 9 intermediate audit passes `AUDIT_pass1..9` archived).
2. **Theory B-1780 (Greedy Information Acquisition & $\sqrt{\delta}$ Criticality):** Studies greedy mutual-information / submodular acquisition ratios under $\delta$-KL distributional perturbations.

### Mandatory Epistemic Guardrails
- **Not One Universal $\sqrt{\delta}$ Class ([Museum M-016](../../museum/INDEX.md#m-016)):** Although $\sqrt{\delta}$ perturbations appear in both Theory B greedy instability and information-geometry Pinsker bounds, distinct tangent geometries produce distinct mechanisms; we explicitly reject claiming a single universal critical exponent without a common tangent-cone theorem.
- **Greedy Tie-Breaking Matters ([Museum M-007](../../museum/INDEX.md#m-007)):** Continuity of mutual information does not imply linear perturbation stability of greedy selection ratios, and weak $U(1) \to C_M$ approximation fails to preserve adversarial greedy ties (Capsule 2).
- **Information Is Not Bit Accuracy ([Museum M-004](../../museum/INDEX.md#m-004)):** Mutual information gains in Theory B do not automatically translate into R304 bit-error recovery guarantees without loss-specific conversion hypotheses (exact BEC vs. BSC counterexample verified in [`theorem_xt1_and_museum_cert.json`](../../certificates/exact/theorem_xt1_and_museum_cert.json)).

---

## 2. Core Quantitative Results

### Theorem IV.1 — UMT-1 Quotient-Restricted Information & Zero-Info Abstention Law (`KERNEL_VERIFIED_REDUCTION`, Run `52704236440`)
Establishes that any predictor restricted to an invariant quotient $\pi(X)$ cannot beat the Blackwell-optimal risk of the quotient channel, and when phase or signal energy collapses onto a degenerate fiber (`POWER_ONLY` or `NULL_68` controls), honest abstention is information-theoretically forced.

### Theorem IV.2 — Theory B-1780 Greedy Perturbation Singularity & Ratio Bounds (`MANUSCRIPT_PROOF`)
Characterizes greedy acquisition approximation ratios and demonstrates explicit $\Theta(\sqrt{\delta})$ sensitivity to KL-ball perturbations around tie-breaking boundaries; the exact universal greedy-information critical constant remains an explicit open challenge ([OC02](../../open_challenges/OC02/README.md)).

### Theorem IV.3 — Corrected Information-Geometry Bridge (`MANUSCRIPT_PROOF`, Capsule 1)
Repairs four subtle defects in early cross-pillar drafts (converting $b$-bit budgets via $b \ln 2$ in nats, eliminating the refuted `/ln|G|` finite-group Pinsker scaling in [Museum M-017](../../museum/INDEX.md#m-017), identifying exact $C^{1,1}$ amplitude constants, and adding first-harmonic compatibility for continuous $U(1)$).

---

## 3. Cross-Pillar Connections & Open Challenges
- **Open Frontiers:** [OC02](../../open_challenges/OC02/README.md) (greedy-information critical constant), [OC04](../../open_challenges/OC04/README.md) (quantitative archive-to-information transfer under adaptive selection).
- **Empirical Anchor:** `Qwen3.5-4B-EM v5.0` Gate A abstention controls (`power68 = 1.0`, `null68 = 1.0`) and R304-style adaptive streaming burst re-read (`Gate A / v50_stream_reread`).
