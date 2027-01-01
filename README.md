# EM-FloatFormer: Mechanics of Quotient-Bounded Physical Intelligence

### *Statistical Experiments under Symmetry, Memory, Acquisition, and Intervention Constraints*

> **Repository Research Thesis:** We study how observational symmetries, finite memory, adaptive information acquisition, and intervention constraints jointly determine the attainable risk of a statistical decision system.

---

## Navigation Map (Wikipedia-Style Interlinked Index)

| Section | Purpose | Key Entry Points |
| :--- | :--- | :--- |
| **[Start Here](./START_HERE.md)** | 5-minute guided tour for mathematicians, ML theorists, and reviewers | [START_HERE.md](./START_HERE.md) · [RESEARCH_MAP.md](./RESEARCH_MAP.md) |
| **[Foundations](./foundations/master_object.md)** | Minimal core statistical experiment $\mathfrak{E}$, unified decision-value $\mathfrak{R}_{\mathcal{I}}$, quantifier registry, and 12-tier verification taxonomy | [master_object.md](./foundations/master_object.md) · [decision_value.md](./foundations/decision_value.md) · [quantifier_registry.md](./foundations/quantifier_registry.md) · [verification_taxonomy.md](./foundations/verification_taxonomy.md) |
| **[The Five Quantitative Laws](./laws/01_observable_quotient/README.md)** | Self-contained encyclopedic articles for Laws I–V with assumptions, quantifiers, formal coverage, and refutation pointers | [Law I](./laws/01_observable_quotient/README.md) · [Law II](./laws/02_minimum_representation/README.md) · [Law III](./laws/03_adaptive_recovery/README.md) · [Law IV](./laws/04_information_acquisition/README.md) · [Law V](./laws/05_robust_intervention/README.md) |
| **[Cross-Pillar Bridges](./bridges/bridge_status_matrix.md)** | Honest status audit of every cross-pillar link + **Theorem XT-1** (nontrivial 4-pillar transfer with Removal Tests) | [bridge_status_matrix.md](./bridges/bridge_status_matrix.md) · [theorem_xt1_four_pillar_transfer.md](./bridges/theorem_xt1_four_pillar_transfer.md) |
| **[Theorem Dependency DAG](./theorem_graph/verify_dependencies.py)** | Machine-checked directed acyclic graph with 9 typed edges (`ANALOGOUS_TO` strictly excluded from proof edges) | [nodes.json](./theorem_graph/nodes.json) · [edges.json](./theorem_graph/edges.json) · [verify_dependencies.py](./theorem_graph/verify_dependencies.py) |
| **[Claims Ledger](./CLAIMS_LEDGER.yaml)** | Canonical registry tagging every claim across 12 verification tiers (never conflating lemmas with full theorems) | [CLAIMS_LEDGER.yaml](./CLAIMS_LEDGER.yaml) |
| **[Negative Results & Counterexamples Museum](./museum/INDEX.md)** | **First-class editorial museum** of 16+ refuted inferences, failed conjectures, abandoned proof routes, and assumption-necessity witnesses | [museum/INDEX.md](./museum/INDEX.md) |
| **[Open Frontier Challenges (`OC01–OC05`)](./open_challenges/README.md)** | Five prospectively frozen, contamination-audited, independently checkable mathematical challenges for frontier reasoning models | [open_challenges/README.md](./open_challenges/README.md) · [PROTOCOL.md](./open_challenges/PROTOCOL.md) |
| **[Certificates & Independent Checkers](./certificates/independent_checkers/)** | Standalone NumPy/SciPy verifiers for Theorem XT-1, M01 v2.1 Theorem 1C + Frontier B, and Museum exhibits | [verify_theorem_xt1_cross_pillar.py](./certificates/independent_checkers/verify_theorem_xt1_cross_pillar.py) |
| **[Empirical Validation (`Qwen3.5-4B-EM`)](./pillars/qwen_em/README.md)** | Real-SDR BF16 neural-physical validation (`v4.0 GA` & `v5.0 GA`), clearly separated into offline vs. prospective protocols | [pillars/qwen_em/README.md](./pillars/qwen_em/README.md) |

---

## Three-Level Epistemic Architecture

To prevent notation from disguising open problems as solved theorems, all claims in this repository are strictly partitioned into three levels:

1. **Level 1 — Established Foundations** ([`foundations/`](./foundations/master_object.md)): Observable equivalence and Blackwell sufficiency; finite operational compatibility (**Theorem U**); adaptive conditional-TC peeling conservation; robust action feasibility.
2. **Level 2 — Original Quantitative Results** ([`laws/`](./laws/01_observable_quotient/README.md), [`bridges/`](./bridges/theorem_xt1_four_pillar_transfer.md), [`CLAIMS_LEDGER.yaml`](./CLAIMS_LEDGER.yaml)):
   - **Law I (UMT-3 & Capsule 2):** Sharp $U(1) \to C_M$ Haar discretization bound $\frac{\pi^2}{8M^2} L_{\mathrm{lip}}$, sharp circular quantization floor $\rho_{\mathrm{AWGN}}\frac{\pi^2}{6} 2^{-2b}$, and hardware-deconfounding invariants.
   - **Law II (UMT-2 / Theory A):** Exact minimum-memory characterization, fixed-vs-input cutpoint decidability separation, and conditional hypergraph-coloring reductions.
   - **Law III (R304-L2):** Adaptive memory-vs-reread limit law, exact finite-length leading constant bounds, and adaptive conditional-TC peeling identity.
   - **Law IV (Theory B-1780 & UMT-1):** Greedy information acquisition approximation ratios, $\sqrt{\delta}$ critical perturbation singularity, and quotient-restricted learning bounds.
   - **Law V (M01 v2.0 / v2.1):** Exact anisotropic conic saddle theory, **Theorem 1C** unconditional deterministic kink collapse ($v_{*,\mathrm{det}}^{\mathcal{K}} = v_{*,\mathrm{rand}}^{\mathcal{K}} = v_{*,\mathrm{low}}^{\mathcal{K}} = \beta$ via soft-thresholding Brouwer fixed point), coupled Depth-3 ReLU-LoRA recovery (Theorems 6D–6F), and explicit superposition counterexamples.
   - **Cross-Pillar Bridge (`Theorem XT-1`):** Coupled $(M, b, K)$ quantitative transfer theorem linking Haar discretization, adaptive information deficit, and deterministic conic intervention cutoff — backed by 3 Removal-Test witnesses.
3. **Level 3 — Open Unification Program** ([`open_challenges/`](./open_challenges/README.md)): Five concrete, machine-checkable open mathematical challenges (`OC01`–`OC05`), explicitly documenting dead ends and acceptance criteria.

---

## Core Operational Summary

The five pillars answer five coupled questions on the same resource-constrained statistical experiment $\mathfrak{E}$:

1. **Law I (Observable Quotient):** *Which states must be distinguished under nuisance symmetries?*
2. **Law II (Minimum Representation):** *How much memory preserves those decision-relevant distinctions?*
3. **Law III (Adaptive Recovery):** *How many adaptive observations are required to restore lost distinctions?*
4. **Law IV (Information Acquisition):** *Which acquisition strategies recover those distinctions efficiently?*
5. **Law V (Robust Intervention):** *Which interventions remain simultaneously valid across all unresolved compatible states?*

---

## Cloud-Verified Lean 4.36.0 + Mathlib4 Pillars

All Lean formalizations are compiled exclusively on clean cloud GitHub Actions runners (`Lean 4.36.0 + Mathlib4`, zero `sorry`, zero custom axioms, zero warnings). Per [Verification Taxonomy](./foundations/verification_taxonomy.md), passing CI certifies the formal Lean statements actually written in each branch and never inflates supporting lemmas (`KERNEL_VERIFIED_LEMMA`) or reductions (`KERNEL_VERIFIED_REDUCTION`) into unverified full-paper claims.

| Pillar | Lean 4.36.0 Branch | Companion Manuscript Archive | Status |
| :--- | :--- | :--- | :--- |
| **M01 v2.0** (Inverse Editing & CRI) | [`formalization/m01-v2-lean4`](https://github.com/20171806011/EM-FloatFormer/tree/formalization/m01-v2-lean4) | `formalization/m01_v2_lean4/manuscript/` | Green CI Run `52521997695` (12/12 thms, 0 sorry/axioms/warnings) |
| **R304-L2** (Archive-Reread Limit Law) | [`formalization/r304-l2-lean4-full`](https://github.com/20171806011/EM-FloatFormer/tree/formalization/r304-l2-lean4-full) | `formalization/r304_l2_lean4/manuscript/` | Green CI Run `52555646103` (0 sorry/axioms/warnings) |
| **UMT-1** (Quotient-Restricted Learning) | [`formalization/umt1-lean4-full`](https://github.com/20171806011/EM-FloatFormer/tree/formalization/umt1-lean4-full) | `formalization/umt1_lean4/manuscript/` | Green CI Run `52704236440` (0 sorry/axioms/warnings) |
| **UMT-3** (Continuous Gauge Limits) | [`formalization/umt3-lean4-full`](https://github.com/20171806011/EM-FloatFormer/tree/formalization/umt3-lean4-full) | `formalization/umt3_lean4/manuscript/` | Green CI Run `52576948443` (0 sorry/axioms/warnings) |
| **UMT-2** (Theory A Decidability) | [`formalization/umt2-lean4-full`](https://github.com/20171806011/EM-FloatFormer/tree/formalization/umt2-lean4-full) | `formalization/umt2_lean4/manuscript/` | Green CI Run `53151825490` (94/94 kernel-audited thms, 0 sorry/axioms/warnings) |
| **Full Manuscripts + Negative Results + Astra 6.3 Blitz** | [`research/theory-manuscripts-and-negative-results-20261231`](https://github.com/20171806011/EM-FloatFormer/tree/research/theory-manuscripts-and-negative-results-20261231/manuscripts) | 605+ files (~11.8 MB) incl. red-team audits & failure logs | Published & PII-audited (`343a97bfbc`) |

---

> **Historical Archive:** The earlier root index covering Epochs I–IX empirical directories (`p1b..p12`, `papers/`, `research/`) is preserved verbatim at [`docs/LEGACY_MAIN_README.md`](./docs/LEGACY_MAIN_README.md).
