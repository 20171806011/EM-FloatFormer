# Verification Taxonomy (12-Tier Epistemic Discipline)

No claim in EM-FloatFormer may hide behind an ambiguous badge such as "verified" or "CI green". Passing a Lean 4 CI run certifies **only** the exact Lean propositions proven in that run—never unformalized asymptotic steps, unformalized probabilistic constructions, or deployed neural-network behavior.

Every claim in [`CLAIMS_LEDGER.yaml`](../CLAIMS_LEDGER.yaml) and every theorem article carries exactly one primary status from the 12-tier taxonomy below:

| Tier | Tag | Exact Meaning |
| :---: | :--- | :--- |
| 1 | `KERNEL_VERIFIED_FULL` | Complete published mathematical statement checked end-to-end by the Lean 4.36.0 kernel (0 `sorry`, 0 custom axioms, 0 warnings). |
| 2 | `KERNEL_VERIFIED_REDUCTION` | Main theorem formally reduced in Lean 4 to explicitly listed, machine-checked hypothesis structures (e.g., `hS` or named analytic assumptions). |
| 3 | `KERNEL_VERIFIED_LEMMA` | Supporting algebraic, combinatorial, or information-theoretic lemma checked by Lean 4; does **not** by itself certify the parent prose theorem. |
| 4 | `EXACT_CERTIFICATE_VERIFIED` | Exact rational/algebraic witness or finite certificate independently verified by a standalone exact checker (zero heuristic optimization). |
| 5 | `RIGOROUS_INTERVAL_VERIFIED` | Numerical enclosure verified with directed-rounding or rigorous interval arithmetic guarantees. |
| 6 | `NUMERICAL_REPRODUCED` | Floating-point numerical experiment or optimization witness independently reproduced (e.g., $10^{-14}$ fixed-point residual check). |
| 7 | `MANUSCRIPT_PROOF` | Complete human/AI-authored proof in prose manuscript without full Lean kernel verification. |
| 8 | `CONJECTURE` | Precise, falsifiable mathematical statement not yet proved or refuted. |
| 9 | `OPEN_FRONTIER` | Explicitly bounded open research direction (formalized in [`open_challenges/`](../open_challenges/README.md)). |
| 10 | `REFUTED` | Disproved by an explicit, reproducible counterexample cataloged in [`museum/`](../museum/INDEX.md). |
| 11 | `EMPIRICAL_OFFLINE` | Evaluated on real captured hardware data (strictly capture-disjoint split) under an offline benchmark protocol. |
| 12 | `EMPIRICAL_PROSPECTIVE` | Evaluated under a preregistered prospective data-acquisition protocol on newly captured post-freeze hardware data. |

---

## Mandatory Dependency Graph Edge Types

In [`theorem_graph/edges.json`](../theorem_graph/edges.json), every directed edge carries one of **9 strictly typed labels**:

- **Formal Mathematical Edges (permitted inside proof DAGs):**
  1. `PROVES`
  2. `SPECIALIZES`
  3. `REDUCES_TO`
  4. `USES_LEMMA`
  5. `QUANTITATIVELY_TRANSFERS`
- **Non-Proof Contextual Edges (STRICTLY EXCLUDED from formal proof DAGs):**
  6. `NUMERICALLY_SUPPORTS`
  7. `MOTIVATES`
  8. `ANALOGOUS_TO` *(never rendered or counted as a proof dependency!)*
  9. `REFUTES`

[`theorem_graph/verify_dependencies.py`](../theorem_graph/verify_dependencies.py) enforces mechanically that the formal proof subgraph is acyclic, references no non-existent nodes, and never admits an `ANALOGOUS_TO` or `MOTIVATES` edge as a proof dependency.
