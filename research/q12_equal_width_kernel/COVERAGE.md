# Verification scope

Lean 4.36.0 against mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The three modules are replayed in the kernel and the included log prints 36 exact axiom reports. Only standard propext, Classical.choice and Quot.sound occur where needed. No admitted result or native decision procedure is used.

| Module | Statements actually verified |
| --- | --- |
| [Clique.lean](Clique.lean), 10 | Finite sums over actual unordered pairs, insertion into an independently selected edit set, cancellation between lawful swaps, four-distinct rectangle identity with the cardinality hypothesis, and representation of this identity by an affine cut. |
| [Classify.lean](Classify.lean), 12 | Exact clique sum of an affine cut, both iff kernel descriptions, modulo-four coefficient periodicity, and star / star-plus-pair control sufficiency within the two cut classes. |
| [Budget.lean](Budget.lean), 14 | Actual affine-cut tables, additivity and normalized-label uniqueness, the exact four-residue bit table, lower bound on the number of binary linear observations on a zero path, matching extra controls for widths 3, 4, 5 and 6, a projected gate invisible on every triple, and its changed two-window residual. |

**Written rather than end-to-end formalized:** translation from real RF controls and typed outputs into the Boolean table; exact dimension and design count by choosing anchor parameters and applying the checked linear rank/cut lemmas; extension of the all-zero transcript to a possibly adaptive exact decision tree; sparsity corollary and its interpretation as a separate promise; assumed counterpart isolation on physical hardware. The kernel result is general in the finite label set and the whole legal width range. None of the mathematics establishes that any actual trained host satisfies the degree promise.

The Python check uses exact bit operations (45 width/size ranks, every response table at small sizes, and rank loss under dropping any control of the offered completion). It independently verifies all 256 synthetic coherent packets across four phase references, including original, singleton, triple and gate-cancelling pair cells, and confirms one higher-order failure invisible on the tested widths. The four-phase computations only use exactly represented Gaussian integers and signed inner products. No data acquisition or host scoring is claimed.
