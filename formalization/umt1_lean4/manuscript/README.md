# Companion Research Manuscript & Negative-Results Archive — UMT-1 Unified Master Theorem

This directory co-locates the full prose research monograph, acceptance matrix, intermediate audit passes, explicit counterexamples, and honest failure/boundary records directly alongside the machine-checked Lean 4.36.0 formalization on branch `formalization/umt1-lean4-full`.

- **Lean 4 Entrypoint:** [`../UMT1.lean`](../UMT1.lean)
- **Primary Research Monograph:** [`UNIFIED_MASTER_THEOREM_MONOGRAPH.md`](./UNIFIED_MASTER_THEOREM_MONOGRAPH.md)
- **Verified Cloud Lean 4.36.0 CI Run:** `https://github.com/20171806011/EM-FloatFormer/actions/runs/52704236440` (0 `sorry`, 0 custom axioms, 0 warnings)
- **Full Cross-Pillar Archive (All 5 Pillars + AGY-1/2 Red-Team & Unified Prep):** branch [`research/theory-manuscripts-and-negative-results-20261231`](https://github.com/20171806011/EM-FloatFormer/tree/research/theory-manuscripts-and-negative-results-20261231/manuscripts)

We intentionally publish both proved theorems and all documented failures, non-tightness witnesses, counterexamples, and referee/audit passes so external readers can compare the informal research trajectory side-by-side with the formal Lean 4 code.
