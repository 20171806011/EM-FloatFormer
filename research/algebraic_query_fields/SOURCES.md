# Inputs and mathematical provenance

## Fixed project input (inherited, not re-proved here)

Baseline commit: 2851c353784853215a826609f4ba44516aa5a640.
Read `docs/LONG_TERM_RESEARCH_PLAN.md` and
`research/redesigned_addresses/NEXT_FIELD.md` from this checkout. The new
code changes only the new directory. No new paper, real-waveform claim,
Antigravity experiment, training run, or empirical universal lower bound
is produced in this continuation.

- `../redesigned_addresses/PROOF.md`: source/timing/risk, coarse tangent
  construction and earlier quadratic checkpoint. That four-query result
  is inherited, not the subject of this round's numerical re-test.
- `../a2_curvature_gaussian/CURVATURE_PROOF.md` and `Curvature.lean`:
  exponential tangent remainder. Only this inherited Lean file is rebuilt.
- `../cache_observation_computation/JOINT_NOISE_CURVATURE.md`: unrestricted
  endpoint lower bound for the same density, action interval and one fresh
  reading; its proof uses only queries0,1 and allows arbitrary measurable
  cells/readers/seeds. The Fourier/operational parts remain written, not
  made fully formal by importing their final inequalities.
- `../redesigned_addresses/VERIFICATION.md`: previous verification boundaries,
  respected here. Earlier old-cache retention converses do not constrain
  the new addresses.

## Primary mathematical sources checked

The full-lattice, integer-norm and principal-ideal-index facts are standard
number-field facts. The coding, noise-guard and query-transfer arguments
in this directory are new deductions within the inherited model, not claims
copied from a source.

J. S. Milne, *Algebraic Number Theory*, version3.08 (2020), chapters2,4--5:
https://www.jmilne.org/math/CourseNotes/ANT.pdf . Consulted for the ring of
integers, ideal norm and Minkowski lattice, including complex conjugate
pairs. Only these standard prerequisites are attributed to that text.

The formal prerequisites are pinned to Mathlib commit
f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

- [CanonicalEmbedding/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/NumberTheory/NumberField/CanonicalEmbedding/Basic.lean):
  `mixedEmbedding.mixedSpace`, `latticeBasis`, `span_latticeBasis`,
  actual image of the ring of integers, and discrete lattice.
- [InfinitePlace/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/NumberTheory/NumberField/InfinitePlace/Basic.lean):
  `mult`, `prod_eq_abs_norm`, real-place multiplicity1, complex multiplicity2.
- [Ideal/Norm/AbsNorm.lean](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/RingTheory/Ideal/Norm/AbsNorm.lean):
  `absNorm_span_singleton`, `absNorm_ne_zero_iff`, actual quotient cardinal.
- [NumberField/Norm.lean](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/NumberTheory/NumberField/Norm.lean):
  `Algebra.coe_norm_int` connects the algebraic-integer and rational norms.
- [Bochner/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean):
  integral monotonicity/linearity used by the probability-space transfer.

AField.lean applies these actual structures; it does not define a fake
number field by assuming the desired separation or index. Its extra coding
assembly is still explicitly written rather than fully formalized.
