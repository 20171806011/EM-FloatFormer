# Source and inheritance audit

## Verified primary mathematical sources

1. Anne-Maria Ernvall-Hytonen, Tapani Matala-aho and Louna Seppala,
   *On Mahler's transcendence measure for e*, arXiv:1704.01374v3 (2May2018),
   https://arxiv.org/pdf/1704.01374 . Definition of omega on PDF page1,
   Theorem1.1 on PDF page2. For fixed degree m, its exponent is
   m+O_m(1/log log H), with explicit sufficiently-large-height condition.
   Our deduction applies P(X-2), whose degree and coefficient-height
   amplification are fixed, then allows any fixed eta>0. This is the
   e-specific theorem; a weaker general exponential estimate is not used.
   Hata DOI https://doi.org/10.1006/jnth.1995.1103 was inaccessible in this
   tool session. We do not claim an independent reading of that paper.
2. Henry Cohn, *A short proof of the simple continued fraction expansion
   of e*, https://arxiv.org/pdf/math/0601660 (2006). Used only for the
   written all-scale denominator-growth bridge in the rational-family
   converse. The four finite Lean certificates instead prove the needed
   bounds directly from Taylor estimates for actual Real.exp1.
3. David Conlon and Jeck Lim, *Sums of transcendental dilates*,
   https://arxiv.org/pdf/2212.10128 (v2,2023), Theorem1.1 and section1.
   Used for a scoped distortion obstruction and attribution of the
   polynomial-box example. It is not a lower bound on all caching codes.

These external theorems are not newly formalized and are not declared as
Lean axioms. Conditional finite lemmas identify their hypotheses explicitly.

## Fixed repository inheritance, not re-proved this round

All links below are relative to the same fixed parent commit
c5c94e8264a34f6fa885c315123a34efd2ef3df3.

- [Long-term plan](../../docs/LONG_TERM_RESEARCH_PLAN.md): research scope;
  no paper writing or changes to main.
- [Prior checkpoint](../algebraic_query_fields/README.md) and
  [its next task](../algebraic_query_fields/NEXT_TASK.md): fixed finite
  algebraic sets already handled; transcendental test is this round's task.
- [A2 independent audit](../a2_curvature_gaussian/README.md) and
  [actual F kernels](../a2_curvature_gaussian/Curvature.lean): source,
  sensor, target, exact-state encoder, timing and error conventions.
- [One-read continuum work](../one_read_continuum/README.md): coarse
  tangent label and its statewise error; rational finite-query result
  is not silently substituted for the present actual transcendental query.
- [Cache/observation/computation](../cache_observation_computation/README.md):
  inherited endpoint7/8 Fourier lower bound and its formalization boundary.
  The written endpoint converse covers any larger query set containing0,1;
  this round does not upgrade its Fourier/operational portion to Lean.
- [Redesigned addresses](../redesigned_addresses/README.md): quadratic
  address construction and sample-dependent storage accounting.

The exact source remains s,v in[0,ln2], z in[0,1], density exp(s+v),
F(s)=s+exp(s). Cache is before the question and fresh Gaussian; one action
is chosen from the complete message and query, not from the hidden source.
The risk is maximum of the separate per-query MSEs, not expectation of a
simultaneous maximum. The new upper bound is statewise on the noise guard.
