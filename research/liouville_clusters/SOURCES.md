# Source audit

No new external transcendence-measure premise is used. The crucial estimate
is the elementary dominance of the first nonzero bounded integer digit in
a sufficiently small real base. It is proved here for all finite lengths.

The actual infinite series and its tails use the pinned Mathlib source:

https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/NumberTheory/Transcendental/Liouville/LiouvilleNumber.lean

The file defines its sum from index0. `FixedLiouville.actual_series` checks
that subtracting1/10 gives precisely this task's sum from index1. Its
`remainder_summable`, `remainder_pos`, `remainder_lt'`, and
`partialSum_eq_rat` are used through actual Lean imports, not textual axioms.
Our tail lower bound, scaled bounds, exact rational shift and alphabet
identity are checked for all relevant indices. The external Mahler theorem
from the e-2 stage is neither assumed nor imported as an axiom here.

Repository inheritance is fixed at71fca9910c2b3f2a334958a638591d076bc7ae4e:

- [Long-term plan](../../docs/LONG_TERM_RESEARCH_PLAN.md).
- [Requested next task](../transcendental_query/NEXT_TASK.md).
- [Finite-cover kernels](../transcendental_query/TranslationCover.lean):
  copied into the isolated build and actually recompiled. No prior source
  is edited. The construction, rounding and cover interface are inherited;
  the new part is the Liouville small-base arithmetic and its changing length.
- [Previous proof](../transcendental_query/TRANSLATED_PATTERN_PROOF.md):
  original scales, coarse tangent labels, z-block colours and risk assembly.
- [A2 audit](../a2_curvature_gaussian/README.md): source, sensor, target,
  exact-state encoder, observation timing and per-query risk.
- [Endpoint converse](../cache_observation_computation/README.md): the
  unrestricted7/8 lower bound remains a written Fourier/operational theorem
  with its previously recorded partial formalization. It is not re-proved.

This stage did not rerun RF recordings, train neural networks or modify
Antigravity weights. It proves a new result in the inherited mathematical
one-read model. Ideal shared real arithmetic does not give free recovery
of sample information; all sample-dependent labels remain counted.
