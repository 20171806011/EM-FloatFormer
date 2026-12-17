# Fixed primary sources and reuse

Repository baseline: `fa76ca6b2f8dceac4d497c18bcf35fd5ef7f9e22`.
No earlier branch or research file is edited.

- `research/sensor_bin_certificates/NEXT_TASK.md`: explicitly unverified
  quadratic/fixed-degree candidate. This checkpoint proves the quadratic
  milestone; it does not treat that previous conjecture as an assumption.
- `research/one_read_continuum/AFFINE_OBSTRUCTION.md`, `Affine.lean`: prior affine
  coefficient-one result, timing and randomized-seed qualifications.
  The new class is strictly larger; arbitrary quadratic coefficients
  are treated through actual Gaussian smoothing and secants.
- `research/a2_curvature_gaussian/Curvature.lean`: actual exponential
  demand expansion, imported unchanged. Its 14 printed declarations are
  inherited verification, not newly claimed results.
- `research/a2_curvature_gaussian/Gaussian.lean`: earlier actual Gaussian
  second-moment argument, reused in the new moment module. The third and
  fourth moments and quadratic risk are now checked separately.
- `research/one_read_continuum/RATIONAL_GRID.md`: inherited fixed rational
  query construction with 7/8 coefficient; together with endpoints it
  provides a strict restricted-reader comparison. It is not rerun or
  re-proved as a new construction here.
- `research/sensor_bin_certificates/POSTERIOR_AND_LIMITS.md`: already
  checked state/mechanism/readout decompositions and their written
  posterior assembly. The quadratic result isolates a concrete readout
  limitation in the original known-mechanism experiment.
- `docs/LONG_TERM_RESEARCH_PLAN.md`: staged, reproducible research and the
  rule to redirect rather than recycle inconclusive examples.

Mathlib pinned at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:
`Probability/Distributions/Gaussian/Real.lean` supplies the actual Gaussian
law, MGF and moment finiteness. `Probability/Moments/MGFAnalytic.lean`
identifies actual moments with MGF derivatives. `Measure/Prod.lean` and
Lebesgue measure lemmas supply actual product volume. No external theorem
about polynomial-reader optimality is assumed.

The Antigravity source audit and multiplication/filter assumptions were
already archived in `research/cache_observation_computation/SOURCE_AUDIT.md`.
This theorem neither tests a neural host nor equates polynomial degree
with SiLU width or general circuit complexity. No missing recording or
historical raw result is supplied by conjecture.

For the degree follow-up, the same pinned Mathlib supplies
`MeasureTheory/Integral/IntegralEqImproper.lean` (integrable-product
integration by parts), `Algebra/Polynomial/Roots.lean`, polynomial degree
and derivative lemmas, and `Analysis/Calculus/MeanValue.lean`. The Gaussian
Stein identity is proved from these and the actual Gaussian density, not
imported as an unverified external optimality assertion.
