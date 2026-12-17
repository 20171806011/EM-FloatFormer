# Provenance and what is not claimed new

All mathematical sources needed for this checkpoint are pinned repository
files and the locally pinned Mathlib source. No new external number-theory
claim or unstable library API was inferred from memory.

- Baseline: acf03eacdabb4c5337b425031281f5820259e715,
  `research/liouville_clusters/NEXT_TASK.md` and `UNIFORMITY.md`.
  Fixed finite Liouville query coefficient7/8 and the strong uniform-guard
  obstruction are inherited and not re-proved.
- Original experiment, actual F, source domain and curvature remainder:
  `research/a2_curvature_gaussian/CURVATURE_PROOF.md`, `GAUSSIAN_STAGE.md`,
  `Curvature.lean`. The exact equal-action coefficient1 is ALREADY in
  CURVATURE_PROOF section4; adding independent Gaussian noise preserves
  its converse. Our new result concerns UNEQUAL but noise-scale-close
  endpoint actions and their source-mass budget.
- Unrestricted endpoint7/8 lower bound:
  `research/cache_observation_computation/JOINT_NOISE_CURVATURE.md`.
  Its Fourier and operational formalization boundaries are unchanged.
- Earlier positive-volume map and pointwise Gaussian bound:
  `research/four_query_rigidity/PAIRED_STATE_PROOF.md` and `AliasPair.lean`.
  Here the maps/caches are different, and GaussianPair.lean formally
  integrates the actual densities over both the common interval andR.
- Gaussian nuisance reflection and integral:
  `research/transcendental_query/RationalFiber.lean`, reused with attribution
  in SharedAction.lean. The reflection is not a novel mathematical claim.
- Earlier affine/bounded-piece readers:
  `research/one_read_continuum/AFFINE_OBSTRUCTION.md`, `BOUNDED_PIECES.md`.
  These do not imply the new arbitrary-reader small-action-spread bound.
- Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7:
  `Probability/Distributions/Gaussian/Real.lean`,
  `MeasureTheory/Integral/Bochner/Basic.lean`, `.../Set.lean`,
  `MeasureTheory/Integral/IntervalIntegral/Basic.lean`.
  The new formal proof uses actual gaussianPDFReal, its normalization,
  Lebesgue interval measure, integration monotonicity and map integrals.

The original A1 graph/matrix and A2 results, past Antigravity source audit,
recording/active-window evidence and previous branches are inherited,
not rerun or upgraded by this mathematical checkpoint. No host-model,
GPU training or real-waveform experiment was run here.


Dense/sparse follow-up: the parent supplied the candidate on2026-11-29
while the first checkpoint was completing publication. Independent audit
replaces the unnecessary hDQ remainder by the actual same-anchor bound,
fixes rho<=r/64 and all Gaussian constants, treats normalized actual cell
measures, and distinguishes the sparse conditional-cell decoder from an
all-source rate construction. `action_approx` and `quadratic_gap` in
ZGridCells.lean reuse the already-checked AliasPair proofs with explicit
attribution. Finite-set surviving-edge counts, continuous fine-box error,
balanced coupling mass and sparse sensor/readout bounds are the new kernels.
