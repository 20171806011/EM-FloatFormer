# Lean replay, coverage, and numerical boundaries

Use Lean 4.36.0 and the locked mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Build four new modules with warnings as errors and independently recheck them with `leanchecker -v`. An additional replay uses the exact inherited source [AffineChart.lean](https://github.com/20171806011/EM-FloatFormer/blob/3a8dd080139258f87b6bb9772a89e5f27ba7f7ee/research/m2_fiber_score/AffineChart.lean). There are **17 new explicitly audited declarations**, no declaration holes, and only standard axioms in the [actual kernel output](LEAN_CHECK.txt).

|File|Lean scope|Written scope|
|--|--|--|
|[Permutation.lean](Permutation.lean), 5|Actual Lebesgue mass transport on a reversed query cell; uniform scalar approximation to reflection; two exact cache/residual identities, and original-risk slack|Gluing the chart and knots into an entire schedule, quantizer counts, Taylor bounds and expectation over the original physical source/noise.|
|[ScoreObstruction.lean](ScoreObstruction.lean), 5|Hilbert covariance with an independent-noise component, projection-covariance identity as a hypothesis for the Hilbert truncation step, truncation energy accounting, inversion of the cell tube Cauchy inequality, cell-count sum of squares and exponent|Conditional Gaussian posterior derivative identity, uniform moment/tail bounds, physical tube measure (also an earlier formal input), and assemblage with the actual admissible code.|
|[GaussianScaling.lean](GaussianScaling.lean), 3|Actual real Lebesgue integral of the scaled square of any measurable profile; squared scales for the first and second Gaussian derivative profiles|Differentiating the Gaussian scale formula and using the finite integrals of the base Gaussian profiles.|
|[Stability.lean](Stability.lean), 4|Exact physical center shift, Bochner integral norm bound for an unnormalized source measure, squared mass sum, stability and normalized cache exponents|Translation continuity estimate on differentiated product kernels, inherited affine Fourier estimate and complete smoothed-bias converse.|

No claim is made that the entire continuous result is one Lean declaration. [check.py](check.py) provides exact finite tests of inversion and signed covariance, and a separate toy continuous Gaussian tube calculation. The numerical Gaussian experiment uses a simplified one-dimensional latent Gaussian, not the project's source law, so it cannot establish a cache theorem. The real counterexample is analytic in [WRONG_SIGN.md](WRONG_SIGN.md).

From a checkout:

~~~sh
cd research/m2_dec08
lake exe cache get
cd ../m2_permuted_score
sh replay.sh | cmp - LEAN_CHECK.txt
python3 -B check.py | cmp - CHECK.txt
~~~

Set `M2_MATHLIB_DIR` to a separate matching mathlib checkout with the dependency cache if needed. `M2_AFFINE_CHART` may point to an exported copy of the exact pinned ancestor; source bytes are hash-checked. Both commands run without a remote model or experiments.
