# Kernel coverage and reproduction

Frozen inputs: [M2 model and pair-counterexample baseline](https://github.com/20171806011/EM-FloatFormer/blob/ba0af1978c8d9ef801394e42c9e769cb45c13f29/research/m2_bayes_pairs/README.md); Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, exactly the [frozen manifest](https://github.com/20171806011/EM-FloatFormer/blob/ba0af1978c8d9ef801394e42c9e769cb45c13f29/research/m2_dec08/lake-manifest.json). The following 29 explicit declarations were compiled with warnings as errors and each module rechecked with the external Lean kernel checker; see [complete log](LEAN_CHECK.txt). Nothing relies on a custom axiom, declaration hole, native evaluation, or placeholder.

|File|What the kernel actually verifies|What remains written|
|--|--|--|
|[Geometry.lean](Geometry.lean), 6|Second-sensor change in the rectangle, removal of the vertical target coordinate, rectangle area versus mass accounting, positive-mass rearrangement, width-exponent bridge|Gaussian change of center and prior truncation; use of the existing curvature sublevel theorem; covering the physical source by the rectangles; message-specific query coupling.|
|[Frequency.lean](Frequency.lean), 8|Frequency phase/shear of the actual coordinates for either sign, nonstationary Jacobian lower bound, two derivatives of the actual exponential phase, true singular half-order integral and its uniform Schur row bound, exact scale balance|Change of variables with Plancherel, van der Corput integration by parts, the Schur operator norm bound, full transfer to the actual Gaussian joint density and its score.|
|[Tube.lean](Tube.lean), 4|Measurability, exact sections and real product-Lebesgue volume of the random-center tube, integrated score estimate on any finite measure from the score-density identity by Hölder|Summing over states/bins/seeds; replacement by the physical oracle density; Gaussian tail/truncation and tube choice.|
|[Closure.lean](Closure.lean), 2|Coupled score/radius bootstrap (without assuming the radius is already small), and final curvature/count inequality with the entire $x^{156}j^{30}$ factor and constants|Insertion of the analytic bounds, roots and the logarithmic variable.|
|[Energy.lean](Energy.lean), 9|On any real Hilbert space, orthogonal-noise and projection transfer of the covariance, the original-risk energy inequality, quadrature of independent residuals expressed by orthogonality, the bias contraction, scalar quadratic/fifth-power bootstraps, exponent consequences|Instantiation in joint $L^2$ by conditional expectations and independent noise; the earlier curvature sublevel lower bound on averaged bias; all gluing, limits, and the low-slope taper argument.|

The continuum theorem is not yet a single end-to-end Lean theorem. Exponent checks are consequences of analysis, not numerical experiments establishing a lower bound. [Standard-library Python checks](check.py) verify the signed risk/score identity on a small nonlinear finite model, the exact rational powers in both converse bounds, and the geometry width comparison. The toy does not purport to have continuous Gaussian noise.

Reproduce from a checkout on the new branch using the pinned mathlib project:

~~~sh
cd research/m2_dec08
lake exe cache get
cd ../m2_curved_score
sh replay.sh | cmp - LEAN_CHECK.txt
python3 -B check.py | cmp - CHECK.txt
~~~

Or set `M2_MATHLIB_DIR=/absolute/path/to/mathlib4` with that revision and a warmed cache. No third-party neural API or measurement data is used.
