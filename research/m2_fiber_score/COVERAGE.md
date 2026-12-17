# Lean checks and reproduction

Lean 4.36.0, pinned mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and the exact `PieceBudget.lean` from [the immediate predecessor](https://github.com/20171806011/EM-FloatFormer/blob/26214a12ce22bf916b7e379dc40245e8c6293f33/research/m2_piecewise_score/PieceBudget.lean) are used. The external kernel checker replays all four new modules (21 declarations) and the one compiled inherited module. [The actual log](LEAN_CHECK.txt) records warnings-as-errors builds and standard axioms only. There are no unfinished declarations.

|File|Lean covers|Written proof still covers|
|--|--|--|
|[AffineChart.lean](AffineChart.lean), 8|Pushforward of actual signed affine real Lebesgue measure, restricted measurable branch density, selected physical action length, disjoint union budget, same-time knot proximity plus real Lebesgue boundary band bound|Assembling a jointly measurable partition by cache message/frozen seeds and mapping chosen action values back to the actual physical queries.|
|[FiberMix.lean](FiberMix.lean), 8|Both marginals of the actual finite branch density including zero sum, nonnegativity, actual off-diagonal mass vs. deleted mass, a measurable tie rule favoring the smallest index, existence and disjointness of its winner sets|Integrating this finite density over physical actions into conditional pair laws and using both marginal risks after the seed/source averages.|
|[KeptBudget.lean](KeptBudget.lean), 3|Actual Lebesgue variation with arbitrary measurable winning sets, integrated reciprocal slope over the retained finite measure, correction for lost query mass. (The scalar supporting-line lemma is imported from the predecessor.)|Applying these to the source-dependent gain under the original Gaussian budget.|
|[TargetFibers.lean](TargetFibers.lean), 2|Lower growth of the actual exponential target on the physical horizontal domain and two simultaneous target bands forcing a narrow horizontal support|The continuous source-fiber volume calculation, integration of the Gaussian likelihood, and exponentially small tail.|
 
The per-file count above sums to **21** new declarations. The headline result is not one end-to-end Lean theorem: the inherited Fourier/Schur estimate and full asymptotic cache lower bound remain written. [check.py](check.py) verifies exact rational signed-branch marginals and discarding on 4,096 three-piece schedules, 64 short returns, two explicit reset patterns and the exponent calculation.

From the repository with the pinned toolchain available:

~~~sh
cd research/m2_dec08
lake exe cache get
cd ../m2_fiber_score
sh replay.sh | cmp - LEAN_CHECK.txt
python3 -B check.py | cmp - CHECK.txt
~~~

Set `M2_MATHLIB_DIR` to a separate checkout of the pinned Mathlib with its dependency cache if desired. The optional `M2_PIECE_BUDGET` path is for auditing a standalone export; it must refer to the exact pinned predecessor source. Defaults use the repository ancestors.
