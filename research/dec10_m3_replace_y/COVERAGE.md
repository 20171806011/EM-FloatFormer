# Verification coverage

Checked with Lean 4.36.0 at trust 0 and independent leanchecker replay. Thirteen theorem axiom lines, standard allowed axioms only.

- `readSlope, readRange`: physical normalized read means, with Y as the continuous free coordinate and no tangent approximation.
- `sameMeanConflict, differentW, sameWDifferentP, farTarget, farSpread`: equal-likelihood squared loss algebra, minimum z target gap across both ways (p,w) can differ, and far target/ℓ diameter.
- `stripeStartsSpread, integerSlots, stripeLength`: signed stripes allowed, number of starts in a bounded window, total stripe-length algebra.
- `translatedDisjointBudget`: measure of arbitrary measurable sets preserved by translation, summed over a finite family with pairwise disjoint translated images contained in a common read window. This is an actual Lebesgue-measure statement, not only a finite count.
- `middleCount, jointBoxCount`: assemble continuous occupation with chart and density scaling.
- Gaussian likelihood-window evaluation (building on the earlier pinned file), the two-query common Markov set, source shear/Fubini, scaling limits, and baseline achievability are written mathematics. No end-to-end Lean claim.
- `verify.py` audits exact rationals and a rational inverse surrogate. Target-window subsets exercise the geometry consequence of the risk assumption; they are not an algorithm or experiment on Gaussian data.
