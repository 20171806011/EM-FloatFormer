# Two calibration tones: when wider spacing helps and when it wraps

**Answer.** Wider anchors reduce extrapolation error as long as their separation stays below the wrap margin set by the slope prior and the two measurement errors. Once that margin is crossed, a precisely fitted pair of anchors can leave the middle frequency almost undetermined. This is a worst-case calibration theorem, not a DICHASUS result or a guarantee that receiver hardware satisfies the error bound.

## Model and sharp error in the single-lift regime

The phase to calibrate at native frequency index k is `a+k*b (mod 2π)`, with arbitrary offset a and known `|b|≤B`. At indices 0 and `d>0`, two independent measurements of that same ramp give `y0,y1`, each with unknown circular error at most η; errors are adversarial, not assumed randomly independent. Assume `0≤η<π/2`. A known prior slope center can be subtracted first, in which case B is the residual half-width. Absolute target phase means the phase of this calibration ramp, not channel phase of an unseen signal. No target sample is consumed. Loss is the shortest angular distance, and the result is for worst-case point prediction (no expected-loss interpretation).

The exact condition for **every feasible readout difference** to have one lift of its measured relative phase consistent with the prior and errors is

    d B + 2η < π.

Indeed, the lifted difference lies in `[-dB-2η,dB+2η]`. When the half-width is at least π, the antipodal observed difference permits at least two lifts. Ambiguity in these lifts is not a claim that every possible readout, or even every possible target, is ambiguous.

In the single-lift regime, the smallest worst-case error achievable at index k is

    R(k) = min(π, η + min(B, 2η/d) × dist(k,[0,d])).

The slope itself has sharp worst-case error `min(B,2η/d)`. Every interpolation point between the two anchors has radius η: two anchors do not remove a common phase offset error. Extrapolation outside the interval pays a distance times the effective slope uncertainty. The unwrapped formula accounts for using the slope prior rather than extrapolating the noisy two-point line blindly; the π cap comes from the circular metric.

**Proof.** Rotate so that `y0=0`, and lift `q=y1-y0` within the allowed difference interval. A candidate true phase pair (x,y) obeys `|x|≤η`, `|y-q|≤η`, and `|y-x|≤dB`. This is a convex polygon (possibly degenerate). The target lift is the projection of the polygon onto `x+(k/d)*(y-x)`, a closed interval. The half difference of any two admissible parameter pairs within that polygon has offset c and slope b' satisfying `|c|≤η`, `|c+d*b'|≤η`, and `|b'|≤B`; in particular `|b'|≤2η/d`. Thus inside the anchor interval the half difference in target phase is a convex combination of endpoint differences, no larger than η. Outside, it is the half difference at the closer anchor plus an extrapolated slope term, no larger than the displayed bound without its cap. The conditional interval is scored by its midpoint modulo 2π (any point suffices if the projected set is the whole circle). For sharpness, take `y0=y1=0`. The same centralized polygon contains positive and negative witnesses: inside, choose the constant offset ±η; on the right choose slope `s=min(B,2η/d)` and offset `η-d*s`, or simultaneously negate both; on the left reflect the anchor roles. The projected feasible interval actually fills between these witnesses, so its exact circular radius is its half-width capped at π even if the two extreme phases coincide after wrapping. Likewise slope values ±s are attainable at equal reads. This proves matching lower and upper bounds, not just a perturbation estimate.

## Design implication and a sharp counterexample

On an integer grid from L to U, for fixed safe spacing d place the pair as close to centered as possible. Then the greatest extrapolation distance is `ceil((U-L-d)/2)` and the whole-grid worst error is obtained by substituting this distance into R. Both that distance and `min(B,2η/d)` are nonincreasing in d, so the largest **safe** spacing is always weakly best among safe layouts (ties are possible from rounding, clipping, or zero error). This does not establish that an arbitrary aliased layout is inferior for sparse target sets.

- **Wider helps:** on grid {0,1,2}, with `η=π/16` and `B=π/8`, adjacent anchors have grid radius 3π/16; edge anchors are safe and have grid radius π/16.
- **Wider hurts:** same grid and η, but `B=7π/16`. Edge spacing 2 hits the wrap boundary, while adjacent spacing 1 is still safe with radius 3π/16. For edge reads `(0,π)`, the two ramps with offset and slope `(η,B)` and `(-η,-B)` fit both anchor bounds but have opposite middle phases ±π/2, so no estimator can always do better than π/2 there. More generally when d is even and `dB+2η≥π`, use offset ±η and slope ±(π−2η)/d to get the same π/2 lower bound at the midpoint. Thus an arbitrarily small enlargement across a worst-case wrap threshold can have a large effect.

## What to do when multiple lifts fit

Conditional inference still has an exact construction. Enumerate branches `t=q+2π*m` satisfying `|t|≤dB+2η`. On each branch take the endpoint box and strip in the proof, replacing q by t; project its vertices to target phase. Reduce the resulting interval(s) modulo 2π, merge their arcs, and find the largest uncovered circular gap G. The exact conditional minimax radius is `π-G/2`, with minimizer opposite the midpoint of that gap (when no gap exists the feasible set is the whole circle). This follows because the complement of any covering arc is an empty gap, and deleting the largest empty gap gives the shortest covering arc. A particular target can remain numerically stable even when the ramp slope is alias-ambiguous: at integer k/d the separate nominal branch terms differ by full revolutions. The corresponding always-valid simple bound is `min(π, η*(|1-k/d|+|k/d|))` by interpolating the two measured phases on any lift and reducing the result. This is a target-sublattice exception, not blanket permission to skip the wrap check. In the boundary example the exact radius *for the same readout* is π/2 at k=1 but only 3π/16 at k=4.

Practical rule: choose spacing with a measured margin against `dB+2η=π`; for a held-readout guard, compute the conditional union and abstain or request a third calibration point when its radius exceeds the tolerance. B and η must be justified independently; this result does not learn them, handle nonlinear phase, or imply that arbitrarily separated frequencies line up across hardware.

## Reproduce and Lean coverage

    python -B bridge_check.py | cmp - exact-check.txt
    lean --version
    lean Bridge.lean | cmp - lean-axioms.txt

`bridge_check.py` works in exact rational multiples of π, checks 1,914 feasible readout/target cases across several safe regimes and computes the branch-aware boundary examples. It does not discretize the analytical proof. Six Lean 4.19 declarations actually passed: the scaled-integer unique-lift criterion, endpoint slope bound, extrapolation bound, matching right witness, exact circular alias for the boundary example, and adjacent-bound arithmetic. The full real/circular minimax theorem, convex projection, and largest-gap lemma are proved in prose above, not formalized end to end. Lean reports no `sorryAx`.
