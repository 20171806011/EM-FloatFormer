# Frozen scope: a paid k-letter burst

Use the existing near-uniform eight-letter process, n=3k, k=5m+4,
and all 4k pre-arrival reports. Charge the TOTAL number of persistent
bit toggles in the first k updates; the later 3k updates are legal
but uncharged. A tick can change arbitrary bits once, and the same
public-clock online controller must make every forecast. Compare a
hard pathwise total with its expected counterpart and the earlier
one-flip-per-tick restriction. Losses and thresholds match the
near-uniform comparison. No stationary or independent arrivals.

Prove, or preserve a failure for, this candidate inequality:
if either MAE ≤1/20480 or excess Brier ≤1/655360, then
    32 E[paid changes] + 25 max(0,b−3k) > 34k.
Try the two factors 3,4 for the old-cut distance and their tenth
powers for the error mask, followed by a finite weighted-power mean
and Cauchy. Lower bounds after any fixed older history. At b=3k
expect a matching *zero-error* hard cost of 3k, not an optimal
positive-error constant.

For achievability begin at the zero initial state. Sort three-bit
symbols by current row, recover that row solely from the code already
written, and ensure a pathwise cutoff needs no extra counter. Aim
at exact forecasts with ≤17k/12 expected writes, or sufficiently
large k with hard floor(3k/2) writes and the positive tolerances.
The first-pass constants were explored algebraically, including a
small row MGF and integer ratio check, before this local freeze.
Not a blind holdout or independent time attestation. Use Lean 4 on
the new proof core plus exact independent CPU arithmetic. Keep this
separate from the frozen average-width sibling. No RF extrapolation.
