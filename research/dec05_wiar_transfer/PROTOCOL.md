# Locked pilot protocol

After archive and header inspection and before outcome scoring, fix the following.
Use common activity IDs 12–16 and all 20 trials per ID in each archive. Fit only
on volunteer D, evaluate volunteer E without adjustment. Do not treat trials as
exchangeable, and make no nominal coverage claim. Reuse the original decoder,
fixed anchor group 15, bin order, six-group windows, and per-reference magnitude
tertiles. This archive has only one stream per valid frame. Use frame-index
lags 1, 4, 16, not a clock-time guarantee. Select reference frames at indices
0, 32, 64, ... with the full 16-frame horizon present. Exclude zero old anchor
from every arm, count these exclusions, never exclude on future gain. Model
gain magnitude by persistence (1). For each lag and D trial, score the maximum
absolute error on all prespecified eligible opportunities. Compare radii 0,
D trial-max 50th, 80th and 95th empirical percentiles (higher order statistic),
and the trivial [0,infinity) limit. Measure E opportunity misses, trial-level
any miss, fraction of panels where all endpoint classes coincide, false
invariance (observed update actually changes sorted labels), and old vs
unconditionally updated correctness, both per non-anchor bin and per sorted
panel. Marginal coverage, correctness and useful certification are distinct.
This is replay over stored CSI, not an instrument intervention on a fresh
signal. Use all eligible E trials, not discovery-selected examples.
