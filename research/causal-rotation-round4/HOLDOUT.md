# Locked finite clock experiment: exact result

The [preregistered prediction](https://github.com/20171806011/EM-FloatFormer/commit/54e2b53b37527dc525ca8c99aa3e7f2dfc479555)
specifies a new rational rotation and was committed before the independent
exhaustive table replay. The code never assumes a parity partition or
uses equivalence to the original rotation to prune tables.

| Case | Public clock | Autonomous machine |
|---|---:|---:|
| Changed rational rotation, postselect | 2 | 3 |
| Same rotation, no read | 7 | 7 |
| Right-angle periodic control, postselect | 1 | 1 |

All six exact predicted state counts matched. For postselect, the 2-state
public search evaluated 4,096 deterministic tables, 160 feasible; the
2-state stationary search evaluated all 16, none feasible. At 3 states
the stationary search found 64 feasible of 729. The full stationary
reachable union and the maximum per-layer size are both three for the
recorded witness. For no read there is precisely one compatible pair
of distinct leaves; the 7-label internal-trie machine encodes this
partition without a clock. Periodic direct decoding uses the 1/3 spacing
and the specified 1/8 noise radius.

The finite clock separation is a **stability holdout**, not an
independent establishment of asymptotic rates. It deliberately uses a
nearby rotation justified by a nonzero margin around every finite
compatibility threshold. Exact code computes rational trajectories
and actual receipt-fiber intersections; its witnesses and accepted
counts are in EXACT.json. Holdout.lean checks the perturbation
inequality at a threshold, the exact norm-squared arithmetic, grid
margins, and the no-read collision characterization. The rotation
formula, argument across all transitions, interpretation of the
one-state periodic direct read, and the finite-vs-continuum scope
are written. No task or time-dependent hidden state is added.

Run `bash replay.sh` with Python 3.10+, Lean 4.36.0 (611c117b) and
built Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 on LEAN_PATH.
The replay checks the reference logs, all five printed axioms reports
and successful leanchecker. It uses no data access or accelerators.
