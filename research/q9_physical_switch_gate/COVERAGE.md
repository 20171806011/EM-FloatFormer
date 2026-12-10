# Kernel and exact arithmetic receipts

Lean 4.36.0 and mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Build each module via lean with warningAsError, write oleans to a temporary directory, and replay through leanchecker. With the mathlib build dependencies on LEAN_PATH and Lean tools on PATH, run bash replay.sh. Compare the standard output to LEAN_CHECK.txt. Only propext, Classical.choice and Quot.sound occur in the printed axiom audit.

| File | Verified mathematical statements |
|---|---|
| Projection.lean (7) | Common 2D squared-loss linear differential, projection invariance, exact bounded-error clipping, strict threshold iff and equality witness, first finite counterexamples. |
| Shared.lean (11) | One common closed-offset support, weighted separation, both fixed-share endpoints and attainment, iff strict gate, cancelled axis invariance. |
| Corner.lean (12) | Sorted-fill cutoff optimality, equality of robust strict switch and four certified corners, global lower/upper for a variable mass box, feasible actual worlds attaining both extrema. |
| Witness.lean (5) | Positive shared-shift lower endpoint with opposed directions, negative independent-shift witness, missing projected label with known losing direction, identical MSE but opposite all-correct changes. |

The algebra over the declared finite feasibility set is in the kernel, with sorted-fill threshold certificates as explicit inputs. The existence of a valid fill by sorting, the mapping of physical measurement constraints to the product set/conditional-moment contract (including optical calibration, stale or absent labels), interpolation for the interval interior, and the operational collection protocol are documented as written connections. The Fraction program checks all cutoff signs and exact feasible weights it produces, and exhaustive fixtures independently cover 441 three-stratum contracts and 284,256 corner/interior worlds on finite rational weight grids; this is not a correctness claim about arbitrary unmeasured RF outputs or admitted drift. No target environment or held UWB trial is represented by the fixtures.
