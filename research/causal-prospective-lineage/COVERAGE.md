# Verification map

## Replay

Use Python 3.12 standard library, Lean 4.36.0 at `611c117` and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Set `M2_TOOLS` to a prepared directory containing `lean-4.36.0-linux` and `mathlib4` or provide the binaries and absolute dependency paths in `PATH` and `LEAN_PATH`. There are no downloads.

```sh
bash verify.sh --cpu      # SHA-256 manifest and exact Python record
bash verify.sh            # plus trust-zero compilation and module kernel replays
bash verify.sh --fresh    # plus independent fresh replay of the import closure
```

The default path checks warnings as errors, every named theorem's axiom report against the standard whitelist (`propext`, `Classical.choice`, `Quot.sound`), and the byte identity of [LEAN.txt](LEAN.txt) and [EXACT.json](EXACT.json). Fresh replay is an additional run of `leanchecker --fresh -v Replay` outside the byte-stable log.

## Lean: 30 named theorems

* [LiveGate.lean](LiveGate.lean), 8: physical inequalities, universal conjunction, all-true branch capacity for arbitrary binary route functions, adaptive lower bound, fixed latch and adjacent-prefix necessities, and ordered binary-search correctness. In the physical inequality the positive argument denoted by `p` is the **first accepted capture index**, one greater than the last stale index in the written proof. Binary search pads a non-power-of-two range; unreachable padded lane requests are irrelevant. Fixed latches are necessary given identical latch transcripts; fixed links are necessary given the ability to distinguish any two lanes. Why those two premises follow from a complete fixed-list gate is spelled out in [PROOF.md](PROOF.md).
* [TimeSwitch.lean](TimeSwitch.lean), 10: accepted cutoff intervals and their diagonal sum; annihilation of row, column and lag functionals; adjacent and chained six-cell transfers; the unique three-by-three silent direction (tables extended by zero outside the grid), and its one-sided $1/3$ upper bound under explicit mass conditions. Reverse the two tables for the other side.
* [Moment.lean](Moment.lean), 7: telescoping selector, linear combinations, existence of a null direction by finite dimension, rank-one factorization and the population lower-bound core `aggregate_lower`. This theorem takes an indexed family of perturbations killing the base tests and acting as coordinate directions on the selected scores. The file also gives positive scaling and cancellation around a fixed flat baseline. The reference lane is `none`.
* [Lift.lean](Lift.lean), 5: local congruence, lifting the six-cell functional onto a finite inventory, telescoped perturbation law, free-projection annihilation and endpoint-only response under the specified local embedding conditions.

The assembly of a representative family of kept tasks, the choice of physical lane embedding, counting all boundary/side classes, induction along a deterministic calibration transcript, normalization into a probability law, reduction of finite random tapes and the explicit coupled population examples are written arguments. This is **not** a claim of one end-to-end Lean theorem for all statements or for the Python program.

## CPU: independent finite checks

[oracle.py](oracle.py) uses exact integer counts and rational row reduction, with no sampling, tolerance or learned estimator.

* Directly builds the row, column and lag indicator matrices and appends the requested gate indicators, rather than assuming the switch basis. Every one of **74,954** demand families on the 16 grids $2\le r,s\le5$ has the predicted excess rank. There are also 1,600 physical gate checks and 924 pointwise diagonal sums.
* On the $3\times3$ grid, all **48,619** count tables with denominators 1–9 are grouped by matching histogram triples. The maximum task discrepancy at each denominator $n$ is $\lfloor n/3\rfloor/n$. The coupled examples with 2–5 lanes match both the entire inventory and all $3^m$ route-conditioned one-feature-per-lane projections, but have rates $1/3$ versus zero.
* For two lanes, direct linear spans over **all 162 and 288 physical worlds** on the $3\times3$ and $3\times4$ grids give 1 versus 2 and 2 versus 4 extra contrast versus one-lane statistics, respectively, in the finite cut-indicator menus. For three and four lanes the small-menu check works on a restricted set of legal variations, not on the entire law space. The continuous unrestricted-factor lower bound is mathematical, not inferred from enumerating a finite menu.
* For one to four lanes, exhaustive reachable-state decision-tree optimization visits 8, 232, 4,288 and 65,024 distinct subproblems. Every fixed test submenu is checked independently via pairs of opposite-label profiles. The adaptive and fixed optima are respectively $(2,3,4,4)$ and $(2,5,8,11)$.

These are exact synthetic checks, not confidence estimates or a calibration of any public device.
