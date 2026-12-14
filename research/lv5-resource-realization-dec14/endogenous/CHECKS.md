# Verification ledger

Five Lean 4.36.0 sources, 48 named statements and 15 command statuses.
The source compiler uses trust zero and treats warnings as errors;
ordinary kernel checking is run separately on each module, then
on the merged source, plus a merged fresh kernel check. The
named declarations' axiom ledger permits only propext, Quot.sound
and Classical.choice. The pinned binary hashes, per-source hashes
and actual receipts are in [lean-replay.txt](lean-replay.txt).
Everything here is synthetic, offline and replayable without data.

| Source | Scope |
|---|---|
| Coverage (11) | Finite concatenated route meter; a single normalized average occupancy vector is legal and bounds every late weighted miss profile after applying the uncovered-mass factor. |
| Convex (16) | A common marginal threshold gives a globally optimal integer allocation; affine-multiplier dual implies increasing discrete slopes, adjacent secant lower bound and optimality of the balanced-degree lower value. |
| Cyclic (5) | No repeated sector within a legal cyclic menu; exact ordinal/visit bijections and unique label/slot for each claimed occurrence. |
| Parity (7) | Flip an unseen coordinate; preserve every observed reply, invert exactly and swap parity. All-closed mode is even. Strict example's basic integer inequality. |
| Threshold (9) | Every successful mode occurs at an actual adaptive leaf, giving the binary depth bound; any fixed thresholds predictably partition the ordered mode axis into at most h+1 reply classes, even with arbitrary terminal decoder. |

Written bridges: sensor and seed semantics; entropy and Bayes risk;
the prior-mass weighted conditioning in the reachability proof;
coverage achievability; the hard label reuse interpretation;
threshold construction by median splitting; exact real-log dual
witness formation; counting occurrences from cyclic ordinal
bijections; the finite uniform parity laws; application of the physical law to a measured navigation
system, which would require independent model validation.
The convex Lean statements concern integer finite ledgers, not
an artificial integer rounding of logarithm costs. Their linear
applications follow under exact scaling; the real logarithm
applications are proved separately in [PROOF.md](PROOF.md).
The end-to-end theorem is not represented as fully machine-checked.

## Exact CPU tests

[endo.py](endo.py) produces [exact.json](exact.json) independently
of the Lean sources. It uses only integer counts and rational powers
of entropy factors; no decision uses a floating-point logarithm.

- 2,305 greedy convex allocations versus independent enumeration of
  every bin-size composition.
- 75 symmetric physical-menu grids and 4,474 candidate menus;
  cyclic allocations checked against exact enumerated optimum and
  discrete convexity ledger.
- 36,864 complete encoder/menu controllers in the small perfect-pilot
  case, checking the exact bound **without** terminal pilot reread.
- Noisy-pilot two-bit case constructed from all combinations of
  modes, payloads and weighted pilot outcomes; every binary encoder
  for each pilot and every pair of one-attempt menus checked,
  as well as the raw-only and chance-pilot bounds.
- Strictly noisy product target with 180 exact world/target pairs,
  averaging over retained mode outcomes and every hidden target:
  joint excess exactly (2/5) log2(3/2).
- Even/odd projection tables for each proper subset of actions at
  depths 2–8, with exact full-menu coverage.
- Seventy ordered-axis comparator-budget cases: dynamic programming
  independently checks adaptive coverage against the formula and
  direct enumeration checks static thresholds. The code constructs
  420 partitions and evaluates actual coverage.

Two consecutive CPU replays were byte-identical.
