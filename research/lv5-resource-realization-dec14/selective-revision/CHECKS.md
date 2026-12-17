# Verification ledger

Five Lean 4.36.0 sources, 47 named theorems and 15 successful commands.
The verifier pins both Linux x86-64 binary hashes, compiles with trust
zero and warnings as errors, checks the axioms of all named theorems,
checks each module independently and checks a separately compiled
merged module both normally and under the fresh kernel. See
[lean-replay.txt](lean-replay.txt). Only Lean's propext, Quot.sound and
Classical.choice are allowed in the named axiom ledger.

| Source | Machine-checked scope |
|---|---|
| Footprint (10) | Direct view projection, an actual step's mandatory footprint, along-path extraction of a batch changing a feature, peak lower bound, protected view unchanged under a patch, constructive batched endpoint. |
| Stair (10) | Linear expectation add/subtract/scale; actual steps give legal protected directions, telescope along a chain; positive rational segment with bounded perturbation; preserves mass/protection and reaches the next segment endpoint. |
| Evidence (11) | Finite likelihood products, normalization and update close the evaluated moment key under one more paid receipt; displayed forecasts recover normalizers and readouts recover the entire finite signature. |
| Throttle (10) | Greedy recurrence's discrete tier, exact deadline inversion, arithmetic frontier and clipping, zero-slack single-scalar simultaneous lower bound. |
| Contrast (6) | Product sign and signed-report likelihood factors, exact scaled moment extraction and one-step lifting. |

**Written bridges.** The full subspace/decomposition theorem, general
finite support, existence and selection of an updater schedule, rational
square/dual contrast bases, table pricing and visibility interpretations,
packing lower bound for many simultaneous features, and finite auxiliary
codebook lower/upper bound are written. The greedy sorted-state
dominance and queue recurrence link are written, with their arithmetic
core in Lean and finite exact validation below. The statistical
uniform-error argument and concrete conditional-independence examples
are written. No all-support Markov synthesis, abstract real entropies
or neural-system dynamics is represented as Lean-checked.

## Exact CPU replay

[revision.py](revision.py) regenerates [exact.json](exact.json) using
rational world probabilities and integer finite state exploration.
Assertions must be enabled; no external packages or file inputs.
Two runs were byte-identical.

1. 37 overlap/interaction configurations, 234 graph checks:
   construct actual rational marginal tables for arbitrary complete
   choices of old/new moment values, compare table write sets and
   capacities, and verify an independent path search's best total
   count and deadline against footprint packing. This is an explicit
   finite test of the box-positive regime, not an inference that
   every intermediate box remains positive.
2. For r=2 through 6, direct noisy-world enumeration verifies both
   source models give the same old and per-report final tables,
   including all private-bit outcomes at every individual table.
   The peak values follow from the declared support and footprint
   arguments, not from one particular tested schedule.
3. All 64 and 128 sign priors for three singleton views at horizons
   one and two, all their joint predictive keys and visible-state
   fibers. The separate four-variable, three-overlap example checks
   15 representative keys, not all 2^14. Compare 1,776 rational
   one-step updates overall to direct full-word Bayesian weighting.
4. Protected mismatch example: verify both positive report likelihoods,
   posterior, exact mismatch preservation, and a five-commit
   full-positive schedule. The matching lower follows from the
   pairwise scalar frontier.
5. 210 independent breadth-first searches on finite copy multisets
   for the soft-coherence interface (2–5 views, all non-full peak
   write capacities, integer grid). Check the exact greedy completion
   count and read back its endpoint. The theorem covers arbitrary
   rational or real revisions and tolerance by the written majorization
   argument, not extrapolation from the sampled grid.
