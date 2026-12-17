# Verification and claims boundary

The definition of the model and the full compound proof are written in
[PROOF.md](PROOF.md) and [BLOCKS.md](BLOCKS.md). The mathematics is checked
at several levels, not declared to be an end-to-end formalized physical model.

## Lean 4 kernel

The original modules in `src/` check the following building blocks.
The raw [kernel/audit transcript](evidence/merged.txt) reports the clean
from-empty replay of eleven original source bodies and 65 named theorem
declarations, with the real `--fresh` checker. Four successful commands,
only `propext`, `Classical.choice`, and `Quot.sound` in the axiom inventory.
The deterministic combined module has its own hash; see the verifier for
how local dependencies and scopes are handled.

| Module | Kernel-checked boundary |
|---|---|
| Frontier | Exact two-inequality equivalence for allocating real old/fresh gains; explicit feasible witness and arithmetic saturation. |
| Entropy | Finite logarithmic score, properness and strict KL equality, positive-weight coarsened log regret forces equal posteriors, exact BSC entropy cap and half-mass equality. |
| Hellinger | Scalar square-root bound and finite-distribution weak Pinsker inequality; quantitative penalty for a collided pair. |
| Geometry | Positive likelihood cannot fix support holes, Cartesian supports, complementary rectangle obstruction, label-pigeonhole and relative normalization gap. |
| Likelihood | Prime code injectivity and explicit ratio separation; rational grid update algebra. |
| Causal | Earliest differing causal receipt forces distinct correctness words; exact full-score label lower bound for finite atoms with common normalizers and disjoint old supports. |
| Window | Endpoint ranks determine all in-window predicates; cardinality of joint rank signatures. |
| Resonance | One-triplet algebraic threshold and balance identities, cancellation and no-two-pair combinatorics. |
| Tree | Explicit three-step flip-to-reply bijection and the \(1,3,3,1\) occupancy by kernel-only finite decision. |
| Blocks | Prime exponents recover the whole integer block-count vector and forbid cross-parent count mergers; product lower cardinality for disjoint child sets. |
| Robust | Finite mass uniformity via Hellinger and near-balanced resonance constants. |

What remains **written**: the reduction from continuous finite-grid intervals
to finite atoms and the stochastic entropy-chain ledger; operational equality
of the constructed scheduler and its physical probe family; time-sharing
allocation assembly, seeded vs seedless claims, log-score marginalization and
coarse rectangle interpretation; complete dynamic composition, exposure
equality after conditioning on a history and random tapes; adjoining slices
of gap bounds into the prefix deficits; asymptotic preset scan and finite
menu growth; model-to-instrument transport. Lean checks the mathematical
components above, not all these hypotheses bundled into one imported
probability model. The isolated finite namespaces have no new axioms or
unsafe decision; dependencies are explicitly pinned and checked.

## Independent exact CPU

The [transcript](evidence/rational.txt) is from [audit.py](audit.py)
on a synthetic rational probability law, no reliance on Lean computation or
a numerical model runtime. It does exact piecewise-constant CDF arithmetic,
likelihood normalization, finite transcript counting, log brackets by a
rational convergent series with rigorous tail bound, constructive triplet
posterior mergers including later readout, and independent preset mapping
checks. Examples: 8,942 fair conditional branches and distinct-prefix
checks across nonresonant controllers, 128 seedless coordinate tables,
46,656 fixed three-window triples and 11,264 prefix-scan comparisons.
The counts are tests, not proofs over arbitrarily large controllers.

## Independently scored physical check is not done

[PREREG.md](PREREG.md) and [its prior content hash](evidence/prereg.sha256)
were frozen before synthetic scoring. They define noise checks, blind
reference instrumentation, comparable clock budgets, negative controls and
decision gates. The calibrated voltage example is only a prospective
protocol. No experiments, physical truth, GPU, private archives or live
model weights were accessed. No standalone publication, priority or
hardware claim. The separate earlier squared-loss blind-exchange theorem
does not imply any of these log-loss results or transfer across clipping.

