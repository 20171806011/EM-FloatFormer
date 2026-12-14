# Verification ledger

Six Lean 4.36.0 sources and 43 named statements. The pinned x86-64
binaries compile the sources with trust zero and warnings as errors; separate
module kernel checks, theorem axiom scan, ordinary merged replay
and a separate fresh merged kernel replay all passed, 17 successful
commands in [lean-replay.txt](lean-replay.txt). The axiom whitelist
is the standard propext, Quot.sound and Classical.choice.

| Source | Exact machine-checked core |
|---|---|
| Phases (9) | First crossing exists, preserves edge precedence, equal time on a strong component, consumes a named physical write, and one prescribed phase array yields legal two-level outputs. |
| Cards (6) | Finite uniform Boolean cylinder count with prescribed signs; finite union and portfolio cardinality bounds. |
| Chance (10) | Monotone exact binary reliability envelope in cut width and observed sign count; rational binomial-tail bounds and weighted success-mass inequality. |
| Guard (9) | Edge-table probability mass, protected inversion margins, nonnegativity and positivity conditions, one-write endpoint order bridge and normalized strictly positive likelihood identity. |
| Labels (5) | Strict monotonicities and equality constraints of the optimal binary score; exact counting obstruction to too few continuation labels. |
| Plausible (4) | Positive adaptive path weights preserve possible worlds; bidirectional uncertain edges and linked paths force equal commit phases. |

**Written proofs:** turning live Bayesian support into the order polytope,
first-cross pairing with the time slots for a complete schedule,
identification and forest contraction, weighted tree separator recursion,
posterior independence with adaptive addresses, real-world acceptance
counting across independent erasure streams, the two exact program
constructions and their scoped lower bounds, full-support positive
tree gluing and expected-risk/conditional hard safety semantics.
The finite ledger is not presented as a fully encoded probabilistic
controller or hardware realization. Actual orientation response
priors, noise and footprint costs would require independent validation.

## Exact CPU replay

[unknown.py](unknown.py) regenerates [exact.json](exact.json) with
only rational arithmetic and integer counting. Two consecutive runs
were identical. Independently checked:

- 1,400 weighted forest cuts: tree DP with backtracking versus exact
  enumeration of subsets on all labeled trees of sizes two through
  five, and hard component-size checks on its outputs.
- 583 order-depth checks: direct state-space BFS with arbitrary
  moves on a three-level grid versus two endpoint levels, arbitrary
  plausible subsets of physically different DAGs, SCC peak and
  component identification. The unrestricted-real result is
  the separately proved first-crossing argument.
- 160 exact erasure/read/memory checks (some caps repeat): optimize all possible small
  finite continuation menus and adaptive probe trees for a
  small path or star, compare to the direct closed-form
  sensing-times-label product; certified repeats cannot help.
- 30 one-look BSC cases: exact adaptive optimization while varying
  the continuation-label cap; maximum success is attained
  with the predicted labels and strictly loses with one fewer
  whenever the optimum needs more than one.
- The same-degree trees at identical resource budgets, and the
  strictly positive Bayesian witness: all 16 hidden directions
  of a five-vertex example, two positive endpoints, strictly
  positive noisy likelihood, and 512 candidate one-write
  intermediate views checked against their guarded support.
