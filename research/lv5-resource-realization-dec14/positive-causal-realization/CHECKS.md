# Verification ledger

Four Lean 4.36.0 sources, 34 named theorems, 13 actual successful
commands. With pinned Linux x86-64 compiler and checker, compile
sources at trust zero and warnings as errors, scan all named axioms,
run each module's ordinary kernel, then compile the concatenated body
and run both ordinary and fresh kernel checks. The source hashes,
binary hashes and actual receipts are in [lean-replay.txt](lean-replay.txt).
The axiom scanner permits only propext, Quot.sound and Classical.choice.

| Source | Checked core |
|---|---|
| Atlas (9) | Projective combination on arbitrary positive-mass rational rays, valid coefficient range, discard a zero ray, charge/normalization lift, and existence of the specified finite label run by closure. |
| Cut (8) | Complement of the directed cut in the post-pulse outputs, count identity, normalization that does not add output names, and injective old-label representatives with the exact tail-group count. |
| Filter (9) | Affine injective/disjoint maps, bounded interval, distinct equal-length words, scaling for a common suffix, separation of two forecasts, and deterministic label collision propagation under identical response words. |
| Positive (8) | Exposed-face certificate for nonnegative barycentric weights; modular phase conservation along a path, with an exact minimum length for a periodic return. |

**Written connections.** Operator spaces from the modeled test process,
actual Bayesian transcript construction of an atlas, convex hull and
readout/risk semantics, full hard budgets and terminal paid-memory
contract are written. The binary cut realization, its closed-form
odd-run construction, exact cylinders of forecast tolerances, and
product coding savings are also written with exact finite replay. The
positive generator theorem's complex spectral and characteristic
polynomial argument is written; exposed-face and phase arithmetic
lemmas are checked, not a fully formalized linear-algebra theorem
over complex numbers. We count observable evidence, not silicon
gates, hardware joules, or model scores.

## Exact CPU replay

[positive.py](positive.py) regenerates [exact.json](exact.json) with
rational arithmetic, with byte-identical consecutive runs.

- 875 projective normalized combinations, including 80 samples with
  a zero-mass vertex; verify explicit cost/response correlation
  witness with the same separate unconditioned summaries.
- Exact distinct binary filtering points and terminal values
  through t=12, including 4096 equal-clock points. Rank two
  independently eliminated from finite interventional test arrays
  at five horizons.
- 65,812 small skip/pulse assignment checks (m=1–4) against
  a separately implemented directed-cut frontier; rational
  terminal bands and exclusion checks. m=5 via cut enumeration.
  Verify the explicit non-enumerative odd-run construction at
  thirteen graph orders and its arithmetic lower bound.
- n=3–18 finite cyclic spectra with exact cyclotomic arithmetic:
  nonzero 3×3 Hankel determinants, order n primitive roots and a
  common scalar recurrence; an explicit rational positive
  triangle factorization at n=4. The extension from this finite
  check to all n and to the homogeneous k-state lower bound is
  the separate written proof, not an inferred empirical pattern.
