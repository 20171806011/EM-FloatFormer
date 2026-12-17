# Verification ledger

## Exact CPU

Python 3.12.16, standard library only. Run from this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 -B audit.py | diff -u evidence/rational.txt -
~~~

Do not enable optimized mode; assertions are part of the audit.
Paths, CDF endpoints, memberships, posterior updates and Bayes masses
use rational arithmetic. The audit checks all sixteen oriented patterns
in both fixed orders; the 128 binary truth assignments to a three-level
query tree, with the indicated pairs; the local coefficient geometry
on a 27-point grid of triples; actual rational commands and the seven
label posteriors; a fourth measurement and a wrong-lookup intervention;
a seven-by-seven two-block composition; fixed-decoder unknown-channel
endpoints; and primal/dual minimax enclosures. The 128 assignments
describe a *single latent point*, not an enumeration of all policies.
The grid is a check, **not** the proof on the continuum.

For transcendental bounds, each arithmetic operation on intervals rounds
outward to multiples of \(2^{-256}\) with exact integer floor/ceiling.
Multiplication uses all four products; reciprocals require positivity.
The log series uses \(2\operatorname{atanh}((x-1)/(x+1))\) after
range reduction where necessary; the first omitted term in absolute
value, divided by \(1-|s|^2\) for expansion variable \(s\), bounds
the tail. The even fair-KL series uses its positive tail bound from the
same ratio. For the exponential, the first omitted absolute term at
order \(n\) is divided by \(1-|x|/(n+1)\). No binary floating-point
log or numerical optimizer enters an acceptance test.
The ordinary decimal prints truncate for readability; minimax brackets
explicitly floor the lower and ceil the upper endpoint. The design
using rounded tilt probabilities verifies feasibility anew as rationals;
it is not assumed that a symbolic Gibbs endpoint is exactly writable
with a finite number of bits.

## Lean kernel replay

Use the matching Lean 4.36.0 Linux binaries and prebuilt Mathlib
identified in [toolchain-lock.json](toolchain-lock.json).
No source download or installation is performed.

~~~sh
export PATH="/path/to/lean-4.36.0-linux/bin:$PATH"
export MATHLIB_ROOT=/path/to/mathlib4
python3 -B verify.py
~~~

The verifier checks the two binary digests and Mathlib metadata,
recomputes the exact CPU transcript, and combines the twelve source
bodies in dependency order into one isolated module in a new temporary
directory. Local imports are replaced by the included source bodies;
external imports are deduplicated and file scopes are separated.
It compiles at trust zero with warnings treated as errors, prints the
axiom dependencies of every named theorem, and invokes both ordinary
and fresh Lean checkers on that module. It compares the transcript with
[evidence/merged.txt](evidence/merged.txt). The only permitted logical
dependencies are propext, Classical.choice and Quot.sound. No preexisting
compiled proof from this package is used. The provided dependency
metadata is **not** an independent rebuild of Mathlib itself.

Two source modules, Entropy and Hellinger, and the toolchain lock are
unchanged from the [pinned antecedent](https://github.com/20171806011/EM-FloatFormer/tree/83e20cbf7efd1f1ae64e90532674d671cd24decc/research/lv5-reverse-frontier-dec14/01-continuous-frontier).
The merged runner is adapted from its replay pattern. Of the 98 named
theorems, 15 are these inherited declarations. Counts describe proof
coverage, not a count of independent research results.

| Module | Kernel-checked content |
|---|---|
| Entropy, Hellinger | finite mass KL, proper scoring, binary capacity, weak Pinsker |
| Binary, Fiber | binary internal cost and bounds; per-class entropy decomposition, nonnegative coarsening, hidden pair extraction |
| Curvature | real-variable lower and quartic-tail upper bounds on the fair contrast, fixed odds and strict rational witness |
| Contrast | finite contrast inequality and named numerical cuts conditional on the indicated support estimates |
| Profiles | numerical lower implications, both 16-row tables, last-two table, disjoint-pair and rational mixture arithmetic |
| Gibbs | three-mass tilted normalization, KL identity, lower, match, strictness, local tilt bounds |
| Geometry, Attain | local contrast coefficients, two supporting planes given the row classification; positive face mixtures on the full specified mass box and exact support equalities |
| Gluing | likelihood separation, finite bad-set bounds and union, conditional probability bounds, count-set intersection, no shared children, tight global pigeonhole and sum induction |
| Minimax | affine single-use algebra, secant lower and conditional supporting-line upper, stronger binary ratio and broad numerical cuts |

**Written assembly, not formalized end to end.** The policy model,
clock and tape accounting, tree expectation identities and proper
density decoding for the continuum, reduction to orientation patterns,
their continuous-range classification, conditional entropy chains,
construction of the two-window queries and CDF pullback, the long-segment
feasibility checks, the local expansion, unknown-channel affinity and
the differentiable supporting-policy argument, and the arithmetic
signature argument connecting all global cuts are written proofs.
Particular rational examples are checked independently as above.
In particular there is no single Lean theorem quantifying over all
controllers, no proof of optimality on arbitrary action menus or
continuous sensor models, and no empirical validation.

## Boundary of the result

This package addresses nonzero tolerances and causal **action design**,
not just choosing a pair of terminal posteriors for a fixed experiment.
The physical meaning of any predicate, cost of its endpoint precision,
latency, robustness to dependent channel errors, and extrapolation
beyond the displayed noise ranges require separate work.
