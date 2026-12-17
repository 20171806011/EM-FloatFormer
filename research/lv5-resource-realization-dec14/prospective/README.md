# The post-question cut | prospective discriminator

**Result:** equality of all question-blind optimal aggregate scores does
not identify how many old bits survive a late, paid observation. One noisy
test family has identical blind curves but, at the declared error budget,
requires **zero versus three old bits**. The gap survives even granting
competitors any binary response computed from the whole archive. A common
parity register plus one physical sign attains the bound.

This is an independent mathematical and design package. **No hardware run,
no field rows, no model fitting, no cost-metered resources.** The prospective
experiment is frozen for review, not executed or externally registered.
The logs in exact.json represent synthetic parser tests only.

## Why this is a structural step

The lower bound in [PROOF.md](PROOF.md) does not fix a policy or assume
local raw reads. In each menu of L possible forecasts, pair extreme
absolute residuals across 2L separated scalar targets. The resulting
binary cuts yield a finite-dimensional converse and one attaining policy
for the first three missing old bits or the first two available old bits.
For larger systems with compatible signs this exposes a scale change:
with d old bits missing across J packets, and d/log₂ J tending to a
positive noninteger beta, the total normalized penalty tends to
4 ceil(beta), not the smooth 4 beta suggested by the entropy bound alone.
The first critical transition has a piecewise-linear profile; later
ones have explicit lower and upper bounds, not a claimed universal formula.

[FIELDLOCK.md](FIELDLOCK.md) specifies a distinct operation: seal old
memory, move one charged receipt across a genuinely late random question,
then expose an independent verifier. Split calibration from deployment.
The primary gate tests a distance of conditional means that transfers to
**all** eligible policies, not just the tested decoder. Session dependence,
a visible time context or unverified access isolation can invalidate
the interpretation. No stored labels, repeated windows, branch means
or synthetic captures can substitute for independent enrollment.

## Reproduction

From this directory use stock Python 3.12 and Lean 4.36.0 (official Linux
x86_64 distribution, real bin directory first on PATH; see verify.py).
The code uses Python standard library and Lean Std only. Outputs are
deterministic in the reference environment. Temporary data are discarded.

    sha256sum -c SHA256SUMS
    python3 -B exact.py > /tmp/pair-cut-exact.json
    cmp exact.json /tmp/pair-cut-exact.json
    python3 -B verify.py > /tmp/pair-cut-lean.log
    cmp lean.log /tmp/pair-cut-lean.log

Only verify.py needs Lean. It hashes both selected binaries, recompiles
each module in dependency order at trust 0, checks the axiom report for
every named theorem, runs leanchecker on each, then merges all bodies
removing only their imports. It compiles the merged file, runs the normal
checker and repeats with --fresh. No precompiled project object is supplied.
The 125 named theorems include helper lemmas; this is not 125 research
claims. Accepted standard axioms: propext, Classical.choice, Quot.sound.

## Verification boundary

| Evidence | Scope |
|---|---|
| Cube.lean, Loss.lean, Transition.lean | Distinct Boolean words, three dispersion facets, vector loss and finite cut sums; final sparse-layer algebra from stated inputs |
| Access.lean, Policy.lean | Arbitrary old labels with local one-sign tables, exact grouping and cardinalities; explicit common parity encoder and exact short-deficit witness |
| Global.lean | Four-valued pair, 2c<=a, arbitrary binary transcript per question via a stronger pooled decoder. The Gray-code converse covers all deterministic tables at each fixed orientation; oracleOptimal compares parity witness with that stronger lower-bound class |
| Pairing.lean | General scalar separated residual pairing for 2L marks and L centers, including sorting and preservation of squared costs |
| Gate.lean | Blind quadratic identity, deterministic three-packet transfer against arbitrary two-bit or smaller oracles, explicit constants for common-law variance and cutoff, and negative control |
| exact.py, exact.json | 65,535 cube subsets; 19,830 scalar menu assignments; 32,768 binary old partitions with optimized two-output replies; 15-bit Hamming witness; 16 malformed-row cases plus truncated and altered-lock tests; two nominal and one drift synthetic full-size run |
| Written, **not fully formalized** | Probability semantics, lifting rational deterministic bounds to reals/mixtures, combining arbitrary L pairing into the cut, the small-memory projection bound, entropy, asymptotic layers, covering arguments, concentration/variance derivations, pooled drift and site custody |
| Not evidence here | Independent physical validity, an actual receipt recorder, unrestricted working-memory optimum, a multi-round universal theorem, or literature priority |

The Lean names use L for the old-label count in Policy/Global and for the
center count in Pairing; the prose uses m old bits and L post-replies.
The first-phase source and proof are distinct from a test-row replay.
No output file contains measured field data.
