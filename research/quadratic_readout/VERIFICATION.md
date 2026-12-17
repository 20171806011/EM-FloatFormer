# Verification boundary and exact commands

The first quadratic checkpoint passed on 2026-11-29 in the original cloud
workspace. Baseline is fa76ca6b2f8dceac4d497c18bcf35fd5ef7f9e22.

## Entry points actually run

```bash
cd /workspace/scratch/942faac06ec6/em-floatformer-quadratic
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/quadratic_readout/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4
python3 research/quadratic_readout/check_quadratic.py
```

Both exited 0. The successful compiler output is preserved byte-for-byte
in evidence/lean-quadratic.log; evidence/AXIOMS-quadratic.txt is its full
44-line axiom extract. There are 30 newly checked declarations (16 Gaussian,
14 capacity/quantization) and 14 inherited Curvature declarations. Every
output uses only propext, Classical.choice and Quot.sound. The exact
revisions are Lean 4.24.0 (797c613eb9b6d4ec95db23e3e00af9ac6657f24b)
and Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The entire dependency
manifest is included, and the checker rejects another Mathlib revision.
Fresh temporary directories prevent stale local oleans from counting as proof.

## What is actually formalized

- Actual Gaussian polynomial integrability, third/fourth moments from
  the MGF, the exact quadratic conditional mean and risk, and its bias
  and slope lower bounds. Second moment credit remains inherited.
- The quadratic secant identity and slope-based bound; actual good-state
  coordinate diameters; actual two-dimensional product Lebesgue area;
  measurability and actual three-dimensional restricted-v product volume.
- The original source density upper bound, event/capacity arithmetic,
  and N >= 3/(8192 L r^2) **given the written good-mass assembly**.
- Actual Int.floor nearest-grid quantization and target error for every
  real query in [0,1], not only sampled questions.

## Written assembly, not an end-to-end Lean protocol theorem

The measurable encoder/random-seed model, integrating component risks,
Markov's four bad-event estimates, density domination of assigned cells,
finite-message summation and seed averaging are written in
QUADRATIC_THEOREM.md. So are finite alphabet range counting and the
asymptotic bit conclusion. The compiler does not instantiate one complete
operational protocol theorem proving the final rate. No arithmetic lemma
whose hypothesis is a mass bound is represented as proving that mass
bound by itself. Gaussian moments and continuous volume are NOT among
the omitted steps: those are actual measure-theoretic kernel results.

## Diagnostic evidence, separate from proof

The Python entry point (Python 3.12.14, Decimal precision 110) produced
quadratic.json: 216 risk identities; 60 positive-volume original-source
boxes and 3240 endpoint checks; 18090 actual encode/reveal/action/one-read/
polynomial-evaluate calls, including boundary states and large noise.
Three-node Gaussian quadrature here is exact on the expanded quartic; it
is a diagnostic, not a replacement of the Gaussian model by three atoms.
Positive boxes check necessary bias/slope conditions, not sufficiency for
risk when curvature variance is large. The original model is continuous;
finite checks do not certify unsampled states or questions.

Four earlier compiler attempts failed (measurability/type inference and
integral rewrites); their full logs are preserved as rejected attempts.
Some contain compiler-generated sorryAx after errors. They are explicitly
NOT certified results. Only the exit-zero successful log and its axiom
extract are evidence of the checked declarations. Warnings remain visible.

All new files lie under research/quadratic_readout. Protected branches
were recorded before work; publication verifies them again. No new claim
about unrestricted continuous-query cost, neural networks, real recordings,
or a formalized full protocol is made.

## Fixed-degree follow-up (after the first publication)

The SAME full Lean entry point was run again with DegreeCost.lean, exiting
0. Its final exact output is evidence/lean-degree.log and its complete
63-line axiom output is evidence/AXIOMS-all.txt: the previous 44 plus 19
new degree declarations. Thus 49 declarations in new modules and 14
inherited declarations were checked in the final build. All use only the
same three standard axioms; there is no sorryAx in the successful output.
Lean and all dependency versions are unchanged. Source SHA-256 hashes and
commands are in degree-build-receipt.json. Two earlier failed degree logs
are retained and explicitly rejected, exactly as for the quadratic attempts.

New actual kernel coverage includes polynomial integrability under the
actual Gaussian, conversion to its real density, its actual derivative,
and polynomial Stein integration by parts. The projection identity and
lower bound are integrals under gaussianReal 0 1. Polynomial level degrees,
root counts, the zero-polynomial dichotomy, a real mean-value secant lemma,
component coordinate diameters, actual component and finite-union Lebesgue
areas, message/degree arithmetic and the exact cubic shortcut counterexample
are also checked. No empirical distribution replaces any of these measures.

Remaining written boundaries are identified in FIXED_DEGREE.md: finite
binomial construction/differentiation of the smoothed polynomial; construction
and sign-constancy/coverage of root-complement intervals; null cut fibres
and the v integration of that covering; full protocol Markov/density/message/
seed assembly; asymptotic statements. In particular, the source-capacity
and bit claims are complete written results with these checked core lemmas,
not a single compiled operational theorem. The cubic's inverse Gaussian
smoothing identification is written algebra plus a separate exact diagnostic;
the formal counterexample checks the displayed smoothed cubic itself.

`python3 research/quadratic_readout/check_degree.py` exited 0 and produced
252 exact-rational diagnostics for degrees 0,1,2,3,4,8,16, plus two cubic
counterexamples at different noise scales. It checks the moment recurrence,
finite polynomial smoothing, Stein and the nonnegative residual exactly
in those cases. This is diagnostic evidence, not a theorem for all degrees
and not a full-source code below coefficient 1. The original encoder/one-read
interface was already exercised by check_quadratic.py; it was not changed
by this follow-up. There is no new restricted-reader upper-bound construction
at a 7/8 budget in this checkpoint.
