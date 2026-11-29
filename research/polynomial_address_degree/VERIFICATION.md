# Executed verification and its boundaries

First upper-bound milestone, 2026-11-29. Baseline
 e835381d3d012ca1179c471c65778d40841b7f26, independent worktree
/workspace/scratch/942faac06ec6/em-floatformer-polynomial-degree.

## Actual commands and versions

```bash
cd /workspace/scratch/942faac06ec6/em-floatformer-polynomial-degree
export ELAN_HOME=/workspace/scratch/942faac06ec6/tooling/elan
export PATH="/workspace/scratch/942faac06ec6/tooling/bin:$ELAN_HOME/bin:$PATH"
bash research/polynomial_address_degree/check.sh /workspace/scratch/942faac06ec6/tooling/mathlib4
python3 research/polynomial_address_degree/check_reader.py --bits 14 --dps 900 --sources 3
python3 research/polynomial_address_degree/check_reader.py --bits 14 --dps 1100 --sources 3 --case 6
python3 research/polynomial_address_degree/check_moment_identity.py
```

Every command exited 0. Lean 4.24.0 commit
797c613eb9b6d4ec95db23e3e00af9ac6657f24b; Mathlib
f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The entire dependency manifest
is included. Python 3.12.14 and mpmath version are recorded in the JSONs.
The checker uses a fresh temporary compilation directory, pins Mathlib,
prints every axiom output and rejects compilation errors or sorryAx.

The successful full output is evidence/lean-upper.log, with the complete
78-line axiom extract in AXIOMS-upper.txt: 15 declarations in the two new
modules, 63 inherited declarations. Only propext, Classical.choice and
Quot.sound occur. Four earlier failed logs are retained as rejected
attempts; compiler-generated sorryAx or missing modules in those logs are
NOT proof evidence. Harmless warnings remain visible in the success log.

## Actually kernel checked in this milestone

GaussianApproximation.lean checks actual shifted-Gaussian integrability and
moment recurrence using the inherited actual Gaussian Stein theorem; the
central-binomial normalization/coefficient bounds; integration under the
ACTUAL Gaussian of a globally assumed pointwise remainder; a factorial
lower bound from the exponential series; and the sufficient degree-ratio
inequality. AddressUpper.lean checks the inherited quarter guard, smoothed
error arithmetic, the uncut linear tail envelope, its square/parameter
bound and total risk budget, plus the real-polynomial algebraic form.

## Written, not silently claimed as compiled

The finite Fourier identity for the cosine-kernel/sawtooth convolution and
its fold-tail estimate; the imaginary-axis exponential FTC remainder;
Gaussian moment-growth bound and shifted-moment monotonicity; the finite-sum
L2 triangle inequality applied to that remainder; Gaussian truncated second
moment/tail integration; the complete encoder/decoder probability assembly
and asymptotic degree calculation are written in UPPER_BOUND.md. The Lean
remainder integral theorem explicitly takes the global pointwise bound as
an input: it is not itself a proof of the specialized exponential remainder.
No external approximation theorem or numerical fit is substituted for
these written derivations. There is no single end-to-end Lean code theorem.

## Numerical and exact-integer evidence

NUMERICS.md explains the entire-Gaussian Hermite risk computation. Nine
source/query cases and 27 actual one-read evaluations passed at 900 digits;
one large-mean case passed again at 1100 digits, agreeing in 40 reported
risk digits. The maximum full-Gaussian MSE/epsilon is about 0.05603288885.
Every polynomial energy through degree 4191 is included; there is no tail
cutoff. The degree certificate is a separately reproducible exact Python
INTEGER inequality, not floating quadrature and not a Lean numeral proof.
160 exact-rational comparisons checked the raw-moment and finite Hermite
risk formulas independently. The Hermite basis assembly is written, not
formalized here. Finite source-point diagnostics do not establish a source
average or an all-state theorem; the uniform written bound does that.

The old cache and observation interface are preserved. No finite-precision
coefficient storage, practical runtime guarantee, learned host or real RF
recording was verified. No claim about the unrestricted continuous-query
rate or a general encoder's optimal degree follows from this upper bound.
