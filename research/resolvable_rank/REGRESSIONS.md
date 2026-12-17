# Regression scope

`python research/resolvable_rank/check_experiment.py` generates all physical
reads BEFORE replay. Its continuous action policy uses a retained seed and
past observations. The polynomial sensor g has exact rank 3, basis actions
0,1/2,1, and Lagrange coefficients each bounded by one on [0,1]. Three readings
at each basis action, in each of six fresh blocks, are 54 actual calls.
Independent Gaussian variance completion is private to the simulator.
The true sensor is g(a,x)+0.01 sin(2 pi a+x), with nu=0.4 and compact x in
[-0.9,0.9]. A virtual-g replay is checked against a pathwise coupled g-policy;
true-f replay checks the mean residual and variance completion without clipping.
The f/g likelihood ratios are evaluated at the SAME f-history.

The seeded 65,536-trial fixture passes. Its observed bounded-risk difference
is about 2.49e-5, versus the analytic comparison upper 0.12248. This is only a
numerical regression; it does not establish full-transcript TV by finite bins.
Exact output is in evidence/experiment.json. Conditional innovation moment
checks are numerical; Gaussianity and independence are justified in PROOF.md.

`python research/resolvable_rank/check_approximation.py` tests tensor hats at
cube corners, boundaries and continuous interior actions in dimensions 1--3.
The smooth test sensor is exp(a dot x), x in [-1,1]^p. It uses the actual Taylor
polynomial and explicit s^p(n+1)^p feature count, never an SVD rank cutoff.
It also checks the fixed-s budget at non-dyadic precision values. Large
constants are reported logarithmically, not allocated as a feasible experiment.
These finite examples supplement the uniform written/Lean inequalities.

## A real failure if the second comparison uses K rather than L

Take L=10,000 independent unit-variance Gaussian observations. Compare all
means zero with all means 0.1. The sample mean has variance 1/10,000. At the
threshold 0.05, Chebyshev bounds both test errors by 0.04, so total variation
is at least 1-0.04-0.04=0.92. The false short-length K=1 formula would give
TV<=0.1/2=0.05. This proves that a uniform mean error cannot justify using the
original adaptive length for the long physical experiment.

This is a counterexample to an incorrect experiment-comparison inequality,
not a lower bound on every approximate-rank simulator. A direct replay may
have cancellations; the safe uniform bound retains the coefficient/rank cost.
`missing_length_counter` checks the rational constants. The Gaussian sample
mean and Chebyshev specialization here are written, not newly formalized.

## Actual Chebyshev root-node regression

`check_chebyshev.py` verifies the energy identity and signed aliases at d=1,2,3,4,
7,16,32, including action endpoints and random interior actions, up to 8d modes.
It then runs a six-step history-dependent policy using 96 preselected true
samples (eight roots, two independent samples per root per step), with private
variance completion and the nonpolynomial true sensor exp(t*x), x in [-1,1].
All Gaussian observations are retained. Numerical innovations are not truncated.
The sampled mean residual is about 1.32e-9, but that observed maximum is NOT a
universal interpolation theorem. The formal/written uniform guarantee is in
CHEBYSHEV.md; evidence/chebyshev.json contains the complete seeded finite output.
