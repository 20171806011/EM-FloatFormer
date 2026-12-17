# Next falsifiable task: does a polynomial noise floor erase the smooth geometry exponent gap?

Continue from this stage's final verified commit. Do not redo the tree noise
law, finite-rank replacement, or fixed-source localized separation. The new
positive example uses one fixed C-infinity sensor and fixed full-volume source,
but its noise curve is super-polynomially small. That qualification is essential.

## Bold conjecture, not an established result of this stage

A fixed smooth sensor may permit huge gains only when we can hear structure
that is extraordinarily faint. If noise decreases no faster than a fixed power
of requested accuracy, perhaps a preselected collection of generic measurements
can mimic every polynomial-budget adaptive policy with only an arbitrarily
small extra power of samples. Then smoothness plus an ordinary noise floor
would preserve the leading sample exponent, even though finite-budget gains
and logarithmic savings can remain.

Precise candidate: action interval [0,1]; fixed compact source; fixed scalar
sensor F with uniform action-derivative bounds of every finite order; fresh
homoscedastic Gaussian noise tau; known tau>=eta^b; any initial message held
identical; bounded loss in [0,1]. For every fixed a,b,rho>0, every adaptive
K<=eta^(-a) experiment might have a preselected simulation with at most
C_(a,b,rho,F) K eta^(-rho) calls, preserving all statewise decision risks to
additive eta. This is a comparison inequality, NOT a claim that an optimal
risk-rate limit exists. Readout/workspace is unrestricted as in this stage.

## Smallest useful route and stopping condition

1. Prove an approximate finite-rank version of GEOMETRY.md. If an interpolant
uses actual legal point probes and has uniform mean error e_d, variance can
be completed to tau^2 using independent noise. Conditional Gaussian KL of K
simulated observations is at most K e_d^2/(2tau^2), uniformly over adaptive
histories; Pinsker then gives total variation <=sqrt(K)e_d/(2tau).
Do not reuse blocks or ignore interpolation coefficient norms.

2. Choose a deterministic interpolation/approximation rule with bounded
coefficient norm. First try uniform analytic continuation: exponential error
could give polylogarithmic overhead. Then check every finite smoothness order
with constants allowed to depend on that order; do not assume a uniform bound
as derivative order grows. All continuous actions remain legal. A polynomial
approximation to F is not physically measured directly: its nodal or basis
coefficients must be recoverable from actual noisy F values, with residual
bias included.

3. Stop and archive once either the uniform experiment-comparison inequality
plus a valid approximation theorem proves the stated overhead, or a fixed
smooth counterexample defeats it at polynomial noise. An approximation cost
for one code is not a general lower bound. Identify which hypothesis fails
if one cannot complete the comparison (uniform derivatives, coefficient norm,
noise floor, bounded loss, or fixed sample budget).

Run Lean on the fresh kernel/comparison core, preserve exact axiom outputs,
state external approximation and probabilistic assembly boundaries. Use one
new branch; keep all prior commits intact. A fixed-h or finite-list example
alone is not the requested next milestone. No early paper drafting.
