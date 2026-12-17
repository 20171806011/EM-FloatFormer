# Exact snapshots can miss interval heat flux

Two heat histories have **identical full temperature fields at the start
and finish**, identical wall temperatures, and identical total stored heat
and total heating at **every time**. Their integrated outward right-wall
heat is nevertheless **8/15 versus 7/15**. A cache keeping only those
shared records cannot guarantee absolute interval error below 1/30.

This extends the [steady heat benchmark](../dec06_late_heat_flux/README.md)
with a path-history check and a fixed-horizon cache lower bound. Everything
is manufactured. This is not the user's course solver, field data or a
hardware measurement.

## What must be retained

On [0,1] take unit volumetric heat capacity, k(T)=T, positive T, and
T_t − (T T_x)_x = f. Define w=T²/2 and outward right-wall flux
g_R=-w_x(1,t). Test the equation with the lift x, zero at the left and
one at the right. With S(t)=∫x f(x,t) dx and M_x(t)=∫x T(x,t) dx,

    g_R(t) = S(t) - [w(1,t)-w(0,t)] - dM_x(t)/dt.

For a fixed wall and saved checkpoints, one possible scalar at time b is

    P(b) = ∫_0^b { S(t)-[w(1,t)-w(0,t)] } dt - M_x(b).

Then the outward heat over [a,b] is P(b)-P(a). This can be accumulated
while source, boundary and field information are available. It is a
sufficiency statement for these queries, not constant total memory for
arbitrarily many endpoints. If each stored scalar is accurate within e,
endpoint subtraction gives heat error at most 2e; mean flux error is
at most 2e/(b-a) for b>a. This does not bound unaccounted quadrature or
discretization error.

For fixed mass matrix and variable backward-Euler steps, the same lifted
accounting uses the unmodified assembled residual
f_j - M(U_j-U_{j-1})/Δt_j - K(U_j)U_j. Dot with the nodal lift.
The mass term telescopes after multiplication by Δt_j and summation.
In this 1D P1 setting with exact integration of the nonlinear stiffness
pairing, the lifted stiffness term is the endpoint potential difference.
At a converged solve the free residuals vanish; for arbitrary cached
candidates the lift deliberately includes interior residual contributions.
This is the lifted discrete reaction, not a claim that a cache's raw
boundary derivative has converged. For prior transient boundary flux
recovery see [Estep, Tavener and Wildey](https://doi.org/10.1016/j.finel.2008.10.011).

## Exact shared-record counterexample

Let B=2+x(1−x)/4, φ=x(1−x)(2x−1), and a=t(1−t)/10.
Set T±=B±aφ, f±=∂tT±−∂x(T±∂xT±). Both T are positive.
At x=0,1 both are 2. The odd-about-midpoint φ integrates to zero, so
the total stored heat is 49/24 at every time. Since right and left wall
fluxes are 1/2±2a and 1/2∓2a, the total input ∫f is 1 at every time.
Both source densities are nonnegative: f_B ≥ 15/16,
|φ|≤1/4, |φ'|≤1, |φ''|≤6, |B'|≤1/4, |B''|=1/2,
B≤33/16, |a|≤1/40, |a'|≤1/10. Expanding f±−f_B bounds its absolute
value by 45/128, so f±≥75/128. At t=0,1 the complete fields equal B.
On the right, a integrates to 1/60, giving the 8/15 and 7/15 values.

The source moment differs: M_x=49/48±a/60 and
S=1/2±2a±a'/60. The full spatial source is *not shared*.
If the decoder knows it, the shared-record impossibility does not apply.

## At least N bits for N independent late windows in one fixed horizon

Partition [0,1] into N intervals of width h=1/N. In interval j with local
time s∈[0,1], replace ±a by an independently signed bump
sign[j] h s²(1−s)²/10. Bumps and first derivatives match at checkpoint
boundaries. Their heights and derivatives are no larger than the bounds
above, so the same positivity argument works. Checkpoint fields, the
two wall temperatures, and all unweighted heat records still match.
Each interval's right-wall heat is h/2 + sign[j] h²/150.

A deterministic cache is written before the decoder learns which interval
it will be asked about; no further observation is allowed. To guarantee
absolute error strictly below 1/(150 N²), any two sign strings must use
different messages: query a window where their signs differ. There are
2^N strings, so at least N bits are needed. Storing the signs suffices
for this manufactured binary family. This bound concerns this
precision regime and this model, not a universal transient coding law.

## Verification

    LEAN=/path/to/lean ./verify.sh

Exact Fraction arithmetic checks 348 time/sign samples, variable-step P1
reaction/prefix equality on three meshes, and the binary packing at up to
256 manufactured histories. The discrete check evaluates the lifted
residual on manufactured nodal fields; it does not solve the discrete
equations. Its endpoint-time quadrature need not reproduce the continuum
8/15 and 7/15. Lean 4.19.0 at trust zero checks five integer statements
for prefix arithmetic, error and separation. Integration, positivity and
the general information lower bound are written arguments.
