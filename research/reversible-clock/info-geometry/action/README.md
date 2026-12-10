# A calibrated path action: exact clocks and stability

This construction gives a coordinate-independent operational geometry for a class of serial computing models. It does not derive dynamics, heating or memory from the Fisher information of endpoint distributions. Its local inputs can be independently calibrated or specified before evaluating a program. This is a hybrid graph plus continuous-motion model, with a storage constraint and directed resets; it is not a proposal that a single Riemannian distance suffices.

## Data and theorem

A finite directed graph describes configurations and allowed operations; retain every distinct local operation as an edge. Per edge, a strictly increasing progress coordinate s runs from 0 to 1 (different charts are allowed). Supply a positive kinetic coefficient g(s), a positive holding power r(s), and a nonnegative live memory field m(s), bounded and piecewise continuous with g and r bounded below by positive constants. Also supply a nonnegative directed toll c, and if needed a separate additive erase-budget label z. In a thermodynamic interpretation c might be an ideal reset toll under a specified bath and access contract; without that contract it is simply a fee. It must not double count entropy already in measured total work. Vertices also carry live memory labels, and full edge occupancy counts toward capacity. Assume one operation at a time, clocks freely variable, and no charge for waiting after delivery.

For a fixed route P and positive clock density u=dt/ds, physical energy on an edge is
```
c + integral [g/u + r u] ds .
```
This is the reparameterized form of integrating g(s) (ds/dt)^2+r(s) over physical time. The time uses integral u ds, memory is the supremum along the entire route (not an integral), and the erase-budget label adds. Choose λ≥0 and define the **priced length** and priced duration of an edge as
```
F_e(λ) = c_e + 2 integral sqrt(g_e (r_e+λ)) ds,
T_e(λ) = integral sqrt(g_e/(r_e+λ)) ds.
```
The whole route's exact optimum for deadline D is
```
E_P(D) = max_{λ≥0} [ sum F_e(λ) − λD ].
```
Choose λ=0 if its priced durations fit; otherwise choose their common multiplier with sum T_e(λ)=D. The optimal density is sqrt(g_e/(r_e+λ)). Then minimize these **per-route** quantities over routes satisfying the capacity and erasure constraints. An unreachable configuration has value +infinity.

Proof: pointwise nonnegativity of (sqrt(g)−sqrt(r+λ)u)^2/u gives the price lower bound and equality clock. The sum of priced durations is continuous and strictly decreasing to zero for a nonempty route, by the explicit expression and bounded positive data. Thus the above choice attains the lower bound. Positive energy and time let one discard a repeated-state loop on a finite configuration graph if all future feasibility depends only on the recorded state (and additive nonnegative erase budgets); a simple optimal route therefore exists when feasible. Endpoints need their accessible scratch/correlation states recorded for this step to be valid.

For a chart change s=s(y) with positive derivative h=ds/dy, g_y=g_s h², u_y=u_s h, while r and m are scalar fields and c is unchanged. Energy, time, peak and the priced length are unchanged: the energy density and time density acquire the factor h, and the maximum is unchanged by an increasing relabeling. This is the operational meaning of a quadratic kinetic metric. It is an exact speed optimization within the specified action, not a claim that Far-from-equilibrium physical action is always quadratic.

Constant g=α and r=γm on unit-progress edges, with a calibrated maximum occupancy label, reduce to [our reversible-clock model](https://github.com/20171806011/EM-FloatFormer/tree/0b12a86b7867ed6351863ecad3fa86b0c4929a23/research/reversible-clock/frontier-v4). A single local scalarization has an exact per-route clock interpretation, but minimizing it over routes before imposing D may hide hard-feasible optima.

## What timings recover on a known continuous route

For a fixed route let ν be the pushforward of the weighted progress measure sqrt(g(s)) ds by the retention rate r(s), and let C be the sum of the directed tolls. This is chart-invariant by the gauge rule. The whole function E_P(D), not data from one or finitely many deadlines in an arbitrary continuous model, determines exactly (ν,C). First recover F_P(λ)=inf over D>0 of [E_P(D)+λD], since the duration of the price-optimal clock attains equality. Then F_P(λ)=C+2∫sqrt(λ+b)dν(b). At large λ the leading coefficient determines the total mass of ν and the constant term determines C. For λ larger than the uniform retention bound, the uniformly convergent power series of sqrt(1+b/λ) determines all moments, because its binomial coefficients never vanish. Finite nonnegative measures on a compact interval agreeing on all moments agree on every continuous test function by polynomial approximation, hence are equal. Conversely (ν,C) determines the fixed-route curve. The [finite discrete specialization and macroedge obstruction](../macroedge/README.md) describe the information lost by this projection. This is a written continuous extension, not an end-to-end formalization of moment determinacy.

## A calibration theorem and its limitation

Suppose two versions of this model have the same recorded endpoints, admissible transitions and erase-budget labels. For some 0≤ε<1 their corresponding local g, r, and c are each within the multiplicative factors 1±ε, and all edge and vertex live memory fields are within additive δ≥0. A zero toll must remain zero under this hypothesis. Let E and E' be their optimal hard-deadline energies with the same erase-budget label. Then
```
(1−ε) E(M+δ,D) ≤ E'(M,D) ≤ (1+ε) E(M−δ,D).
```
Take E at a negative or infeasible cap as +infinity; the upper inequality is then vacuous. A feasible route in the new model at M is feasible at M+δ in the original; an original route at M−δ is feasible at M in the new. At identical clocks, every energy term is trapped between the multiplicative factors. Taking infima gives both sides with no exchange of minimization and time price. No bound is asserted under changing feasibility, objective weights outside the intervals, or merely marginal calibration.

The shifted capacities cannot in general be removed. For cap M=1 in an abstract two-route network, give a cheap edge occupancy 1 and cost 1/t+t, and a costly edge occupancy 1/2 and cost K/t+t. At D=1 the old optimum is 2, for any K≥1. Increase the cheap route's occupancy to 1+δ for arbitrarily small positive δ, keeping g, designated peak label's endpoints, toll and r otherwise unchanged. The new optimum is K+1. For devices where r=γm this example can instead change the cheap edge's r by a matching factor 1+δ, and still the only accessible edge has the same cost. Even excellent calibration does not make the exact hard-cap optimum Lipschitz at capacity thresholds.

## Boundary to prior geometry and verification

Thermodynamic length and optimal finite-time dissipation within linear response are already developed by [Sivak and Crooks](https://arxiv.org/abs/1201.4166); likewise the [Maas geometry for finite Markov chains](https://arxiv.org/abs/1102.5238) explicitly uses generator-dependent transport. They are precedents, not results derived from our graph. This package applies a square completion and a chart change to a declared action, adds a memory and erase filtration, and gives a calibration stability statement. It does not infer g, r, chemical potential, or an erase toll from endpoint information geometry, nor replace the richer resource frontier with one length.

With Lean 4.36.0/matching built mathlib and leanchecker, run `bash reproduce.sh`. Six Lean assertions check local price minorant/touch, action square, coordinate change, and calibration/feasibility inequalities. Integration, global route reasoning and parameter uncertainty are written mathematical arguments, not end-to-end Lean; the exact rational CPU test replays independent micromodels and the sharp discontinuity example. This is not measured hardware.
