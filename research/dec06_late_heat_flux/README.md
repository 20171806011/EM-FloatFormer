# A cache can get the temperature right and the boundary flux wrong

A one-dimensional steady nonlinear heat example separates two late questions:
“What is the temperature?” and “What leaves the right boundary?” In the
manufactured benchmark, mesh refinement drives both the cached temperature
error and the weak residual norm to zero, yet the uncorrected boundary
reaction is wrong by **1/4** on every mesh. A residual test weighted for the
boundary question repairs it exactly, without solving for the whole field.

This is a standalone synthetic transfer test for the EM-FloatFormer
question of what must be retained for a late query. It does not use
any student's solver or coursework data and makes no timing or energy claim.

## Counterexample

Take x in [0,1], k(T)=T>0 and set w=T²/2. The steady problem
-(T T')'=1 becomes -w''=1, with endpoint potentials 2 and 5/2.
The manufactured solution is w=2+x-x²/2.
With outward normal +1, the outward flux is **q=-w'(1)=0**.
This transformation is standard; see the [Kirchhoff steady-conduction
reference](https://doi.org/10.1016/S0735-1933(01)00257-3).

On n>=3 uniform P1 elements with h=1/n, the nodal interpolant w_h
solves the exact-load Galerkin equations at the interior nodes.
The exact outward reaction is f_n-(K w_h)_n, where f_n=h/2.
Now use a cache w_c that changes only node n-1 by a*h, with a=1/4.
Then ||w_c-w_h||_infinity=a*h and
||sqrt(2 w_c)-sqrt(2 w_h)||_infinity <= a*h/2 because both potentials
are >=2. The bound is relative to the discrete reference; interpolation
error in w is O(h²), so the continuous temperature still converges.
The error has slopes +a and -a on the last two elements and zero
elsewhere. Thus the interior weak residual in the dual norm induced by
||v'||_2 is exactly a*sqrt(2h) on the P1 test space: the residual is
the negative stiffness pairing with w_c-w_h, and that error itself is an
admissible zero-endpoint test. Nevertheless the uncorrected right boundary
reaction f_n-(K w_c)_n differs from the reference reaction by +a.

| Elements | Temperature error bound vs discrete reference | Weak residual dual norm | Uncorrected right reaction error |
|---:|---:|---:|---:|
| 8 | 0.015625 | 0.125 | 0.25 |
| 128 | 0.00097656 | 0.03125 | 0.25 |
| 2048 | 0.00006104 | 0.0078125 | 0.25 |

## The correction and the sufficient statistic

The linear lift l=x is zero at the left endpoint and one at the right.
For r=f-Kw_c, the corrected right flux is
r_n + sum(interior i) l_i r_i = l^T r. In the example, the two interior
perturbed residual entries are +a at n-2 and -2a at n-1 (the right
residual is +a). Their lift-weighted sum is -a. The correction is exact
for **any** w_c with the prescribed endpoint potentials, since
integral(l' w_c') = w_c(1)-w_c(0) and l^T f = integral(x f(x)).
The right flux is therefore just that source moment minus the endpoint
potential difference. It does not require recomputing the full state.

More generally, for -(A(x)w')'=f with known positive A bounded above and
away from zero, use the harmonic lift

    l(x) = integral_0^x 1/A(s) ds / R,    R = integral_0^1 1/A(s) ds.

The right flux is integral(l f) minus (w(1)-w(0))/R, by integration by
parts and A*l'=1/R. In a P1 discretization the analogous discrete
harmonic lift, with exact assembled loads, gives the discrete reaction.
This is specific to a known *steady* operator and prescribed temperatures;
adding transient storage or changing the operator changes the statistic.

It is not enough to remember the **total heat input**. For A=1 and the
same endpoints, place source density 2 on the left half, or on the
right half, zero elsewhere. Both total sources are 1, but the first
moments are 1/4 and 3/4, yielding opposite right fluxes −1/4 and +1/4.
If the source cannot be re-read and only its total is saved, any common
right-flux estimate has worst-case absolute error at least 1/4 on that
pair. The source moment distinguishes the two cases. This is a query
specific sufficiency result, not an optimal bit-rate claim for arbitrary
sources or temperatures.

## Verification

    LEAN=/path/to/lean ./verify.sh

Python standard library uses exact rational stiffness and load arithmetic,
including five mesh levels, 234 additional mesh/amplitude cases and the
equal-total source canary. Lean 4.19.0 at trust zero checks five scaled
integer identities for the perturbation, reaction correction and energy
algebra. The continuum transform, dual norm and harmonic lift arguments
are written proofs, not Lean formalizations. The written derivation
distinguishes pointwise constitutive flux from the load-corrected discrete
reaction; neither one is silently substituted for the other.
