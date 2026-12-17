# Quadratic readers still require coefficient one

Fixed starting commit: `fa76ca6b2f8dceac4d497c18bcf35fd5ef7f9e22`.
New independent branch: `research/phase2-quadratic-readout`.
This is the first milestone requested in the parent's NEXT_TASK; it is
archived before proceeding to higher polynomial degrees.

## New fact, excluded explanation, next question

**New:** in the original continuous source and one-Gaussian-read model,
allowing arbitrary message/query-dependent QUADRATIC readouts still costs

    b_quad(r^2,delta,sigma)=2 log2(1/r)+O(1),            (Q1)

uniformly for 0<=delta<=1 and sigma>=16r, as r decreases to zero. In
particular at delta=1, sigma=sqrt(r), the coefficient relative to
log2(1/epsilon), epsilon=r^2, is exactly 1. The restriction leaves the
encoder and action choices completely arbitrary. It imposes no grid,
shape, density-balance, bounded-coefficient or action-gap condition.

**Excluded:** adding one quadratic feature of the fresh observation is
sufficient to exploit a 7/8 address code. This extends the inherited
AFFINE obstruction; it is not merely another affine proof with different
notation. Arbitrarily large coefficients and state-dependent placement
near a quadratic vertex do not escape the actual-message capacity bound.

**Rethink:** how must reader complexity grow to use the missing memory?
For fixed finite query sets containing 0 and 1, the archived unrestricted
7/8 constructions and (Q1) give a strict reader-class separation under
the SAME information pattern. For the full continuum, unrestricted cost
is still only known to lie in [7/8,1]. We do not infer a general coefficient
1 from this restricted-reader theorem.

## 1. Precisely what is restricted

The source is X=(s,v,z) in [0,L]^2 times [0,1], L=ln 2, with probability
density exp(s+v) in [1,4]. Its normalization is inherited:
(exp(L)-1)^2 times 1=1. The encoder knows X exactly, caches one of N<=2^b
messages BEFORE the question t in [0,1] is revealed. The target is
T_t=z-t F_delta(s), F_delta(s)=s+delta exp(s). The original question fixes
delta=1; keeping 0<=delta<=1 makes the uniform boundary explicit.

Given the complete message, t, accuracy and allowed independent pre-read
seeds, choose ANY a in [0,1] and ANY finite real alpha,beta,gamma. Then
read exactly once:

    Y=v-a s+sigma Z,  Z~N(0,1), fresh and independent,
    answer=p(Y)=alpha+beta Y+gamma Y^2.                (Q2)

There is no bound on the coefficients. They can vary with precision and
seeds. They must be fixed before Y is seen. Clipping, Y-dependent branch
selection or Y-dependent coefficients are nonlinear extensions outside
this class. In particular we do NOT first clip a quadratic and then
apply a polynomial theorem. Constants and affine readers are included.
Any sample-dependent weights are part of the message budget.

Risk is sup_t E[(answer-T_t)^2]<=r^2, with expectation over the original
source and allowed randomness, not pointwise or minimax source risk.
We use only the two promised endpoint risks for the lower bound, but
never supply two reads to a decoder. Their policies are counterfactual
policies for the SAME pre-query cache. An encoder that knew t would be
a different experiment and would not satisfy this argument's premises.

## 2. Actual Gaussian risk, including the curvature term

Fix a state, message, query and pre-noise seeds. Put mu=v-a s and define
the Gaussian-smoothed polynomial

    q(x)=E[p(x+sigma Z)]
        =alpha+gamma sigma^2+beta x+gamma x^2.

The exact identities are

    E[p(mu+sigma Z)]=q(mu),
    E[(p(mu+sigma Z)-T)^2]
      =(q(mu)-T)^2+sigma^2 q'(mu)^2+2gamma^2 sigma^4.  (Q3)

`QuadraticGaussian.lean` uses the ACTUAL Mathlib Gaussian probability
measure, obtains the third and fourth moments from derivatives of its
proved moment-generating function, and integrates the quartic square.
No Gaussian moments or Hermite orthogonality are postulated as axioms.
The mean, derivative, full risk and its nonnegative-component lower
bounds are checked. The extra term is sigma^4 q''^2/2 since q''=2gamma.

At a quadratic vertex q'=0, the last term remains. For example if the
bias is also zero, risk/sigma^4=2gamma^2. More importantly, the capacity
argument below only needs the FIRST TWO nonnegative terms. Allowing every
state passing those necessary conditions can only enlarge a message cell.
We do not assume they are sufficient for low risk.

For endpoint i=0,1, write e_i=q_i(v-a_i s)-T_i and d_i=q_i'(v-a_i s).
The original risk promise and (Q3) imply

    E[e_i^2]<=r^2,  E[sigma^2 d_i^2]<=r^2.

Consequently Markov gives P(|e_i|>4r)<=1/16. If sigma>=16r,
P(|d_i|>1/4)<=16r^2/sigma^2<=1/16. The union of the four bad events
has probability <=1/4. Hence the good source/seed event

    |e_0|,|e_1|<=E=4r,  |d_0|,|d_1|<=1/4             (Q4)

has probability >=3/4. It is formed BEFORE fresh observation noise is
sampled. For randomized protocols combine the endpoint pre-read seeds
with their shared encoder randomness, condition for the per-message
capacity argument, then average. No particular seed is presumed to
inherit the original risk bound. Finite total risk and the nonnegative
identity justify the component expectations even with unbounded random
coefficients; no uniform coefficient bound is inserted.

## 3. The quadratic secant identity gives an actual cell capacity

For every quadratic q and real x,y,

    q(x)-q(y)=(x-y)(q'(x)+q'(y))/2.                   (Q5)

Thus if both endpoint slopes have absolute value <=1/4,
|q(x)-q(y)|<=|x-y|/4. There is no assumption about intermediate states
being assigned to the same message. This is why no convexity or interval
hypothesis on the encoder cell is needed.

Fix ONE actual complete message and the seeds, hence fixed q_0,q_1,a_0,a_1.
Fix any v in [0,L]. Consider ANY two good points (s,z),(s',z') in this
v-slice. The two sensor mean differences are |a_i(s-s')|<=|s-s'|.
By (Q4)-(Q5), each smoothed prediction changes by at most |s-s'|/4.
Subtracting the two endpoint errors yields

    |U(s)|<=2E, U(s)=q_0(v-a_0 s)-q_1(v-a_1 s)-F_delta(s).

The inherited true F_delta expansion |s-s'|<=|F_delta(s)-F_delta(s')|
holds uniformly for delta>=0. Therefore

    |s-s'| <= |s-s'|/2 + |U(s)-U(s')|
            <= |s-s'|/2+4E,
    |s-s'| <=8E.                                    (Q6)

The t=0 error band and its prediction change then give

    |z-z'| <=2E+|s-s'|/4 <=4E.                       (Q7)

These pairwise bounds apply to EVERY pair of actual good points, however
irregular or disconnected the assigned message cell may be. Even after
discarding the assignment and keeping ALL points satisfying (Q4), its s
projection has diameter <=8E and its z projection diameter <=4E. Its
actual two-dimensional Lebesgue area is at most

    32E^2=512r^2.                                   (Q8)

`good_area` proves this using projection sets and actual product Lebesgue
measure. `good_slab_volume` proves the actual three-dimensional volume
bound after integrating v in [0,L], including measurability of the
polynomial/exponential good set. This is not a bound on a measure-zero
axis or on an empirical point cloud. Compared with a sharper fibrewise
z-band calculation, the projection rectangle loses a harmless factor 2
and makes the formal source-capacity step especially direct.

The original source density is at most 4, also checked. One complete
message therefore covers at most

    4 L * 512r^2 = 2048 L r^2                        (Q9)

of the good-event probability. This bound is uniform in its actions,
coefficients, encoder geometry and seeds. Summing messages and averaging
seeds gives

    3/4 <= N * 2048 L r^2,
    N >= 3/(8192 L r^2).                             (Q10)

Every action degeneracy is included, notably a_0=a_1, a_i=0 or 1, and
action differences tending to zero faster than any power of r. There
is no division by an action gap. There is no comparison of disjoint
messages using a decoder that secretly knows the source point.

## 4. Matching upper bound, through the original one-read interface

Let Delta=r/2 and cache the nearest-grid integers for z and F_delta(s):

    k(x)=floor(x/Delta+1/2), x_q=Delta k(x).

`nearest_quantization` proves |x_q-x|<=Delta/2 for all real inputs,
including boundary cases. For every real t in [0,1], return the constant
quadratic alpha=z_q-t F_q, beta=gamma=0. Choose any admissible action and
perform the one allowed read; the readout can ignore its value. The
pointwise error is <=r/2, so risk is <=r^2/4 regardless of sigma. There
are at most (ceil(2/r)+2)(ceil(6/r)+2)=O(r^-2) messages since z in [0,1]
and F_delta(s) in [0,3]. These are finite fixed-length indices, not exact
real numbers stored without a bit charge. The decoder uses the true t.

`check_quadratic.py` implements encode -> reveal t -> choose action and
polynomial -> ONE observe -> evaluate, with a sensor-call counter. The
all-source/all-real-query assertion follows from the quantizer bound,
not the finite test queries. At sigma=sqrt(r), sigma>=16r for r<=1/256;
(Q10) and this construction prove the exact leading coefficient 1.

## 5. Attempts at counterexamples and what they teach

- **Large gamma, a near vertex:** the checked exact risk exposes
  2gamma^2 sigma^4 even at zero bias and slope. The capacity proof remains
  uniform in gamma and does not rely on excluding such cells by fiat.
- **Only a tiny well-chosen state cluster:** the proof bounds actual good
  probability per message and sums under the original density. A cluster
  with negligible mass is not a substitute for the >=3/4 good source mass.
- **Holes, unequal density, disconnected cells:** (Q5)-(Q7) compare any
  two good states; the continuous projection-area bound survives all of
  these. No occupancy or positive minimum-density assumption is used.
- **Equal or nearly equal actions:** direct tests include both; (Q6) uses
  only |a_i|<=1. No action-gap singularity occurs.
- **Read Y, then choose coefficients or clip:** this leaves the specified
  polynomial-reader class. It is not a counterexample to (Q1).

A fixed-degree generalization requires additional work: endpoint-small
slopes no longer force a single global secant bound for a cubic. The
quadratic milestone is published first. Higher-degree claims, numerical
evidence and actually checked kernels are separated in subsequent notes.

## 6. What remains outside the formal theorem

The actual Gaussian moments/risk and the actual two-/three-dimensional
Lebesgue capacity are kernel checked. The complete encoder/seed model,
Markov event construction, domination of the original source law by its
bounded density, finite-message summation and asymptotic bit statement
are written assembly, not yet one end-to-end Lean operational theorem.
The compiler's successful axiom output and exact scope appear in
VERIFICATION.md. No result containing sorryAx or an unexecuted statement
is called machine-checked. The unrestricted [7/8,1] continuum problem,
nonpolynomial readers and host neural-network guarantees remain open here.
