# The actual three-query cache fails the fourth query, for every one-read decoder

## New knowledge, excluded explanation, next question

New: for the precise tau=1/2 cache at baseline 5396999, the fourth-query
risk is at least c sigma^2 for an absolute c>0, for all sufficiently small
r on sigma=sqrt(r). This holds for EVERY measurable one-read decoder and
EVERY message-dependent action in [0,1], including independent randomization.
Thus risk/r^2 diverges at least as c/r. This is a written operational proof
with the kernel-checked ingredients listed in VERIFICATION.md.

Excluded: a better nonlinear reader, different choice of the single action,
or global reusable weight block can rescue this particular unchanged cache.
The argument uses a fixed positive amount of source probability, not an
isolated state pair or the infinite dense alias group.

Next: distinguish what new state bits or an extra independent observation
can repair, then investigate encoders that do not possess these exact
translations. This does NOT prove the unrestricted four-query conjecture,
raise the all-code 7/8 lower bound, or assert a continuum limit.

## 1. Exact inherited model and cache

L=ln 2; s,v lie in [0,L], z in [0,1], density rho(s,v,z)=exp(s+v) in
[1,4]. F(s)=s+exp(s), target T_t=z-t F(s). The exact-state encoder sends
one fixed-length cache before t is known. Afterwards the decoder selects
one a=a(M,t,seed) in [0,1], gets Y=v-a s+sigma Z with fresh independent
standard Gaussian Z, and returns any measurable function. Risk is
sup_t E[(output-T_t)^2], not E sup_t. Independent seeds contain no source
information; condition on them below and average at the end.

Keep the old tau=1/2 construction literally. Put

    sigma=sqrt(r), h=sqrt(sigma)/2,
    U=sqrt(2 ln(128/r^2)), H=4(sigma+r)+12 sigma U,
    K=ceil(8H/r), Delta=H/K,
    s0=h floor(s/h), c=1+exp(s0), W=z-c v,
    A=z/2, B=(z-F(s))/2.

The cache contains the anchor index, a sigma-step midpoint quantization
of W, floor(A/Delta) mod K, and floor(B/Delta) mod K. Use Euclidean floor
and nonnegative integer residues, including for negative B. On the small-r
range below, h<L, so this is exactly the baseline min(L,sqrt(sigma/4))
anchor, not a modified encoder. No question is available at encoding.

Let N=ceil(H/sigma). It suffices that

    h<=L/2,     H N<=h/4.                                  (1)

These hold eventually: H=O(sigma sqrt(log(1/r))), N=O(sqrt(log(1/r))),
so HN/h=O(r^(1/4) log(1/r))->0. Also H>=sigma and

    sigma/2 <= H/N <= sigma.                               (2)

All constants below are independent of r, action, cache message and seed.
Fixed multiplicative changes of the guard or finer residue quantization
with the same period do not defeat the argument: only (1),(2), the common
period, and the stated tangent remainder bound are used.

## 2. Choose an alias for the action, rather than a decoding rule

Fix the fourth question u=sqrt(2)-1, the independent seeds and one message.
Dirichlet approximation supplies integers 1<=q<=N, 0<=p<=q, such that

    |p-a q|<=1/N.                                          (3)

Choose the lexicographically first suitable pair; there are finitely many
possibilities, so the choice is measurable as a function of a. Lean checks
(3) by invoking Mathlib's actual Dirichlet theorem and proving the numerator
range; this is not a hypothesis about an oracle.

For the SAME integers, quadratic irrationality gives

    |p-u q|>=1/(4q)>=1/(4N).                               (4)

Indeed (p+q)^2-2q^2 is a nonzero integer. Factoring it gives
(p-uq)(p+(sqrt(2)+1)q), whose second factor is positive and at most 4q.
The exact quantitative bound (4), including nonzero integer norm, is checked
in Lean. No irrational-rotation asymptotic or empirical fit is used.

## 3. A fixed positive mass of feasible states

Use all full anchor cells j=0,...,floor(L/h)-1. Define S by

    jh <= s < (j+1)h-2HN,
    L/4 <= v <= L/2,       1/4 <= z <= 1/2.

Each s interval has length at least h/2 by (1), and the full cells cover
length at least L-h>=L/2. Thus Lebesgue s-length is at least L/4, and

    Pr(source in S)>=L^2/64.                               (5)

The set may depend on precision through the anchor partition, but its
mass lower bound is fixed. It is never replaced by a finite state source.
Boundary faces can be discarded; they have zero source probability.

For x=(s,v,z) in S, use p,q selected from its message and define

    F(s')=F(s)+2Hq,
    z'=z+2Hp,             v'=v+2Hp/c.                      (6)

The continuous strictly increasing F has a unique such s' with
s<=s'<=s+2Hq, because F expands distances by at least one. Hence s' remains
in the same anchor cell. Also z'<=1/2+2HN<1 and v'<=L/2+HN<L, so x'
is in the original compact source. There is no unbounded extension of the
source and no extra action-gap assumption.

Crucially, the ENTIRE cache is unchanged:

* the anchor and c are unchanged;
* z'-c v'=z-c v, so the W quantizer is unchanged exactly;
* A'=A+Hp and B'=B+H(p-q), so both signed floor residues are unchanged.

These are exact equalities, not claims that two messages are close. Lean
checks the real floor/residue translation and W/target/sensor identities.
Therefore the action and decoder at x and x' really are the same.

## 4. Answers separate while Gaussian laws overlap

The target difference is exactly

    T_u(x')-T_u(x)=2H(p-uq).

By (2),(4), its magnitude is at least sigma/4.
For the mean observation difference, write the actual Taylor remainder
R(s)=F(s)-F(s0)-c(s-s0). The inherited exponential bound gives
|R(s)|,|R(s')|<=2h^2, so |R(s')-R(s)|<=4h^2=sigma. Direct substitution gives

    mu'-mu = [2H(p-aq)+a(R(s')-R(s))]/c.

Since c>=2, (2),(3) and 0<=a<=1 imply |mu'-mu|<=3sigma/2<=2sigma.
The Lean proof checks this using the actual exponential remainder, not a
replacement discrete sensor or an assumed target difference.

Let g be the common readout for this message, and let R_x be its conditional
squared risk. On I=[mu-sigma,mu+sigma], both Gaussian densities are at least
exp(-9/2)/(sqrt(2pi) sigma). Thus their overlap integral is at least

    kappa=2 exp(-9/2)/sqrt(2pi)>0.

The pointwise squared-loss inequality
(g-T)^2+(g-T')^2 >= (T'-T)^2/2 then gives

    R_x+R_x' >= kappa sigma^2/32.                           (7)

The actual Gaussian density lower bound and weighted squared-loss inequality
are kernel checked. Integration over I and the overlap statement are
written analytic steps, explicitly not claimed as a full Lean theorem.

## 5. Integrate without overcounting paired states

For fixed message/seed, (6) is an injective smooth transformation on its
source subset. Its Jacobian is F'(s)/F'(s') in [2/3,3/2], because
2<=F'<=3 on [0,L]. Its other two coordinates are translations. Images of
DIFFERENT messages are disjoint, since each image retains its message.
Thus all piecewise mappings together are injective; no multiplicity factor
proportional to the number of messages or rational approximants is lost.
Finite message partitions and finite p,q choices ensure measurability.

Using rho in [1,4] and Jacobian>=2/3 gives the conservative change-of-variables
bound

    integral_S R_x' dP(x) <=6 integral_all R_y dP(y).

The same integral of R_x is at most the total risk. Integrating (7), then
using (5), therefore proves

    Risk_u >= c_* sigma^2,
    c_* = kappa L^2/14336 >0.                              (8)

The transformations are constructed separately for every fixed independent
seed, so (8) survives averaging, with no assumption that a good seed exists.
Fubini/change of variables for these continuous sets and the complete
operational assembly remain written. The algebra that turns the two
integrated inequalities into (8) is checked in Lean.

On sigma=sqrt(r), (8) says Risk_u/r^2>=c_*/r -> infinity. It applies to
all measurable new readers and single-action policies for this fixed cache,
including clipped, neural, modular, search-based and randomized readers.
It is a cache-specific information obstruction, not a positive noise floor
for the original exact-state model (which can store the two targets).

## 6. What the original route got wrong and what replaces it

The infinite alias group being dense did not account for the compact source,
anchor or W cell. The replacement uses only q<=ceil(H/sigma), whose actual
state displacements are at most O(sigma log(1/r)), much smaller than the
old anchor width O(sqrt(sigma)). It preserves W exactly. Selecting p/q for
the chosen action works even when a is rational, irrational, zero, one,
or chosen specifically to evade the fourth target. The quadratic query
keeps the ANSWERS separated for every selected approximant.

This closes the first milestone for the specified cache. It supplies no
message-preserving map for an arbitrary encoder; transferring (8) to all
encoders without a new argument would be invalid.
