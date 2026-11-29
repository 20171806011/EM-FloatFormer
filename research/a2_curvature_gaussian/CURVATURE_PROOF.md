# A2 with vanishing curvature: uniform written proof

Baseline: `97017ee62ab93e4910fa0b2fc934fc60224d752f`, from the remote
`research/phase2-noisy-index` on 2026-11-29 UTC. The original definitions and
proof are in `../late_query_cache/PHASE2_FIBERS.md`. This is a research note,
not a paper. Kernel coverage is separately itemized in `VERIFICATION.md`.

## 1. Model and exact quantifiers

Let x,y,z be independent uniform [0,1], s=ln(1+x), v=ln(1+y), L=ln 2.
The state domain is [0,L]^2 × [0,1], with density exp(s+v) between 1 and 4
relative to ds dv dz. The encoder knows the exact state and the public
parameters (epsilon,delta). It sends one common, fixed-length message with
at most 2^b values **before** learning t. The question and action spaces
are both the full interval [0,1]. After receiving (M,t), the receiver chooses
one action a(M,t), obtains exactly one scalar O_a=v-a s, and estimates
T_t=z-t F_delta(s), F_delta(s)=s+delta exp(s). All maps may be arbitrary
measurable maps. No continuity, connected cells, positive action separation,
or prescribed grid of actions is assumed. The requirement is

    sup_{t in [0,1]} E[(estimate_t - T_t)^2] <= epsilon.

This is a supremum of separate expectations, not E[sup_t error_t^2]. A
single message must work for all t; separate hypothetical endpoint tests in
the converse do not grant the actual receiver two measurements. b below is
b_act, not the pre-question-action or question-known-at-encoding quantity.
Independent public/private randomness is allowed without changing the bounds:
condition on all source-independent seeds in the converse.

There are absolute C<infinity and r0>0 such that **simultaneously** for all
0<r<=r0 and 0<=delta<=1, with epsilon=r^2,

    |b(epsilon,delta) - [log2(1/r) + (1/2)log2(1+delta/r)]| <= C.       (1)

Thus delta may be any function of r, including zero, oscillatory paths and
paths crossing delta=r. The O(1) is not the F-dependent constant of the old
fixed-curvature dichotomy. Integer rounding of fixed-length bits changes it
by at most one. We establish (1) as a written continuous theorem; we do not
claim the full all-code theorem has been checked by Lean.

## 2. Attempts to falsify the claim

* delta=0: F(s)=s and quantizing z-v suffices, with a=t. The independent z
  direction requires order 1/r messages. Formula (1) gives precisely this.
* delta=c r with c bounded: only a bounded number of anchors is needed;
  the extra term is bounded. Using the fixed nonaffine 3/4 slope uniformly
  would be false, although every delta(r)>0 is individually nonaffine.
* delta much smaller than r: ignoring the small curvature costs only a
  controlled target error; there is no negative curvature-bit correction.
  Replacing log(1+delta/r) by log(delta/r) is invalid here and undefined at 0.
* Identical endpoint actions and arbitrarily small unequal gaps are treated
  separately below. The latter proof is uniform for every D>0, with no
  lower bound on D and no discretization of the continuous source.
* If the action must be chosen before t, the equal-action argument instead
  gives b_pre=2 log2(1/r)+O(1), uniformly in delta. If the question is known
  to the encoder, direct scalar target coding gives log2(1/r)+O(1). These
  are protocol changes, not counterexamples to (1).
* A singleton state domain, a source supported on a curve, an encoder that
  only sees a noisy state, or a receiver allowed to accumulate unlimited
  measurements would also change the theorem. None is inherited from A2.

No counterexample to (1) under the inherited model was found. The proof
below, not finite sampling, is the basis for accepting it.

## 3. Uniform upper bound and actual decoder

For delta>0 set h=min(L,sqrt(r/(4 delta))); for delta=0 take h=L. Set
s0=h floor(s/h) and c=1+delta exp(s0). These choices give 0<=s0<=s<=L,
1<=c<=3 and |s-s0|<=h<=L<1. Quantize

    W=z-c v in [-3L,1]

by intervals of length at most r, with midpoint Wq. Broadcast the s0 index
and Wq index. There are at most

    (2+2 L sqrt(delta/r)) * (1+(1+3L)/r)                            (2)

messages. Endpoint conventions: the final interval is closed on the right;
floor(s/h) may produce an additional anchor at s=L. Bound (2) covers it.
For every t choose a=t and output

    Wq + c O_t + t[c s0-F_delta(s0)].                              (3)

The signed error is exactly

    (Wq-W) + t delta[exp(s)-exp(s0)-exp(s0)(s-s0)].                 (4)

For |u|<=1, |exp(u)-1-u|<=u^2. Multiplying by exp(s0)<=2 bounds the
second term in (4) by 2 delta h^2<=r/2. Quantization contributes at most
r/2. Hence |error_t|<=r for every state and every real t in [0,1]
simultaneously. Finally 1+sqrt(q)<=sqrt(2)*sqrt(1+q) shows that (2) is at
most C/r * sqrt(1+delta/r), with a constant independent of delta,r.
`Curvature.lean` proves the exact error identity and actual exponential
remainder bound, as well as their continuum-t combination.

## 4. All-code lower bound with constants uniform in delta

Let q=2r. Markov plus the union bound makes both endpoint errors <=q on a
set of probability at least 1/2. Fix a message, let a,b be its actions for
t=0,1 and f,g the two measurable answer functions. Discarding the encoder
cell only enlarges the successful region. The two z intervals have total
intersection length <=2q, and existence requires

    |f(v-a s)-g(v-b s)-F_delta(s)| <= 2q.                          (5)

If mu is the Lebesgue area of (5) in [0,L]^2, the message's probability is
at most 8q mu, since the source density is <=4. Always mu<=L^2.

### Equal actions (also all pre-question protocols)

When a=b, use coordinates (s,k=v-a s), with determinant one. F'_delta>=1,
so (5) restricts s at fixed k to a set of diameter <=4q; k lies in [-L,L].
Thus mu<=8Lq. No curvature division occurs, including delta=0.
The pairwise diameter and its Lebesgue outer-measure conversion are checked
in Lean. If the action is always pre-question, every message has this
bound, so 2^b>=c/r^2. Quantizing z and s at O(r) attains the converse.

### Unequal actions: uniform Fourier estimate

This part is written analysis, not a Lean-checked Fourier theorem.
Let d=b-a !=0, D=|d|, k=v-a s, ell=v-b s. The absolute determinant is D,
s=(k-ell)/d and k,ell lie in [-L,L]. Enlarge the support to that square
intersected with 0<=(k-ell)/d<=L. The normalized convolution kernel is

    K_{lambda,d}(w)=D^{-1} 1_[0,L](w/d) exp(-i lambda F_delta(w/d)).

Its Fourier transform (unnormalized frequency convention) is

    Khat(xi)= integral_0^L exp[-i(lambda F_delta(s)+xi d s)] ds.     (6)

Both signs of d give (6), because the negative sign reverses endpoints.
For delta>0 and lambda!=0, the phase has second derivative lambda delta
exp(s), with constant sign and magnitude at least |lambda| delta.
Writing kappa=|lambda| delta, the region |phase'|<=sqrt(kappa) is an
interval of length <=2/sqrt(kappa). On each of at most two remaining
intervals, integration by parts gives <=3/sqrt(kappa): two boundary
terms and total variation <=1/sqrt(kappa), since phase' is monotone and
has constant sign there. Therefore

    sup_xi |Khat(xi)| <= 8/sqrt(delta |lambda|).                   (7)

There is no d in this bound. Plancherel's convolution multiplier estimate
applied to the two unit-modulus decoder phases supported in [-L,L] gives

    |I(lambda)| <= 16 L / sqrt(delta |lambda|),                   (8)

where I is the normalized double integral of exp(i lambda[f-g-F_delta]).
The arbitrary measurable decoder functions enter only via their L2 norms.

Use 1_{|u|<=2q} <= exp(1/2) exp(-u^2/(8q^2)) and the identity

    exp(-u^2/(8q^2)) = sqrt(2/pi) q *
         integral_R exp(-2q^2 lambda^2) exp(i lambda u) d lambda.

Fubini is valid: the normalized strip has finite measure and the frequency
weight is integrable. Inserting (8) and scaling w=q lambda yields

    mu <= C_L sqrt(q/delta),
    C_L=80 exp(1/2) L sqrt(2/pi),                                 (9)

using integral_R exp(-2w^2)|w|^{-1/2}dw<=5. This last estimate follows by
splitting at |w|=1: the near-zero part is <=4 and the two tails total <1.
Together with the trivial area bound, (9) says

    mu <= C min(1,sqrt(q/delta)).                                (10)

The equal-action case also satisfies (10) for q<=1, delta<=1, since
q<=sqrt(q/delta). At delta=0 use only mu<=L^2. For q>0, delta>=0,
min(1,sqrt(q/delta)) (interpreted as 1 at delta=0) is within sqrt(2) of
sqrt(q/(q+delta)). Therefore every message covers at most

    C q / sqrt(1+delta/q)

probability of simultaneous success. Sum over at most 2^b messages and use
total good mass >=1/2. Replacing q by 2r only changes constants. This proves
2^b >= c/r * sqrt(1+delta/r), completing (1). Conditioning on independent
random seeds leaves all constants unchanged and hence also covers random
encoders, selectors and decoders.

### Elementary geometric cross-check, without Fourier cancellation

Four simultaneous hits imply

    delta (dk/D)(dell/D) <= 8q,
    dk <= 8q D^2/(delta dell),                                   (11)

for dk>=0, dell>0, D>0. The affine part of F cancels exactly; its exponential
mixed difference is at least delta times the product of the displacements.
`mixed_lower` and `endpoint_diameter` prove (11) over real numbers for any
D>0. Combined with the strip restriction dk<=L D, the old pair-incidence
argument gives a square-root logarithmic loss with r/delta in place of r.
It independently supports the exponent but cannot justify the O(1)
remainder. Claiming that the checked four-corner lemma alone proves (1)
would omit the essential analytic step (7)--(9).

## 5. The requested slope and precision paths

If delta=epsilon^(1/4)=sqrt(r), then

    log2(1/r) + 1/2 log2(1+delta/r)
      = (5/8) log2(1/epsilon) + 1/2 log2(1+epsilon^(1/4)).         (12)

The final term tends to zero and is bounded between 0 and 1/2 for
0<epsilon<=1. Dividing the O(1) remainder by log2(1/epsilon) gives the
claimed 5/8 slope. The exact logarithmic identity is checked in Lean by
putting epsilon=u^8, r=u^4, delta=u^2, u>0; base conversion divides by
ln 2. The limiting operational statement still uses the written theorem.
More generally delta=epsilon^alpha for alpha>=0 has slope
1/2 + max(1/4-alpha/2,0). At alpha=1/2 (delta=r) it is exactly 1/2;
at alpha=0 it is 3/4. The curve is continuous at the transition.

## 6. Relation to previous work and actual recordings

A1's graph and matrix results are located in `PHASE2_NOISY_INDEX.md` and
`PHASE2_MATRICES.md`; their Gaussian noise model is not silently substituted
for A2. Prior Lean receipts are `PHASE2_VERIFICATION.md`, and their original
entry point is `check_phase2.sh`. The 4B/9B/27B real-recording and active
window results are indexed in this directory's `README.md`. They were read
for continuity; no GPU training or real-I/Q replay was performed in this
mathematical stage. Finite source checks below validate the constructed
codec only. They do not replace a continuous lower bound.
