# Joint cache/reader redesign: a continuous, family-specific frontier

Baseline 26ad918a6271e9748bd0c623c00ce19a00f9e77a. This first milestone
was independently published at d990eb376e45fe096c40c8fbcaa8180dea787523.
It changes the cache as well as the reader, counts every new label and
proves a matching frontier WITHIN its stated family. Its proof alone
is not an arbitrary-encoder converse. The subsequent, independent
UNIVERSAL_DEGREE.md removes that restriction and matches this family's
untagged frontier. Both scopes are retained explicitly.

## Model and budgets

Keep the original density exp(s+v) on [0,L]^2 x [0,1], L=ln 2,
F(s)=s+exp(s), T_t=z-tF(s), t in {0,1/2,1}. Exact-state encoding occurs
before t. One complete finite message M and the revealed t determine ONE
action a in [0,1] and all real polynomial coefficients before the single
Y=v-as+sigma Z is seen. Z is fresh standard Gaussian, independent of the
source and permitted pre-read seeds. Risk is max_t E[(p_(M,t)(Y)-T_t)^2],
averaged over the original continuous source, Gaussian and permitted seeds.
Set r=sqrt(epsilon), sigma=sqrt(r). Count ALL source-dependent information,
including any source-dependent weights, in log2 N. Globally specified real
constants and the deterministic coefficient algorithm are not a second
source channel. Degree is a uniform maximum, not expected runtime.

The endpoint requested is log2 N <= (7/8+o(1)) log2(1/epsilon).
No result at a strictly larger leading budget is presented as answering it.

## 1. A redesigned family, including counted orbit cuts

For the uniform counting statement fix tau0=2^-12. Choose coarse precision
sigma <= tau <= tau0 and block
width B in [h,1], where h=sqrt(tau/4). Put

    U=sqrt(2ln(128/r^2)), H=4(tau+r)+12sigma U,
    K=ceil(8H/r), Delta=H/K.

Cache the full tuple:

1. j=floor(s/h), s0=jh, c=1+exp(s0);
2. the tau-step midpoint index of W=z-cv (origin -3L);
3. floor((z/2)/Delta) mod K;
4. floor(((z-F(s))/2)/Delta) mod K;
5. ell=floor(z/B).

All floors are signed floors and residues are nonnegative. If B=1,
ell can be omitted except for the measure-zero endpoint convention.
Unlike the previous fixed cache, the anchor, W precision and period change
with tau, and the fifth label may split its long aliases. No label is free.

The actual number of nonempty messages, for the power-law parameters below,
is Theta(H^2/(h tau B r^2)), not merely an alphabet-size upper bound. The
upper count follows from finite coordinate ranges. For the lower count,
use complete anchor intervals in a fixed interior s-interval, complete W
bins in [-1/4,-1/8], and complete z blocks in [1/4,1/2]. These produce
Theta(1/(h tau B)) combinations (if a parameter stays constant, absorb
its finite count in the constants and choose an interior block portion).
Eventually h/H and B/H tend to infinity when the exponent a>0. In each
anchor/block combination the A=z/2 range contains a full H-period; for
any A residue choose an open fine interval of z. Since F'>=2, varying s
across the anchor moves (z-F(s))/2 by at least h, and realizes every B
residue on an open interval. Each pair of residues therefore has a
positive-volume preimage in (s,W,z). With v=(z-W)/c, these interior choices
remain in the original source and have positive density. This proves the
product lower count. Constants can handle a=0 by fixing tau and B small
enough to contain full periods; a=0,b=0 has the ordinary coefficient 1
and does not depend on a sharp family count for the endpoint argument.

## 2. Full-Gaussian upper bound with a message-dependent center

The old tangent estimate now has |e_t|<=tau: midpoint W error is <=tau/2
and the exponential tangent remainder is <=h^2=tau/4. Read a=t once.
The three quantized targets q have error <=r/4 and lie in known lattices
of period P=2H,H,2H. The coarse answer A+cY satisfies

    |A+cY-q| <= tau+3sigma|Z|+r/4 < H/4 on |Z|<=U.

Use the exact finite cosine-kernel trigonometric residual from the baseline,
with J the least positive integer satisfying

    2H(2J+1)2^(-J) <= r/16.

Its uncut output f has good-event target error <=5r/16, and everywhere

    |f-T_t| <= tau+H+3sigma|Z|.

The bad-event risk is at most

    [4(tau+H)^2+36sigma^2(U+1)] r^2/128 <= r^2/16,

provided U>=1,H<=1. Indeed tau<=H/4 and sigma<=H/(12U) make the bracket
at most (27/4)H^2 <8. Hence E(f-T_t)^2<=41r^2/256 uniformly in the state.
This accounts for the WHOLE Gaussian tail without clipping the output.

Let zc=(ell+1/2)B, Wq the cached midpoint, and choose the public/message-
determined center

    yc=(zc-Wq)/c-t s0.

The true mean mu=v-ts obeys

    |mu-yc| <= B/4+tau/4+h =: M <=2B.                 (J1)

This is why the fifth label can shorten the polynomial's working range.
The center is selected before Y; it does not depend on unrecorded state.
Write the finite trig reader as a linear term plus exponentials in Y-yc.
All frequencies are <=Omega=6pi J/H and the amplitude sum is <=2HJ.
Replace each exponential by its degree n-1 Taylor polynomial. The real-line
integral remainder and shifted Gaussian moments give the GLOBAL L2 bound

    ||exp(i lambda X)-Taylor_(n-1)(i lambda X)||_2
       <= [3 Omega(M+sigma sqrt(2n))/n]^n, X=Y-yc.

A constant multiple of

    n >= Omega M + sigma^2 Omega^2 + log((1+2HJ)/r)     (J2)

makes the bracket <=1/2 and the total approximation error <=r/16.
Conjugate pairing gives an actual real polynomial in Y. Its full risk is
<=21r^2/64. There is no clipping, branching after Y, extra read, or extra
sample-dependent coefficient. This is an explicit new encoder/reader,
with all fine digits and the block counted in M.

The baseline proves the kernel/Taylor ingredients in writing and checks
core Gaussian lemmas. Here the changed center, coarse scale and tail
arithmetic are checked separately. The global analytic assembly remains
written, not silently promoted to an end-to-end Lean theorem.

## 3. Matching degree lower bound for THIS whole family

The new block label is essential: the previous uncut orbit proof cannot
be copied as if that label did not exist. Fix s,W, a residue phase, a
block ell and an independent pre-read seed. Translations

    z -> z+2H k, v -> v+2H k/c

preserve the COMPLETE tuple only while they remain inside that same block.
For any chosen action, sensor mean differences are (z'-z)/c. The baseline
Gaussian projection and polynomial root argument apply within this block:
if |q(mu)-z|<=H/4 and |q'(mu)|<=1/4, at most d good points occur on each
such phase orbit, for a reader of uniform degree <=d, d>=1.

Use the same genuine positive-volume box 0<=s<=L, -1/4<=W<=0,
1/4<=z<=3/4. Its transformed density lies in [1/3,2]. Risk <=r^2 implies
bad source/seed mass <=16r^2/H^2+16r^2/sigma^2 <=32r. For sufficiently
small r, good mass in this box is >=L/48. There are at most 3/B intersecting
z blocks (B<=1). Half-open phase decomposition, now separately in EACH
block, bounds the good source mass by

    (3/B) L H d.

Therefore EVERY action/coefficient policy for this specified cache obeys

    d >= B/(144H).                                    (J3)

The argument uses the actual assigned continuous source, one common query
t=0, all block labels, and integrates independent seeds after the pointwise
count. It does not assert this orbit invariant for a different encoder.

## 4. Exponent law and the fixed-budget endpoint

For fixed 0<a<=1/2 and 0<=b<=a/2, choose tau with exponent a in r and
B=r^b (for a=1/2 take tau=sigma; otherwise tau=r^a once small). Then
h has exponent a/2, H=r^(a+o(1)), and the actual message count and minimum
degree for this cache have exponents

    beta = lim log2 N/log2(1/epsilon) = 1-a/4+b/2,
    gamma = lim log D/log(1/epsilon) = (a-b)/2.         (J4)

The first is a two-sided NONEMPTY message count. The second follows from
the matching power exponents of (J2) and (J3), not from naming an upper
construction's degree as optimal. Log factors are not matched.

Eliminate a:

    gamma = 2(1-beta)+b/2 >=2(1-beta).                 (J5)

The family frontier is attained by b=0, increasing the shared coarse
scale rather than adding block tags. In particular beta<=7/8 forces
 a=1/2,b=0 and gamma=1/4. Splitting trajectories by any positive power
of r without compensating elsewhere violates the fixed leading budget;
within this family the compensation cannot work. With beta=15/16 the
untagged choice a=1/4 achieves gamma=1/8, but it uses MORE THAN 7/8 bits.
This family calculation alone does not answer the unrestricted endpoint.
The separate off-band argument in UNIVERSAL_DEGREE.md now provides the
arbitrary-encoder converse and improves the inherited 1/8 exponent.

## 5. Precision-varying parameters and sublogarithmic tags

The endpoint exclusion is not restricted to fixed powers. Uniformly for
sigma<=tau<=tau0 and h<=B<=1, eventually H/h is small: H/h is bounded by
8sqrt(tau0)+24sqrt(sigma)U+o(1). Thus the interior full-period counting
argument has uniform constants. Also 4tau<=H<=C tau(1+U), so

    c sqrt(tau)/(B r^2) <= N <= C sqrt(tau)(1+U)^2/(B r^2).

Write a_r=ln(tau)/ln(r), b_r=ln(B)/ln(r). Then a_r<=1/2, b_r>=0.
If the actual budget is at most (7/8+o(1)) log2(1/epsilon), the displayed
LOWER count forces 1-a_r/4+b_r/2<=7/8+o(1). Consequently
 b_r=o(1), a_r=1/2+o(1), H=r^(1/2+o(1)). The block lower bound (J3)
then requires d>=epsilon^(-1/4+o(1)). In finite slack form, budget excess
eta>=0 implies b_r<=2eta, a_r>=1/2-4eta and (a_r-b_r)/2>=1/4-2eta,
up to the explicitly vanishing constant/logarithmic counting terms. Lean
checks this slack arithmetic. Fixed tags and O(log log) tags can change
logarithmic factors, but do not change the exponent in this family.
This is still a family restriction, not a converse for arbitrary encoders.

## Formal/written boundary

New Lean checks cover centered-mean geometry, the changed uncut Gaussian
tail budget, shifted Taylor degree arithmetic, the block-integrated mass
arithmetic, and exact exponent/frontier statements. The actual MVT/IVT,
root count, Gaussian Stein law and floor-translation identities are reused
from their pinned, compiled sources. Written steps: nonempty tuple count,
complete encoder assembly, phase disintegration over blocks, full Gaussian
approximation assembly and the two asymptotic limit arguments. Numerical
entry-point checks are finite diagnostics, not proofs of source averages.
