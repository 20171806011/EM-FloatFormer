# An arbitrary-encoder cache/degree lower bound

This theorem removes the fixed-cache and local-cell assumptions. Its key
new step is a coefficient-uniform off-band L2 bound for a polynomial
phase restricted to its low-slope set. The proof below is written in full;
FORMAL_COVERAGE.md identifies the actually compiled parts and the still
written Fourier/measure assembly. No end-to-end Lean theorem is claimed.

## Statement and actual quantifiers

Use the original compact continuous source, F(s)=s+exp(s), Gaussian one
read and pre-query encoder from TRADEOFF.md. An arbitrary measurable
encoder has at most N complete messages. For each message and endpoint
t=0 or 1, arbitrary a in [0,1] and raw real polynomial coefficients are
chosen before Y. Independent permitted pre-read/encoder seeds may be
conditioned on in the proof and averaged afterwards. All source-dependent
weights belong to the counted message. Let the uniform degree bound be
d>=1 (replace a degree-zero bound by 1).

At sigma^2=r, if BOTH endpoint source MSEs are <=r^2, then for all
sufficiently small r there is a constant c>0, independent of the encoder,
coefficients, actions, seeds, N and d, such that

    N r^2 [1+log(1/r)+sqrt(d)] >= c.                  (U1)

In particular any three-query protocol with
N<=epsilon^(-7/8+o(1)) must have

    liminf_(epsilon -> 0) log(max(1,d))/log(1/epsilon) >=1/4. (U2)

The unchanged code's raw-polynomial upper bound from 26ad918a attains
exponent 1/4 at 7/8 leading bits. Thus the optimal leading degree exponent
at the requested budget is 1/4, even after joint encoder/reader redesign.
This is an exponent statement: logarithmic terms are not matched. The
upper exhibits a valid sequence with subleading overhead; it does not say
every externally prescribed subleading budget is feasible.

More generally, for leading cache coefficient beta in [7/8,1], (U1) gives
 gamma>=2(1-beta). The untagged redesigned construction in TRADEOFF.md
achieves equality in leading exponents. At beta=1 direct target storage
can also use degree-zero answers. The new universal converse, not the
family count alone, supplies the unrestricted side of this frontier.

## 1. An explicit low-pass kernel used only in the proof

Use Fourier convention hat f(xi)=integral f(y) exp(-i xi y) dy, with
Plancherel integral |hat f|^2=2pi integral |f|^2.
Let b be the probability density of the sum of SIX independent uniform
variables on [-1/48,1/48]. It is supported on [-1/8,1/8]. Define

    eta = 1_[-3/8,3/8] * b.

Then 0<=eta<=1, eta=1 on [-1/4,1/4], and eta=0 outside (-1/2,1/2),
including its two endpoints. Its inverse Fourier kernel is explicitly

    K(h)=sin(3h/8)/(pi h) * [sin(h/48)/(h/48)]^6,
    K(0)=3/(8pi).

This follows from the rectangle Fourier transform and finite convolution;
there is no invocation of an unspecified approximation theorem. K is
bounded near zero and O(|h|^-7) at infinity. Thus the fixed numbers
M_j=integral |h|^j |K(h)| dh are finite for j=0,1,2. For R>=1 put
K_R(h)=R K(Rh). Its Fourier multiplier is eta(xi/R). In particular it
reproduces exp(i R alpha y) whenever |alpha|<=1/4, while its Fourier
transform vanishes for |xi|>=R/2. Absolute moments scale as M_j/R^j.

This filter is an ANALYTIC device in the converse. No reader receives a
true slope, true sensor mean or a filtered additional observation, and
no deployed polynomial is clipped.

## 2. Off-band lemma, uniform over all polynomial coefficients

For a real polynomial q of degree <=d define

    E_q={y in [-L,L]: |q'(y)|<=1/4},
    F_R(y)=1_(E_q)(y) exp(i R q(y)).

The set E_q is a finite union of m<=2d closed intervals/points. Isolated
points can be discarded for Lebesgue integrals. Constant level polynomials
are handled separately: if q' is constant, E_q is empty or the full
interval. Furthermore

    V:=integral_(E_q) |q''(y)| dy <=(d-1)/2 <=d/2.     (U3)

Indeed split at the zeros of q''. There are at most d-1 monotonic pieces
of q' when q'' is nonzero. On each piece its preimage of [-1/4,1/4] is an
interval, so its total variation there is at most 1/2. Linear/constant q
has V=0. This is the only polynomial-complexity input in the off-band bound.

Let L_R=K_R*F_R. For y in E_q set alpha(y)=q'(y), and outside set alpha=0.
Reproduction gives the EXACT identity

    F_R(y)-L_R(y)
       = integral K_R(h)[F_R(y) exp(-i R alpha(y)h)-F_R(y-h)] dh.

For a fixed shift h, the y for which the segment from y to y-h crosses
an endpoint of one of the m intervals have total length <=2m|h|. On this
set the integrand difference has norm <=2. If both endpoints are outside
E_q and no boundary is crossed, the difference is zero. If the whole
segment lies in one E_q interval, Taylor's integral remainder and
|exp(iu)-exp(iv)|<=|u-v| give, after integrating y and applying Tonelli,

    integral_y |bracket| dy <=4m|h|+(R/2)|h|^2 V.     (U4)

For the second term, write the remainder as an integral of q'' along
the segment with triangular weight. Integrating y gives at most
(|h|^2/2) integral_(E_q)|q''|; no derivative bound is assumed outside E_q.
Crossing gaps between two good intervals is INCLUDED in the boundary
term even when both endpoints themselves belong to E_q. Omitting those
crossings would invalidate the argument.

Minkowski/Tonelli with |K_R| now gives

    ||F_R-L_R||_1 <=[4m M_1+V M_2/2]/R <=C d/R.

Also ||F_R-L_R||_infinity<=1+M_0, because |F_R|<=1. Therefore

    ||F_R-L_R||_2^2 <=C d/R.

On |xi|>=R/2 the multiplier eta(xi/R) is zero. Plancherel consequently
proves the COEFFICIENT-UNIFORM off-band estimate

    integral_(|xi|>=R/2) |hat F_R(xi)|^2 dxi <=C d/R. (U5)

The full Fourier L2 norm is <=4pi L. Both estimates also hold with -R
in the phase, by replacing q by -q. No minimum interval length, separation
between components, or coefficient bound was used. The explicit kernel
moments and the original fixed L are absorbed into C.

## 3. Mass of one actual low-risk message

For each fixed message and seed pair let q_i(mu)=E p_i(mu+sigma Z), i=0,1.
These are real polynomials of degree <=d. The actual Gaussian Stein/
projection theorem supplies

    conditional MSE_i >= (q_i(mu_i)-T_i)^2+sigma^2 q_i'(mu_i)^2.

Choose A=4 and w=Ar. Call a state good if both biases are <=w in
absolute value and both derivative magnitudes are <=1/4. Markov under
the original source and seeds gives bad mass <=2/A^2+32r. Hence good
mass >=3/4 for r<=1/256. The two potential endpoint seeds/reads are only
a proof coupling; each deployed question still reads exactly once.

For one message, discard its measurable cell ONLY after using positivity
to enlarge the set. The original source density is <=4. At fixed (s,v),
the permitted z band has length <=2w. Its nonemptiness also requires

    |q_0(v-a_0s)-q_1(v-a_1s)-F(s)|<=2w.

For original states, both means are in [-L,L]. Thus, with E_i as above,
the actual good source mass of this message is at most a constant times

    w integral_(0<=s<=L, v in R)
        1_E0(v-a_0s) 1_E1(v-a_1s)
        exp(-(q_0(v-a_0s)-q_1(v-a_1s)-F(s))^2/(8w^2)) dv ds. (U6)

The indicator <=exp(1/2) times this Gaussian, and extending v to R is
valid because the integrand is nonnegative. This works for arbitrary
measurable encoding cells; no periodic or local structure is substituted.

Fourier expansion of the scalar Gaussian contributes another factor w
and outer weight exp(-2w^2 lambda^2). For
F_lambda=1_E0 exp(i lambda q_0), G_lambda=1_E1 exp(i lambda q_1), the
v integration and Plancherel produce

    I_lambda=(1/(2pi)) integral hat F_lambda(xi)
      conjugate(hat G_lambda(xi)) K(lambda,xi) dxi,
    K(lambda,xi)=integral_0^L exp(i[xi(a_1-a_0)s-lambda F(s)]) ds.

Signs depend only on the Fourier convention and do not affect the bounds.
All changes of order are legitimate: original indicator-supported v/s
integrals have bounded volume, the outer Gaussian is integrable, and
integral |hat F_lambda hat G_lambda| is bounded uniformly by Plancherel
and Cauchy-Schwarz. This supplies an absolute majorant before rearranging.

For |lambda|>=1, F'>=2 and monotonicity imply |K|<=C/|lambda| when
|xi|<=|lambda|/2. For all xi, F''>=1 implies |K|<=C/sqrt(|lambda|).
For completeness, split where the phase derivative has magnitude at
most sqrt(|lambda|): this interval has length <=2/sqrt(|lambda|).
On its complement (at most two intervals), integrate by parts using
the monotone derivative; the endpoint terms and the integral of
|phi''|/|phi'|^2 are O(1/sqrt(|lambda|)). The low-frequency bound follows
from the same first-derivative calculation. There is no division by
|a_1-a_0|; equality and arbitrarily close actions are included.

Apply (U5) separately to F_lambda and G_lambda. Cauchy-Schwarz on the
high-frequency part, together with their full L2 bound, gives

    |I_lambda| <=C [1/|lambda|
       +|lambda|^(-1/2) min(1,d/|lambda|)].            (U7)

For |lambda|<=1 use the bounded-volume estimate. For d>=1,

    integral_1^infinity lambda^(-1/2) min(1,d/lambda) dlambda
       <=4sqrt(d),
    integral_1^infinity exp(-2w^2 lambda^2)/lambda dlambda
       <=C+log(1/w), 0<w<=1.

The second follows by splitting at 1/w and substituting u=w lambda
in the remaining Gaussian tail. Multiplying by the two w factors yields

    P_source(good states in one message)
       <=C w^2 [1+log(1/w)+sqrt(d)].                  (U8)

## 4. Sum messages, then seeds; derive the frontier

Sum (U8) over the at most N actual messages for fixed independent seeds.
Average the seeds and use the unconditional good mass >=3/4. This proves
(U1), with w=4r. No favorable seed, pair-dependent action, source-state
coefficient, extra label or extra read has been introduced.

If N<=epsilon^(-beta+o(1)), beta<1, (U1) forces
sqrt(d)+log(1/epsilon) >=epsilon^(-(1-beta)+o(1)). The logarithm is
subpolynomial and cannot supply the positive power. Therefore
 liminf log(max(1,d))/log(1/epsilon) >=2(1-beta).
This does not assume a degree exponent limit exists for an arbitrary
protocol sequence. At beta=7/8 this is (U2). The existing
upper at that budget and the redesigned untagged upper for beta in
(7/8,1) attain the same leading powers. This settles the LEADING cache/
degree tradeoff in that interval; logarithmic constants, numerical
stability and physical coefficient precision remain separate problems.

## Scope and attempted failure checks

The full source is continuous and each actual cell may have arbitrary
holes or a nonlocal measurable shape. The slope cutoff belongs only to
a converse good event. The low-pass filter acts only in the proof. The
polynomial readout itself remains raw on all Y, and Gaussian projection
uses the complete distribution. If output clipping, observation-dependent
coefficient selection, source-dependent uncounted weights or an unbounded
random degree are allowed, this theorem's class has changed.

Potential failure points checked explicitly: crossing gaps between good
intervals in (U4); constant derivative/zero level polynomials in (U3);
small lambda and d=1; source-boundary truncation; both Fourier signs;
absolute integrability before rearranging; arbitrary close/equal actions;
and averaging seed-dependent cells without a per-seed risk promise.
The kernel is explicit and its constants are fixed. The still-uncompiled
Fourier and full protocol steps are NOT represented as kernel-verified.
