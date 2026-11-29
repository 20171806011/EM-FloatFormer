# Raw polynomial realization of the unchanged three-query address cache

Baseline e835381d3d012ca1179c471c65778d40841b7f26. We retain EXACTLY the
three-query cache in research/one_read_continuum/THREE_AND_FOUR_QUERIES.md
at tau=1/2. No new residue, label, observation or sample-dependent weight
channel is introduced. This is an all-small-precision written theorem;
its actually compiled scope is listed in VERIFICATION.md.

## Result

Let epsilon=r^2, sigma=sqrt(r), and keep the original compact continuous
source, exact-state pre-query encoder, and queries {0,1/2,1}. There exist
raw real polynomial readers, with coefficients fixed from the message
and query BEFORE the one observation, of degree

    d <= C sigma^(-1) sqrt(log(1/r))
       = O(epsilon^(-1/4) sqrt(log(1/epsilon))),             (U1)

whose MSE is at most 21r^2/64 for every source state and each query, for
all sufficiently small r. The original cache still has
(7/8)log2(1/epsilon)+O(log log(1/epsilon)) bits. The deployed reader has
no clipping, nearest-point choice, observed-Y branch or trigonometric
operation: it is a real polynomial. Trigonometric smoothing is an
intermediate object in the proof and in a separate reference evaluator.

## 1. Unchanged cache and quarter-period guard

L=ln 2, s,v in [0,L], z in [0,1], density exp(s+v); F(s)=s+exp(s).
The tangent label has anchor h=min(L,sqrt(sigma/4)), s0=h floor(s/h),
c=1+exp(s0) in [2,3], and sigma-step midpoint Wq for W=z-cv.
Its one-read coarse answer with action a=t is

    B=A+cY, A=Wq+t(c s0-F(s0)),
    Y=v-ts+sigma Z, B=T+e+c sigma Z, |e|<=sigma.

Set U=sqrt(2 ln(128/r^2)), H=4(sigma+r)+12sigma U. The existing fine
cache stores residues of floor((z/2)/Delta) and
floor(((z-F(s))/2)/Delta), Delta=H/K, K=ceil(8H/r).
The quantized target q is on a message-known lattice R+P Z, with P=2H
at endpoints and P=H at t=1/2. For all three queries |q-T|<=r/4.
Thus on |Z|<=U,

    |B-q| <= sigma+3sigma U+r/4 < H/4 <= P/4.              (U2)

This is the actual inherited guard, not an enlarged-period replacement.
The tangent and two residue indices are the entire message.

## 2. An explicit finite trigonometric smoother

Let s(x)=x-floor(x+1/2), the centered period-one sawtooth. Values at its
finitely many discontinuities do not affect integrals. For an integer J>=1,

    A_J = integral[-1/2,1/2] cos(pi u)^(2J) du
        = 4^(-J) binom(2J,J) >= 1/(2J+1),
    K_J(u)=cos(pi u)^(2J)/A_J,  S_J=s*K_J.

This positive even kernel has integral one. Hence |S_J|<=1/2 everywhere.
For |x|<=1/4, if |u|<1/4 no fold occurs in s(x-u). Evenness cancels the
integral of u. Outside that interval the sawtooth differs from its affine
extension by at most 1, and cos(pi u)^(2J)<=2^(-J). Consequently

    |S_J(x)-x| <= (2J+1)2^(-J), |x|<=1/4.                 (U3)

Choose the smallest positive integer J for which

    2H(2J+1)2^(-J) <= r/16.                               (U4)

It exists and J=O(log(1/r)); for example a sufficiently large constant
multiple of log2((1+H)/r) satisfies it. Its selection uses public accuracy
parameters only. All subsequent integers are likewise pre-read choices.

No external approximation theorem is assumed. Binomial expansion of
(e^(i pi u)+e^(-i pi u))^(2J) gives the exact finite Fourier expression

    S_J(x) = sum[k=1..J] (-1)^(k+1)/(pi k) * rho_k
                          * sin(2pi k x),
    rho_k=binom(2J,J+k)/binom(2J,J), 0<=rho_k<=1.           (U5)

To check the identity, integrate each of the FINITELY many kernel
frequencies against the sawtooth; its kth coefficient is
 i(-1)^k/(2pi k), k!=0, and its mean is zero. Periodicity permits shifting
one integration interval. This uses no unproved convergence of an
infinite Fourier series. The normalization and coefficient inequalities
are kernel-checked; this elementary finite convolution identity remains
written integration rather than a compiled Lean Fourier theorem.

Define the temporary answer f(Y)=B-P S_J((B-R)/P). Equations (U2)-(U4)
give |f-q|<=r/16, hence |f-T|<=5r/16 on the guard.

## 3. Full uncut Gaussian tail of the temporary answer

For every real observation, |f-T|<=sigma+3sigma|Z|+H because P/2<=H.
This is linear growth; it is NOT clipping to the target range. Write
phi for the standard Gaussian density and tail probability barPhi. Exact
integration by parts gives

    E[Z^2 1{|Z|>U}] = 2(U phi(U)+barPhi(U))
                    <= 2(U+1) exp(-U^2/2), U>=1,
    P(|Z|>U) <= 2 exp(-U^2/2)=r^2/64.

Thus the bad-event squared loss is bounded by

    [4(sigma+H)^2+36sigma^2(U+1)] r^2/128.                 (U6)

For H<=1 (true at every sufficiently small r), U>=1 and H>=12sigma U,
the bracket is <=187H^2/36<8. Indeed sigma<=H/12 and
sigma^2(U+1)<=H^2/72. Therefore (U6)<=r^2/16. Combining both events,

    E[(f-T)^2] <= 25r^2/256+r^2/16 =41r^2/256.            (U7)

The Gaussian tail identity and application are written measure steps;
the coefficient and complete-risk budgets are actual Lean arithmetic.
No event of nonzero noise probability has been discarded.

## 4. Replace the finite frequencies by a raw polynomial globally in L2

Write a_k=P(-1)^(k+1)rho_k/(pi k), lambda_k=2pi k c/P,
and theta_k=2pi k(A-R)/P. Then

    f(y)=A+cy-sum a_k Im[e^(i theta_k) e^(i lambda_k y)].

We have sum |a_k|<=PJ<=2HJ and |lambda_k|<=Omega=6pi J/H.
Let E_{n-1}(x)=sum[j=0..n-1] (i x)^j/j!, and replace every exponential
by E_{n-1}(lambda_k y). The resulting answer p(y) is a real polynomial
of degree <=n-1 (n>=2). Its coefficients use only the old message, t and
public accuracy; sample-dependent values are not independently stored.

For ALL real x, repeated fundamental theorem of calculus gives the
integral remainder

    e^(ix)-E_{n-1}(x)
      =(ix)^n/(n-1)! integral[0,1] (1-u)^(n-1)e^(iux) du,
    |e^(ix)-E_{n-1}(x)|<=|x|^n/n!.                         (U8)

This bound contains no e^|x| factor and holds outside every compact
observation interval. For Y=mu+sigma Z, |mu|<=L<1, Gaussian moments and
the L^(2n) triangle inequality yield

    ||Y^n||_2 <= (1+sigma sqrt(2n))^n.

Even the weaker elementary power bound with an extra factor 2 suffices:
||Y^n||_2 <= [2(1+sigma sqrt(2n))]^n. Using n! >= (n/3)^n,

    ||e^(i lambda Y)-E_{n-1}(lambda Y)||_2
      <= [6Omega/n+6Omega sigma sqrt(2n)/n]^n <= 2^(-n)    (U9)

whenever n>=24Omega and n>=1152sigma^2 Omega^2. Finally choose also
n>=2 and 2^n>=16(1+2HJ)/r. Then the full-distribution triangle inequality
and |Im w|<=|w| give

    E[(p(Y)-f(Y))^2] <= (r/16)^2.                          (U10)

This controls the polynomial's entire Gaussian tail, not just the
moderate-noise region used to establish (U7). By (x+y)^2<=2x^2+2y^2,
(U7)+(U10) imply E[(p-T)^2]<=21r^2/64<r^2. The bound is uniform over
states and the three queries and hence implies the original source risk.

Actual Gaussian shifted moment recurrence and integration of a GLOBAL
pointwise remainder are kernel-checked. Specializing the complex FTC
remainder (U8), the Gaussian moment-growth bound, and the finite-sum L2
triangle assembly are written steps, explicitly not claimed as compiled
end-to-end approximation. They are proved here, not assumed from an
external black-box approximation theorem.

The reproducible evaluator also supports a less conservative integer n:
use a certified rational upper frequency Omega and the EXACT recurrence
M_0=M_1=1, M_{j+2}=M_{j+1}+(j+1)sigma^2 M_j for E(1+sigma Z)^j,
and check Omega^(2n) M_{2n}/(n!)^2 <= [r/(16 A0)]^2 with A0>=1+2HJ.
Even shifted moments are maximized over |mu|<=1 at mu=1, by their finite
binomial expansion with positive even Gaussian moments. Thus this
certificate is also global in noise and source, and changes no cache.

## 5. Degree and scope

At sigma=sqrt(r), H=Theta(sigma sqrt(log(1/r))), J=O(log(1/r)). The three
requirements on n have orders sigma^(-1)sqrt(log(1/r)), log(1/r), and
log(1/r), respectively. This proves (U1) on ALL sufficiently small scales.
It is an upper bound for the preserved cache, not a statement that every
7/8 encoder requires this degree or that continuous-query rate is 7/8.
The first milestone is archived separately before the orbit lower-bound
follow-up. A finite numerical fit is neither the construction proof nor
its full-source risk guarantee.
