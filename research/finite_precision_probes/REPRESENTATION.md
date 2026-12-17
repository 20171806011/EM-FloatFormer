# Finite dyadic coefficients at the optimal degree exponent

Baseline 802b9ea3e34f0f433cbeb0c99989f2fe8b7cd996. This is a representation
result for the SAME four-index three-query cache, not an extra information
channel. Its written proof is below; FORMAL_COVERAGE.md separately records
what the Lean kernel actually checked.

## 1. Model, degree and accounting

Keep the original source density exp(s+v) on [0,ln2]^2 x [0,1],
F(s)=s+exp(s), exact-state encoding BEFORE t in {0,1/2,1}, and one
Y=v-ts+sigma Z, where r=sqrt(epsilon), sigma=sqrt(r). The stored message
is exactly the baseline tangent anchor, W index and two signed residues.
All coefficients are generated from that message and t BEFORE Y. Risk is
the entire Gaussian/source MSE. The representation theorem uses exact
real evaluation of a raw polynomial; the separate bounded-word interface
in MACHINE.md is explicitly an engineering readout.

For all sufficiently small r, the same cache admits

    p(y)=sum_(j=0..n-1) c_j T_j(y/8),
    c_j in 2^(-b) Z, |c_j|<=65,
    n=O(sigma^(-1) sqrt(log(1/r))), b=O(log(1/r)),
    E[(p(Y)-T_t)^2 | source] <=21r^2/64.

The guarantee is uniform over source states and all three queries. The
cache remains (7/8)log2(1/epsilon)+O(log log(1/epsilon)) bits. Every
coefficient in this FIXED public basis is dyadic, including the constant
and linear terms: no message-dependent exact affine parameter is used
after Y. The polynomial also has dyadic monomial coefficients, but their
bit lengths are not claimed small in that basis. The existing arbitrary-
encoder lower proves optimality of the leading DEGREE exponent 1/4,
not optimality of these coefficient bit counts.

Generated coefficient workspace uses O(n log(1/r)) bits, and generation
and evaluation costs are reported separately. It carries no information
beyond M and the public query. Persistently storing that vector WOULD
cost its physical storage; it is not counted as a free sample weight block.
The computational generation claim is for computable public precision
parameters; the exact-state encoder and its boundary conventions remain
those of the mathematical baseline.

## 2. The inherited smooth reader on the physical observation

Use precisely the baseline H,J,R,P,A,c and finite smoother

    f(y)=A+cy-P S_J((A+cy-R)/P).

Here c in [2,3], H<=1, P<=2H, |S_J|<=1/2 and |A|<=6. The last follows
from |Wq-W|<=sigma/2, W in [-3ln2,1], and
c s0-F(s0)=exp(s0)(s0-1), bounded by 2 in absolute value.
Thus |f(y)|<=7+3|y| and on [-8,8] it is at most 31<32.
The inherited FULL uncut Gaussian bound is

    E[(f(Y)-T)^2] <=41r^2/256.                         (P1)

It includes the bad-noise event; no clipping is assumed. Its finite
frequencies satisfy |lambda|<=Omega=6pi J/H and total amplitude <=2HJ.
These are original public/message quantities, not extra labels.

## 3. Root interpolation and bounded coefficients

Let x_k=cos(pi(k+1/2)/n), k=0,...,n-1. The unique interpolant Q of f(8x)
in T_0,...,T_(n-1) has

    a_0=(1/n)sum_k f(8x_k),
    a_j=(2/n)sum_k f(8x_k) cos(j pi(k+1/2)/n), j>=1.

Finite cosine orthogonality follows by summing the geometric progression
at frequencies 1,...,2n-1: the real cosine sum is zero except at frequency
zero. This verifies interpolation and exact reproduction of polynomials
of degree <n. It also gives |a_j|<=64 and the sup operator bound 2n-1
on [-1,1], because |T_j|<=1 there.

Replace each exponential in f by its degree-(n-1) real-line Taylor sum.
On [-8,8] its error is <=A0 (8Omega)^n/n!, with A0>=1+2HJ. Reproduction
and the interpolation bound therefore give

    sup_|y|<=8 |Q(y/8)-f(y)| <=2n A0 (8Omega)^n/n!.

Choose a public n>=2 making this <=r/64. Such n is
O(Omega+log(1/r)): n!>=(n/3)^n, n>=48Omega gives ratio <=1/2, and a
large enough extra multiple of log(1/r) absorbs 2n A0. Choosing n to be
a power of two loses only a constant and makes a reproducible FFT-based
coefficient generator available. The finite executable checks the exact
integer factorial inequality with a rational upper frequency.

Choose dyadic coefficients with |c_j-a_j|<=2^(-b), where

    2^(-b)<=r/(64n).                                  (P2)

For example compute each a_j within 2^(-b-2) and round that approximation
to the nearest dyadic grid point, with a fixed tie rule. Total error is
at most 3*2^(-b-2)<2^(-b). This avoids requiring a computable decision
about an exact transcendental rounding tie. All finite sums and nodes are
computable from M,t and public constants to any prescribed absolute error.
The experiment's finite-precision generator is separately diagnosed; a
floating-point agreement check is not an interval certificate for it.

Each signed numerator needs at most b+8 bits. By (P2), b=O(log(1/r)).
On the central interval, the coefficient error is <=n 2^(-b)<=r/64, so

    |p(y)-f(y)|<=r/32, |y|<=8.                        (P3)

## 4. Entire Gaussian tail, including polynomial growth

Put K=8, d=n-1, mu=v-ts, |mu|<=ln2<1. For |x|>=1,

    |T_j(x)| <=(2|x|)^j.                              (P4)

An elementary proof uses q=sqrt(x^2-1) and the recurrence identity
T_j(x)=((x+q)^j+(x-q)^j)/2; q<=|x| gives (P4). The real cosine identity
handles |x|<=1. No complex Bernstein ellipse or external approximation
rate is needed.

Gaussian moment growth and Minkowski give

    ||Y||_(4j) <=1+sigma sqrt(4j).

Require 1+sigma sqrt(4d)<=K/2=4. This holds for all sufficiently small r
because d=O(sigma^(-1) sqrt(log(1/r))). For A={|Y|>K}, Cauchy-Schwarz,
(P4) and the preceding moment bound give

    ||T_j(Y/K) 1_A||_2 <= P(A)^(1/4), 0<=j<=d.

For j=0 use P(A)^(1/2)<=P(A)^(1/4). Also ||f(Y)||_4<=16, so

    ||(p(Y)-f(Y)) 1_A||_2 <=(65n+16) P(A)^(1/4).

Uniformly in |mu|<=1,

    P(A)<=2 exp(-49/(2sigma^2)).

Choose r small enough (or check explicitly) that
(65n+16)[2 exp(-49/(2sigma^2))]^(1/4)<=r/32. This exponential tail beats
the polynomial n and r factors on ALL sufficiently small scales. Together
with (P3), the L2 triangle inequality gives ||p-f||_2<=r/16. Applying
(x+y)^2<=2x^2+2y^2 and (P1) proves

    E[(p(Y)-T)^2] <=21r^2/64.                          (P5)

No part of the Gaussian distribution was dropped, and no branch is
hidden in p. Exact evaluation of this finite dyadic polynomial on the
whole real line is the representation claim. The finite-word engineering
interface has an explicit overflow flag/fallback and its OWN error bound.

## 5. What changed and what remains

The previous very-high-precision monomial/Taylor evaluation was not a
coefficient-storage lower bound. In a fixed Chebyshev basis, O(log(1/r))
bits per coefficient suffice at the optimal degree exponent. This does
not imply constant total working memory, a fast coefficient generator,
a universal fixed 64-bit implementation, or a hardware guarantee.
The leading-degree theorem is inherited, not reproved. The actual new
Lean coverage, numerical full-Gaussian identities, finite precision
limitations and executable machine contract are recorded separately.
