# Stage 1B: affine readers require coefficient one

## New knowledge, excluded explanation, next fork

New: in the original full continuous A2 experiment, uniformly for
0<=delta<=1 and sigma>=16r,

    b_affine(r^2,delta,sigma)=2log2(1/r)+O(1).             (A1)

Excluded: an affine-in-observation reader can close the critical one-read
gap, even if its coefficients and sensing action depend arbitrarily on the
cache, question, precision and independent random seeds.
Next: determine how much nonlinear readout complexity is necessary. This
restriction says nothing about arbitrary nonlinear readers; the rational
grid construction uses precisely such a reader.

## 1. Exact restriction and Gaussian risk

Retain the parent compact source, exact-state encoder, one message before
t, one fresh Y_a=v-a s+sigma Z, a in [0,1], and sup_t E error_t^2<=r^2.
Here F_delta(s)=s+delta exp(s). The new restriction is that after fixing
M,t and all independent seeds the output is alpha+beta Y_a, with finite
real alpha,beta. They need not be bounded or smooth as functions of M,t.
Clipping or branching on Y is a nonlinear extension and is not silently
included in this class. Direct target coding is allowed: beta=0.

Let mu=v-a s and e=alpha+beta mu-T_t. Conditional on the exact source
and pre-observation information, the actual Gaussian identity is

    E_Z[(alpha+beta(mu+sigma Z)-T_t)^2]=e^2+sigma^2 beta^2. (A2)

`Affine.lean` proves (A2) by reusing the parent's actual Gaussian integral.
Finite total risk makes each nonnegative component integrable; no uniform
bound on random coefficients is imposed before deriving it.

For t=0,1 separately E e_t^2<=r^2 and E beta_t^2<=r^2/sigma^2.
Markov gives P(|e_t|>4r)<=1/16 and, if sigma>=16r,
P(|beta_t|>1/4)<=16r^2/sigma^2<=1/16. The union of four bad events has
probability <=1/4. Hence a source/seed event of mass >=3/4 has both
mean errors <=4r and both slopes <=1/4. This is a source event, not an
event selected by observing future Gaussian draws.

## 2. Cell volume without an action gap

Fix a message and seeds. The two endpoint actions are a,b, coefficients
alpha_0,beta_0 and alpha_1,beta_1. If either coefficient is too large,
the good event has no points for this message. Otherwise, at each fixed v,
subtract the two mean errors to obtain

    |c_v+k s-F_delta(s)|<=8r,
    c_v=alpha_0-alpha_1+(beta_0-beta_1)v,
    k=-beta_0 a+beta_1 b, |k|<=1/2.                    (A3)

Since F_delta is expanding with F'_delta>=1, subtracting k s leaves
expansion factor at least 1/2. Thus the s set in (A3) has diameter <=32r.
At each such s, the t=0 mean-error band allows a z interval of length
<=8r. Its (s,z) area is <=256r^2. Integrate v over [0,L], multiply by the
source density bound 4, and discard the encoder cell only to enlarge it.
One message covers at most 1024 L r^2 of the good-event probability.
Summing messages gives 2^b>=3/(4096 L r^2), the lower side of (A1).
There is no division by b-a, so equal or arbitrarily close actions cause
no exception. The estimates are uniform in delta because F'_delta>=1.
The upper bound stores z and F_delta(s) to O(r), ignores Y and uses
beta=0, with target range uniformly bounded for delta in [0,1].

For independent randomized protocols, condition on their seeds for the
per-message volume bound and average afterwards. The global Markov event
is formed under source and seeds, so no seed is assumed to inherit all
original risk bounds. The noise identity uses that all seeds and actions
precede the fresh observation. A noise-dependent coefficient is a different,
nonlinear reader and escapes the hypothesis.

Lean checks the real Gaussian risk identity, coefficient bound, actual
F_delta expansion after the affine perturbation, endpoint strip and both
slice diameters, and the Markov arithmetic. The full source measure,
Markov/seed handling and operational message-count assembly are written,
not an end-to-end Lean theorem.

## 3. Scope at the critical path

At sigma=sqrt(r), the condition holds for all r<=1/256, so the affine
coefficient is exactly 1. The unrestricted continuous problem retains
only the inherited interval [7/8,1]. For the fixed rational query grids,
RATIONAL_GRID.md instead proves unrestricted coefficient 7/8. This is a
strict separation of reader classes on the same information pattern for
those grids, not an intrinsic noise floor of the exact-state source.
