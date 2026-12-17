# Arbitrary appended labels have exact critical coefficient 1/8

## New fact, excluded intuition, next question

For the unchanged three-query cache M at baseline 3637bf1, let w_add(r)
be the smallest fixed-length appended message budget that permits risk
<=r^2 for each of {0,1/2,1,sqrt(2)-1}, with sigma=sqrt(r). Labels may be
arbitrary measurable functions of the exact state, and every COMPLETE
message (M,C) may freely select its own single action in [0,1]. Independent
randomization is allowed. Then, as r->0,

    w_add(r) = (1/8)log2(1/epsilon)+O(log log(1/epsilon)),
    epsilon=r^2.                                           (1)

Thus the limit of the normalized additional-bit cost exists and is 1/8.
Fixed labels, O(log log) labels and every sublogarithmic repair are excluded.
The previous refined-anchor label supplies the matching upper coefficient.

This is a written theorem with actually compiled Lean kernels; the full
measure/probability coding assembly remains explicitly partial. It is a
result about ALL refinements of this particular fixed cache. It does not
prove the unrestricted four-query coefficient is 1: a new encoder can
replace the old cache instead of appending information to it.

The new argument does not try to preserve C under the old paired-state map.
It bounds each complete message's success mass after DISCARDING its label
constraint inside a nonnegative integral. Consequently even a highly
irregular coloring, and different actions for different colors, are covered.

## 1. Exact experiment and inherited finite cache

L=ln 2, (s,v,z) in [0,L]^2 x [0,1], source density exp(s+v) in [1,4].
F(s)=s+exp(s), target T_t=z-tF(s), u=sqrt(2)-1. Cache and label precede
the unknown question and fresh Gaussian noise. After seeing (M,C,t), the
reader chooses a in [0,1], observes Y=v-a s+sigma Z once, and returns an
arbitrary measurable real estimate. The risk is max over the four
questions of the source/noise/seed mean squared error, not a maximum
inside the expectation. C has at most B=2^w values for every old message.
No source-specific weight or side channel is omitted from B.

The unchanged cache stores anchor j=floor(s/h), a sigma-step midpoint
quantization of W=z-cv with c=1+exp(jh), and two signed floor residues:

    h=sqrt(sigma)/2, U=sqrt(2 ln(128/r^2)),
    H=4(sigma+r)+12sigma U, K=ceil(8H/r), Delta=H/K,
    A=z/2, Bcoord=(z-F(s))/2,
    floor(A/Delta) mod K, floor(Bcoord/Delta) mod K.

For small r this is literally the parent's cache. c is fixed by each
old message and lies in [2,3]. The relevant finite-scale conditions are

    0<Delta<H,  4Delta<=h,  8hDelta<H^2,  Delta<=r/8.       (2)

They hold on the critical path for sufficiently small r. For example,
Delta<=r/8, h=r^(1/4)/2, H>=4sqrt(r) make the last strict inequality
immediate for 0<r<=1. No positive action separation is assumed.

An explicit upper bound for the old alphabet is

    N0 <= (2/h)(6/sigma)K^2
       <=1944 sigma^(-3/2) H^2/r^2,                       (3)

using h<=1, sigma<=1, H>=r and K<=9H/r. This may overcount occupied
messages, which only weakens the lower bound below. No assertion of
independent cache fields is needed for the probability argument.

## 2. Fix an old message and an EXACT target value

Set T_u=T. Consider two feasible s<=s' with the same old anchor and
residues, and z=T+uF(s), z'=T+uF(s'). They may have different v. Put
d=F(s')-F(s). The actual monotonicity and 3-Lipschitz bound give

    0<=d<=3h.

The two signed floor residues imply integers p,m and errors ea,eb with
|ea|,|eb|<=Delta such that

    u d = 2Hp+2ea,
    (u-1)d = 2Hm+2eb.                                    (4)

This follows from floor residuals in [0,Delta), not a substitution of a
finite state source. Because d>=0, 0<u<1 and Delta<H, necessarily p>=0
and m<=0. Let q=p-m>=0. Subtracting (4) and using 4Delta<=h gives

    Hq <=2h.                                             (5)

A convex combination of (4) gives the sharper target-line identity

    H(p-uq)=-[(1-u)ea+u eb],
    H|p-uq|<=Delta.                                      (6)

If q>0, the inherited, kernel-checked quadratic irrationality estimate
for 0<=p<=q gives |p-uq|>=1/(4q). Combining (5),(6) would force

    H^2<=4Hq Delta<=8hDelta,

contrary to (2). Thus q=0, whence p=m=0 and d<=4Delta. Since F expands
distances by at least one,

    |s'-s|<=4Delta.                                      (7)

This is a UNIFORM diameter statement for each old-message/exact-target
fiber, not merely existence of a close pair. Swapping the states handles
s'>s versus s'<s. The Lean theorem `ordered_target_fiber` uses the actual
F, target equality and integer floor residues. It is not an assumption
that a decoder preserves an approximate linear model.

## 3. Continuous fiber density bound

For fixed old message m and exact target T, define S_m(T) using the source
range, anchor and two residues only. It is a Borel set of s, and (7) gives
its Lebesgue measure at most 4Delta. This avoids any unproved measurability
of a projection over v. For fixed s,T, z=T+uF(s) is determined. The W bin
then confines v to an interval of length at most sigma/c<=sigma/2.
Dropping source boundary restrictions only increases this length.

Change the z coordinate to T=z-uF(s), with derivative in z equal to one.
The joint density of (M=m,T_u=T), denoted g_m(T), is therefore bounded by

    g_m(T) <=4 * (4Delta) * (sigma/2)
           =8Delta sigma <=r sigma.                     (8)

The factor four is the original source density upper bound. This is a
joint density, not a conditional density divided by P(M=m); missing that
distinction would give an incorrect message count. All bounds are uniform
in T and m, including empty fibers, quantizer boundaries and signed bins.

The s diameter and real-algebraic volume cap are kernel checked. Fubini,
the z-to-T change of variables, and the operational joint-density statement
(8) are written analytic steps, not a complete Lean theorem.

## 4. Arbitrary labels and arbitrary per-label actions

Fix the independent seeds, a complete message (m,c), its selected action
a=a(m,c,u) and its readout f(y). The Gaussian density is bounded by 1/sigma
uniformly in its mean and in a. The mean v-a s lies in [-L,L]. Thus on
|Z|<=4, Y belongs to J=[-L-4sigma,L+4sigma], whose length is <=10 for
sigma<=1.

The success probability contributed by this one COMPLETE message, with
|estimate-T_u|<=4r and |Z|<=4, is bounded by the nonnegative integral

    integral_J integral_{M=m,C=c, |f(y)-T_u(x)|<=4r}
         rho(x) phi_sigma(y-v+a s) dx dy.

Discard C=c, apply the uniform Gaussian envelope, and then (8). This gives

    success_mass(m,c)
      <=(1/sigma) integral_J integral_{f(y)-4r}^{f(y)+4r} g_m(T) dT dy
      <=(1/sigma) |J| (8r)(r sigma)
      <=80r^2.                                           (9)

This step is why the theorem covers ALL measurable labels. It does not
assert that two states with the same old cache have the same label. Nor
does it choose one common action for different labels: each (m,c) uses its
own fixed action and decoder throughout its integral. The envelope is
uniform over those choices. A label that encodes fine state coordinates,
a fractal partition or a sample-dependent local weight block is covered.

The actual Lebesgue target-band integral and finite-alphabet sum cap are
kernel checked. Gaussian envelope application, Tonelli and the complete
source/observation assembly remain written.

## 5. Global risk forces a logarithmic number of labels

If fourth-query MSE<=r^2, Markov gives P(|error|>4r)<=1/16. The standard
Gaussian second moment gives P(|Z|>4)<=1/16. Hence the joint success event
has probability at least 7/8. Sum (9) over at most N0 B complete messages:

    7/8 <=80 N0 B r^2,
    B >=7/(640 N0 r^2).                                 (10)

The upper side of (9) holds separately for each fixed seed, while the good
event bound can be formed globally over seeds. Averaging therefore proves
(10) for randomized encoding, action selection and reading as well; no
single seed is assumed to inherit the original average risk guarantee.
If a decoder has infinite risk the claimed risk requirement already fails.

Insert (3):

    B >= [7/(640*1944)] sigma^(3/2)/H^2.

Since H<=20sigma U for r<=sigma<=1 and U>=1,

    w_add >= (1/2)log2(1/sigma)-log2(ln(128/r^2))-C
          = (1/8)log2(1/epsilon)-log2(ln(128/r^2))-C.      (11)

The parent refined-anchor code has J=ceil(12h/H) labels and succeeds even
for all real questions, giving

    w_add <= (1/8)log2(1/epsilon)
              -(1/2)log2(ln(128/r^2))+C                  (12)

for sufficiently small r, including integer bit rounding. Together
(11),(12) prove (1). The log-log correction itself is not matched; only
the leading coefficient and its limit are established.

## 6. What is and is not now universal

Universal here: every measurable appended label, every action chosen
from the complete message, every measurable readout, and independent
randomization. The proof uses positive source measure via a global
success-probability bound, never a finite pair or a discrete risk theorem.

Fixed here: the old cache M and the original compact A2 source/noise/timing.
A wholly new encoder need not refine M, need not have the fiber cap (8),
and is not subject to this cache-specific argument. In particular one
cannot subtract the old cache's 7/8 cost from an arbitrary encoder's cost
to infer a conditional description length. The all-code four-query and
continuum coefficient-1 conjectures remain open.
