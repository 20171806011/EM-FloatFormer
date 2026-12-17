# A geometric separation without a hidden tree

The finite-rank replacement is not a no-adaptivity theorem for every smooth
sensor. This stage verifies the supplied localized point-sampling candidate,
then embeds it in ONE fixed smooth sensor and ONE fixed positive-volume source.
The asymptotic separation below has an explicit vanishing-noise curve; it is
not claimed at fixed positive noise or fixed hard bandwidth.

## 1. Fixed point sampler, fixed-width comparison

All actions t in [0,1] are legal. A call returns f(t)+nu Z, with fresh independent
standard Gaussian Z. There are no integral, coded, or multi-point probes. A
preselected policy can choose arbitrary continuous locations and random seeds,
but all locations are chosen before feedback, independently of the hidden state.
Both policies have the same unknown source, noise, persistent patch budget,
and arbitrary measurable readout. No initial sample-dependent locator cache is
provided. This can be a separate calibration oracle independent of the old
A2 state cache, exactly as the tree oracle was; it is a NEW sensor model.

Take x in [1/4,3/4], b in {-1,+1}, 0<A<=h<=1/16, and

    f(t)=x+b A g((t-x)/h).

Define the single fixed C-infinity plateau

    psi(s)=exp(-1/s)_+ / [exp(-1/s)_+ + exp(-1/(1-s))_+],
    g(u)=psi((4/3)(1-u^2)),

where exp(-1/s)_+ means exp(-1/s) for s>0, and zero otherwise.
Thus 0<=g<=1, g=1 on [-1/2,1/2], g=0 outside (-1,1).
Mathlib's `Real.smoothTransition` is exactly psi. `Locality.lean` verifies
smoothness, plateau, support, range and the locator/guard identities.
The task is the sign patch b. If an independent unseen scalar task direction
U has E U^2=1, target bU and patch wU have expected task loss (w-b)^2.
The adaptive output +/-1 uses one persistent bit. The preselected lower even
allows arbitrary real patches (a relaxation, not an uncounted advantage).

**Adaptive protocol.** Average q reads at t=0, yielding Xhat=x+e0 because the
bump cannot reach zero. Choose t=clip_[0,1](Xhat), average q NEW reads there,
and output sign(Ybar-Xhat), with a fixed tie rule. If |e0|,|e1|<=A/4, the
chosen point lies in the plateau and the difference is bA+e1-e0, of sign b.
The first estimate selects the second physical location; every call is counted.
Two Gaussian tails per batch give, uniformly for all x,b,

    P(error)<=4 exp(-q A^2/(32 nu^2)),
    E(patch loss)<=16 exp(-q A^2/(32 nu^2)).            (L1)

This controls the entire Gaussian distribution by bounded loss on the
complement, not a conditional-on-a-truncated-noise risk.

For the fixed smooth sensor A=h=1/64, nu=h/16 and q=1, TWO physical calls give
worst-state risk <=16 exp(-8), approximately 0.0053674. Lean also certifies the looser
strict bound 16 exp(-8)<=1/16<7/8. No asymptotic argument is needed here.

**Every preselected two-point policy.** Put x uniform on [1/4,3/4], b uniform
on {-1,+1}, independently. For each seed, one point hits the bump for a set of
x of length at most 2h. K points cover probability at most 4Kh, including ALL
intermediate locations. If none hits, all measurements are x+noise and have
identical laws for both signs. Even revealing x AFTER measurement does not
recover b. Any real patch has conditional average loss w^2+1>=1. Thus

    R_pre >= (1-4Kh)_+ .                              (L2)

For K=2,h=1/64 this is 7/8. Randomization does not help: integrate the same bound
over the seed. This is a uniform-prior lower and hence a minimax lower; it is
NOT a lower for each individual x. A two-point policy may succeed at selected
locations. Physical locality, not a restricted finite dictionary, causes the
miss. If the sensor could integrate an arbitrary waveform kernel, this proof
would not apply. If x were supplied before choosing the points, the separation
would disappear. The required information is the locator.

## 2. Full uniform confidence costs on a known width slice

Fix h,A as PUBLIC structural parameters; source x,b is still unknown. For
nu>0 and 0<delta<=1/4, with deterministic maximum budgets and uniform error
<=delta for every x,b,

    K_ad = Theta(1 + (nu^2/A^2) ln(1/delta)),
    K_pre= Theta(h^(-1)[1 + (nu^2/A^2) ln(1/delta)]). (L3)

Constants are universal over 0<A<=h<=1/16, nu>0, delta<=1/4.

For the adaptive upper take q=max(1,ceil(32(nu^2/A^2)ln(4/delta))) in (L1).
For the preselected upper independently take q reads at zero and q at each
point j/n, n=ceil(2/h), j=0,...,n. AFTER observing the zero-point average,
select its nearest grid point. On |e0|<=A/4, its distance from true x is at
most h/4+A/4<=h/2. The selected grid batch has Gaussian noise independent of
e0, since its index used only e0 and all grid noises are independent. Therefore
only TWO batch tails are needed; there is no grid union bound. Physical cost
is (n+2)q=O(q/h); unused batches still count.

For the adaptive lower fix x and compare the two signs. Any next action, at
the same history, has mean difference at most 2A. Adaptive transcript KL is
at most 2K A^2/nu^2. The binary-testing argument of NOISE_THEOREM.md gives
K>=nu^2 ln(1/delta)/(8A^2), and zero calls cannot beat error 1/2.

For the preselected lower, on a miss the optimal sign error is 1/2, so (L2)'s
same coverage argument yields K>=1/(8h). For the noise term, attach the true x
and policy seed to the transcript; their distribution does not depend on b.
The average two-sign KL satisfies

    KL <= (2A^2/nu^2) sum_i E_x g((t_i-x)/h)^2
       <= 8K A^2 h/nu^2,

because the x density is 2, g^2<=1 and its support has length 2h. This includes
all real-valued noisy measurements, not just the hit event. Uniform confidence
implies a binary-testing KL at least (1/4)ln(1/delta) even after averaging x.
Thus K>=nu^2 ln(1/delta)/(32A^2h). Summing the two lower bottlenecks yields (L3).
The KL/covering/conditioning assembly is written, not fully formalized in Lean.

Varying h in this slice theorem alone would vary a sensor parameter. It is
NOT yet the fixed-source asymptotic result requested by the task. The next
construction explicitly closes that quantifier issue.

## 3. ONE fixed compact positive-volume source and ONE fixed C-infinity sensor

Let H0=1/16. The hidden state is (x,b,h) in the FIXED compact subset of R^3

    [1/4,3/4] x ([-1,-1/2] union [1/2,1]) x [0,H0],

with the FIXED product uniform probability law. Both signs have equal weight;
conditional magnitude |b| is independent of sign. No parameter of this law
changes with accuracy. The target patch is sign(b), not b's magnitude.
No x,h,|b| is initially supplied to either policy; all are continuous source
variables. The action domain is the same entire [0,1]. Define ONCE

    a(h)=exp(-1/h^2) for h>0, a(0)=0,
    F(t,x,b,h)=x+b a(h) g((t-x)/h) for h>0,
    F(t,x,b,h)=x for h<=0.                            (L4)

It is a single fixed sensor, not a tree interpolation or a sequence F_eta.
The h=0 plane has source measure zero. All mixed derivatives extend smoothly
there: differentiating the bump term a finite number of times gives sums
bounded by C exp(-1/h^2) h^(-M), because profile derivatives are supported
where |t-x|/h<=1. Every such bound tends to zero. Induction on derivative order,
using difference quotients (including h) and these uniform bounds, proves
joint C-infinity extension. The constants depend on derivative order only,
not accuracy. The compact source/action domain then has uniform derivative
bounds at every fixed order. The perturbation's action energy is <=2h a(h)^2;
the whole signal is bounded by 1 and has action energy <=1. Here a(h)<=h follows
from exp(1/h^2)>=1/h^2 and h<=1. There is no hard bandwidth cutoff.

Lean verifies the actual C-infinity profile and the scalar flat amplitude,
but NOT this joint multivariable gluing/derivative induction. That step is a
written proof and must not be described as fully kernel verified.

Here is an ALL-SCALE noise/risk separation for this one source and sensor.
For every 0<eta<=1/4 set public noise level

    h_eta=H0 eta/8,
    a_eta=exp(-1/h_eta^2),
    L=ln(32/eta),
    nu(eta)=a_eta/(16 sqrt(L)),
    q=1.                          (L5)

Noise is the SAME for both policies. It vanishes super-polynomially as eta
vanishes. The SAME fixed two-read adaptive policy takes one read at zero then one
read at its clipped estimate, and outputs sign of the difference. It does
not use the unknown h or |b|.

For h>=h_eta, a(h)>=a_eta. If both errors have magnitude <=a_eta/8, the second
point is in the plateau, since a_eta/8<=h_eta/8. The sign term has magnitude
|b|a(h)>=a_eta/2, whereas the difference of errors is <=a_eta/4. Thus it is
correct. The union error probability is <=4 exp(-q a_eta^2/(128 nu^2))
=4 exp(-2L). The conditional patch loss is <=16 exp(-2L)=eta^2/64<=eta/2.
For h<h_eta, bound loss by 4; the source mass is h_eta/H0=eta/8, costing at
most eta/2. Therefore

    R_ad <= eta/2+eta^2/64 <= eta,    K_ad=2.             (L6)

This is risk on the complete source and complete Gaussian distribution.

For ANY K-call preselected policy, even giving x,h,|b| for free AFTER all the
measurements, its miss risk remains at least 1. For each h, coverage is <=4Kh.
For K>=1/(4H0)=4, integration over the SAME fixed uniform h law gives

    R_pre >= (1/H0) integral_0^(1/(4K)) (1-4Kh) dh
           =1/(8KH0)=2/K.                            (L7)

For K<4, the lower is 1-2KH0>=1/2, so it cannot attain eta<=1/4. Consequently
achieving the same eta requires K_pre>=2/eta. This lower is independent of
noise; it holds even for noiseless values at the chosen points. The adaptive
upper and preselected lower therefore show a strict constant versus
inverse-risk sample-order gap along (L5), with a fixed three-dimensional
positive-volume source, fixed smooth sensor, all continuous actions, and one
persistent sign-patch bit. This is a two-call upper, not a claim that two is optimal among all possible
policies at every eta. It also implies that this fixed two-call policy has risk
tending to zero as noise tends to zero; every fixed preselected K retains a
positive miss floor. The lower allows arbitrary
real patches, so no coefficient-storage loophole supports the result.

## 4. What this changes and what it does not

The tree restriction is not necessary for an advantage: an observable locator
and a localized sign can create it on a low-dimensional smooth waveform.
Absolute C-infinity derivative/energy bounds do not rule it out. This is
compatible with GEOMETRY.md: compactly supported translated profiles have
infinite action rank. To see this directly, choose any n distinct centers with
separation greater than 2h, using a sufficiently small allowed positive h.
The n sign-difference response functions have disjoint supports and nonzero
values at their respective centers, so they are linearly independent. This
works for every n inside the same fixed state family. No finite Fourier interpolation can implement their
nonzero plateau and exact zero open region.

The extreme noise curve is a material price, not a cosmetic constant. The
flat amplitude becomes smaller than any fixed power of width. Numerical
hardware at ordinary floating precision cannot represent (L5) at small eta;
we report logarithmic noise values instead of pretending to simulate it.
The matched width-slice law (L3) is valid at all positive noise levels, but
does not by itself settle the fixed-source asymptotic rate at FIXED nu>0.

Nor is this a hard-bandlimited example. Finite periodic Fourier bandwidth is
covered by the nonadaptive replacement theorem. A Fejer variant with bandwidth
B increasing with scale would be a DIFFERENT family; it is not needed or
claimed here. Ordinary nonperiodic bandlimitation needs its own analysis.
Finally, arbitrary integral/coded probes can bypass point locality, and an
initial cache of the locator can replace the first adaptive observation.
These changes are outside the legal point-sampling model, not counterexamples
to its stated bound. The energy bound above is waveform energy; an ideal point
sampler is not an L2-normalized finite-width measurement kernel. The protocol
also assumes real-valued readout/workspace and enough digitization precision
to subtract the locator baseline. Only the final sign is persistent; no
hardware precision bound is asserted. Both protocols share these capabilities.

## Evidence

`Locality.lean` checks 22 component statements, including actual smooth
profile/flat amplitude definitions, full-volume sign guards, exact finite
coverage arithmetic and a strict finite risk gap. It does not yet formalize
Lebesgue union lengths, conditional Bayes loss integration, Gaussian/KL
operational assembly, or joint smooth gluing at h=0. `check_locality.py` runs
the actual fixed two-read policy and a strong preselected comparator with
post-measurement free x. Floating simulations are separate from the proof;
(L5)-(L7) are written analytic results, not numerical extrapolations.
