# Stage 2C: computation can be expressible but its correct update unidentified

## Three answers

**New:** two smooth linear mechanisms give identical outputs and losses
on every available probe, yet need weight changes of opposite signs to
improve a family of unseen tasks. The sum of their new risks is exactly
2(1+w^2), so no update rule based only on that feedback can guarantee a
strict improvement for both. A single off-subspace noiseless probe resolves
this particular ambiguity.
**Excluded:** "an exact multiplication/filter circuit exists, and a few
probes fit, therefore the learned local weight block benefits unseen
tasks." Circuit existence, adequate retained information and identification
of the correct circuit are three different requirements.
**Rethink:** the next probe should excite the *unidentified mechanism
direction*, not merely repeat a well-fitted task. Which directions matter
must come from a stated mechanism class and the intended task family.

## 1. Local arithmetic that really is available

Sources and qualifications are in SOURCE_AUDIT.md. With actual real SiLU,

    SiLU(u)*v+SiLU(-u)*(-v)=u v                         (F1)

holds for all real u,v. `FeedbackComputation.silu_product` proves the
identity using exp(-u)=1/exp(u), without a sigmoid-complement assumption.
Thus two correctly wired SwiGLU neurons can multiply two supplied scalar
features. Four pairs implement a planar rotation when cos(theta) and
sin(theta) are supplied. This does not compute trigonometric features
from a raw angle, identify the feature directions, undo arbitrary
normalization, or prove finite-precision host behavior.

For a *Gaussian* scalar prior of supplied mean mu and variance p>0 and
a linear Gaussian observation y of precision rho>0, the mean update is

    mu_new=(mu+p rho y)/(1+p rho)
          =mu*(1-K)+K y, K=p rho/(1+p rho).             (F2)

The rational identity is checked also at rho=0 (the no-observation
boundary, not a finite-variance Gaussian channel). Its Bayesian interpretation requires
that prior/likelihood model. The prior precision must be available and
updated; remembering only mu is not sufficient. For example p=1 and
p=2 at rho=1 require gains 1/2 and 2/3. Matrix W1's one-step identity
also requires an isotropic key covariance, which a generic update does
not preserve. M3's exact phase posterior uses the appropriate likelihood
integrals rather than declaring the circle-valued state Gaussian.

The local algebra is useful after its operands and interpretation have
been established. It cannot by itself show what an unobserved mechanism
is, or certify that an unknown frozen host exposes those operands.

## 2. Three strict failure types, with separate remedies

### A. Information destroyed before readout

Take equally likely states with targets +1 and -1, the same message,
and identical allowed observation laws. Every (possibly randomized)
reader has average squared risk at least 1: for every common output d,
((d-1)^2+(d+1)^2)/2=1+d^2. No extra computation recovers the lost sign.
A changed cache that preserves the sign, or a fresh observation whose
law depends on the sign, can help. Repeating a sign-insensitive sensor
cannot. The general squared two-point kernel is checked in
CellExperiment.lean; applying it to the identical-law expectation is
written. The actual cached-waveform de-rotation collision rerun in
SOURCE_AUDIT.md is an instance of this information-loss mechanism.

### B. Information present, reader lacks the operation

Let u,v be independent uniform signs, and store both faithfully (two
bits). Target uv. For the restricted affine reader a u+b v+c,

    E[(a u+b v+c-uv)^2]=1+a^2+b^2+c^2>=1.              (F3)

The four-corner identity and lower bound are fully checked algebraically.
A reader with (F1) outputs uv exactly. Alternatively, a cache supplying
the precomputed uv feature makes a linear reader exact. For this known
single target, one product bit suffices; for a later task family the
encoder must preserve every needed feature or enough operands to compute
it. This is a concrete computation/cache substitution under a restricted
reader. It is not an impossibility for arbitrary measurable decoders or
for all frozen attention/SwiGLU hosts.

### C. Operation expressible, feedback does not identify its setting

Mechanisms are f_+(x1,x2)=x1+x2 and f_-(x1,x2)=x1-x2 on a compact square.
A local weight block can express h_w(x)=x1+w x2; the baseline is w=0.
All probes lie on x2=0. Both mechanisms return exactly x1. Every w also
has identical zero squared probe loss, and its probe gradient in w is
zero. Retaining all probes and all inputs therefore does not reveal the
mechanism. It is not a cache-size or expressivity failure.

On an unseen task at (0,1), the two risks are R_+(w)=(w-1)^2 and
R_-(w)=(w+1)^2. Both baseline risks are one, and

    R_+(w)+R_-(w)=2(1+w^2)>=2.                        (F4)

Strict improvement of the first requires 0<w<2; of the second requires
-2<w<0. No common w works. If an algorithm randomizes, identical feedback
gives the same law of w in both worlds. Integrating (F4) still prohibits
strict expected improvement in both. The conclusion holds also for an
unseen family with x1=0 and E[x2^2]>0, multiplying the risks by that
second moment. Lean checks feedback equality, (F4), the incompatibility,
and the separating-probe algebra; the random-law extension is written.

## 3. What the next probe must distinguish

Choose x2=h!=0. The two outputs differ by 2h, so exact noiseless feedback
identifies which of the two mechanisms holds; setting w=+1 or -1 then
solves every task in this explicitly assumed family. This is a positive
one-probe guarantee for a two-mechanism class, not an arbitrary-host
transfer guarantee.

With independent N(0,tau^2) probe noise, the centered feedback is
N(+h,tau^2) versus N(-h,tau^2). Equal-prior optimal sign testing has error
Phi(-|h|/tau)>0; k identical independent probes replace |h|/tau by
sqrt(k)|h|/tau. These are written Gaussian testing calculations. A finite
noisy probe budget cannot supply certainty for this pair, though it can
supply a quantified error guarantee. Reusing a cached noisy probe is not
an independent replicate.

For a known linear mechanism family theta dot x, exact probe values at
vectors spanning U identify all task evaluations in U. They do not
identify a task vector outside U: choose a nonzero h in U-perp with
h dot x_task!=0, and theta+h,theta-h give identical probe feedback but
different task outputs. This span criterion makes the missing evidence
precise. Its two-dimensional instance is kernel-checked here; the general
linear-algebra statement is written only. For nonlinear model classes,
replace the span by the equivalence class of mechanisms consistent with
the actual probe experiment; no universal finite-probe guarantee is
asserted.

## 4. Relation to the original research question

The exact-state A2 encoder can remember target directions that tomorrow's
sensor cannot recover finely enough. At the critical scale, one tomorrow
reading still costs at least 7/8 log2(1/epsilon) cache bits; two fresh
readings reduce the coefficient to 3/4. This is a proven written example
of observation/cache substitution. A noisy encoder has an independent
information ceiling, demonstrated by the z-risk floor in TWO_READS.md.

Once the right information survives, a restricted reader may still lack
the multiplication or posterior update it needs. Supplying a computed
feature or modifying its computation can substitute in that case. Neither
change resolves two indistinguishable mechanisms requiring opposite
updates; an appropriately designed new probe or an additional justified
model assumption is needed. These statements are tied to the named
experiments and reader classes, rather than a guarantee for all models.
