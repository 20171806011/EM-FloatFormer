# A2 Gaussian stage: rigorous regimes, finite bounds, and the remaining gap

Parent result: the uniform curvature stage was independently committed and
published as `e7efadf44edbeb4931859decf608432a3a6baf2d` before this extension.
This is a staged research result, not a claimed solution of the entire
three-parameter rate function. Lean coverage is specified at the end.

## 1. Noise, information and timing

Keep the exact A2 source and question protocol from `CURVATURE_PROOF.md`.
The encoder observes the **exact** state (s,v,z), and knows public
(epsilon,delta,sigma), but neither the late question nor future noise.
It forms one fixed-length M. After learning (M,t), the receiver chooses one
a=a(M,t) in [0,1]. It then sees exactly

    Y_a = v-a s + sigma Z,      Z ~ N(0,1),

where Z is independent of the source, cache and any pre-observation seed.
It estimates T_t=z-t F_delta(s) from (M,t,Y_a). The action cannot depend on
unseen noise or raw state. There is no second reading, no post-observation
message and no accumulation of earlier query observations. Each query is
scored separately under

    sup_t E_{source,noise,seeds}[(estimate_t-T_t)^2] <= epsilon.

The two endpoint tests in a converse are coupled with independent fresh
Z0,Z1, each having the required marginal. This is a proof coupling, not an
extra observation available to the actual receiver. The question is an
external index, not an additional source-dependent communication channel.
Write b_sigma(epsilon,delta) for the resulting minimum. Let r=sqrt(epsilon)
and B(r,delta)=log2(1/r)+(1/2)log2(1+delta/r).

If the encoder instead sees only a noisy initial observation, its Bayes
risk given that observation and the allowed extra sample can impose an
irreducible floor. Such a model requires specifying that initial channel;
it is not the A2 model studied here. We do not silently assume one.

## 2. Finite bounds that are established

For small r>0 and all delta in [0,1], with absolute constants:

    b_sigma >= B(r,delta)-C,                                     (G1)
    b_sigma <= 2 log2(1/r)+C.                                    (G2)

For sigma>0 also

    b_sigma >= 2 log2(1/r)+log2(min(sigma,1))-C.                   (G3)

Combine (G1),(G3) by taking their maximum. At sigma=0 omit (G3), or
interpret log(0)=-infinity. These constants do not depend on delta, r or
sigma. The lower bound is meaningful even for message-dependent actions
that coincide or have arbitrarily small separation.

A sharper constructive upper bound holds whenever rho>0 satisfies

    rho^2 + (1+2 delta)^2 sigma^2 <= r^2:
    b_sigma <= B(rho,delta)+C.                                   (G4)

It follows that, uniformly on 0<=sigma<=r/6,

    b_sigma = B(r,delta)+O(1).                                   (G5)

For every fixed sigma>0,

    b_sigma = 2 log2(1/r)+O_sigma(1)
            = log2(1/epsilon)+O_sigma(1),                         (G6)

uniformly in delta. For sigma bounded below by a fixed positive constant,
the remainder is uniform over that entire range, including sigma>=1.
There is **no positive error floor independent of the cache size** under
this exact-state-encoder model; (G2) reaches any positive epsilon.

## 3. Proofs and the cache/noise distinction

### Noiseless comparison and noise monotonicity

A receiver with a less noisy observation can add independent Gaussian
noise after its action to simulate a noisier observation. The action rule
is unchanged. Thus b_sigma is nondecreasing in sigma, and (G1) follows from
the noiseless theorem. If deterministic readers are preferred, average the
simulated output conditionally and use Jensen. Outputs can first be
clipped to a fixed interval containing all targets, ensuring integrability.
This argument uses source-independent added noise, not side information
about the state.

### Exact risk of the tangent code

Use the stage-1 codec at deterministic error radius rho, choose a=t, and
insert Y_t into its decoder. If e_t is its noiseless signed error and
c=1+delta exp(s0), the signed error is exactly e_t+c sigma Z. Since the
cache and s0 precede the noise,

    E[(e_t+c sigma Z)^2] = E[e_t^2] + sigma^2 E[c^2],               (G7)
    1 <= c <= 1+2 delta <= 3.

The zero cross term follows by conditioning on the source. The first term
is the quantization/Taylor error of this particular cache, bounded by
rho^2. The second is the observation-noise contribution of this particular
unshrunk decoder. `Gaussian.lean` proves the standard-normal second moment,
the conditional integral identity and its outer-expectation version using
the actual Mathlib Gaussian measure, rather than assuming Gaussian moments.
(G7) gives (G4). Taking rho=r/2 and sigma<=r/6 bounds risk by r^2/2 and
changes B by at most 3/2 bits, giving (G5). More generally any fixed ratio
c_noise<1/(1+2 delta) permits a positive constant fraction rho/r.

The noise term in (G7) is at least sigma^2 for this decoder. This does not
prove an optimal-cache floor: another encoder may store the target
coordinates directly. Nor does (G7) identify the Bayes-optimal reader for
the same cache. These distinctions are essential near sigma comparable to r.

### Direct coding disproves a universal noise floor

Quantize z in [0,1] and u=F_delta(s) in [delta,L+2 delta], each with interval
length <=r and midpoint representatives. On query t return zq-t uq,
ignoring Y. For every source and all t in [0,1], the absolute error is
<=r/2+t r/2<=r. There are at most

    (1+1/r)(1+(L+delta)/r) <= C/r^2

messages. This proves (G2), independently of sigma. The pointwise error
bound is `ignore_sensor_error`. Thus a claim that epsilon<sigma^2 is
unreachable for every b is false in this model, even when delta=0.
A noisy initial encoder or a restriction to a particular scalar cache
would be a different experiment.

### All-code noisy lower bound

This is a continuous integral argument; the final operational assembly is
written, not fully formalized. Put q=4r. By Markov, the probability either
endpoint error exceeds q is <=1/8. Also P(|Z0|>4 or |Z1|>4)<=1/8 by their
unit second moments and the union bound. Hence simultaneous endpoint
accuracy and bounded noise have probability >=3/4 (we only need >=1/2).
On this event both observed values y0,y1 lie in

    J_sigma=[-L-4 sigma,L+4 sigma],  |J_sigma|=2L+8 sigma.

Fix a message m and its actions a,b, and discard its encoder cell. With
answer functions f(y0),g(y1), accuracy restricts the continuous (s,z) pair by

    |z-f(y0)|<=q,   |z-F_delta(s)-g(y1)|<=q.

F'_delta>=1. Projection onto s has diameter <=4q, and the z interval has
length <=2q, so this set has Lebesgue area <=8q^2. This holds for arbitrary
measurable answer functions and is checked as `demand_band_area` once the
expansion bound is supplied (`Curvature.expanding`).

Let phi_sigma be the N(0,sigma^2) density. Conditional on s,v and the fixed
message actions, the joint observation likelihood is

    phi_sigma(y0-v+a s) phi_sigma(y1-v+b s).

Integrate out v. Extending its interval to the whole real line and bounding
one Gaussian factor by its maximum gives, uniformly in s,y0,y1,a,b,

    integral_R phi_sigma(y0-v+a s) phi_sigma(y1-v+b s) dv
       <= 1/(sqrt(2 pi) sigma).                                  (G8)

This uses only normalization of the other factor. `likelihood_overlap`
proves exactly this variance-parameter version as a Lebesgue integral,
uniformly over both means. In particular the factor is 1/sigma, not the
weaker 1/sigma^2 from two separate density bounds.

The source density is <=4. Fubini/Tonelli, the target-area bound and the
observation box therefore bound a single message's good-event mass by

    32 q^2 (2L+8 sigma)^2 / (sqrt(2 pi) sigma).

For 0<sigma<=1 this is at most C0 q^2/sigma, with the absolute constant
C0=32(2L+8)^2/sqrt(2 pi). Summing over at most 2^b messages gives

    2^b >= sigma/(32 C0 r^2).

This proves (G3) for sigma<=1. For sigma>=1 use noise monotonicity and the
case sigma=1. There is no division by the action gap anywhere. The same
argument conditions on independent coding/action seeds and averages, so
randomized codes do not evade it. Combining with direct coding proves (G6).

## 4. What the present bounds do and do not determine

For delta=epsilon^alpha (alpha>=0), the noiseless slope is

    theta_curv=1/2+max(1/4-alpha/2,0).

If sigma=o(r), this remains the noisy slope, including theta_curv=5/8
on the requested alpha=1/4 path. If sigma=c r with c<=1/6 the same holds;
(G4) also handles other constants when its strict noise budget is feasible.
If sigma is fixed and positive, the slope is 1.

For sigma=c epsilon^(eta/2), 0<eta<1, our established statement is only

    max(theta_curv,1-eta/2) <= liminf b_sigma/log2(1/epsilon)
      <= limsup b_sigma/log2(1/epsilon) <= 1.                      (G9)

The gap in (G9) is generally nonzero. We do **not** claim a formula obtained
by adding log(sigma/r) to the curvature term or by interpolating the two
endpoints. Neither follows from the original A1 graph theorem, whose
observations, requested coordinates and decoder information differ.
At sigma comparable to r with a large constant, (G7) alone does not certify
a sharp upper bound either. A genuine lower-noise-sensitivity code or a
stronger obstruction is needed. This includes constant-sensitive behavior
near the apparent noise budget boundary; it has not been decided here.

Next concrete problem: construct a continuous-query code in r<<sigma<<1
or prove an additional lower bound coupling curvature and the noisy
likelihood; keep arbitrary measurable cells and arbitrary action gaps.
Proving only a finite endpoint or fixed action-grid result would not close
that problem. The existing continuous lower bounds can be used as tests
for any proposed construction.

## 5. Kernel and numerical scope

`Gaussian.lean` formalizes the true Gaussian second moment and conditional
risk identity; source-then-noise risk decomposition; sufficient noise-budget
algebra; a counterexample mechanism to a model-wide noise floor; Gaussian
density/overlap bounds; continuous two-target area; and the final algebraic
covering implication. `VERIFICATION.md` records actual builds and axioms.
The explicit finite quantizers, noise-channel comparison, endpoint Markov
coupling, complete measurable adaptive protocol and Tonelli assembly into
(G1)--(G6) remain written proofs. No `sorry` or custom axiom stands for them.

`check_gaussian.py` checks the implemented decoder's decomposition on
seeded continuous sources, compares actual sampled Gaussian errors with
its exact conditional expectation, and verifies the direct-code bypass.
Those outputs are simulation evidence, not an empirical estimate of the
optimal rate or a theorem about real recordings. No host-model training or
real-recording replay is part of this stage.
