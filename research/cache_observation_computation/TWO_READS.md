# Stage 2B: the second observation has a strict logarithmic value

## Three answers

**New:** for the original A2 source, delta=1 and sigma=sqrt(r), both
preselected-two-read and adaptive-two-read protocols have the written
asymptotic coefficient **3/4**. Single-read protocols require at least
**7/8** by Stage 1. Thus a second independent reading strictly replaces a
logarithmic number of cache bits in this precise model.
**Excluded:** a further coefficient improvement from adapting the second
action to the first noisy value, with exactly two reads in this model.
**Rethink:** the remaining adaptivity advantage might be O(1) or grow
sublogarithmically. Our bounds give only O(log log(1/epsilon)); we have
not proved an O(1)-bit comparison. Other sensors/sources may behave
otherwise. The one-read exact coefficient remains open.

## 1. Protocol held fixed except for the second action

Keep the source, exact-state encoder, message timing, targets and sup_t
expected squared risk from JOINT_NOISE_CURVATURE.md. Now exactly two fresh
independent noises Z1,Z2 are available per question. The preselected
protocol chooses a1(M,t),a2(M,t) before either observation. The adaptive
protocol chooses a1(M,t), then a2(M,t,Y1). Every action lies in [0,1].
Both read Yj=v-aj s+sigma Zj. There is no feedback to the encoder, no
additional message and no previous-question data. Independent seeds are
permitted in both classes. Write b_fix2 and b_ad2 for their costs.

For 0<r<=sigma<=1 we establish, with constants independent of r,sigma,

    2 log2(1/r)-log2(1+L/sigma)-C <= b_ad2 <= b_fix2
      <= log2(1/r)+log2(1+(sigma/r)*sqrt(log(64/r^2)))+C.    (T1)

The direct two-target code also caps the upper bound by 2 log2(1/r)+C.
At sigma=sqrt(r), (T1) gives both costs

    (3/4) log2(1/epsilon)+O(log log(1/epsilon)).            (T2)

The lower error is O(1); the displayed common O(log log) is a two-sided
bound, not a proof that the log-log term is necessary.

## 2. A preselected constructive code

Choose a1=0,a2=1. Then Y1-Y2=s+N, N=sigma(Z1-Z2), with variance
2 sigma^2. No estimate of v is required. Put

    Delta=r/16, Delta_z=r/8,
    K=ceil(4+(4 sigma/Delta)*sqrt(log(64/r^2))), H=K Delta.

Store floor(z/Delta_z) and floor(s/Delta) modulo K. These are formed
before the question. Let j=floor(s/Delta), c=j mod K. From Y1-Y2 pick
the nearest point of the lattice Delta(c+K Z); clip this point to [0,L]
to obtain s_hat. Set z_hat=Delta_z floor(z/Delta_z), and return
z_hat-t F(s_hat). The number of messages is at most
(floor(1/Delta_z)+1)K, giving the upper bound in (T1). If K exceeds the
number of possible j's, simply send j directly instead.

The true lattice point Delta j is within Delta of s. If
|N|<H/2-Delta, it is uniquely nearest, because any other congruent point
is H or more away. Thus |s_hat-s|<=Delta. On this good event, the
5-Lipschitz bound for F gives error <=r/8+5r/16<r/2, for every t in
[0,1] simultaneously. Outside it, clipping keeps |error|<=4 for r<=1.
The standard Gaussian tail bound gives

    P(bad) <= 2 exp(-(H/2-Delta)^2/(4 sigma^2)) <= r^2/32,

since H>=4 Delta+4 sigma sqrt(log(64/r^2)). Hence total MSE is at most
r^2/4+16(r^2/32)=3r^2/4. Nearest-lattice tie rules are irrelevant on
the strict good event and can be fixed measurably outside it.
Lean checks the two-sensor difference identity, congruence-to-lattice
relation, separation/unique-nearest/guard lemmas, reconstruction error,
and good/bad budget. Explicit floor quantizer assembly, Gaussian tail
bound and message counting are written steps, backed by a seeded
implementation check; a simulation is not the proof of the risk bound.

## 3. Adaptive lower bound: reveal v and a coarse s bin

Couple the t=0 and t=1 experiments, using independent fresh noises for
all four reads. Each may adapt its second action. Give v to a converse
genie; the original decoders can ignore it. The combined transcript H
and M provide estimates of z and F(s) from the endpoint outputs. Project
their difference onto [F(0),F(L)] and apply the inverse F. Expansion of
F gives E[(s_hat-s)^2]<=4r^2 and E[(z_hat-z)^2]<=r^2. The differential
entropy maximum at fixed second moment gives

    I((s,z);M,H | v,seeds) >= 2 log2(1/r)-C0.             (T3)

Here h(s,z|v,seeds)=h(s)+h(z) is a finite constant of the inherited
source; the error entropy bound is conditional followed by Jensen.
The genie does not require the encoder to know a late question.

It remains to bound what the four noisy reads can add **after** an
arbitrary M, including messages that correlate s,z and v. Reveal the
coarse bin W=floor(s/sigma) for this calculation. It has at most
1+floor(L/sigma) values, so H(W|M,v,seeds)<=log2(1+L/sigma).
Given W,M,v,seeds and the prior transcript, s still lies in an interval
of width at most sigma. The next action a is already determined by
that history; 0<=a<=1, so Var(a s|history,W)<=sigma^2/4. The next noise
is independent of the entire past. Gaussian maximum entropy therefore
bounds the conditional information from each new read by

    c0=(1/2)log2(1+1/4).

This argument needs neither Gaussianity nor connectedness of the
conditional state law. The noise is Gaussian; the input only has a
bounded conditional interval. Chain four reads, including their
history-determined actions (which add no information themselves):

    I((s,z);H | M,v,seeds) <= log2(1+L/sigma)+4c0.          (T4)

Combining (T3),(T4) with H(M|v,seeds)<=b proves the lower bound in (T1).
Independent coding/action seeds are conditioned on and averaged. The
bound applies even to a stronger protocol allowed to use the genie's v
in its actions, so certainly to the stated protocols. It also extends
to any fixed finite number k of reads, replacing 4c0 by 2k c0. Thus at
this precision path **any fixed k>=2** has the same 3/4 coefficient.
This does not cover k growing with precision or a stopping rule with an
unbounded number of observations.

The entropy/conditional-law chain is a written proof. Lean checks its
bounded-gain and final information-budget algebra, not differential
entropy or an entire adaptive experiment. This limitation is substantive
and recorded in VERIFICATION.md.

## 4. If the encoder sees a noisy waveform instead of the true state

For a concrete changed experiment let the encoder see only

    W=(s+tau U_s, v+tau U_v, z+tau U_z), tau>0,

with three independent standard Gaussians, independent of the source
and future sensor noises. It sends M=f(W); it never sees (s,v,z).
Keep the same later sensors v-a s+sigma Z and any finite number of
adaptive reads. Even granting the decoder **all** W, its later transcript
contains no information about z beyond W_z: z is independent of s,v,
and all later channels depend only on s,v and the history. Conditional
independence follows inductively through the adaptive action choices.

A strictly positive t=0 risk floor survives unlimited cache:

    E[(z_hat-z)^2] >= phi_tau(1)/12 >0,                  (T5)
    phi_tau(1)=exp(-1/(2 tau^2))/(sqrt(2 pi) tau).

To see this without an asymptotic approximation, write the joint density
of z in [0,1] and W_z=w. Restrict w to [0,1]; then |w-z|<=1 and
phi_tau(w-z)>=phi_tau(1). For every proposed value d (even randomized
using other data), integral_0^1(d-z)^2 dz=(d-1/2)^2+1/12>=1/12.
Integrating w over its unit interval proves (T5). Lean checks this
quadratic kernel; the conditional-independence and density integration
are written. The floor is a conservative bound, not the exact Bayes risk.

More bits can reduce the quantization loss relative to the information
in W; they cannot remove (T5). Neither can more original A2 sensor reads,
since those lack any z dependence. A fresh independent *z-sensitive*
measurement can lower this error, but it changes the available sensor
family and must be named as such. Under the original exact-state encoder,
(T5) does not apply: directly caching z and F(s) reaches every positive
error target. This is a genuine distinction between the two information
patterns, not a noise floor inferred from one particular tangent reader.
