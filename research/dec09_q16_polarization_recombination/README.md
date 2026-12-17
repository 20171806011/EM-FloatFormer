# Q16: coherent device × environment recombination can fail on a connected panel

A receiver can have seen one environment, and a second receiver can have
seen the held environment, with perfectly matched shared training spectra.
That does **not** imply prediction of the missing receiver × environment
cell, even within a simple physically realizable linear model. In this
model the missing condition is a relative **polarization** calibration.
Unknown common timing in each batch can absorb genuine differential
receiver phase, in an exact finite group determined by the tone spacing.
A new measurement of the correct calibrated ray, not more rows of the
same alternating shape, removes the ambiguity.

This is different from [the prior scalar product and calibration graphs](https://github.com/20171806011/EM-FloatFormer/blob/7796e0187468ce9897b9f07b9b7c9f52b4a8b8af/research/dec09_q16_calibrated_closure/README.md)
and [the DICHASUS receiver-view support audit](https://github.com/20171806011/EM-FloatFormer/blob/cf6352b20dd85a16937ecffc9d643fd1aba3ea24/research/dec09_q16_dcxx_crossed_split/README.md).
It neither extends that data split nor assumes the two arrays see the
same incident Jones vector. For general background on the physical
representation see [Hamaker, Bregman & Sault, *Understanding radio polarimetry. I*](https://aas.aanda.org/articles/aas/pdf/1996/07/dst6484.pdf).

## 1. Protocol: two coherent receive channels and independently referenced batches

Use two serial-identified linear receiving chains A and B. Each preserves
two simultaneously sampled coherent polarization-port amplitudes.
At the same capture reference plane the stable device response is an
unknown invertible complex 2×2 Jones matrix $J_D$, held **constant over
the declared band and through both exposures**. The environment incident
field for a particular symbol/state and tone is a nonzero two-vector
$h_{j,k}$. The fitted A/B pair in period j sees the same field at
the same matched time/state, polarization reference plane, and frequency
$f_k=f_0+k\Delta f$ (integer k; missing bins allowed).
This can be arranged with a reference-plane two-port splitter and
independently referenced gain and timing in the two receive chains.
Comparing two separated antennas, different transmitter positions,
or asynchronously drifting realizations does not automatically satisfy it.
After accounting for fixed device matrices, the paired exposures may
differ at most by an admissible **batch-common** gain and linear phase;
otherwise the full amplitude/phase theorem below does not apply.

An analogue front end may contribute fixed differential gain and phase
between its two ports, already inside $J_D$. The **session** nuisance
is different: a single shared factor $g_{D,j} q_{D,j}^{\,k}$ on both
ports, $g_{D,j}\ne0$ and $|q_{D,j}|=1$. The gains and phase ramps are
unknown independently across capture, devices, and batches, but not
independent **per port** or **per tone**. A known common sounder epoch
is a distinct extra calibration, reported separately. If port gain,
phase or mixing changes arbitrarily between batches or tones,
fit the changing hardware law or do not claim this transfer result.

After absorbing the A/B nuisance ratio, the observed calibrated-pair
law is
$$
 y_{j,k}=g_j q_j^k\, M x_{j,k},\qquad
 M=J_BJ_A^{-1},\quad g_j\in\mathbb C^\times,\ q_j\in U(1).
$$
Write $[x]$ for the projective Jones ray of a nonzero x.
We observe B on training environments and A on both those and the
held environment. B on the held environment is sealed. Its A record
$x_{*,k}$ may be used, but not any B held samples, calibrations or
derived scores. Predict the set of coherent B vectors $M x_{*,k}$
**up to one common nonzero gain and one common phase ramp** on the
whole target batch; neither absolute gain nor cross-batch global phase
is promised. One target task is the per-tone analyzer power fraction
$P_+(v)=|v_1+v_2|^2/(2\|v\|^2)$. This is unchanged even by any
individual scalar on that vector, so it does not require whole-target
coherent equivalence. Keep this scalar task separate from the full
coherent trace quotient. Projective fit alone suffices when there are
at least three distinct matched rays; merely matching the A/B ray
at each tone without constraining any changing scalar transfers
does not validate the two-ray spectral-spacing argument.

## 2. Exact partial identification from the training panel

Assume the stipulated model is feasible, and let $M_0$ be one
feasible relative matrix. Two feasible matrices differ by
$M'=M_0 H$, where every fitted ray is an eigenline of H:
this follows by taking the ratio of the two fitted nuisance
factors at the same tone. Conversely, an H that acts by factors
on fitted rays and whose factors equal one admissible gain/ramp
per batch yields exactly the same training observations.

* **Three distinct fitted rays.** H is scalar. Two independent
  eigenvectors form a basis; the third has both coordinates
  nonzero, so its eigenvector equation equates both eigenvalues.
  Hence every held spectrum (at the same band) is identifiable in
  the declared quotient. A single shared environment can contain
  the required three distinct directions, or they can come from
  separate matched sessions because this case uses only rays.
  With zero fitted rays arbitrary invertible H is free. With one
  fitted ray the target is fully identified precisely when its
  tones all use that ray: H is scalar on that line but some H
  fixing it move any different ray. These statements concern
  full quotient/targets, not every possible loss invariant.

* **Exactly two distinct fitted rays.** Choose their ordered
  A-coordinate basis $u_0,u_1$. Relative to a global scalar the only
  possible H is $\operatorname{diag}(1,z)$ in this basis with
  $z\in\mathbb C^\times$. Label the two tone sets $K_0,K_1$ per
  batch. If either is empty, z is unconstrained in that batch.
  Otherwise choose $k_0\in K_0,k_1\in K_1$ and put $m=k_1-k_0$.
  Let d be the gcd of **all absolute within-class tone differences**
  from both sets, with d=0 for an empty difference list. Every
  mixed batch has m nonzero because a tone has one nonzero ray.
  The exact surviving multipliers in this batch are
$$
 G_j=
 \begin{cases}
 \mathbb C^\times,&\text{one (or neither) of these rays only},\\
 U(1),&\text{both rays and }d=0,\\
 \mu_{\,d/\gcd(d,|m|)},&\text{both rays and }d>0 ,
 \end{cases}
$$
  where $\mu_n$ is the group of nth roots of unity, including
  $\mu_1=\{1\}$. Indeed a compensating nuisance has to be constant
  within each class, so $q^d=1$ if d>0 (Bezout); at the anchors
  it has to satisfy $q^m=z$ and the complex gain then fixes
  its value at $k_0$. These conditions suffice at every other
  tone. When d=0 the power map $q\mapsto q^m$ is surjective
  on the unit circle. For d>0 its image on $\mu_d$ has exactly
  $d/\gcd(d,|m|)$ elements, by the order of the m-step generator.
  Changing the selected anchor changes m by multiples of d,
  so the result is independent of that choice. If using inverse
  compensating factors, this replaces z by $z^{-1}$ without
  changing the group.

  Take $G=\bigcap_j G_j$ across **independent** fitted batches.
  Mixed constraints never come from two single-ray batches with
  separate gain and timing. Finite groups intersect by gcd, so
  two weak independent batches leaving $\mu_2$ and $\mu_3$
  together leave only 1. Feasibility is essential: if no
  $M_0$ yields the admitted laws on fitted data, reject the
  model rather than report an unidentified prediction.

  If any held tone has a superposition of the two fitted rays,
  any nontrivial z moves its projective ray. Thus the full
  spectrum is identified if and only if $G=\{1\}$. If all held
  tones belong to the two fitted rays, their **individual** rays
  are always identified; their **joint** coherent spectrum is
  identified exactly when $G\subseteq G_*$, computed from the
  held A-tone schedule by the same rule. In fact the set of
  compatible held coherent equivalence classes is exactly the
  quotient $G/(G\cap G_*)$. In the case of a held superposition
  one can take $G_*=\{1\}$. All alternatives in G can be realized
  by replacing B's device matrix with the alternative M and
  compensating the reference factors in each training batch;
  no observation of the held B trace was used.

This is a statement about an invertible two-channel device and
restricted propagation comparison. It is not rank-one completion
on an A×environment table. It separates multiple distinct **tone
directions inside one environment**, repeats retaining the same
subgroup, absolute fit reference, and choice of target. Collecting
more tones in their current pattern need not improve identification.
If any one verified mixed batch provides the exact relative ramp q
instead of letting it float, and both lines are present there,
the nuisance ratio cancels per tone and forces z=1; it does not
need to fix the overall common complex gain.

## 3. Physically realizable identical-training counterexample, sharp repair

Let A be identity and consider two possible fixed B front ends
$M_+=I$ and $M_-=\operatorname{diag}(1,-1)$. Both are passive unitary
Jones transforms. The fitted environment X has two coherent paths:
$$
 h_X(k)=(u_0+u_1)/2+e^{-2\pi i k\Delta f\,\tau}(u_0-u_1)/2,
 \qquad \tau=1/(2\Delta f),
$$
with orthogonal known polarization-basis vectors $u_0=(1,0)$,
$u_1=(0,1)$. A constant carrier phase at either delay is already
inside its path coefficient. This can be a split two-path test
fixture; it is not asserted to hold on a real distant corridor.
For example $\Delta f=10$ MHz gives a causal path delay of 50 ns.
At even integer k the incident vector is $u_0$, at odd k it is
$u_1$. Observe tones 0,1,2, or every integer tone. In the minus
world B's common batch ramp $q^k=(-1)^k$ fixes **both entire
observed complex port values** at every tone, exactly matching
the plus world. Both g may be 1. Consequently same-grid repeated
reads whose error law depends only on the same mean report cannot
resolve the alias. This is not a file-ID or envelope trick.

The held environment Y is a separate matched path with incident
$w=(1,1)$ at a predeclared tone; A observes it and B is hidden.
B's true normalized plus-analyzer fraction is 1 in one world
and 0 in the other, even allowing arbitrary target g and q.
Every prediction from the complete allowed fit and target-A
data has worst-state absolute error at least 1/2 and squared
error at least 1/4, even for randomized predictors by convexity.
Midpoint meets both on this pair. The fitted rectangle is
connected and fit data may be exact. As a comparison, if the
held environment itself only repeats the alternating two rays,
the full coherent prediction up to its own nuisance **is**
identified in both worlds: its own group contains $\mu_2$.
If a held two-ray batch has consecutive same-ray tones and
contains both rays, the sign does change its joint coherent
signature although its individual analyzer fractions do not change.

**One targeted certificate is sufficient and, in the ambiguous
case, zero cannot suffice.** In a separate predeclared calibration
path Z inject a nonzero superposition of both fitted rays, and
record one **matched two-component direction** on both chains at
one common tone. This gives the third pair of rays. It may have
any nonzero unknown common complex gain; it does not require
access to B×Y or absolute amplitude. A fixture that supplies the
A-coordinate ray independently can instead read its B direction
once. Count both physical reports if neither direction is
certified. On the sign pair above, a balanced coherent in-phase
input in Z yields plus fractions 0 versus 1, so one calibrated
scalar analyzer read with deterministic absolute error
$\eta<1/2$ already separates. This strict threshold is sharp for
that one read; at $\eta\ge1/2$ the report 1/2 is allowed by both.
It does not save an uncalibrated amplitude meter: an arbitrary
within-ray complex scale is not the desired certificate.

For a different third-ray input $(a,b)$ on this same sign pair,
the **fixed plus analyzer** only sees a gap
$2|\operatorname{Re}(\overline a b)|/(|a|^2+|b|^2)$; a quadrature
superposition can leave it blind although two simultaneous
coherent ports still distinguish the rays. Lock both relative
port phase and the predeclared analyzer rather than treating any
scalar projection as the full certificate. A delay certificate
fixing q in the original genuinely mixed batch is a different
one-reference remedy. Alternatively, a second shared two-path
batch can use $\tau=1/(3\Delta f)$ and appropriate path coefficients
to have $u_0,u_1,u_0$ at sampled indices 0,1,3. Explicitly, for
$z=e^{-2\pi i/3}$, set $h(k)=u_0+(z^k-1)(u_1-u_0)/(z-1)$.
This leaves $\mu_3$ alone, but breaks the original sign with
no absolute amplitude or common phase across the two batches.
One more repeat of only the old pattern cannot. If using
an additional intermediate tone from X instead, verify it
is a third ray, and declare the refined common frequency raster
and the flat-device range before measuring it.

## 4. What can be falsified in real use

Freeze the device serial/gain settings, reference plane, frequency
raster, train/held batches, target-A access, and fit/score tolerances
before acquisition. Log which simultaneously received two-port
reports are truly paired and whether the cross-port reference is
stationary. Order the controls:

1. Fit a relative Jones mapping on supported shared calibration
   batches and predict the unsealed A-to-B target quotient or
   gauge-invariant analyzer fraction. Record nonidentification
   rather than choose an arbitrary sign from training data.
2. Compare a same-pattern extra-tone or repeat arm to the independent
   third-ray (or relative timing) arm. They need not have the same
   calibration cost; count paired port samples, time, and anything
   already independently known in each.
3. Use B×Y only at adjudication, from the matched parent condition
   and at the frozen target time, reference plane, and tone.
   Known powers of the bench pilot are not the held response.
   Any independent extra matched direction need not agree with
   the fitted Jones matrix; three exact distinct ray pairs alone
   can always fix a projective interpolation and are not empirical
   validation. An extra held ray gives a check via invariant
   cross-ratio
   $\det(u_1,u_3)\det(u_2,u_4)/[\det(u_1,u_4)\det(u_2,u_3)]$
   for distinct rays. It must agree between chains because both
   determinant and individual ray gauges cancel. This checks
   the projective part, not gain or delay truth. A discrepancy
   beyond measurement error rejects the modeled transfer, not
   the physics of arbitrary receivers; report out-of-support
   pairs, near-zero rays and reference failures separately.

No waveform was transmitted, collected, or browsed in this task.
This is a bounded model and test design, not observed performance
on a general building, an actual receiver, or an existing RF
dataset. In particular no outside witness bench, paired Jones truth
or coherent interval from a sealed recording has been opened.

## 5. Reproduction and formal scope

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true Recombination.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 kernel checks 11 declarations: arbitrary cyclic
same-ray constraints compress to the spacing gcd; independent
group intersections and a general upper bound on the image
order in integer phases; period-2 and period-3 witnesses
and closure; integer third-ray rigidity; exact slope,
alternating alias, analyzer separation and report overlap.
The complex field/Jones proof, converse for the image group,
real tolerance, and physical correspondence are written,
not advertised as end-to-end formalization.
The independent Python replay exhaustively compares finite
phase schedules with direct raw-slope enumeration and uses
exact rational arithmetic in $\mathbb Q(\zeta_6)$ for both
two-path fields, held ambiguity, and reference controls.

