# M8/Q7: a matched polarity intervention can separate lifetime from shared-old agreement

**Decision.** Two agreeing references, even under a common
balanced polarity challenge, need not tell whether a frozen
summary still describes its physical target. In this signed
two-reference model, use an **opposite-polarity** challenge
at the same registered age when both lineage regimes have the
same independently calibrated pair reliability. If those pair
reliabilities differ, one must cross the common and opposite
arms to get a guaranteed population certificate in the stated
arm class. Each scored episode still uses **two** reference
attempts. An entirely unaudited lineage component whose truth
can differ is a hard failure, not a reason to count more copies.
No device, data or model was run.

## What lifetime means and what the intervention touches

For each predeclared age t, C in {−1,+1} is the frozen summary,
and X_t in {−1,+1} is the physically defined sign at that
age. Set rho_t=E[C X_t] and error e_t=(1−rho_t)/2.
The report is the first **registered** age at which the error
exceeds a registered limit, or right-censored if no registered
age fails. No interpolation, irreversibility or monotonic
aging assumption is required. The estimand is cache correctness
for a physical fact, not the lifetime of a sensor's own output.
Use matched opportunities at each age (age/timing qualification
locked independently of the result and of the pilot
assignment). For sample inference, independent parent episodes
must be justified separately; two ports or repeated copies in
one episode are not such replicates.

A hidden lineage bit L_i marks whether reference slot i reads
the target at the requested actual epoch (L_i=1), or carries
an old reference bit B_i (L_i=0). B_1,B_2 can share an old
state and may have unknown relation to C or the current target.
The two *fresh* readings concern the **same actual X_t**;
their errors can be shared or independent. Drawing a different
aging state per read is a different estimand, not a source of
repetitions here. The two lineage bits may be correlated.
Choose a relative-sign arm s in {+1,−1} and a balanced private
coin J, with J_1=J, J_2=sJ. Before either reading, actuate
the signs on the two **reference paths after the target
aperture**, not by changing X_t, the cached C, or the
underlying target state. A fresh read is J_i X_t E_i;
a stale reading is B_i and does not react to this physical
challenge. This assignment and the arm do not alter the
lineage, accuracy, or age distributions. All the observed
random variables here are the binary reads, C, known age,
arm and coin, not a concealed lineage label or a referee
value. Output-side digital flips applied to already cached
bytes, or an actuator that changes the true target, fail
the contract.

At each age independently qualify the actual reference timing
and path identity, including within-epoch binding and signed
actuation at the fresh path. The model assumes matched
calibration of the following **distinct** quantities:

- Marginal fresh gain kappa_i>0: the conditional mean of E_i
  for a fresh port has this value given the state and lineage.
- Stale-stale pair product a>0: E[B_1 B_2 | 00]=a.
- Fresh-fresh pair product b>0: E[E_1 E_2 | 11]=b.
  This can be 1 even with noisy individual ports if the fresh
  bits share one error; if their sign errors are independently
  drawn with gains kappa_1,kappa_2, it is kappa_1 kappa_2.
  In comparable units a and b lie in (0,1].

These quantities must be bound to the same hardware/age
envelope using separate, genuinely forced old/fresh
calibration evidence. They cannot be inferred from agreement
of the unqualified scored pair. They may vary by age so long
as calibrated for each. Also require **mean exogeneity of
lineage for the held truth**: E[C X_t | L_i=1]=rho_t whenever
that event has positive probability. Independent physical
assignment of the relevant acquisition/availability mechanism
is a sufficient design motivation, not an inference from
device name, timestamps or two equal values. The formula
below can use the slightly weaker corresponding weighted
exogeneity of the two lineage marginals. This is a
transparent model assumption, not established provenance
about any actual archive.

## Exact positive boundary

At one fixed age let u=P(00), v=P(11), and D=E[L_1+L_2]=1−u+v.
Define, in registered arm s,
$$
 M_s=\mathbb E[Y_1Y_2\mid s],\qquad
 A_s=\frac{\mathbb E[C J_1Y_1\mid s]}{\kappa_1}
      +\frac{\mathbb E[C J_2Y_2\mid s]}{\kappa_2}.
$$
A truly fresh pair has product s E_1 E_2 because X_t²=1;
a stale pair contributes its calibrated old product.
Every mixed pair has exactly one factor J, so its average
is zero even with unknown correlation of B_i and X_t.
Similarly the dephased first moments retain fresh
contributions and cancel stale ones. Thus
$$
 M_s=a u+s b v,\qquad A_s=D\rho_t
$$
by mean exogeneity. A_i and M_s are measured moments, not
labels for an individual sample's provenance.

**Equal pair products a=b=g:** from only the balanced
opposite arm recover D=1−M_−/g and rho_t=A_−/D.
Shared polarity of the two physical references is not
the same as this deliberately opposed challenge: the
common arm estimates g(u+v), which loses the needed
difference. A matched pair can share a noisy common flip
and still qualify for the simpler opposed formula if the
actual calibrated products agree.

**Unequal or general known pair products:** two crossed
relative-polarity arms give
$$
 u=(M_++M_-)/(2a),\qquad v=(M_+-M_-)/(2b),\qquad
 \rho_t=A_s/(1-u+v).
$$
The design has two actual reference attempts per episode.
One relative arm uses two balanced sign patterns; two arms
mean **four** patterns assigned across episodes at the same
age, not four observations per episode. The two-arm result
does not claim a minimum over arbitrary more powerful
calibration or old-state observations; necessity below is
for choosing just one of the registered balanced relative
arms with this visibility.

D=0 leaves rho_t unidentified. For a registered error
limit delta, compare A_s with (1−2 delta)D; require positive
certified D and uncertainty intervals that establish the
desired sign, not merely a nominal ratio. With finite
audits the matched independent parent sample and the
calibration uncertainty must both be accounted for; these
algebraic population identities by themselves do not
certify a lifetime at small D, or substitute sign
telemetry for real lineage timing. A and D inconsistent
with the model are a failed qualification, not a zero
miss.

## Sharp full-observation law aliases

In all examples take C and a stale common B fair signs,
B independent of (C,X_t), and conditional
E[X_t|C]=rho_t C. The fresh signs have known
kappa_1=kappa_2=1/2. The hidden 01 and 10 probabilities
are equal, splitting 1−u−v. They are independent of
(C,X_t). Thus fresh marginal q=(1−u+v)/2. Conditional
on each *visible* C=c and J=j in each fixed s, the
two read means are j kappa q rho_t c and
s j kappa q rho_t c. The pair product is u+s b v:
the mixed contributions vanish already conditionally
since B is independent fair. For binary reads the
entire joint table is determined by those two means
and their product moment (Walsh inversion).
Consequently the following aliases match **all observable
outcomes**, not just mean agreement or a chosen scalar
score:

| Fixed allowed arm | Pair product b | World 1 (u, v, rho_t) | World 2 (u, v, rho_t) | Equals even conditioning on C,J |
|---|---:|---|---|---|
| Common, fresh error shared | 1 | (3/8, 1/8, 1/2) | (1/8, 3/8, 3/10) | q rho=3/16, product=1/2 |
| Common, fresh errors independent | 1/4 | (9/20, 1/5, 1/2) | (7/20, 3/5, 3/10) | q rho=3/16, product=1/2 |
| Opposed, fresh errors independent | 1/4 | (1/20, 1/5, 1/2) | (3/20, 3/5, 23/58) | q rho=23/80, product=0 |

All use a=1. Common fresh noise in the first row means
E_1=E_2 with marginal gain 1/2; independent fresh noise
in the other rows has the **same** marginal gain.
The unused relative arm distinguishes each pair. At the
late age, error is 1/4 versus either 7/20 or 35/116;
a 7/25 threshold lies strictly between. Put the same
safe early-age law (rho=3/4) in both worlds. Then one
world is right-censored while the other expires at the
late age, yet the entire two-age observed experiment under
its single allowed arm has the same law. Independent
parent repetitions of that same design cannot fix it.
This is not a claim about repeatedly re-actuating the same
episode with extra reads.

**If lineage may select on physical correctness, even both
arms fail.** Put probability one-half on each of 00 and
11, and no mixed pairs. In the fresh group set X=C in
both worlds, with the same calibrated read error. In
the stale group set X=C in world 1 and X=−C in world 2,
but the two stale responses still use the same old fair
B. Their complete observed law matches under **both**
arms despite true population errors 0 and 1/2. The
computed A/D is then only a freshness-weighted
correlation, not rho_t. A deliberately independent
matched-source receipt in that excluded stratum is
needed to claim population lifetime. More of the
same old-lineage data cannot substitute.

## Scope and checks

[Stage 8 M8](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ac264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M8_MEMORY_TRADEOFF.md)
models single-draw physical aging and discusses latent
reference origins, but does not use these relative-sign
conditioning arms for the frozen summary's correctness
rate. [3760e26a](https://github.com/20171806011/EM-FloatFormer/commit/3760e26a4a2ac02dc5e3e237687675eb4c7be62e)
prices independent full-row truth audits of a fixed
finite panel and contamination count; no full truth
row is obtained here. [Q7 novelty](https://github.com/20171806011/EM-FloatFormer/commit/9c631d62044b2679c2e9008ff33500ec11b73caa)
and [crossed calibration](https://github.com/20171806011/EM-FloatFormer/commit/8f455e39c61f8f66f43d7286b9580978230f4d64)
separate covariance confounds in a continuous matched
change model. [Q7 phase cycling](https://github.com/20171806011/EM-FloatFormer/commit/88e7d1a5bb2f8a7a10e4df0b528cdeb1ea856765)
distinguishes an individual physically actuated scalar
from stipulated forms of replay. This panel only
identifies a population cache-loss functional by matched
physical reference intervention; it is neither individual
freshness adjudication nor digital ancestry.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true LifetimeMasks.lean | cmp - lean-axioms.txt
! grep -Eqi 'sorryAx|warning:|error:' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Use pipefail. The independent exact replay enumerates
the complete binary observation laws, including mixed
lineage states, explicit identical-law worlds and the
non-exogenous case. Lean 4.19.0 checks nine declarations
on sign cancellation, pair-law inversion, rate algebra,
numeric aliases and the positive-denominator gate. Actual
clock/lineage qualification, finite sampling power and
the physical transfer assumptions are not Lean claims.
No measurements, capture access, hardware, model, spend,
native changes, outreach or push.
