# Q17: perfect aggregate waveforms do not identify overlapping sources

**Result.** In one coherent two-source mixture, three different histories have
the same continuously observed total, including a source disappearance.
One extra calibrated scalar view is necessary and sufficient for the stated
three-way discrimination. If the extra receiver's phase is unknown, the
view with the **largest calibrated class margin** can make all three classes
indistinguishable; a different full-rank view can distinguish them even with
no phase reference. This is a synthetic identification theorem, not measured
source tracking performance.

## 1. Two labels, one waveform, three physical histories

Two labeled civilian sources contribute coefficients \(x_A,x_B\) multiplying
the same nonzero narrowband analytic waveform \(u(t)\). Use normalized
receiver response measured with independently bound source IDs (e.g. isolated
labeled emissions before lock). The baseline receiver sees the exact sum
\((x_A+x_B)u(t)\). In the initial calibration/identity epoch both emit \(1\);
the old mapping assigns payload roles U and V to sources A and B. At the
target epoch the two candidate payload symbols are \(1\) and \(i\). The
experiment can place both components on the surviving source in the dropout
control. This allows a change of emitted amplitude/phase, not a uniquely
observable physical silence under a fixed-amplitude prior. Here disappearance means no B contribution during the
probe, with stable nonzero calibrated path gain and a prescribed nonzero
pilot when B is active. A silent symbol, a deep fade, and a powered-off
radio are not generally distinguishable from waveform data alone.

| World | \(x_A\) | \(x_B\) | Total coefficient | Meaning |
|---|---:|---:|---:|---|
| P | \(1\) | \(i\) | \(1+i\) | Old role-to-source association persists. |
| S | \(i\) | \(1\) | \(1+i\) | The two payload roles swap labeled sources. |
| D | \(1+i\) | \(0\) | \(1+i\) | B is absent and A emits the coherent sum. |

This is a change in association with independently labeled source/footprints,
not proof of intrinsic radio serial identity or physical relocation. A
fixed old mapping and the entire total recording do not decide which target
history occurred: use a common transition \(s(t)\in[0,1]\) from zero to one
and componentwise coefficients \((1-s)(1,1)+s x^w\). The total is always
\((2-s+is)u(t)\), for all three histories, including before and through the
transition. Thus reconstruction can have zero loss while tracking has no
deterministic three-way guarantee, regardless of how many times the same
sum is read. An arbitrary amplitude/phase prior or a source-specific
waveform could eliminate this example and must not be smuggled in.

## 2. A calibrated view: exactly one independent read

For the **same physical target interval**, add one scalar coefficient
\(z=x_A+b x_B\) from a receiver view with known complex steering ratio \(b\).
The coefficient is defined relative to the first view's labeled paths.
Here both views share a compatible time/frequency coordinate and the extra
view is phase-referenced when used coherently.

The calibrated target centers are
\(1+ib, i+b, 1+i\). Differences have magnitudes
\(|1-b|, |1-b|, \sqrt2|1-b|\). Therefore one additional scalar is sufficient
iff \(b\ne1\); this also inverts both source coefficients on the general
two-coefficient linear model, since \(x_B=(y-z)/(1-b)\).
An extra proportional view, \(b=1\), is useless. Zero extra scalars are
insufficient by the exact historical alias above.

If the extra complex measurement can err anywhere in the closed disk
\(|e|\le\eta\) (bound on the estimated coefficient, not on raw RF samples),
classification is guaranteed iff \(|1-b|>2\eta\).
Disjoint disks admit a unique answer; at equality or below the midpoint of
the two closest centers is possible in both worlds. The original read,
even if also perturbed, has the same set of possible observations in
all worlds and cannot break this minimum distance under adversarial errors.
Under the equal-gain steering family \(|b|=1\), \(b=-1\) uniquely maximizes
this calibrated margin: \(|1-b|=2\), hence \(\eta<1\).

## 3. Unknown phase reverses which geometry is useful

Model the secondary target report as \(g z+e\), where \(g\ne0\) is a common
secondary gain, unrelated to the independent source labels, and
\(|e|\le\eta\). First consider unknown phase but verified \(|g|=1\).
These are statements about the **target report without a usable independent
nonzero calibration sample**; not about a receiver allowed to estimate \(g\)
from other time windows for free.

* **Half-turn, \(b=-1\).** The three secondary centers are
  \(1-i,-1+i,1+i\), all with squared magnitude 2. Even **one time-constant**
  alternative phase per world \((g_P,g_S,g_D)=(1,-1,-i)\) makes the
  *full two-view transition*, not merely its endpoint, identical: the
  secondary view starts at a coherent null and its raw coefficient is
  \(s(1-i)\) in every world. It gets no information about \(g\) from the
  initial two active sources because they cancel. Thus even recording this
  entire secondary history does not help in this geometry.
* **Quarter-turn, \(b=i\) or \(-i\).** For \(b=i\), the three secondary
  centers are \(0,2i,1+i\); squared magnitudes \(0,4,2\) distinguish P, S,
  D. In P the second view is dark **while both sources remain present**.
  The effect of unknown unit phase is exactly to rotate each center to its
  circle. Additive disk errors enlarge those into annuli (a disk at the
  origin). The classes stay disjoint iff
  \(\eta<(2-\sqrt2)/2=1-1/\sqrt2\).

In fact this quarter-turn threshold is **optimal over \(|b|=1\)** under
arbitrary unreferenced phase, also with bounded absolute gain
\(0<L\le |g|\le U\). Write \(v=|\operatorname{Im}b|\). The unordered
secondary radii in increasing order are
\[
 r_1=\sqrt{2(1-v)},\qquad r_2=\sqrt2,\qquad r_3=\sqrt{2(1+v)} .
\]
Each report is in the entire radial interval
\([\max(0,Lr_j-\eta),Ur_j+\eta]\). To separate the three, both adjacent
noiseless radial gaps \(Lr_{j+1}-Ur_j\) must exceed \(2\eta\).
The upper gap is no larger than the lower gap: concavity gives
\(r_2-r_1\ge r_3-r_2\), and \(U\ge L\). It increases with \(v\), so
the optimum takes \(v=1\) and permits separation exactly when
\[
 2L-\sqrt2\,U>2\eta.
\]
In particular, amplitude uncertainty \(U/L\ge\sqrt2\) defeats *every*
unreferenced equal-gain one-view design even at zero error in this target-only
model. If \(|g|\) is entirely unknown, any two nonzero centers share a
possible report (there is always such a pair here). For the quarter-turn
specifically, \(2i=(1+i)(1+i)\): the swap at gain 1 and dropout at gain
\(1+i\) can produce identical secondary complex reports. That argument
applies to the single target read; a known non-null stable prefix could
remove its gain ambiguity.

## 4. Minimal reference and label interventions are different

* **Reference that makes a bad view coherent.** For the half-turn
  view, acquire one independently known nonzero complex reference \(r\)
  through the **same secondary gauge** at the same epoch (or under a
  verified stable gain), with reported \(R=gr\). Then \(g=R/r\) and
  the same stored half-turn read gives the calibrated test. A reference
  only in the baseline receiver does not measure the missing gauge,
  and a zero reference cannot calibrate it. Thus, with this fixed
  ambiguous view, zero extra identifying reference scalars fail and
  one known nonzero scalar is sufficient in the exact model. It is an
  additional observation, not a free property of the saved trace.
* **Reference that measures a source.** Instead of adding a second view, one
  authenticated A-specific report of its synchronous complex coefficient
  \(x_A\) suffices: \(1,i,1+i\) are distinct, and \(x_B=y-x_A\).
  A lawful isolated calibration/tagged probe tied to the right
  source and epoch can supply it if it genuinely witnesses that
  coefficient; a static ID, another read of the same mixture, or
  a source ping with unknown transfer is not this measurement.
  No binary tag can classify all three with the total fixed: a B
  presence bit identifies D versus \(\{P,S\}\) but not P versus S.
* **Unlabeled dictionary.** If the receive dictionary is only known as
  unordered columns, maximum rank and any number of perfect simultaneous
  views are compatible with swapping its columns and the source
  coefficients. One independent binding of a column to a source ID
  removes this separate permutation ambiguity for exactly two distinct
  known IDs with a stable one-to-one dictionary. Gauge calibration
  alone is not an identity binding; conversely a label alone does not
  calibrate \(g\).

## 5. Use as a synthetic acceptance contract

Freeze the same-time recording coordinate, stable dictionary and identity
bindings, convention for amplitudes, and whether any non-null gauge reference
is allowed before opening the target. Include all three histories, the same
observed aggregate (both old and new), an intentionally proportional added
view, the calibrated half-turn, the uncalibrated half-turn null-prefix
control, and a gain-bounded phase-blind quarter-turn. Score *aggregate
reconstruction*, *association and disappearance*, and *honestly unresolved*
separately. No one should count reconstructing the coherent sum or observing
a dark receiver view as evidence that identities were tracked. New real
claims require independent labeled source truth, actually simultaneous
views, and verified amplitude/relative steering; a room or timestamp cannot
substitute for them. Equal unit-amplitude relative steering is an explicit
controlled small model, not guaranteed in multipath or wideband recordings.

```sh
python -B verify.py | cmp - exact-check.json
lean --version  # 4.19.0 used
lean CoherentIdentity.lean | cmp - lean-axioms.txt
```

The exact fraction verifier checks 780 finite history × waveform evaluation
instances, 402 unit-steering cases, all eight possible binary label maps,
and analytic gain/error threshold examples. Lean checks ten finite/integer
declarations, including the common total, impossibility of a scalar-only
deterministic classifier, half-turn injectivity and magnitude equality,
the common complex report along the whole scaled integer transition,
quarter-turn distinct powers, a tagged source observation, impossibility
of a binary tag, and the unconstrained-gain quarter-turn ambiguity.
The continuous geometry, bounded-noise support and optimality proofs are
written, not fully Lean-formalized. No recordings, source inference model,
or receiver deployment is part of this package.

Primary background for the array model/calibration distinction:
[Schmidt's array signal model (IEEE, 1986)](https://ieeexplore.ieee.org/document/1143830);
[NIST's treatment of phase drift in channel sounders
(2020)](https://www.nist.gov/publications/blind-calibration-phase-drift-millimeter-wave-channel-sounders).
Neither source implies empirical success for this specific toy benchmark.
