# CST-90 | Falsifiable transfer protocol

## Scope and interventions

All outputs here are synthetic. No instrument was operated. This is a
transfer test of a *specified calibration law*, not a fit of that law
to an existing receiver. The law, action convention, acceptance cells
and primary gates are in [PREREG.md](PREREG.md); the integrals and
information pattern are in [THEOREM.md](THEOREM.md).

Two instruments encode the same two noisy calibration observations by
different front ends. Their hidden incoming fields, not their noisy
measurement packets, feed the terminal bridge. A real device computing
the terminal gain from the observed cues instead would be a different
experiment. Let $p=sR$ be the measured polarity with an independent
uniform amplitude $R\in(0,1)$, and $(x,y)=(\cos\theta,\sin\theta)$
the measured unit phasor; use fresh variables for the second packet.

1. **Real pilot receiver.** The first packet consists of four equally
   spaced samples $(p+x,p+y,p-x,p-y)$, with signed DC pilot $p$.
   Averaging gives the pilot and pairwise half-differences recover the two
   quadratures. A bridge operating on two *latent*, centered four-sample
   sequences takes their dot product divided by two. For latent phases
   $u,v$ this is $h=\cos(u-v)$. The coherent route uses $STh$ and the
   offset route uses $ST(8/(9\pi))(1+h/2)$. The terminal readout in this
   coding is $(r+w,r-w)$, with signs decoded by sum and difference.
2. **Polarization analyzer.** Use a unit Jones line $(a,b)$ at angle
   $\theta/2$; its overall sign is immaterial. Measure normalized powers
   $a^2,b^2,(a+b)^2/2,(a-b)^2/2$ and independent polarity rails
   $(1+p)/2,(1-p)/2$. The differences of the power pairs give
   $(a^2-b^2,2ab)=(x,y)$. For the two latent Jones lines $(a,b),(c,d)$
   now at $u/2,v/2$, the parallel and crossed powers are
   $P=(ac+bd)^2$ and $C=(ad-bc)^2$. Their difference gives $h=P-C$
   and $(3P+C)/2=1+h/2$. The actions select the same gains as above.
   The terminal signs are differences of balanced power rails
   $(1\pm r)/2$ and $(1\pm w)/2$.

These identities use ideal normalized readout after the specified
strictly noisy channel. They do not simulate photodetection shot noise,
multipath, digitizer quantization, saturation or calibration drift. Two
forward mechanisms yielding the same decision experiment are a control
on implementation, **not two independent real-world confirmations**.

## Causal contract

The challenge hardware and evaluator have separate views:

| Stage | Policy sees | Persisted output |
|---|---|---|
| 1 | One raw old packet, fixed instrument decoder | One of $M$ names |
| 2 | The name, one raw new calibration and E/H setting | Two possible commands, choose one |
| 3 | One terminal receipt from that command | One of four answer pairs |
| 4 | The pair and one late question | One sign |

The reference also reads the uncompressed **measured** old packet at
stage 2; otherwise the same action budget, future noise and timing rules
apply. Current-packet arithmetic is not charged in this experiment.
Templates fixed before a run are allowed, but the map used at stage 1
must be identical across modes. There is no persistent object identity,
episode index, filename, clock, action log, calibration truth, hidden
overlap across trials, mutable parameter or retained random seed as an
extra carrier. Independent raw suffixes must not be accessible at the
first write. Only the evaluator sees $U,V$ and the provenance necessary
for paired counterfactual scoring. Evaluating both possible actions
estimates a contrast offline; the agent never buys both.

In an implementation outside this script, randomize record order,
strip acquisition names and latent-setting fields, freeze a fixed-length
first packet, serialize the name before releasing the setting, and
instantiate the command function in a fresh process from that name and
the allowed inputs. Delete command context before decoding. Keep the
truth ledger and generator inaccessible to those stages. Repeat with
identifiers permuted and with swapped question order. The local Python
test checks signatures, numerical identities and interventions, not OS
isolation of an untrusted program.

## Primary predictions and negative controls

Use the same later packet for different old packets. In both, require
$s=t=+1$. Write $I=[7\pi/24,9\pi/24]$. Keep $\phi\in I$ fixed and
choose $\theta\in I$ or $\theta\in-I$. Compare success on U for the
forced plus versus forced minus terminal action. This **difference**
is $(3/64)C_d(\theta-\phi)$. It is positive on both packets for E.
For H it is bounded below by $(3/64)\cos(\pi/12)$ on the first cell
and above by $(3/64)\cos(7\pi/12)$ on the mirror. The common sign
threshold is 0.01 *absolute* probability, not 1% relative. Both
intervals have positive probability. The exact central pair is only
an analytic reference: the two H acceptance half-circles are separated
by $2\pi/3$; the symmetric difference covers 2/3 of all suffix phases.
E never switches. Do not condition a real sample on an exact zero-mass
phase.

* Fixed command or erasing the old polarity: zero U gain over baseline.
* Keep only the polarity: oracle in E; zero gain in H even after replacing
  the decision map. Keep only **unsigned** angle: zero gain in both.
* Quantize sign-folded phase, given H in advance: four names reach its
  90% gate. Allowing that choice of encoder with a future setting uses
  side information; it is an intentional invalid control.
* Mirror the new phasor before the command: E's optimal polarity rule is
  unaffected. H action performance deteriorates. On the symmetric primary
  grid the mirrored H score is negative; that grid number is **not**
  asserted as the score under uniform phases.
* Decode the final pair in either question order with no action, old
  name or calibration input. Replaying a terminal receipt with another
  hidden truth is not an independent observation.

## Next acceptance test, not run here

Before new observations, independently characterize sign errors, phase
reference, noise harmonics and terminal slopes in each candidate device,
using a calibration split disjoint from the test. Freeze the operating
range, exclusions, uncertainty method and repetitions based on independent
episodes, not repeated actions on one archived noise sample. Precommit the
two modes, polarity convention and decision table; do not reorient H
after looking at the mirror challenge. Do not assign the mode by filename,
record position or a feature correlated with the old calibration.

Use independent held-out calibration pairs with controlled true targets.
The same later packet may be replayed for a policy comparison; a claim
about a fresh **physical** read needs a stable controlled scene and fresh
terminal draws. Randomize the plus/minus arm separately within each
mode and mirror stratum with positive overlap. Score only with independently
recorded truth. Report both signs and their uncertainty per stratum.
A common-suffix reversal satisfying the four prespecified 0.01 thresholds
within the declared uncertainty passes this directional test. A
contradictory contrast rejects transport of this law, even if all marginal
controls pass. An interval spanning a threshold is inconclusive. Failing
the calibration assumptions blocks transport rather than confirming the
model. An apparent pass that vanishes on removing metadata, earlier action
state, or an early setting leak fails the causal test.

Passing these four contrasts is not a measurement of the exact memory
price. The continuous 4-sector H witness is only about $4.72\cdot10^{-6}$
above the full probability gate. The 2/4/8 decision depends on the
calibrated analytical law and its converse, not on rounding a finite
benchmark or observing a few successful sign changes.
