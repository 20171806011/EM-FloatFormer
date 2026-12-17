# Q3/Q4: one shared-clock pilot can identify the path, not both clocks

**Finding.** With two unknown clock drifts and one propagation
frequency change, an extra same-route tone can be useless even
if calibrated and measured perfectly. In a controlled reflecting
path, one additional pilot incident on the opposite side of the
**same moving plane at a matched reflection epoch** gives the path
term, while the transmit and receive drifts remain confounded.
With bounded errors there is an exact finite separation test,
including a conditional test for a particular disputed old
read. At equal calibrated error, the opposite-incidence pilot
can certify the path where one ordinary bypass pilot fails.
No capture or model was run.

## Physical model and question asked late

The source has positive multiplicative frequency scale exp(T)
relative to its commanded carrier in independent units. A
receiver interval counter with sampling-rate scale exp(R)
reports frequencies in its nominal units; converting then taking
a log ratio to the commanded carrier gives the original scalar
$$
 y_0=T-R+P+e_0=S+P+e_0,qquad |e_0|\le\eta_0,
$$
where P is the log Doppler factor of the path. T and R may vary
together with P under the allowed box; no assumption of “only
one cause changes.” The combined clock offset S ranges over
[-B,B] (e.g., from independent feasible intervals for T and R
after centering). The clocks are stable over the matched
comparison, apart from a separately allowed differential
residual below. This is a positive calibrated frequency-ratio
read, not a wrapped phase sample, an unpriced SI measurement,
or an instrument with a free unknown additive LO offset.
If the apparatus counts uncertain phase windings or reports
uncalibrated IF with additive offsets, qualify that measurement
first. All variables and errors are log ratios, possibly
divided by one common unit, not Hz or radians.

With one additional, actually acquired scalar on a path with
registered coefficient gamma in {+1,0,-1}, the auxiliary
frequency report is
$$
 y_1=S+\gamma P+e_1,\qquad |e_1|\le\eta_1 .
$$
The three alternatives use the **same** source scale and
receiving clock: same reflection route (+1), fixed nonmoving
bypass (0), or opposite incidence (-1). Both measurement
errors are independently *allowed* in a deterministic closed
box, not drawn from an asserted IID law. Only one auxiliary
scalar is used; the three choices are counterfactual bench
arms, not three free extra observations. Changing nominal
carrier alone on the same route leaves the log ratio
unchanged in this nondispersive, same-master model.

The reciprocal factor is a concrete physical constraint.
At normal incidence on a uniformly translating plane, matching
incident and reflected phase rates at the moving interface
gives frequency multiplier (1-beta)/(1+beta) for incidence
along its velocity, and its reciprocal from the opposite
normal (beta is signed plane speed divided by wave speed).
Reflecting sides of the same ideal moving member are one
civilian controlled realization; shared master feeds and clock,
matched stable reference planes and the same **reflection**
epoch (not simply equal instrument receipt timestamps) are
required. This is not ordinary forward/reverse radio-link
reciprocity, where a moving party may cause the **same** sign
in both Doppler readings and the electronic path may differ.
The classical moving-mirror formula is derived in
[Gjurchinovski, 2005](https://doi.org/10.1088/0143-0807/26/4/009);
it does not certify a real fixture's clock matching.

In the declared late binary task, the two admitted classes
are P in [l,p_-] and P in [p_+,h] with d=p_+-p_->0.
The endpoints are both feasible. For approach vs recede
one can take p_-=−Delta and p_+=Delta. For a guard that only
distinguishes tolerable drift from beyond one signed
threshold, use appropriate p_-,p_+; a value in the guard
gap is not silently assigned a correct class. Noiseless
opposite incidence gives P=(y0−y1)/2 and S=(y0+y1)/2,
so later path predicates can be evaluated without identifying
T or R. Adding the same offset to T and R leaves all reports
unchanged in the allowed interior: no separate endpoint
attribution without an independent endpoint standard.

## Global sharp separation: what can be guaranteed before seeing the old read?

Consider one world in each class and let d' be their path
difference (high minus low). Their feasible report rectangles
intersect exactly when the hardware difference s between those
worlds satisfies all three closed intervals
$$
 |s|\le2B,\qquad |s+d'|\le2\eta_0,\qquad
 |s+\gamma d'|\le2\eta_1.
$$
An intersection exists iff the intervals pairwise intersect.
Their center distances are d', |gamma|d', and
|1−gamma|d'. Since d'>=d and the endpoints giving d are
allowed, an ambiguity exists **iff**
$$
 d\le2(B+\eta_0),\qquad
 |\gamma|d\le2(B+\eta_1),\qquad
 |1-\gamma|d\le2(\eta_0+\eta_1).
$$
If any one bound fails strictly, the two complete report sets
are disjoint. At equality, if the other conditions hold,
choose an s in their intersection, the allowed hardware
states S_low=−s/2, S_high=s/2 and the two nearest path
endpoints. The midpoint between the two true report means in
each slot is a common observed report with all errors feasible.
This is an exact fixed-world alias, not weak statistical power.
With gamma=+1 and a sufficiently broad clock prior d<=2B,
same-geometry evidence can be repeated indefinitely without
breaking the alias, even without errors. In that concrete
failure, an additional local transmitter clock self-check
against a source derived from its own oscillator and an
analogous receiver-clock self-check can both report their
nominal local ratios; together they still supply no
independent reference. Real separate SI-referenced endpoint
calibrations are different observations and are not ruled out.

## Conditional decision: the one old read is already fixed

For a specific held y0, the two possible classes have
feasible hardware bands S between
max(-B,y0−P−eta0) and min(B,y0−P+eta0). If only one class is
feasible, an auxiliary read is unnecessary for this question;
if neither is feasible, report a failed model/receipt.
Suppose both classes are feasible. The old feasible path set
is an interval spanning the class endpoints p_-,p_+, so both
endpoints are available. For either bypass or opposite
incidence (gamma<=0), the auxiliary report projection of
each convex class is an interval. Its lower and upper bounds
are nonincreasing as P increases; hence the lowest report
of the low class is at p_-, and the highest report of the high
class at p_+. The exact conditional separation (low minimum
minus high maximum) is
$$
 G_\gamma(y_0)=
 \max(-B,y_0-p_- -\eta_0)
 -\min(B,y_0-p_+ +\eta_0)
 -\gamma d-2\eta_1 .
$$
It is a guaranteed conditional decision iff G_gamma>0.
At G_gamma<=0 the ordered closed intervals overlap, so
some legally returned auxiliary numbers cannot distinguish
the classes. This is conditional on y0, not a replacement
for the global test, and does not claim that every overlap
case has ambiguous actual y1; use the report intervals on
the actual response and abstain if both classes remain.

At equal calibrated error the opposed pilot improves this
gap by exactly d relative to the bypass. If it adds a
bounded differential residual with radius J (e.g. an
unqualified inter-path clock change within a calibrated bound
plus the permitted Doppler deviation between independently
bound reflection epochs), replace eta1 with eta1+J.
The improvement is then d−2J. This box boundary is exact
when these signed residual extremes can independently reach
the box; otherwise it is a conservative upper uncertainty
budget. A merely reported same-clock flag supplies neither
a bound on differential drift nor a reflection-epoch bound.
An uncontrolled extra receive chain makes S different and
removes the cancellation; do not classify within this model.

**Synthetic boundary check.** Set p_-=−1,p_+=+1,B=3,
eta0=eta1=3/4, y0=0 in declared scaled log units. Take
the two point classes at the endpoints. The bypass bands
for low/high P are [-1/2,5/2] and [-5/2,1/2], overlapping.
The opposed bands are [1/2,7/2] and [-7/2,-1/2], disjoint
with gap 1; a high-path prediction follows from a negative
opposed report. A new additional differential-residual
radius 1/2 makes these opposed bands touch at zero.
Many perfectly known same-route tones with locally self-
referenced readouts still admit S=-P at y0=0. The finite
units may be scaled down arbitrarily to physically small
fractional shifts; this is not a claim of a mirror operating
at relativistic speed.

## What changes and what it does not

Request the independent **opposite incidence + same-master
+ matched reflection epoch** receipt, not merely
another nominal carrier or another local clock check.
The earlier [delayed leakage/pole assignment](https://github.com/20171806011/EM-FloatFormer/commit/e478d316099292f517246a307bff8b2a11d80368)
uses a drive-domain notch to cancel an instantaneous leak,
and [reciprocal amplitude/phase](https://github.com/20171806011/EM-FloatFormer/commit/e66b8c36d4a7ad7d03256c83b2623e83ac432c73)
uses reverse and loopback reports, not equal-and-opposite
path frequency on common electronics. The
[wrapped-clock tap](https://github.com/20171806011/EM-FloatFormer/commit/a986cbcbc1ad46f2247a092e2e827aecf5d98bd4)
is about unknown integer phase winding, which is absent here.
The setting does not infer all physical effects from a strong
fit, attribute T vs R, or certify that deployed hardware
implements the ideal paths.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true SharedCause.lean | cmp - lean-axioms.txt
! grep -Eqi 'sorryAx|warning:|error:' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Use pipefail. Lean 4.19.0 checks eight integer-scaled
declarations, including full three-strip closure, hardware
gauge, conditional margin/residual identities, and the exact
fixture. Real interval feasibility, moving-boundary physics
and the report projection argument are written proofs.
The independent exact replay hard-enumerates finite global
ambiguity worlds and checks the conditional intervals by
independent rational polygon projection. No measured
hardware, captures, native edits, or push.
