# Q15: audit complementary views together to bound shared-blind weak-event misses

**Finding.** The cheapest way to rule out many missed weak events is
not always to look at as many different times as possible. In the
finite field-audit model below, spend each complete set of reference
reads **on the same randomly selected window**, and only then spend
leftovers on a new window. This is exactly minimax for the probability
that the audit finds no misses, even allowing outcome-adaptive
allocation. In the synthetic 120-window panel, excluding at least
12 missed windows at level 5% needs **51** port-window reads instead
of **53** if they must be spread over different times. No receiver
performance or actual archive coverage has been measured.

## What is locked, observed, and charged

- Lock a finite frame of N distinct nonoverlapping chronological
  opportunities using coverage and guard intervals; no window is
  created because an optical/event list contained a hit. Each
  qualifying target has its onset/support bound and matched alarm
  deadline within one opportunity. Here there is **at most one
  qualifying target event per opportunity**. Define the target count
  M to include events that the primary detector and, if desired,
  its nominal truth instrument both missed in that opportunity.
  In the simplest use, limit the frame to already locked jointly
  silent windows; the guaranteed count is then of outright silent
  misses, not all detector failures. A related primary alarm outside
  the allowed guard or after its deadline is not a hit. Cases where
  unrelated alarms or ambiguous correspondences may mask true misses
  require a receipt tying the alarm to the intended event, or must be
  reported as outside this metric.
- In each eligible opportunity the same L distinct calibrated
  reference views are available. A query costs **one real
  (opportunity, view)**; a clean bit is 0 and a physically confirmed
  missed target is 1. Every returned 1 is specific: it has a
  checked event/time/cause binding and is not a model-generated
  label or a different event. If a qualified miss occurs, at least
  one view is **guaranteed** to detect it, however weak/invisible
  it was to the primary/nominal pair. Distinct raw reference paths
  are needed; stochastic noise independence is not required by
  this deterministic coverage contract. Retrieving the same view
  twice has no benefit in this model. Invalid/missing receipts
  must not be treated as clean zero.
- For the matching lower bound, for **each** view there is a
  physically admissible missed state visible to that view alone
  and producing otherwise identical frozen primary/nominal
  observations. Such states can be placed independently at any
  selected opportunities. All choices of event sites/types are
  fixed **before** and hidden from the auditor's random draw.
  This saturation assumption is needed for the minimax equality;
  the guarantee from full-cover windows only needs coverage, and
  without every exclusive state the worst case may be easier.
- This model describes a finite locked frame, not IID draws from
  an occurrence process. Reports other than the bits, the registered
  exposure/lock metadata and the predeclared availability menu
  cannot steer the policy. It is not a two-list independence
  assumption or a model for opportunistic truth returns. Paid
  operations, bandwidth, and acquisition costs for simultaneously
  available views must be counted separately if they differ; the
  theorem prices equal port-window reads. If reference streams
  already exist, one read can mean adjudicating a previously and
  independently acquired simultaneous segment, not making a new
  physical measurement of the past. If deploying prospectively
  without continuous independent archives, preselect from the full
  opportunity frame before capture and score missed/not-missed
  against the primary ledger *after* lock. Do not select future
  physical acquisitions only after knowing which past windows
  were silent. These two deployments have different exposure
  denominators and acquisition costs.

A concrete admissible narrowband envelope model has L orthogonal
calibrated witness modes, with a single target event having complex
amplitude vector u while absent target has all zero authenticated
template amplitudes. In its guard window the witness has amplitude
measurement error at most eta per port at the matched target
peak, and the absent case has a uniformly bounded template
statistic throughout the window. For a port threshold h > eta,
a target with Euclidean amplitude at least sqrt(L)(h+eta)
has some component at least h+eta, detectable by measuring
that port. The axis-aligned states supply one detectable
port only (use zero errors for the adversary); admissible
isolated windows may vary orientation. This is a physical
controlled-burst model for an authenticated narrowband source
above a declared observability floor; it does not suggest a
template-power threshold automatically adjudicates unknown
natural phenomena in unbounded interference. A saturated or
outage-stricken primary and nominal recorder can share the
same silence throughout this admitted slice. Proving reference
specificity and the coherent cross-port amplitude/clock bound in
an actual setup is part of the experiment, not supplied by the
mathematics.

## Exact no-hit theorem and its sharp edge cases

For integers 1 <= m <= N, 1 <= L, and 0 <= B <= LN, write B=LK+r
with 0 <= r < L. Over every randomized, possibly adaptive policy
using at most B distinct port-window reads, the minimal worst-case
probability of seeing no positive audit bit when M >= m is

$$
 F(N,L,B,m)=
 \begin{cases}
 0,&m>N-K,\\
 \dfrac{\binom{N-K}{m}}{\binom Nm}
 \left(1-\dfrac{r m}{L(N-K)}\right),&m\le N-K.
 \end{cases}
$$

Set F=1 at m=0, including N=K=0. With K=N and m>0 the first
line applies and there is no division by zero. If there are fewer
than m unfilled opportunities, the full-window selection must
already have captured a miss.

**Attainment.** Draw a uniform K-subset of windows and read every
port at each. If r>0, draw one more uniform remaining window and
then r distinct uniform ports in it. The chance that no true miss
lies in the K windows is binom(N-K,M)/binom(N,M). Conditional on
that event being possible, the leftover window is missed with
probability M/(N-K). A chosen r-subset detects a true miss there
with probability at least r/L; equality holds when it has only one
detecting port. Thus the displayed bound holds at M=m, with
equality on that exclusive regime. It remains valid for larger M:
fix any m of its true missed opportunities and ignore additional
positive opportunities; this can only make the audit harder to hit.

**Converse even with adaptive queries.** Draw a hard distribution
uniformly over m distinct missed opportunities and independently
uniformly over their exclusive ports. Choose all those states
before any audit randomization. For a fixed private coin sequence,
the scheduled read list conditional on continuing to receive
only zero bits is a fixed list; every world avoiding that list
will in fact follow it. It may stop early, in which case padding
with arbitrary unused reads can only reduce its no-hit probability.
Let a_i be the number of distinct ports on its all-zero path at
window i. For a fixed set I of missed windows, average over their
exclusive ports to obtain the exact probability

$$
 \prod_{i\in I}(1-a_i/L).
$$

Average over uniform I. For any two partial entries 0<b<=a<L,
transfer d=min(L-a,b) from b to a. Window-pair contributions for
choosing neither are unchanged. For choosing exactly one, the
two choices have equal weights conditional on the rest, and
their sum is unchanged. For choosing both, the relevant numerator
changes by

$$
 (L-a)(L-b)-(L-a-d)(L-b+d)=d(a-b+d)>0.
$$

All other factors are nonnegative. Repeating leaves at most one
partial entry and cannot increase the average no-hit probability.
Consequently every deterministic all-zero schedule, and hence
every private randomization, averages at least F; some fixed
admissible world has risk at least F. This argument gives no
shortcut by moving elsewhere *after* an unexpected positive:
the risky branch is the one on which none occurred.

Reject the null M>=m on an all-clean valid audit only if the
predeclared F<=alpha; then the chance of a **false exclusion** is
at most alpha over the audit random draw for every qualifying
fixed ledger. A hit is direct counterevidence to “no misses” but
does not by itself show M>=m. Zero audit hits is never a proof
of literally zero events at positive risk tolerance. More generally
if false exclusion must be <=alpha and the ratio of genuine
clean-ledger releases is beta, the uniform hard law above gives
false exclusion >=beta F (condition on the seeds that release
under all zeros). Thus the optimal clean-ledger release probability
is min(1,alpha/F) for F>0, achieved by an independent acceptance
coin after a clean optimal audit; F=0 permits 1. This is a
frequentist finite-frame decision, not a posterior chance that
an event occurred.

**Unqualified exposure is not an extra zero.** Suppose U additional
locked opportunities admit a true miss with all available witness
bits zero, and the missing part has no stronger external count
constraint. If a combined-frame claim M>=m involves all N+U
windows, the exact worst case uses h=max(0,m-U) as the threshold
on the N qualified windows. Attain by auditing only on N; the
converse fills min(m,U) unqualified windows with admissible invisible
misses before placing h on qualified ones. For h=0 no number of
audits of the unchanged menu can rule out those misses with
power exceeding size. If general coverage is merely unverified
(not a proved blind state), treat U as unqualified for certification
without asserting actual blind misses exist; equality is for the
model allowing the invisible completion. With no qualified frame
the result is only this impossibility or an external certificate.
Audits cannot speak for unmonitored times, outside-band or
below-qualified-sensitivity phenomena, or selected-out deadtime.

## One design consequence and the current BRAMS boundary

In the three-window, two-view, two-miss case, two reads at one
random window miss both events with probability 1/3; one random
view at each of two distinct windows gives 5/12. Expected audited
hits are the same, so comparing just mean hit counts misses the
design distinction. At N=120, L=2, m=12 the exact 51-read risks
are about 0.048569736 (25 complete windows plus one port at a new
window) and 0.053820156 (51 distinct singly read windows). The
one-port-per-window schedule first crosses 0.05 at 53 reads.
These are synthetic counts. A registered engineering comparison
should test the broader schedule and the same-window schedule at
equal charge and lock the target threshold, alarm deadline and
window denominator before revealing the receipts.

The [BRAMS public dataset](https://data.aeronomie.be/dataset/raw-wav-data-from-the-brams-network)
lists raw WAV recordings; the [BRAMS reconstruction paper](https://doi.org/10.1029/2023RS007697)
describes GPS-timestamped stations using a **common transmitter**
and a comparison with independently optical CAMS trajectories.
A different GPS-timestamped receiver is not thereby a
qualified complement to the shared blind regime. In the pinned
[EM-FloatFormer full-scan replay](https://github.com/20171806011/EM-FloatFormer/blob/e9c3749152f18dce7e87f056072eaf0574ad96ba/research/dec08_brams_full_search/README.md),
the ten filesets were chosen around published optical events; a
reported “off-reference” alert is not an independently established
false alert. The separate [held localizer](https://github.com/20171806011/EM-FloatFormer/blob/274cdd6dd73b19f0ecd0a23b8a3f1213bc942858/research/dec09_brams_localizer_holdout/README.md)
has known digital injections on real backgrounds, not full
natural-event truth. Neither pinned source supplies a complete,
unselected shared-silent frame with a verified complementary
sensitivity floor and event-specific referee. The actual minimal
receipt for trying this is a source-independent fixed-time
opportunity roster with matched concurrent raw reference IDs,
usable exposure, a bounded positive timestamp association,
and independent qualification that at least one monitored view
covers every admitted weak target in that opportunity; calibrated
miss visibility does not follow from radio/optical label agreement.
The fixed-frame design could use eligible concurrent public raw
segments if these independent receipts exist, but this work did
not locate or open new segments or certify one. If the missing
floor cannot be attested, retain U as unqualified rather than
passing the null test on it.

Keep total primary **alerts per registered live hour** separate
from adjudicated false alerts per hour; this negative-opportunity
audit supplies neither complete ground-truth recall nor a false
alert denominator by itself. It differs from the prior
[Q15 paired winner/census](https://github.com/20171806011/EM-FloatFormer/commit/8c39ad63c898af212515eb746b195268ea6fd1a9),
which presupposes an event ledger, and from
[Q1/Q5 onset/relation](https://github.com/20171806011/EM-FloatFormer/commit/13d2e7d3bb643b9a537096fde36a2eb0a72c4543)
and [unknown duration](https://github.com/20171806011/EM-FloatFormer/commit/761fea5d0cfc6a5a01951d8f8f361d9cdbd30224),
which bound a detector under source models rather than qualifying
its unseen misses. The finite-population miss count is
hypergeometric for complete pairs; the new operational claim
is the exact *allocation across complementary port/time*
under adversarial censoring, not the distribution itself.

## Reproduce and formalization split

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true SharedBlind.lean | cmp - lean-axioms.txt
! grep -Eqi 'sorryAx|warning:|error:' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Enable shell pipefail when replaying. Lean 4.19.0 checks ten
declarations: the two-slot product transfer (also strict),
one-miss invariant, transfer feasibility, qualification/room
arithmetic, and exhaustive finite even/odd schedule witnesses.
The general no-hit policy reduction, probability law,
physical witness construction, and infinite range of finite
frame sizes are proved in prose rather than formalized end to end.
The independent Python exact checks exhaust budgets, miss counts,
and allocations for small panels, check literal hard-world
positions/types, and compare the 120-window design with exact
fractions before printing rounded decimals. No new native code,
data, devices, scores, or external actions.
