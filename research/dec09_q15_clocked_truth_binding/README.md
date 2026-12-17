# Q15/Q12: time-binding gate for an independently observed event

**Two exact end stamps do not identify the time of an interior evidence
window unless the clock relation is affine.** With certified rate bounds
instead, the exact feasible time interval and the cheapest record-wide
paired-marker plan are computable. In the synthetic 120-second fixture here,
two perfectly matched end stamps allow one 2 ms candidate window to be
associated with either of two independent events 8 ms apart. Move the
same two markers into the record at 30 and 90 s, and their exact timing
is sufficient for every **point locator** at that roster spacing.

This is a new time-qualification rule, not a new set of truth labels.
[The previous Q15 BRAMS audit](https://github.com/20171806011/EM-FloatFormer/blob/d2f383e40fcc1486d27f2c4b47b3ab95c5413f59/research/dec09_q15_natural_truth/README.md)
found independent optical times but not uniquely adjudicated RF echoes.
This module cannot promote those optical events to RF truth.
[The clocked-revision protocol](https://github.com/20171806011/EM-FloatFormer/blob/e339fe85dafc7dbf5f45b7553e1eeb8648df31f7/research/dec09_clocked_revision_synthesis/README.md)
addresses source-bound Hz conversion, not a drifting time join.
[The Q12/Q13 release gate](https://github.com/20171806011/EM-FloatFormer/blob/7aade8e8b3adccfe2e1dfc23f2436b83f0cd2c26/research/dec09_q12q13_release_gate/README.md)
assesses returned citations/edits after the external target is bound;
this preflight decides when such a timestamp binding is justified.

## 1. Separate clocks, independently paired markers, and event semantics

The recorder's time axis is x. On one declared reset-free segment the
same physical instant has instrument-clock stamp f(x), with report units
declared and
$$
 0<m\le M,\qquad
 m(y-x)\le f(y)-f(x)\le M(y-x)\quad (x\le y).
$$
This is a **relative clock-rate** envelope, not a claim of affine skew
or a single offset. For example if the physical-time oscillator rates
lie in $[a_R,b_R]$ and $[a_I,b_I]$, the safe relative envelope is
$[a_I/b_R,b_I/a_R]$ after timestamp units are reconciled. Certification
must cover the duration and both clocks, sampling continuity,
drift bounds and any real resets. A missing or restarted stride is
not merely a wider timestamp if the same monotone map is not supported.

A sync anchor j logs two **independently paired** closed intervals,
$A_j=[a_j,b_j]$ on the recorder clock and $C_j=[\ell_j,u_j]$ on
the independent instrument clock, for the same physical marker.
The admissible clock must have some marker time $x_j\in A_j$ with
$f(x_j)\in C_j$. That requires verified pulse ID or other independent
equivalence and appropriately bounded propagation/latching latency;
a software guess based on agreement is not an anchor. Multiple reads
of the same logged marker produce no new elapsed-time information.
The uncertainty boxes are independent admissible constraints, not a
probability model. If box overlaps come with a separate enforced order
or shared timing-error parameters, incorporate that information
separately; it is not in these independent-box formulas.

Separately, the independently instrumented **event** j has an allowed
instrument-clock time interval $I_j$. For a time certificate, every
allowed time must describe the same physical marker we seek at the
receiver, or use an independently justified interval for its relative
delay. Expand the event interval by that delay budget before applying
the gate. Do not declare an arbitrary optical event to be RF ground truth,
or a nearby hit to establish source identity. A roster independent of the
model can still be incomplete. A matched event/window is time-qualified,
not automatically a sufficient explanation or a positive RF label.

## 2. Exact envelopes for timestamps, including error on both sides

By continuity and monotonicity, the marker pairing
$f([a_j,b_j])\cap[\ell_j,u_j]\ne\varnothing$ is equivalent to
$f(a_j)\le u_j$ and $f(b_j)\ge\ell_j$.
Set
$$
 \begin{aligned}
 L(x)&=\max_j\{\ell_j+\min(m(x-b_j),M(x-b_j))\},\\
 U(x)&=\min_j\{u_j+\max(m(x-a_j),M(x-a_j))\}.
 \end{aligned}
$$
At least one paired marker is assumed here. Each lower/upper
term is necessary by forward or backward propagation of the
declared slew slopes. The two envelopes are themselves in the
rate band: after subtracting $mx$ their constituent functions are
nondecreasing, and after subtracting $Mx$ they are nonincreasing.
Both properties survive finite max and min. At each $b_j$ the
lower envelope satisfies its own lower condition. Thus the set of
calibrated clocks is nonempty **exactly if**
$L(a_j)\le u_j$ for all j; when that holds, L attains every lower
extreme simultaneously. Since all admissible f lie below U, we have
$L\le U$ everywhere. U satisfies the lower constraints because L
does, and its own upper constraints by construction. It therefore
attains all upper extremes simultaneously. Convex combinations remain
admissible and attain every intermediate point value. Inconsistent
anchors fail the clock gate rather than silently averaging a bad
timestamp. Two-sided timestamp intervals need not be collapsed to a
heuristic summed error.

## 3. The exact qualification criterion is for one cited window

For a single recorder evidence window $W=[s,e]$ its union of
**possible** instrument-time images is exactly $[L(s),U(e)]$.
To see that there is no unattainable gap between its two extremes:
for $t\in[L(s),L(e)]$ the lower clock itself hits t at some
recorder time in W by continuity. For $t\in[L(e),U(e)]$ a convex
combination of L and U hits t **at the same right endpoint e**.
In either case one common valid clock and one time in the window
witness the claim.

For a **single pair** of a window and an event interval I:

* The event **can be in** the cited window if and only if
  $I\cap[L(s),U(e)]\ne\varnothing$. This is compatibility, not
  evidence it occurred in this recording.
* The interval I is **inside the window under every admissible
  clock and event-time choice** if and only if
  $U(s)\le\inf I$ and $\sup I\le L(e)$. The intersection of all
  clock images is the core $[U(s),L(e)]$, possibly empty.
  Endpoints really are attainable, so these implications are sharp.

Do not combine per-window witnesses as if different windows could
use different physical clocks. This is not a global one-to-one
data-association solver, or a guarantee that several individually
possible matches hold together. Closed intervals make ties
compatible; any operational strict margin must be frozen separately.

If the roster for the relevant physical scope is complete,
one possible ID and that same ID in the guaranteed core give
an unconditional **time** certificate. If the possible list is a
singleton but the guaranteed core is empty for that event, uniqueness
is only conditional on an independent guarantee that an in-scope event
is present at the locator. With no such evidence, report
“unique possible, presence unproved” and abstain. Multiple possible
IDs are ambiguous; no possible ID excludes catalog time matches,
not arbitrary unobserved RF activity. Keep source/provenance and
physical truth qualification as separate gates. The module exposes
the possible IDs and the guaranteed time IDs rather than making
a forced association.

## 4. Sharp marker budgets before the future question

For design, specialize to exact recorder marker coordinates
$X=\{x_1,\ldots,x_k\}\subseteq[0,T]$ and a common instrument
anchor error budget η. Write $g(x)=f(x)-\nu x$ with
$\nu=(m+M)/2$ and $\rho=(M-m)/2$. Then g is
$\rho$-Lipschitz with arbitrary initial offset.
Each marker reports $z_i=g(x_i)+\delta_i$ with $|\delta_i|\le\eta$,
in already reconciled time units. This counts k **genuinely paired
markers**, not nominal file headers, old oscillator settings, or
repeated reads of the same marker. More general interval anchors
should use §2 instead.

At any locator x the worst-data attainable half-width of feasible
true time is exactly
$$
              \eta+\rho\,\operatorname{dist}(x,X).
$$
The nearest anchor bounds this half-width. If all marker reports
are zero, the two admissible drift maps
$g_\pm(t)=\pm[\eta+\rho\,\operatorname{dist}(t,X)]$
give those extremes with the **same** reports, choosing actual
bounded marker errors with opposite signs. Distance-to-set is
1-Lipschitz, so neither world cheats on instantaneous relative
clock rate. Both satisfy the fixed positive monotonicity envelope.
If positions adapt to earlier clock-anchor reports but the future
locator/roster is still unknown, impose that same zero transcript.
The resulting positions can be chosen however the policy likes; the
two drift maps retroactively witness it, **without** adapting the
recorded reports to distinguish the worlds. This is a worst-case
guarantee with at most k markers, not a probabilistic average or a
claim about choosing a new marker after the target is known.

For k≥1 unrestricted marker positions, the least worst-locator
distance to the nearest marker is $T/(2k)$: the first and last
uncovered tails must each be ≤R and the interior gaps ≤2R,
so $T\le2kR$; the k equal-cell midpoints attain equality.
With mandatory anchors at both endpoints, k≥2 and the corresponding
optimum is $T/[2(k-1)]$, attained by equal adjacent spacings.
With zero anchors an arbitrary clock offset is unbounded.
With constant relative rate ($\rho=0$) one anchor suffices for
the stated bounded-width regime; do not import the arbitrary
drift lower bound into a certified affine fit.

For a **point locator independently known to equal the time of
some event on a complete roster** and an a priori gap at least
G>0 between the **closed allowed truth-time intervals**, a uniform
first-pass ID guarantee exists precisely if
$$
                        2\eta+\rho T/k<G.
$$
For sufficiency the clock interval is narrower than every gap.
For necessity, pick a worst uncovered locator after the anchor
schedule and an independent adversarial roster with two event times
separated by G in its feasible interval. All observed clock receipts
and roster stamps can agree while the possible matching event differs;
the existence promise holds in both worlds. Equality can already
be ambiguous. The critical gauge is gap between interval ends
after timing/delay expansion, not gap between advertised centers.
If $G\le2\eta$, unknown common signed anchor errors prevent this
uniform guarantee no matter how many markers are budgeted. Otherwise
the least unrestricted k is
$\max(1,\lfloor \rho T/(G-2\eta)\rfloor+1)$; with two required
endpoint anchors replace k by k−1 in the inequality.
This is not an exact minimum for arbitrary **wide windows**, known
task locators or known event schedules. For a window use the exact
test in §3. Its worst-case possible interval length is
$\nu(e-s)+2\eta+\rho[\operatorname{dist}(s,X)+\operatorname{dist}(e,X)]$
in this symmetric-offset model (attainable on the zero tape).
An honest report can abstain on that window even when all
point locators have a global spacing guarantee.

## 5. Data-free qualification fixture and practical gate

Take T=120 s, $\rho=10^{-4}$ (100 ppm), $\nu=1$,
two exact end stamps, and the true event ledger
$\{59.996\ {\rm s},60.004\ {\rm s}\}$. The two clocks
$$
 f_\pm(x)=x\pm\min(x,120-x)/15000
$$
share the exact end stamps, have admissible drift and place
the same recorder window $[59.999,60.001]$ around **opposite**
event IDs. The slope moves are only about 66.7 ppm. One new
independently paired marker at recorder 60 s with error≤1 ms
forces different reports in those two cases and makes the compatible
list a singleton. Retrospectively synthesizing that marker from
a waveform or from the nearest event stamp does not count.
For the uniform 8 ms point task, before recording, two exact
inner markers at 30,90 s reduce the worst width to 6 ms.
With a 1 ms uncertainty per marker those same positions give
8 ms exactly and are insufficient for a guaranteed roster join:
three free markers are necessary and sufficient; if both endpoint
stamps are compulsory, four are necessary and sufficient.

A deployment should freeze candidate times, scope and anchor
schedule before revealing held truth; save signed anchor IDs,
clock/epoch IDs, both interval endpoints, uncertainty provenance
and an independent proof of catalog completeness and signal
latency wherever claimed. The verifier does not read detector
scores or raw waveform content. If a contract lacks independent
event identity, reset-free clock bounds, or a valid sync receipt,
do not use this recording to adjudicate the affected Q12 evidence
claim; preserve why it was blocked. Deliberately time-shifted and
wrong-source controls should be distinguished. No inference about
BRAMS association quality beyond the pinned audit is made here.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
python3 -B binding.py example-ambiguous.json
lean --trust=0 -DwarningAsError=true ClockTruth.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The rational Python gate accepts one JSON receipt and checks the
mathematics of its declarations; setting an eligibility flag
does not authenticate it. Lean 4.19.0 spans 12 declarations:
rate-band affine functions, min/max closure and cone propagation,
finite lower-envelope closure, integer coverage-gap radius
bound, and the exact endpoint-counterexample/interior placement.
Continuous intermediate points and event membership, uncertainty
contract and optimal marker schedule are written arguments
supplemented by separate exact Python checks, not all formalized.
No archive waveform opened, measurements acquired, or models used.

