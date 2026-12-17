# Q15/Q12: several evidence windows need one common clock and one ordered join

**No: a different individually unique event for every window does
not imply that all these assignments can hold on one clock.** The
reverse can also occur: two windows that both look ambiguous in
isolation can have a unique common ordered join. For separated
windows and independently timed separated events, an exact rational
dynamic program tests a joint assignment, allows explicit skip,
and gives a **single piecewise-linear clock**, event assignments,
and the actual match time on each clock. It does not run a signal
detector or manufacture missing event truth.

This extends [the pinned single-window clock gate](https://github.com/20171806011/EM-FloatFormer/blob/3eb3145627550526761a74ff52a2473af4ae64c0/research/dec09_q15_clocked_truth_binding/README.md),
whose possible/guaranteed intervals were explicitly not a
multi-window join. It is not a rerun of
[the BRAMS independent-natural-truth audit](https://github.com/20171806011/EM-FloatFormer/blob/d2f383e40fcc1486d27f2c4b47b3ab95c5413f59/research/dec09_q15_natural_truth/README.md):
no optical stamp is made an RF echo label.

## 1. Closed model and why separate windows can be misleading

The records use a source-clock coordinate t; for the same physical
instant the independent instrument uses $f(t)$. On this declared
reset-free segment,
$$
 0<m\le M,\qquad m(v-u)\le f(v)-f(u)\le M(v-u)\quad(u\le v).
$$
Offsets and actual relative rate are unknown. Each independently
authenticated same-event sync marker has recorder interval [a,b]
and instrument interval [l,u]. The anchor means its two interval
descriptions overlap through f, exactly equivalent to
$f(a)\le u,\ f(b)\ge l$. See the pinned base for why.
At least one authentic clock anchor is required in this preflight;
the event targets do not count as calibration pulses.
All intervals here are closed; convert actual half-open cutouts to a
declared physical convention before using this model.

Let recorder windows $W_i=[s_i,e_i]$ be explicitly ordered and
strictly separated, $e_i<s_{i+1}$ (point windows are allowed).
Events $J_j=[l_j,u_j]$ are separately ordered and strictly
separated, $u_j<l_{j+1}$, on the instrument's time axis.
Allowed received-marker latency must already be incorporated into
these event intervals, without violating support or separation.
This assumes independent uncertainty boxes for the events; a delay
shared across the entire event roster is additional information and
not silently replaced by independent boxes. The algorithm does not
qualify a changed source, clock reset, ambiguous marker identity
or geometry that made an event unobservable.

A joint solution assigns each *required* window one event; an
optional window may be **explicitly skipped**. Unused truth events
are allowed. Each assigned event is used once, with labels strictly
increasing across assigned windows. For strictly separated windows
and event intervals this order is forced by positive-rate clocks.
An assigned pair is admissible if some point of the recorder
window maps into that instrument event interval under the **same f**
as used for the other pairs. This does not require that other
unassigned events be physically absent from an assigned window,
or that one particular waveform feature comes from that event;
source identity and exclusive event/feature evidence, if claimed,
need their own independent manifest. We solve compatibility, not
arbitrary overlapping-window or shared-label data association.

**Minimal nontrivial obstruction.** Let $m=.9,M=1.1$, and a sync
anchor at t=5 with $f(5)\in[3,7]$. Use recorder windows [0,1] and
[10,11]; the ordered instrument events have exact times 2.5 and
8.5. The first window can only match 2.5 and the second only 8.5:
propagating the anchor yields possible spans [-2.5,3.4] and
[7.5,13.6], respectively. Each has an interior witness:
$f(t)=t+2$ hits 2.5 from 0.5, while $f(t)=t-2$ hits 8.5 from
10.5. But a simultaneous match needs recorder points separated by
at least 9 and instrument times separated by only 6, below the
minimum elapsed instrument time $.9\times9=8.1$. No common
clock works, even with these distinct labels and a genuine
rate interval. This avoids the trivial counterexample of two
windows trying to reuse the same event. Two windows and two
distinct events are minimal for this phenomenon.

**Joint evidence can also remove spurious marginal choices.**
With $f(t)=t+b,\ b\in[-2,2]$, take [0,1/4] and [10,41/4].
For ordered events A=-3/2, B=1, C=9, D=11 the marginal lists
are {A,B} and {C,D}; joint compatibility permits only B,D.
Indeed the allowed b intervals for A, B, C, D in their windows
are [-7/4,-3/2], [3/4,1], [-5/4,-1], [3/4,1].
This example comes with a constructive rational certificate.
If the first window becomes optional, its support includes both
B **and skip**, and C becomes possible for the second window.
Selecting a maximum-cardinality match removes skip in that
example; such an objective is not separate evidence it occurred.

## 2. Exact interval-union dynamic program

Sort the distinct recorder knots of all marker endpoints and all
window starts/ends. Work in true instrument-time **reachable sets**.
Between two consecutive knots with separation $\Delta\ge0$,
the attainable next set is the previous set plus the interval
$[m\Delta,M\Delta]$. Hence an interval [a,b] maps to
$[a+m\Delta,b+M\Delta]$, and a union maps component by component.
This rule is tight: a candidate next value is reachable iff
$[a,b]$ intersects $[y-M\Delta,y-m\Delta]$ for some component.
At an anchor endpoint intersect with the corresponding half-line.
Initialize the first knot from the propagated bounds of any one
valid marker, then impose **all** anchor clips at their own knots;
the initialization is an implied necessary bound, not an extra
restriction. If no state reaches the last action, there is no join.

Carry the index of the last matched event (or an initial sentinel).
At a window start, for each available possible new event j above
the last index, branch and clip $f(s_i)\le u_j$. Remember that this j
is pending during the window; at its end clip $f(e_i)\ge l_j$.
For an optional window, a separate skip branch changes neither the
last matched event nor imposes these clips. Using a matched count
as a state component gives the maximum conjoint coverage when wanted
without deleting viable histories of lower count from the default
eligibility relation. Histories with the same state merge their
attainable sets by **union**, never by averaging. Anchors sharing
a recorder time are intersected first (in any order). Then any point
window at that time is opened and closed, in that order. Longer
windows' starts and ends are at distinct recorder knots, and distinct
windows have strictly disjoint endpoints. All same-time transitions
have $\Delta=0$ and consequently use the identical clock value.

Initialization and step rules give an induction:
every trajectory producing a state value is represented, and every
represented state value has a finite history of compatible knot
values and choices. Any path can be realized by linear interpolation
between its successive knot values: all resulting segment slopes
lie in [m,M], hence so does the difference-quotient bound across
segments. Each anchor equivalence still holds. At an assigned
window, the two clips imply $f([s_i,e_i])\cap J_j\ne\varnothing$;
continuity gives an actual matching time. An unassigned interval in
the independent event ledger is not generated by the algorithm.
No exponential enumeration of full assignments or assumption of an
affine global skew is needed.

**Do not convexify the union.** With the same affine offset
$b\in[-2,2]$, windows [0,1/4] and [10,41/4], and events
-1, 1 and 81/8, the first window can choose -1 or 1 and admits offset
union $[-5/4,-1]\cup[3/4,1]$. The second can only choose 81/8 and
needs offset $[-1/8,1/8]$. Both first-window labels precede that
later event. Convexifying when combining their histories inserts the
entire gap and gives a false yes; the exact union gives no.
These are real intervals and both windows have positive width.

## 3. Polynomial certificate size, backtracking and support

Let n be the number of windows, p the number of events, A the
number of paired anchor boxes, and K≤2A+2n the number of actions.
Regardless of how many match histories reach a state, each component's
left endpoint at a knot t comes either from initialization or from
some earlier lower clip C at a knot v, followed by the shift
$C+m(t-v)$; similarly every right endpoint arises from an earlier
upper clip shifted by $M(t-v)$. Proof: Minkowski propagation adds
the linear elapsed contribution; intersection only chooses a previous
endpoint or the new bound; merging unions only retains endpoints
already present. Following a single endpoint's origin backwards
therefore involves no product over histories or cross-state synthesis.
All possible local clip values across the run number at most
$H=2A+2np+2$ including initial endpoints. Thus at most H end
origins per side and at most H components per state. A finite interval
list, rather than a single interval, is both necessary and sufficient.

There are $O((n+1)(p+1))$ states per action when tracking coverage
(including the currently active-vs-skip marker), and each can try
at most p+1 branches. A straightforward implementation therefore
uses at most
$O(K(n+1)(p+1)^2 H\log((n+1)(p+1)^2H+2))$
rational operations/comparisons including sorting, which is
polynomial. With rational inputs of finite binary bit length,
endpoint size stays polynomial: the slope/time-difference shift
telescopes from a single origin, so it uses a bounded number of
rational input factors. The certificate backtrack can sum at most K
such slopes times increments, so even using the product of all
denominators gives bit length polynomial in the input and K.
Interpolation of a hit adds a bounded number of rational operations.
This is not a time claim for any radio observation or model inference.

To produce a certificate, choose one terminal state value from its
union and go back through all steps. At each step intersect the
predecessor's union with the backwards propagation interval and
retain some feasible predecessor belonging to the labelled transition.
With a zero time gap the predecessor has the same clock value.
Output the resulting one piecewise-linear clock as a knot list,
the assigned pairs, and for each pair a recorder time and its
exact instrument time. A separate check of the certificate only
needs to verify rate intervals, actual anchor intersections,
distinct ordered assignments, required coverage and the emitted
hit times. The implementation builds the concrete certificate,
not just a yes/no answer.

A witness is not proof of a unique association. For the **exact
joint support** of a window, force each event value in turn and
test whether any fully admissible joint solution still exists.
Force **skip** as another value for an optional window. This uses
at most n(p+1) extra polynomial searches. A singleton joint label
qualifies time association only under the independently guaranteed
scope and requirement contract. If presentation instead restricts
to max-cardinality solutions, say so: an optional row that can
possibly be skipped in the unrestricted model does not become
observed truth by choosing to maximize coverage.

## 4. Reproduce and audit scope

~~~sh
python3 -B verify.py | cmp - exact-check.txt
python3 -B joint.py example-join.json | cmp - example-output.json
lean --trust=0 -DwarningAsError=true JointTimeJoin.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The example includes two individually ambiguous windows and returns
one explicit f(t)=t+3/4, the B and D matches, and both exact hit
times. The rational replay also checks singleton-but-inconsistent,
optional-skip, and hull-generated false-match controls. Its independent
small-panel oracle enumerates all admissible ordered partial
assignments and checks each **fixed** assignment by pairwise lower-to-upper
cone inequalities, a different method from the polynomial solver.
It audits whole-panel feasibility, coverage, witnesses and
conditional supports.

Lean 4.19.0 checks nine integer algebraic declarations including exact
single-gap reachability, propagation from an endpoint origin and both
clip directions, connected union/no-hull-gap algebra, rate composition,
and the two-window impossibility with individual integer witnesses.
The lifting to continuous rational trajectories, global DP correctness
and complexity, and provenance conditions are written proofs with
independent replay rather than end-to-end formal verification.
The tool assumes eligibility declarations are independently authenticated.
A failed gate does not mean the physical events did not happen, nor does
a passed time join establish RF association without the required
independent physical presence and source evidence.
No waveform opened, RF capture acquired, or model run.

