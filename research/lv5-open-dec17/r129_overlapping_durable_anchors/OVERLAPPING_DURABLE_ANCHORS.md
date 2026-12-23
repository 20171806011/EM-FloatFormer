# R129｜重叠校验值不值：先找远端，再把近端留给截止时刻
## Contract
There are n arbitrary field words in volatile addressed registers. Before
demand and losses choose up to k installed durable field words. A uniform late
task wants one coordinate. Every volatile coordinate is independently erased
with probability p in (0,1). One charged attempt at a volatile address returns
a value or visibly erased; there is no free global status map and no separate
unpaid check. First attempt must address the requested target. After a miss the
controller can adaptively read more; R is a hard total attempt cap. Durable reads
also cost one each, and exact recovery or abstention is required, not guessing.
An oracle carrying a guaranteed original label is not allowed. These are formal
occupancy, read, arithmetic and scratch costs, not electricity measurements.

## Exact optimum for overlapping graph differences
An installed simple undirected graph stores one oriented field difference
per edge, x_u−x_v. In characteristic two this is just XOR. Define
    b_R(m)=min(m−1,R−2),   q_R(m)=1−p^b_R(m)    (R≥3).
For any fixed graph and erased target in a component of size m, conditional
rescue is at most q_R(m), even allowing arbitrary adaptive rules, all installed
rows, and unlimited scratch. Each returned exact target requires at least one
durable read and at least one successfully returned off-target data word in
the target component: otherwise jointly add any nonzero constant to all its
payloads. This preserves each graph difference, all successful reads outside
the component and all erasure flags, and hence the entire adaptive observation
branch (fixing its coins), while changing the target. Thus at most R−2 distinct
component helper probes can precede any successful answer. Their flags, even
under adaptive address selection and conditional on the fixed payload, form a
prefix of an iid Bernoulli(p) erasure tape by deferred revelation. No rescue can
occur if its first b_R(m) entries are all erased. Repeats and off-component
reads do not add an independent helper or a valid anchor. Isolated vertices
give zero.

For a star with m≥2 the upper is attained **for each target** using at most two
durable reads. If the target is the center, attempt b_R(m) leaves until one is
live, then use its incident edge. If it is a leaf, first attempt b_R(m)−1 other
leaves; when one is live, follow its two-edge path to the target. This fits
because those attempts occur within the first R−3 helper slots. If they all fail,
try the center LAST and use one own edge on a hit; the final one-edge transfer
is within R. Each helper returns erasure or an actual word, no separate
free payload read. A live earlier leaf gives one initial accumulator followed
by at most two field additions/subtractions; scratch is one field element,
plus charged fixed-layout addressing, a helper counter, and control. There
are no writes/restores in this comparison. With a deterministic contiguous
star layout the clock and index can compile all known addresses; arbitrary
graph manifests are separate installed information. Reversing helper order
can lose the advantage at a hard deadline: on a three-vertex path, R=4 and
target leaf, after failed center probe, a successful far leaf would leave only
one parity call, not two.

Therefore there is an exact graph-class optimization, not just a construction:
    max conditional rescue
      = (1/n) max Σ_i m_i q_R(m_i)
      subject to integers m_i≥2, Σ_i m_i≤n, Σ_i(m_i−1)≤k.
For any graph each connected component needs ≥m_i−1 stored edges, and its
conditional per-vertex rescue is bounded as above. Each packing of component
sizes is exactly attained by disjoint stars. Leftover addresses can be isolated
and unused durable quota need not be touched. This finite two-resource
packing has elementary table recursion over counts of used vertices and edges.
Conditional refers to a uniformly chosen target given its erasure; since p is
common, overall valid-answer probability is 1−p + p times conditional rescue.
No claim about arbitrary overlapping linear rows with ≥3 coordinates each.

## Strict scoped contrast and equality boundary
With any collection of disjoint-support linear forms (not just fixed pairs),
a target lies in at most one stored support. Regardless of how many other
disjoint rows may be returned, its unique form cannot be decoded without
recovering each other coordinate of that support: any unread companion
could cancel a target perturbation; disjoint rows elsewhere do not observe it.
Thus at p=1/2 each installed support of size h contributes at most
h·2^−(h−1)≤1 to the sum of conditional rescue over addresses. When R≥2 and
k≤n the restricted optimum is k/n, attained by singleton durable copies.
This is also a simple rigorous budget baseline, not a claim all practical
non-overlapping storage must use one form per block.

For graph difference codes with p=1/2 the maximal contribution per paid edge of
any component is max over integers m≥2 of
   [m/(m−1)] [1−2^−min(m−1,R−2)].
For R=3,4,5 it peaks at m=2,3,4 with ratios 1, 9/8, 7/6 respectively;
beyond the truncation m=R−1 the fraction m/(m−1) decreases. For R≥6 the
unrestricted maximum is m=5 and 75/64: compare m=2,…,6 explicitly, and
for m≥7 the ratio is <m/(m−1)≤7/6<75/64. Truncation cannot exceed this and
does not affect m=5 once R≥6. Thus R=3 cannot beat the exact disjoint baseline
at the same occupancy; R=4 already can, at n=3t,k=2t, with total success 7/8
vs 5/6. At n=5t,k=4t,R≥6 the exact graph optimum gives 31/32 vs 9/10.
The optimal star pack at those ratios proves scalability. When integers do
not pack at the maximizing m, use the exact constrained objective rather than
assert those unconstrained ratios.

## Negative controls / extensions not earned
Dense unrestricted superregular parity from R128 obeys a distinct bound; it
cannot use an off-target helper at distance two without addressing enough
independent columns. Arbitrary rows can escape graph shift invariance (a
singleton does so and at R=2 already proves it). A signed-sum edge code over
odd characteristic may differ on cycles, so this paper uses ORIENTED
DIFFERENCES, not unarbitrated sums. The graph result does not justify using
more parities without metering the last path or assuming all helpers share a
working status root. Equal per-address marginals do not imply iid retries:
if all items in a component erase together, conditional on an erased target
the entire component lacks an anchor and every graph policy abstains even
with unlimited reads. Marginals at p=1/2 match the independent experiment.
Physical capture, training, field energy and actual workstation latency are
not measured. A k-word archive resident for T equal clock periods uses kT
durable-word-periods independently of how many parities it reads.
