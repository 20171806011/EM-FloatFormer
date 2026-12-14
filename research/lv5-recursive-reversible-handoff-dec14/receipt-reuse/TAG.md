# Optional written corollary: exact size of a two-round public edge tag

This supplement is a written argument, not one of the kernel-checked
named theorems. It is not required by the ladder or five-cycle results.

Use the scalar game, H=2, and assume τ bits suffice with the previous
edge fully visible. The controller knows which round it is in. During
the first round it knows the edge and answers the late endpoint. At
the second round it gets only the old τ-bit state, the new edge, and
a public tag **which is a deterministic function of the first edge
alone**. No old answer, earlier read, queried endpoint or other program
state is visible. Tags are counted as symbols, not bits. Remove isolated
vertices to define α₀, the independence number on the rest. For a
nonempty graph the smallest possible tag alphabet is

    max(3, 2α₀).

Thus this is a conditional context tradeoff, not a claim that one should
spend that many private bits instead of adding a single data slot.

## Necessity

Take any deterministic policy, choosing one legal transcript per source
for each first edge, as in PROOF.md. In the flip model at a root label
where one endpoint varies, choose a common transcript for each value
of that endpoint. By the tight-fiber and shared-label arguments, for a
fixed public tag the first-round successor encoding is identical across
all first edges carrying that tag. It must determine the values of the
**union** of their endpoints.

Fix a saturated root fiber and one full representative set I. All
isolates are in I, so exactly α₀ of its members have neighbors.
For a given tag, at most one i in I can lie in the union of its endpoints:
if two did, the common successor would have to distinguish four
independently varying pairs within the old fiber. Pick an edge in the tag hitting one such i. The common transcript
selection for that edge gives at most two distinct successor labels
on the root fiber, a contradiction.

Each nonisolated i in I needs at least **two** tags on its incident
edges. Otherwise the successor at their sole tag determines i and every
neighbor of i. Keep i fixed at zero and vary all other members of I;
one common transcript and hence one successor label suffice on this
slice. In that label the remaining α−1 representatives vary. Extend
them to a maximum varying independent set J. Its new member must be
different from i and every neighbor of i, since those values are fixed.
It could then be adjoined to I, contradicting maximality. The tags
required for different i are disjoint, yielding at least 2α₀.

When α₀=1 the graph on nonisolates is complete. Each tag must omit some
nonisolated vertex from its endpoint union, since a saturated varying
set must include one. Two tags do not suffice: if they omit the same
vertex they cannot cover an edge incident to it; if they omit distinct
vertices they cannot cover the edge joining those two.

## Sufficiency

Use an I in L₁. Each nonisolated i in I has at least two distinct
private replacements z outside I, adjacent to i but to no other
member of I. Indeed the L₁ property provides one by considering an
incident edge (a replacement nonadjacent also to i would contradict
maximality), and considering the edge to this first replacement forces
a second. Replacements for different i are distinct.

For each i choose two such z and make a tag for each pair (i,z),
whose omission set is I minus {i} plus {z}. Starting with the complement
of I, buying i and dropping z realizes this tag and makes the tagged
layout known on the next round. An edge hitting i can use either tag
whose z is not the other endpoint. An edge missing I may use *any* tag
whose replacement is not an endpoint, even if this means reading i
proactively. If α₀≥2 there are more than two distinct replacements.
If α₀=1, add a third tag that keeps I and use it on misses. Every tag
leaves a maximum independent omission set, so the final edge can be
answered within budget. Use majority for the flip channel.
