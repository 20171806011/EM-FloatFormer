# R146｜买哪一次验收：同样的早测预算，自适应能少留指数级的候选记录
## Legal information and clock
There are two independent arbitrary bit streams A,B over m positions. A
mask G belongs to a known finite candidate family, independent of payload.
After a common archive has been irreversibly sealed, one late task needs
*only* the marked bits of A or B, exactly and for every legal input.
Receiver A later gets B_G, receiver B A_G, with provenance and exact mask
known then; no pooling or reread of erased payload. Those ordinary opposite
reads are a distinct paid budget. In this result the requested performance
criterion is **zero error on every marked bit**; no projected noise or
source-model performance is assumed.

Before sealing, authorize K sequential unit-cost queries to the mask
oracle: pick one address i, get the exact bit 1[i∈G]. No direct mask
identifier, no group COUNT, range or indirect source-side signal. The
choice can depend on earlier membership replies and a known public family,
not on payload. In the static protocol all queried addresses are fixed
before replies, but archiving may still choose its code after observing
the full answer of those probes. Timing is the only feedback difference;
both can wait up to K preseal probe ticks. Variable early stopping is
allowed with hard cap K, clock and lookup cost separately accounted.
A purely late membership probe does not buy a time machine: mark/receiver
already gets its true G when finally decoding; a late valid probe cannot
reduce what M had to preserve when its choices were made. If actual
measurement sequencing makes some addresses unreachable before payload
eviction, neither stated preseal schedule is promised.

### Reduction to support union
Given a transcript, let C be all compatible masks. Exact minimal payload
archive width is |∪_{G∈C} G| bits, with mask/control metadata separately
available. Sufficiency: store parity A_i xor B_i on the union in a public
order. Converse: fix B, vary A over every possible value on the union.
Two differing A vectors have some differing address i belonging to a
compatible mask. When that mask is picked the rightful B_G ticket is
identical, so equal archive labels fail at i. The same conclusion holds
with any nonlinear finite encoder and worst-case adaptive preseal probes:
payload-independent provenance ensures the set of compatible masks
does not shrink with A. One fixed deterministic seed suffices for the
finite family under a zero-error requirement even if coins are allowed.
If optimizing a hard width, take the maximum over reachable transcripts.
Preseal reply history is separately transmitted or retained: ≤K binary
answers plus a termination convention and known installed tree. No free
“the solver already knows which block” assumption.

## Exact adaptive frontier on a hierarchical mask family
One address per nonroot node of the full binary tree of depth h,
m=2^(h+1)−2. The mask is the h nodes of an unknown root-to-leaf path,
so every candidate has the same size and final receiver even knows the
true leaf. A membership probe of node v therefore asks whether the
hidden leaf belongs to the subtree of v. Query the **right child of
the current certified node**, step into the indicated child. After
K≤h probes, a subtree of depth h−K is compatible, plus K known path
nodes; its union width is
    A(h,K)=K + 2^(h−K+1)−2.
For K≥h width is h (the actual path), optimal.

For the lower, any binary tree of queries/stops of depth K has at most
2^K nonempty transcripts. One leaves at least c=2^(h−K) of the masks
compatible when K≤h. At depth d, each node contains at most 2^(h−d)
leaves, so their union contains at least ceil(c/2^(h−d)) depth-d nodes.
Summing over depths gives exactly A(h,K) at c=2^(h−K), proving the
upper sharp. Contiguous leftmost c leaves also attain that node-count
lower for any c in the complete tree; one cannot silently replace width
by just the count of possible leaves. The adaptive proof uses no
knowledge about which leaf is likely: bounds are for worst-case exact
answers and may query a different address at every branch. A known
external group prefix of d nodes replaces h by h−d for remaining probes
and adds d already known path nodes to the union, with separate group tag
cost. It is not equivalent to d arbitrary unconstrained memberships.

## Static probes: exponential gap and computable exact finite frontier
The fixed queried subtrees are laminar. Each leaf's query-positive set is
a chain, determined by its smallest queried subtree containing it
(or by none); hence K fixed queries produce at most K+1 nonempty
response classes, not 2^K. Let c=ceil(2^h/(K+1)) (cap at one when
there are redundant queries). Static must retain at least
    S(h,K) ≥ sum_{d=1}^h ceil(c/2^(h−d)).
**All-K closed form.** In fact writing q=min(h,floor(log₂(K+1))),
    S(h,K) = A(h,q).
The upper queries every right-child node through depth q simultaneously, using
2^q−1≤K probes. For the stronger lower, identify each static query with
cutting the edge into its queried node: compatible leaves are the leafsets of
the remaining connected components. Take q<h, L=2^(h−q). To make EVERY such
component have fewer than L leaves costs at least 2^(q+1)−1 cuts.

To prove that claim, define a bottom-up capacity problem, at most L−1 leaves
per component, minimize cuts and break ties by smallest retained leaf mass
in the open component touching the subtree root. Each child may use its
own lexicographic optimum: a child solution with strictly more internal cuts
can be replaced by its optimum and, if it was attached to the parent, its
entering edge can additionally be cut; this costs no more, adds no retained
mass and respects all capacities. Equal-cost inferior retained mass cannot
help. Once children are fixed, keep both if their open masses fit;
otherwise cut the larger one (both children independently fit, hence this
single cut is optimal and leaves the smaller mass). Below the first subtree
of L leaves no cuts are needed. At every L-leaf subtree both child masses
are L/2; greedy makes one cut and retains L/2. Every ancestor above that
frontier again sees two masses L/2 and repeats. Thus all nodes up through
depth q contribute one cut, totaling 2^(q+1)−1. Because K is smaller, some
static atom has ≥L leaves; the depth-wise union argument gives archive width
A(h,q). For q=h the true-path lower h suffices. Consequently at K=h,
static width is Ω(2^h/(h+1)) versus exactly h for adaptive. Achieving h
static requires exactly 2^h−1 probes, while adaptive needs only h.

**Independent static DP, including variants beyond this closed form.** Cutting the edge into a probed
node partitions the tree. Every nonempty atom is precisely all leaves
in some connected component of the cut tree, even if other
components have no surviving leaves. Its mandatory union consists of
all paths to those leaves (not all nodes remaining in the component).
At a subtree rooted at absolute depth d, maintain a=number of subtree
nodes in the path union of **open-component leaves** attached to its own
root, or a=0 if none. The DP value is minimum number of queried
edges inside that subtree, with all already closed components certified
width≤W. At a leaf state a=1 with zero costs. At an internal node choose
each child's state and retain or cut its edge:
- retain propagates that child's open count;
- cut costs one, and if open count b>0 it closes an atom of exact absolute
  width d+b (all d nonroot ancestors preceding the child plus its own
  b subpath nodes).
If at least one retained child has open leaves, combine their counts
plus 1 for the current root node; otherwise a=0. For the global root the
last open atom's width if nonempty is a−1 (exclude the query-free root
record). Each action corresponds to exactly such a cut partition by
induction, so minimum ≤K iff width W achievable. Absolute ancestor
prefixes added at a closing edge may include nodes of earlier components;
they are needed for that mask's path regardless of earlier cuts.
Enumerating O(m) counts per node and child-state pairs gives a crude
O(m³) polynomial test per W, with explicit policy/table installation and
work separate. In a symmetric depth tree identical subtrees can reuse
tables. The lower/constructive separation does not rely on this DP,
but the DP independently agrees with the closed form and brute schedules. The DP applies to asymmetric branching with the same cut-atom interface (not to a general overlapping family).

## What survives changing the performance objective
For **pointwise** per-marked-bit error ε<1/2 and the same external query
model, support union still implies ≥u(1−h₂(ε)) archive bits at the
worst transcript, u=the union size. Give the decoder full B as an
analytic premise; for each coordinate i in the union choose one
compatible mask marking i, simulate its legal B_G and use its ith
estimate at error ≤ε (uniform independent payload, transcript fixed).
Different compatible masks may be selected for different coordinates in
this entropy proof, not as a proposed runtime read. Binary entropy and
Jensen over payload establish the claim. Exact adaptive parity retains
the zero-error upper; static Ω(2^h/h) separation thus survives this
strong per-position version at any fixed ε<1/2.

This is **not** a pooled-positive-error bound. For a countercontrol append
L always-marked common anchors (same on every leaf) and score mean error
over the L+h actual marks. Archive only those L common parities, buy no
membership probe, output data-free guesses on the h path records:
error h/[2(L+h)]. For fixed ε>0, L=ceil(h/(2ε)) suffices, only O(h/ε)
stored bits even when the exact static support union remains exponential
at K=h. Low aggregate error can intentionally ignore some records;
it cannot substitute for a pointwise guarantee or prove the same causal
frontier. Full pooled-positive-error frontier with causal queries remains
open in this family. This controller covers a stylized known hierarchical
mask contract, not a physical I/Q experiment, gain estimate or model run.

Relation to R145: exact union widths conditional on an arbitrarily given
mask hint are counted there. Here all early information is actively acquired
through constrained membership questions, so number of available
response bits alone does not determine its usefulness under a deadline.
Replay `python3 audit.py | cmp - audit.json`. No capture, equipment,
native model, or external work was used.
