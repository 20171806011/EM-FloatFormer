# Delayed-vertex receipts: the exact storage frontier

## 1. Resources and information pattern

A nonempty finite simple undirected graph G on n vertices specifies possible
requests. X is a fixed database, one arbitrary binary word of length B≥1
per vertex, with **every** combination possible. There is no resampling
between requests. An initial encoder sees X and leaves at most m bits.
There are H≥1 rounds:

1. A requester announces an edge {i,j}. All edges remain possible after
   every past exchange. The requester can react to previous answers.
2. The controller chooses binary observations of X. Each can be an
   arbitrary, even nonlinear, function of the whole database, selected
   using the available state, public request context and replies so far in
   this round. Only one bit comes back per call. The observation device
   has no writable memory, independent address tape, side output or channel
   from a future question. Unused calls can be padded and ignored.
3. It seals a new m-bit state. Only now is one endpoint named. From this
   state and the public context it must return that endpoint's exact word,
   without any new observation. Answering is read-only. The query of either
   endpoint must work on the *same* state, so the state determines the pair.
4. Only that state survives to the next round. No old receipt, old answer,
   earlier source read, chosen measurement/program, stop time, or private
   scratch survives for free.

By default the horizon, round index and request-edge prefix are public
context. These addresses can be supplied by the task and are not claimed
to be zero-cost private storage. The identity of a previously queried
endpoint is unnecessary; for converses fix one deterministic choice per
edge. All open-loop edge sequences are legal, so a policy cannot rely on
the requester encoding missing source bits into later choices. Section 5
removes this side information. We count the peak persistent state at seals,
not the transient bits inside one phase, program size or computation. The
constructive masks can be updated by discarding obsolete positions before
writing replacements. The fixed schedule/layout and intra-round counter
are not charged to sealed state.

Claims are zero error for every source, allowed request sequence, and
legal channel history. They apply also to randomized policies promising
success with probability one for each such case: at fixed finite depth,
fix a tape in the intersection of the finitely many probability-one
events (take all source strings, requests, and error masks). The results
do **not** concern average-error random access or unlimited stochastic
flips. A single policy valid at every finite depth is subject to every
finite-depth lower bound.

Two observation models:

* **Scalar** B=1. Either one clean read, or 2f+1 sequential binary
  replies with at most f arbitrary unflagged flips in this round, f≥0.
* **Packet** B arbitrary. B clean binary reads per round. Optionally,
  B+e calls with at most e flagged erasures per round. The cap then
  reduces exactly to B: for the lower bound erase the first e replies;
  for the upper bound retry every erased bit. The packet claims do not
  assert analogous optimality for unflagged flips.

## 2. A sharp scalar exchange theorem

Write α for the maximum size of an independent set and τ=n−α, the size
of a minimum vertex cover (the complement of an independent set).
Let L₀ be all maximum independent sets. Recursively retain I in Lₜ₊₁
exactly when I is in Lₜ and for every i in I and every neighbor j of i
there is a J in Lₜ disjoint from {i,j} with I minus {i} contained in J.
All sets in these families have size α, so this is a single replacement.
An attack missing I may leave I unchanged.

**Theorem.** With H=t+1 scalar rounds and public request context, the
minimum whole-bit state is

    max(2, τ + indicator[Lₜ is empty]).

This applies for every f in the scalar model. In particular no clever
nonlinear encoding at the tight cut can avoid the replacement requirement.
The same graph test covers an unbounded stream: use the eventual fixed
point of the descending sequence of finite families, or one spare bit if
it is empty.

### 2.1 One-cut compression, without postulating a linear code

For a fixed previous label and prefix, let S be its set of possible
source words (the fiber). One effective bit implies at most two distinct
pairs (xᵢ,xⱼ) in its projection onto any legal edge. Section 3 justifies
this also for the noisy case. If i varies on the fiber, its value
therefore determines every adjacent j on that fiber.

Take any inclusion-maximal independent set I **among the varying
coordinates of S**. Each remaining varying coordinate has a neighbor
in I; the fixed coordinates need no distinction. Projection onto I is
injective on S. Thus |S|≤2^|I|≤2^α. Counting 2^n source words requires
at least 2^τ labels. The terminal pair alone needs two bits.

At m=τ, for every fixed legal prefix at which a further edge may be
announced, represent each source by any one reachable state. The
resulting map from all 2^n source words must use every label and every
fiber has exactly 2^α words. **Every** such maximal varying independent
set has size α and its projection realizes the entire binary cube.
In particular any independent seed of varying coordinates can be
extended to a full set of representatives while preserving that seed.
The Lean proof packages a label and a padded list of representative bits
into a global injection; at equality it is onto, even when one chosen
label uses a specified maximal set.

### 2.2 Why the same state must survive the next edge

Proceed by induction on remaining transitions t. A saturated initial
fiber yields some maximum representative set I. With no transition
left, I is in L₀. Truncating a longer strategy costs nothing, so for
the induction step I already survives t transitions.

If the new edge touches i in I, the one binary distinction is exhausted
by i. For fixed old label, all sources in that fiber with xᵢ=0 can be
made to take the **same** new label (in the clean case they must; for
flips see Section 3). Complete this legal selection to all other sources
at the same public edge. Every other member of I still varies within
that new label, since the old cube was full. Both endpoints of the edge
are now fixed by the sealed label. A further edge is possible, so the
new encoding is saturated. Extend I minus {i} to a maximal varying
independent set J in the new fiber. It has size α, avoids both endpoints,
and by induction belongs to Lₜ. This is precisely the test for Lₜ₊₁.
The argument uses a single continuation at the selected label, not a
different continuation chosen separately for each source.

Conversely, at m=τ store exactly the complement of a surviving I.
For each request hitting i in I, read i, deterministically choose an
allowed replacement, store the new complement and answer either
endpoint from it. A miss costs nothing. The choice of omission set is
a function of the public edge prefix and remaining horizon, never of
the latent data. At the terminal round retain the pair. Thus all
branches are implemented by **one causal controller**. With τ+1 bits
simply keep a fixed cover and one temporary slot for the other endpoint;
no replacement is needed. If the finite-family recursion stabilizes at
a nonempty family, choose successors within that family forever.

The formal clean game `Can` tests binary refinement: for each edge, the
next label is constant on equal old-label/receipt pairs; its last step
tests the same condition for the two endpoint values. This is equivalent
to the operational clean game for m≥2: choose a representative output
on occupied pairs, arbitrary defaults otherwise. The binary read is an
arbitrary function of X at fixed public prefix because the old label
itself is a function of X there. The code above uses only coordinates.
The Lean index t counts transitions before the last pair; the physical
two-bit terminal floor is applied separately.

## 3. Why 2f+1 adaptive reads with f lies still give one tight distinction

Fix the old label, requested edge, and one source. Pad early stops. For
each possible reply string y of length 2f+1, compare it bit by bit to
the truthful answer prescribed after its own preceding prefix. This
gives a discrepancy string. The mapping is injective by the earliest
differing reply, hence bijective. Exactly half the strings have
discrepancy weight ≤f, by complementation of the odd-length masks.

The legal transcript sets of two different demanded pairs are disjoint:
the decoder sees the same old label and could not distinguish a common
transcript. Hence at most two pairs are possible. If there are two,
their equal-size sets partition the entire alphabet. Every source
realizing either pair has that same half-alphabet, since its set must
avoid the opposite one. In particular when i varies, choose one legal
transcript shared by every source with a fixed i value and old label.
This is the selection used in Section 2; it is not an oracle accessible
to the controller. In the other direction, reading the chosen bit
2f+1 times and taking its majority handles all f flips.

`Burst.lean` checks the adaptive discrepancy argument and selection.
Its `Shield` is deliberately an outer condition: a genuine robust strategy
supplies the stated properties for every legal selection of a past
transcript per source, by restricting to those histories; the condition
alone need not glue arbitrary selected continuations into a policy.
Necessity proceeds through `Outer`, which imposes only the needed
fiber collapse. Sufficiency comes separately from the clean common
controller with majority, not by letting the agent observe the selection.
The exact frontiers of the relaxation and real game therefore coincide.

## 4. Failures postponed to any desired depth

When α=2, the omission pairs are edges of the complement graph.
For a retained vertex u and attacked partner i, two alternative live
neighbors of u besides i suffice. If only one alternative z exists, the
attacker can name {i,z}: these two neighbors of u cannot be adjacent
in the triangle-free complement. With no alternative, any attack on i
suffices provided i is not isolated in G. Thus, **if G has no isolated
vertices**, each iteration of the test keeps exactly those live edges
whose endpoints both have live degree at least three. Isolated vertices
in G should otherwise be removed first; they need not be stored.

Let the complement be a ladder with two rows and k≥2 columns, rails
and rungs. It is triangle-free, with α(G)=2 and no isolated vertices
in G. The test peels both outside columns per step. Lₜ consists of the
ladder edges induced by columns t through k−1−t (zero-based). It is
nonempty iff 2t<k. Therefore

    m*(H) = 2k−2 for H ≤ ⌈k/2⌉, and 2k−1 thereafter.

For k≥3, after **each** single requested edge there is a whole unaffected
rung, hence some tight storage layout that holds both endpoints and
supports one more request. That local fact does not ensure simultaneous
online reachability. For k=5 the live pair counts are 13,7,1,0: the
fourth round, not the second, breaks eight-bit feasibility. Taking
k=2d−1 for any d≥2 makes the first failure occur at d+1.
`Ladder.lean` proves the arbitrary-k result directly by moves and
arithmetic, without assuming the degree interpretation.

## 5. Remove the public history

Suppose at the second round the only inputs are the old m bits and
the new edge, with a clock but **no** prior edge/receipt/answer. At
m=τ, each possible first edge induces a saturated encoding. Two prior
edges sharing the same public tag must use a common next decoder.
For each current edge and fixed label, the union of their two fibers
still projects to at most two pairs, even for the flip channel by
the transcript argument. Thus the union has at most 2^α words. Each
fiber already has that many, so the two fibers coincide. This holds
at all labels. Formally `Hidden.lean` selects a binary decoder for
each such union and uses a one-word hybrid to prove equality.

If there is no public tag, the same encoding must determine every
nonisolated vertex because it must have fixed the previous pair for
every possible previous edge. A varying independent set can then
contain only isolated vertices. Its size is strictly less than α on
a nonempty graph, a contradiction. The fixed cover plus one temporary
slot construction does not need any previous request, so the exact
answer for H≥2 is τ+1. See TAG.md for a written two-round refinement.

## 6. A packet result with exact finite-width rounding

Here G is the five-cycle and the default public request context is
available. We now use the **packet** observation model of Section 1.

### 6.1 An inventory bound, including nonlinear and adaptive measurements

For the converse only, give X a uniform distribution and choose any
fixed path of public requests. Index the five independent B-bit facts
in a single fixed global order. Let U be the sealed state at a prefix
and put, with all information in bits,

    x_i = I(X_i ; U | X_1, ..., X_{i-1}).

These five nonnegative numbers are each ≤B and sum to I(X;U)≤m.
The labels x_i need not be whole bits or observable packet contents.
If U determines fact i, then x_i=B. For one transition let R be the
padded B-bit reply string and V the new state, a function of U and R
at fixed public prefix. Choices of reads are not extra input: once U
and past replies are known the choices are fixed. With y defined from
V in the same global order, conditional information monotonicity and
the chain rule give

    y_i ≤ x_i + I(X_i ; R | U, X_1, ..., X_{i-1}),
    ∑_i max(y_i−x_i,0) ≤ I(X;R | U) ≤ B.

These relations follow by expanding conditional entropy differences:
adding R to U can only lower conditional entropy, and the five gain
terms telescope. Nonnegativity is the usual finite log-sum inequality
(equivalently, each conditional mutual information is an average of
relative entropies, nonnegative from ln u ≤ u−1). Along two different
future branches the same incoming vector is used, since no branch is
revealed before the cut. Rotating below only **relabels** the entries
of this already-computed vector and its descendants. It does not
change the order in which information was conditioned.

Conversely, any **integer** feasible inventory tree is a simultaneous
online controller: keep the first x_i bits of fact i; discard excess
prefixes and ask for exactly the missing positions needed to reach y.
The prescribed layouts depend only on public edges and the clock.
The sum of positive increments is the read count. No fact is counted
twice when a receipt is reused. More generally this reasoning gives
a finite linear feasibility test up to common integer scaling for any
fixed finite public request tree with prescribed read caps and demands
for full independent facts: use these same inequalities on each edge,
with y_i equal to the fact length on demanded coordinates. Rational
feasibility follows from real feasibility by eliminating variables
with rational linear inequalities and choosing rational values in
the resulting intervals on back substitution. Introduce a nonnegative
slack for each positive part with lower bound y_i−x_i. Clearing the
finitely many denominators realizes the rational solution on equally
scaled facts and budgets. This scaling is only a proof device for
the converse here; Section 6.3 realizes the original integer B exactly.

### 6.2 Three inequalities that use the same incoming state

Write x=(a,b,c,d,e) in cycle order starting with the requested edge.
Let y be its successor, whose first two entries must be B. With one
or more rounds left, the incoming inventory must satisfy a+b≥B and
all four rotations. Summing gives 2m≥5B.

With another request possible after this one, y=(B,B,u,v,w) also
satisfies u+v≥B and v+w≥B, so

    v ≥ 4B−m,       u,w ≤ m−3B.

To buy both endpoints and v within B reads requires a+b+d≥B+v≥5B−m.
Summing over all rotations of the **same x** now gives 8m≥25B.

With at least three rounds, apply the preceding triplet bound to y
for the adjacent request (B,u) with opposite entry w. This gives
B+u+w≥5B−m. But u,w≤m−3B, so 3m≥10B. This bound persists at
all later horizons. No symmetry of the encoder or clock has been assumed.

### 6.3 One controller per horizon and width

Let the requested edge be the first two positions in the coordinates
used for its new state. Rotations of the old layout account for all
five relative choices of edge. Write K(b)=(B,B,b,B−b,b).

* One round, m=⌈5B/2⌉. Alternate high and low halves, starting and
  ending high: (⌈B/2⌉,⌊B/2⌋,⌈B/2⌉,⌊B/2⌋,⌈B/2⌉).
  Every adjacent pair has at least B bits in total. Fill the requested
  pair and retain it alone.
* Two rounds, m=q=⌈25B/8⌉=3B+b, b=⌈B/8⌉. For B≥2 let
  d_j=⌊(j+1)q/5⌋−⌊jq/5⌋, j=0,...,4. Start with
  (d₀,d₃,d₁,d₄,d₂), balanced around the **diagonals**. Each entry
  lies between b and B; each neighboring sum is at least B since
  2⌊q/5⌋≥B. Each diagonal sum is at most ⌈2q/5⌉≤B+2b, since
  its two increments are consecutive cyclically and 8b≥B.
  Thus for every rotation x=(a,c,u,v,w), a+c+v≥2B−b and
  a+c≥B. Moving to K(b) costs 2B−a−c+max(B−b−v,0)≤B.
  Every neighboring sum in K(b) is ≥B, so fill the last pair.
  For B=1 use the following steady construction, of cost four bits.
* Three or more rounds, m=⌈10B/3⌉. Set b=⌈B/3⌉. Start at K(b)
  in any fixed orientation. After each request retain K(b) oriented
  to that edge. A repeat costs zero, a one-edge shift costs
  B−b+|B−2b|≤B, and a two-edge shift costs B. Reflections give
  the other two cases. This is a closed state family, so no matter how
  many rounds the requester asks, the same construction suffices.

`Cycle.lean` checks both directions of this integer recursion, including
the B=1 exception and all round indices. The information argument is
written. For comparison with the kernel theorem, any real feasible tree
for integer B,m has a rational feasible tree as above; clear denominators
by D, apply the integer lower inequalities to DB,Dm and divide by D.
No unproved integrality of an arbitrary information region is needed.

## 7. Relation to the broader question

A prescribed controller can always be audited for distinctions it has
to retain. Here the graph, chronology, demanded error and read budget
determine the necessary state **before** choosing that controller.
Repeated requests constrain which old distinctions can be exchanged,
not just each request's marginal cost. The complement-ladder law shows
that any fixed-depth local audit can miss a later failure. Removing
the old public edge changes realizability, even though the useful new
read is unchanged. These statements concern a static finite source,
exact endpoint tasks and specified channels. They do not turn a bounded
example into a theorem for arbitrary physical dynamics or noisy inference.
