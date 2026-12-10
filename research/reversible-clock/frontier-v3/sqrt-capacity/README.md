# The capacity knee of the clean reversible line

**Within the proved sublinear-memory range, move count has a sharp knee at
M ≈ √(2N). Under sufficiently tight deadlines its square gives minimum energy.**
At D=4√N, M≈√N costs (9+o(1))N^{3/2}, whereas M≈√(2N) costs
(4+o(1))N^{3/2} in normalized units. This is not the full-memory limit:
when M=N the [previous theorem](https://github.com/20171806011/EM-FloatFormer/blob/9b0bc481d3d9b73d4a7c383e9f91f73ee70c652f/research/reversible-clock/frontier-v2/asymptotic/CRITICAL.md)
gives (7/3+o(1))N^{3/2} at the same deadline.

## Exact scope and relationship

The chain has N operation sites 1,…,N, permanent site 0 not counted, one
reversible toggle per move conditional on the predecessor being present,
empty initial state, final state {N}, and at most M live sites including outputs.
Let L* be the minimum number of moves and E* the infimum of the sum of
α/τ_i+γ m_i τ_i, τ_i>0, total time ≤D, where m_i is midpoint occupancy.
Coefficients α>0 and γ≥0 are spatially homogeneous; no erasure, no parallel
execution, no waiting charge after completion. This is a mathematical memory
and time budget, not a device-level Joule prediction. All lower bounds cover
arbitrary legal paths, not only recursive bridges.

For any feasible N,M,D:

    α(L*)²/D ≤ E* ≤ α(L*)²/D + γMD.                            (1)

Indeed, reciprocal convexity applied to the actual durations gives
Σ1/τ_i ≥ L²/Στ_i ≥ L²/D. Conversely give every move of a shortest legal
path the clock time D/L*. Its dissipation equals the left bound and its
retention exposure is ≤MD. Optimizing timed schedules can improve that
upper bound; the energy-optimal path need not be shortest at finite N.

**Main theorem.** Suppose N→∞, N^{1/3}=o(M) and M=o(N); M integer. Write

    A(N,M)=4+4 max(0,1−M²/(2N)).
    L*/N = A(N,M)+o(1).
    E* D/(αN²) = A(N,M)²+o(1) if γ M D²/(αN²)→0.             (2)

This includes D/√N→c>0 and fixed α,γ; there E*/N^{3/2} equals
α A(N,M)²/c+o(1). No convergence of M/√N is required. For M∼κ√N, the
move coefficient drops from 8−2κ² at 0<κ≤√2 to 4 at κ≥√2. Among *all*
sublinear memory sequences, L*=4N+o(N) is achievable if and only if
liminf M/√N ≥√2 (unreachable schedule costs are +∞). Likewise the
normalized energy coefficient 16 at tight deadlines in (1) requires and
suffices for that threshold. This describes the asymptotic infimum, not
a threshold for seeing exactly 4N finite moves. The coefficient 4 is not a
global plateau for linear M. For arbitrary feasible M=o(√N) the lower
bound L*≥8N−o(N) always holds, even below the regime with a matching upper.

## Lower certificate: a once-placed site forces co-residence

Let n=N−1 and take N≥2. Delete every earlier pair of toggles of N,
keeping only its final insertion: low-site legality does not test N.
This lowers length and never raises occupancy. Immediately before that
insertion n is occupied. Project onto the low sites and reverse the suffix.
The resulting two legs each start empty and end at the same f₁<⋯<f_k=n,
k≤M−1. They are individually legal and must place all n sites; site 0 is
the permanent predecessor. Ignore the additional reserved output slot
when lower-bounding either leg.

A toggled-off site u that never returns is a barrier: for any b>u the
nonemptiness of (u,b] cannot change while u stays absent. An insertion
into an empty right interval, or removal of its last occupant, would need
a predecessor in that interval or at u. This argument is symmetric under
reversing a step. The same barrier, starting empty, also shows every
u<f must have been present before the first addition of f.

A site is *once-placed* on a leg if it has exactly one insertion there;
its occupied times form one interval. Split the line into intervals
(f_{i−1},f_i], f₀=0. When f_i is placed for the first time, **every
once-placed site in that interval is simultaneously live**. For an
internal such u, look just before the insertion. If u were absent, it
has already been visited and cannot return. The final (u,f_i−1] is empty
because its sites are not final checkpoints. Hence it is empty now
by the barrier, contradicting the required predecessor f_i−1 (if this
is u itself, the absence already contradicts that requirement). Inserting
f_i preserves all other occupants and accounts for f_i itself if once-placed.

At this same time, every earlier interval containing a once-placed site
also has at least one live occupant. Indeed take any such site u in the
earlier interval ending at f. It has been seen before the current time,
by predecessor order. If u itself is absent now it cannot return; since f
is present at the end, (u,f] is nonempty now by the barrier (u=f absent
would contradict its final presence). Thus, indexing the intervals with
positive once-count by ranks j=0,1,…, their once-counts are each ≤M−j.
They sum to at most H=M(M+1)/2 per leg. This is not a bound on the *number
of sites visited at all*, which can exceed H.

If a leg has a once-placed sites, its number of insertions is at least
n+(n−a). For k endpoints and empty start the move count is twice the
insertions minus k. Adding the two legs and the single +N gives the finite
certificate

    L* ≥ 1+4n−2 min(n,M−1)+4(n−H)_+,    x_+ = max(0,x).     (3)

## Upper certificate: reserve only a few expensive early blocks

A direct clean bridge of b consecutive sites, with fixed predecessor just
before it, places in increasing order and removes its first b−1 sites
in decreasing order. It ends with its last site alone, uses b new slots
and 2b−1 moves. Its reverse clears that output while its predecessor is
held. Partition sites 1…n into at most M−1 nonempty blocks. In order, build
a clean bridge on each, leaving its endpoint; then add N; undo the entire
sequence in reverse with N held. A forward block with slot index j (1-based,
empty slots may be skipped) has ≤j−1 earlier retained endpoints. With its
later reversal also holding N it may use up to K=M−j local slots. Thus this
accounting covers the *actual* peak, including the last output.

A double bridge with budget K and b≤q², q=floor(K/2)≥1, uses at most q
direct children of length ≤q. Build all of them and reverse in order from
the penultimate to the first with the last endpoint held. Each child in
either direction has at most q−1 other endpoints, so peak ≤2q−1≤K.
Length ≤4b (the edges of each child are charged at most twice).

For the finite upper bound assume M≥8, t=ceil(16n/M²), 4t≤M; these hold
eventually in (2). Reserve the first t outer slots for double bridges.
The direct slots j=t+1,…,M−1 fit S=(M−t−1)(M−t)/2 sites in total. Place
e=(n−S)_+ sites in the reserved early slots and the rest in the direct
slots, in that order along the line. Early K≥M−t and floor(K/2)≥M/4,
so the t early slots can fit all e≤n. Length after folding about +N is

    L* ≤ 1+4n+4(n−S)_+.                                      (4)

Now H=M²/2+O(M), and |S−M²/2|=O(M(t+1))=O(M+N/M)=o(N).
The positive-part map is 1-Lipschitz; (3) and (4) give (2). For the
necessity in the threshold equivalence, if liminf M/√N<√2 take a
subsequence bounded away on the low side; (3) forces a linear positive
gap above 4N, even if M is smaller than the cube-root regime there.
Sufficiency is covered by (2). Apply (1) for the energy conclusions.

## Optional endpoint: one sufficient constant on the cube-root boundary

If M=o(√N) and liminf M/N^{1/3}≥6^{1/3}, already L*/N→8. The constant
6^{1/3} is **sufficient**, not shown necessary; the curve below it at
M=Θ(N^{1/3}) remains open in this analysis.

Keep the same outer legs split about +N. Reserve only the first outer
slot for a possible triple bridge. Each later slot j=2,…,M−1 has budget
K=M−j. A better double bridge on b≤1+K(K−1)/2 nodes can first build at
most K−1 direct children of respective sizes ≤K−i (i=1,…,K−1) to span
b−1 nodes, then add its own target, and reverse those children with
that target held. Every child's own moves plus earlier local endpoints and
the held local target fit K; reverse replay at the outer level is allowed
by the separate K=M−j budget even with the global N retained. This
takes ≤4b moves. The sum of capacities in these later slots is exactly
S₂=(M−2)+binom(M−1,3)=M³/6+O(M²). Thus e₂=(n−S₂)_+=o(N) under the
stated hypotheses (including approach to the constant from below).
If e₂=0, skip the first slot; otherwise dedicate it to the first e₂ sites.

For that slot K=M−1 take q=floor((M+1)/3). A depth-h clean bridge with
≤q children per tier spans any b≤q^h (partition into children of size
≤q^{h−1} with shorter last child). Build the children in order, undo all
but the last in reverse with the last output held. Every operated child
has ≤q−1 *other* local endpoints including the retained output when
undoing, proving peak ≤1+h(q−1) by induction from a direct bridge.
Length is ≤2^h b because each child is traversed at most twice. At h=3
this gives peak ≤M−1 and length ≤8e₂; q³=Ω(N) under the lower assumption
on M, so eventually e₂ fits. Place N after all these bridges, undo the
entire prefix, exactly as above. The true full path uses ≤1+8n+8e₂
moves, matching (3). No claim that precisely one reserve is generally
optimal, nor that these constants work for linear M.

## Reproduction and relation to existing work

Run `bash reproduce.sh` from this directory with Python 3 standard library,
Lean 4.36.0 and leanchecker on PATH, LEAN_PATH containing built mathlib
commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and dependency build paths.
The Python check uses full, capped configuration BFS through N=15,
then enumerates **all reachable capped insertion-count histories** (never,
once, at least twice, plus actual current state) for all 28 pairs 1≤M≤n≤7.
It checks the rank inequalities at every reached terminal profile containing
n. Constructed direct/double and optional cubic-boundary paths are replayed
toggle by toggle. Large-N output is an **interval** from (3)–(4), not an
exhaustive search. No timing readings, hardware, simulation noise or paid
services are involved.

Twenty individually named Lean statements are kernel-checked, followed by
leanchecker: one-step/path barrier, first-visit implication, once-time
no-return, simultaneous occupancy before checkpoint insertion and earlier
interval persistence, triangular ranking, elementary leg/gluing bounds,
finite capacity and perturbation inequalities, reciprocal deadline lower
bound over any linearly ordered field, energy ratio conversion, optional
cubic capacity sum and triple-bridge peak arithmetic. See AXIOMS.txt for
each theorem. The full clean-line path decomposition, extraction of
rank-count hypotheses from disjoint intervals, full construction and limit
squeeze are written arguments supported by the above lemmas and independent
CPU checks, **not** a single end-to-end formalization of (2).

Reversible line-pebbling time/space tradeoffs predate this work; see
[Královič (2004)](https://doi.org/10.1051/ita:2004008). This package does
not make a priority claim. It addresses tight clock energy through move
complexity, not speed-dependent error, physical erasure, arbitrary DAGs,
or an entire universal memory–energy law.
