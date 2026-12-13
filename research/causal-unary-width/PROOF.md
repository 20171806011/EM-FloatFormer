# Exact unary width: proof and provenance

## 1. What receives what

A register starts at zero. At each step a deterministic fixed transition
gets the old register and the sole letter 0. A deterministic fixed readout
sees only the current register. There are no time, query, tape, earlier
outputs, or hidden bits available to either circuit. The answer is checked
at the initial register and after every arrival. Wiring and fixed lookup
tables cost no *persistent* bits; no size or energy bound on them is
claimed. The physical machine may stay still or flip one bit. The ordinary
comparison can rewrite all b bits. Output values can be arbitrary labels
and may recur. Distinct physical words are free to have the same readout.
The Lean interfaces are Rotor.Ordinary and Rotor.OneWrite at d=1 with the
predicate OrbitU.demand x, where x is an arbitrary function on natural ticks.

Say R(i,d) holds if x(n+d)=x(n) for all n≥i. Take t least with some
positive period and p least positive with R(t,p). In the absence of any
such pair, a finite machine is impossible: on the unique infinite input
path two states repeat, forcing all future outputs to repeat.

## 2. A return is more informative than a matching answer

If physical words at i and i+d coincide for d>0, determinism and the same
input imply identical entire output suffixes, hence R(i,d). This forces
i≥t. It also forces R(t,d): shift both n and n+d forward by i·p for n≥t;
the shifted pair is beyond i and the shift preserves both outputs.
Subtracting a multiple of p then gives R(t,d mod p). Minimality forces
p to divide d. In particular, a physical lasso **cannot** enter its
recurrent portion earlier than t, though it can enter later. No argument
infers a state collision from equal current replies.

This alone makes the first t+p ordinary states distinct. On a one-write
machine, for p>1 every step must actually flip a bit: staying once repeats
a state with d=1 and would freeze the whole run. Thus the XOR of all
physical bits alternates. Every positive return length is even. Combining
this with p dividing d forces d≥r, with r=p for even p and r=2p for odd
p>1. For p=1, d≥1 suffices and a self-loop is legal. Any repeat among
the first t+r words would have its first occurrence at or after t and
its second at or after t+r, a contradiction. This argument allows
arbitrary extra copies of the logical state; it never assumes that a
given implementation has the shortest tail or the shortest cycle.

## 3. Construct the whole tail and cycle, not just a cycle

For any b≥0 and any r≤2^b with r=1 or r positive even, there is a
Hamiltonian path order F of the b-cube such that F(0) and F(r−1) are
at distance at most one. The order can depend on r. For r=1 the two
vertices coincide. For r=2 use a single edge in the two directed senses;
there is no simple undirected 2-cycle in a cube.

Here is a direct recursion, formalized without a graph-library theorem.
The zero cube has one vertex. For one more dimension let H be the size
of either half.

* If r≤H, take the recursively chosen order in the left half and
  follow its reverse copy in the right. The join goes straight across
  and the prescribed prefix remains in the left.
* If r=2H use a full order in the left and its reverse copy in the
  right. The last vertex is also opposite the first across the cut.
* Otherwise H<r<2H. Then H is even and q=r−H is even with 2≤q<H.
  Take a right-half order G that closes after q vertices. In the left
  half choose a full order whose start copies G(q−1) and whose end
  copies G(0). These distinct endpoints are adjacent. To obtain it,
  take a recursive full order whose ends are adjacent, XOR-shift its
  first endpoint to zero, swap the differing coordinate to the required
  one and XOR-shift to the desired start. Now the join to G(0) and
  the closure from G(q−1) to the start are both crossing edges.

Use the first N=t+r vertices, reverse them, and XOR every word by the
new first vertex, so that the run begins at zero. In symbols,

    c(i) = F(N−1−i) XOR F(N−1),      0≤i<N.

Consecutive words are adjacent. The last word is at distance at most
one from c(t), by prefix closure. This handles all slack in 2^b−N,
including none: no extra control word or reserved phase bit is needed.

For example, with t=2, p=3, r=6, b=3 the independent construction gives

    000  001  [011  010  110  100  101  111]  -> 011.

The two pre-cycle outputs are 00; the bracketed cycle reads 001001.

## 4. Time-free realization and tightness

On the labels 0,...,t+r−1 advance i to i+1 if in range and to t
otherwise. Equip each label i with report x(i). Since R(t,r) holds, a
wrap does not change any future reports relative to the infinite word.
Formally, if a(n) denotes this finite orbit, x(a(n)+k)=x(n+k) for every
n,k. In the physical machine look up the unique label of the old word
c(i) and use a preassigned move taking c(i) to c(next(i)); outside the
image any bounded move and any fixed report are allowed. Neither lookup
receives n. The ordinary implementation uses the same logical advance
with r=p directly. Thus t+r and t+p are respectively the exact minimum
numbers of visited words and labels, and feasibility requires exactly
the capacities stated in the README. Bit widths are the respective
ceiling base-two logarithms (including zero bits when N=1). Since
t+p≤t+r≤2(t+p), at most one extra bit is ever needed.

A binary realization of each requested output type is t zeros followed
by infinitely many repetitions of p−1 zeros and a one. The separation
between consecutive ones forces minimal period p. If t>0 and the suffix
began earlier, the zero at t−1 would equal a one a positive multiple of
p later. This also works for p=1. Lean proves this for every t and p>0.

## 5. Prior graph results and scope

The graph lemma is not offered as a new pancyclicity theorem. A stronger
classical fact already gives its existence. For b≥2 and even r take
adjacent cube vertices u,v, and request distance
min(r−1,2^b−r+1) on a Hamiltonian cycle. This is odd, at least one,
and no more than half the vertex count. The two arcs then have lengths
r−1 and 2^b−r+1. Traverse the first arc from u, then the rest of the
cycle, dropping the final edge back to u. The first r vertices have
adjacent endpoints. This is an application of Kao, Lin, Huang and Hsu,
[Panpositionable Hamiltonian Graphs](https://combinatorialpress.com/ars-articles/volume-081-ars-articles/panpositionable-hamiltonian-graphs/),
Ars Combinatoria 81 (2006), 209–223. See also Shih, Lin, Tan and Hsu,
[The bipanpositionable bipancyclic property of the hypercube](https://doi.org/10.1016/j.camwa.2009.07.087),
Theorem 1 (2009), which includes shorter cycles.

Ordinary edge-bipancyclicity gives cycles of the required even lengths
≥4 but does not on its own supply the attached path through every
remaining vertex. Compare Li et al.,
[Bipanconnectivity and edge-fault-tolerant bipancyclicity of hypercubes](https://doi.org/10.1016/S0020-0190%2803%2900258-8)
(2003). Our recursion only needs the adjacent-endpoint case of
Hamiltonian laceability, supplied by a coordinate isometry above; for
a stronger prescribed-edge theorem when the dimension is at least five,
see Dvořák and Gregor, [Hamiltonian paths with prescribed edges in
hypercubes](https://doi.org/10.1016/j.disc.2005.12.045) (2007).

These are context, not Lean assumptions or a priority search for the
whole transducer statement. No asymptotic optimality outside the unary,
stationary, deterministic, exact-output model is inferred. In particular,
randomized average risks, an uncharged time-dependent reader, and
nontrivial input branching require different arguments.
