# How many physical bits are needed if few bits may change?

Keep the [scalar tracking model](README.md) and a constant target diameter 0 < E < 1 at every date. Let ℓ = aE+2η, g = E−ℓ > 0 and A = (1−ℓ)/g > 1. The case g ≤ 0 is already impossible with any finite register. The initial word can be chosen freely. Later updates must follow a fixed directed graph G on the physical words. We count distinct possible successors, including the unchanged word if allowed. The decoder can read the whole word. There is no hidden mutable state. Public time and time-varying label meanings are permitted, even in the lower bounds.

## 1. Local necessity and a global sufficient condition

If every parent has at most D allowed successors, the scalar lower bound gives the width recursion with M = D from that point onward. In particular D ≥ A is necessary, regardless of how the initial word is encoded. If a coloring with q ≥ A colors makes every outgoing neighborhood contain all q colors, it is sufficient. Use the stationary scalar table indexed by colors. Given the old word and the current report, compute the desired color and move to an allowed word of that color. This is a global constraint: the same new word cannot mean a different answer according to the forgotten parent.

## 2. A sharp obstruction at the fanout threshold

Suppose G is finite, strongly connected, has a self-loop at each vertex, and has exactly D ≥ 2 distinct successors per vertex. Let R be its directed diameter. At **A = D**, indefinite tracking is possible if and only if the common D-coloring above exists. This necessity also holds in the following explicit neighborhood below D. Define

    c = (D−1)a,     H = Σ_{i=0}^R c^i + c^(R+1)/(D−c).

If A ≤ D and (D−A)H < 1, any feasible policy forces the common D-coloring. The sufficient direction whenever that coloring exists was proved above.

**Proof.** Write σ = Dg−(1−ℓ) = (D−A)g. In any feasible system let W be the largest width of a reachable current word. The next largest width is at least T_D(aW+2η). Hence the next deficit from E is at most [σ+c(E−W)]/D. Iterating this affine inequality with c/D < 1 shows that for any τ > 0 there is a reachable word with deficit at most

    δ₀ = σ/(D−c) + τ.

Now consider a particular reachable parent of width v and deficit at most δ. Its report placements require length 1−L, L = av+2η. Each successor of width w covers at most max(0,w−L) of the start interval. Unused successors contribute zero. The collective slack relative to D full capacities E−L is

    D(E−L) − (1−L) = σ + c(E−v) ≤ σ+cδ.

If σ+cδ < g ≤ E−L, **every** successor is reachable and has width deficit at most σ+cδ. Otherwise losing even one whole capacity, or more than the slack from one capacity, would defeat the cover. This is a per-successor consequence, not merely a statement about the widest successor.

Set δ_{i+1} = σ+cδ_i. At τ = 0 this sequence is nondecreasing and δ_{R+1} = σH < g. Thus τ can be chosen positive so all these finitely many bounds remain strictly below g. After R steps all vertices are simultaneously reachable with deficit at most δ_R, by strong connectivity and the self-loops. The next-step decoding table is common to all these parents, even if the table changes at every date.

Use the same D markers at every parent: s_k = k(1−ℓ)/(D−1), 0 ≤ k < D. Each is a legal placement start since L ≤ ℓ. Every parent must have a child whose hull contains [s_k,s_k+ℓ−aδ_R]. Two distinct marker requirements cannot fit in a single hull of length at most E: their spacing exceeds g+aδ_R, equivalently σ+cδ_R < g. Color each child by its unique marker if it has one, and arbitrarily otherwise. Its color is a property of the child hull itself. Every parent reaches every color, proving the assertion.

## 3. B binary bits, at most h flips per update

A word has D = Σ_{i=0}^{min(B,h)} binom(B,i) possible successors. For an upper bound, use a block of 2^r−1 bits indexed by the nonzero binary r-vectors. Interpret the block by the XOR of the columns whose bits are on. To change the interpreted value from s to t, toggle the one column s XOR t, or do nothing if s = t. Thus each outgoing neighborhood contains every r-bit value. This is a Hamming syndrome construction, not a new coding primitive.

For any integer 1 ≤ h ≤ log₂ A the minimum physical register size satisfies

    (h/e) A^(1/h) ≤ B_min ≤ h (2^ceil((log₂ A)/h) − 1) < 2h A^(1/h),    (W1)

where e is Euler's number. The lower bound uses B ≥ log₂ A ≥ h and, with z=h/B ≤ 1,

    Σ_{i≤h} binom(B,i) ≤ z^(−h) (1+z)^B ≤ (e B/h)^h.

For the upper bound use h independent syndrome blocks, one flip in each, giving a common color alphabet of size at least A. If h ≥ ceil(log₂ A) then B_min = ceil(log₂ A) by freely rewriting that many bits. With no flips, the fanout is one and perpetual tracking at E < 1 is impossible.

For one flip, (W1) changes the storage requirement from logarithmic to linear in A. At A = 2^r the exact answer is B_min = 2^r−1. More generally, at the critical point A = B+1, feasibility for that B is equivalent to B+1 being a power of two. Indeed the common coloring from Section 2 must use each color once in every neighborhood. Counting incidences for a fixed color gives (B+1) times the size of its color class equal to 2^B; conversely the syndrome construction applies. In the terminology of [Francis and Rajendraprasad](https://arxiv.org/abs/2103.10713) this is a closed-neighborhood domatic coloring.

## 4. The two-bit trap: one extra bit buys nothing

The one-flip graph on two bits has four words and three outgoing choices per word. Yet its **infinite-horizon optimum equals the one-bit optimum**. In particular it is infeasible for the entire interval 2 < A ≤ 3 where the fanout test alone would permit it.

At a given step let k be the number of reachable parents. A parent is forbidden to write just its bitwise opposite. Every reachable parent has to reach some child hull touching 0 and some child hull touching 1, because the hidden innovation can force either endpoint. These classes are disjoint for E < 1. Use actual closed hulls of reachable states, including singletons. If an endpoint class has only one word, that word must be reachable from **every** parent. The intersection of the k outgoing neighborhoods has size 4−k. Consequently:

* For k = 1 or 2 at least two child words touch endpoints.
* For k = 3 the two classes cannot both be singletons, so at least three child words touch endpoints.
* For k = 4 each endpoint class needs at least two words.

The reachable count therefore cannot decrease. It eventually stabilizes at 2, 3 or 4, and at that point every reachable child touches an endpoint. For a parent of width v, consider its feasible central placement [(1−L)/2,(1+L)/2], L = av+2η. Whichever endpoint the selected child touches, that child has width at least (1+L)/2. Thus the eventual lower recursion is precisely the two-label bound, even with public time and arbitrary noninterval encodings. Conversely one physical bit can be ignored and the other freely written.

For 2 < A ≤ 4 exactly **three physical bits** are needed: two fail by this argument and three suffice by the four-color syndrome. With a=1/2 and η=0 the optimal worst errors with one and two physical bits are both 1/3, while three physical bits achieve 1/5. This is a count of bit positions and allowed changes, not an estimate of energy, wear or runtime.
