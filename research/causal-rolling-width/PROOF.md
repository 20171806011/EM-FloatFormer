# Proof: why persistence costs more than a local packing

The [contract](README.md) fixes a positive finite alphabet, a free
public clock and a hidden register of b bits. Write B_b(h) for the
number of vertices in a closed b-cube Hamming ball of radius h:

    B_b(h) = sum_{j=0}^h C(b,j), with C(b,j)=0 if j>b.

Only arrival ticks may change the register. We use X and Y both for
the two statistics and for their respective prediction tasks.

## 1. Reduction to exact indices

The conditional masses sum to 2dQ. Since 0≤X,Y<Q, each is strictly
between Q and 3Q. The X update is reduction of dX+a modulo Q. For
Y, the directions with indices 1,…,L are powers of two below Q=2^L.
The extra odd directions are at least 3 and below 2d≤Q. They are
distinct from the basis, from each other and from zero. XOR stays in
[0,Q), so induction proves the bounds at all times. Every word has
positive probability, and the update of either index is injective in a
for any old index: recover a from X' modulo d, or cancel the old Y
and invert g.

The probability spacing is 1/(2dQ). Below half that spacing two
different same-time target values require two different words, even
with arbitrary real reports. Conversely, a correct integer index gives
the exact probability. No controller has to predict both coordinates
simultaneously.

Each task reaches every index at the common time L. For X, precede
the k desired base-d digits with L−k zero letters (or simply use the
digits alone to reach it at tick k). For Y use j or 0 on tick j for
1≤j≤L according to whether bit j−1 is desired. Thus Q labels are
necessary and sufficient even with a free clock. A direct clocked
update of the index suffices. The usual binary cost is L bits.
See [Source](Source.lean), [Reach](Reach.lean), [Model](Model.lean).
Formal histories use the reverse list order; prose uses chronological order.

## 2. What a public clock and aliases can and cannot do

For lower bounds let every legal history w have a tag p(w). Assume
only that its immediate extensions have tags at distance at most one
from p(w), and that same-length words sharing a tag have equal target
indices. This weak relaxation even permits a writer that saw w in full.
Actual controllers meet it by §1. Different histories with the same
index may use different tags.

For the edge argument, choose one actual history for each reachable
pair (t,p). Select its transitions on all d letters, *once for this
pair*. Each chosen edge leads to an actual reachable tag at t+1.
The tag at (t,p) determines its logical index. The new logical index
depends only on the old logical index and the chosen letter, not the
representative. Thus all selected edges update the logical index
correctly, including when the next row chooses a representative other
than the arriving history. They can even be composed into a causal
update rule. This regularization uses the explicit update congruence
of the two tasks; a numerical forecast with no such congruence would
not justify it. See [Path.advance and Path.back_index](Edges.lean).

## 3. Constructions and the one-letter bound

From any fixed word the d one-letter extensions have different indices,
so b+1≥d (there are b toggles and a stay). For Y, the d−1 bits carry
columns g(1),…,g(d−1); decode the XOR of all live columns. Start at
zero, flip bit a when a≠0 and stay otherwise. This realizes Y forever
at b=d−1 ([Star](Star.lean)).

For X, use k disjoint banks of d−1 bits. A bank decodes to the XOR
of the column numbers of its set bits. At tick t+1 replace the value
in bank t mod k by letter a, flipping the column numbered by
old XOR a within that bank; zero means stay. The clock reads the banks
in cyclic order, with the newest value least significant. An all-zero
register supplies the initial padding. Every other bank is unchanged;
at tick t+1 the k−1 previous most recent values occupy precisely these
other banks. Hence the register implements the desired shift without
physically shifting any bits. [Bank](Bank.lean) verifies the arbitrary-k
noninterference, wraparound, base-d arithmetic and online writer, even
when extra bits are available.

## 4. Hard persistent lower bound: reverse edges

Let R_t be the set of actual tags at tick t and N_t its size. Draw
the d selected directed edges per member of R_t as in §2. For any
p in R_t at most **one** selected p→q may be followed by a selected
q→p. Indeed, X at t+2 still remembers the letter written at t+1
because k≥2. That letter is determined by the t+2 decoding of p
(the second newest digit). At p each letter selected only one edge.
No equivalence of the t and t+2 decodings is required. The stay move
is also an edge and is its own inverse.

Each of the other at least (d−1)N_t edges rules out its distinct reverse
move at t+1. The N_{t+1} active parents each have b+1 total moves,
of which d are already used. Consequently

    (d−1) N_t + d N_{t+1} ≤ (b+1) N_{t+1}.

If b<2(d−1), this forces strictly increasing positive integer counts
forever, contradicting N_t≤2^b. More explicitly, the contradiction
already follows by using sufficiently many ticks to make N_t≥2^b+1,
including the additional tick needed to inspect reverses. An argument
using only the first two ticks would miss this.

[Counting](Counting.lean) sums incidence indicators over all binary
toggle choices from p(empty). Its translation invariance makes counting
reverse edges valid. [Persistence](Persistence.lean) uses only that
invariance, initial mass at least one and finite mass at most 2^b;
no unproved cube-cardinality oracle is required.

This proves b_X≥2(d−1). For k=2 the rotating banks meet it exactly.
For Y every edge in the direct implementation can immediately be
reversed by the same letter: the reverse-edge argument truly uses the
task dynamics.

## 5. Weighted lower bound and an unbounded ratio

Take one prefix for each of the Q distinct X values at tick k; all
have different physical tags. Choose positive integer weights u≤v.
Give a register word weight v for each bit agreeing with the initial
word and u for each disagreeing bit, multiplying across coordinates.
The entire cube has weight (v+u)^b. A toggle can decrease the weight
by a factor no worse than u/v; a stay obeys the same bound. The
selected prefixes therefore satisfy

    d^k v^b u^k ≤ v^k (v+u)^b.

This argument does not rely on counting the number of paths producing a
particular endpoint. [Cube](Cube.lean) bounds the sum on distinct tags
directly by recursively bisecting the subcube. We know k≤kr≤d−1≤b,
so set u=k and v=b. Then

    (dk/b)^k ≤ (1+k/b)^b.

For any integer t≥2, Bernoulli gives 1+k/b ≤ (1+1/(tb))^(tk)
and (1+1/(tb))^b ≤ t/(t−1). For the latter one may apply
(1−x)^b≥1−bx to x=1/(tb+1) and take reciprocals. Integer-only
[Lower](Lower.lean) proves the equivalent cleared forms and obtains

    dk (t−1)^t ≤ b t^t.

Taking t=6 yields 15625 dk≤46656 b, hence dk<3b. Letting t tend
to infinity gives b≥dk/e; the limit step is written, not required for
the ratio theorem. For m≥0, set r=k=3m+5. The elementary inequality
r²<2^r for r≥5 follows from its base case and (r+1)²≤2r².
Thus L=kr≤d−1 holds. Every X width is then larger than m(d−1),
and d−1 is achievable and necessary for Y. This proves the
[unbounded ratio](Result.lean) with explicit finite witnesses in one
positive source **for each choice of parameters**.

## 6. Sharper finite tests (written refinements)

**First-branch restriction.** At tick one the d different tags are
centers of closed balls of radius k−1 containing all tick-k tags.
If one center is the initial word itself, the union covers all
supports of size ≤k−1 and those size-k supports meeting one of the
other d−1 toggled coordinates. If no center is the initial word,
the union covers all supports of size ≤k−2; supports of sizes k−1 and k
must meet one of the d toggled coordinates. In this second case the
excluded counts are C(b−d,k−1) and C(b−d,k). Both cases give exactly

    d^k ≤ B_b(k) − C(b+1−d,k).

The left side is the number required, not necessarily the union size.
The right side is the union size. This is stronger than an unrestricted
radius-k volume test whenever the removed term is positive.

**Reverse blocks.** Fix 1≤h≤k. From each tag choose continuations by
all d^h length-h blocks using §2; their endpoints are distinct because
the last h input letters are retained. Hamming distance is ≤h. For a
fixed starting tag, returning to it at tick t+2h fixes the suffix of
the first h letters of length min(h,k−h), by the decoding at t+2h.
Thus at most C=d^max(0,2h−k) of the first blocks can have their
reverse endpoint selected in the next layer. Each missing reverse is
a distinct source-destination pair. The same counting argument gives

    (d^h−C) N_t ≤ (B_b(h)−d^h) N_{t+h}.

If B_b(h)<2d^h−C, then N_{t+h}>N_t along an infinite subsequence,
which is impossible. Consequently B_b(h)≥2d^h−C for every h. The
two endpoints h=1 and h=k recover the immediate reverse and ordinary
ball bounds respectively. These written refinements restrict feasible
widths; passing them is not asserted sufficient.

## 7. Exact short horizon at k=2 (additional written result)

Now require forecasts only at ticks **0, 1 and 2** from the zero
initialization. The last two updates still have the same hard cap.
The first-branch inequality reduces to d²≤db+1−C(d,2), so b≥3d/2
for even d≥8. This smaller width is attainable:

* Use b=3d/2 and index the b+1 moves by 0,…,b, including stay as 0.
  Report the known initial index 0. The first letter i uses move i.
  These d words are distinct and the clocked report gives i.
* For a fixed first letter i, list all d/2+1 external moves
  d,…,b and the d/2−1 internal moves i+j modulo d for
  j=1,…,d/2−1. Use the second letter as an index into this list.
  No internal move equals i. Opposite directed pairs are never both
  used. The offset d/2 is deliberately omitted.
* Two distinct moves from zero identify an unordered pair of move
  numbers, including the case in which one is stay. A first move
  is always internal, so external pairs cannot collide across rows.
  Internal pairs cannot collide by the orientation just given.
  Hence the d² final words decode to all distinct two-letter values
  d i + a. Overlap with earlier ticks is legal because reports
  know the clock. No continuation beyond tick two is required.

Thus the short-horizon X optimum is 3d/2, but the perpetual optimum is
2d−2. Y still needs d−1 for either horizon by one-step fan-out. Its
two-tick reachable set need not be the full Q; the equal abstract cost
comparison in the main theorem concerns **perpetual** prediction.
