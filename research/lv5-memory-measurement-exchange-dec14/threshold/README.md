# When one more bit or one more comparison replaces a clock

**Status.** Exact deterministic, zero-error mathematics for an idealized
endpoint channel. One reliable tag is written before a decoder-only receipt;
every fresh threshold can drift, and at most one returned bit can be flipped
adversarially. No recordings, training, physical claims, or held-out data.
This is not a theorem for arbitrary noisy sensors, or a priority claim.

**Result in one example.** There are 174 possible stopping indices. Only after
the old tag has been saved does the decoder learn a cyclic interval of 87
possible indices. The comparator can drift by one unit in either direction,
and one fresh answer may be inverted. With two saved bits and eight fresh
adaptive reads, a deterministic clockless encoder needs **exactly 87 working
states** (seven bits). Keep the same world:

| Saved bits | Fresh reads | Least encoder working bits |
|---:|---:|---:|
| 2 | 7 | impossible |
| 2 | 8 | 7 |
| 3 | 8 | 3 |
| 2 | 9 | 2 |

The state budget is charged **before** the receipt. It does not include the
decoder. These jumps are not fitted to measured data. The examples plug
exact finite CPU capacities into structural Lean theorems. Infinitely many
growing worlds exhibit the one-read and one-bit drops simultaneously.

## 1. Channel, quantifiers and cost

Let the source endpoint be an integer $0\le x<N$. First store a reliable
label $E(x)\in\{0,\dots,K-1\}$. No other trace is available to the decoder.
The label does not see the later receipt. A mode $(W,d,q)$ comes from a
prescribed menu: $1\le W\le N$ and $d,q$ are nonnegative integers. A receipt
specifies the mode and an origin $a$ such that $x=(a+i)\bmod N$ for some
$0\le i<W$. The receiver has to recover $x$ for **every** permitted mode,
origin and consistent endpoint. The cyclic domain allows windows across the
seam, but **thresholds compare the local, unwrapped index** $i$.

At each of at most $q$ fresh steps the decoder chooses an integer cut $t$
using the receipt, tag and previous bits. It asks if $i+\delta<t$, where an
adversary may select any real $0\le\delta\le d$ afresh. Equality means no.
Across the whole interrogation, at most one answer may additionally be
flipped. For $d=2$, shifting every cut by one gives the symmetric
$[-1,1]$ convention. We charge each comparison, permit redundant cuts
including extremes, and pad shorter trees to depth $q$. There is no error
in the old tag or receipt. The decoder gets the drift bound, **not** the
realized drift. It does not learn $x$ through the clock, timing of the
receipt or other side channels.

For one candidate and one observed bit, charge a mismatch on yes iff
$i\ge t$, and on no iff $i+d<t$. A chronological path is possible iff
its total charge is at most one: each zero-charge bit has a permitted
offset, and the one remaining bit can be inverted. Exact recovery is
therefore equivalent to at most one consistent candidate at each leaf.
For fixed $N$ and any finite menu the constructive decoder is a finite
decision tree (or the recurrence below), not access to unbounded real
state. The same optimum also holds for a single fixed but unknown offset:
the lower bounds use static choices; the constructions tolerate varying
offsets. These are written channel interpretations of the discrete
`loss`/`Solves` relation.

We distinguish two source interfaces.

* **Static.** Any map $E$ is allowed. Only the number of saved labels is
  priced.
* **Clockless.** Starting from a fixed state, before the stop the source
  receives $x$ identical ticks. Each tick applies the **same deterministic**
  transition. At stop, the state emits one tag and is discarded. No clock,
  tick counter or varying transition is supplied for free. The source has
  $M$ states and $K$ available tag values; these are separate budgets, not
  additive simultaneous registers. The physical tick trace does not repeat
  around a circle. Only $0,\ldots,N-1$ are possible stops. The periodic
  extension of $E$ is solely for expressing the receipt.

The analysis does not minimize decoder work, tree-description size, latency
or sensor implementation cost. For example, with the receipt and tag on
read-only inputs, the decoder can retain the finite history of at most
$q$ bits plus a round index and use precompiled tables. For an unbounded
menu, the statement quantifies over the local decoders; no uniform bounded
circuit for an unbounded mode index is being asserted.

## 2. Reduce the interrogation, not the encoder, to a rank game

Let $C(q)$ be the maximum number of ordered ranks searchable with $q$
adaptive prefix comparisons, no drift and at most one lie. A maximum
exists: a singleton works, restriction preserves success, and truthful
answer strings alone bound the size by $2^q$. Both the rank game and
the encoder optimize over policies; no policy is fixed as input.

**Local criterion** (`local_iff`). Fix a tag and receipt. Let $H$ be its
increasing list of feasible local indices. The channel is solvable iff

1. $|H|\le C(q)$, and
2. consecutive elements differ by more than $d$.

Indeed, if $i<j\le i+d$, the first endpoint with constant offset $j-i$
and the second with offset zero agree at every adaptive cut. With all
offsets zero, a cut is a prefix of the feasible ranks, giving the other
necessity. Conversely a rank cut after $k$ candidates can be placed at
the first excluded index, or $W+d$ if none is excluded. The last included
candidate plus its maximum offset is strictly below this cut. Every rank
decision is thus implemented exactly up to the same possible lie.
The whole controller uses the same tag through all paths.

**Exact finite computation of $C$** (written derivation; `threshold.py`).
After any transcript list the remaining points in order, deleting
impossible ones. Those with their lie still available form a contiguous
block: zero discrepancies means satisfying an intersection of half-lines.
Write $(l,h,r)$ for spent, unspent, spent block sizes. If a cut includes
$a,b,e$ from the three blocks respectively, where $(a,b,e)$ are the
prefix counts of **one** cut, the children are

$$
 (a,b,e+h-b),\qquad (l-a+b,h-b,r-e).
$$

On yes the excluded clean ranks spend their lie; the excluded spent
ranks disappear. On no the rule reverses. Deleting holes is harmless
since an integer cut can separate any neighboring survivors. A position
is winning at depth zero iff its total size is at most one; otherwise
one needs some cut with **both** children winning at one less depth.
This inductive characterization is exact, not a relaxation to arbitrary
subset queries. It is a three-count dynamic program, independent of the
source, receipt layout, encoding and number of modes.

The volume $V_q=l+(q+1)h+r$ cannot exceed $2^q$: each clean rank has
$q+1$ distinct histories (no flip, or one at a given time), each spent
rank has one, and different ranks must have disjoint histories. Volume
prunes the recurrence but does not in general decide it. With no clean
ranks it is sufficient by balanced binary search.

| q | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|---:|---:|
| C(q) | 1 | 1 | 1 | 2 | 2 | 4 | 7 | 12 | 22 | 40 | 76 | 142 |

At $q=4$, three ranks pass the $15\le16$ volume test but a first answer
leaving at least two clean and one spent (or three clean) already needs
at least nine of eight possible suffixes. At $q=6$, eight ranks pass
volume **and** a balanced first split, but the ordered recurrence fails;
the separate uncompressed minimax oracle checks this negative. Arbitrary
subset queries really can handle eight: for a three-bit index $a,b,c$,
the six-bit code $(a,b,c,a\oplus b,b\oplus c,a\oplus c)$ has minimum
distance three. It is not a threshold protocol.

A direct order estimate helps interpret the clock result. At depth $j$
the children's volumes sum to the parent's; moving the cut across a
single point increases the yes volume by $1$ or $j-1$. It starts at $h$
and ends at $V_j-h$. For $j\ge4$ a nearest half split leaves each child
at most $(V_j+j-1)/2$. Iterating to depth three gives

$$
 V_3\le 2^{3-q}V_q + \sum_{j=4}^q (j-1)2^{3-j}
       < 2^{3-q}V_q+4 .
$$

Thus for $q\ge3$ any initial volume at most $2^{q-3}$ leads to integer
$V_3\le4$, which is solvable: either at most one clean point and nothing
else if it is present, or at most four spent points. Together with the
volume upper bound this proves $C(q)=\Theta(2^q/(q+1))$. This short
asymptotic argument and the table are **not** the formal kernel proof;
`capacity_growth` proves the weaker sufficient growth
$C(q)\ge2^{\lfloor q/3\rfloor}$ directly through repeated comparisons.

If the cuts must all be fixed before seeing any reply, the exact capacity
is instead $1+\lfloor q/3\rfloor$. Consecutive ranks need Hamming
distance at least three; the cuts distinguishing different adjacent
pairs are disjoint. Tripling each separating cut attains the bound.
This static-queries comparison is written, not a premise of the adaptive
theorems.

## 3. Simultaneous static optimum: one label for every later mode

For a mode let $S=\min(W,d+1)$ and $C=C(q)$. For a nonempty menu define

$$
 A_*=\min_{\rm modes}\left\{
    \left\lfloor NC/W\right\rfloor,\ \left\lfloor N/S\right\rfloor
    \right\}.
$$

**Theorem 1** (`cyclic_menu_iff`). The least number of labels is exactly
$K_*=\lceil N/A_*\rceil$. Equivalently there must exist a common positive
integer $A$ satisfying

$$
 N\le KA,\quad WA\le NC,\quad SA\le N\quad\text{in every mode.}
$$

For *any* fixed positive $K$, take $A=\lceil N/K\rceil$ and use

$$
 E(x)=\left\lfloor\frac{(xA)\bmod N}{A}\right\rfloor.
$$

It works simultaneously for **every mode supportable by any static
$K$-tag scheme**, even if the latter schemes were separately optimized
for each mode. In particular for one fixed $W,d,K$, no number of
readings can repair $SA>N$; otherwise the least fresh budget is the
first $q$ such that $C(q)\ge\lceil WA/N\rceil$.

*Necessity.* A largest class has size $A\ge\lceil N/K\rceil$. Each
length-$W$ cyclic window contains at most $C$ of its elements and each
length-$S$ window at most one by the local criterion. Sum over all $N$
origins: every position is counted $W$ or $S$ times respectively.

*Sufficiency.* The formula uses at most $K$ labels by $N\le KA$.
Let $\lambda_x=\lfloor xA/N\rfloor$ on the unwrapped axis. A hit of
tag $t$ implies
$N\lambda_x+tA\le xA<N\lambda_x+(t+1)A$.
Consequently successive hits of the same tag have strictly increasing
laps $\lambda$. In a window of width $W$ the lap difference of any two
hits is less than $C$: if it were at least $C$, their scaled distance
would exceed $NC-A$, whereas it is at most $(W-1)A\le NC-A$.
Likewise, replacing $(W,C)$ by $(S,1)$ proves the clearance condition.
Apply the constructive rank decoder.

The global packing step matters. On $N=5,W=4,d=0,q=3$, every single
window could be split into two pairs, yet no one two-tag encoder can
serve all rotations: $A_*=\lfloor 10/4\rfloor=2$ and $K_*=3$. On
$N=30,W=15,d=2,q=5$, adaptive reads need four tags; fully preselected
cuts need eight. The latter follows by the same proof with the static
rank capacity.

## 4. Universal clockless lift and sharp obstruction

**Theorem 2** (`clockless_lift`, `one_extra_bit`). If the static problem
admits $K$ labels, the clockless version admits at most $K+(N\bmod K)$
states with as many label values, simultaneously for the same menu.
Hence when $b$ static bits suffice, $b+1$ working bits and $b+1$ stored
bits always suffice. Conversely the reachable source state at stop is
itself a refinement of any emitted tag, so every clockless solution needs
at least $K_*$ working states as well as $K_*$ labels.

*Construction.* Put $\mu=N\bmod K$. Emit a distinct singleton state
for each of the first $\mu$ positions, then cycle through $K$ different
states. The regular block has length divisible by $K$. Repetitions have
cyclic gaps at least $K$, including across the seam. The necessary static
bounds give $W\le KC$ and $S\le K$ in every mode, so the local criterion
holds. If $K>N$, there are only singleton stops; the same upper budget
is still valid.

The next family shows why one cannot simply keep the **same** number
of old bits at logarithmic-in-$K$ clockless work. Take $c=C(q)\ge2$,
$W=4c-1$, $N=2W$, $d=2$, all rotations. Let $b$ and $m$ count old bits
and encoder working bits.

**Theorem 3** (`binary_frontier`). Exact feasibility is

$$
 (2^b\ge4\ \land\ 2^m\ge W)
 \quad\lor\quad
 (2^b\ge8\ \land\ 2^m\ge8).
$$

This is a bit-budget theorem; it does not assert that six is always the
minimum state cardinality when five labels are permitted.

*Upper bounds.* A $W$-state counter emits $(x\bmod W)\bmod4$.
Its tag word is $W$-periodic. Every $W$-window contains at most $c$
hits per tag; the shortest same-tag gap is three since $W=4c-1$.
Alternatively Theorem 2 at $K=4$ uses six states and six labels, since
$2W\bmod4=2$.

*Why four old tags force a counter.* Every length-$W$ window needs at
least four tags. With at most four, each tag has at most $2c$ hits on
the whole circle, by partitioning it into complementary windows. If each
had at most $2c-1$, the total would be at most $8c-4<2W$. A saturated
tag therefore occurs exactly $2c$ times and its indicator $f$ has exactly
$c$ hits in **every** width-$W$ window.

If the autonomous state repeats at $u<v<W$, put $p=v-u$. Determinism
forces $f(u+j+p)=f(u+j)$ for $0\le j<W$, all within the stop domain.
Sliding a $p$-window from $u$ now gives a constant count $k$ at the
next $W$ origins. Sum $f(u+i+j)$ over $0\le i<p$, $0\le j<W$ in the
two orders: $pc=Wk$. But $4c=W+1$, forcing $W\mid p$, impossible.
Thus the first $W$ working states must all differ. The argument applies
also to any machine with at most four working states, even if more tags
are offered: emit the working state as the tag and reconstruct the old
emission at the decoder. This forces at least five states and hence
three binary bits. The pigeonhole and period arguments are formalized in
`saturated`, `period_rigidity`, `rigid_machine` and
`small_work_impossible`.

## 5. Change the fresh budget, not the world

Now hold **any** $c\ge2$ fixed, $W=4c-1,N=2W,d=2$. Write
$B=C(q')$ for a possibly different read budget $q'$. Keep two saved
bits. This need not be the same budget that defined the world.

**Theorem 4** (`two_stored`). The least number of encoder working bits is

| Condition | Optimum |
|---|---:|
| $B<c$ | impossible |
| $B=c$ | $\lceil\log_2 W\rceil$ |
| $B>c$, $N\bmod3\ne2$, and $W\le3B$ | 2 |
| all other $B>c$ | 3 |

For $B<c$ use the four-tag population bound, and for equality use the
rigidity proof above. For $B>c$ keep the six-state trajectory from
Theorem 2 but change the tags: the two transient states emit 1,2, then
cycle 0,1,2,3. The regular part alone had clearance four and at most
$c$ hits per window; at most one transient is added to each tag. The
two re-used labels have nearest occurrences at distance three on either
side of their transient. Thus capacity $c+1$ suffices with four labels
and six working states.

To see when four states suffice, consider a state collision among
positions $0,\ldots,M$ with $M\le4$. Clearance rules out periods one
and two. Period four would have to start at zero, making tags at
$N-2$ and zero equal, forbidden across the seam. Consequently period
three holds from position one at the latest. If $N\bmod3=2$, positions
$1$ and $N-1$ collide across the seam. Moreover a $W$-window starting
at one has at least $\lceil W/3\rceil$ copies of its first tag.
Conversely when neither obstruction holds, emit transient tag 3 then
cycle 0,1,2. Every repeated tag is separated by three or more, even
across the seam, so every window meets the population constraint.
Fewer than three states cannot avoid an immediate collision. The
argument uses the chronological stop domain, not periodic dynamics
assumed from the outset.

**Consequence: unbounded one-step substitution.** Three additional
comparisons can reliably split $2C(q)$ ranks into two halves by majority
and then use the old strategy, so $C(q+3)\ge2C(q)$. For every saturated
family member three extra reads always suffice for at most six working
states at the same four tags (`three_extra`). And in each block of three
successive budget increments at least one is a strict increase. For
every such increasing step $q\to q+1$ with $C(q)\ge2$, choose **one**
world $W=4C(q)-1$ and compare its resource options. At two stored bits
and $q$ reads, the work width is $q-\log_2 q+O(1)$ by Section 2. Either
one additional saved bit **or** one additional fresh read reduces that
width to at most three. There are infinitely many such worlds. This
does not claim a jump on every increment ($C(3)=C(4)$), or a comparable
lower bound for encoders with a free tick index or access to future
receipts. It also does not price the decoder as a two- or three-bit
machine.

## 6. Verification boundaries and replay

The package uses only the Python standard library and Lean's bundled
`Std`. In this directory, with official Linux x86-64 Lean **4.36.0**
`bin` first on PATH, run:

```sh
sha256sum -c SHA256SUMS
python3 -B audit.py | diff -u audit.txt -
python3 -B verify.py | diff -u kernel.txt -
```

For a direct non-pipeline exit code use `python3 -B audit.py` and
`python3 -B verify.py`. No downloads occur. Python replay was captured
on 3.12.16. Run without `-O`; the audit refuses optimized mode.
`verify.py` pins the two Linux executable hashes, compiles in a clean
temporary directory with `--trust=0` and warnings as errors, prints
dependencies of all 86 named theorems, rejects dependencies outside
`propext`, `Classical.choice`, `Quot.sound`, and runs ordinary and
`--fresh` replay. Lean itself, its standard library, and the host are
assumed trusted; this is not a second independent proof assistant.

* **Lean:** `Frontier.lean` encodes reverse-chronological transcript
  costs, arbitrary adaptive plans and uniqueness, not a placeholder
  population test. It proves rank-game capacity existence, the local
  equivalence, the globally optimal density criterion, the clockless
  upper lift, the exact binary frontiers, and elementary doubling and
  growth. The existential rank-cut construction uses choice; the finite
  implementation is supplied separately. The static minimum formula
  and the tables of minima are arithmetic readings of the decision
  theorems. For `cyclic_menu_iff` the formal relation uses periodic words;
  the endpoint interpretation restricts all widths to $1,\ldots,N$.
* **Written:** the physical interpretation of mismatch costs, equivalence
  to fixed unknown offset in the optimum, the rank recurrence and its
  pruning, the tighter asymptotic estimate, the nonadaptive comparison
  and the infinitely many one-read corollary. Nothing in the proof
  verifies an actual channel or a continuous timestamp.
* **CPU:** `threshold.py` implements the independent-of-source rank
  dynamic program, tag maps, online emission witnesses and a decoder
  taking an actual bit callback. `audit.py` independently solves the
  full mask minimax game without the compression, clearance rule or
  volume pruning. It compares 1,760 spent/clean/spent cases through nine
  ranks and 28,688 local subset/offset cases through eight positions,
  for budgets 0–7. The capacity table at larger rank counts comes from
  the compressed recurrence, not exhaustive uncompressed checking there.
* **Global checks:** all 5,295 canonical partitions for $N=1,\ldots,8$,
  all rotations, 960 individual modes and 92,064 unordered distinct
  mode pairs (within each $N$) test the cyclic formula. Modes cover
  each width, $0\le d<W$ and $0\le q\le7$. Larger drift bounds add
  nothing to clearance at that width. For $(q,W)=(3,7)$ the autonomous
  oracle covers trajectories up to seven distinct states, and for
  $(5,15)$ up to eight only, with all output partitions using up to
  four tags. The latter finite check alone does **not** prove a
  fifteen-state lower bound. The two-bit regime check covers 276
  $(W,q')$ cells, enumerating all at-most-four-state transient/cycle
  shapes with injective emission, and verifying the constructions.
* **Actual controller paths:** the audit traverses all reachable answer
  histories for the specified three codes at budgets 3, 5, 6, 7 and
  8. Raw mismatch recomputation checks every update; 554,652 nonempty
  terminal histories are reached, plus 101,606 in the fixed-world
  extra-read tests. The separate callback test exercises 39,894 full
  decodes through budget six using one varying offset pattern and every
  placement of the possible lie. These deterministic enumerations are
  not independent statistical samples. The code and the mathematical
  proofs are distinct artifacts; Python correctness is not proved by Lean.

## 7. Relation to earlier work

The comparison-with-errors subproblem is classical: see
[Rivest et al., *Coping with Errors in Binary Search Procedures*, 1980,
especially Theorem 2](https://people.csail.mit.edu/rivest/pubs/RMSKW80.pdf).
Decoder-only side information and zero-error coloring are also classical:
[Witsenhausen, *The zero-error side information problem and chromatic
numbers*, 1976](https://ieeexplore.ieee.org/document/1055607/). At zero
fresh budget, the cyclic packing criterion specializes to a coloring
constraint. With active queries it also constrains multiplicities.

The project's earlier [edge certificates and noiseless fresh
thresholds](https://github.com/20171806011/EM-FloatFormer/tree/0f23573fbc7bb8659e6515fe9e13189882fb9e75/research/lv5-iq-edge-certificates-dec14)
price questions on a given exact feasible set. Here a *single earlier*
coding mechanism must work across all later rotations/modes, with an
additional bounded drift and one adversarial lie. The clockless
obstruction and its disappearance under changing one resource concern
the source before the receipt. No measured I/Q residual has been used
as an offset bound. The window promise, local threshold hardware and
lie budget would all have to be justified separately before application.
