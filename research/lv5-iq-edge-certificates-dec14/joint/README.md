# Both edges are unknown: the exact price of a reliable side label

**A deterministic ideal-model theorem, not a detector or an RF experiment.**
An integer interval is recorded once. A later reader receives noisy block
counts and a finite, *reliable* label prepared **before** the noise is known.
How many labels guarantee both edges exactly, with no duration hint?

At 64 rows of 128 samples, the minimum fixed width jumps from **7 to 14
bits** when a simultaneous absolute residual bound first includes half a
sample per row. This is a worst-case statement over every nonempty interval,
including very short ones. It does not estimate an actual receiver's error.
For any known error budget one encoder attains the corresponding lower bound. Even a clocked one-pass
source encoder can use that same number of binary state bits at these
dimensions. The downstream reader has the whole noisy row vector as separate
side information, not charged to this width.

## 1. Observations, scope and question

Let $B\ge1$ integer, $R\ge1$ rows, $N=RB$. A single event occupies
integer samples $[s,e)$ with $0\le s<e\le N$. Its known-grid counts are

$$
 n_j=\bigl[\min(e,(j+1)B)-\max(s,jB)\bigr]_+,\quad 0\le j<R.
$$

The reader sees $z_j$ with $|z_j-n_j/B|\le\varepsilon$ simultaneously,
where $\varepsilon\ge0$ is given independently. No distribution,
independence across rows, or duration prior. There is no unknown gain,
baseline, sign, phase, extra event, or uncertain presence. The encoder
sees the exact event (or its binary source stream), not merely the same
noisy observation. It knows $B,R,\varepsilon$; it does not see $z$.
The goal is zero error for *every* compatible observation, not pointwise
probability of success. If a label can be made only from $z$, it cannot
split a collision at that $z$.

Motivation: the
[fixed release reader](https://github.com/20171806011/EM-FloatFormer/blob/68f8f36357a24eb9cd8d9936de318cb5d10ece70/research/lv5-falsification-dec14/01-dense-iq/dense_reader.py#L39-L86)
uses a 769-sample template in its onset search and reported `sample`
end. Its other `measured_stop` fits ideal occupancies after selecting
start, phase and sign. We ask a different question: neither edge is fixed
and every positive length is allowed. The implementation-transfer budget
of 0.036 in the
[release derivation](https://github.com/20171806011/EM-FloatFormer/blob/68f8f36357a24eb9cd8d9936de318cb5d10ece70/research/lv5-falsification-dec14/01-dense-iq/DERIVATION.md)
is **not** a bound relative to this ideal vector. No pre-existing test,
gate, reserved data or measured result changes here.

Set $q=\min(B,\lfloor 2B\varepsilon\rfloor)$. Intervals $p,r$ admit
the same observation iff $\|n(p)-n(r)\|_\infty\le q$: necessity is
the triangle inequality and integrality, sufficiency takes the midpoint.
Call such pairs *close*. In particular an integer half-tick witness always
suffices; real-valued noise buys no additional ambiguity beyond this graph.
An encoder works iff no two distinct close intervals have equal labels:
one direction is indistinguishability; the other decodes the unique
compatible interval of the given label. Outside the model, reject when
none fits. This uses the [one-shot zero-error side-information coloring criterion](https://ieeexplore.ieee.org/document/1228155/),
not an average entropy or a long-block asymptotic code. The explicit
coloring below is for this interval family; no priority claim.

## 2. Complete raw inverse, without a label

For each row form an integer range
$[L_j,U_j]=[\lceil B(z_j-\varepsilon)\rceil,\lfloor B(z_j+\varepsilon)\rfloor]\cap[0,B]$.
If any range is empty the observation is incompatible. A row is *forced*
if $L_j>0$. All formulas here also handle arbitrary nonempty integer
boxes in $[0,B]$. Write $C_B(d)=dB-d(d-1)/2$, the count of single-row
intervals of lengths 1 through $d$, with $C_B(0)=0$.

* **No forced row.** Every span within row $j$ of length
  $1,\ldots,U_j$ is feasible. Longer spans crossing rows require
  first/last counts independently in $1,\ldots,U_j$ at their respective
  rows and every intervening row to admit $B$. Sweeping left to right,
  initialize $D=0$; add $C_B(U_j)+D U_j$ pairs at last row $j$,
  then replace $D$ by $U_j+\mathbf1_{\{U_j=B\}}D$. Indeed $D$
  counts legal left edges in earlier rows with all intervening rows full.
  Zero total means impossible under the positive-event promise. Otherwise
  the earliest and latest rows with positive upper bound contain the two
  extreme one-sample placements. Endpoints need not fill the range between
  these extremes. An optional null event would add another hypothesis.
* **Exactly one forced row $i$.** Let $l=L_i,\ u=U_i$.
  From its left boundary accumulate leftward the available extension $a$:
  add each optional row's upper bound, stopping after the first below $B$
  or the record boundary. Similarly obtain $b$ to the right.
  For $x=s-iB,\ y=(i+1)B-e$, the *joint* inverse is
  $$
    x\ge-a,\quad y\ge-b,\qquad
    B-u\le\max(x,0)+\max(y,0)\le B-l.
  $$
  The projected ranges for $x,y$ are respectively $[-a,B-l]$ and
  $[-b,B-l]$. They are generally **not** a product. At each fixed
  central count $d$ there are $B-d+1$ inner placements plus $a+b$
  one-sided extensions; only when $d=B$ can both sides extend, adding
  $ab$. Thus the count is
  $C_B(u)-C_B(l-1)+(u-l+1)(a+b)+\mathbf1_{\{u=B\}}ab$.
* **At least two forced rows.** Let $i<k$ be the first and last.
  All strictly intervening rows must admit $B$; otherwise reject.
  Compute $a$ outside $i$ to the left, $b$ outside $k$ to the
  right as before. Now the inverse is exactly a product of integer ranges:
  $$
  \begin{aligned}
  s &\in [(i+1)B-U_i-a\mathbf1_{\{U_i=B\}},\ (i+1)B-L_i],\\
  e &\in [kB+L_k,\ kB+U_k+b\mathbf1_{\{U_k=B\}}].
  \end{aligned}
  $$
  Only a full outer forced row allows an extension past it, and the two
  choices then constrain disjoint rows. Multiply the inclusive lengths.

These are necessary and sufficient by the contiguous interior/full-row
structure. The routine `summary` returns the count and exact coordinate
extrema in $O(R)$ arithmetic. For a *particular* observation the only
exact raw certificate is count one; zero means model/bound mismatch,
not a negative physical finding. A larger count means ambiguity.

**Sharp diameters.** For $q<B$, every box has width at most $q$ and
an optional row has $U_j\le q$. Thus either coordinate's diameter is
at most $2q$ with at least two forced rows, $B-1+q$ with one, or
$N-1$ with none. The last feasible case requires $q\ge1$.
For $R\ge6$, each feasible case attains its stated bound for both
endpoint diameters simultaneously:

1. Use the midpoint of the profiles of $[B-q,5B-q)$ and
   $[B+q,5B+q)$. Each affected row changes by just $q$; at least
   two rows remain forced.
2. Use $[B-q,B+1)$ and $[2B-1,2B+q)$. Both have count one in row 1.
   Put that row's observation at $1/B+\varepsilon$ to force it; put
   each adjacent row at $q/(2B)$, and zero elsewhere.
3. Use $[0,1)$ and $[N-1,N)$ and the profile midpoint.

For $q=0$, a nonempty exact profile in just one row with length $d$
has $B-d+1$ placements; a multi-row profile identifies the run. At
$q=1$, distinct *multi-row* intervals $[1,129)$ and $[2,129)$
at $B=128$ already collide at their midpoint. An independently known
start would exclude that pair. An unknown start cannot be treated as
a harmless nuisance parameter.

## 3. Tight side alphabet: a clique that colors the whole graph

For every $R\ge14$ the minimum number of labels is
$$
 K_* =
 \begin{cases}
 B,&q=0,\\
 R C_B(q)+(R-1)q^2,&1\le q<B,\\
 N(N+1)/2,&q=B .
 \end{cases}
$$
The two extreme formulas hold even for $R\ge1$. The condition 14
is sufficient for this construction, not asserted necessary. The
deterministic fixed-width cost is $\lceil\log_2 K_*\rceil$.
At $q=0$, single-sample positions in one row force $B$ labels.
The end residue $e\bmod B$ suffices because a single-row count
fixes duration and a multi-row profile is unique. At $q=B$ all
runs share the vector of halves, so rank all intervals by
$e(e-1)/2+s$.

For the middle case define **low** runs as those with no row count above
$q$. They all fit the *same* observation $z_j=q/(2B)$. They occupy
one row with length $\le q$, or two consecutive rows with independent
positive extreme counts $\le q$; a full intervening row would exceed
$q$. This gives the claimed clique of $H=R C_B(q)+(R-1)q^2$
runs. It is not enough to know that a given observation can be compressed:
the following encoder chooses its label before the observation is chosen.

**Rank the clique.** Write $D=C_B(q)+q^2$. For first row $i$ use
base $iD$. Within it assign single-row length $d$, offset $x$
the rank $C_B(d-1)+x$. Two-row counts $a,b$ have rank
$C_B(q)+(a-1)q+b-1$. The last row has no following row, so the
combined ranks fill exactly $[0,H)$.

**Distinguish high runs.** Let $i,k$ be the first and last occupied
rows and $h$ the first row with count above $q$. Necessarily
$h=i$ or $i+1$. Two close runs that are both high each cover
the other's first high row. Their first indices can differ by at most
one: otherwise an intervening full row in the earlier run meets zero
in the later run. The same argument holds at the other edge. Write
$w=q+1$. Give high runs the following two disjoint tag classes:

* one row: offset $x$ and length modulo $w$, using $Bw$ tags;
* multiple rows: first and last row parities and first and last counts
  modulo $w$, using $4w^2$ tags.

Two close high single-row runs coincide in row and equal tags recover
both offset and length. In the multi-row case parity resolves a possible
one-row jump and congruence resolves counts differing by at most $q$.
Thus an equal tag on close high runs identifies the entire interval.

**Reuse rather than add labels.** The first seven rows accommodate
$H_7=7C_B(q)+6q^2$ low ranks with both endpoints inside, starting
at 0. The last seven do the same starting at $(R-7)D$. These two
palettes are disjoint for $R\ge14$, even with low runs crossing
the boundary (they are in neither palette). For $1\le q<B$,
put $P=B(q+1)+4(q+1)^2$; then
$$
 2(H_7-P)=(q-1)(9q+10)+(12q-2)(B-q-1)\ \ge 0 .
$$
This includes $q=B-1$ and even equality at $B=2,q=1$.
If $h<7$, use the tag in the last palette, otherwise in the
first. Even at $h=6,7$ or at the record extremes, the low run of
that rank has zero at $h$, hence cannot be close to this high run.
Equal labels of two high runs require the same palette and same tag.
All $H$ labels suffice.

**Decoding.** Invert the low rank directly (binary search the cumulative
single-row bins). A high candidate has at least one forced row since its
count there exceeds $q$. Its first and last occupied rows are the
outer forced rows or one row farther out. For the multi-row tag use
parities to select them and lift each residue in its box (at most one
possibility); the single-row tag uses the only forced row. Recheck all
rows and the label, rejecting if neither hypothesis fits. See
`decode` for exact arithmetic in $O(R+\log B+\log R)$ operations
(the all-interval code uses integer square root). This avoids enumeration
of all runs. Time counts arithmetic operations, not big-integer bit cost.

**Late page queries (written corollary).** Suppose each of $T$ pages
has this form, all combinations of their runs and all admissible residuals
are permitted, and one common message must answer either edge of any page
chosen *after* encoding. Even with every noisy page accessible at once,
the exact side alphabet is $\prod_{t=1}^T K_{*,t}$. The product of
the worst cliques admits the same observation for every page tuple.
Two distinct tuples differ on at least one allowed question, so they
cannot share a message. The product of the page codes matches the bound.
For identical dimensions the cost is $\lceil T\log_2 K_*\rceil$
bits, with rounding once. No independence assumption about a sampling
law is needed, but the Cartesian worst-case support is essential.
This corollary concerns final labels; it does not assert that a one-pass
multi-page machine always absorbs intermediate state overhead.

## 4. Encoding as a timed streaming machine

One extra question is whether the encoder must hold both exact edges at
some earlier instant. Suppose a noiseless binary membership bit arrives
per sample, the one-run promise holds, and the tick index and horizon are
public. The output label is the final state. Charge all state passed from
one tick to the next, including phase flags, but not the public clock,
arithmetic workspace during a transition, the separately available
noisy profile or downstream decoder workspace.

At $q=0$, overwrite the state with the current exclusive end residue
on each 1, retaining it on zeros. At $q=B$, keep the rank of the
run if it ended just now, frozen on trailing zeros. Before any 1,
the last rank (only attained at the final tick) is free as a sentinel.
On a 1 following a started run, the previous provisional end is the public
tick, so recover $s$ by subtracting its triangular base.

For $0<q<B$, keep the $H$ completed labels plus these disjoint
transient states:

* one waiting state;
* $B$ possible start offsets while active in one row (the row is
  known from time);
* $q$ possible first counts while active and low in two rows;
* $4(q+1)$ possible codes while active and high in multiple rows:
  one bit for which palette, one for the first row parity and the
  first count modulo $q+1$. Each is invariant under extending the run.

Together with the clock, the first two active forms recover the exact start.
When the third becomes applicable those partial tags never change.
The end tick supplies last parity and count upon seeing the first 0
after a 1 or reaching the horizon while active. Thus `step` implements
the very same final encoding using at most $H+B+5q+5$ states.
This is a transition invariant argument, **not** a claim that every
dimension's rounded width absorbs the overhead. At $B=128,R=64$
the integer check over all 127 intermediate q values shows it always
fits $2^{\lceil\log_2 H\rceil}$, minimum spare capacity 529 states
at $q=15$. The offline lower bound applies to the final state of any
such machine: its optimal *binary* width is therefore attained online at
these dimensions. This does not charge transitions, decoder storage,
precision of a physical measurement, or energy.

| q | labels at 128 × 64 | fixed bits |
|---:|---:|---:|
| 0 | 128 | 7 |
| 1 | 8,255 | 14 |
| 9 | 76,527 | 17 |
| 15 | 130,335 | 17 |
| 64 | 653,312 | 20 |
| 127 | 1,544,447 | 21 |
| 128 | 33,558,528 | 26 |

## 5. Reproduction and limits

From this directory, using standard-library Python 3.11+ and the official
Linux x86-64 Lean 4.36.0 distribution (no Mathlib). The verifier requires
the binary checksums from that release, not a launcher shim. No package
installation, network access, training, or GPU is needed during replay.

~~~sh
sha256sum -c SHA256SUMS
python3 -B audit.py > /tmp/joint-edge-audit.log && diff -u audit.txt /tmp/joint-edge-audit.log
export PATH="/path/to/lean-4.36.0-linux/bin:$PATH"
python3 -B verify.py > /tmp/joint-edge-kernel.log && diff -u kernel.txt /tmp/joint-edge-kernel.log
~~~

* `Joint.lean`: 58 named declarations checked with trust 0, axiom
  reports and ordinary and fresh kernel replay. The central
  `Joint.sharp_alphabet` proves the exact iff for deterministic
  zero-error coloring and any alphabet limit, including the clique
  lower bound and the constructive upper bound. `row_semantics`,
  `endpoints_valid`, `endpoints_inj` and `endpoints_surj` connect
  run descriptors to intervals and counts. `common_observation`
  handles doubled integer half-tick witnesses; `zero_profile`
  classifies noiseless collisions. `hit_diameter` and
  `double_hit_diameter` prove directional bounds on close pairs
  sharing one/two occupied rows; swap arguments for the other direction.
  Only standard axioms from propext, Classical.choice, Quot.sound
  appear (see `kernel.txt`).
* The real-box reduction, full inverse formulas, tightness examples,
  conversion to bits, late page corollary, streaming proof and Python code are
  **written and/or CPU-checked, not formalized**. Decoding is not a
  claim about the earlier fitted-stop algorithm.
* `audit.py`: 21,232 exact arbitrary-box counts and extrema checked
  against enumeration. Every unordered pair and every q tested for
  (B,R)=(1,14),(2,14),(3,14),(4,15),(5,14); all runs streamed and
  decoded against exact and one-sided boxes there. All 129 clipped q
  values exercised at 128 × 64 with 1,677 deterministic interval checks
  and off-grid rational noise; these scale tests are not exhaustive
  over all intervals. No RF evidence or blind-set reuse.
