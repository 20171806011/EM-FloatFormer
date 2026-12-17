# B. One input per write, and the cost of remembering which way is forward

Use the [frozen Round 3 protocol](https://github.com/20171806011/EM-FloatFormer/tree/5a923029b30d83d3a51fd50a5d2e465681949631) throughout §§1–4. We take no sensor receipt during loading. Bit costs are $\lceil\log_2 W\rceil$, with **one** rounding for the joint alphabet, not separately rounded fields. All bounds below are for deterministic support accuracy; neither energy nor real-arithmetic circuit size is inferred.

**Main distinctions.** The four public-clock upper bounds use single-input updates. A stationary no-read register needs no extra asymptotic width. By contrast, on an infinite family of the *same continuous rotation*, a stationary postselection machine needs at least $\tfrac12\log_2 T-O(1)$ more bits than a public-clock one. The general simulation costs at most $\lceil\log_2 T\rceil$ extra bits. This does not identify the sharp stationary coefficient. §5 is a different, finite diagnostic and its two-band extension. Neither is the [independent held-out experiment](https://github.com/20171806011/EM-FloatFormer/tree/e0687b21645f0bbd65628535890ced304fe34fe7).

## 1. Actual public-clock loaders

For all $T\ge2$ let $h=\varepsilon/T>0$, $e=Th/2$, and set
$$
 P(d)=\lfloor 2d/h\rfloor+1,\qquad S=P(\sigma+e),\quad L=P(1+e),\quad C=P(2+2e).
$$
The integer accumulators $k_j$ in the proof start at zero. At tick $t$ the public table supplies $v_t=R^{T-t}e_1/T$. Form only the current increments
$$
 b_j=\lfloor (v_t)_j u_t/h+1/2\rfloor,\qquad k_j\gets k_j+b_j.
$$
Even for a negative tie this rule rounds toward $+\infty$. At each cut the approximation error is at most $th/2$ in each final-frame coordinate. Every admissible final coordinate is in $[-1,1]$.

The machine actually stores the following residues, initially zero. Add the indicated increments, reducing to canonical nonnegative remainders at **each** tick:

| Protocol | Registers, in order | Per-tick additions | Peak upper bound |
|---|---|---|---:|
| no read | $k_1\bmod L,\ k_2\bmod L$ | $b_1,b_2$ | $L^2$ |
| complementary | $(k_1+k_2)\bmod C,\ k_1\bmod S$ | $b_1+b_2,b_1$ | $CS$ |
| preselected, even the weaker sensor fixed before loading | $k_1\bmod S,\ k_2\bmod L$ | $b_1,b_2$ | $SL$ |
| postselected | $k_1\bmod S,\ k_2\bmod S$ | $b_1,b_2$ | $S^2$ |

Thus for $0<\varepsilon\le\sigma\le1/8$ the four caps are at most $16(T/\varepsilon)^2$, $24 T^2\sigma/\varepsilon^2$, $16 T^2\sigma/\varepsilon^2$, $16(T\sigma/\varepsilon)^2$ respectively. These are sufficient widths, not exact optima; take the minimum with the no-read bound when useful. For $\sigma\le\varepsilon$, postselection simply returns the queried reading, using **one** state (zero bits) under either clock. Our short-modulus construction is not asserted to be sharp uniformly just above this endpoint.

**Lifting a residue.** Given $z=k\bmod P$ and a reference $r$ with $|hk-r|\le d$, recover
$$
 \mathcal U_P(z,r)=z+P\left\lfloor\frac{r-hz}{hP}+\tfrac12\right\rfloor.
$$
Since $hP>2d$ the true multiple is strictly nearest, including at the noise endpoints. Replacing the strict condition by equality can fail: $h=1$, $P=10$, $r=5$ is consistent with both 0 and 10 at radius 5. Full coordinates and the full sum lift against zero. For postselection use the direct receipt; for preselection always choose sensor 1, and answer query 2 from the full coordinate. This latter algorithm is also a fixed-probe comparator; it does **not** restrict a general preselector for a lower bound.

For complementary reads first lift $n=k_1+k_2$. On query 2 recover $k_1$ against $r_1$ and return $h(n-k_1)$. On query 1 recover $k_1$ against $hn-r_2$: its discrepancy is exactly $|hk_2-r_2|$, at most $e+\sigma$. This is equivalent to forming $(n-k_1)\bmod S$ and lifting the measured coordinate. There is no second receipt or stored choice of sensor.

**Layer caps and compute.** For each register compute the min and max of its single-tick integer additions (for the sum, summing separate extrema is safe). Let $D_{jt}$ be the sum through $t$ of those integer spans. A sufficient width vector is $\prod_j\min(P_j,1+D_{jt})$; translate the known interval or use residues directly, reindexing at each public cut. Alternatively the exact reachable sets of these particular machines follow by taking the finitely many simultaneous increment pairs cut out by rounding breakpoints, including tie points, and closing under addition. This is not a claim that the vector is necessary. Neither method buffers even the first real of a two-tick block. Public coefficient storage is $O(T)$ pairs; a coefficient of the rational rotation may itself need $O(T+\log T)$ bits. Per tick only a constant number of ideal arithmetic, floor and modular operations plus constant transient scalar registers is needed. The model does not bill their bit complexity.

The basic closest-coset idea is not novel: compare [Mayekar, Suresh and Tyagi, §3.1](https://proceedings.mlr.press/v130/mayekar21a.html). There the scalar modulo quantizer is used for distributed estimation with side information. Here the quantizer has to operate on single increments **before** the query; the complementary sum, joint state charge, stationary delay and worst-support quantifiers are separate requirements.

## 2. Stationary upper bounds

An autonomous device counts all physically distinct reachable labels, including its initial label. It is not allowed to read $t$.

* **No phase needed for full storage.** Store the pair of nearest $h$-grid integers to $R\widehat z+e_1u/T$, where $\widehat z$ is the previous reconstructed vector, initially 0. The Euclidean error against $X_t/T$ increases by at most $h/\sqrt2$ per tick by orthogonality. Hence all components have magnitude at most $1+\varepsilon$, and using modulus $J=P(1+\varepsilon)$ with a zero lift before each update gives at most $J^2$ states for *any* protocol. In particular no-read matches the public order.
* **General public simulation.** Charge the pair (phase modulo $T$, old label), initially $(0,m_0)$. Phase $t-1$ calls public update $t$. The terminal flag distinguishes the wrap from initialization and the decoder needs no extra phase. A union of at most $TW$ labels suffices; for variable widths one can charge $\max(W_0^{\rm layer},W_T^{\rm layer})+\sum_{t=1}^{T-1} W_t^{\rm layer}$.
* **Reduced phase.** Fix $1\le q<T$ with
  $$
    \lfloor(T-1)/q\rfloor\,\|R^q-I\|_2\le\varepsilon/2 .
  $$
  Charge phase modulo $q$ and repeat only the first $q$ coefficient pairs. At $t=j+kq$, $1\le j\le q$, the surrogate coefficient differs by at most $k\|R^q-I\|_2/T$ by telescoping. The final target shift is thus at most $\varepsilon/2$; the surrogate still has norm at most 1. Use §1 with the same $L,C$ but **enlarge** $S$ to $P(\sigma+\varepsilon)$. The total error is at most $\varepsilon$ and the phase multiplies the corresponding cap by $q$, not $T$. Testing the squared condition uses exact rationals here, since $\|R^q-I\|_2^2=2-2(R^q)_{11}$.

For $T=122,\ q=61,\ \varepsilon=1/30,\ \sigma=1/15$, the postselected caps are 32,774,629 (reduced phase), 45,545,162 (exact public schedule with charged phase), 57,229,225 (full grid). These are comparisons of *constructions*. There are infinitely many improving examples. Write $\theta=\arg(3+4i)$; $\theta/\pi$ is irrational by §3. Infinitely many $q$ satisfy $\|R^q-I\|_2\le 2\pi/q$ by pigeonholing the first $n+1$ multiples of $\theta/(2\pi)$ into $n$ bins and taking unbounded denominators. Take $T=2\lfloor q^{4/3}/64\rfloor$, $\varepsilon=q^{-2/3}$, $\sigma=2\varepsilon$. Then the drift is at most $(\pi/16)\varepsilon$, $q=\Theta(T^{3/4})$, and the exact phase and full-grid caps are both a factor of order $T$ above the public postselected construction. This sequence is **not** the lower-bound sequence below.

## 3. A continuous separation: reusing a label can force two simultaneous frames

Assume $T\ge64$, $0<\sigma\le1/8$, $0<\varepsilon\le\min(\sigma/2,1/1024)$. Let
$$
 H_0=(T/(32768\varepsilon))^2,\qquad H=\sigma^2H_0,\qquad
 I=\{t\text{ even}:T/4\le t\le3T/8\}.
$$
Build a graph on $I$, joining $i,j$ if
$$
 2\varepsilon/\sigma < |\sin((i-j)\theta)|\le\sigma/2.
$$
With $\alpha$ its independence number, the union width $W$ of **any stationary postselected machine on the full real stream** obeys
$$
 \boxed{W\ \ge\ H\min\{1/\sigma,\ T/(40\alpha)\}.}
$$
The graph itself needs only the rational powers of $R$ and the given thresholds.

### Three ingredients

1. **A broad-cut lemma.** Consider any final-frame substream of length at least $2\lfloor T/4\rfloor$, directions still normalized by $T$ and rotated by an arbitrary common angle. Pair adjacent inputs. In each pair the two unit columns have absolute determinant $4/5$, and each inverse row has Euclidean norm $5/4$. Hence a centered axis square of side $p=1/(2T)$ fits: its preimage differs from $(1/2,1/2)$ in each coordinate by at most $5\sqrt2/16<1/2$. Translate away the known corner of each square and use the inverse to choose one fixed word per increment. Only endpoints are charged in this lower bound.

   For a no-read machine with cell diameter at most $2\varepsilon$ per axis at those endpoints, at least $T/40$ cuts in $I$ need $H_0$ or more labels. Here are details of the [Round 2 joint slack argument](https://github.com/20171806011/EM-FloatFormer/blob/bed8f552ebfb10ca8655f390244bd838de5ec3f5/research/causal-weighted-stream/README.md#7-joint-labels-in-fixed-dimension), stated with conservative constants to avoid any dependence on later work. After $j$ pairs let $B=jp$, enclose each of the $k$ reachable cells by its axis box, and at $sB$, for uniform $s\in[0,1/2]^2$, maximize the sum of the two right slacks over boxes containing that point. Finite boxes make this potential measurable even for arbitrary encoders. The entire box translates into a successor box under a common word, so the increment $sp$ cannot decrease the potential. With $a=\min(p/2,B/(4\sqrt{k}))$, outside a union of lower-corner squares of relative area at most $k(2a/B)^2\le1/4$, a maximizing box has a left slack at least $a$. Add $a$ to that component of $sp$. This keeps the new reference point covered and gains at least $a$. At every cut $t=2j$ in $I$ with $k<H_0$, $B\ge1/16$ and $a\ge256\varepsilon/T$. Each such thin cut gains at least $192\varepsilon/T$ in expectation. The total is at most $4\varepsilon$. Thus at most $T/48$ are thin, while $|I|\ge\lfloor T/16\rfloor\ge T/20$; all selected cuts have a subsequent pair. Only the width **after** each pair is used.

2. **Refine cells without splitting common updates.** At any prefix ending at a physical label, pad the remaining input with zeros. Two prefix sums whose final-frame coordinate gaps are both at most $2\sigma$ have common possible receipts on either probe. They therefore differ by at most $2\varepsilon$ on both coordinates. The relation “both gaps $\le2\sigma$” within a label is transitive since $4\varepsilon\le2\sigma$. Its classes have diameter at most $2\varepsilon$ and translate together into a single successor class for the same next input. In any one coordinate the possible range has length at most 1. Partitioning into $K=\lceil1/(2\sigma)\rceil\le1/\sigma$ strips per axis gives at most $K^2$ classes at a label. The refined machine can answer both coordinates without reading, using coordinate midranges; arbitrary analysis sets need not be stored. Ingredient 1 implies at least $T/40$ cuts have at least $H$ physical labels.

3. **An overlap along an edge costs an extra factor.** Suppose one physical label $m$ occurs at cuts $i,j$ joined by an edge. Fix one legal prefix at each cut reaching $m$. Append the **same** arbitrary word of length $L'=2\lfloor T/4\rfloor$ to both prefixes. At every common-word cut $0\le l\le L'$ the physical labels agree because the update is stationary, and $i+l,j+l\le T$. For each of these tests complete each history separately with zeros to length $T$. The padded final labels and sensors in the two frames need not agree.

   For a fixed common-word label at $l$, all its words have final-frame contributions $z$ in frame $i$, and $R^{i-j}z$ in frame $j$, up to separate fixed prefix translations. If in either frame either query uses the opposite probe (a skipped read can be replaced by an ignored probe), cut into $K$ strips in that probe. The queried gap in one strip is at most $2\varepsilon$, so both gaps are within $2\sigma$, hence both within $2\varepsilon$ **in that frame**. In frame $i$ the Euclidean bound $2\sqrt2\varepsilon\le2\sigma$ then places the pair in one class there as well.

   Otherwise both queries are direct in both frames. Cut frame $i$ into $K$ first-coordinate strips. Write $(x,y)$ for a within-strip difference and $c,s$ for the cosine and sine of the relative angle. We have $|x|\le2\varepsilon$. If $|y|>2\sigma$, then
   $$
     2\varepsilon<2\sigma|s|-2\varepsilon
       \le |cx-sy|\le2\varepsilon+2|s|\le2\sigma .
   $$
   This contradicts the direct first-coordinate test in frame $j$. Thus each strip again lies in a single frame-$i$ class. Use the **classes**, not strip numbers, for updates.

   There are now at most $KW$ refined labels per cut for the whole common word. Apply ingredient 1 to its frame-$i$ directions, with the fixed prefix subtracted. It gives $KW\ge H_0$, hence $W\ge H/\sigma$. If no edge admits reuse, a physical state occurs at at most $\alpha$ of the broad cuts, so $W\alpha\ge TH/40$. This proves the box.

### Why the fixed rotation supplies useful edges

Let $b_d=\operatorname{Im}(3+4i)^d$. The recurrence $b_d=6b_{d-1}-25b_{d-2}$ gives $b_d\equiv4\bmod5$ for every $d\ge1$, proving irrationality of $\beta=\theta/\pi$. Let $q$ range through unbounded strict record minima of $\|q\beta\|_{\mathbb R/\mathbb Z}$ (by pigeonholing). Take $T=2q$. For $1\le d<q$, with $p_d,p_q$ nearest integers, the determinant $q p_d-d p_q$ is nonzero: otherwise the shorter index has strictly smaller error. Consequently
$$
  1\le|q p_d-d p_q|<2q\|d\beta\|_{\mathbb R/\mathbb Z},\qquad
  |\sin(d\theta)|\ge 2\|d\beta\|_{\mathbb R/\mathbb Z}>1/q.
$$
If $\varepsilon\le \sigma/T$, all distinct cuts in the same arc of length at most $\sigma/2$ modulo $\pi$ are adjacent. Hence $\alpha\le\lceil2\pi/\sigma\rceil$. For **all** sufficiently large $T$ the same conclusion follows at $\varepsilon\le\sigma 5^{-T}/4$ from $b_d\ne0$. On those domains,
$$
 W_{\rm post}^{\rm stat}\ \gtrsim\ (T\sigma/\varepsilon)^2
      \min\{1/\sigma,\sigma T\}.
$$
In particular $\sigma=T^{-1/2}$, $\varepsilon=\sigma/T$ along the record subsequence gives the claimed extra half-logarithm versus §1. The lower factor $\sqrt T$ and the general upper factor $T$ do not match on this sequence. This does not settle autonomous preselection, complementary reads or the near-threshold strip.

## 4. Joint realizability and the write graph

The [scalar marker construction](https://github.com/20171806011/EM-FloatFormer/blob/57610a26d04eceb02ede23976440285c6e2d71e1/research/causal-labelled-lifting/README.md) cannot simply use coordinate infima. The two reachable points $(1,0),(0,1)$ have marker $(0,0)$. The terminal map $\max(x,y)$ is identically 1 on those points, but maps their marker to 0. Even their convex hull includes a value $1/2$. No singleton has this defect.

An exact substitute uses sets $S_{t,m}$ of possible physical states, allowing overlaps and empty entries. The initial set contains the initial physical state. Each terminal set must pass the common-label receipt test for the chosen menu. For every visible key and current input there must be **one** legal successor label containing all propagated points in its next-layer set. The public key is $(t,m)$, while the stationary key is just $m$: the same successor must work at all dates with that key. Legal writes can constrain each such edge. In the stationary case the sets are still indexed by date; that is a proof device, not a readable clock.

Necessity takes actual reachable sets. Sufficiency chooses one witness per visible row, then inducts: each realized state stays inside its certified set. A terminal test survives restricting a set to a subset. For a finite alphabet this gives an exact algorithm by enumerating subsets of finite reachable cuts and intersecting permitted successor labels per row, retaining witnesses. For $N_t$ reachable physical points and $W$ labels this straightforward search has at most $2^{W\sum N_t}$ assignments before pruning; the $N_t$ can themselves be exponential. Continuous-input compactness and certified grid transfer are treated separately in C. This is a closed-cover principle (compare [Paull and Unger](https://doi.org/10.1109/TEC.1959.5222697)), not a scalar complexity formula.

**One physical toggle per input.** The graph is the binary cube on $b$ installed bits with loops and Hamming-distance-one edges, start all zero. Freeze the first $T-1$ inputs at zero. The last input maps the interval $[0,\min(1/T,2\sigma)]$ into the first coordinate with the second zero. Every probe has a common possible receipt for that whole interval. Thus
$$
 b+1\ge\left\lceil\frac{\min(1/T,2\sigma)}{2\varepsilon}\right\rceil .
$$
For no-read or complementary, replace the numerator by $1/T$ since query 1 cannot use sensor 1. This counts labels accessible from *one* old word, not global code bits.

Here is a simple matching-order-in-$1/\varepsilon$ construction for fixed $T,\sigma>0$. Quantize each input into $n=\lceil1/(2\varepsilon)\rceil$ equal bins and use midpoints (assign the upper endpoint to the last bin). The final error is at most $1/(2n)$. Publicly give each tick a fresh $(n-1)$-bit block; use zero or a single one. Peak reachable labels $n^T$, installed bits $T(n-1)$, at most one toggle. Autonomously allocate $n$ bits per block, write a single one to the first empty block every time. Prefix length is visible in the actual word. The union contains exactly $\sum_{j=0}^T n^j$ states, with $Tn$ installed bits and one toggle. Neither construction claims optimal reachable width, nor does it need a hidden final flush.

## 5. Exact small witness, separate from the full-interval theorem

Change only the alphabet to $\{0,1\}$, with $T=3,\ \sigma=1/8,\ \varepsilon=1/16$ and postselection. For lexicographic bits $a,b,c$, the coordinates, scaled by 75 and translated by $(7,0)$, are
$$
 (7+25c+15b-7a,\quad20b+24a).
$$
For a proposed label, each query must have a probe on which a gap at most 18 implies queried gap at most 9. These integer tests are exactly the two closed thresholds $75/4,75/8$ after scaling. Every pair passes, yet 24 of the 56 triples fail. Of 128 two-colorings up to permutation exactly one passes: $b\oplus c$. Color zero uses each direct sensor, color one uses sensor 2 for both queries. A public loader ignores $a$, writes $b$, then XORs $c$.

No autonomous two-state loader works. For fixed $a$ the outcomes just after the second bit must reach both states, since changing $b$ changes the color at fixed $c$. Thus the last zero transition is injective and the zero and one transitions differ at both states. In particular the first bit cannot be forgotten by two subsequent zero transitions, contradicting the unique coloring. All 16 stationary tables with initial state 0 are also tested directly. Three states suffice: $m\gets(2m+u)\bmod3$ from 0. Both queries can use sensor 2 in each class. Realize states as 00, 01, 11 on a path with loops; every transition costs at most one flip. Thus public versus stationary is exactly **2 vs 3** reachable labels, **1 vs 2** installed bits, worst writes **1 vs 1**. For $T=2$ binary inputs, $\sigma\le1/8$, $\varepsilon\le\sigma/2$, both clocks agree: if one label fails, retaining the last input suffices because changing the first bit at fixed last bit changes each coordinate by more than $2\sigma$. This is a shortest-horizon binary example, not a claim over all alphabets.

The same 2 vs 3 separation holds for $[0,1/1200]\cup[1199/1200,1]$. Snap to the binary endpoints online. Each true coordinate differs from the atom by at most $1/1200$. If two receipts overlap, their atom gaps on that probe are at most $1/4+2/1200<19/75$. In the selected classes queried atom gaps are then at most $9/75$, so true gaps are at most $9/75+2/1200<1/8$. Answer by the midrange over compatible values. The included binary words prove necessity.

## 6. Replay and proof boundary

Use Python 3.12 (standard library), Lean 4.36.0 at 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and the Round 3 Mathlib environment. With the Lean binaries on PATH and an absolute Mathlib LEAN_PATH, run **bash replay.sh**. It checks SHA-256, recomputes check.json, compares the complete axiom log LEAN.txt, and runs leanchecker for each compiled module.

* [JointStream.lean](JointStream.lean): rounded increment error for arbitrary lists, joint residue fold, product alphabet, strict lift, full-register and direct/complementary decoder correctness, period arithmetic, rotation norm, scalar transitivity and the two-frame strip implication. The input list consists of the two final-frame increments, **not** the physical states; the public linear map from the scalar input and the global target bounds are the written bridge. The field assumptions permit real inputs.
* [JointCover.lean](JointCover.lean): extraction and realization of set certificates with arbitrary visible keys and downward terminal tests, and common-word equality. [ThreeTicks.lean](ThreeTicks.lean): scaled atoms, every pair, a failing triple, XOR validity, unique mask, failure of two-state tables, three-state success, all by checked kernel reductions. The reduction from physical coordinates to the integer test, interpretation as bit costs and band extension are written.
* [verify.py](verify.py) and [check.json](check.json): exact rational checks on 1,756 grid words plus 26 long words, endpoint probes, phase caps, 7,236 strict lifts, 4,480 strip tests, every triple, coloring and two-state table. Finite observed widths do not certify continuous upper bounds on their own.
* The many-cut potential, full stationary overlap theorem and number-theoretic subsequences, recursive physical-grid and phase estimates, and general toggle bounds are written mathematics, **not** end-to-end Lean proofs. No hardware or priority claim is made.
