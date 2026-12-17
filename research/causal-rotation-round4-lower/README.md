# A · Reusing dates amplifies spatial uncertainty

**Independent baseline theorem.** For the [frozen real-input experiment](https://github.com/20171806011/EM-FloatFormer/blob/54e2b53b37527dc525ca8c99aa3e7f2dfc479555/research/causal-rotation-round4/MODEL.md), for every sufficiently large **strict record** denominator $q$ with $T=2q$, $\sigma=T^{-1/2}$, $\varepsilon=T^{-3/2}$, every deterministic autonomous one-read postselector obeys

$$
 W_{\rm aut}\ge \frac{T^5}{2^{47}(5\lceil\log_2\lceil\sqrt T\rceil\rceil+12)^4}.
$$

This argument alone sharpens the previous exponent without claiming a constant-factor match. Together with the [public and autonomous constructions](https://github.com/20171806011/EM-FloatFormer/blob/cff4c0583fac74c269394577f7cfbc94df961a36/research/causal-rotation-round3-update/README.md), it yields $cT/(\log T)^4\le W_{\rm aut}/W_{\rm pub}\le CT$, hence
$\log_2 T-4\log_2\log T-O(1)\le\Delta B\le\log_2 T+O(1)$, with separate ceiling costs absorbed only in constants. In particular no fixed power below one can describe the clock ratio. The additional arguments needed to remove the logarithms, if used, are **not** premises here.

**Mechanism.** One overlap across dates does not prohibit reuse. Too few physical states force labels reached at many different lengths. Insert a path of adjustable length before a two-way ambiguity: each ordered pair of old spatial possibilities cancels it at *at most one* length. One common delay therefore preserves most new possibilities. Repetition outruns the capacity of a single label. All choices in this proof are adversarial words in a lower bound, not a controller computing the time.

## 1. Rechecking the previous edge test

Here we reconstruct [Round 3 B §3](https://github.com/20171806011/EM-FloatFormer/blob/cff4c0583fac74c269394577f7cfbc94df961a36/research/causal-rotation-round3-update/README.md) before strengthening it. In this paragraph alone assume the old domain $T\ge64,\ 0<\sigma\le1/8,\ 0<\varepsilon\le\min(\sigma/2,1/1024)$. Put $I=\{t\in 2\mathbb Z:T/4\le t\le3T/8\}$, $H_0=(T/(32768\varepsilon))^2,\ H=\sigma^2H_0$. Join distinct dates when $2\varepsilon/\sigma<|\sin((i-j)\theta)|\le\sigma/2$ and let $\alpha$ be the independence number.

* Two consecutive inputs in the terminal frame have unit directions with determinant magnitude $4/5$ before scaling by $1/T$. The inverse rows have norm $5/4$; a centered square of side $p=1/(2T)$ fits because $5\sqrt2/16<1/2$. Translate each known lower corner to zero. Use one fixed legal pair for every chosen increment.
* Consider a no-read refinement of length $2\lfloor T/4\rfloor$ or more with coordinate diameters $\le2\varepsilon$ at endpoints. At pair $j$, $B=jp$, enclose each reachable set by its coordinate box. Every point $sB$, for $s$ uniform on $[0,1/2]^2$, is covered. Maximize the sum of the two upper slacks over covering boxes. The maximum is measurable (finitely many boxes); a common pair translates an entire box inside its successor box. The base increment $sp$ never loses slack. For $k$ boxes the union of their lower-corner squares of side $a=\min(p/2,B/(4\sqrt k))$ covers at most $k(2a/B)^2\le1/4$ of reference area. Outside, add $a$ to a component of $sp$ where the maximizing box has at least $a$ lower slack. The next reference remains covered and gains at least $a$. On any cut $2j\in I$ with $k<H_0$, $B\ge1/16$ and $a\ge256\varepsilon/T$. The potential never exceeds $4\varepsilon$, so at most $T/48$ cuts are thin. There are at least $\lfloor T/16\rfloor\ge T/20$ selected cuts, all with a following pair, so at least $T/40$ are broad.
* Within a label complete the stream by zeros. If both coordinate gaps are $\le2\sigma$, the midpoint in the chosen sensor coordinate is a common legal receipt for each query, so both gaps are $\le2\varepsilon$. The relation of being close in both coordinates is transitive since $4\varepsilon\le2\sigma$. Its classes translate into single successor classes under common words, even through nonmeasurable encodings. Width of each coordinate range is at most one. Thus $\lceil1/(2\sigma)\rceil^2\le1/\sigma^2$ strips suffice to bound class count, **not** to update classes by their strip indices. The broad cuts above need at least $H$ physical labels each.
* If a label occurs at both endpoints of an edge, fix one reaching prefix per date. Append arbitrary identical words through length $2\lfloor T/4\rfloor$, completing each tested history separately by zeros. The two terminal labels and probe policies may differ. Within any one common-word end label the point differences in the two frames are rotations of one another. If either frame uses a cross probe, partition by that probe into $K=\lceil1/(2\sigma)\rceil$ strips. Within a strip the other coordinate gap is $\le2\varepsilon$, hence both are $\le2\varepsilon$, and the Euclidean gap is $\le2\sqrt2\varepsilon\le2\sigma$ in either frame. Otherwise use first-coordinate strips in the first frame. A gap $(x,y)$ in a strip has $|x|\le2\varepsilon$. If $|y|>2\sigma$ then, for relative cosine and sine $c,s$, $2\varepsilon<2\sigma|s|-2\varepsilon\le|cx-sy|\le2\varepsilon+2|s|\le2\sigma$, impossible in the second direct frame. So at most $K$ classes per physical label are possible on this common stream. The broad-cut argument gives $KW\ge H_0$, or $W\ge H/\sigma$. The fixed prefix contributes just a separate frame-dependent translation.
* In the other case each label occurs at at most $\alpha$ of the broad cuts, so $W\alpha\ge TH/40$. Thus $W\ge H\min\{1/\sigma,T/(40\alpha)\}$, **not** that the edges are hard conflicts.

A full, genuinely autonomous counterexample to that stronger reading: store the nearest grid point to $R\widehat X+e_1u/T$ on pitch $1/(T^2\lceil\sqrt T\rceil)$, starting at zero. Here $\widehat X$ estimates $X_t/T$. Orthogonality bounds total Euclidean error by $T/(\sqrt2 T^2\lceil\sqrt T\rceil)\le\varepsilon$, so the state set is finite and the legal decoder ignores the sensor. All zero prefixes reach exactly the same zero label. The exact check below includes an edge at $T=2690$, cuts 674 and 840. This machine is not small enough to evade the conditional cost.

## 2. One stationary transition, many horizons

From now on use only the frozen record sequence. For a word $w=(u_1,\ldots,u_l)$, write

$$
 v(w)=T^{-1}\sum_{a=1}^l R^{-a}e_1u_a,\qquad
 v(wz)=v(w)+R^{-l}v(z).
$$

In particular $v$ is a coordinate convention for the analyst only. Starting at a physical label $m$, all words of length $l$ arriving at $n$ form a family $\mathcal W(m,n,l)$. If $m$ is reachable at date $t$ and $t+l\le T$, fix a prefix reaching it and append zeros after the word to make total length $T$. The target is then $b_t+R^{T-t}v(w)$ for a prefix-dependent constant $b_t$. Every word in the family has the same padded terminal label **at that date**. This requires stationarity of the transition, not equality of final labels across dates. Within one family the Euclidean diameter is at most $l/T$.

Whenever $\|v(w)-v(w')\|_2\le 2\sigma$, the two frame-coordinate gaps are at most $2\varepsilon$ by the receipt argument of §1. Their Euclidean gap is therefore at most $2\sqrt2\varepsilon$. This gives an equivalence relation for $T\ge 3$ since $4\sqrt2\varepsilon\le2\sigma$. Call the resulting classes **packets** and their number $k(m,n,l)$, zero for an empty family. Distinct packets have all cross-distances strictly greater than $2\sigma$. A common continuation is an isometric translation of a fixed-length family, carries each packet into one successor packet and preserves distinctness. Thus a no-read refinement with states indexed by actual endpoint and packet is valid. Any choice of representatives suffices; neither a convex hull nor a closure of a sensor-feasible set is used. All widths and sums below count physical labels only once in their outer alphabet, the reachable union at dates $0,\ldots,T$.

**Strong record separation.** Let $\beta=\theta/\pi$. The imaginary numerators $b_d=\operatorname{Im}(3+4i)^d$ satisfy $b_d=6b_{d-1}-25b_{d-2}$, so $b_d\equiv4\bmod5$ for $d\ge1$. Hence $\beta$ is irrational and the records are unbounded by pigeonholing multiples. For $0<d<q$, let $p_d,p_q$ be nearest integers to $d\beta,q\beta$. If $qp_d=dp_q$, the shorter index has strictly smaller error, impossible. Thus $1\le |qp_d-dp_q|<2q\|d\beta\|$, where $\|\cdot\|$ denotes distance to the nearest integer. This exceeds the separation used in the old theorem in the following precise sense: for $T\ge4$,

$$
 |\sin(d\theta)|=\sin(\pi\|d\beta\|)>2\sqrt2/T.
$$

Indeed $\|d\beta\|>1/T$, sine increases strictly through $1/2$ in this parametrization, and $\sin(\pi x)\ge 2\sqrt2\,x$ on $[0,1/4]$ by concavity. Consequently
$\|(R^i-R^j)b\|_2>(2\sqrt2/T)\|b\|_2$
for nonzero $b$ and $0<|i-j|<q$: the chord is at least the absolute sine. This strengthened constant makes the cancellation test strict.

## 3. Multi-frame capacity

Suppose $m$ is reachable at $r\ge1$ dates of span less than $q$, and all permit a given length $l$. For an integer $h\ge1$ suppose $l/T\le1/h$. Set $S=\lceil\sqrt T\rceil$, $U=\lceil S/h\rceil$. For every $n$,

$$
             k(m,n,l)\min(r,U)\le 5U^2. \tag{1}
$$

One frame suffices for $r=1$: use at most $U$ strips of width $2\sigma$ per coordinate, since $1/h\le U\sigma$. For $r\ge2$ choose two closest dates by orientation modulo $\pi$; their relative sine satisfies $2/T<|s|\le\pi/r$. For each, fix its own completing zeros and policies. A cross probe in either frame bounds packets by $U$ as before. Otherwise in one first-frame x-strip take two distinct representatives. Then $|x|\le2\varepsilon$ and $|y|>2\sigma$. Since $|cx-sy|>2\varepsilon$, correctness forces $|cx-sy|>2\sigma$, so

$$
 |s|\,|y|>2\sigma-2\varepsilon\ge\sigma.
$$

The vertical gaps exceed $r\sigma/\pi$. A strip of vertical extent at most $1/h$ thus has at most $1+\pi U/r$ representatives. Multiplying by $U$ proves (1). In particular when $r\ge S$, **all** legal lengths simultaneously have cap $5S$ by $h=1$. This is a bound per length, not a bound on the number of possible lengths.

## 4. Block mass from any accessible label

For every positive integer $n$ with $n\ge128 T\varepsilon$ and $n^2\ge1024 T\varepsilon$, if a chosen start label $m$ admits at least $4n$ more inputs at one reachable date, then

$$
 \sum_{z}\sum_{j=0}^{2n-1} k(m,z,2j)\ge n^5T/2^{22}. \tag{2}
$$

We give the finite-potential proof to avoid needing regularity of the transition. Fix the starting date; use its terminal coordinates and §2's refinement. At each pair use the square of side $p=9/(16T)$, possible because $45\sqrt2/128<1/2$. Specifically the $5/4$ inverse-row norm times the corner norm $9\sqrt2/32$ is $45\sqrt2/128$. Subtract known corners, or use the identical centered-offset formula in `RotatingLower.part`. Retain only legal input pairs chosen by the square inverse. This restriction can only reduce the number of active refined labels. For each refined label the terminal coordinate diameters at any pair boundary do not exceed $2\varepsilon$. Only the proof looks at boundaries; the original loader processes one real at a time.

Put $K=\lfloor n^2/(512T\varepsilon)\rfloor\ge n^2/(1024T\varepsilon)$, $a=32\varepsilon/n$. At each cut after $j$ pairs use the $K^2$ reference points $jp s$, $s=(i,i')/(2K)$, $0\le i,i'<K$. Start with all references tracked by the zero state. A reference in a box of a reachable packet has score equal to the sum of its upper slacks. Under the common increment $ps$ it remains tracked with at least the previous score. When $n\le j<2n$, distinct references have a coordinate gap at least $a$, since $Ka\le n/(16T)\le jp/2$. If two or more references are tracked by the same box, all except possibly one have some other reference there lower by at least $a$ in one coordinate. For each such reference add $a$ to that coordinate of its own increment $ps$; $a\le p/2$ guarantees legality. Its new reference is still tracked (it had the necessary lower slack) and the score increases by at least $a$. Different test references can follow different legal words. Each chosen word transports all the prior points in its box's defining packet into the same successor packet. No hull is used to justify a sensor test.

A cut with at most $K^2/2$ active refined labels therefore contributes at least $a/2$ to the average. Total score per reference never exceeds $4\varepsilon$, so there are at most $n/4$ such cuts among $n,\ldots,2n-1$. The sum of the active counts over all tested cuts is at least $nK^2/4$. This implies (2) by $T^3\varepsilon^2=1$. The finite proof uses the slack idea also present in [Wang, deterministic approximate counting](https://arxiv.org/abs/2406.12149); the squared-grid specialization uses the [pinned Round 3 proof](https://github.com/20171806011/EM-FloatFormer/blob/0c148987a9ffb74ea512e7fec54cbab9a22393d1/research/causal-rotation-round3-lower/RotatingLower.lean). Neither the reuse of a stationary transition across dates nor the spacer argument below is a conclusion taken from the counting paper.

## 5. A spacer prevents simultaneous cancellations

Suppose $m_*$ was reached at $S$ dates as in §3. Take a fixed-length family of $p\le5S$ representatives from $m_*$ to $x$ of length $l$. Suppose $x$ can go to $y$ at each of $d\ge2p$ distinct lengths in a set $D$ of span less than $q$. Choose one such spacer $z_a$ for each length $a$. Suppose $y$ can go to $z$ on two equal-length words $b,c$ from distinct packets. All composed lengths must be legal from all the dates; choose paths under the block budget below.

For each $a$ use both branches after the same spacer for **every** old representative. Each branch has $p$ distinct packets at the common endpoint $z$. A cross collision between old representatives $i,j$ requires

$$
  \|v_i-v_j+R^{-l-a}(v(b)-v(c))\|_2\le2\sqrt2\varepsilon .
$$

This cannot occur for the same ordered pair at two different lengths: the two rotated displacements differ by strictly more than $4\sqrt2\varepsilon$ by §2 and $\|v(b)-v(c)\|_2>2\sigma$. Thus all lengths together account for at most $p^2$ cross collisions, so some **one** spacer length causes at most $p/2$. Its family has at least $3p/2$ distinct packets, at a single endpoint and length. This is where using the same update on all common inputs adds a restriction beyond pairwise date costs.

## 6. Combining the blocks

Put $J=\lceil\log_2 S\rceil$, $h=5J+12$, $n=\lfloor T/(4h)\rfloor$, $U=\lceil S/h\rceil$. For all sufficiently large records $h\le S$, $T\ge8h$, and §4's conditions hold. Thus $n\ge T/(8h)$, $S^2\le4T$, $U\le2S/h$ and $hU^2\le128n$. Assume for contradiction $2^{35}W<n^4T$.

**The supply lemma.** At any current state reachable at $r$ dates of span $<q$, all with at least $4n$ inputs remaining, (2) and averaging over the actual width $W$ give one child $z$ whose sum of packet counts over $j=0,\ldots,2n-1$ exceeds $8192n$. At some single length that child has two or more distinct packets. Also the number $d$ of different lengths reaching that child satisfies
$$
 5 U^2 d>8192 n \min(r,U),\qquad d>12 h\min(r,U).
$$
Here (1) applies with this $h$ since $4n\le T/h$. The claim is about the same child for all the lengths, not a different winner at each date.

**Building date multiplicity.** Start at the initial label at date zero. From $r$ dates, $1\le r\le S$, the supply lemma gives a child at more than $2r$ lengths because $hU\ge S$. Fix just one of the prior dates and retain up to $\min(2r,S)$ distinct new dates. This spends at most $4n$ further inputs per round. After at most $J$ rounds we have $m_*$ at $S$ dates, all $\le4nJ\le T J/h<T/4$, hence of span $<q$.

**Amplification.** Start the §5 family at $m_*$ with one empty word. After any fixed continuation from $m_*$, its end label is reachable at all $S$ translated dates by stationarity; their span is unchanged. The supply lemma therefore supplies more than $12S$ spacer lengths to the same next label. All lengths are less than $4n<q$. That label also has the $S$ translated dates (use one spacer), so a second application supplies a common-length two-packet branch. Their chosen words work after **every** spacer because they all start at the same physical label. The old family has at most $5S$ packets by (1) with $h=1$, so §5 applies. Carry out $2(J+3)$ amplifications, each costing at most two blocks. All dates and continuations fit: $J+4(J+3)=h$, $4nh\le T$. But $(3/2)^{2(J+3)}\ge2^{J+3}>5S$, contradicting the same cap. Thus $W\ge n^4T/2^{35}$, proving the displayed bound.

This proof transfers to a planar rotation with a fixed positive lower bound on the absolute adjacent determinant, changing the inscribed square and constants in (2), and the strong record separation for all relevant differences. The recurrence modulo five is only how irrationality is established for the specified matrix. A finite-order rotation does not have the requisite record separation; the phase modulo its fixed order instead gives an autonomous $O(W_{\rm pub})$ implementation. These statements do not treat random controllers, process noise, arbitrary sensing menus, or physical energy.

## 7. Reproduction and proof boundary

Run `bash replay.sh` in this directory with Lean/leanchecker 4.36.0 on `PATH` and absolute paths to built mathlib and dependencies in `LEAN_PATH`. Tested: Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. `RotatingLower.lean` is vendored **unchanged** from [Round 3 A](https://github.com/20171806011/EM-FloatFormer/blob/0c148987a9ffb74ea512e7fec54cbab9a22393d1/research/causal-rotation-round3-lower/RotatingLower.lean), SHA-256 `1bb35dd815a446e2863faaa48b3567ef2ebf770a4b0768ddd1c92271c52a3ef6`. Its 49 pre-existing declarations do not count as new results.

* **Checked in the kernel, local statements:** `ClockMass.lean` derives the squared gap from a closed-interval readout rule, the rotated direct-strip inequality, cancellation and rotation identities, the finite potential bound for arbitrarily changing genuine fibers, its scale substitution, and the finite union-growth count. `ClockDrive.lean` verifies concatenation using one actual update, preservation of translated dates, charging to the reachable union, the supply-lemma arithmetic, lifting the two branches to actual equal-endpoint words subject to persistence/unique cancellation, and the finite amplification contradiction. `LEAN.txt` contains the axiom transcripts. No new axiom, sorry or native evaluation is used.
* **Written, not an end-to-end formalization:** the determinant and trigonometric record estimate, conversion of actual continuous histories to the chosen fibers/coordinates and packet indices, projection packing and choice of closest angles, linking the local analytic obligations to the word theorem, schedule of block applications, asymptotic comparisons and transfer. These steps are proved above, not inferred from computational tests.
* **Finite tests only:** `check.py` uses exact integers and rationals. It compares all strict records through 50,000, tests the strengthened sine threshold via the exact previous minimum, checks integer parameters at four eligible records, tests a real autonomous loader on 729 short words and an actual shared edge, runs 12,800 ordered spacer tests (including a deliberate near hit in each of four fixtures) and 2,211 cyclic-set growth checks. The spacer vectors and cyclic sets are geometric/algebraic diagnostics, not alleged reachable cells or the independent holdout.

