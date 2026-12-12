# A2 · Constant-block amplification after the date bootstrap

**Post-bootstrap theorem.** Work in the [fixed real-input model](https://github.com/20171806011/EM-FloatFormer/blob/54e2b53b37527dc525ca8c99aa3e7f2dfc479555/research/causal-rotation-round4/MODEL.md), $T=2q$ with $q$ a strict record, $\sigma=T^{-1/2}$, $\varepsilon=T^{-3/2}$. For all sufficiently large such records, suppose a deterministic autonomous loader has **one** physical label $o$ reachable at $S=\lceil\sqrt T\rceil$ distinct dates by $T/4$. Then its reachable-union width satisfies

$$
                    W>T^5/2^{87}.
$$

This is a conditional lower bound on **all** autonomous loaders satisfying that reachability property. No assumption of an explicit phase register, additive code, regular quantizer, or prescribed endpoint probes enters. Together with [B's separate early-date bootstrap](https://github.com/20171806011/EM-FloatFormer/blob/192591b1a5896fb069dfd8263995b546fa48cd86/research/causal-rotation-round4-bootstrap/README.md) ($W\le T^5/2^{820}$ forces this property), it implies $W_{\rm aut}>T^5/2^{820}$ on the same sufficiently large record sequence. Thus with the [existing autonomous upper and public bounds](https://github.com/20171806011/EM-FloatFormer/blob/f364ec6746d47fbe0afae3f5eff788293283ae2a/research/causal-rotation-round3/README.md), the ratio is $\Theta(T)$ and the difference of rounded bit charges is $\log_2 T+O(1)$. The enormous constants have no practical crossover interpretation. The proof below does not use the earlier polylogarithmic lower bound as a premise, only its independent local lemmas.

**Why a constant number of blocks now suffices.** If a label can be reached at many different lengths but cannot contain many separated alternatives at *one* length, place a fixed ambiguous segment between two such variable-length paths. Many splits have the same total duration. They then force too many equal-distance pairs in one small planar population. Thus some fixed-length family has many alternatives. A further variable-length path lets almost all of those alternatives multiply the existing ones.

## 1. Accounting and constants

Use the [pinned packet construction, separation, capacity and mass from A §§2–4](https://github.com/20171806011/EM-FloatFormer/blob/f93058929528a759cc1eace70021a02bd40e4f97/research/causal-rotation-round4-lower/README.md). Write $v(w)=T^{-1}\sum_{t=1}^{|w|}R^{-t}e_1w_t$, so $v(wu)=v(w)+R^{-|w|}v(u)$. **Count lengths in pairs from now on:** $\kappa(x,y,j)=k(x,y,2j)$ is the number of packets of words taking $x$ to $y$ in $2j$ ticks. Packet representatives have pairwise Euclidean distances strictly greater than $2\sigma$ and each packet's diameter is at most $2\sqrt2\varepsilon$. Each word family has diameter at most one. At positive differences $d<q$ the chord of the rotation exceeds $2\sqrt2/T$, so two rotations at that spacing of a vector longer than $2\sigma$ differ by **strictly more than** $4\sqrt2\varepsilon$.

Set
$$
 n=\lfloor T/1024\rfloor,\qquad B=2n,\qquad P=\lceil S^{1/5}\rceil.
$$
A block uses fewer than $B$ pairs, i.e. fewer than $4n$ ticks. All arguments after the initial date set fit into 24 blocks. Indeed $T/4+96n<T$. For large records $P\ge512$, $P^4\le S\le P^5$ (use $(P-1)^5\ge(P/2)^5\ge P^4$), $S^2\le4T$, $n\ge T/2048$, $n\ge128 T\varepsilon$, $n^2\ge1024 T\varepsilon$ and $\sigma\le1/12$.

If $\kappa(o,x,l)>0$ and $l+j\le24B$, then $x$ is reached at all $S$ translated dates by choosing one fixed word. Thus $\kappa(x,y,j)\le5S$ by A §3. For $l+B\le24B$, A §4 gives
$$
   \sum_y\sum_{j=0}^{B-1}\kappa(x,y,j)\ge n^5T/2^{22}
                                        \ge T^6/2^{77}. \tag{1}
$$
The outer sum ranges over **one** finite alphabet, the reachable physical union including the initial state. The translated dates are proof witnesses only. All words run under the same global update $f$, and no state, decision table index, or probe is identified across total lengths merely because those lengths are compared.

Assume $2^{87}W\le T^5$. By (1), for each such $x$ there is a heavy child $y$ with
$$
 \sum_{j=0}^{B-1}\kappa(x,y,j)\ge1024T.
$$
Let $D(x,y)=\{j<B:\kappa(x,y,j)>0\}$. Since each term is at most $5S$, we have $|D(x,y)|\ge10S$. There is some term with at least two packets because $B\le T$. If all terms are $<P$, then $|D(x,y)|P>1024T$. Importantly all these supported lengths lead to the same physical child.

## 2. The annulus obstruction

We use [C's annulus theorem with proof and source](https://github.com/20171806011/EM-FloatFormer/blob/1ef7b19fa9c1158bf5efaf8f242aafb6b91d7821/research/causal-rotation-round4-realization/Annuli.lean). For a planar population $V$ of diameter at most one, separated by $>2\sigma$, and a fixed $0\le b_0\le1$, let $E$ count ordered pairs satisfying
$$
 \big|\|v_i-v_j\|_2-b_0\big|\le6\sigma^3 .
$$
Then $E^2\le15|V|^3$. Here is the proof in brief, including why a positive-thickness annulus works. Put any two distinct centers at $(0,0),(d,0)$, $d>2\sigma$. A common neighbor $(u,v)$ has each squared radial residual at most $12\sigma^3$. Subtract the two squared relations and compare any two common neighbors to find $|u-u'|\le12\sigma^2\le\sigma$. Since $|u|\le1$, the spread of squared heights is at most $24\sigma^2+24\sigma^3\le26\sigma^2$. Thus the absolute heights span less than $7\sigma$. Split by sign and seven consecutive bins of width $\sigma$ starting at the smallest absolute height. Each bin contains at most one point by separation, giving codegree $\le14$. Counting ordered pairs of centers incident with the same neighbor gives $\sum d_z^2\le15|V|^2$, and Cauchy gives the displayed bound. This uses the classical common-neighbor method (compare [Kővári, Sós and Turán](https://doi.org/10.4064/cm-3-1-50-57)) rather than importing an exact-distance theorem into a finite-tolerance setting.

Suppose $x$ is accessible from $o$ with three blocks left. Take consecutive hops
$$
    x\xrightarrow{a} y,\qquad
    y\xrightarrow{h} z,\qquad
    z\xrightarrow{c} w.
$$
Here $a\in A=D(x,y)$ and $c\in C=D(z,w)$ vary. At the fixed middle length $h<B$ there are two words $u,u'$ from $y$ to $z$ belonging to distinct packets. **We claim that $|A|P>1024T$ and $|C|P>1024T$ cannot both hold.**

For each $a$ and $c$ choose one realizing path. For each fixed sum $i=a+c$, all compositions end at $w$ and have the same pair length $i+h$ from $x$. Their two true spatial endpoints differ by
$$
          R^{-2a}\big(v(u)-v(u')\big).
$$
This formula uses the same chosen prefix and suffix for both alternatives; those translations cancel. The length $b_0=\|v(u)-v(u')\|_2$ lies in $(2\sigma,1]$. Choose one representative per packet in the entire family at this fixed total length, at most $5S$ points.

Each split gives an ordered packet pair on the annulus: replacing the endpoints by their respective representatives changes the distance by at most $4\sqrt2\varepsilon<6\sigma^3$. Moreover **different splits give different ordered packet pairs**. If two pairs were equal, compare their true first endpoints directly inside the common first packet, and likewise the true second endpoints inside the common second packet. The two genuine differences would be within $4\sqrt2\varepsilon$, impossible by the strict chord bound because $0<2|a-a'|<q$. Going via representatives a second time would incorrectly double this error allowance.

For each sum $i$, the number of splits therefore has square at most $15(5S)^3$. There are at most $T$ possible sums because $2B\le T$. By Cauchy, $(|A||C|)^2\le T^2\,15(5S)^3$. The purported lower counts would imply
$$
 (1024T)^4 < (|A||C|)^2P^4
 \le T^2\,15(5S)^3 P^4
 \le 1875\,T^2 S^4 \le 30000\,T^4 ,
$$
a contradiction.

**Three-block consequence.** From any such $x$ one can reach some endpoint at one length less than $3B$ with at least $P$ distinct packets. Choose a heavy first hop $x\to y$. If it supplies $P$ packets at one length we are done. Otherwise $|A|P>1024T$. A heavy hop from $y$ supplies the fixed two-way middle segment to $z$. A heavy hop from $z$ to $w$ must now have some one length with $\ge P$ packets, by the annulus obstruction. Prepend one fixed choice of the first two hops; common prepending is an isometry followed by translation. The $P$ suffix alternatives remain distinct. This proof never coordinates different probes on different date frames.

## 3. Multiplication in one more block

Let $p=\kappa(o,x,l)>0$ with at least four blocks left. Choose one representative per packet. A heavy spacer hop $x\to y$ gives $d=|D(x,y)|\ge10S$ lengths, with one word $s_a$ fixed at each length. By the preceding consequence choose $P$ representatives from $y$ to an endpoint $z$ at one length $b<3B$. They are legal after every spacer, not just one. First locate the family using one realizing path to $y$; the same state and worst-case horizon then make it available after all such paths.

At each $a$ concatenate every old representative $i$, the common spacer $s_a$, and every branch $j$. This makes $N=pP$ options at one endpoint $z$ and length $l+a+b$. Let $r_a$ be the number of packets in the full family there, so $r_a\le5S\le d/2$. Assign each option its packet ID at that length. Distinct options $(i,j),(i',j')$ can collide at most once over all spacer lengths. Indeed for $j=j'$ the old distance is preserved. Otherwise the difference is
$$
      v_i-v_{i'}+R^{-2(l+a)}(v_j-v_{j'}),
$$
where the second pair of vectors refers to the new branches. Two collisions would force the rotated terms within $4\sqrt2\varepsilon$ of each other, contradicting the chord bound. This is a constraint across sets of words with legal common transitions, not a graph-coloring test.

Let $H_a$ count ordered collisions of **different** options at length $a$. Then $\sum H_a\le N(N-1)\le N^2$, so some $a$ has $dH_a\le N^2$. The sum of squared option multiplicities at that length is $N+H_a$. Hence $N^2\le r_a(N+H_a)\le r_a N+N^2/2$, yielding $r_a\ge pP/2$. Keep this single length and endpoint. Each application consumes at most four blocks.

Starting at $o$ with the singleton consisting of the empty word (one packet), six applications within 24 blocks produce at least $P^6/64\ge8S$ packets. But the cap is $5S$. This proves the theorem.

**What is specific to the plant?** The input here is the deterministic concatenation law with an isometric action, the full-block packet mass, the early multi-frame cap, and a chord gap large enough relative to the packet diameter. The thin-annulus argument uses an actual two-dimensional Euclidean embedding and $\varepsilon=\sigma^3$. A finite-period rotation fails the chord test; nonlinear hidden dynamics, general noise kernels, randomization, and higher-dimensional populations have not been put under these hypotheses.

## 4. Evidence and formalization boundary

From the folder in the full research checkout run `bash replay.sh`. For an isolated folder supply `bash replay.sh /path/to/Annuli.lean` with the [pinned original module](https://github.com/20171806011/EM-FloatFormer/blob/1ef7b19fa9c1158bf5efaf8f242aafb6b91d7821/research/causal-rotation-round4-realization/Annuli.lean); the script checks its SHA-256 before compiling. Use absolute paths to built mathlib/dependencies in `LEAN_PATH`, Lean and leanchecker on `PATH`. Tested Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All modules are checked separately; `LEAN.txt` and `CHECKER.txt` record the results.

**15 new Lean declarations, plus seven previously checked C declarations.** The new files work in this order:

1. `Aperture.lean` imports C, uses its full annulus bound for an injection of ordered splits, counts all sum fibers, proves the obstruction with the integer constants, and proves the off-diagonal energy count and many-way fan growth.
2. `Ledger.lean` gives `ClockExact.impossible`: from the explicitly listed finite packet laws it formally derives $T^5<2^{87}|M|$. These laws use one common array $\kappa$ throughout, with even lengths indexed by pairs. The auxiliary theorems cover mass rescaling, translation of reachability, a heavy end, three-block branching and four-block multiplication. For the finite alphabet $M$, restrict to the reachable union; no cost is assigned to unreachable rows.
3. `Physical.lean` separately proves sufficient geometric hypotheses for the two nontrivial ring and fan laws: squared Euclidean chord amplification, perturbation of distances, injectivity from *actual* endpoint comparisons and uniqueness of collisions in a translated sum. Its chord input $8\sigma^4<\|Z_i-Z_j\|_2^2$ is the squared strict coefficient separation of §1, not an equality.

**Written bridges, not an end-to-end mechanization.** The identity for $v$, selection of histories, representative arrays and the interpretation of their indices by the finite laws, the real model's reduction to A's mass and cap, the trigonometric estimate as used here, the choice of integer scales for sufficiently large records, and the combination with B's bootstrap are written proofs. Empty spacer supports give vacuous fan tests; an empty set of splits uses an empty representative population in the ring test. Arrays on inadmissible rows can be set to zero; only verified continuations from the seed are used. The code does not infer the physical laws from a compiled executable controller. No search over controller tables is used.

**Separate finite diagnostics.** `check.py` constructs a legal two-word gap $(1/16,0)$ at $T=2690$ using 1,346 ticks and exact rational inverse pairs. It checks centered, independently perturbed annular fixtures at four record horizons, a planar lattice with nonzero common-neighbor counts, explicit collision sums of affine fans over prime fields, and 6,903 integer scale cases. The centered fixtures and finite-field fans exercise local geometry and counting, not entire valid automata. They are neither the independent holdout nor evidence for an asymptotic claim on their own.

