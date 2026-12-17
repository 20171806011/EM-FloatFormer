# C · Exact noisy receipts, finite obstructions and a same-noise approximation

**Contract.** [Frozen Round 3 MODEL](https://github.com/20171806011/EM-FloatFormer/blob/5a923029b30d83d3a51fd50a5d2e465681949631/research/causal-rotation-round3/MODEL.md). The main statements use deterministic loading and terminal actions, arbitrary real inputs and adversarial **closed** noise intervals, with all inputs gone before the query or reading. The scalar bounded target and sensor can be different functions of the final world. Computation and decision tables are free but only the charged state persists. A full legally loaded history computes the target exactly, so its risk is zero even in the uniform-noise variant. This is not a theorem about process noise, processors or energy.

**Main consequences.** (i) The true reachable set, not its hull or closure, determines which replies can be supported. (ii) At fixed caps, testing all finite input alphabets is exact. In the normalized rotating model and σ>0, testing **all regular grids at the very same σ** is already exact, with explicit finite upper and lower bounds. (iii) For a deterministic loader and each-history RMS under uniform noise, the same width orders transfer by a nontrivial comparison of two noise radii. (iv) In a binary restriction of this rotation the exact post widths are 2 clocked versus 3 autonomous at one tolerance. No continuum clock separation follows from that fixture.

## 1. Exact real receipt geometry

For a label's **actual** reachable set S, write a(z) for the scalar sensor and q(z) for the requested scalar. Adjoin 0 when taking the supremum of the nonnegative gaps, so an empty label has cost zero:

$$D_{q,a}(S)=\sup\big(\{0\}\cup\{|q(x)-q(y)|:x,y\in S,\ |a(x)-a(y)|\le2\sigma\}\big).$$

A deterministic reply function meets error ε≥0 iff D≤2ε. In one direction, if the sensor scores differ by ≤2σ, their midpoint r is a possible common receipt (including a single shared endpoint). The two targets must lie within ε of the same answer, hence differ by at most 2ε. In the other, for each r form the set

$$F_r=\{q(x): x\in S,\ |r-a(x)|\le\sigma\}.$$

Return $(\inf F_r+\sup F_r)/2$ when nonempty, else 0. Every pair in this fiber has gap ≤2ε, so the true infimum and supremum differ by at most 2ε even when not attained. This realizes **exactly the minimax radius D/2**, not merely a limiting sequence. Using only the pointwise pair test does not require calculating any conditional probabilities.

The risk for one label is therefore:

| Menu | Optimal support error |
|---|---|
| none | $\max_q D_{q,0}/2$ |
| opposite | $\max_q D_{q,\mathrm{opp}(q)}/2$ |
| pre | $\min_a\max_q D_{q,a}/2$ |
| post | $\max_q\min_a D_{q,a}/2$ |

A null probe has constant score 0. Ignoring a free reading simulates skipping it, so adding skip never improves these values. The weak fixed-sensor comparison takes a **single** a before optimizing labels and uses it for every label and question. With a fixed loading table it has cost $\min_a\max_{m,q}D_{q,a}(S_m)/2$, not $\max_m\min_a\max_q D_{q,a}(S_m)/2$. Sensors are chosen by the legal visible row, **not separately for each pair**.

**Small obstructions inside the given dynamics.** At T=2 the reachable map is $(3u_1/10+u_2/2,2u_1/5)$.

* For σ=1/16 take $(3/10,0),(1/2,0),(3/10,2/5)$, from words $(0,3/5),(0,1),(1,0)$. Every pair by itself admits a pre action with zero error. On the triple a common x probe confuses the vertical pair, a common y probe the horizontal pair. The pre optimum is 1/10 and post is 0 (read directly). Three points are minimal for failure of the all-pairs pre-action shortcut: on two points the only distinct pair is the entire problem.
* Still at σ=1/16, the cell $\{(0,0)\}\cup\{(1/8+1/(16n),0):n=1,2,\ldots\}$ has direct x gap 1/16 (a supremum), hence radius 1/32. The closure adds $(1/8,0)$, raising the gap to 1/8 and radius to 1/16. The difference at the threshold is real; finite sets alone cannot witness closure failure. Taking a convex hull also fails: $(0,0),(1/4,0)$ can be separated exactly, whereas the segment has radius 1/16 for x. Two points are minimal for this convexification failure. These supports can be selected by testing the first input for zero and binning or testing the second input, not by observing the hidden physical state.

## 2. Causal feasibility with joint obligations

For each cut t and physical label m choose a set $S_{t,m}$ of prefix states, starting with the initial state in $S_{0,m_0}$. Prefix states may be the final-coordinate contributions $z_t=\sum_{i\le t}v_i u_i$. Fix one *global* menu-compliant sensor table p(m,q). Let slot(t) be the public cut index or a constant for autonomous loading. A certificate requires:

1. For each slot k, old label m and legal input u there exists **one** successor n such that for **every** t<T with slot(t)=k and every $z\in S_{t,m}$, the write is allowed and $z+v_{t+1}u\in S_{t+1,n}$.
2. For all m,q the pair bound in §1 holds on $S_{T,m}$ with action p(m,q).

This is an iff. From a machine take its actual reachable sets and rule. In the reverse direction select one n per row, once for all its uses; induction places every real trajectory in its certified set, and §1 decodes. Sets may overlap and may be supersets if the constraints hold. There is no requirement that a hard-to-store set be carried by the machine. A selector on n may not inspect z. Per-layer caps can be imposed by forbidden labels on each layer; autonomous caps count the union, so reuse across times is charged only once and every reused row must agree. Variable physical-label schedules, if allowed, are fixed globally as part of the design. The physical graph constrains writes, not a scalar cost added afterwards. The no-hidden-tag condition is enforced by requiring p to depend only on (m,q), constant in q for pre and taken globally constant for the fixed probe.

**Finite constructive algorithm.** For finite U compute the exact prefix clouds $P_t$ by forward propagation. In a public clock with free terminal menu per label, maximal safe terminal cells are maximal independent sets of a fixed-action conflict graph (union over *compatible choices of one table*, then keep maximal cells). Choose an entire terminal tuple, retaining only tuples whose union covers $P_T$. Given one fixed child tuple C, the admissible predecessor sets at row m are the downward closure of the family

$$\Big\{\bigcap_{u\in U}\{x\in P_t:x+v_{t+1}u\in C_{n(u)}\}: n(u)\text{ writable from }m\Big\}.$$

Compute by successive intersections over inputs, keeping only inclusion-maximal sets. Take the product over m **with the same child tuple**, remove tuples failing to cover $P_t$, and recurse. If one initial tuple contains zero at the initial label, its chain of backpointers supplies the full machine; any child covering the required image works for that row. Conversely each feasible tuple is coordinatewise contained in some generated tuple, by backward induction. Enlarging a child only relaxes the parent requirement. For empty old cells and graphs with no outgoing edges, the row may be left unused; the replay uses total graphs. For globally fixed sensor run the procedure once per sensor. For stationary control the separate row choices over t must instead be tied; impose the joint condition above as Boolean constraints on membership and row options. The public recursion without ties is **not** a stationary certificate.

At finite rational input and output data optimize by testing the ordered list of possible half-gaps (including zero). The prefix clouds can have $|U|^t$ points. A joint layer has at most $2^{W_t|P_t|}$ different support tuples; intersections and products can be exponential in the clouds, hence doubly exponential in horizon. This is not a polynomial algorithm. Fixed rational tables are directly replayable with the cell decoder, and no scalar loss summary of the children replaces the simultaneous support constraints. These are compatible-cover and reachability constructions, not a claim that the general closed-cover idea is new; see the [prior fixed contract and references](https://github.com/20171806011/EM-FloatFormer/blob/1e719c5b46351532719b1b503222a8a9a08e72fb/research/universal-causal-sufficiency/README.md).

## 3. Compactness and finite obstructions

Fix a finite horizon, finite label caps and finite menu. Package the finitely many choices of an entire column of the transition table at each input u into one letter in a finite discrete set B. Use one extra address for the globally selected sensor table and any finite common design choices; incompatible alternatives can be padded or excluded by local constraints. Slots are tied before this packaging. The full table space is a compact product $B^L$ for an arbitrary address set L. **This is not the closure of the reachable physical cells.**

Write constraints for legality on each actual word prefix, and for the terminal pair test on every two input words and every question. For one fixed test, its result at a given ε uses only the columns for the finitely many symbols in those words and the global address. Its allowed error set for each local table is closed (a ray, an empty set, or all nonnegative errors). Dependence of a probe comparison on the choice of label is allowed, since the chosen label and action are locally constant in the table space. There is no topology requirement on the input or the controller as a function of the input. Decoder parameters have already been eliminated by §1.

Thus the simultaneous constraints form a closed set of (ε,table) pairs. Its projection to ε is closed by compactness of the table factor. If the contract admits any legal table the minimum nonnegative worst error is attained. At a fixed ε, satisfiability on every finite subalphabet implies every finite collection of constraints holds for some table (take the union of the finite footprints), hence all hold together by compactness. Conversely restriction is immediate. Infeasibility therefore has a **finite obstruction**, not necessarily a small one. This argument uses bounded scalar targets, finite action alphabets and pointwise support loss. It does not allow hidden sample-dependent side information.

## 4. Regular-grid transfer with unchanged noise

Fix the same caps and write graph; assume legality is independent of the numerical input and every scalar in $[0,1]$ is admissible. Write E for the continuous optimum and $e_N$ for the optimum on $\{0,1/N,\dots,1\}$ **at exactly the same σ>0**. Each of the two coordinate forms has sum of absolute coefficients ≤1: each $R^j e_1$ is unit, and the normalization is T. The following is valid for each menu, fixed probe, public or stationary update, and forced graph or per-layer constraints as specified.

Set $d=1/(2N)<\sigma,\ c=1-d/\sigma$. Feed each actual input to the grid rule as the nearest grid point to **cu**, ties chosen consistently. This uses no extra persistent state or private step number. By linearity and the coefficient bound the grid output Z′ differs from cZ by at most d in both coordinates. The actual r is converted to **cr**, which is legal for that grid state since

$$|cr-a(Z')|\le c\sigma+d=\sigma.$$

Divide the grid answer by c. Its real error is at most $(e_N+d)/c$. For a skip simply use the same scaling of the answer (no receipt needed). Restricting an optimal real machine gives the other side:

$$e_N\le E\le \frac{e_N+d}{1-d/\sigma},\qquad
0\le E-e_N\le d(1+E/\sigma).$$

The contraction is crucial: without it roundoff can make a real endpoint reading invalid for the grid model. Here even the equality case is safe. The modulus is explicit since E≤1/2 for these normalized coordinate tasks whenever a legal loader exists (ignore its label and use coordinate midpoints). Therefore $E=\lim_N e_N$, not requiring nested grids. **A fixed cap is feasible at ε iff every regular grid is feasible at ε**, including equality, using attainment from §3. Finite computation can refute when $e_N>\varepsilon$ or certify a real machine when $(e_N+d)/c\le\varepsilon$. At exact equality this procedure is not promised to halt. It does not invert error to width by assuming continuity of the integer width. Equivalently the grid minimum at ε is a lower bound on the real width and the grid minimum at $c\varepsilon-d\ge0$ is an upper bound. For σ=0 there is no such contraction argument here; §3 still applies to arbitrary finite subalphabets.

**Check at T=2, one state.** x ranges over [0,4/5], y over [0,2/5], and $x=3y/4+u_2/2$. At σ=1/8 the opposite y-probe allows an x-gap of $1/2+3/16=11/16$, attained by separating y by 1/4 and using opposite ends of the independent second input. An x-probe can hide all 2/5 of y by offsetting the second input. Self probes have gap 1/4. Thus the exact continuous errors in order none, opposite, pre, post, fixed x, fixed y are $2/5,11/32,1/5,1/8,1/5,11/32$. The replay brackets all six for seven grid sizes.

## 5. Different loss: conditional RMS for uniform noise

Keep deterministic loading and sensor selection. Noise is now uniform on $[-\sigma,\sigma]$, σ>0, and independent of the word and query. The estimator is Borel in its receipt for each visible row. Require squared error averaged over this noise to be ≤ε² **for each word and question**, not in the average over the input stream. The same full-history rule as before is exact.

For two histories with targets x,y and sensor means a,b, put $\alpha=(1-|a-b|/(2\sigma))_+$. The two receipt bands coincide on a fraction α of each band's probability. On the overlap the density is the same for both worlds. With prior p on x, the integrand satisfies

$$p(g-x)^2+(1-p)(g-y)^2=p(1-p)(x-y)^2+(g-px-(1-p)y)^2.$$

Answer the identified target off the intersection, and $px+(1-p)y$ on it. This realizes average optimal MSE $\alpha p(1-p)(x-y)^2$. At p=1/2 it also equalizes both risks and hence achieves minimax MSE $\alpha(x-y)^2/4$. Contrast the support error $|x-y|/2$ at exactly $|a-b|=2\sigma$: the two RMS risks vanish, but the shared boundary receipt is still legal in the support model. For example at T=2 take words (0,0) and (0,1/4) and ask and measure x, σ=1/8. The gap is 1/8 and α=1/2: support error 1/16, worst conditional MSE 1/512, average optimal MSE 3/2048 at p=1/4. These are different criteria. A point-mass prior can even need one state regardless of the task on words outside that prior.

For **any** reachable set, if $|a-b|\le3\sigma/2$ then α≥1/4. A single decoder with conditional RMS at most ε therefore forces $|x-y|\le4\varepsilon$. Apply §1 to the same loader and action table at the smaller support radius. Conversely the support solution works in RMS with the original radius. The needed midpoint is Borel even for arbitrary S: for each threshold, the set of receipts for which some compatible target exceeds it is a union of closed intervals of common positive length. Group these intervals by any rational point in their interior, allowing multiple groups per interval. Each group's union is an interval and therefore Borel, and the countable union covers exactly the original union. The same argument applies to lower thresholds and to nonempty fibers, hence to suprema, infima and their midpoint with the zero default. Bounded support error gives square integrability on each band.

For every menu, including comp and a globally fixed sensor, this proves

$$W_{\rm supp}(3\sigma/4,2\varepsilon)\ \le\ W_{\rm RMS}(\sigma,\varepsilon)\ \le\ W_{\rm supp}(\sigma,\varepsilon).$$

This transfers any uniform matched support orders on $\varepsilon\le c_0\sigma$ to the conditional-RMS task on $\varepsilon\le3c_0\sigma/8$ whenever the same hypotheses apply at both radii. It is not an identity of the optimal constants. Widths compare the same clock and graph. Skip is just a constant answer; a free null noise sample can be ignored and, for squared loss without other randomness, averaged away. The two-history calculation is a lower bound on larger cells, not a sufficient many-world RMS decoder. No fresh or persistent controller coins, tagged lotteries, history-dependent random sensor, or prior-dependent choice at runtime are allowed in this variant. The upper bound optimizes one common table, not one rule per history.

## 6. Finite separation and reproducibility

In the exact T=3 rotation restricted to binary inputs, σ=1/10 and ε=1/20, **post** needs exactly two public-clock labels (1 bit) and three stationary labels (2 bits). A single state has best error 1/10. With two states, all 4,096 public tables (including unused rows) have minimum 7/150; all 16 stationary tables have minimum 1/15. A stationary three-state witness from initial state 0 has rows for inputs (0,1) equal to (0,1), (2,0), (1,2). Use probes y,y,x by terminal label even before the question. The maximum error is 2/75. This proves a clock gap on a finite restriction **only**, not a continuous two-vs-three claim. The independent [benchmark](https://github.com/20171806011/EM-FloatFormer/commit/e0687b21645f0bbd65628535890ced304fe34fe7) is separate.

The CPU replay uses Python 3.12.16 standard-library fractions. Its backward solver and full-table oracle agree on 18 protocols/instances: T=2 ternary free, T=3 binary free, and T=3 binary with a write-once 0→1 graph, all two-state, each with six menus. It replays extracted policies against actual endpoint and open-cell receipts, compares 12,288 direct pair-vs-cell tests, and checks 51 exact uniform-noise two-world prior integrals (constant pieces, not Monte Carlo). Tags 0,1,2 denote x,y,skip. There are no idealized intermediate free states in these machines.

**Lean coverage.** Five modules, 33 printed axiom reports, no placeholders, warning-as-error compilation and independent replay of each module with leanchecker. The only listed axioms are propext, Classical.choice and Quot.sound.

* Receipt.lean: real band overlap, conditional midpoint without attainment, exact D/2 and finite pre/post minimax order.
* Load.lean: both directions of the common-slot set certificate, including writes and prescribed menus.
* Compact.lean: abstract finite-footprint closed tests, compact projection, attainment and finite obstruction.
* Bridge.lean: absolute coefficient aggregation, receipt/answer maps, whole-machine simulation under a prefix relation, contraction algebra and boundary transfer.
* UniformRisk.lean: Lebesgue integrals on actual bands, weighted and minimax two-world lower bounds and attaining estimators, conditional RMS to the smaller-radius pair test.

Written bridges, not claimed as a single compiled theorem: the specialization to the rotation and its vector bounds, packaging word tests into finite-footprint constraints, nearest-grid construction and its prefix relation, the antichain solver and complexity, examples and clock witness, Borel argument for arbitrary fibers, and transfer of asymptotic orders. The CPU checks do not prove asymptotic statements.

Lean 4.36.0 commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, [mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From a prepared checkout with absolute library paths, set PKG to a fresh copy of this directory. Run:

~~~bash
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$PKG"
sha256sum -c SHA256SUMS
bash verify.sh > LEAN.replay.txt
cmp LEAN.replay.txt LEAN.txt
python3 -B replay.py > EXACT.replay.json
cmp EXACT.replay.json EXACT.json
~~~

