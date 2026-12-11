# When forgetting one bit later costs d bits earlier

**Finite-horizon causal sufficiency: a joint support certificate, a zero-excess-risk test, and a sharp two-cut memory/read tradeoff.** This is a scoped result for finite interactions, not a universal law for arbitrary physical systems.

A calibrated observation can be useful under one old history and meaningless under another. The agent must keep enough information to choose its future experiments, not just predict the answers. There is also a **when**: even knowing the minimum number of stored labels at each cut separately can be misleading.

In the example below, a receiver must give a short initial answer, then handle one of $d$ possible challenges and later obtain a fresh bit. With one read:

| capacity at the late cut | least early states | least early bits |
|---|---:|---:|
| 3 states (fits in 2 bits) | 3 | 2 |
| 2 states (fits in 1 bit) | $3\cdot 2^d$ | $d+2$ |
| 1 state (0 bits) | impossible | impossible |

With **two reads** it needs only 3 early states and **one** late state. Thus one less available late bit (2 to 1) can force arbitrarily many extra early bits. One extra observation can erase that penalty. This is a sharp law for specified information timing, not a hardware price for a bit. Here $d$ is the *number of alternative challenges*, not the length of a sequence of $d$ observed challenges.

## 1. Joint support theorem

Take a finite horizon split into public phases. The time index $n$ below counts the phases **remaining after the current one**. No other clock, scratch state across phases, model ID, resource balance, transcript, routing label, prior reply or hidden parameter is available to the implementation unless explicitly supplied. Widths may change by phase. A common label universe $M$ with phase-specific legality and initial restrictions implements such widths; equivalently use $M_{n+1},M_n$ at a transition.

* The scorer tracks $x$ in a finite set $X$. It can contain the entire world and interaction history, the environment model, answers already given, query obligations, transitions of a nonstationary world, and spent or remaining resources. No Markov assumption on the original physical process is needed: unroll its finite histories. The implementation sees only its mode $m$ and a request $q$ offered at $x$. Other possible requests are not disclosed. If the entire availability mask is actually observable, attach it to $q$.
* A public-phase implementation setting $g$ is shared by all rows in this phase and fixed before use; it cannot depend on $x$. A row $(m,q)$ chooses a command $p$, also without seeing $x$. The command can represent a response, intervention, active measurement, abstention or a permitted local primitive. The predicate $G_n(x,m,q,g,p)$ tests legality and immediate success. If a hard limit applies **after** a branch, a failing outcome remains present and must lead to rejection, not disappear from the support.
* The environment may return any $(o,y)$ in a specified support $K_n(x,m,q,g,p)$. The next mode is the declared function $w_n(m,q,g,p,o)$; the agent sees the receipt $o$ for this update, not $y$. A choice of update map can be part of $p$. Legitimate early stopping can use a checked terminal or padded absorbing state. The terminal check is $F(m,x)$.
* The allowed primitives and transitions, not their semantic names alone, define the resource model. For example, put read and operation charges in a branch counter, forbid a register transition above a write threshold, or restrict commands to certified kernels with specified workspace and latency. Time-varying tables are free in the simple example. Global circuit restrictions must be supplied as a common setting with permitted rows, not silently treated as independent choices; a cross-phase shared choice must be held fixed throughout. No output law alone determines an energy in joules.

A cell tuple $S=(S_m)_m$ assigns to each implementable mode the obligations it must handle. Tuples need not partition $X$; several modes can service the same scorer state. Let $\mathcal V_n$ be a downward-closed family in componentwise inclusion. Start with all $S$ such that $S_m\subseteq\{x:F(m,x)\}$ for every $m$. Recursively,

$$
S\in\mathcal V_{n+1}
\iff \exists U\in\mathcal V_n,\ \exists g,\ \forall m,q,\ \exists p:
\quad S_m\subseteq B_{n,m,q,g,p}(U),
$$

where $B$ includes every $x$ at which $q$ is not offered, and otherwise includes exactly those $x$ satisfying

$$
G_n(x,m,q,g,p) \quad\text{and}\quad
\forall(o,y)\in K_n(x,m,q,g,p),\qquad
y\in U_{w_n(m,q,g,p,o)}.
$$

Use nonempty command tables with dummy entries for impossible rows. Blank cells are allowed. The crucial quantifier order is **one common suffix tuple $U$ and setting $g$ before all row choices**. Neither the outcome nor the scorer may allocate a different suffix program to each possible hidden history.

**Theorem 1.** $S\in\mathcal V_n$ iff one deterministic $n$-phase controller succeeds on every $(m,x)$ with $x\in S_m$. If the old encoder observes $i$ with possible scorer states $I(i)$, it can serve every old observation iff some $S\in\mathcal V_T$ has, for each $i$, a mode $m$ with $I(i)\subseteq S_m$. Restrict the allowable initial choices if the encoder is itself constrained. To enforce forgetting *before* the first phase, group the old observations and replace each group by the **union** of its possible initial states. Testing that cover gives a necessary and sufficient test for forcing those observations to share a code, including all other obligations. A stream that does not get an arbitrary old encoder must include its loading rounds in the arena.

*Proof.* A successful controller has a single suffix. Take $U_m$ to be all scorer states where that suffix works given mode $m$. Every selected row must be safe and must place *every* supported continuation in that tuple. Conversely a feasible tuple allows one witness for each row; attach the one common realizing suffix. Terminal correctness and induction finish both directions. Downward closure follows by reusing the controller. The encoder chooses a containing mode for each information set. For the forced grouping test, equivalence follows because a cell contains each member's possible states iff it contains their union.

**Structural computation.** Retain only maximal tuples, not controller histories. For each retained $U$ and setting $g$, form the maximal $B$ masks over $p$ for each $(m,q)$. For each $m$ combine the rows for different $q$ by taking intersections and pruning subsets after every intersection. Take the product across $m$, then the union over $U,g$ and prune componentwise dominated tuples. Monotonicity in $U$ justifies retaining maxima. Backpointers reconstruct row commands and a common suffix. The finite lattice can still be exponential; this is not a polynomial-time claim. If an arbitrary entire program has to be supplied as the setting, this factoring gives no generic speed guarantee. The meaningful regime has factored primitive menus.

**Why joint viability matters.** Suppose two possible current modes carry distinguishable bits 0 and 1. Both must overwrite their storage with the same mode, receive no informative reply, and next report their old bit. Each input by itself admits a valid suffix; their union does not. With only two final viable tuples $(\{0\},\varnothing)$ and $(\{1\},\varnothing)$, taking a union mode by mode invents a fictitious controller. On the other hand, suppose a sensor has already selected one of two beliefs $\{a,b\}$ and $\{b,c\}$, and final allowed replies at $a,b,c$ are $\{0\},\{0,1\},\{1\}$. Modes for these two beliefs solve the task; a partition of the **intrinsic** three states containing both beliefs cannot. A deterministic controller still partitions its actual observable histories. Overlap is in the obligations, not in the encoder's runtime choice.

## 2. The proposed loss of capability at zero

Consider a finite family of environment models $e$. Each **reference** knows its model, sees its full *legitimately observable* history $h$, and obeys the same physical observation rules. It does not see the true hidden state unless the physical protocol reveals it. Allow one **common** candidate implementation, including a common initial encoder, for the entire family. For expected additive costs, form the reference values $V^*_e(h)$ by full-history dynamic programming. A general terminal loss can be evaluated at the final history by conditional expectation. Include the current request in $h$; the next request can depend on the actual reply. The scorer state used here is $(e,h)$ augmented only with whatever is needed to define that reference problem. The conditional law at a history is the model's *controlled* law given the realized past actions, not a posterior which reveals private random seeds or unobserved state to the comparator.

Assume the reference has the Bellman property: for every candidate-admissible local action at $h$,

$$
d_e(h,a)=c_e(h,a)+\mathbb E_e[V^*_e(h')\mid h,a]-V^*_e(h)\ \ge 0.
$$

This holds for full-history optimization with local action constraints, short-horizon resources recorded in the legitimate history and conditionally evaluated costs. Hidden physical quantities, if not legitimately observed, are integrated out or included through observable information sets for hard feasible actions. Do not minimize separately over latent physical states. If the comparator must itself obey a **joint width-limited** implementation across distinct histories, local Bellman minimization is not generally available.

**Theorem 2.** Under these assumptions, the existence of a single deterministic candidate with zero worst-model excess

$$
\Delta=\min_\pi\max_e\left[R_e(\pi)-R_e^*(H)\right]=0
$$

is exactly Theorem 1 with two tests: candidate actions are admissible and their model-specific $d_e$ is zero. Only histories of positive probability under that candidate within each model matter. For initial observations use $I(i)$ containing exactly the $(e,h)$ with positive joint starting mass at $i$. If there is no legal controller, take the infimum as $+\infty$.

*Proof.* Subtract the reference value from the candidate's conditional cost. This equals the immediate Bellman difference plus the conditional mean of future excesses. The terminal excess is zero. Nonnegativity implies equality precisely when the local difference is zero and each positive-weight successor also has zero excess. Apply the same argument to initial masses and require simultaneous equality for every model. The deterministic finite search space attains its optimum whenever feasible. This proof does **not** require that optimal reference losses themselves vanish. For unweighted adversarial support safety use §1 directly.

The reference convention matters. With two models requiring opposite constant bits, no observation, and binary error loss, each model-specific optimum is zero. A common deterministic predictor has worst excess one even with the complete (empty) history. A common full-history robust reference would instead have the very same limitation as this predictor. The first comparison mixes model uncertainty and compression; it is not automatically a pure memory-loss measure.

A finite mixture of allowed deterministic implementations with an independent seed cannot turn nonnegative excess into exactly zero unless a deterministic member already attains zero for every model. The same applies to finite support safety with hard pathwise budgets. Independent behavioral coins can be sampled per phase and row in advance if fixing a tape leaves a permitted deterministic implementation. This is not a claim about entropy constraints on the controller, nonzero tolerated error, or devices whose permitted randomized primitive lacks a permitted deterministic realization.

## 3. When a coarsest quotient does and does not exist

For **complete deterministic forced responses** with every input legal, known successor $f_n(x,q)$ and required answer $a_n(x,q)$, refine the signatures

$$
\sigma_0(x)=*,\qquad
\sigma_{n+1}(x)=\left(a_n(x,q),\sigma_n(f_n(x,q))\right)_{q}.
$$

If terminal output is required, use it as the base signature or add a final forced phase. With free deterministic row tables and every listed state obligated at its layer, the least width there is the number of distinct signatures. All these widths are attainable together. Equality of modes forces equality of signatures by induction; for realization, give each signature a label and read out and update using any representative. This is the finite-horizon right-congruence case of [Nerode's classical automata viewpoint](https://doi.org/10.1090/S0002-9939-1958-0135681-9). For reachable-only contracts take the corresponding closed layered domains. Giving a distinguishing input after equal past replies is already an allowed adaptive test.

In contrast, even one partial or synthesized response can destroy the coarsest safe partition. With reply menus $\{0\},\{0,1\},\{1\}$, either adjacent pair can merge with the third separate. No partition coarser than both works. A uniquely specified but *partial* input example: on request $q$ the first and third states demand different replies, while $q$ is not offered at the middle state. A second common request receives the same reply everywhere. These are minimal in number of states because the two partitions of two states are comparable. Even transitive pairwise compatibility does not settle a joint merge: three menus $\{0,1\},\{1,2\},\{0,2\}$ have all pairwise intersections nonempty but empty common intersection.

**Predictive equivalence is yet another question.**

* Exact action-conditional future-law prediction on observable histories with common legal action labels can use tests of open-loop action/observation strings. Joint test equality implies equal one-step probabilities and equal conditional suffix tests on every positive-probability continuation (divide by the common probability); induction gives equality under adaptive action choice. Include costs, evidence and legality among the tests if they matter. This is related to [input–output causal states](https://arxiv.org/abs/1412.2690) and [predictive representations of state](https://proceedings.neurips.cc/paper_files/paper/2001/hash/1e4d36177d71bbb3558e43af9577d70e-Abstract.html). Linear predictive dimension is not a bit count: the three distinct Bernoulli prediction rows at $0,1/2,1$ have real rank two but need three exact labels.
* For a fully visible controlled Markov abstraction preserving the **joint one-step distribution of observation and successor block** for each action, equality of those distributions and of the required labels is the corresponding backward probabilistic bisimulation refinement; compare [Givan, Dean and Greig](https://www.sciencedirect.com/science/article/pii/S0004370202003764). It need not be the coarsest hidden-state trace predictor. For instance, a silent transition to a fair mixture of deterministic 0/1 emitters and a silent transition to one fair emitter give equal observable final-bit laws but distinct probabilities of reaching the three behavioral states. Do not reveal the latent successor in this trace comparison.
* Preserving **one** optimal continuation can be cheaper still: if a common unit-price probe gives the desired bit in both worlds, a second probe of different behavior in the two worlds may force a prediction split but no policy split. Conversely a posterior of target bits alone can omit all information about useful *labelled* probes, as in the [minimum-evidence construction](https://github.com/20171806011/EM-FloatFormer/blob/9b8eaccc342f148ecd54a2fa1ed81b4aa285b011/research/dec09_minimum_evidence_requests/README.md). The [affine information-budget result](https://github.com/20171806011/EM-FloatFormer/blob/62df0cf7346c7e9501fd12804d4ae4ef90d1f108/research/dec09_information_budget_synthesis/README.md) identifies a minimum correction rank under a special physical-minimum restriction. No arbitrary nonlinear rank formula is inferred here.

Relevant antecedents include [Paull and Unger on incomplete sequential machines](https://doi.org/10.1109/TEC.1959.5222697), [bounded synthesis](https://finkbeiner.groups.cispa.de/publications/2007-bounded-synthesis/), [antichains for imperfect-information games](https://arxiv.org/abs/0706.2619), and [the performance-difference argument](https://people.eecs.berkeley.edu/~pabbeel/cs287-fa09/readings/KakadeLangford-icml2002.pdf). We do not claim priority for quotient minimization, closed covers, safety games, Bellman residuals or fractional coverings. The object tested here is the *joint phase-by-phase support family under explicit resource interfaces*. Its behavior can be quite different from separate minimum widths.

## 4. A sharp width law across two cuts

This extends the [one-lock experiment-cover case](https://github.com/20171806011/EM-FloatFormer/blob/113cc57906d64b3a366940d68512d8bff22c8eaf/research/causal-sufficiency-cover-core/README.md). A future decision is now made from a **second** register written online.

**Contract.** Let $r,s,d,N,q$ be positive integers. The old record is $(i,j)$ with row $i\in[r]$ and an arbitrary vector $j\in[s]^d$. At the first cut only a $K$-state register remains. The agent must announce $i$ exactly. Then the environment presents one challenge $u\in[d]$; all challenges are possible, including choices depending on the announced row. The agent updates the register from its current mode and $u$ to one of $N$ modes. The first register, announcement and challenge cannot be consulted again. No intermediate state may bypass this cut. The challenge presentation and both cuts are distinct phases.

A new bit $b$ can be either value independently of the old record. The public sensor addresses are row ports $A_1,\ldots,A_r$ and column ports $B_1,\ldots,B_s$. Only $A_i$ and $B_{j_u}$ return $b$; a miss returns a common erasure. At most $q$ reads, adaptive and with unpriced within-read-phase workspace, are allowed from the terminal mode; all refer to the same bit. Exact reporting of $b$ is required on every world. The target law and the full-history minimum read count can therefore be identical for every old record and challenge.

A terminal mode is sufficient exactly when a list of at most $q$ addresses covers every obligation assigned to that mode. Follow the all-erasure branch of any adaptive reader. A world missed by that entire list has the same transcript for both bit values, contradicting correctness. Conversely scan a list and return the first non-erasure. Early stopping can be padded; repeating addresses does not improve coverage.

**First, a general two-cut principle.** For an arbitrary mandatory initial tag with at most $r$ values and an allowed terminal action set for each $(h,u)$, fix a dictionary of $N$ terminal actions. Each early mode amounts to a tag and a vector in $[N]^d$. It covers all records with that tag whose allowed actions include the specified dictionary selection at every challenge. Conversely, any cover by these tagged vectors is an online implementation. Thus the exact minimum is the least tagged rectangle cover over common dictionaries. If any implementation exists, $rN^d$ modes always suffice. The actual machine uses only one coordinate; the early memory is paying for the alternatives **before** $u$ is known. This bound does not license free computation of the encoder or the update.

**Theorem 3.** If $q$ divides $s$, the following is the minimum early alphabet at late capacity $N$:
$$
K^*(N,q)=
\begin{cases}
r, & Nq\ge r,\\
+\infty, & Nq<\min(r,s),\\
a+(r-a)(s/q)^d,\quad a=Nq-s,& s\le Nq<r .
\end{cases}
$$
Single-read width is included. For fixed-size binary registers at any phase, convert a required positive cardinality $k$ to $\lceil\log_2 k\rceil$ bits, or impose capacities $K=2^{B_0}$ and $N=2^{B_1}$ in the feasibility formula. No unused bit patterns are assumed usable if an interface forbids them.

*Proof.* Different announced rows require distinct early modes. With $Nq\ge r$, group the row addresses in lists of size at most $q$ and retain only the row initially. Otherwise some row address is absent. Every column address must then occur, since the omitted row can request every column. Hence $s\le Nq$ is necessary and at most $a=Nq-s$ distinct rows are represented.

If $z$ rows are represented, each costs at least one early mode. For an omitted row, one early mode chooses at most $q$ column alternatives for each of $d$ challenges. Its compatible vectors therefore number at most $q^d$ out of $s^d$; that row requires at least $(s/q)^d$ modes. This gives $z+(r-z)(s/q)^d$, nonincreasing in $z$. For equality partition the columns into $s/q$ full lists and use all remaining slots for $a$ distinct row ports. A represented row stores just its row mode. For every other row store its row together with the $d$ column-group indices. After the challenge, send only the appropriate list address to the late register. These are simultaneous witnesses, not separate optimizations.

For $r=3,s=2,q=1$, capacity two forces exactly the two column ports, so every early mode is one full row/vector pair. This attains the general $rN^d$ upper bound. The least early width by itself is three, the least late width by itself is two, but the pair $(3,2)$ is impossible for every $d\ge1$. With $d=32$, one late bit forces **34** early bits rather than two. With two late bits, even though the storage has four patterns, just three are needed. With $q=2$ one terminal list of both columns works, so even the challenge can be forgotten after the first announcement.

### Nondivisible budgets: an exact menu problem, not just a ceiling

Suppose $s\le Nq<r$. For each of the $N$ lists let $C_l\subseteq[s]$ denote its distinct column addresses. Choose a menu with $|C_l|\le q$ and $\bigcup_l C_l=[s]$, allowing empty lists of columns. Write $a_C=Nq-\sum_l|C_l|$. Denote by $\kappa_d(C)$ the fewest product boxes $C_{l_1}\times\cdots\times C_{l_d}$ covering $[s]^d$. Then
$$
K^*(N,q)=\min_C\{a_C+(r-a_C)\kappa_d(C)\}.
$$
Indeed at most $a_C$ row ports occur. For each omitted row the exact remaining requirement is a cover by those product boxes; every such cover gives a valid update rule. Distinct row addresses can fill every spare slot since $Nq<r$; doing so never raises the early cost. This also covers $q>s$. The first two cases of Theorem 3 still apply without divisibility.

**Redundancy can beat packing.** For $(r,s,d,N,q)=(10,3,2,3,2)$, putting each column in one slot and using the other three for rows gives 31 early modes. Instead take *all three two-subsets* of the columns and no row addresses. Three diagonal boxes $C_l\times C_l$ cover all nine column pairs, and two cannot by area. The cost is **30**. Any other menu misses a pair of columns that are never together in one list. On the binary square formed by those two columns each box covers at most one point, so at least four boxes are needed per omitted row. No more than three rows can be represented. Thus 30 is optimal. Both 30 and 31 still round to five bits; this particular comparison concerns **states**, not an integer bit saving.

**Large challenge families.** For a fixed menu let $\tau^*(C)$ be the fractional cover number of its columns by the $C_l$. Standard fractional-cover tensorization yields
$$
(\tau^*)^d\le \kappa_d(C)\le
\left\lceil(1+d\ln s)(\tau^*)^d\right\rceil.
$$
For the lower bound take optimal dual packing weights on the columns and multiply them across coordinates. Every box has weight at most one and total weight is $(\tau^*)^d$. For the upper bound sample each coordinate of a random box from optimal primal weights divided by $\tau^*$. A given vector has probability at least $(\tau^*)^{-d}$ of being covered. At the displayed sample size, independent draws leave expected uncovered count at most $e^{-1}$. Hence a deterministic cover exists. For fixed $r,s,N,q$ in this regime the finite menu minimum has
$$
\log_2 K^*(N,q)=d\log_2\min_C\tau^*(C)+O(\log(d+1)).
$$
The lower side uses $r-a_C\ge1$; for the upper side use a minimizing menu. In the preceding example the three overlapping pairs give $\tau^*=3/2$ by equal half weights on each set and each point. Volume gives the same lower bound for every eligible menu. A disjoint two-group partition instead gives base two. The underlying product phenomenon is classical; see [McEliece and Posner](https://doi.org/10.1214/aoms/1177693169), [Lovász](https://www.sciencedirect.com/science/article/pii/0012365X75900588), and [Pemantle, Propp and Ullman](https://epubs.siam.org/doi/10.1137/0405011). The extra optimization here is over the terminal menu which simultaneously buys room for other row obligations.

## 5. Verification and limits

The Lean file uses depth measured from the end. It checks **30 theorems and six additional constructions** listed in `LEAN.txt`; no placeholder proofs or native decision oracle. The strongest statements are:

* `realization`, `down`, `start_iff`: simultaneous support viability, downward closure, initial encoder; `forced_quotient`: every residual range embeds into available memory iff a finite-horizon complete deterministic machine realizes the specified transitions on every listed state.
* `weighted_tight`, `bellman`, `simultaneous`, `zero_excess`: local nonnegative-weight equality conditions, full-depth conditional optimality, and simultaneous equality for all model-specific starting distributions. The latter is conditional on an explicit valid Bellman lower function, terminal reference, nonnegative weights and the support arena. It does not compute a POMDP posterior or certify that a particular experimental baseline is optimal.
* `compact`, `rectangles`, `width_region`, `exact_middle`, `one_bit_cliff`: tagged vectors and one-read integer budgets. `adapt_list` converts a general bounded binary target/erasure tree to and from a list requirement. `batch_lower`, `batch_region`, `batch_middle`, `one_more_read` give the slot-count inequality and the exact divisible case, with abstract slot type of size $q$. Use finite slots and the Boolean indicator of the row/column permission for the physical specialization.

The particular antichain implementation, examples, deterministic-coin argument, probabilistic interpretation of the input data, log/bit rounding, nondivisible *menu formula* and fractional asymptotics are written mathematics or independent finite checks, not claimed as end-to-end Lean proofs. The tests are finite synthetic cases only; no signal recordings, device energy or trained-network results are asserted.

`replay.py` uses Python standard library integers and rational arithmetic. The structural frontier agrees at all **18,432** tuples in 96 finite games at three horizons with exhaustive layer-table composition; taking the coordinatewise union of the viable tuples fails on 178 of 288 frontiers. The expected-risk audit checks **10,368** policy/model evaluations across 144 two-model examples with nonzero full-history risk. The two-cut audit checks **81** parameter instances, including 18 nondivisible cases, by retaining all attainable maximal success masks over complete reply branches, then solving exact tagged covers. It separately checks 3,375 tag-compatible old partitions at $d=2$ and 76,076 physical terminal dictionaries for the 30-versus-31 example. The large-$d$ illustration uses the theorem, not enumeration of that many records.

Reproduce in a clean folder using Lean 4.36.0 (611c117), mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and the corresponding library search path:

```bash
python3 -B replay.py | cmp - EXACT.json
lean --trust=0 -DwarningAsError=true -o Causal.olean Causal.lean > actual-axioms.txt
cmp actual-axioms.txt LEAN.txt
LEAN_PATH=".${LEAN_PATH:+:$LEAN_PATH}" leanchecker Causal
sha256sum -c SHA256SUMS
```
