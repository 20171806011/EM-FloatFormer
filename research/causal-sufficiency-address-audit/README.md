# The value of a rewritable bit in a sequential evidence audit

**Exact finite result.** Three old calibrations induce the same fair law
for the future answer. Four consecutive evidence requests must be correct to
reveal it. A single initially blank bit, locked after the first request,
allows a worst-case complete retrieval probability of **1/17**. Allowing
that same bit to be rewritten raises the optimum to **1/12**. Both numbers
are optima over stochastic controllers, not just examples of particular
policies. The corresponding optimal worst-case answer errors are **8/17**
and **11/24**, an absolute improvement of **5/408**, not a large absolute
increase in accuracy.

The governing object is a family of *paths of visible cells*. On one fixed
diagram of paths, the exact price is the largest sum of conditional
entropies under **one common prior**, not one worst prior per round.
The proof below gives a reliability region, an inverse construction, and
a resource-constrained graph formulation. This is not a theorem for
arbitrary stochastic interactions.

## 1. Information and resource contract

There is a finite nonempty set of addresses I, with k elements. The old
history H identifies the correct address i. After lock, the candidate has
only a prescribed initial cell g(i), possibly constant. Independently, a
fair bit V is drawn. Its law, the number T of required requests, all
public rules, and the question “what is V?” are identical across i.
Nature fixes i **before** any random draws by the controller.

At each live stage the controller sees its current cell y and the public
stage number. Its stochastic row draws a pair (requested address j, next
cell z). On a miss the process ends with failure, without any observation
of V. On a match it continues at z, or at the last check returns V. For
clarity, a correct nonfinal check emits a bare continue signal; a miss
emits an absorbing rejection. No failed check can be retried. All
surviving checks concern the same address. The policy may also abort.
The public stage signal is a fixed, data-independent clock; a private
counter implementing it must be charged if the clock is not supplied.

The finite predicate E(t,y,j,z) specifies permitted commands. It is known
before the draw. Every command in a row's support must be legal, even on
a miss; abort and final guessing are included in the contract. There is
no other store: a previous choice, a seed, a receipt containing an
address, a program counter carrying data, a cache tag, or scratch carried
across stages must be encoded in y. Coins for each visit are fresh,
independent conditional on the visible state. An uncounted common tape
would give a different answer. Transient information within one command
is allowed. No arbitrary amount of old data is allowed to resurface when
a correct address happens to be drawn.

Time in the code counts down. With n=t+1 checks left, the row is
P_t(y,j,z), nonnegative and summing to at most one over j,z. Missing mass
is abort. The complete-hit probability is exactly

$$
 h_0(i,y)=1,\qquad h_{t+1}(i,y)=\sum_z P_t(y,i,z)h_t(i,z).
$$

The bit is disclosed only on a complete hit. All failure transcripts,
including termination time, are independent of V conditional on i.
Reading V on success and guessing on failure therefore gives optimal
error $(1-h_T(i,g(i)))/2$ for each i, simultaneously.

**Hard resources.** For a given budget, one may supply a finite product
graph: the persistent state alphabet has size at most $2^{B_p}$; any
extra readable counters or seeds count in that alphabet unless explicitly
provided as external observations. An edge can specify the number of
physical reads, work-space peak, compute units, write debits, latency and
energy. Cap peak space per edge and bound sums of the other nonnegative
debits on every realized branch, including terminal costs. This can be
implemented by deleting over-budget edges of a graph with *visible,
accounted* residual counters. A change of at most W stored bits per
transition, for example, is an edge restriction by Hamming distance.
A wall-clock or joule entry must be supplied by a physical cost model;
it is not entailed by an entropy or an operation count. Simultaneous
hard budgets are not scalarized.

The theorem assumes any distribution over the permitted alternatives in
a row is implementable within its declared budget. This is an abstract
stochastic primitive. Finite-precision sampling, circuit-size constraints
on the table, a hidden resource meter correlated with old history, and
nonlocal constraints on different rows are not automatically compiled by
this graph. In particular an *unobservable* budget must not be turned into
a free state variable. In the binary example only the stage and one bit
are visible; no varying usage counter is needed. The comparison changes
write permission, not bit capacity or number of possible checks.

## 2. Exact causal deficiency and the order of optimization

A legal route diagram assigns to every i one successful path through E,
starting at g(i). Write $C_t(i)$ for its visible cell immediately before
the corresponding check. A terminal successor need only be legal. The
diagram is an offline certificate, **not** an extra input to the agent.
Let $\mathcal D$ be the finite set of such diagrams. All logarithms below
are natural. For a probability vector w on I put

$$
 F_C(w)=\sum_t H_w(I\mid C_t)
 =\sum_t\left[\sum_y m_{ty}\log m_{ty}-\sum_i w_i\log w_i\right],
 \qquad m_{ty}=\sum_{i:C_t(i)=y}w_i,
$$

with $0\log 0=0$. The letter I inside an entropy denotes the random
address.

**Theorem (scalar, Lean-checked).** If the diagram set is nonempty,

$$
 S^*=\max_{P\text{ allowed}}\min_i h_T(i,g(i))
 =\exp\left[-\min_{C\in\mathcal D}\max_w F_C(w)\right].
$$

There is a single full-history rule choosing the path for the known i,
so the full-history benchmark has zero error simultaneously for all i.
It uses the same physical checks, not an oracle for V. Thus for this
experiment family the proposed deficiency
$\inf_P\sup_i(R_i(P)-R_i^*(H))$ is exactly $(1-S^*)/2$. For an empty
diagram set the candidate hit guarantee is zero; the comparison to a
zero-error reference then needs a separate feasibility check. In general
one cannot assume a per-environment oracle is simultaneously realizable:
even uncompressed history incurs minimax regret 1/2 if two indistinguishable
environments ask for opposite constant bits and each comparator is told
which environment holds.

**Proof and construction.**

1. At a live row fix the proposed address j. Its probability mass can
   be placed entirely on a supported successor maximizing continuation
   for true address j. This is because all other true addresses terminate
   on this action. Sweeping backward cannot lower any address's complete
   hit. Equivalently, follow the supported best continuation separately
   along each true address and upper-bound its hit by the product of the
   original row masses for that address. Different addresses sharing a
   row use **different required commands**, not competing choices of
   successor for the same command. This is where the special dynamics
   matter.
2. On the resulting diagram let $p_{ti}$ be the mass given to address i
   in its row. Then $\sum_{i:C_t(i)=y}p_{ti}\le1$ for every row.
   Conversely any such nonnegative masses define one implementable
   controller: from row y sample an address with those masses, then
   take that address's assigned successor. Put leftover mass on abort.
   This never requires knowing i before sampling. The hit on address i
   is $\prod_t p_{ti}$. These two implications are
   **kernel_to_diagram** and **diagram_to_kernel**.
3. For every w the log-sum inequality in each row gives
   $\sum_i w_i\log(\prod_t p_{ti})\le-F_C(w)$. This bounds any
   common positive guarantee from above. Zero guarantees are immediate.
4. Take a maximizing w, which exists by compactness and continuity.
   Each row with positive mass uses $p_{ti}=w_i/m_{t,C_t(i)}$.
   To see that this works even with zeros, extend F homogeneously to
   nonnegative weights. Maximality gives
   $F_C(w+s e_i)-F_C(w)\le sF_C(w)$ for every $s>0$.
   If $w_i=0$ but i shares a positive row of mass m, its gain on that
   row is at least $s(\log m-\log s)$, and other gains are nonnegative,
   a contradiction as s decreases to zero. Hence zero-weight addresses
   share **no** used row with the support. For $w_i>0$, dividing by s
   and taking the right limit gives
   $\sum_t\log(m_{t,C_t(i)}/w_i)\le F_C(w)$, precisely the required
   guarantee. Repeat on the remaining face of the simplex; its maximum
   cannot increase. Each iteration removes a nonempty support. The
   resulting rows fit together without testing the hidden address.
   These steps are **active_or_disjoint**, **active_score** and
   **realize_face**. Finally choose the diagram of least optimal cost.

The minimization selects a feasible *wiring* of successful routes; only
then does the prior challenge it. It need not be computationally cheap
to optimize arbitrary graphs. No enumeration of stochastic policies or
unpriced memory of an entire deterministic plan is used.

**Individual reliability region (written corollary).** For targets
$0<s_i\le1$, one policy achieves $h_T(i,g(i))\ge s_i$ for every i iff

$$
 \exists C\in\mathcal D\quad\forall w\in\Delta(I):\qquad
 \sum_i w_i\log(1/s_i)\ \ge\ F_C(w).
$$

For fixed C the downward set of attainable log guarantees is convex
by concavity of log and closed by compactness of the row polytopes
(apply the continuous product inequalities to a convergent subsequence).
If the requested vector is outside, finite-dimensional strict separation
yields a nonnegative normal by downward closure. Normalize it to w.
The support function is exactly $-F_C(w)$: the upper bound is step 3,
and conditional weights attain the supremum, using arbitrarily small
uniform smoothing for zero-weight entries. This contradicts the stated
inequalities. Steps 1 and 2 transfer this characterization to the
controller. The union over diagrams need not be replaced by a convex
hull. Zero targets can be omitted as obligations, retaining legality
of every command in all worlds.

## 3. Sharp calculations

### A frozen partition and a two-round resource solver

Suppose the first cell is constant, and each of the next L checks sees
the same partition of addresses with nonempty block sizes $n_y$.
Then the exact optimal hit probability is

$$
 1/D,\qquad D=\sum_y n_y^{L+1}.
$$

Use weights $w_i=n_{y(i)}^L/D$ on the first draw and sample uniformly
within each subsequent block. Every address attains $1/D$; those are
also the conditional probabilities for w, so the entropy converse is
tight. This is **fixed_bill**. A stochastic first write to a locked
register does not evade the result because of the pruning step.

For two rounds, each address i has a set of admissible second cells:
keep a cell if the initial command can reach it and it can finish on i.
The minimum D is the least sum of squared loads of a legal assignment.
Compute it by integer min-cost flow: one unit per address; zero-cost arcs
to permitted cells; from each cell to the sink unit slots of costs
$1,3,5,\ldots,2k-1$. The cheapest j slots cost exactly $j^2$;
integrality follows from the integral network flow formulation. Empty
eligibility means zero guaranteed hit. This gives an algorithm rather
than a policy search.

For an independently specified coarse read y=f(i) delivered on a
successful first check, and K writable labels available per y, balance
each fiber independently. If $n_y=a_y K+r_y$, $0\le r_y<K$, the bill is

$$
 D=\sum_y ((K-r_y)a_y^2+r_y(a_y+1)^2).
$$

For eight addresses and a one-bit register, a blank, a 4+4 read and a
1+7 read cost 32, 16 and 26 respectively. The two coarse reads use the
same number of symbols; their substitution value is different. Here the
read is a charged physical output, not a new uncounted register. It is
fixed before the game, not chosen by the agent as a scratch channel.

### When can moving the groups attain the volume bound?

For a fixed diagram write $n_{ti}=|C_t^{-1}(C_t(i))|$. The uniform prior
in the converse gives the checked inequality **uniform_volume**

$$
 s^k\prod_{t,i}n_{ti}\le1.
$$

For positive s equality requires every address's hit to be equal to s
and all used row probabilities to be uniform (equality in the log-sum
inequality). Conversely uniform rows attain equality if all per-address
size products agree.

Consider an initial common cell and L further checks with unrestricted
rewriting into K labels each time, $1\le K\le k$. Write $k=aK+r$,
$0\le r<K$, and $b=(a+1)r$. **Written general period criterion:**

$$
 S^*\le\frac{1}{k\,[a^{k-b}(a+1)^b]^{L/k}},\qquad
 \text{equality iff } k\mid Lb .
$$

Indeed, $x\log x$ is strictly convex on nonnegative x with the continuous
extension at zero. Shifting one element from a block at least two larger
to a smaller block strictly decreases the sum. At the best volume each
layer therefore has r blocks of size $a+1$ and the rest of size a.
Exactly b addresses per layer are in a large block. Equal products
require each address to have the same number $Lb/k$ of large memberships.
Conversely, take b consecutive addresses cyclically from a list repeating
all k, advancing the start by b each layer. Split those b addresses
into large blocks and the remainder into small blocks. Divisibility
gives equal counts. After a correct guess, its chosen successor label
can be the group of that *guess* at the next stage. This realizes the
schedule with no previous address tape. Nondivisibility prohibits
equality by attainment of the finite maximum; it does not give an exact
closed form for every nondivisible horizon.

**Checked example.** For k=3, K=2, L=3 the singleton rotates through all
three addresses. The initial chance is 1/3; each address is then alone
once and paired twice. This gives $1/(3\cdot2^2)=1/12$. With a latched
partition the bill is instead $2^4+1^4=17$. The full-controller optima
and error conversions are **three_dynamic**, **three_latched** and
**three_risks**. In the independent replay, 216 of 512 labelled diagrams
attain the best *volume*; only 48 also balance the individual products.
Volume alone cannot decide the optimum of a given diagram.

### A missing seed changes the order of the answer

With no retained state and no extra reply beyond continuation, the
optimum is $k^{-T}$ by the frozen formula. A common random tape preserved
across stages can choose one uniform address and repeat it, attaining
$1/k$; no better is possible because of the first draw. This relaxed
mixture of deterministic plans is not available with fresh independent
coins and no memory. A separate rule for each hidden i instead attains
one, but reverses the minimax quantifiers. The example concerns a hard
retrieval audit, not expected waiting time to the first successful guess.

## 4. Context and limits

* The repository's [cover core](https://github.com/20171806011/EM-FloatFormer/blob/113cc57906d64b3a366940d68512d8bff22c8eaf/research/causal-sufficiency-cover-core/README.md)
  permits retries after erasure. Its [minimum evidence problem](https://github.com/20171806011/EM-FloatFormer/blob/9b8eaccc342f148ecd54a2fa1ed81b4aa285b011/research/dec09_minimum_evidence_requests/README.md)
  scores exact prospective sets. Here a miss ends the episode, commands
  must stay coordinated, and the guarantee is approximate. The earlier
  [writer comparison](https://github.com/20171806011/EM-FloatFormer/blob/3063716b535dd851e1918aecc3c710d92f679edb/research/dec09_dynamic_experiment_comparison/README.md)
  separates deterministic and randomized writers; **both** controllers
  here can randomize.
* [Blackwell (1953)](https://doi.org/10.1214/aoms/1177729032) and
  [Le Cam (1964)](https://doi.org/10.1214/aoms/1177700372) concern
  comparison and approximate sufficiency of experiments. The quantity
  here is a specified decision regret in a constrained sequential game,
  not a claim to equal unrestricted Le Cam deficiency.
* The fixed-diagram entropy step is related to
  [Grünwald and Dawid (2004)](https://arxiv.org/abs/math/0410076)
  and [Farnia and Tse (2016)](https://proceedings.neurips.cc/paper_files/paper/2016/file/7b1ce3d73b70f1a7246e7b76a35fb552-Paper.pdf)
  on minimax loss and entropy. The distinction between fresh and
  persistent randomization is consonant with
  [Piccione and Rubinstein (1997)](https://doi.org/10.1006/game.1997.0536)
  and [Yüksel and Saldi (2017)](https://arxiv.org/abs/1609.07685)
  on imperfect recall and nonclassical control. No priority claim.
* The success-only graph is essential. If two different true addresses
  can benefit from the same proposed command but need incompatible
  successors, the pruning proof no longer applies. If valid replies carry
  uncontrolled stochastic information, a single successful route per
  address need not be valid. This is a finite structural building block,
  not a universal theorem about all physical processes or a hardware
  measurement.

## 5. Reproduction and exact boundary of verification

Built with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
From this directory with Lean, leanchecker and built Mathlib dependencies
on the environment's paths (e.g. the paths supplied by a matching
Mathlib project's lake env):

~~~sh
bash verify.sh > LEAN.replay.txt
diff -u LEAN.txt LEAN.replay.txt
python3 replay.py > EXACT.replay.json
diff -u EXACT.json EXACT.replay.json
sha256sum -c SHA256SUMS
~~~

The four modules contain **49 checked declarations**. LEAN.txt records
the exact compiler and checker invocations and all theorem axiom
reports; only propext, Classical.choice and Quot.sound or subsets appear.
The scalar duality includes the passage from stochastic kernels to
diagrams and back, the empty case, and the risk transform for the
defined loss. The reduction from the fair-bit narrative to this loss,
the per-address log-region separation proof, resource accounting
examples, min-cost flow interpretation, general period/equality
criterion and common-tape comparison are written arguments, not
independent Lean formalizations. The three-address optima themselves
are proved directly over the two controller graphs. The Python 3.12
replay uses integers and fractions, including 2,924 restricted menus,
22,964 two-round assignments, all 512 three-address diagrams and 528
cyclic constructions for k through 32. A finite replay is not a proof
for unbounded k.
