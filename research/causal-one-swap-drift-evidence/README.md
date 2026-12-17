# After one unobserved swap: what makes a stale calibration useful?

**结论。** 旧接线图写入后，全机最多有一组端口互换，也可能完全没变。随后才指定任意三组，现场只准读两次。哪怕旧图完整，逐点复测的最优随机策略也只能保证 **3/4** 的选对率。若有独立采集的分组异动见证，误报与漏报率均为 $1/8$，七组端口上要对每个三元任务都保证 **7/8**，至少需要 **9 个可选分组**，同时必须保留全部 **7 比特**旧图。九个是可选项，不是读取次数。把别处的变化也算进来，或把旧日志换个时间戳，都不能冒充这份见证。

We solve the randomized two-read minimax problem for **every fixed bank of physical group sensors**. The exact answer depends on a fractional covering game on off-task changes. A bright-line bank-size threshold and the necessity of retaining the old wiring follow. This is a finite experiment, not evidence that such a sensor exists in a receiver.

## 1. One physical change, one late request

There are $m\ge3$ named channels, each with two ports. The old wiring is an arbitrary $x\in\{0,1\}^m$. After the cache is written, the wiring can change to $x\oplus e$, where $e=0$ or a single standard basis vector. It then stays fixed through the experiment. A triple $T$ of distinct channels is revealed **after** the write. All changes anywhere in the array are legal on every task. No distribution of changes, rarity, or promise that a change occurred is assumed.

Unless noted otherwise the cache contains the full old $x$. Take at most **two** binary calibration reads. They may repeat; the next command may depend on the previous outcome. Both kinds of command cost one read:

* **Local** at $i$: the current port bit $x_i\oplus e_i$, without noise. With the old bit known this tests whether site $i$ changed.
* **Group** $S$ from a fixed bank $\mathcal B\subseteq 2^{[m]}$: a separately acquired reading of whether the swap occurred in $S$, flipped with probability $\epsilon\in[0,1/2]$. This is a noisy parity of the **change events** (also their OR here), not a parity of old or current levels. Conditional on the physical change, errors are independent over genuine acquisitions and independent of the controller. A separately instrumented change monitor is an extra physical assumption. No mask can be intersected with $T$ for free. All menus remain visible and constant.

Finally choose one physical joint setting $u\in\{0,1\}^3$ on $T$. It is correct iff $u=(x\oplus e)_T$. For an immutable payload experiment use the same logical kernel as the [fixed-permutation calibration problem](https://github.com/20171806011/EM-FloatFormer/blob/d738009bb16d5db5be8aa5deec3f82a5f820f38c/research/causal-permutation-calibration-cache/README.md): one read of an independent fair bit $V$ through a binary symmetric channel, crossover $\eta$ for correct and $\eta+\gamma$ for incorrect, $0<\eta<\eta+\gamma<1/2$. Reporting the received bit is optimal even if the actual crossover is revealed afterwards. Hence for guaranteed setting success $s$, the corresponding worst optimal-report risk is $\eta+\gamma(1-s)$. The setting cannot change $V$. This last payload read is identical and extra in both comparisons.

Success is pointwise in $(x,e,T)$ and averaged over fresh physical noise and independent controller coins. The change is allowed after the write but cannot respond to the controller's hidden seed or probes. A shared read-only tape independent of the inputs and within-phase workspace are free, never a data-dependent tape pointer, timing channel or log. The cache counts **controller** information across the cut; the bank is a separately declared instrument, not free persistent bits the controller can write. Its only output is the specified current event measurement. A stale flag depending only on $x$ and unrelated randomness can always be simulated when $x$ is known. Repeating or reformatting an existing receipt creates no new information. Neither operation qualifies as a group read.

## 2. A geometric statistic of the installed bank

Fix $T$. Name the three possible swaps in $T$ **active** states. The **background** $O$ consists of no swap and all $m-3$ off-task swaps. Its $n=m-2$ physical states all require the same joint setting, but can differ on a group read. There are thus four required settings.

Use only groups with $|S\cap T|\in\{1,2\}$ when defining the statistic. Such a group splits the three active states into a pair and a singleton according to their ideal group bit. Define $D_S\subseteq O$ to be the background states giving the **pair's** bit. Explicitly,

* if $|S\cap T|=2$, $D_S$ consists of off-task swaps **in** $S$;
* if $|S\cap T|=1$, $D_S$ consists of no swap and off-task swaps **outside** $S$.

Define the least possible maximum contamination probability
$$
 \lambda_T=\min_\pi\max_{o\in O}\Pr_{S\sim\pi}(o\in D_S)
           =\max_\nu\min_S \nu(D_S). \tag{1}
$$
Here $\pi$ mixes the indicated groups and $\nu$ mixes background states. Put $\lambda_T=1$ if no indicated group exists. The equality is finite minimax. For completeness, let $K$ be the convex hull of the contamination indicator vectors. If $c<\min_{v\in K}\max_i v_i$, take a minimizer $v$ of $\sum_i(v_i-c)_+^2$ over $K$. The nonzero vector $w_i=(v_i-c)_+$ satisfies $w\cdot(u-v)\ge0$ for every $u\in K$ by the directional derivative. Normalize $w$ to unit sum: every indicator then has weight greater than $c$. Compactness as $c$ approaches the minimum gives the dual; the opposite inequality follows by averaging.

## 3. Exact minimax success for two reads

Write $\beta=1-\epsilon$, $h=1-2\epsilon$, $t=h\lambda_T$. With full old calibration the value is
$$
 \boxed{s_T^*=\max\left\{\frac34,\frac{\beta+2t}{1+3t}\right\}.} \tag{2}
$$
The all-task value is $\min_T s_T^*$: each task can be solved separately using the same old word. Strict improvement over two locals is equivalent to $t<4\beta-3$. In particular no bank helps if $\epsilon\ge1/4$.

**Achievability.** Query two random distinct task sites locally. On finding a change, identify it; otherwise default to no change (policy L). This gives success $2/3$ on each active state and 1 on each background state. Defaulting instead to the omitted site gives 1 on each active state and 0 on background. A $3:1$ mixture gives $3/4$ throughout.

For a group chosen from the first optimizer in (1), assign the pair to its ideal side and the singleton plus background to the other side. Read the group, then use a local test distinguishing the two settings on the reported side: test one of the pair, or the singleton. This succeeds with probability $\beta$ on each active state. On background $o$ it succeeds with probability $\beta-h\Pr(o\in D_S)$, at least $\beta-t$. Use this group strategy with probability $p=1/(1+3t)$, otherwise L. The active success and guaranteed background success coincide at the second term of (2). With no eligible group the local solution suffices. The choice of the second test is genuinely conditional.

**Converse.** Put prior mass 1 in total on background, distributed as the dual $\nu$ in (1), and mass $a\in[0,1]$ on each active state. Normalize by $1+3a$ at the end. Fix the controller tape. Map any never-correct setting to a candidate one, which can only increase success. Even an adaptive second binary read leaves only four leaves.

* If a required setting is missing, weighted success is at most $1+2a$. A first local read also gives this bound: a task-site test isolates one active state, leaving three classes on one branch with two leaves. An off-task test leaves all three active states on the same branch.
* Otherwise each setting occupies exactly one leaf. For a first group read, the label's first branch is necessary for success, no matter how the second read works. Each active state contributes at most $a\beta$, and the aggregate background at most $\beta$. If any active state has the wrong ideal branch, subtract at least $ha$. If all align, the first test must split the three active states as two and one: a constant active bit cannot fit three labels on a single side. The background leaf is on the singleton side. Its contribution is at most $\beta-h\nu(D_S)\le\beta-t$.

Thus for $a\ge\lambda_T$ the unnormalized upper bound on **every** tape is
$$
 \max\{1+2a,\ (1+3a)\beta-t\}.
$$
If $4\beta-3\le t$ choose $a=1$. Otherwise choose $a=(1-\beta+t)/(3\beta-2)$, which is at most 1 and at least $\lambda_T$ since $(1-\beta+t)-(3\beta-2)\lambda_T=(1-\beta)(1+\lambda_T)$. This equalizes the two terms. Averaging over tapes and normalizing yields (2). The prior is only a certificate on a worst-case game. No inference of a physical drift distribution was used.

**A small failure of single-flag reasoning.** For $m=4,T=\{1,2,3\}$ take groups $\{1,2,4\}$ and $\{3,4\}$. One contaminates only the off-task swap; the other only no swap. With either group alone $\lambda=1$; there is no gain over $3/4$. Together $\lambda=1/2$ and at $\epsilon=1/8$ they guarantee $13/17$. An exact pair such as $\{1,2\}$ would yield $7/8$. A flag that only certifies “somewhere changed” is constant on all three active states and adds nothing here. It would be a different game to promise that all swaps are inside the requested triple.

## 4. Sharp bank size and best possible incomplete bank

Assume $\epsilon<1/4$. Equality $s_T^*=\beta$ is equivalent to $\lambda_T=0$. For a finite bank this requires an empty $D_S$. Because no swap is possible, this means **exactly a two-element subset of $T$**. A large group that happens to cover the right two task sites fails this test if even one off-task site is included. The two-read architecture cannot repair that defect while retaining optimum success, even with arbitrary feedback, repeated noisy queries and fresh independent coins.

The graph of absent two-element groups must therefore be triangle-free. The minimum number of installed groups to attain $\beta$ on every triple is
$$
 \boxed{\binom m2-\left\lfloor m^2/4\right\rfloor.} \tag{3}
$$
To see the bound directly, let $A$ be the neighbors of a maximum-degree vertex in the missing-pair graph, $|A|=d$. They are independent, so their degree sum is at most the degree sum outside $A$, itself at most $(m-d)d$. Hence the missing edge count is at most $(m-d)d\le m^2/4$. Install all pairs **within** each of two parts as equal as possible. Every triple contains such a pair and all cross-part pairs may be omitted. The counting argument is the elementary triangle-free extremal bound; non-pair groups cannot lower (3).

If even one task lacks a pair, each eligible $D_S$ there is nonempty. Uniform background gives $\lambda_T\ge1/n$, $n=m-2$. Consequently the best possible all-task value among banks failing the pair condition is exactly
$$
 \max\left\{\frac34,\frac{n\beta+2h}{n+3h}\right\}. \tag{4}
$$
Indeed the second term of (2) decreases with $t$ here. Pick one exceptional triple and allow **all** groups except its three pairs. For each off-task site, a prohibited pair enlarged by just that site contaminates only its swap. The full-array complement of that pair contaminates only no swap. Uniform mixing attains $1/n$. Every other triple contains an allowed pair. Formula (4) is not asserted attainable for a given smaller hardware budget; it is an envelope over all incomplete banks. For $m=7,\epsilon=1/8$ it equals $47/58$ versus $7/8$ with full coverage.

## 5. How much of the old record is indispensable?

Still take $\epsilon<1/4$. Suppose an encoder may inspect the entire old word but only one of $M$ cache labels survives. Even with arbitrary shared coins and the best bank, attaining $\beta$ uniformly requires **$M\ge 2^m$**, and full storage with (3) suffices.

Fix $x,T$ and restrict nature to the four equally weighted states no change and the three in-task swaps. Even if $x$ were given in full, no fixed tape could exceed $\beta$ averaged over those states: apply the four-leaf argument with unit weights and zero contamination penalty. Thus any uniformly optimal randomized controller saturates this bound for every $x,T$ on every positive-mass deterministic policy. Although the random seed may be continuous, finite inputs, menus, outputs and horizons induce a finite mixture of deterministic tables. The same taped table must work simultaneously for all $x,T$.

For a fixed label and task that table has at most four output settings. If it lacks any of
$$
 x_T\oplus\{000,001,010,100\},
$$
its four-state average is at most $3/4<\beta$. The requisite four settings uniquely determine $x_T$ by coordinatewise majority. Two old words sharing a label therefore agree on every triple, hence everywhere. This proof concerns the setting **before** the payload read and treats a group monitor as an event sensor, never a hidden extra copy of $x$.

The [separate acquisition appendix](OLD_READS.md) gives the exact value when at most $d$ distinct old local readings are available and their results can be retained. It does **not** identify $d$ readings with $d$ bits of unrestricted compression. In particular, at $m=7,\epsilon=1/8$, six old readings guarantee $45/56$, seven give $7/8$. In the fixed-wiring model with seven groups, six adaptive old reads, four cached bits and two later reads could be exact. That earlier conclusion cannot be transferred through the unobserved change.

## 6. Scope, checks and prior results

* The [fixed-action cache](https://github.com/20171806011/EM-FloatFormer/blob/d738009bb16d5db5be8aa5deec3f82a5f820f38c/research/causal-permutation-calibration-cache/README.md) has no change after the write. [In-place calibration memory](https://github.com/20171806011/EM-FloatFormer/blob/4c66c447c1d98df2faf86d8729f1631ffdb53a39/research/in-place-calibration-memory/README.md) applies **known** successive reference translations with or without replay. Here the change is not supplied as a command.
* [M8 staleness](https://github.com/20171806011/EM-FloatFormer/blob/249a929fab1d94d383e7375335c57481d22fc294/research/dec09_m8_staleness_witness/README.md) distinguishes current versus historical checks under cancelling clock shifts; [M8 lifetime intervention](https://github.com/20171806011/EM-FloatFormer/blob/3ef5400b12d721094364edd146a003c9f1619509/research/dec09_m8_lifetime_intervention/README.md) separates true lifetime from shared-old agreement. [Noisy old polarity receipts](https://github.com/20171806011/EM-FloatFormer/blob/aed2af6d6cce4bea4f52ee30a5d3176e7b5c36c7/research/noisy-polarity-receipt-choice/README.md) concern relative values in a static graph. Here the key nuisance is the distinct off-task event states with a **common required payload setting**. These are synthetic laws, not physical qualification of a sensor, measured resource savings or a priority claim.

Run `bash verify.sh --cpu` to check hashes and exact CPU output. `bash verify.sh` also recompiles all modules at trust zero with warnings as errors, checks the standard axiom whitelist and matches [LEAN.txt](LEAN.txt) after module replays. `bash verify.sh --fresh` additionally rechecks the entire import closure. Requires Python 3.12 standard library, Lean 4.36.0 at 611c117 and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Set `M2_TOOLS` to the prepared directory containing `lean-4.36.0-linux` and `mathlib4` or use `PATH` and `LEAN_PATH`. No automatic installation.

| File | Exact scope |
|---|---|
| [FirstRead.lean](FirstRead.lean) | Four-label, two-bit transcript laws, missing-class loss, bijective routing, first-query weighted upper bounds, physical background mixture. A class row may aggregate all its background states. |
| [Risk.lean](Risk.lean) | Matching mixture algebra, common dual weights, arbitrary finite tape converse under the split premises, optimum and strict-improvement thresholds. |
| [Bank.lean](Bank.lean) | Balanced split forces a pair, a local second test separates the two classes on a branch, missing-pair uniform charge, local premise, triangle-free count from the absent-pair relation and directed edge count. |
| [Memory.lean](Memory.lean) | Four distinct settings, unique center, missing-class and per-tape internal bounds, saturation and injectivity for arbitrary finite tape, task family covering all coordinates and the stated first-read laws. |
| [oracle.py](oracle.py) / [EXACT.json](EXACT.json) | Exact rational primal/dual certificates and independent optimization over physical first queries, both second branches and all final settings at six noise levels. All contamination families through five sites plus a six-site game with $\lambda=2/5$; 26,624,016 ordered adaptive query trees represented by branch factorization. Physical menus are enlarged to the maximal bank preserving each family for the upper check; every usable individual group route is checked for the lower substitution. All 65,536 four-site banks classified for each triple, all pair-bank subsets through six sites counted, all 4,096 decoder tables checked for center multiplicity. |

There are 26 named checked theorems. The reduction from hardware semantics to transcript laws, finite game duality, explicit bank constructions, combination of the component proofs, payload interpretation, acquisition appendix and Python code are **not** one end-to-end Lean formalization.
