# Calibration before the task: when adaptive reads finally save memory

**先校准，后提问。** 七组端口各有一个未知但固定的接线方向。任务揭晓前可以校准六次，只留一份缓存。随后指明任意三组端口，允许再校准两次，然后只能做一次取证。若前后两阶段都允许根据读数选择下一测点，**4 比特**足够且必要；任一阶段把测点预先固定，就必须保留 **5 比特**。多保留的不是答案，而是今后怎样取得答案的校准信息。这一差距在明确的正噪声区间内仍然成立。

A **single fixed permutation** acts on the hardware labels throughout. With a full calibration transcript there is no worst-case adaptive query saving in the noiseless group model. With a compressed transcript, even two later binary reads can save an unbounded number of cache bits over two fixed reads. The extra power requires a nonlinear cache. The late target is immutable; the gain does not come from letting an action redefine success.

## 1. What the uncompressed group model actually says

Let a finite group $G$ act on fiducial labels $F$ and payload settings $A$. Nature fixes $g\in G$ before any controller coins. A calibration command names an allowed reference $s\in F_0\subseteq F$ and returns **the labeled image** $g s$. The menu $F_0$ is known, constant, and may be smaller than the output alphabet $F$. Training a new interface, reading an inverse image, or querying a product of fiducials is not allowed. After a pre-calibration phase, one task $t\in T$ is announced. Task $t$ requires the unique physical setting $g a_t$ for its known reference $a_t$. A nonempty task class and finite sets are understood. In particular an unordered collection of available experiment laws is not a command register.

For $S\subseteq F_0$ let $G_{(S)}$ be its **pointwise** stabilizer, and put $H_T=\bigcap_t G_{a_t}$. A set of pre-reads suffices with no later calibration iff $G_{(S)}\le H_T$. Thus the fewest worst-case pre-reads, even sequential and adaptive, is
$$
 b(F_0,T)=\min\{|S|: S\subseteq F_0,\ G_{(S)}\le H_T\}.
$$
An empty minimum means impossible. With enough pre-reads the exact number of labels needed across the task boundary is $[G:H_T]$: store the vector $(g a_t)_{t\in T}$ or its index, not necessarily $g$. Indeed two elements have identical target vectors iff $g^{-1}h\in H_T$. A label collision between distinct vectors fails on a distinguishing task. If all calibration is postponed until $t$ is known the worst read count becomes $\max_t b(F_0,\{t\})$. For the symmetric group on $m$ points, with all point references and tasks, these counts are $m-1$ and $1$, respectively, and the pre-only cache has $m!$ labels for $m\ge2$.

**Two-phase identity-path criterion.** Allow a pre-budget $d$, a post-budget $q$, and full retention of the pre-transcript. Exact worst-case feasibility is equivalent to
$$
 \exists S\subseteq F_0,\ |S|\le d,\qquad
 \forall t\ \exists U_t\subseteq F_0,\ |U_t|\le q:
 \quad G_{(S\cup U_t)}\le G_{a_t}. \tag{1}
$$
Take the path of an arbitrary adaptive pre-tree under $g=1$. Its queries give $S$. Take the corresponding post-path under the same identity for each task. Every element fixing both lists supplies identical answers along both paths by induction, so must give the identity's target. Conversely, if $g,h$ agree on both lists then $h^{-1}g$ fixes those references, hence the desired setting. Read the two fixed lists and use any group element consistent with the receipts. The construction is simultaneous for all $g$. Within one phase repeated queries do not help. With no fiducials only the empty list is available. This proof requires neither a faithful action nor normalization of the task stabilizer.

The necessity direction survives a cache bound, but the sufficiency construction carries an entire transcript. Within a known remaining coset $g_0 H$ the same argument applies to $H$ after removing $g_0$ from each labeled observation and target. Consequently a cache whose cells are cosets cannot gain post-read adaptivity for an exact task on those cells. The next result shows why replacing a general cache by that kind of quotient can lose information efficiency.

## 2. A physical action with one noisy bit of evidence

There are $m\ge3$ channels, each with two named ports. The one unknown permutation is
$$
 g_x:(i,b)\longmapsto (i,b\oplus x_i),\qquad x\in\{0,1\}^m.
$$
It acts componentwise on simultaneous settings. No channel index moves, but the useful port within each pair can move independently. A fiducial at $i$ injects a known reference at logical port zero and reports its physical port bit $x_i$, possibly flipped with probability $\epsilon$. A command chooses **one** channel, not an arbitrary parity or subset test. Ports do not drift between calibration and payload.

1. Take at most $d$ fiducials; the task is not yet visible. Retain **only one of $M$ labels**. All past readings, routes, commands and pre-workspace are lost. The label cannot encode extra data in timing.
2. An arbitrary unordered triple $t=\{i,j,k\}$ is revealed, written $i<j<k$. Take at most $q$ more fiducials. They may address **any** channel. A fixed post-list can depend on both the label and the task, not on intermediate post-read outcomes. An adaptive list can use earlier outcomes of its own phase. Pre-lists have the same distinction but never see $t$. The public dates, tables and within-phase workspace are free. The memory claim concerns the persistence cut, not peak scratch or installed program size.
3. Choose one setting $u\in\{0,1\}^3$ on the named channels. The base receiver in logical coordinates returns one noisy copy $Y$ of a fresh immutable fair bit $V$. Its crossover is $\eta$ at logical $000$ and $\eta+\gamma$ at each other setting. Fixed rewiring means the actual logical command is $u\oplus x_t$. Assume $0<\eta<\eta+\gamma<1/2$. Report $V$ after this one read. There is no retry.

The plant, channel menu and truth remain the same in all comparisons. The eight payload choices always give one better and seven worse binary experiments. Each reading has a fair marginal and full support. Even a terminal decoder told $x$ cannot lower the error below the crossover of the chosen setting: a fair input to this channel has posterior $P(V=Y\mid Y)=1-w$ at crossover $w$. Reporting $Y$ attains that bound without $x$. Thus excess over the wiring-informed optimum $\eta$ is precisely $\gamma$ times the wrong-setting probability under an optimal report. Neither a change in target nor a visible failure flag is used. An old cache can be reused with fresh independent $V$ and the same wiring; the results are for a single arbitrary late request, not accumulation of a calibration log across requests.

## 3. Exact clean-cache frontier

Take $\epsilon=0$ and require zero excess for every $x,t$. Write $r=\lfloor\log_2(m+1)\rfloor$. For $0\le d\le m$ and $0\le q\le3$, the following is the least number of **whole persistent bits**; the table holds with either deterministic controllers or an independent shared tape. Costs round once, not per field.

| Late reads | Pre-reads and adaptivity | Minimum bits |
|---|---|---:|
| $q\le2$ | $d<m-q$ | impossible |
| 0 | $d=m$ | $m$ |
| 1 | $d\ge m-1$ | $m-1$ |
| 2 | $d=m-2$, or the post-list is fixed | $m-2$ when feasible |
| 2 | $d=m-1$, fixed pre-list | $m-2$ |
| 2 | $d=m-1$, adaptive in **both** phases | $m-r$ |
| 2 | $d=m$, adaptive post-list, either pre-rule | $m-r$ |
| 3 | any pre-rule or budget | 0 |

For $m=2^r-1$ the optimal **label counts** are exactly two to the displayed powers. That is also true in the non-improved rows for every $m$. Elsewhere the improved label count is bounded between $\lceil2^m/(m+1)\rceil$ and $2^{m-r}$; we make no exact non-power-of-two label claim there. For example at $m=7,q=2$, five pre-reads need 32 labels even with both phases adaptive; six pre-reads reduce that to 16 **only** with both adaptive; seven pre-reads need only post-adaptivity for 16. A linear sketch always needs at least 32 labels at $q=2$. The number of fiducial addresses and possible triples grows with $m$; each receipt is binary and the late payload menu always has eight settings.

### Lower bounds

Fix all coins for a clean exact machine. There are only finitely many $(x,t)$, so exactness almost surely permits a single simultaneous deterministic realization. A complete pre-path fixes at most $d$ distinct coordinates. It leaves a full subcube on the others: changing unread coordinates does not change the adaptive path. If more than $q$ are free, request a triple containing $q+1$ of them. It requires at least $2^{q+1}$ different settings but the post-tree has at most $2^q$ leaves. Conversely reading and storing any $m-q$ bits and fetching the missing requested bits attains $m-q$ stored bits when feasible for $q\le2$. With $q=3$ just calibrate the requested triple.

For a label cell $C$, the trace on every triple has cardinality at most $2^q$. For $q=0$ this forces one word. For $q=1$ any three distinct words can be distinguished on at most two coordinates: split on a differing bit, then split the remaining pair. Extend to a triple. Thus $|C|\le2$.

For $q=2$ there are three useful tests:

* **Saturated pair.** If all four patterns occur on coordinates $i,j$, then for any $k$ the triple $(i,j,k)$ has at most four patterns. Each pair value fixes every other bit. Hence $|C|\le4$.
* **No saturated pair.** Let $D(C)$ be the coordinates varying on $C$. Then $|C|\le |D(C)|+1\le m+1$. Indeed split on any varying $i$. The two nonempty children have disjoint varying-coordinate sets since an overlap would saturate a pair with $i$. Neither child varies at $i$. Induction proves the claim. This is the dimension-one case of the classical trace bound.
* **Fixed late list.** Choose a pair with the most patterns on $C$. Every triple containing it is determined by some preselected pair, possibly outside the triple. Therefore it has no more patterns than the maximizing pair and again each pair value fixes the whole word. Thus $|C|\le4$, even allowing the pair to depend on the task and the cache label. Shorter lists can be padded. A coset of a subgroup of the swap group, in particular each fiber of a linear sketch, obeys the same bound even for adaptive late reads by (1) on that coset.

At $d=m-2$ every nonempty cell contains a full two-dimensional face from a pre-path and therefore saturates a pair. At $d=m-1$ with a fixed pre-list, every cell is a union of edges parallel to a common omitted coordinate. Two distinct parallel edges give a saturated pair by picking a second coordinate on which they differ. One edge is already small. These give the two extra rows of the table. The unrestricted adaptive cap $m+1$ gives $m-\lfloor\log_2(m+1)\rfloor$ whole bits by counting.

### Upper bound: compress to translated chains, not cosets

First let $m=2^r-1$. Use physical positions $1,\ldots,m$. For $0\le j\le m$, let $P_j$ be $j$ initial ones followed by zeros. Identify integers through $m$ with their $r$-bit binary words and form the linear syndrome
$$
 \sigma(x)=\bigoplus_{i:x_i=1} \big(i\oplus(i-1)\big).
$$
Telescoping gives $\sigma(P_j)=j$. Hence
$$
 j=\sigma(x),\qquad c=x\oplus P_j,\qquad \sigma(c)=0
$$
is a bijection from the cube to $\ker\sigma\times\{0,\ldots,m\}$. Store only the **index of $c$** among $2^{m-r}$ centers, not the $m$-bit vector itself and not $j$. The cells $c\oplus\{P_0,\ldots,P_m\}$ are translated chains. This is the binary Hamming tiling after an invertible difference map, not a new error-correcting code. The syndrome here locates a chain position, not a bad reading.

**Choosing one slot to skip before the task.** Read all even-numbered positions. Each odd position contributes either 0 or the least significant bit 1 to $\sigma$. Thus all but the low bit of $j$ are already determined. Write $j\in\{2h,2h+1\}$. Read every remaining odd position **except** $2h+1$. Either completion of that single unread bit gives the same $c$: changing it swaps the two candidate indices and toggles exactly their one prefix difference. Exactly $m-1$ pre-reads suffice without retaining the skipped slot. With $m$ pre-reads a fixed sweep suffices.

**Two reads after the task.** In a requested triple $i<j'<k$, read the middle bit and unmask it using $c_{j'}$. If the prefix bit is 1, the first prefix bit must be 1; read $k$. Otherwise the final prefix bit must be 0; read $i$. Reapply the three center bits to obtain the setting. This does not recover the entire chain position and does not need to. For general $m$, use this construction on the first $m_0=2^r-1$ coordinates and retain all extra coordinates literally. If a triple meets at most two core positions, just read those. This attains the displayed integer bound throughout.

## 4. Positive noise, worst-case settings and independent tapes

Now each fiducial suffers an independent flip of probability $\epsilon<1/2$. The task and permutation are fixed before a controller tape independent of the plant. A free shared tape can choose a whole pair of tables, retaining the same randomness across the cache. It cannot carry a data-dependent tape head, hidden branch or extra message. Fresh private coins are included by pre-sampling rows. A fixed-list restriction is imposed after fixing the tape. Risks below are pointwise in $x,t$, averaged over tape and physical noise.

Write
$$
 N=2^m,\quad L=\binom m3,\quad s=(1-\epsilon)^{d+q},
 \qquad \text{allowed excess }=\gamma\alpha.
$$
Draw unused flips as padding. All $d+q$ flips, including the unused ones, are clean with probability $s$. A feasible noiseless plan therefore has wrong-setting probability at most $1-s$. In the other direction:

1. **Deterministic labels:** if $1-s\le\alpha<s$, every clean feasible/infeasible answer for each label budget is unchanged. A clean failure at one input incurs wrong probability at least $s$ at that input.
2. **Arbitrary independent tapes, labels:** the same is true if $1-s\le\alpha<s/(NL)$. Each fixed failing tape has at least one bad input-task pair on its clean path; average first over the uniform $NL$ pairs and then over tapes.
3. **Arbitrary independent tapes, whole bits:** at $m=2^r-1$ the entire whole-bit table holds already for
$$
 \boxed{\,1-s\le\alpha<s/(8L)\,}. \tag{2}
$$
For arbitrary $m$ replace $1/8$ by $(1-(m+1)/2^{r+1})/4$. This smaller constant is only needed in the improved $q=2$ rows. These are sufficient noise/tolerance intervals with **exact costs inside them**, not claimed maximal intervals or a full minimax error curve.

**Proof of the stronger bound.** For fixed tape use only the clean paths. Mark a word bad if at least one triple gives the wrong setting. In the infeasible pre-budget regime, the free-coordinate argument above gives at least half bad on each pre-leaf: choose $q+1$ free positions and count completions, at most half of which can be right. Otherwise let $B$ be the applicable clean cell bound $1,2,4$ or $m+1$. Each cell satisfies
$$
 |C|\le B+4\,|\operatorname{bad}\cap C|. \tag{3}
$$
Except for the two pre-budget restrictions this follows immediately by applying the cell bound to its good subset. At $d=m-2$, split each disjoint clean pre-leaf within the cell into four-word faces by fixing all but two free bits. At fixed pre-list $d=m-1$, group parallel edges in pairs with at most two words left over. Each packet of four saturates one pair of coordinates. If the good subset has more than four members it cannot contain a whole packet; hence every packet contributes a distinct bad word. Otherwise (3) follows directly.

Summing over $M$ labels and then over the tape gives
$$
 s(N-BM)\le 4 N L\,\alpha .
$$
With one fewer whole bit than the table and $m+1=2^r$, $BM\le N/2$, proving (2). For the improved general case $BM/N\le(m+1)/2^{r+1}$, giving the rounding correction. There is no cheaper-than-zero bit case. For a common tolerance covering several different read budgets, intersect their intervals or use the largest total $d+q$ involved.

**Concrete noisy check.** At $m=7,d=6,q=2,\eta=1/8,\gamma=1/4$, the 4-versus-5-bit conclusion holds with deterministic controllers at $(\epsilon,\alpha)=(1/20,2/5)$, and even free shared tapes at $(1/4096,1/384)$. At $(1/65536,1/4608)$ the full 16-versus-32 **label** claim also survives free tapes. All three statements follow analytically. [EXACT.json](EXACT.json) separately audits every noise path of the adaptive construction, not all possible noisy controllers. For example the $1/20$ channel gives worst total error $4645907111/25600000000$ for that scheme. This value is not asserted minimax.

## 5. Relation to earlier work and replay

* [Permutation bases](https://arxiv.org/abs/2106.01219), [Sauer's trace bound](https://www.sciencedirect.com/science/article/pii/0097316572900192), and [Hamming's code](https://ieeexplore.ieee.org/document/6772729/) are classical ingredients. The calibration oracle is also a restricted bit-probe interface: the cache is freely available, but obtaining its label can itself cost pre-reads. No literature-priority claim is made.
* [Closed covers](https://github.com/20171806011/EM-FloatFormer/blob/5b3a2f70efd0ec3425a611af78c1eaae33b17dca/research/causal-sufficiency-closed-covers/README.md) already express joint realizability; [active evidence](https://github.com/20171806011/EM-FloatFormer/blob/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification/MODEL.md) treats labeled interventions and the difference between public and hidden environments. The [address audit](https://github.com/20171806011/EM-FloatFormer/blob/aeb99117b5a3ae64fb84aed53f9a7dd5c67da7c1/research/causal-sufficiency-address-audit/README.md) requires repeated correct guesses at one address; here a fiducial returns the identity of a physical port, not a success flag. [Q9](https://github.com/20171806011/EM-FloatFormer/blob/67ddc59975f6f5f7331d95475d677ec0471cb5f9/research/q9_physical_switch_gate/README.md) concerns expected switching utility. [M9](https://github.com/20171806011/EM-FloatFormer/blob/bac4dc44aff45b4eb6faed6b712f3efece2d7614/research/m9_fixed_probe_dp/README.md) treats fixed sampling for a path-energy threshold. Neither physical score is used as a cache surrogate here. [In-place calibration memory](https://github.com/20171806011/EM-FloatFormer/blob/4c66c447c1d98df2faf86d8729f1631ffdb53a39/research/in-place-calibration-memory/README.md) compares replay with repeated calibration updates, a different cut.
* The unknown swap field is fixed and constrained to within-pair swaps, not an arbitrary moving drift or an unknown noisy transition law. Nothing here establishes a measured receiver effect, power saving or trained-model ability.

**Reproduce:** `bash verify.sh --cpu` checks SHA-256 and the exact CPU oracle. `bash verify.sh` also compiles at trust zero with warnings as errors, compares [LEAN.txt](LEAN.txt), checks the whitelist of all 33 named theorem reports, and kernel-replays each module. `bash verify.sh --fresh` additionally rechecks the full import closure. Use Python 3.12 standard library, Lean 4.36.0 at 611c117, [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Set `M2_TOOLS` to a prepared directory containing `lean-4.36.0-linux` and `mathlib4`, or supply the Lean binaries and dependency paths via `PATH` and `LEAN_PATH`.

| File | Checked content |
|---|---|
| [OrbitCut.lean](OrbitCut.lean) | Adaptive identity transcripts, relative stabilizer equivalence, the two-list decoder and lower bound from distinct task vectors. The menu restriction just retains allowed queries on the chosen paths. |
| [CellBound.lean](CellBound.lean) | Binary two-read tree trace bound, saturated-pair and elementary dimension-one induction, fixed-list and adaptive cell bounds. Repeated indices in the formal triple are allowed by projecting any three distinct requested positions extending them. |
| [ChainTile.lean](ChainTile.lean) | Syndrome linearity, telescoping, a full center-position bijection and cardinality, median decoder, and selection of an unread slot from the half-syndrome. Parameters are any elementary abelian 2-group labeling satisfying the stated enumeration and paired high projection. Binary integers in order with the low bit dropped give the written instantiation. Formal coordinates are zero-based. |
| [NoisyCache.lean](NoisyCache.lean) | Disjoint packet charge, population and common-tape sum inequalities, clean-failure atom and quantitative converse under explicit cell and loss premises. Construction of packets from physical paths and the probability model are written. |
| [oracle.py](oracle.py) | 10,800 comparisons between direct branching and (1) on three four-point groups. All 256 and 65,536 subsets of the three- and four-cubes checked against joint fixed and adaptive second-read choices. All loaders at lengths 3, 7 and 15, all actual late routes at 3 and 7, and every triple in the zero-centered chain at 15. All $128\cdot35\cdot256=1{,}146{,}880$ input/task/flip paths at seven channels. |

The whole table, noise-interval assembly, coding-to-physics interpretation and Python programs are not asserted as one end-to-end Lean theorem.
