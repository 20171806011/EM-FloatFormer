# How far open-loop joint errors can propagate

Use [the finite model](MODEL.md). Number action dates $1,\ldots,T$ with $T\ge1$, put $a_t=|A_t|$ and $b_t=|O_t|$ for $t<T$, and use $b_T=1$ in the combinatorics since the last receipt cannot change the action word. For each complete word $w$ let

$$
\operatorname{TV}(P_i^w,P_j^w)\le \delta_w\in[0,1]
$$

for all compared indices, where TV is half the sum of absolute differences. There is no product assumption on observation noise. These are **allowances**, not demands to attain all equalities at once.

## 1. A computable constant

At each leaf $w$ of the action-prefix tree put a one-element list containing $\delta_w$. For a prefix $p$ just before action $t$, take each child's nonincreasing list and sum consecutive blocks of $b_t$ entries. A short last block is kept. Merge all resulting lists in nonincreasing order. Let $C(\delta)$ be the first entry at the root and

$$
\Gamma(\delta)=\min(1,C(\delta)).
\tag{5}
$$

The arithmetic cost with $W=\prod_t a_t$ input weights is $O(W\sum_t\log(2a_t))$ using heap merging. The tree of action words may itself be exponential in the horizon. This is not enumeration of feedback algorithms. If the menus and receipt counts are constant $a,b$ and $\delta_w=\delta$, the answer reduces to

$$
\Gamma=\min\{1,\ \delta\min(a,b)^{T-1}\}.
\tag{6}
$$

For $T=0$ there is one empty word and its own allowance.

**Lemma 2.** The raw constant is the largest total weight of distinct words a single pure feedback plan can play across all syntactically possible receipt tapes.

**Proof.** Imagine $k$ distinct receipt histories that have all played prefix $p$. They are distinguishable by perfect recall. Write $F_p(k)$ for the maximum weight of covered leaves using those histories. Covering a word twice earns its weight once. A leaf has $F_w(0)=0$ and $F_w(k)=\delta_w$ for $k>0$. In an internal node allocate the $k$ histories among the actions as integers $k_a\ge0$. Each chosen action has $b_t$ possible successors per copy. Hence

$$
F_p(k)=\max_{\sum_a k_a=k}\sum_a F_{pa}(b_t k_a).
\tag{7}
$$

Every table induces such an allocation, and every allocation with child solutions can be implemented by assigning disjoint histories to its entries. This is the two-sided step. Multiple copies assigned to the **same** next action retain their distinct pasts.

By induction the increments $F_p(k)-F_p(k-1)$ are nonnegative and nonincreasing with trailing zeros. For a child the increments of $F_{pa}(b_t k)$ are exactly the stated block sums. The largest $k$ entries across children maximize (7), since ties can be ordered so every chosen increment has all its predecessors. They are attainable in that order. The root starts at one copy, proving the lemma. For homogeneous menus there are at most $b^{T-1}$ tapes relevant to the last action and at most $a^{T-1}$ words sharing the root action. Coding each preceding receipt into one of $\min(a,b)$ choices attains the smaller count. This proves (6).

In `proof_example`, $a=(1,2,3)$ and $b=(2,2)$. The two sublists, in units of $1/50$, are $(12,11,10)$ and $(9,0,0)$. The four largest leaves sum to 42 but need three copies of the first receipt, since the first three require two slots and the last one requires another. Splitting the available two copies between the actions reaches at most $12+11+9=32$. Sending both through the same intermediate action reaches 33 by recalling the first receipt at the final choice. The exact capacity is $33/50$.

## 2. Transfer, with an explicit common policy

**Theorem 3.** For every common policy, both the adaptive joint trace TV and the absolute risk difference between two indices are at most $\Gamma(\delta)$. In a cell of $m$ indices, a common randomized policy has worst informed regret at most

$$
\Gamma(\delta)(1-1/m).
\tag{8}
$$

The same expression bounds the gap between the common minimax absolute value and the largest informed value. These bounds are attained in the finite class allowing the indicated terminal alphabets. They remain sharp when *all* fixed-word receipt laws agree across indices, as do *all* target and question marginals. This last qualification concerns the two separate laws.

**Proof of transfer.** Fix a pure selector $f$. On the disjoint events $E_w=\{u:f(u)=w\}$ the adaptive joint law is just the corresponding open-loop row restricted to the event. The sum of its positive differences from another such law is bounded by $\sum_{w:E_w\ne\emptyset}\delta_w$, hence by Lemma 2 and 1. Bounded loss gives the same bound on risk. For randomized policies condition on the controller tape and average. Appending a common randomized report or forgetting coordinates cannot increase TV.

**Proof of (8).** Set $g=\Gamma$. Let $\pi_j$ be an informed optimum and $R_{ij}$ its risk at $i$. Then $R_{jj}=v_j$ and $R_{ij}\le v_j+g$. For $g=0$ any specialist works. For $g>0$ solve

$$
\sum_j(\theta-v_j)_+=g,\qquad p_j=(\theta-v_j)_+/g .
$$

A solution exists by continuity, or sort the $v_j$ increasingly and take the least of $(g+\sum_{j\le k}v_j)/k$ over nonempty prefixes. Indeed $\sum_j(\theta-v_j)_+$ is the maximum of $\sum_{j\in S}(\theta-v_j)$ over subsets $S$, and the maximum for a fixed size uses the smallest $v_j$. Sample specialist $j$ with probability $p_j$. As $v_i+gp_i\ge\theta$ with equality whenever $p_i>0$,

$$
\begin{aligned}
\sum_j p_jR_{ij}-v_i
&\le\sum_j p_jv_j+g(1-p_i)-v_i\\
&\le g(1-\sum_jp_j^2)\le g(1-1/m).
\end{aligned}
$$

The last step is the sum-of-squares inequality. This derivation allows unequal informed values. A uniform specialist draw need not work for them. The absolute comparison follows by replacing $v_i$ on the left by $\max_j v_j$.

### A sharp plant with identical marginal predictions

Choose a maximizing tree $f$ and one receipt prefix $u_w$ that routes to each selected word $w$. Give each such word mass $x_w=\delta_w/\max(1,C)$, where the selected weights sum to $C$. Thus $\sum x_w=g$. Put the remaining $1-g$ on a dummy event that never matches and emits any legal tape. The plan and words are hardwired in the **plant**. It draws a tape before probing, releases its entries sequentially and remembers whether the issued word equals the selected one. No future action is needed to produce an earlier receipt.

Take a finite additive group $G$ with $N$ elements and distinct offsets $i$ for the indices. Use an independent uniform truth $B\in G$. On a real match the final receipt is $C_f=B+i$. Otherwise it is fresh uniform noise independent of $B$. A late, independently drawn question $q$ requests $B+q$, with zero-one loss. This needs a terminal receipt alphabet of size $N$. With a single possible question the same construction works. For multiple independently requested components one may instead use a vector of independent truths and apply the same shift componentwise, at the cost of a larger final alphabet.

For a fixed word, the observation law is identical in every index, including the last symbol, and so is the target law. The joint TV for distinct offsets equals $x_w$ on a selected word and zero elsewhere. Indeed the common noise cancels and the shifted graphs of the two correlations are disjoint. Under $f$ the adaptive TV is $g$.

No selector can match on more than the $g$ real mass. An informed selector uses $f$ and inverts its shift, succeeding with probability $g+(1-g)/N$. Now take any $k$ offsets sharing one label, put a uniform prior on them and even reveal the real-match event to the decoder. The physical tape and match event are independent of the index. On a match the uniform receipt leaves the $k$ possible answers equiprobable. On a miss the truth remains uniform. Thus any common policy with match probability $p\le g$ has mean success at most

$$
p/k+(1-p)/N\le g/k+(1-g)/N.
$$

The original selector and a uniform guess among the $k$ offsets attain this simultaneously for every index, without being told whether a match occurred. This proves the exact regret $g(1-1/k)$ for **every** subset in the same plant. In particular the constants concern actual optimal common decisions and not just a discrepancy between two tests.

## 3. Old tags, admissible initial writes and hidden labels

Let there be $n$ old histories and $K$ possible tags. At this cut allow history $h$ to be written to any label in a nonempty set $N(h)$. Put

$$
m_*=\max_{\emptyset\ne S\subseteq H}
\left\lceil \frac{|S|}{|\bigcup_{h\in S}N(h)|}\right\rceil .
\tag{9}
$$

**Corollary 4.** With the complete continuation interface above and deterministic loading, the largest possible optimal informed regret over the allowance class is $g(1-1/m_*)$. With free writes $m_*=\lceil n/K\rceil$. This counts frozen tags, not reusable work space.

**Proof.** A load of at most $m$ per tag is possible iff $|S|\le m|N(S)|$ for every $S$. Necessity counts assignments. For sufficiency replace each tag by $m$ slots and try an augmenting path for each new history. If one fails, let $S$ be the reached histories, starting with the unmatched one. All adjacent slots are occupied, or the path would augment. Their distinct owners are in $S$, so $m|N(S)|<|S|$, a contradiction. This proves (9) and gives a polynomial search by binary search on $m$. Apply (8) separately in each cell for the upper bound. In the single shift plant with $N=n$ at least one cell has size at least $m_*$, proving the lower bound. For the observed-history-only class, randomizing the load privately without retaining its coin cannot improve the minimax value. For fixed suffixes each observed history can choose its own lowest-risk legal tag. This argument does not silently extend to a history with several hidden environments.

With $s$ possible hidden environments for every old history, and a diameter bound **across all pairs** $(e,h)$, the exact worst informed regret for deterministic loading and a uniform continuation becomes

$$
g\left(1-\frac1{s\,m_*}\right).
$$

Apply the same argument to whole blocks of $s$ indices that must receive the same tag. Use $N=sn$ distinct offsets. If $e$ is public instead, the formula with $m_*$ applies separately for each $e$.

There is also a sharp *memory-only* guarantee. Suppose all pairs $(e,h)$ are allowed, but impose the diameter bound only within each fixed $e$. Let $V_H$ be the common minimax absolute risk with the old history $h$ retained and $e$ hidden. In a cell of $k$ histories uniformly draw one of the $k$ full-history robust continuation policies. For every fixed $(e,h)$ the correct draw has risk at most $V_H$, and every other draw at most $V_H+g$ by within-$e$ transfer. Thus $V_K-V_H\le g(1-1/m_*)$. Equality follows by repeating the same shift plant in every environment. Without the product assumption a policy for another history might have been unconstrained in the present $e$. Without cross-environment bounds the formula for informed regret need not hold.

**A different wire.** With free writes, suppose the loader and the continuation can also read the same independent seed, drawn after nature fixes the history. Put $K'=\min(K,n)$. The exact worst informed regret is now $g(1-K'/n)$ in the observed-history case. Uniformly permute any partition into $K'$ nonempty cells and use (8) within each realized cell. Each history has expected reciprocal cell size $K'/n$, by symmetry and summing over histories. In the shift plant put the uniform prior on all histories. Conditional on any seed each nonempty label contributes at most one unit to the sum of correct offset probabilities on the real mass. Equivalently apply the subset bound and sum over the cells. The average regret is at least $g(1-K'/n)$. This seed reaches across the original cut. [Finite seed resources](RESOURCES.md) concern a different interface, after the cut.

## 4. Incorporating the actual write graph in the amplification

Assume the old label is frozen and the post-cut controller has a separate common register with a fixed initial value, finite layers and prescribed allowed writes for each old state, action and receipt. The following computation gives $C_{\rm reg}$, the largest covered word weight of a deterministic sensing table. Start with the one pair (initial register, empty prefix). At a layer retain a *configuration*, a set of (register, prefix) pairs possible over arbitrary receipt tapes. For each occupied register choose one action. For that row form all possible **images** of a legal write map by starting from the empty set and, for each receipt, adjoining one allowed successor. Send every prefix held at the old state, extended by its common action, to every state in the selected image. Unite outputs, then deduplicate configurations. At the last action project to distinct words and sum their weights. Use the largest sum.

Induction proves exactness. For any one prefix at an occupied state every next symbol is syntactically possible, so exactly that image is reached. Conversely the selected row actions and image witnesses can be installed simultaneously. Only reachable words are needed for the objective. The configuration is an offline proof object. The agent cannot read it. The dynamic program can still have exponentially many configurations. See `register_capacity`.

Equation (1) now uses $g_{\rm reg}=\min(1,C_{\rm reg})$. The TV bound is sharp by choosing tapes of a maximizing register table in the shift construction. With enough retained randomness to mix complete specialist tables, direct access to the last receipt at report time, and identical feasible tables in all indices of a cell, the same proof gives sharp (8) relative to *specialists under that interface*. It does not grant an unrestricted full-history optimum to an undersized register. With $a,b$ constant and free writes to $M$ states, $C_{\rm reg}=\delta\min(a,b,M)^{T-1}$ for uniform allowances. At each later date there are at most $M$ distinct output actions, and overwriting with a code for the previous receipt attains the bound. A locked register at a common initial label covers only one word. The feasible full tables may cease to be convex with forgotten coins. The next paper gives the resulting finite interpolation.
