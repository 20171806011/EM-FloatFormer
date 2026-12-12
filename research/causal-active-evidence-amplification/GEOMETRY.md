# Pair-specific errors and maximal energy

[Theorem 3](JOINT.md) treats a cell through its largest pairwise discrepancy. Much more is possible when different histories have different physical allowances. This note gives an exact worst-case formula for nonuniform allowances that factor into a pair weight and a word weight. It also gives an upper bound with no factorization. The joint law, loss and meaning of informed regret are as in [MODEL.md](MODEL.md).

## 1. From physical measurements to a common decision

Let $I$ be the $m$ indices of one cell. For each pair one may use its own fixed-word TV budgets $\delta_{ij,w}$ and form $D_{ij}=\Gamma(\delta_{ij,\cdot})$ by the prefix recursion of Lemma 2. Set the diagonal to zero. One can first tighten each word's budget matrix by shortest paths because TV obeys the triangle inequality. One can tighten the resulting matrix again for the same reason applied to each controller's risk difference. Other proofs of policy-wise transfer are equally valid, including the score tests of [WEAK.md](WEAK.md).

For a symmetric $D$ with entries in $[0,1]$ and zero diagonal define

$$
\mathcal E(D)=\max_{p\in\Delta(I)} p^\top Dp .
\tag{21}
$$

This is the expected distance between two independent samples from a maximizing distribution. For metric distances the quantity is classical maximal energy, as surveyed by [Farkas and Révész, §5](https://arxiv.org/abs/math/0503427). The claim here concerns its decision meaning and realization under **causal open-loop constraints**.

**Theorem 9.** Suppose every specialist $j$ is implementable in all indices and has risk $v_j$ at $j$, with $R_{ij}\le v_j+D_{ij}$ at $i$. With a retained private draw of one specialist the worst excess over the $v_i$ is at most $\mathcal E(D)$. This applies to informed regret when the specialists are individual optima. There is no equal-value assumption. In Section 2 a family of physical experiments attains this upper bound exactly.

**Proof and synthesis.** Maximize the continuous function

$$
F_v(p)=p^\top Dp-2p^\top v
$$

on the compact simplex. Let $p$ be a maximizer. Moving towards any vertex $e_i$ cannot have positive derivative at zero, so

$$
(Dp)_i-v_i\le p^\top Dp-p^\top v .
\tag{22}
$$

Indeed substituting $(1-t)p+te_i$ gives twice the difference of the two sides as the linear coefficient, and all higher terms are quadratic. For $p_i>0$ equality follows by averaging the inequalities with weights $p_i$. Draw specialist $j$ with probability $p_j$. Its risk at $i$ minus $v_i$ is bounded by $p^\top v+(Dp)_i-v_i\le p^\top Dp\le\mathcal E(D)$. This proves the theorem without any concavity claim. When every off-diagonal entry is $g$ the energy is $g(1-1/m)$ since $p^\top Dp=g(1-\sum_i p_i^2)$. Formula (22) then gives the same weights as the explicit lottery in Theorem 3.

**Computing (21) and (22).** For every nonempty subset $S$ of the indices solve the bordered linear system

$$
D_{SS}p_S-\theta\mathbf1=v_S,\qquad \mathbf1^\top p_S=1.
$$

Keep the nonsingular solutions with positive weights and $(Dp)_i-v_i\le\theta$ outside $S$, setting all other probabilities to zero. Select the one with greatest $F_v$. To prove that a maximizer is kept, take one with the fewest positive coordinates. An interior maximum on its face satisfies these equations by (22). If the system is singular, there exists $(u,t)\ne0$ with $\mathbf1^\top u=0$ and $D_{SS}u=t\mathbf1$. Then $u\ne0$. Both the linear and quadratic coefficients of $F_v(p+\alpha u)$ vanish, the first by stationarity and the second by $u^\top D_{SS}u=0$. One can move to a boundary of the face, contradicting minimal support. This proves the finite computation even for indefinite matrices. The cost is exponential in the **number of indices** in general. No controller trees are examined. The rational implementation is [geometry.py](geometry.py).

## 2. An exact class with an immutable target

Take any base action menus and receipt counts up through the choice of the last action, with at least one action date. Put a nonnegative weight $c_w$ on every base word. At the first date choose a mode $j\in I$ **together with** the base action, before any receipt. Subsequent base menus are identical across the modes. Thus each full open-loop word is $(j,w)$. The last receipt alphabet can have $m$ symbols. Use a symmetric, nonnegative, zero-diagonal matrix $B$. Impose the pairwise allowances

$$
\operatorname{TV}(P_i^{j,w},P_k^{j,w})\le \min(1,c_w B_{ik})
\quad\text{for every }j,w,i,k .
\tag{23}
$$

Let $B^*$ be the shortest-path distances of the complete graph with these edge weights $B_{ik}$. The weights can vanish on distinct vertices. Let $C=C(c)$ be the **uncapped** prefix value for the base menus, and put

$$
D_{ik}=\min(1,C B^*_{ik}).
$$

**Theorem 10.** In this class the largest optimal worst informed regret of a single shared cell is **exactly** $\mathcal E(D)$. The same extremum holds when the target and question must be fixed before sensing, the loss is zero-one, and all fixed-word receipt laws must be identical across the indices, as must their target and question laws. The question can be a late binary shift of the truth. The extremum is taken over kernels satisfying the stated budgets, with the indicated finite menus and an $m$-valued truth and report alphabet. The formula does not assert equality for an arbitrary prescribed kernel.

**Upper bound.** Summing TV along each path gives fixed-word TV at most $c_w B^*_{ik}$. A pure controller chooses one first mode. Add the resulting allowances over its reachable base words and cap by 1 as in Theorem 3. This gives $D_{ik}$, and Theorem 9 applies.

**Lower bound.** The cases $m=1$ or $C=0$ have value zero. Otherwise choose a maximizing distribution $p$ in (21), set $q_*=\mathcal E(D)$, and let $S$ be its positive support. The stationarity identity (22) with $v=0$ gives

$$
(Dp)_j=q_*\ \text{on }S,\qquad
(Dp)_j\le q_*\ \text{elsewhere},\qquad
q_*\le 1-\sum_i p_i^2\le 1-1/m .
\tag{24}
$$

Interpret every mode $j\in S$ as itself, and every other mode as a fixed member of $S$. Write $s$ for the interpreted mode. This use of duplicate physical modes matters when (24) is strict at an unused index.

Choose a maximizing selector for the base prefix problem. For each distinct word it reaches choose one representative receipt tape up to the last action. Draw one such tape and word with probability $c_w/C$. These weights sum to one, also when $C<1$. Independently draw a uniform truth $U\in\mathbb Z/m$ and a fair bit $Q$ before the experiment. Release the tape as physical receipts. The plant remembers whether the base actions agree with the selected word. On a mismatch return an independent uniform final symbol $Z$. On a match return the symbol $Z$ according to the symmetric channel

$$
\Pr_i(Z=z\mid U=u,s,\mathrm{match})=
\begin{cases}
1-D_{is} & z=u,\\
D_{is}/(m-1) & z\ne u.
\end{cases}
\tag{25}
$$

Reveal only $Q$ and ask for $U+Q$. A finite hidden state need only include the drawn variables, position, mode and a match bit. The tape needs no future action to be released. The receipts have identical laws across indices since (25) has unit column sums and the truth is uniform. The marginal target and question laws also agree.

For a selected fixed word $w$ the match probability is $c_w/C$ and otherwise it is zero. The joint TV on a match is $|D_{is}-D_{ks}|$ by adding the absolute differences in (25) for each truth. Shortest-path distances satisfy the triangle inequality, which is preserved by scaling by $C$ then truncating at 1. Consequently

$$
\operatorname{TV}(P_i^{j,w},P_k^{j,w})
\le (c_w/C)\,|D_{is}-D_{ks}|
\le (c_w/C)D_{ik}\le c_w B_{ik}.
$$

In particular the construction uses the original budgets, including those tightened by a path through a third history.

An informed index $i\in S$ can choose mode $i$ and the maximizing base selector. It matches surely, sees $Z=U$ and has zero risk. Now put prior $p$ on the hidden index. Every controller's initial choice, subsequent preterminal receipts, and match event are independent of this index and the truth. Even if told the match indicator, on a match the conditional controller sees a mixture of (25) with mean crossover probability $(Dp)_s=q_*$. The correct symbol is a posterior mode by $q_*\le 1-1/m$. Thus every decoder errs with probability at least $q_*$. On a miss the error is at least $1-1/m$. The prior puts all mass on indices with zero informed risk. The average regret of any common policy is at least $q_*$, hence so is its maximum. Conversely, using $p$ to choose a mode, matching surely and reporting $Z+Q$ has risk $(Dp)_i\le q_*$ at every index. This proves equality.

## 3. Two checks on what the formula measures

With a forced first base action, a binary first receipt, two final actions and base weights $(1/3,2/3)$, one gets $C=1$. Take $B_{12}=1/4$ and $B_{13}=B_{23}=1$. By symmetry a maximizing distribution can be taken as $(x,x,1-2x)$, since equalizing the first two masses at fixed sum increases their product. The objective is $4x-15x^2/2$. Its maximum $8/15$ occurs at $(4,4,7)/15$. The coarser diameter bound would give $2/3$. Directly enumerating the 12 sensing tables and optimizing the terminal answers by conditional probabilities gives $8/15$ at this prior. Solving the full minimax problem by Bellman pricing independently gives the same result.

For a star with three leaves, let $C=6/5$, $B$ be $5/12$ between the center and any leaf and 1 between leaves. The effective distances are $1/2$ and 1. The maximizing prior is uniform on the leaves. Indeed, with total leaf mass $x$ the largest possible energy is $x(1-x)+2x^2/3$, which increases up to $x=1$. Here $(Dp)_{\rm center}=1/2<2/3$. Giving the center its own extra channel of the form (25) would provide a better response to that prior. The construction aliases it to a leaf. The informed risks are $(1/2,0,0,0)$, and the optimal common regret is $2/3$.

For several independently programmable cells the maximum of their separate energy bounds gives a sufficient certificate for a chosen assignment. A single physical plant need not attain the separate worst cases for every possible assignment simultaneously. For the uniform case the simultaneous shift construction in [JOINT.md](JOINT.md) proves the stronger result. For an arbitrary known plant use the exact test of [Theorem 1](MODEL.md).
