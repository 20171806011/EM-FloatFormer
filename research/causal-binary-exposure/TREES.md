# What the size of a witness measures

Use the [single-write contract](SWITCH.md#1-exact-contract-and-law): fix a finite nonempty name block $S$. The controller sees the posted tariffs, not which old history is true. It retains the entire ensuing public path and its own plan, and may stop and issue a squared-error forecast. The informed comparator knows the particular history. For a nonempty $T\subseteq S$ the experiment, including prices that may be posted and available menus, is unchanged. A witness is a $T$ with $D(T)=D(S)$.

Here the public tree is arbitrary but finite. A node is a **full path** of earlier actions and receipts, not a merged physical state. At a reached node $v$ the controller can stop or buy an available action $a$ at its nonnegative fee; each read creates a public receipt edge. There is no requirement to prove a claim in order to stop. The immutable target $Y$ is binary. Histories may alter all physical kernels, including conditional receipt probabilities and posteriors, but not the legal actions. Tapes are independent of the physical variables and old member; no sampled coin is charged as old storage.

## Dimension bounds

Write $E$ for the number of node/action pairs and $V$ for the number of nodes, including leaves. A stop at a node with the same posterior for all relevant members needs no report parameter: one can always report that posterior. Let $L\le V$ count the other nodes, using the original block when passing to subblocks.

1. **Randomized:** some witness has size at most $E+L+1$.
2. **Pure:** enumerate deterministic purchase/stop patterns $P$, pruning every descendant of a stop and every unchosen action. Write $L_P$ for the number of variable reports at stops of that pattern. Some witness has size at most $\sum_P (L_P+1)$.

The bounds are upper bounds, not assertions that every listed dimension is essential. They cover arbitrary independently posted fees, or a specified smaller price family, and require no maximum over that family to be attained.

### Proof

First fix every fee and a proposed excess cap $d$. The informed costs are constants for this feasibility test. For a pure pattern, conditional on any public path its forecaster uses one real variable at each retained stop with noncommon posterior. Reports can be clipped to $[0,1]$. The expected loss of each member is a convex quadratic in these $L_P$ variables plus its expected fees. Thus each member imposes a convex constraint on a common compact convex domain.

For randomized plans, avoid expanding the number of deterministic patterns. Write $r_v$ for the tape probability of following the prescribed actions leading to node $v$ **if fed those receipts**. This is not the physical reach probability. At the root $r=1$. For each action use mass $m_{v,a}\ge0$ and give every child of that action incoming mass $m_{v,a}$. Stop mass is $s_v=r_v-\sum_a m_{v,a}\ge0$. At a variable stop represent the centered forecast by its mass-weighted mean $y_v$, with $|y_v|\le s_v/2$. If the posterior is common, substitute $y_v=s_v\mu_v$ for that common centered posterior.

For history $h$, let $\kappa_{hv}$ be the product of receipt probabilities along the prescribed path with its actions fixed, and $\mu_{hv}$ the conditional posterior minus $1/2$ at $v$. On a zero-probability path assign any posterior; the weight vanishes. The total cost after averaging reports is
$$
\sum_v \kappa_{hv}\left[
\sum_a c_{v,a}m_{v,a}
+\frac{s_v}{4}-2\mu_{hv}y_v+\frac{y_v^2}{s_v}
\right].
$$
Set the last term to zero at $s_v=y_v=0$. The tape event of following those actions, for the prescribed receipts, multiplies the same physical path law for every compatible tape. Hence averaging a stop report over that event is valid simultaneously for every member and can only reduce squared loss. Conversely a feasible mass table is executable by using probabilities $m_{v,a}/r_v$ and $s_v/r_v$ when $r_v>0$, and reporting $1/2+y_v/s_v$ at a positive-mass stop. Unreachable choices are irrelevant. A single pre-sampled independent tape can realize all these finite choices. No later receipt has to be known early.

The mass domain is compact convex in at most $E+L$ variables. The quadratic perspective $y^2/s$ is convex by the weighted square inequality and continuous at zero on $|y|\le s/2$. Therefore each history again imposes a convex constraint. This also justifies attainment of the inner policy minimum; for pure plans take the minimum over finitely many compact patterns.

**Finite constraint argument.** In dimension $p$, if a finite list of convex constraints is infeasible, take an inclusion-minimal infeasible sublist. For each member $i$ of this list choose a point $x_i$ satisfying all other members. If there are more than $p+1$ points, the augmented vectors $(x_i,1)$ are dependent. Splitting a nonzero dependence into its positive and negative parts gives the same barycenter in two disjoint convex hulls. For every constraint at least one representation omits its own point; convexity then puts the common barycenter in that constraint. This contradicts infeasibility.

Apply this directly to the randomized domain. For pure plans, take the union of one bad sublist per pattern. In both cases, failure at a price and cap is witnessed by a subset no larger than the stated bound. Equivalently the fixed-price diameter is the maximum over such subsets: otherwise take a cap between them. Taking the supremum over prices commutes with this **finite maximum over subsets**, so one subset witnesses the exact all-price diameter. This does not swap controller and nature.

### Consequences

- For a binary chain of depth $H$ with one available read at every nonterminal, $k=2^H$, $E=k-1$, $V=2k-1$. When all preterminal stops are fair, $L\le k$. The mixed bound is $2k$. The [separate all-price construction](CHAIN.md) forces at least $k+1$ for both policy classes. Thus the worst mixed witness in this class has order $2^H$.
- With one binary first read and $A$ binary sensor choices on each of its two branches, common fair nonterminal stops give $E=1+2A$ and $L\le4A$. The mixed bound is $6A+2$. The [switch](SWITCH.md) with $A=2n$ needs $n$ histories, so the worst mixed witness grows linearly in $A$ along even menu sizes (pad by identical physical copies with their own fees for odd sizes; each duplicate class reduces to its cheapest fee).
- In that two-stage class the pure pattern sum gives at most $1+(A+1)^2+4A(A+1)=2+6A+5A^2$: either stop at the root or independently specify a stop or action on each branch, with two forecasts per read. The exact pure witness of three in the switch is **not** a universal pure bound.

## Why the price family matters

The following is a different fixed chain. It separates a price-restricted loss ratio from an all-node-price claim. Take $H\ge2$, $m=2^{H-1}$ old histories and $m$ public branch labels. For member $i$, the first $H-1$ purchases successively reveal the bits of a label $j$ independent of the fair target, with probabilities
$$
q_i(i)=w=\tfrac12,\qquad
q_i(j)=v=\frac1{2(m-1)}\quad(j\ne i).
$$
The last purchase yields a marginally fair sign $Z$ with centered posterior $uZ e_{ij}$, where $e_{ij}=1$ for $j=i$ and $-1$ otherwise, $0<u<1/2$, $U=u^2$. Equivalently give sign $z$ probability $1/2+z(2Y-1)ue_{ij}$ conditional on the target and label. All joint atoms are positive. Any preterminal stop has posterior $1/2$.

**One fee per layer, identical across that layer's nodes.** All members have final free saving $U$ at every branch. Backward induction gives the same informed decision: stop initially or buy every layer, according to whether the total fees exceed $U$ (either at equality). This also holds if the sole fee is an up-front price for access to the whole chain without refunds. In either variant the all-price diameter equals the terminal squared-report radius. For the upper bound follow the common informed buying decision and use an optimal terminal table when buying. For the lower bound use zero fees: a stopped plan can then be extended to full depth by copying the report and ignoring later receipts. Average the resulting reports over the independent tape. This cannot increase any member's loss.

For a group of size $s$, fit the posterior under uniform weights on that group. On labels $j$ in the group the centered table is
$$
uZ\frac{w-(s-1)v}{w+(s-1)v},
$$
and elsewhere it is $-uZ$. This minimizes group-average squared error coordinate by coordinate and equalizes all member errors by symmetry. Thus both policy classes have
$$
D_s=\frac{4U w(s-1)v}{w+(s-1)v}
   =\frac{2U(s-1)}{m+s-2},\qquad
\frac{D_m}{D_2}=\frac m2=2^{H-2}.
$$

**Independent node fees.** For two members $i,i'$ make only the final purchase at label $i$ free and price every other final purchase at $U$. All earlier reads are free *except* the root, priced at $U(w+v)/2$. Conditional on purchasing the root, the best subsequent gross saving is $Uw$ for member $i$ and $Uv$ for member $i'$. If the controller stops at the root, member $i$ regrets at least $U(w-v)/2$. If it buys, member $i'$ regrets at least that amount, whatever it does later. With any independent randomization the worst pair regret is therefore at least
$$
U(w-v)/4=\frac{U(m-2)}{8(m-1)} .
$$
The full block still has diameter $U$, by the zero-fee lower bound and immediate fair stop. For $m>2$ its ratio to the pair cost is at most $8(m-1)/(m-2)$, not exponential. This is a limitation of **this** large-ratio example, not an upper bound for arbitrary independently priced trees.
