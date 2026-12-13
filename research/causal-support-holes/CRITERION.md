# Root-only pricing with support holes

## 1. Decision contract and quantifiers

Fix a finite, nonempty set of old histories. The history $h$ is legitimately observed at a single write and compressed into one deterministic name $f(h)$. Then the old record is inaccessible. The public action/receipt path after this cut is remembered exactly. No other latent signal, correlated seed or archive is available. Calibrated kernels and the codebook are known.

A finite public tree offers stop at every node. At an internal node one may instead purchase a labelled action $a$, get a public receipt $o$ with probability $q_{h,a,o}\ge 0$, and continue at child $(a,o)$. Each row sums to 1. Menus and public tree structure are common; probabilities can depend on the entire public path, the action and the old history. Numbers assigned below a probability-zero branch for that history are arbitrary admissible fillers. The bit to forecast at the current node has conditional mean $p_h$. The general theorem permits a changing bit. The agent stopping with forecast $d$ incurs expected Brier loss

$$
R_h+(d-p_h)^2,\qquad R_h=p_h(1-p_h).
$$

It must also send a terminal proof $z$ from a nonempty allowed set $V_h$ at that node. The verifier gives no advance feedback and does not affect transitions or costs. Validity is required only at actual positive-probability stops. Automatic verification means a common proof is always available at each node, for example a single dummy symbol.

A schedule $P$ sets **independent nonnegative fees** for every public node and action. The entire list is revealed after the write and before acting. It is the same across histories. Denote the informed minimum expected terminal loss plus purchase fees by $J_h^*(P)$; the informed controller can use $h$. Define

$$
\mathrm{Works}(S) \iff
\forall P\ \exists \pi_P\ \forall h\in S:\quad
\pi_P\ \text{valid for }h,\qquad J_h(P,\pi_P)=J_h^*(P).
$$

Only root starts are allowed; $\pi_P$ uses the public path, schedule and its group $S$, not $h$. There is one entrance write before **all** these tests. No preservation of the full set of optimizers at ties or arbitrary continuation replacement is required. The objective is an expected scalar, not a per-path resource limit. Fees can be restricted to $[0,1]$: since $R_h\le1/4$, an informed optimizer strictly rejects any purchase priced at least 1, so truncating higher fees at 1 preserves all zero-regret policies on reached branches. For a finite group an independent lottery over policies cannot improve exact feasibility. For a fixed schedule each member's nonnegative regret must vanish almost surely, with validity almost surely. Intersect these finitely many full-measure events.

## 2. Statements

For any nonempty group $S$ in this contract:

1. **Support-sensitive recursion.** $\mathrm{Works}(S)$ is equivalent to the finite test below.
2. **Pairwise gluing.** With automatic verification, $\mathrm{Works}(S)$ iff $\mathrm{Works}(\{h,k\})$ for every pair $h,k\in S$. This allows a different optimal policy for every pair and price list on the right. Nonetheless one common optimizer for all members exists at every price list on the left.
3. **Binding verification.** Without automatic verification the exact condition is that every pair works **and** at every marked stop of the recursion there is one proof accepted by all members with positive path weight there. Compute which stops are marked from any anchor member using the common cutoff tests if the pair tests pass. Equivalently, run the economic test without verification and add these joint intersections.

Thus with automatic verification put an edge between $h,k$ exactly when their pair fails. There are no loops because an individual can attain its informed optimum. A deterministic encoder works iff no edge receives equal names at its endpoints. Hence the smallest number of old names is $\chi(G)$; fixed binary storage costs $\lceil\log_2\chi(G)\rceil$ bits. The graph need not arise from an equivalence relation. With general hard verification, feasible groups are downward closed but need not be the independent sets of a graph. The minimum width then equals the minimum number of feasible groups covering the population; assign overlaps arbitrarily.

## 3. What to compare

Suppress the node and $h$ in individual quantities. Write $F(P)=R-J^*(P)$, $U=F(0)$ and $D(P)=U-F(P)$, so $0\le D\le U\le R$. For a purchase define its free saving $A_a$ before clipping, and its free disadvantage $r_a$:

$$
A_a=R-\sum_o q_{ao}(R_{ao}-U_{ao}),\quad
U=\max(0,\max_a A_a),\quad r_a=U-A_a\ge0.
$$

For a leaf $U=D=0$. With current prices $c_a$ and child schedules $P_{ao}$, backward induction gives

$$
D(P)=\min\left(U,\min_a\left\{r_a+c_a+\sum_o q_{ao}D_{ao}(P_{ao})\right\}\right).
$$

The conditional Brier optimum is attained by $d=p$. A chosen purchase is optimal only if each suffix at **positive** probability is optimal: all conditional excesses are nonnegative, so a zero weighted sum forces each positive-weight excess to vanish. A zero-probability branch neither contributes to this sum nor needs to be certified.

In a call let $b>0$ be a cutoff and $w_h\ge0$ the probability product of the prescribed action/receipt path for $h$. This product is over receipt probabilities conditional on taking those actions, not the probabilities of selecting the actions. It is an accounting variable, not a signal. At the root $b=1,w_h=1$. Set

$$
\begin{aligned}
C_h(P)&=\min(b,w_hD_h(P)),& T_h&=\min(b,w_h U_h),\\
L_{h,a}(P)&=w_h r_{h,a}+w_h c_a+\sum_o w_h q_{h,a,o}D_{h,ao}(P_{ao}),&
G_{h,a}&=[T_h-L_{h,a}(0)]_+ .
\end{aligned}
$$

Then $C_h(P)=\min(T_h,\min_a L_{h,a}(P))$. The cutoff measures remaining room in a comparison against an earlier alternative. It is not an energy budget.

**Test.** Keep the entire group $S$ at every call, including the members of weight zero.

- All $T_h$ must equal one $T$. If $T>0$, all weights must agree.
- If $T<b$, mark a stop here. Among members with $w_h>0$ require a common forecast $p_h$ and one jointly acceptable $z$. With no such members the condition is vacuous.
- All $G_{h,a}$ must equal one $G_a$ per action. For $G_a>0$, recurse on every receipt with $b'=G_a$ and $w'_h=w_h q_{h,a,o}$. For $G_a=0$ do not recurse through $a$.

The support mask has **different roles** in numeric tests and reporting duties. Deleting an impossible member too early could conceal a positive price slope. Charging it for a report would instead create a false conflict.

**Exact mixed-support rule.** If some $w_k=0$, the whole call passes iff every positive-weight member has $U_h=0$ and these members admit one common immediate stop (forecast and witness). Indeed $T_k=0$ forces $T=0$, all $G_a=0$ and the stop mark. Conversely these conditions give that test directly. When all weights are zero, no report is constrained. In particular a positive $U_h$ at positive weight forces every member to have the same positive weight in a passing call. At a visited purchase the parent weights are common and positive, so the corresponding receipt probability is identified on any child with positive weighted potential.

## 4. Proof of the recursion

Use the auxiliary statement at a call: all $C_h(P)$ agree for every schedule, and whenever their common value is strictly below $b$, there is a common valid informed optimizer at that node **only for members of positive weight**. The first clause still compares all members. At equality to the cutoff the call need not provide a suffix.

**Root reduction.** The strict condition always holds at the root. To see why the first clause is necessary, fix all descendant prices. Isolate one action $a$ by pricing every competitor at 1. Its nonnegative willingness to pay before the local fee is

$$
B_{h,a}(P)=\left[A_{h,a}-\sum_o q_{h,a,o}D_{h,ao}(P_{ao})\right]_+ .
$$

If two thresholds differed, a fee strictly between them would force buy for one and stop for the other. Therefore all agree. For arbitrary nonnegative prices, $F_h(P)=\max(0,\max_a(B_{h,a}(P)-c_a))$ agrees and so do $U_h,D_h(P),C_h(P)$. A leaf has zero saving. This proves equivalence to the auxiliary statement at the root.

**Descent.** Quote 1 to all local purchases. This yields $C_h=T_h$. If $T<b$, a common optimizer must halt for all positive-weight members and must therefore supply the required forecast and witness. If $T>0$, no member has zero weight or zero free potential. For any pair, quote a common positive fee $x$ to each local purchase with free descendants, smaller than both $U$ values and both $b/w$ ratios. This gives $C_h=w_h x$ and identifies the weights.

Isolating $a$ at zero with descendants free gives $C_h=T_h-G_{h,a}$. Thus each $G_a$ is common. For $G_a>0$ all members have positive weight and the common base bill is $T-G_a$. Keep the action isolated at zero and vary only one child's schedule $Q$, leaving every sibling free. The clipped parent response is exactly

$$
C_h(\text{focus})=(T-G_a)+\min(G_a,w_hq_{h,a,o}D_{h,ao}(Q)).
$$

This gives the child's common clipped response, including members who cannot see that receipt. If the child response is strictly below $G_a$, the parent lies strictly below $T\le b$ and must buy $a$. Restrict its common optimizer to the receipt. The positive-excess argument gives an optimal valid suffix for exactly those histories requiring one, namely those with $w_hq_{h,a,o}>0$. This proves the child auxiliary statement and completes induction for necessity.

**Assembly.** Assuming the tests and child statements, a zero-headroom action has bill at least $T$. For $G_a>0$, $T>0$ and $w$ is common. The following expression uses common values only:

$$
C(P)=\min\left(T,\min_{a:G_a>0}
 \left\{T-G_a+w c_a+\sum_o C_{ao}(P_{ao})\right\}\right).
$$

Clipping each weighted child cost rise at $G_a$ either changes nothing or leaves this candidate at least $T$, by nonnegativity. Thus $C$ agrees, and a bill strictly below $T$ transfers **unclipped** to every member. At $C<T$ choose a minimizing purchase in fixed public order. Every child response is strictly below its own cutoff, so attach that child's common optimizer by receipt. For each history the certified suffixes cover precisely the positive-probability branches needed to evaluate the true bill. At $C=T<b$, stop: for a positive-weight member $wD=wU$ implies $F=0$. Use the agreed stop report. If all weights vanish, any placeholder policy suffices. At $C=b$ nothing is requested. The root never calls a saturated suffix. This proves sufficiency without requiring one member's internal probabilities to be observable at execution.

## 5. Why pairwise information really glues

Necessity of every pair and the joint witnesses follows by restriction. For sufficiency, assume every pair passes its test. Work with a group cutoff $b$ and weights $w_h$ restricted to each pair. The numeric equalities are pairwise: $T$, any required $w$, and each $G_a$ agree throughout the group. At $T<b$, compare **every pair of positive-weight members**. Their required forecasts agree, hence there is a common forecast; a zero-weight anchor alone would not prove this. The joint witness hypothesis supplies one proof at that stop.

If $G_a>0$, all pairs enter the same receipt subtests with the same next cutoff and their corresponding weights. The joint witness hypothesis also descends. Apply induction to each child and assemble. This constructs a common policy from compatible economic conditions, not by assuming that separately chosen pair policies coincide. At automatic verification the extra witness condition is vacuous.

The order of quantifiers matters. Independent price variation isolates individual choices. For only one fixed quote, each pair could have a different shared optimal action with no action common to the group; see [the examples](EXAMPLES.md).
