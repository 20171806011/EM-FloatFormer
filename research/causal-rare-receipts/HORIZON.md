# Separate result: local perturbation size versus purchase depth

This is **not** a condition on the one-read closed form. It studies a different question: how sensitive is the uniform regret of a fixed memory group to changes in public conditional laws? In a finite stopping tree the general Lipschitz coefficient has order $H^2$. From an exactly compatible starting model with independent prices it has order $H$. The quadratic lower bound below is local in perturbation size and starts at positive regret.

## 1. Interface and metric

Use a finite public tree with at most $H$ purchases. Each node offers stop, or one of finitely many labelled purchases followed by a visible receipt. The whole schedule of nonnegative fees is shown after the old name is written. Menus, public paths, prices and automatic proofs are identical in both models. A controller knows the group $S$ of histories sharing the old name and remembers all later public actions and receipts. Stop report $d\in[0,1]$ incurs Brier loss $(Y-d)^2$. We allow a changing bit at general nodes, though all examples below keep one unchanged fair bit.

For each model $P$ write $q^P_h(v,a)$ for the conditional distribution of receipts when buying action $a$ at node $v$, and $p^P_h(v)$ for the conditional bit mean on stopping there. Both may depend on the old history $h$ and the whole public path. Compare $P,Q$ using

$$
\operatorname{TV}(q^P_h(v,a),q^Q_h(v,a))\le\delta_t
\quad\text{at purchase number }t,\qquad
|p^P_h(v)-p^Q_h(v)|\le\eta.
$$

Use half the $\ell^1$ distance for TV. Require these bounds on the whole common tree, including chosen conditional fillers at null paths. They are assumptions on the **effective conditional kernels**. Closeness of pooled or open-loop sensor outputs need not imply them.

Define $D_P(S)$ by the [informed regret formula](DIAMETER.md) with the supremum over allowed price schedules. Use root starts only, expected terminal loss plus fees actually incurred, and either deterministic plans or common lotteries over plans. Policies can depend on the schedule, not on the hidden group member. The old encoder remains deterministic. All statements below compare the same policy class and fee family in both models. The first bound applies to any nonempty family. Exact-baseline and sharpness statements use **all** schedules of independent node/action prices.

## 2. General stability with and without posted price caps

Let $C_t$ be the lesser of $1/4$ and any uniform upper bound on fees at step $t$, taking $C_t=1/4$ when fees are unrestricted. Then

$$
\boxed{\displaystyle
|D_P(S)-D_Q(S)|\le
\min\left\{\frac14,\ 2\eta+\sum_{t=1}^H\delta_t
\left[\frac54+\sum_{\ell>t}C_\ell\right]\right\}.}
$$

In particular uniform $\delta_t=\delta$ gives the upper bound $2\eta+\delta[5H/4+H(H-1)/8]$ without any posted cap.

**Proof.** Clipping all forecasts to $[0,1]$ never hurts. At any attempted purchase costing at least $1/4$, replace it and its suffix by immediate stop with forecast $1/2$. This costs exactly $1/4$ even pointwise and can only improve the total bill, in either model and for every member. Thus restricting to pruned policies preserves both optima. Equivalently prices above $1/4$ can first be reduced to $1/4$, since at equality the same pruning works. This argument uses an always-available, automatically valid stop and nonnegative future charges.

Fix a schedule, a pruned plan and a member. Couple the two runs, fixing the same random tape if needed. While the paths agree, actions and incurred fees coincide. At each read use a maximal coupling of the two receipt rows: match their common masses and couple residual masses arbitrarily. The probability of a first disagreement at read $t$ is at most $\delta_t$. Conditional on that event, all fees through read $t$ agree; either remaining bill including Brier loss lies in $[0,1+\sum_{\ell>t}C_\ell]$. On no disagreement the conditional expected terminal losses differ by at most $\eta$, since $d^2+(1-2d)p$ has slope of magnitude at most 1 in $p$. Equivalently couple only public paths and evaluate stop by its conditional mean loss. Thus the fixed policy's expected cost differs by at most $\eta+\sum_t\delta_t(1+\sum_{\ell>t}C_\ell)$.

The informed minimum cost-to-go is between 0 and $1/4$ everywhere. At a stop the optimal risk $p(1-p)$ is 1-Lipschitz in $p$. At a purchase, fees cancel, and changing the row in an expectation of the old informed suffix costs at most $\delta_t/4$. Backward induction through the minimum gives informed difference at most $\eta+\sum_t\delta_t/4$. Add the two bounds for regret; taking maxima, minima and the common supremum preserves the uniform estimate. Finally both diameters lie in $[0,1/4]$ by immediate stop. This proof does not claim that a common approximately optimal plan's bill is at most $1/4$ on each path.

**A distinct one-read perturbation.** With an unchanged root prior, if the *joint* law of tag and bit changes by TV at most $\rho$ for every history, the cost of any one-read plan moves by at most $\rho$: the purchase fee does not depend on the tag and only the bounded loss changes. The informed value moves by at most the same amount. Thus $|\Delta D|\le2\rho$. Uniform replacement in [the graph construction](COLORING.md) satisfies this joint condition. This does not assert uniformly small posterior change for every tag.

## 3. From exact compatibility the right scale is linear

Suppose $D_P(S)=0$ with all independent nonnegative price schedules. Then

$$
D_Q(S)\le 2\eta+\frac54\sum_t\delta_t .
$$

Here is the extra argument. The finite policy problem attains its minimum (compact report sets, finitely many discrete choices, and compact convex hull for lotteries). A zero-regret lottery for a schedule supplies a deterministic plan optimal for every member, by intersecting finitely many probability-one events. Apply the [root-only mixed-support criterion and its assembly proof](https://github.com/20171806011/EM-FloatFormer/blob/3c89d26456cd572e875d736bf4646801f9b45e73/research/causal-support-holes/CRITERION.md) to $P$. Its assumptions here are exact compatibility at **every** independent schedule, automatic proofs and positive or zero conditional supports. For each schedule the resulting common optimum can be chosen to **stop immediately at the first reached node where some but not all member path masses vanish**. At such a node the positive-mass members have zero further free saving and agree on an optimal stop report. If every mass vanishes, stop with $1/2$. Fill all descendants of stops and all unused action branches by the same fallback.

For **each** $h$ and every public node of this completed policy, its conditional expected remaining bill **in $P$** is at most 1. On positive-probability paths followed by the policy, suffix optimality gives the stronger $1/4$ bound. At a first null receipt for $h$ there is an immediate stop, possibly calibrated to other members, with Brier cost at most 1; below it or outside the policy use the fallback. This bound includes nodes reachable only in $Q$. It is not a bound on realized charges after conditioning on all future receipts.

In the fixed-plan Bellman comparison, insert the expectation of the **old** cost-to-go under the **new** receipt row. The difference in rows now costs at most $\delta_t$ since the old conditional costs lie in $[0,1]$. The remaining difference is the new-row average of child differences. Charges at identical actions cancel. Backward induction gives fixed-plan difference at most $\eta+\sum_t\delta_t$. Add the informed estimate from Section 2. The chosen old plan had zero regret, so this is an upper bound on the new minimum. A single fixed quote with zero regret would not supply the mixed-support conclusion used here.

**Linear lower bound.** Two histories $h=0,1$ share an unchanged fair bit $Y$. In $P$ a chain of $H$ available waits gives a continuation symbol until the last read, which reveals $Y$ in an ordinary tag. Include impossible terminal alarm tags at each wait, with filler truth $Y=b\mathbin{\mathrm{xor}}h$ on alarm $b$. In $Q$ each wait independently ends on such an alarm with probability $\delta$, emitting $b=Y\mathbin{\mathrm{xor}}h$; otherwise use the old rule. Thus $\eta=0$ and each row moves by TV $\delta$. Old compatibility is exact at all prices. With zero fees the informed optimum in $Q$ is zero. Equal weights on histories make an alarm's truth fair given the alarm, while the ordinary terminal bit is known. Continuing is optimal in the mixture since stopping before any revelation costs $1/4$. This lower bound is attained for both histories by waiting and reporting $1/2$ on an alarm. Hence at this quote the exact common regret is

$$
\frac{1-(1-\delta)^H}{4}\ \ge\ \frac{H\delta}{8}
\qquad(H\delta\le1/2).
$$

The inequality follows by summing $\delta(1-\delta)^j$ for $0\le j<H$, each at least $\delta/2$. This single quote suffices for a lower bound on the full diameter.

## 4. At positive baseline a quadratic coefficient is necessary

For $H=2N$, $N\ge16$, and **only the stated local regime**

$$
0<\delta\le \frac{1}{4N\,2^N},
$$

there are two histories and models with the same stop means ($\eta=0$), row TV at most $\delta$, and

$$
D_P=\frac18,\qquad D_Q-D_P\ \ge\ \frac{N^2\delta}{128}=\frac{H^2\delta}{512}.
$$

This is true for deterministic or commonly randomized policies. It shows sharp order in $H$ of the worst Lipschitz coefficient, not a quadratic lower bound at every perturbation scale.

### Construction

Use a fair unchanged bit $Y$ for each type $1,2$. At a common prefix after $j$ ordinary waits ($j=0,\ldots,N-1$), one may stop or buy the next wait. In $P$ type 1 exits to branch $A_j$ with conditional probability $\alpha/(1-j\alpha)$, where $\alpha=1/(4N)$. Under continued waits the unconditional mass of each exit is $\alpha$. Type 2 never exits in $P$. A nonexit on the last wait gives a terminal tag directly. At that terminal the two possible formats are $G$ (agreement) and $X$ (conflict), each also carrying a bit $b$:

- Type 1 reaches terminal with mass $3/4$, and conditionally chooses $X$ with probability $2/3$. Both formats have $b=Y$.
- Type 2 reaches terminal with mass 1 in $P$, and conditionally chooses $X$ with probability $1/2$. On $G$ its $b=Y$, on $X$ its $b=1-Y$.

Each $A_j$ offers up to $N$ further purchases on a failure chain. For type 1 each purchase reveals $Y$ and terminates with probability $1/2$, otherwise returns a failure. For type 2 it always fails, including as a filler rule in $P$. Stop remains available after any failure. Prefixes and failures leave the bit fair. Exits, formats and success draws are independent of the bit; revealing tags encode it as specified. Use the same fillers in both models wherever needed.

In $Q$ change only type 2's conditional exit probability at each common wait to $\delta$, including on the last wait before its ordinary terminal outcome. Its total terminal mass becomes $(1-\delta)^N$ and **its conflict mass drops to $(1-\delta)^N/2$**. Type 1 is unchanged. All conditional stop means agree across models and each changed row has TV $\delta$. No extra read is needed to obtain the final format or to enter a branch. The longest path uses $2N$ purchases.

### Old upper bound at every price list

At common prefix $j$ put $M=(3/4)/(1-j\alpha)\ge3/4$, the type-1 terminal probability conditional on continued waits, and let $T$ be the sum of remaining fees on the common wait path. Write $W_i$ for the informed saving relative to immediate fair stop there. Then

$$
W_2=(1/4-T)_+,\qquad
M/4-T\le W_1\le\max\{(1-M)/4,\ 1/4-MT\}.
$$

Type 2 can gain only by reaching terminal. For the lower bound type 1 can complete the waits and stop immediately on each exit, paying at most $T$ on any path. For the upper bound a deterministic plan stopping before terminal along the no-exit path can gain at most $(1-M)/4$ from earlier exits. Otherwise the terminal fraction $M$ alone pays $T$, and even perfect forecasts save at most $1/4$ before fees. Informed randomization cannot improve a minimum. It follows that **if either $W_i=0$, the other is at most $1/16$**: use $T\ge M/4$ if $W_1=0$, and $T\ge1/4$ if $W_2=0$.

Wait until the **first** common prefix where either informed agent can optimally stop, including ties, then stop there with $1/2$. At all earlier common prefixes both informed agents strictly continue. On exits take the informed type-1 optimizer, since type 2 has zero mass there in $P$. If such a stopping prefix exists, no terminal conflict is reached and the remaining regret is at most $1/16$ even before multiplying by its reach probability. This handles unequal informed stopping times. If no such prefix exists, wait through terminal, decode $G$ and use $1/2$ on $X$. Each type has unconditional $X$ mass $1/2$ in $P$, so each regret is $1/8$.

At free prices the equal-prior average gives the matching lower bound: a plan reaching terminal pays at least $1/8$ average excess from $X$, while a plan stopping at a common prefix loses at least the remaining terminal routes' unconditional contribution $(3/4+1)/8$. On those routes the informed forecast would be exact and common-prefix stopping leaves the bit fair; other exits cannot improve on the informed continuation. This proves $D_P=1/8$.

### New lower bound at one quote

Make common waits free and every branch purchase cost $c=1/16$. Both informed agents strictly wait at common prefixes: they can stop on exit and have positive probability of terminal revelation. At an exit, informed type 2 stops; informed type 1 with at least one purchase remaining saves at least $c$ by buying once and stopping on failure.

Lower-bound the equal-weight average regret for each deterministic contingent plan. The same lower bound then holds over lotteries and therefore for worst-member regret.

1. If it stops at a common prefix, the terminal routes alone contribute at least $(3/4+(1-\delta)^N)/8$. Unreached exits after that prefix cannot reduce the difference, since their informed continuation costs at most $1/4$ and the current bit is fair independently of route. This exceeds or equals $1/8+N^2\delta/128$ using $(1-\delta)^N\ge1-N\delta$, $N\delta\le1/4$ and $N^2\delta\le1/4$.
2. Otherwise the $X$ tags contribute at least $(1-\delta)^N/8$: lower each type's conflicting mass to the smaller one and optimize the resulting opposite equally weighted bits. On exit $A_j$ the respective unconditional masses are $\alpha$ and $\beta_j=\delta(1-\delta)^j\in[\delta/2,\delta]$. Suppose the plan buys $k\le N$ times along successive failures. Type 2 pays $kc$. For $k<N$, type 1 leaves at least $2^{-k}c$ of conditional saving unused by stopping after those failures; earlier deviations cannot reduce regret. Thus this branch's two contributions **before** multiplying by $1/2$ sum to at least
   $$
   c\left[\beta_j k+\mathbf1_{\{k<N\}}\alpha 2^{-k}\right]\ge c\,\beta_j N .
   $$
   Indeed $\alpha\ge\delta 2^N$ and $2^{N-k}\ge N-k$. Summing the $N$ exits, averaging, and including the terminal conflict gives
   $$
   \frac{(1-\delta)^N}{8}+\frac{N^2\delta}{64}
   \ \ge\ \frac18+\frac{N^2\delta}{128},
   $$
   since $N\ge16$.

This completes the lower bound. It uses an old support hole, not a claim of full support for this separate horizon example. The [verification note](COVERAGE.md) distinguishes the six formal scalar estimates and exact finite dynamic programs from the written tree argument.
