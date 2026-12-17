# Which guarantees survive uncertainty in an entire menu of drift rates?

**Finite-family theorem.** The fixed task and acquisition protocol is that of [the base note](README.md) and [the two-cap problem](PARETO.md). The agent has a growing, charged account, no deadline or true drift label, hard $A_t\le at$ on **every** path, and fixed packet cut width $B$. We study a finite menu $0<p_1<\dots<p_k<\gamma=1-1/m$ of possible upper bounds on mode changes. The same causal policy must meet loss targets $J_j\ge0$ on all fixed sequences satisfying $K_t\le p_jt$ at every prefix. Write $F=F_B$ for the fallback price curve; each record is fresh and arbitrary, and mode telemetry follows the first action. Rational model and risk inputs suffice for the constructive version. All limits are asymptotic average losses, not a guarantee at every small horizon.

## 1. A test that does not enumerate online policies

Define the **exposure per initial quiet tick**
$$
x_j=\frac{\gamma p_j}{\gamma-p_j},\qquad
w_i=x_i-x_{i-1},\quad x_0=0,\qquad
b_j=a(1+x_j/\gamma),\quad d_j=J_j(1+x_j/\gamma).
$$

The targets are simultaneously achievable if and only if there are
$1\ge s_1\ge\dots\ge s_k\ge0$ with
$$
\boxed{\quad
\sum_{i\le j} w_i s_i\ \le b_j,\qquad
\sum_{i\le j} w_i F(s_i)\ \le d_j
\quad\text{for every }j.\quad}
$$

Here $s_i$ is a virtual intended repeat-read fraction per missed packet assigned to tier $i$, not a permission to exceed the hard ledger. No mechanism is granted the true tier of the environment.

A direct alternative test: put $f_0=F(0)$. Draw the greatest convex minorant through the origin under the points $(x_j,d_j)$ with slopes in $[0,f_0]$. Its successive slopes $e_i$ are nondecreasing. Use $s_i=\min\{s\in[0,1]:F(s)\le e_i\}$ and test just the budget inequalities. In elementary terms, from the last contact (initially the origin), take the smallest secant slope to a later point, advance to the last minimizer and repeat; if the slope reaches $f_0$, continue with $f_0$ to the end. Convexity bounds any competitor below each contact chord, and the slope cap bounds it on the terminal ray. The curve automatically meets every loss inequality. If $f_0=0$, no paid reads are needed. Otherwise $F$ decreases strictly until first reaching zero: a positive flat portion could never decrease again by convexity. Its stated left inverse, including the first zero, is continuous.

## 2. Why the budget test is necessary

Take $N$ quiet ticks, then a single burst with successive reporting times
$T_j=\lfloor N(1+x_j/\gamma)\rfloor$, $T_0=N$. Use the **same** pre-sampled mode and task sequence for all the prefix tests. On segment $i$ propose an independent uniform mode, clipping changes that would exceed $p_it$ at the current prefix. Every reporting prefix is legal in its own class and can be continued quietly. The number of opportunities at which a change is forbidden before proposing has expectation $O(\sqrt N)$ across the whole burst: as in the two-cap proof, the integer cap is nondecreasing and stays above $\gamma(t-N)-1$ through each segment. The clipped count is the peak overrun of cumulative Bernoulli proposals, and at each forbidden tick the conditional proposal probability of a change is $\gamma$. Thus segment $i$ has $Nw_i+O(\sqrt N)$ expected miss opportunities on its unrestricted ticks. This count is a tool for the converse, not a uniformly unpredictable assumption on the world class.

First take all loss targets strictly positive. For each positive slope $e_i<f_0$, choose an actual price $\lambda_i>0$ attaining $F(s_i)=L_B(\lambda_i)-\lambda_i s_i$. Because $F$ is nonincreasing convex, one can take prices nondecreasing with $i$, equal on each linear piece of the *minorant*. This follows directly by adding the two scalar optimality inequalities at any two service parameters. Draw the task pairs in that segment i.i.d. from the corresponding fixed minimax dual distribution. No price or packet depends on hidden controller states. On the terminal $f_0$ ray, where no lower-bound price is needed, take any fixed packet.

Let $C_i,D_i$ denote cumulative expected actual expenditure and loss from after tick $N$ through $T_i$, divided by $N$. Their upper bounds are $b_i+o(1),d_i+o(1)$ since preamble costs are nonnegative. Put $E_i=\sum_{\ell\le i}w_\ell e_\ell$. At each priced segment the conditional null-reader argument gives
$$
(D_i-D_{i-1})+\lambda_i(C_i-C_{i-1})
\ \ge\ w_i(e_i+\lambda_i s_i)-o(1).
$$

Sum after dividing by $\lambda_i$, through a contact $j$ at the end of a priced piece. With $v_i=1/\lambda_i$, the lower bound for $C_j-\sum_{i\le j}w_i s_i$ becomes
$$
v_j(E_j-D_j)+\sum_{i<j}(v_i-v_{i+1})(E_i-D_i)-o(1).
$$
The coefficients are nonnegative. Where they can be nonzero, the minorant touches its loss cap, so $E_i=d_i$ and the displayed lower bound is at least $-o(1)$. Thus every priced contact meets its budget. Between contacts cumulative service is linear and the cumulative budget is affine, so every intermediate cap is also safe; on the last $f_0$ ray $s_i=0$. This proves the direct test. It does not rely on an unstated concavity of $L_B$.

If some $J_j=0$, replace all targets by $J_j+\epsilon$ and send $\epsilon$ down to zero. The relaxed minorant is at least the original; subtracting $(\epsilon/p_1)x$ and taking the maximum with zero makes it feasible for the original caps. The latter operation preserves convexity, monotonicity on its positive part, and the slope bound. Hence the ordinates converge, as do the finitely many slopes and their service inverses. All claimed budget inequalities pass to the limit. This also avoids dividing by zero at a horizontal active face.

## 3. A common causal policy and why it works

### 3.1 First action: a predictor with an interval guarantee

Independently of packet content, mix uniform and sticky predictions by the projected one-dimensional update in the two-cap note. Use doubling time epochs. Let $M_t$ count actual first misses and $K_t$ changes. For every time horizon $T$ there is a nonnegative random discrepancy $R_T$ with $\mathbb ER_T=O(\sqrt T)$ such that **simultaneously**
$$
M_t\le K_t+R_T,\qquad
M_t-M_u\le\gamma(t-u)+R_T\quad(0\le u\le t\le T).
$$
Within any subinterval of an epoch of planned size $b$, the squared-distance argument works starting from any mixing probability in $[0,1]$ and costs $O(\sqrt b)$ against either the sticky or the uniform comparator. Sum the epoch bounds (a geometric series) and add twice the maximum absolute centered forecast-draw sum, with expectation $O(\sqrt T)$ by the martingale maximal inequality. The input is oblivious and the update depends on actual switches, not on the outcome of the mixing draw. Using an ordinary external regret result on prefixes alone would not justify the interval bound.

### 3.2 A quiet-time counter, not a drift oracle

After tick $t$ compute
$$
N_t=\max_{0\le u\le t}(u-M_u/\gamma).
$$
This running counter is nondecreasing, starts at zero, grows by at most one per tick, and
$$
t-M_t/\gamma\le N_t\le t-M_t/\gamma+R_T/\gamma .
$$

Before the next packet is seen, offer the lowest index $i$ with fewer than $\lfloor w_i N_t\rfloor$ prior misses assigned to it, or overflow tier $k+1$ if none is available. Its service is $s_{k+1}=0$. Use that tier's code, then the record and query arrive. Only a first miss consumes one assignment and updates its price state. On a hit no tier assignment is consumed. The independent first-action predictor above uses no code index or payload. Every tier has its own debt algorithm with doubling epochs of **its own** misses. Real payments still go through the single greedy hard ledger and no signal from a free external account is assumed.

### 3.3 All-prefix budget, even if the forecast temporarily overshoots

Through tick $t$ total assignments to tier $i$ are at most $w_iN_t$. For $N_t>0$ and $z=M_t/N_t$, the largest assigned service consistent with these capacities is $N_t S(z)$, obtained by filling in order of decreasing service. The function $S$ linearly interpolates the cumulative service at the knots $x_i$, starts at zero, and is constant past the last knot. The budget test at every knot implies the bound on the entire interpolation, $S(z)\le a(1+z/\gamma)$. Thus assigned service at every prefix is at most $at+aR_T/\gamma$. At $N_t=0$ only overflow can have been used.

This is a bound on planned service, not individual random payments. The expected maximum positive discrepancy of *intended* requests from assigned service is $o(T)$ by the tier debt guarantee, summing a fixed number of dyadic series. Conditioning on the independent forecast path fixes tier times without biasing code draws. A greedy ledger with $\lfloor at\rfloor$ total credits by tick $t$ refuses exactly the peak positive prefix shortfall. Its expected refusals are thus $o(T)$, and **pathwise** spending never breaches the cap, on any trace.

### 3.4 Loss: controlling exhausted tiers at every reporting cap

Write $O_i(t)$ for the number of misses sent beyond tier $i$. Since all assignments to earlier tiers have strict priority and capacities never shrink, induction gives
$$
O_i(t)=\max_{1\le h\le t}\left[M_h-\sum_{\ell\le i}
   \lfloor w_\ell N_{h-1}\rfloor\right]_+.
$$
On a hit the right-hand side cannot increase; on a miss it increases exactly when all these slots were already used. In a world satisfying cap $p_j$ one has $M_h\le p_jh+R_T$, and $N_{h-1}\ge h-M_h/\gamma-1$. Therefore
$$
O_i(t)\le \frac{(x_j-x_i)_+}{1+x_j/\gamma}\,t+
(1+x_i/\gamma)R_T+x_i+i .
$$
The last terms explicitly pay for random forecast overshoot, pre-packet timing and integer rounding.

Let $e_i=F(s_i)$, $e_{k+1}=f_0$. The assigned loss equals
$$
e_1 M_t+\sum_{i=1}^k(e_{i+1}-e_i)O_i(t).
$$
All increments are nonnegative. Substitution and telescoping bound this by
$t\sum_{i\le j}w_i e_i/(1+x_j/\gamma)+O(1+R_T)\le J_j t+O(1+R_T)$.
Code-learning error and denied reads contribute only $o(T)$ in expectation by the base debt proof. This proves simultaneous achievability, even when a trajectory never reveals which cap was intended. With exact service parameters, the maximum expected positive loss excess is $O(\sqrt T)$ using the stronger epoch estimate, hence the same result holds for the [strong late-stop objective](STRONG_STOP.md).

**Implementability.** For rational problem data the geometric tier counters and all integer counts have $O(\log T)$ bits at fixed menu and task. Irrational service values need not be a free persistent oracle. On an epoch of planned size $b$ one may approximate each $s_i$ by the smallest nonnegative multiple of $1/b$ (up to one) whose value of $F$ on the price grid $\{0,1/b,\dots,1\}$ is at most $e_i+1/b$. Rounding the true $s_i$ upward is feasible, so service exceeds it by at most $1/b$; because $L_B$ and $F$ are 1-Lipschitz, loss at the chosen point exceeds $e_i$ by at most $3/b$. This changes totals by at most a constant per epoch. The base $O(b^{3/4})$ maximum estimate, uniform in service, suffices for the asymptotic result. Each price game is a fixed-size rational LP for a fixed packet task. This is a statement about finite descriptions and growing time counters, not an efficient general solver for large records.

## 4. An interior obstruction: checking only endpoints fails

In the three-class example from the two-cap note take $\gamma=1/2$ and
$$
(p_1,p_2,p_3)=(1/8,2/9,1/3),\qquad
(J_1,J_2,J_3)=(1/360,83/9720,371/16200).
$$
Then $x=(1/6,2/5,1)$, hull slopes $(1/45,1/20,4/45)$, and required services $(4/9,1/4,1/9)$. Their cumulative required rates at the knots are
$$
1/18,\quad {\bf 143/1944},\quad 43/648 .
$$
The middle constraint is the binding one. At $a=7/100$ the first and last guarantees are jointly achievable (for example take services $4/9,(19/50)^2$ after deleting the middle cap), but the three together are impossible. The threshold $143/1944$ is sufficient for all three.

Run [tiers_check.py](tiers_check.py) for a standard-library check of 729 rational hull diagrams against direct chord enumeration and all 131,070 nonempty binary miss words of lengths 1–16. Each word tests the three ordered-service and loss envelopes; overflow is counted explicitly, including streams the performance class could not produce. This checks the combinatorial scheduler, not the tasks or machine-learning components of a real system. [Results](tiers_check.json).

**Relation to existing ideas.** Variation budgets are well established, e.g. [Besbes, Gur and Zeevi](https://pubsonline.informs.org/doi/10.1287/opre.2015.1408), as is [scheduling expenditures under horizon uncertainty](https://arxiv.org/abs/2206.13606). Those cited settings are not the adversarial post-seal protocol here. The present claim is the exposure transform, cumulative feasibility test and online realization for this particular game. No priority or physical validity claim is made.
