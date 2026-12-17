# One controller for every drift promise

**A continuum theorem, not a family of policies indexed by the true cap.** We use the packet model of [the base note](README.md), including the acquisition order, all-path physical prefix budget, and oblivious input convention. This note extends [the finite-menu theorem](TIERS.md) and gives a different realization: it remembers only a scalar balance of unused *extra service* and a few counters, not a list of offers for every possible world. [DRIFT_REGRET.md](DRIFT_REGRET.md) derives the exact cost of ignorance.

## 1. Statement

A finite packet task has fixed label width $B$. At tick $t$ a fresh record is sealed before the query. A first read returns the correct answer or a tagged miss; either way the hidden mode is revealed, after which a second, correct read costs one credit. For $m$ modes this last-mode telemetry is extra information when $m>2$. The initial mode is known. Every realized trajectory obeys $A_t\le at$ at every prefix, even out of class. There is no external credit meter, time signal, task archive, hidden scratch state or true-class label. No per-tick computation budget is imposed.

Put $\gamma=1-1/m$. For each $0\le p\le\gamma$, the performance class consists of fixed sequences with $K_t\le pt$ for every prefix, where $K_t$ counts mode changes from initialization. Worst expected cumulative loss per tick, in the limsup over deterministic horizons, is denoted $J_\pi(p)$. The desired caps $J(p)\ge0$ are known; the *realized* drift bound is not known. Assume a computable Lipschitz $J$ with known Lipschitz bound $L_J$, rational physical budget $0\le a\le1$, and rational finite task. No monotonicity of $J$ is necessary.

Write $F(s)=\max_{0\le\lambda\le1}[L(\lambda)-\lambda s]$ where $L$ is the one-record minimax cost with loss for an ordinary fallback answer and price $\lambda$ for a requested read. Thus $F$ is convex, nonincreasing and 1-Lipschitz on $[0,1]$. Put $f_0=F(0)$ and
$$
G(v)=\min\{s\in[0,1]:F(s)\le v\}\quad(0\le v\le f_0),\qquad
b=\min(1,a/\gamma).
$$
If $f_0=0$ the entire problem costs zero. Otherwise $F$ is strictly decreasing up to its first zero $s_*=G(0)$, and $G$ is continuous. A positive flat piece could never decrease again by convexity.

Take the **greatest nonnegative convex function** $g$ on $[0,\gamma]$ satisfying
$$
g(0)=0,\qquad g\le J,\qquad g(\gamma)\le\gamma f_0.
$$
It exists by taking the pointwise supremum. Use the exposure coordinate $x$:
$$
\chi(p)=\frac{\gamma p}{\gamma-p},\qquad
p(x)=\frac{\gamma x}{\gamma+x},\qquad
E(x)=(1+x/\gamma)g(p(x)), \qquad e(x)=E'_-(x)\quad(x>0).
$$
Use $\chi(\gamma)=+\infty$. Values at isolated derivative jumps do not affect any integral.

**Theorem.** A single causal controller with growing state has $J_\pi(p)\le J(p)$ for every $p\in[0,\gamma]$ if and only if
$$
\boxed{\displaystyle
\int_0^\infty [G(e(y))-b]_+\,dy \ \le\ a .}
$$
The upper construction uses $O(\log T)$ persistent bits through tick $T$ at fixed task and fixed description of $J$, in addition to the packet label. The memory statement does **not** count arbitrary within-tick computation as cheap, or assert any uniform work or space bound for evaluating a general computable input function.

In fact, uniformly over caps and fixed qualifying streams,
$$
\mathbb E\max_{t\le T}\left[\sum_{h=1}^t\ell_h-tJ(p)\right]_+
 \le C\sqrt T .
$$
Consequently the same feasibility test applies if an observer can inspect realized errors and report their running average at any late time: the expected supremum of the positive excess for $t\ge n$ is $O(1/\sqrt n)$ by applying this inequality through $2^{j+1}n$, dividing by $2^j n$ and summing. This is not a bound conditional on a selected rare event. For $p=\gamma$ the construction works even on *unrestricted* inputs, regardless of changes. Thus any nondecreasing cap schedule on $[0,1]$ can be tested on $[0,\gamma]$ alone.

## 2. Why the area is necessary

The coordinate change preserves convexity in both directions. For example a convex combination of $x_1,x_2$ gives a convex combination of $p(x_i)$ with weights proportional to the original weights times $1+x_i/\gamma$; multiply the convexity inequality by the total weight. The inverse uses weights $1-p/\gamma$. A nonnegative $g$ through zero is nondecreasing; $E$ is nonnegative convex through zero with slopes at most $f_0$ since $E(x)/x=g(p(x))/p(x)\le f_0$. Conversely any such $E$ defines a continuous endpoint value $g(\gamma)=\gamma\lim_{x\to\infty}E(x)/x$. The greatest $g$ above really is continuous there: with $B_0=\min(J(\gamma),\gamma f_0)$ and $C_0=\max(L_J,f_0)$ the function
$$
p\longmapsto \max(0,B_0-C_0(\gamma-p))
$$
is feasible. Hence $g(\gamma)=B_0$ and $g(\gamma)-g(p)\le C_0(\gamma-p)$. In exposure coordinates $E$ is therefore precisely the greatest admissible minorant under $(1+x/\gamma)J(p(x))$ for finite $x$.

Restrict any successful controller to the rational menus $p_i=i\gamma/n$, $1\le i<n$. The necessity proof in [TIERS.md](TIERS.md) uses the same quiet prefix and clipped uniform burst, with fixed minimax task priors and common deterministic reporting endpoints. That proof depends on no rationality of loss targets or controller state bound. Its greatest convex minorant $E_n$ has slopes in $[0,f_0]$, and, for all $x$ through the last knot,
$$
\int_0^x G((E_n)'_-(y))\,dy \le a(1+x/\gamma).
$$
The interpolation between knots follows because both sides are affine there. Extend $E_n$ with slope $f_0$ after its last knot. It dominates $E$ everywhere. On each compact interval these functions are equi-Lipschitz and bounded. Every locally uniform subsequential limit meets the continuum caps by mesh density and continuity, so it equals $E$. Compactness and a diagonal selection thus give local uniform convergence of the full sequence. At differentiability points of $E$ the derivatives converge by squeezing between left and right secants. Dominated convergence gives
$$
\int_0^x G(e(y))\,dy\le a(1+x/\gamma) \quad\text{for every finite }x.
$$
For $a<\gamma$, subtract $bx$. Since $G(e)$ is nonincreasing, the supremum over $x$ of that difference is exactly the area in the theorem. For $a\ge\gamma$ the area is automatically zero. This proves necessity without pretending that finitely many reporting times determine a continuum.

## 3. A pooled online realization

Assume the area test passes. Use the functions
$$
\rho(y)=[G(e(y))-b]_+,\quad H(x)=\int_0^x\rho(y)\,dy,\qquad
r(y)=b+\rho(y),\quad f(y)=F(r(y)).
$$
Thus $0\le H\le a$, $r$ is nonincreasing, and $f=\min(e,F(b))$ is nondecreasing. The baseline service $b$ is available even on a miss outside the pool. By Jensen and the area test,
$$
F(b)\le\lim_{x\to\infty} E(x)/x=g(\gamma)/\gamma .
$$
Indeed the average of $r$ is $b+H(x)/x$ and the average of $f$ is at most $E(x)/x$. The cases $a=0$ and $a\ge\gamma$ require no positive bonus.

### 3.1 First read: forecast without seeing the future

Use doubling calendar epochs of lengths $d=1,2,4,\ldots$. Start with $v=0$ and use the uniform predictor with probability $v$, otherwise the last mode. For a mode-change indicator $k$ revealed after the action, update
$$
v'=\operatorname{clip}_{[0,1]}(v-(\gamma-k)/\lceil\sqrt d\rceil).
$$
The update never consults the packet, fallback coins, or whether credit was admitted. As in the finite-menu argument, for all $u\le t\le T$ simultaneously the first-miss count $M$ obeys
$$
M_t\le K_t+R_T,\qquad M_t-M_u\le\gamma(t-u)+R_T,\qquad
\mathbb E R_T=O(\sqrt T).
$$
To see why this is an *interval* guarantee, the squared-distance potential to the fixed comparator $0$ or $1$ may start from any $v$ inside an epoch. The initial squared distance is at most one, each gradient at most one, and the expected miss probability is $k+v(\gamma-k)$. Sum $O(\sqrt d)$ over epochs and add twice the maximum centered partial-sum deviation for the independent forecast draws. Its expectation is $O(\sqrt T)$ by the second-moment maximal inequality. $R_T$ is an analysis device, not a signal.

### 3.2 The account uses the observed peak, not a guessed world

After tick $t$, compute
$$
N_t=\max_{0\le h\le t}(h-M_h/\gamma),\qquad
q_t=\min\left(\gamma,\max_{1\le h\le t}K_h/h\right),\qquad
x_t=\min(t,\chi(q_t)).
$$
All three start at zero and never decrease. In particular $q_t$ uses actual changes, not private forecast mistakes. Moreover
$$
t-M_t/\gamma\le N_t\le t-M_t/\gamma+R_T/\gamma.
$$
Set $C_t=N_t x_t$. Let $U$ be the count of past pool withdrawals and $P$ the cumulative *bonus* service already assigned, both initially zero. **Before seeing the next packet**, compute $D=C_t-U$. If $D\ge1$, offer
$$
w=(N_t H(x_t)-P)/D.
$$
Otherwise offer $w=0$ (overflow). Set the service of the next fallback code to $b+w$. On a first miss with $D\ge1$ increment $U$ by one and $P$ by $w$. A first hit consumes nothing. Only then update $N,q,x$ using the new tick. The actual ledger and price rule in §4 are separate. The timing is essential: neither current mode nor first-arm success is known when the code is chosen.

### 3.3 Why a scalar balance represents the depleted pool

Define an **analysis-only** measure $\mu_t(dy)=N_t\,1_{[0,x_t]}(y)\,dy$. It has mass $C_t$ and increases as a measure at every tick, even when $x_t$ jumps. Start with consumed measure $\nu=0$. On a withdrawal replace
$$
\nu\ \longleftarrow\ \nu+(\mu_t-\nu)/D.
$$
Since $D=\|\mu_t-\nu\|\ge1$, this consumes one unit, preserves $0\le\nu\le\mu_t$, and then remains valid as $\mu$ grows. Inductively $\|\nu\|=U$ and $\int\rho\,d\nu=P$. Thus the offered $w$ is exactly the mean remaining bonus, in $[0,1-b]$. No old service is reassigned. At every prefix,
$$
bM_t+P\le bM_t+aN_t\le at+aR_T/\gamma.
$$

For loss, Jensen bounds each assigned $F(b+w)$ by the mean of $f$ in the withdrawn mass. The average of $f$ in all consumed mass never exceeds its average in the total pool. Indeed a deposit cannot lower the pool average because $f$ is nondecreasing and $x_t$ only grows. A withdrawal of fraction $\alpha=1/D$ changes $\nu$ to $(1-\alpha)\nu+\alpha\mu_t$, whose average is between the previous consumed average and the pool average. This also handles the first withdrawal and an exactly emptied pool. Consequently on a class $0<p<\gamma$ the sum of assigned losses on withdrawals is at most
$$
U\,\frac{E(x_t)}{x_t}\le U\,\frac{g(p)}p,
$$
since $x_t\le\chi(p)$ and $E(x)/x$ is nondecreasing. When $x_t=0$ there are no withdrawals. This invariant would be false in general if one replaced the *remaining* service average by the full-pool average at each withdrawal; a numerical counterexample is given below.

### 3.4 Why overflow is harmless even arbitrarily close to $\gamma$

Integer admission to the pool declines exactly
$$
O_t=M_t-U_t=\max_{1\le h\le t}[M_h-\lfloor C_{h-1}\rfloor]_+
$$
misses, by the elementary greedy recursion for a nondecreasing supply. For $0<p<\gamma$, after $h-1\ge\chi(p)$ the truncation in $x_{h-1}$ no longer acts. Then with $x=x_{h-1}$,
$$
M_{h-1}-C_{h-1}
\le(1+x/\gamma)M_{h-1}-x(h-1)
\le(1+x/\gamma)R_T,
$$
because $K_{h-1}\le q_{h-1}(h-1)$ and $q_{h-1}=p(x)$. Earlier ticks and one-step and integer rounding give
$$
O_t\le 2+\chi(p)+\frac{\gamma}{\gamma-p}R_T.
$$
This count is not uniform near $\gamma$. The **excess cost per overflow** offsets this:
$$
[F(b)-g(p)/p]_+\le g(\gamma)/\gamma-g(p)/p\le C_0(\gamma-p)/\gamma .
$$
Thus the sum of assigned $F$ values through any $t\le T$ is at most
$$
M_t g(p)/p+O_t[F(b)-g(p)/p]_+\le tJ(p)+O(1+R_T),
$$
uniformly in $p$. For $p=0$, $M_t\le R_T$. For $p=\gamma$, including unrestricted inputs, use $M_t\le\gamma t+R_T$ and $F(b+w)\le F(b)\le g(\gamma)/\gamma$. No horizon-dependent controller has been chosen.

## 4. From assigned service to actual charges and errors

Use **one** virtual queue for all service levels. Partition misses into epochs of planned sizes $d=1,2,4,\ldots$, with $Q=0$ initially in each and $\eta=1/\lceil\sqrt d\rceil$. Choose a fresh code minimizing $L(\eta Q)$ before the record arrives; its encoder sees the whole record. On a miss with service $s$ update $Q'=(Q+z-s)_+$ using intended request $z$, even if the real ledger refuses it. At prices at least 1 choose a never-request minimizer: replacing each request by any ordinary answer cannot increase scalar cost then. Thus **pathwise**
$$
Q\le1+1/\eta
$$
throughout every epoch, even when some $s=0$. This sharpens the general bound in the earlier notes.

Conditional on the independent forecast path, the miss times and service schedule are fixed. For intended loss $l$ (zero for an intended read), the one-step inequality is
$$
\mathbb E[l+\tfrac\eta2(Q'^2-Q^2)\mid\text{past}]\le F(s)+\eta/2.
$$
It follows from $(Q')^2-Q^2\le2Q(z-s)+1$ and the minimax definition. The expression inside the expectation is bounded in absolute value by a numerical constant since $|Q'-Q|\le1$. The centered sum is a martingale with bounded increments. The $L^2$ maximal inequality, telescoping, and nonnegative terminal potential give expected maximum positive excess of intended losses over assigned $F$ values at most $O(\sqrt d)$ in each epoch. Every prefix's intended requests minus assigned services is bounded above by the debt in that epoch. Summing over epochs gives $O(\sqrt T)$ for both positive maxima, the second bound deterministic.

A real ledger adds $a$ per tick and admits an intended purchase only with at least one credit. It never borrows. Refusals through any time equal the peak positive shortfall of cumulative intended requests relative to $\lfloor at\rfloor$. By §3.3 the expected total refusals through $T$ are $O(\sqrt T)$; substitute any ordinary answer on refusal at loss increase at most one. Combined with §3.4 this proves the stated simultaneous maximum bound.

## 5. No free real-valued advice or persistent scratch

The exact variant above explains the invariant. Here is a finite-description implementation.

1. At rational $p$, approximate $g$ by the lower convex hull of a rational mesh of width $\epsilon$ through the two endpoints. Use upward approximations to $J$ with error at most $\epsilon$, clip at $\gamma f_0$ at the right endpoint, and pin the origin. The polygon dominates $g$. Between nodes it is below $J+(1+L_J)\epsilon$ by the chord bound. Subtracting that constant and taking the maximum with zero gives a feasible function, hence a uniform error bound.
2. At rational $s$, compute $F$ by refining the price mesh of $[0,1]$ and solving a finite rational game at each grid point. $L$ is nondecreasing and 1-Lipschitz, so the grid error is at most the mesh. The endpoint $s_*$ is computable by minimizing the worst request probability among mixtures that have zero ordinary fallback error for every task. Indeed such a code yields $F(s)=0$ at its worst request rate; conversely if $F(s)=0$, take minimizers of $L(\lambda)$ as $\lambda\downarrow0$. Any limit has zero loss on each task and request rate at most $s$, since both cost terms are nonnegative. This is a finite rational LP.
3. Hence $G$ is effectively evaluable, including at zero. For an explicit procedure, place $n$ equal subintervals on $[0,s_*]$. Strict descent makes the minimum gap of the $n+1$ successive $F$ ordinates positive; refine price meshes until a positive rational lower bound on that gap is certified. Approximate ordinates and the argument of $G$ each within one eighth of the gap. Comparing thresholds and clamping at endpoints locates the inverse to within two grid steps. To integrate $\rho$ on $[0,x]$, divide it into $n$ equal pieces and apply this approximate inverse to the secant slopes of $E$. Exact secant slopes lie between the one-sided derivatives. By monotonicity the difference from the exact integral is at most $x/n$ plus the inverse error times $x$. All approximations use only finitely many operations at each tick. There is no need to know discontinuity locations.
4. Approximate the numerator's target $N_t H(x_t)$ to error $\epsilon_t=(t+1)^{-2}$. Use the already assigned rounded bonus $\widehat P$, clip the computed withdrawal to $[0,1-b]$ and round to a multiple of $2^{-2\lceil\log_2(t+1)\rceil}$ within that interval. Nested denominators allow exact accumulation. To see that feedback does not amplify error, let $d=\widehat P-P$ before withdrawal and $u$ be the change in offered bonus caused solely by replacing $P$ by $\widehat P$ with exact target and clipping. Then $u$ opposes $d$, with $|u|\le |d|/D\le |d|$. For the actual bonus error $\tau$, $|\tau-u|\le2\epsilon_t$. Consequently $|d+\tau|+|\tau|\le|d|+4\epsilon_t$. Telescoping shows **bounded total absolute service error**; $F$ is 1-Lipschitz, so all asymptotic conclusions survive. Eligibility never depends on rounded service.

All $t,K,M,N,q,x,U$, ledger, rounded bonus, debt and epoch counters have $O(\log T)$ bits each at fixed task. The peak is one of the observed fractions or the rational clipping point, not a stored list. Code selection uses a fixed finite task at a rational price, with current code index retained. Counting a separate uncharged external account would change the lower-bound question.

## 6. Checks and scope

Run [all_drift_pool_check.py](all_drift_pool_check.py) for an independent rational enumerator using a three-level service curve. All 65,536 length-eight words over the two flags (change, miss), including impossible forecasts, cover 87,380 nonempty prefixes. Of 29,160 withdrawals, 24,552 mix at least two service levels. The code checks the scalar account against explicit consumed masses, Jensen, the prefix overflow identity and the pathwise bonus bound. A scripted arithmetic negative control with 12 quiet units overspends by $1/17$ when the *whole* supply mean is reused, but leaves $1/18$ slack with the residual rule. [Output](all_drift_pool_check.json).

This is a proof for the tagged-read protocol with fresh independent-in-the-sense-of-separate records (the record sequence need not be statistically independent), observable mode changes, fixed packet width and cumulative loss. It does not say a real sensor supplies such feedback, solve active inference for arbitrary evolving worlds, or charge the full physical costs of computation. The finite minimax and online projection background and related prior work are documented in the [base](README.md) and [finite-menu](TIERS.md) notes. No claim of literature priority is made.
