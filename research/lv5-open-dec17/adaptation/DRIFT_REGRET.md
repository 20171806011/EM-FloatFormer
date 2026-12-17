# What is the irreducible price of not knowing the drift law?

This is a consequence and numerical application of [the continuum theorem](CONTINUUM.md), not a change of model. The agent is not told a horizon, a drift cap or a future task. Costs and guarantees refer to the specified tagged-read protocol with all-path prefix spending. A single policy is tested on every class. No physical or trained-model experiments are claimed.

## 1. General regret law

Use the notation of the theorem. Write $s_*=G(0)$ and assume $0<b=a/\gamma<s_*$. For $a=0$ or $a/\gamma\ge s_*$ the informed optima are already achievable simultaneously: use no purchases in the former case, or service $s_*$ at every miss in the latter, with the predictor and ledger of the theorem. We compare **absolute excess error**, not a ratio that would divide by zero on easy tasks.

The informed value from the [base note](README.md) is
$$
V(p)=pF(\min(1,a/p))=\max_{0\le\lambda\le1}\{pL(\lambda)-a\lambda\},\qquad V(0)=0 .
$$
Consequently $V$ is convex, nondecreasing and $f_0$-Lipschitz. The same value extends to real caps by sandwiching between rational ones. For any controller $\pi$ write
$$
\Delta(\pi)=\sup_{0\le p\le\gamma}\{J_\pi(p)-V(p)\}.
$$

**Fixed state.** If $\pi$ has any fixed number of boundary states (no free clock), the best infimum is
$$
D_{\rm fin}=\max_{0\le p\le\gamma}\{pF(b)-V(p)\}.
$$
The lower bound is the broad-safety finite-state theorem, applied to each cap. Its block predictor and fixed-length block credit policy are independent of $p$, and the additive approximation error tends to zero uniformly as the chosen block length increases. This proves the equality of infima without claiming a single fixed machine attains its infimum. The value is positive, e.g. at $p=a/s_*$. Convexity of $F$ gives
$$
p[F(b)-F(a/p)]\le(\gamma-p)[F(0)-F(b)]
$$
for $p>0$, extending $F=0$ beyond $s_*$. Hence $D_{\rm fin}<\gamma[f_0-F(b)]$ since the positive maximum occurs at some $p>0$.

**Growing state.** Define
$$
D_0(x)=xF(b+a/x),\quad d_0(x)=(D_0)'_-(x)\quad(x>0),\quad D_0(0)=0 .
$$
For $\delta\in[0,D_{\rm fin}]$ set
$$
h_\delta=\min_{b\le s\le s_*}\{F(s)+\delta s/a\},\qquad
e_\delta(x)=\max\{h_\delta,\ d_0(x)+\delta/\gamma\},\qquad
\mathcal A(\delta)=\int_0^\infty [G(e_\delta(x))-b]_+\,dx.
$$
Then the best uniform excess with growing counters is
$$
\boxed{D_*=\min\{\delta\in[0,D_{\rm fin}]:\mathcal A(\delta)\le a\}.}
$$
It satisfies
$$
0\le D_*<D_{\rm fin},\qquad
D_*=0\quad\Longleftrightarrow\quad F\text{ is affine on }[b,s_*].
$$

**Derivation.** The target $J_\delta=V+\delta$ becomes
$D_\delta(x)=D_0(x)+\delta(1+x/\gamma)$ in exposure coordinates. The endpoint slope cap is inactive because $F(b)+\delta/\gamma<f_0$. This is a convex obstacle lifted at the origin. Its greatest convex minorant pinned at zero starts along the line of minimum slope $D_\delta(x)/x$ from zero, then follows the obstacle from tangency onward. If the minimum occurs only at infinity the whole minorant is that ray. Indeed any pinned convex competitor is below the chord up to contact and below the obstacle afterwards. Minimizing over $s=b+a/x$ gives exactly $h_\delta$, including the limiting point $s=b$. The left derivative of the minorant is $e_\delta$ except possibly at isolated contacts, irrelevant to integration. Now apply [the area test](CONTINUUM.md).

At $\delta=0$ the minorant is $D_0$. Up to $x_0=a/(s_*-b)$ it vanishes, forcing service $s_*$. The available bonus $a$ is exhausted exactly at $x_0$. For the remaining tail to need zero bonus requires $d_0(x)\ge F(b)$ almost everywhere after $x_0$. Yet $d_0$ is nondecreasing with limit $F(b)$, so this happens exactly when $D_0$ is affine after $x_0$. Substituting $s=b+a/x$ gives precisely affinity of $F$ on $[b,s_*]$.

For $\delta>0$ the area has bounded support because $d_0(x)\to F(b)$. It is continuous in positive $\delta$ by domination on a common compact interval locally, and converges to $\mathcal A(0)$ as $\delta\downarrow0$ by monotone convergence. Raising $\delta$ by $d>0$ raises both terms in the maximum for $e_\delta$ by at least $d/\gamma$, so area decreases strictly while positive. At $D_{\rm fin}$ we have $D_\delta(x)\ge xF(b)$ everywhere, thus $h_\delta\ge F(b)$ and the area is zero. Since $a>0$, this proves the strict finite-state gap and the stated minimum. When the zero-excess test fails, the positive optimum is the unique root $\mathcal A(\delta)=a$.

For computable rational tasks the optimum is implementable, not an infinite advice string: at positive rational $\delta<D_{\rm fin}$ the endpoint value of the pinned minorant divided by exposure converges to $F(b)+\delta/\gamma>F(b)$. Search for a finite exposure at which this quotient is already strictly above $F(b)$. Convexity then certifies zero remaining bonus; integrate the initial part by the effective secant method in the theorem. Strict inequalities $\mathcal A(\delta)>a$ or $<a$ can be certified by refinement. Search rational lower and upper bounds in parallel, allowing zero itself as an automatic lower bound; strict decrease and continuity give arbitrarily short brackets without deciding equality at any trial point. The search interval is available because $D_{\rm fin}$ is computable by the Lipschitz maximum formula. Thus $J_{D_*}$ is computable.

**Memory conclusion.** To beat $D_{\rm fin}$ by any fixed positive amount, one must beat the fixed-state value at an interior maximizing cap (or a sufficiently close rational cap). The path-shortening converse of the base note forces $\Omega(T)$ reachable states through $T$, i.e. at least $\log_2 T-O(1)$ persistent bits. The pooled construction attains $D_*$ with $O(\log T)$ bits, for a fixed packet problem. No analogous lower bound is claimed for an external credit meter the agent may query for free.

## 2. An exactly solvable one-bit classification task

Use two modes, $\gamma=1/2$, and $a=1/18$ so $b=1/9$. Each fresh record is class $0,1,2$; the query asks for its class. The record label has one bit. Incorrect answers cost $1,1,1/5$ respectively. The entire fallback curve is
$$
L(\lambda)=
\begin{cases}
2\lambda/3 & 0\le\lambda\le1/10,\\
\lambda/(1+5\lambda) & 1/10\le\lambda\le1/2,\\
1/7 & \lambda\ge1/2,
\end{cases}\qquad
F(s)=
\begin{cases}
1/7-s/2 & 0\le s\le4/49,\\
(1-\sqrt s)^2/5 & 4/49\le s\le4/9,\\
1/15-s/10 & 4/9\le s\le2/3,\\
0 & s\ge2/3.
\end{cases}
$$
For low prices isolate a uniformly random class and request on the other label. Against a uniform prior any two ordinary labels incur at least $1/15$, and one ordinary label plus the request loses at least $2\lambda/3$. For high prices omit one class at random with probabilities $(1,1,5)/7$, correctly coding both others. The same distribution as a task prior gives weighted wrong-answer mass $1/7$ on each class; a request instead of one ordinary label cannot do better at price at least $1/2$. More explicitly, with only one ordinary answer the two remaining classes cost at least their prior probabilities times the lesser of their error cost and the price, summing to at least $1/7$. The middle-price mixture and dual prior are proved in [the two-cap note](PARETO.md). Maximizing $L(\lambda)-\lambda s$ yields the displayed $F$.

Here $F(b)=4/45$ and $D_{\rm fin}=2/225$: in the curved range $V(p)=(\sqrt p-\sqrt a)^2/5$, and $V'(9/50)=4/45$. Convexity proves this is the maximizer of $pF(b)-V(p)$, including all other branches.

For $\delta$ in the bracket below, $h_\delta=12\delta$ by minimization at $s_*=2/3$ (the last nonflat slope of $F$ is $-1/10$ and $\delta/a<1/10$). Write $A=1/10$ and $B'=1/6$. The needed slope is
$$
e_\delta(x)=
\begin{cases}
12\delta,&0<x\le A,\\
1/18+2\delta,&A<x\le B',\\
\frac15\left[\frac{10}{9}-\frac{4x+1}{\sqrt{18x(2x+1)}}+10\delta\right],&x>B'.
\end{cases}
$$
Thus $G(e_\delta)=2/3-120\delta$ on the first piece, and $(1-\sqrt{5e_\delta})^2$ on the rest. The bonus vanishes once $5e_\delta$ reaches $4/9$, before $x=1$. The last piece of $e_\delta$ is increasing concave (differentiate the displayed expression), so the positive part of the inverse minus $b$ there is convex: the inverse is convex decreasing and the maximum with zero preserves convexity.

**Strict certificate.**
$$
\boxed{0.00171225021 < D_* < 0.00171225024 .}
$$
The corresponding point where the bonus first vanishes has drift
$0.31807420<p<0.31807421$. This is a threshold for the **marginal allocation** in exposure space, not a declaration that the controller has detected a new world.

[all_drift_check.py](all_drift_check.py) integrates the first two pieces directly and bounds the last piece on $[1/6,1]$ by composite midpoint and trapezoid sums with 65,536 subintervals. It encloses square roots by integer arithmetic at scale $10^{20}$ and compares exact rational totals to $a=1/18$. At the lower trial the area is in $[0.0555555557854049,0.0555555558046852]$; at the upper trial in $[0.0555555552880821,0.0555555553073634]$. These are outward-rounded bounds. The code separately checks the branches and the endpoint where bonus vanishes. [Full rational outputs](all_drift_check.json). The numerical estimate preceded the certificate; it was not a blind empirical prediction.

## 3. What was executed

[all_drift_agent.py](all_drift_agent.py) runs the one-bit classifier, projected two-sensor predictor, scalar residual account, changing-service debt code and actual ledger at the **upper rational trial**. Nature chooses a fixed mode and packet path for each seed; the controller receives no cap or endpoint. The run contains ten paths of 65,536 ticks, including zero changes, the clipped fair burst and an all-switch out-of-range stress. There is no unknown-parameter or statistical guarantee inferred from ten seeds. All 655,360 prefixes passed the implemented admission, balance, mode, virtual debt, and conservative service checks. At $p=159/500$ the run had 20,874 misses, 3,808 intended purchases and 3,633 actual payments. At the stress cap 1 all 32,945 misses were overflow and only baseline service was scheduled. [All ten outputs](all_drift_agent.json). Individual realized finite-time losses can exceed the asymptotic bound.

The script uses a special faster implementation rather than the deliberately general inverse search. It deposits conservative approximations to the increments
$$
N_{\rm old}\int_{x_{\rm old}}^{x_{\rm new}}\rho(y)\,dy+
 (N_{\rm new}-N_{\rm old})\int_0^{x_{\rm new}}\rho(y)\,dy.
$$
Both vanish beyond $y=1$ in their integrands. The constant pieces are integrated separately. On $[1/6,1]$ the bonus is Lipschitz and decreasing; each calendar epoch of length $d$ uses right rectangles of width at most $1/\lceil\sqrt d\rceil$ and downward integer rounding at scale $9\cdot2^{2j+12}$ in epoch $j$ ($d=2^{j-1}$). The square-root inputs are bounded away from zero, so those interval errors are $O(1/\mathrm{scale})$. The arriving mass on $[0,1]$ through that epoch is at most $2d$. Thus total deposit error per epoch is $O(\sqrt d)$. For residual error $r$ and withdrawal error $\tau$, the same nonexpansive update as in the theorem gives $|r-\tau|+|\tau|\le|r|+2/\mathrm{scale}$ before deposits. Hence total absolute bonus error through $T$ is $O(\sqrt T)$. This uses no table of historical quadrature nodes. The replay seeds are pseudorandom implementations, not independent evidence for a mathematical minimax lower bound.

Reproduce with standard-library Python from this directory:

~~~sh
python3 -B all_drift_check.py
python3 -B all_drift_pool_check.py
python3 -B all_drift_agent.py
~~~

The [independent pool enumerator](all_drift_pool_check.py) is described in the [general theorem](CONTINUUM.md). Nothing here implies that electromagnetic samples supply a tagged null, exact repeat measurement or free mode telemetry. The operational lesson is narrower: in a model with those capabilities, adaptation to an unknown drift promise has a positive, computable excess unless the relevant memory-versus-read curve is affine.
