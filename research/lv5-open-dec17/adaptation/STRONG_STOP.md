# Stronger endpoint control: an observer who can wait

This supplement uses **exactly the same input and resource hypotheses** as [the bank theorem](README.md). The packet and mode sequence is still oblivious, not an adaptive opponent; we now let a reporting observer inspect all realized errors, even privately randomized ones. The strategy is evaluated on its hypothetical uninterrupted trajectory. Only the time at which its realized running loss is sampled is changed; the observer cannot force a different action, ask a second question or change a record.

Replace the original objective for each class by
$$
J^\star=\lim_{N\to\infty}\sup_{\text{fixed admissible sequences}}
\mathbb E\sup_{t\ge N}\frac{1}{t}\sum_{j=1}^t\ell_j .
$$
This is stronger than any almost surely finite stopping rule bounded below by $N$. It is not a bound on the conditional error of a single question or the mean conditional on a rare adverse event. The lower bounds in the base paper remain true since a deterministic endpoint is an allowed choice. The upper values are unchanged. The same strengthening holds for the two-cap frontier in [PARETO.md](PARETO.md).

## 1. One price epoch, sharpened

For a fixed service ratio $s>0$, let an epoch have at most $b$ misses, $\eta=1/\lceil\sqrt b\rceil$ and $Q'=(Q+z-s)_+$. As in the base paper, condition on a fixed forecast path independent of the code draws. At $Q\ge M=1/(\eta s)\ge1$, the price rule gives
$$
\mathbb E[z\mid\mathrm{past}]\le 1/(\eta Q)\le s
$$
since $L(\eta Q)\le1$ by never requesting. Hence for $Y=(Q-M)_+^2$ we have $\mathbb E[Y'-Y\mid\mathrm{past}]\le1$: above $M$ use the squared increment and nonpositive drift; below $M$ the next overshoot is at most 1. Stopping at the first crossing of $M+y$ bounds the probability of any such crossing by $b/y^2$. Integration gives
$$
\mathbb E\max_{j\le b} Q_j\le M+2\sqrt b,
\qquad
\mathbb E Q_j^2\le2M^2+2b .
$$
If an epoch has fewer than $b$ misses, restrict all sums to that many.

Let $D_j=e_j+\eta(Q_j^2-Q_{j-1}^2)/2$. Its conditional expectation is at most $F(s)+\eta/2$. The squared increment in the potential is bounded in absolute value by $2Q_{j-1}+1$ (because the debt changes by at most one). Thus $\mathbb E D_j^2\le C_s$, using the displayed second moment bound and $\eta^2 b\le1$. Doob's $L^2$ maximal inequality applied to the partial sums of the martingale differences $D_j-\mathbb E[D_j\mid\mathrm{past}]$ gives
$$
\mathbb E\max_{k\le b}\left[\sum_{j\le k}e_j-kF(s)\right]_+
\le 2\sqrt{b C_s}+b\eta/2 .
$$
The telescoping terminal potential is nonnegative. The maximum positive request discrepancy has the same order by the first display on $Q$. Thus both maxima are $O_s(\sqrt b)$; the earlier $O(b^{3/4})$ bounds were sufficient but not sharp for this purpose. For $s=0$ use the ordinary minimax code with no requests (at price 1 any request may be replaced without increasing scalar cost); the bounded martingale argument then applies directly.

## 2. Bank and two-cap controllers

In the bank case with $\kappa\le\gamma$, sum the two expected maximum bounds over the dyadic miss epochs through $T$; their square roots form a geometric progression with sum $O(\sqrt T)$. In the two-cap case use three separate such sums; the transition discrepancy $D_T$ of the uniform-versus-sticky forecast is already bounded by $O(\sqrt T)$ in expected maximum. The prefix service and intended-loss envelopes are therefore valid with $O(\sqrt T)$ expected **maximum** positive excess in each cap class, not just at one $T$. Greedy refusal is bounded by the peak service shortage. In either case, writing $v$ for its claimed bound gives
$$
\mathbb E\max_{t\le T}\Big[\sum_{j\le t}\ell_j-tv\Big]_+\le C\sqrt T ,
$$
uniformly in the fixed inputs. On intervals $2^k N\le t<2^{k+1}N$, divide by $2^kN$ and sum the geometric series to obtain
$\sup_{\rm inputs}\mathbb E[\sup_{t\ge N}(\sum_{j\le t}\ell_j/t-v)_+]\le C'/\sqrt N$.
For $\kappa>\gamma$ use the finite upper value below and infimize. Constants can depend on the fixed task and positive service ratios; this is not a uniform estimate as $s\downarrow0$.

## 3. Fixed finite controller

Fix the block length $b$. On any fixed input path the complete block losses are independent across blocks: the sticky mode after each tick is fixed by the input, the forecast and debt reset, random draws are fresh, and earlier block surpluses are never consulted. For miss blocks the grouping itself is deterministic because the prediction is sticky. In time blocks it is deterministic by construction. Each block loss lies in $[0,b]$, and the sharpened epoch argument bounds cumulative *expected* block loss through time $t$ by $t(v+C_s/\sqrt b)+O(b)$ using the same two comparators as in the base theorem. The first and unfinished blocks cost at most $2b$. The expected maximum absolute centered sum across at most $T/b$ complete blocks is at most $2\sqrt{bT}$ by Doob's inequality. The same dyadic argument gives a uniform upper value
$$
v+C_s/\sqrt b+O(\sqrt{b/N}+b/N).
$$
First send $N$ to infinity, then infimize over fixed $b$. This proves the stated finite-controller value for $J^\star$ without claiming exact attainment by one finite machine. The update uses $O(\log b)$ bits of counters at fixed task and rational parameters; achieving an additive $O(\epsilon)$ in asymptotic risk by this route requires only $O(\log(1/\epsilon))$ counter bits in addition to the fixed code index. This is an upper bound, not a matching finite-memory approximation lower bound.

## 4. Separate implementation check

[adaptive.py](adaptive.py) implements the base three-class adaptive code with a one-bit data label and a controller-held code index. No past correct/incorrect flag enters its update. A fixed test trajectory changes mode every fourth tick and the agent predicts the previous mode; the trajectory is a mechanism check, **not** the adversarial uniform burst in the converse. Five traces of 1,048,576 ticks were tested with $a=1/16$, $s=1/4$. On the half-heavy, half-soft distribution, intended loss per miss was 0.049707 and actual loss per miss 0.050230; all five traces stayed within their prefix budgets. [Raw results](adaptive.json). No training, real sensor data or new blind claims. The tail estimates above are written mathematical arguments, not formally verified by this run.
