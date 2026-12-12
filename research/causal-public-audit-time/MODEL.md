# Audit timing and the four fixed worlds

## Experiment

A horizon $T\ge1$ and controller $P$ are known. The world $h=(h_0,h_1)\in\{-1,+1\}^2$ is fixed for the entire experiment. A test is a table of decisions on public histories. We require a guarantee simultaneously for every pair of a world and a table. In looking for a bad pair, a different table may be designed offline for each world. There is no live world observation, no replacement of $h$ on branches and no access to a hidden random point.

A launch label $U$ has a specified finite law, independent of the world and the controller's private source. Both parties observe it. For the sharp upper bounds we allow $U=(O,G)$ with $O$ a uniform orientation in $\{-1,+1\}^2$ and $G$ an independent uniform index with $T$ values. A fixed cut is chosen **before** this draw, not after seeing the label. A worst case conditional on each value of $U$ is a different problem.

At every stage:

1. From the public past the evaluator selects $q_t\in\{0,1\}$. If judging one predictable audit, it decides whether to spend that audit now, at the latest on round $T$. It may choose the question jointly with this decision.
2. The question alone is announced. The controller chooses $a_t\in\{-1,+1\}$ using the public history, that question and its private source. The audit decision is not an input.
3. A fresh fair truth is read perfectly on a hit $a_t=h_{q_t}$; otherwise the sign is independent fair noise. The action and the resulting raw sign $Z_t$ are public. Neither the truth nor correctness, reward or audit feedback enters future decisions.

It suffices that each $Z_t$ is conditionally fair given the private source, world, past and chosen action. Then the whole sign word can be sampled in advance independently, with one symbol revealed after each action. For a given query table the transcript law is independent of $h$. Tests may also be randomized independently; conditioning on their coins reduces to deterministic tables.

We charge private randomness but not the public archive, time index, tests of the source or computation. For a $K$-atom source the weights are chosen along with the controller, independently of $U,h$. A hard $r$-bit tape is uniform on $2^r$ points; presampling covers any procedure reading at most $r$ fair bits on each run. This is not an expected-length model. A point of zero mass is discarded.

## Three distinct losses

Write $\ell_t=-h_{q_t}a_t$. For a fixed stage its expected hit deficit from $1/2$ is $\mathbb E\ell_t/2$. Define

$$
 D_{\rm total}=\tfrac12\max_{h,A}\mathbb E\sum_{t=1}^T\ell_t,\quad
 D_{\rm fixed}=\tfrac12\max_{t,h,A}\mathbb E\ell_t,\quad
 D_{\rm audit}=\tfrac12\max_{h,A,\tau}\mathbb E\ell_\tau .
$$

Here $A$ is a causal question table and $\tau$ a compulsory predictable audit: $\{\tau=t\}$ is determined before $a_t,Z_t$. The fixed-cut index means a single stage, **not** a partial sum or a minimum over prefixes conditional on their realization. The total is **not divided by $T$**. Always $D_{\rm fixed}\le D_{\rm audit}$ and $D_{\rm total}\le T D_{\rm fixed}$. These deficits are nonnegative by the world-complement symmetry.

At a reachable prefix $x$ before the question let $b_j(x)$ be the signed mean answer if the next question is $j$, using the posterior private source at that prefix. These are counterfactual tests on the same source fiber. Write

$$
 W(x)=\max(|b_0(x)|,|b_1(x)|),\qquad
 L_h(x)=\max(-h_0 b_0(x),-h_1 b_1(x)).
$$

For a compulsory audit at a specified stage, the evaluator can choose a prefix table then ask the locally worse question. For an adaptive audit it can choose whether to wait. The actual signed-loss Bellman recursion in each fixed world is

$$
 V_h(x)=\max\{L_h(x),\max_q \mathbb E[V_h(x,q,a,Z)\mid x,q]\}.
$$

At the last stage use only the first argument. For a fixed cut use only continuation before the cut and only the first argument at the cut. In both cases the root answer is $\max_h\mathbb E_U V_h/2$; never $\mathbb E_U\max_h V_h/2$. Replace $L_h$ by $W$ in the same recursion to get the unsigned bias value $B$ after averaging $U$.

**Sharp sandwich, for either timing rule:**

$$
  B/4\ \le\ D\ \le\ B/2 .
$$

The upper bound follows pointwise. For the lower bound, fix a table attaining $B$, including how it reaches the stopping prefix. Use precisely this reference path law for all four worlds until the audit. For real $x,y$,
$$
 \frac14\sum_h\max(-h_0 x,-h_1 y)=\frac12\max(|x|,|y|).
$$
Indeed, if $|x|\ge|y|$, two terms are $|x|$ and the other two cancel. Apply the identity at the audited prefix. Each world can have its own final-question rule. The resulting four **global** expected deficits average to $B/4$, hence one fixed world suffices. The same argument works with a specified set of compulsory, prohibited or optional audit times and a mandatory fallback at the end. See [Audit.lean](Audit.lean) and [Launch.lean](Launch.lean).

Both endpoints occur. No private entropy and constant response $O_q$ give $B=1$ and both deficits $1/4$. If the same response flips on every repeat of its coordinate and $T\ge2$, the second question can force a miss: if an initially wrong coordinate exists ask the other one first, then that coordinate. If both are correct, ask the same one twice. Both deficits are then $1/2$ with the same $B=1$.

## Without a public launch

The lower bounds remain valid by taking a single launch label. Upper constants may change. With no private randomness and no launch, the first answer to a specified question can be made wrong with certainty by one fixed world; both single-stage deficits are $1/2$.

A separation persists with no launch even for **one missing bit**. Let $m\ge2$, $T=m+2^m$ and $r=T-1$. Use $m$ charged private fair bits as the first $m$ actions, ignoring questions. Those public actions index exactly one of the next $2^m$ slots. In that slot answer $O_q$, with $O=(Z_1,Z_2)$; in every other slot use a new private fair bit. The schedule and orientation are known by the end of the prefix. The total number of paid bits is $m+2^m-1$. Even when earlier queries adapt to these outputs, the index and $O$ are independent uniform for every fixed world.

This program has
$$
 D_{\rm fixed}=1/(4\cdot2^m),\qquad D_{\rm total}=1/4,\qquad D_{\rm audit}=3/8.
$$
At any specified suffix stage the marked-slot probability is $2^{-m}$; on the mark a worst question hits only when both directions agree, with probability $1/4$. For a predictable audit wait until the prefix is complete. On disagreement take the sure miss. Otherwise take an unmarked fair action. Auditing during the prefix cannot improve this test: a fair-stage hit probability is $1/2$, and the described suffix rule is conditionally no better for the controller on any realization.

There is also a separation of **optima** in this no-launch model. The fixed-cut optimum is between $1/(4T)$ and $1/(4\cdot2^m)$. The predictable-audit optimum is $\Theta(T^{-1/2})$. For completeness, the [earlier finite support estimate](https://github.com/20171806011/EM-FloatFormer/blob/e8d827bfff7581362844823672cac1fdde1976d5/research/causal-approximate-freshness/HARD.md) gives a reference stopping charge at least $\sqrt{(T-r)/T}/12$. It is no larger than $B$, so $D_{\rm audit}\ge\sqrt{(T-r)/T}/48$. Its uniform padded-tail word has nonnegative conditional means with constant conditional next mean and initial mean at most $6\sqrt{(T-r)/T}$. Emit this word ignoring questions: $B$ equals its initial mean, hence $D_{\rm audit}\le3\sqrt{(T-r)/T}$. The exact public-launch formulas are not needed for this order separation.
