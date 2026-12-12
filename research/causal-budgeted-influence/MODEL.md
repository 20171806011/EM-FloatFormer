# The rule, the payoff, and what is public at each step

Let $A\subseteq\{0,1\}^n$ be a specified event. A controller knows the entire event before it starts. Only the finalized word is tested for membership. Initially all independent proposals are fair. At each position the controller knows the finalized prefix, its earlier observations and decisions, its remaining budgets and the time. It has no access to future random variables.

Fix $0\le\lambda\le1$, $p=(1+\lambda)/2$. Before a new proposal is seen the controller must choose between:

* **Pre.** If a pre opportunity remains, spend one, choose a desired bit, and emit that bit with probability $p$ or its opposite with probability $1-p$. There is no post decision on this position.
* **See.** Observe a fresh fair proposal. Either retain it **unchanged with no expenditure**, or, if a post opportunity remains, spend one and toggle the proposal with probability $\lambda$. Failure leaves the same bit but the opportunity is still spent. The finalized bit is observed.

The pre and post budgets $r,s$ are nonnegative integers, separately enforced on **every path**, with at most one paid opportunity per position. Unused opportunities are allowed. Attempts use fresh independent randomness. Even if $r+s>n$, there are still just $n$ positions: there is no extra move at the end, no repeated editing of the same bit, and no rounding of $r+2s$ into a new physical budget. Each of $r,s$ may individually be clipped at $n$ without changing the feasible strategies. The saturated law below is stronger.

Equivalently a pre opportunity privately chooses between a forced target (probability $\lambda$) and fair output. There is no pre view of a fair proposal before the target decision. Revealing which component was used after the fact cannot improve the optimum because all future randomness is independent and the continuation problem depends only on the actual output prefix and remaining opportunities. The same reasoning allows arbitrary private randomization of the choice rules: an average cannot beat the best deterministic choice.

**Timing conventions matter.** An independent redraw *before* seeing a fair bit, or deciding in advance merely to toggle it, gives another fair bit and no gain by itself. A post attempt at $\lambda=1/2$ is exactly an independent redraw that **must be accepted**, conditional on the proposal. It is not a free look at two bits followed by a choice. At $\lambda=1$, post is a genuine change if triggered, while pre forces its desired bit. The pre and post resources are not a single pool. A quota on successful changes only, a fixed set of edit positions, a total number of positions viewed, or an expected expenditure constraint defines a different problem.

## Event-wise value and fixed-mass minimum

For a fixed event write $x(A)=2^{-n}|A|$, and let $V_{r,s}(A)$ be the maximum final success probability, with the strength understood. This is **one-sided**. It is not a maximum over two signs of bias. For a prescribed number $m$ of successful leaves define
$$
 W_\lambda(n,r,s,m)=\min_{|A|=m} V_{r,s}(A).
$$
At balance, for $n\ge1$, the excess is
$$
 D_n(r,s,\lambda)=W_\lambda(n,r,s,2^{n-1})-\tfrac12.
$$
Minimum over events and maximization by a controller informed of that event are in this order. There is no claim about a controller unaware of $A$. No independence or symmetry of the sections of $A$ is assumed.

## Exact Bellman equation

If $L,R$ are the zero and one sections, abbreviate $X_{i,j}=V_{i,j}(L)$ and $Y_{i,j}=V_{i,j}(R)$. Define $T_q(a,b)=qa+(1-q)b$. Terminal values are the membership indicator. The post-observation branch has value
$$
 \begin{aligned}
 H &=\tfrac12\left[\max\{X_{r,s}, T_\lambda(Y_{r,s-1},X_{r,s-1})\}
       +\max\{Y_{r,s},T_\lambda(X_{r,s-1},Y_{r,s-1})\}\right].
 \end{aligned}
$$
At $s=0$ drop both trial terms. The node value is the maximum of $H$ and
$$
 T_p(X_{r-1,s},Y_{r-1,s}),\qquad T_p(Y_{r-1,s},X_{r-1,s}),
$$
dropping the latter two at $r=0$. The keep choice retains the full budget, whereas even the failed-trial continuation uses $s-1$. The maximizing pre decision lies **outside** the half sum. Putting it inside would let the controller inspect the bit before deciding to pre-spend.

Proof: every strategy's first decision and conditional continuation are bounded by the corresponding terms, by induction. Conversely splice optimizing child rules separately at each decision and output. Distinct branches need only meet the pathwise constraints on their own paths. [Mixed.lean](Mixed.lean) defines these choices, rules and semantics; [Rules.lean](Rules.lean) proves both implications, including attainment.

## Boundary cases

No opportunities or $\lambda=0$ leaves the fair value unchanged. An event testing a single specified bit has value $p$ with any nonzero budget, by using one opportunity in the appropriate mode. If $r+s\ge n$, the value of **every** tree is the fully available recursion
$$
 V(A)=T_p\big(\max(V(L),V(R)),\min(V(L),V(R))\big).
$$
Indeed both a pre tilt and a post switch on only the less favorable proposal implement that conditional law. All child continuations are fully covered, including after a failed attempt. Neither mode can improve it. See [saturated](Saturation.lean).

For every mass the saturated value is at least $x+\lambda\min(x,1-x)$. To see this, the two child masses are $x\pm d$. The tent function $a\mapsto\min(a,1-a)$ loses at most $d$ on either child. Tilting toward the larger fair mass increases the expected linear part by $\lambda d$. This proves the bound by induction with fixed profile. At $x=1/2$ the coordinate attains it, so **the saturated balanced excess is exactly $\lambda/2$**, including the boundary $r+s=n$. The case $n=0$ has no balanced event and only terminal values. See [Flood.lean](Flood.lean).

With exactly one pre opportunity and no post, every fixed event satisfies $V^\lambda_{1,0}=x+\lambda(V^1_{1,0}-x)$. For any fixed strategy the only expenditure, if made, is a mixture of forcing and fair output. The decision to spend cannot depend on that current mixture outcome; before it the process is fair, and after it no further spend is available. Maximizing preserves this interpolation. [One.lean](One.lean) proves it by Bellman induction. The same elementary mixture argument works for one post alone. It does not extend to several opportunities by naive interpolation.
