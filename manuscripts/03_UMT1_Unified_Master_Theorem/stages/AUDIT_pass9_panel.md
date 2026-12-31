# Pass 9 · interrupted parity service at one scalar tariff

**Verdict: RG6, RG7, RG7a pass under their specified worst-prefix experiment.** I attacked the supplied-prefix and tie semantics, the discontinuities in the price-feasibility test, the proposed replacement of a truncated test by a full one, the continuum extension at both clipping boundaries, and simultaneous weak-signal and long-panel limits. I found no blocking error. The strongest easy-to-misread qualification is that the prefixes may be supplied even where an earlier controller would already have stopped. I would make the **exogenous or nonanticipating** convention on supplying those prefixes explicit. Choosing which prefix to show after looking at unseen replies and leaking that choice is not this experiment.

The inspected [RG source](M1e_regret.md) had SHA-256 prefix 36DFB63CD922E77B. I also checked the price correspondence against [FW1–FW2](M2c_cushion.md). My [independent checker](../repro/check_referee_panel.py) uses no project imports and computes logarithms by directed integer bounds. The extra finite examples and uniform bound below are cross-checks, not assumptions for the manuscript.

## 1. What is optimized

Condition on a fixed prefix of length $d-r$, with its cost sunk. A strict subpanel has uniform conditional probability for every sign, by summing over a missing parity factor. For an adapted order of distinct addresses the same assertion applies on each cylinder if the order itself depends only on known data and independent coins. Thus every unfinished bias has the same magnitude $m$. On completion multiply by the known prefix parity and the remaining product is a sign with conditional mean $\beta z$. Conditional on this product the remaining $r-1$ free signs are uniform and independent of truth. This works also at $r=1$, where the remaining experiment need **not** itself have positive total correlation. The $\delta$ in RG6 is that of the **original** $d$-sign channel conditional on the truth; it is $\Phi(\beta)$ because each of its original one-column laws is uniform.

Before the final reply, a partially buying plan can adapt to independent randomness but not to an informative reply. Backward induction is important: with $r$ steps available, buying once leaves the same information gain $J(m)$ available for $(r-1)c$ at either sign. If the optimal successor would stop, buying once loses $c$; otherwise completion's net is $J(m)-rc$. At a buy tie the continuation after one sunk read is strictly better than stopping thereafter. If $r>H$ a literal forced-termination lookahead sees no gain at all, so positive cost forces the initial stop. These facts hold for the information policy re-solving at each node, not just for a precommitted plan.

For decision risk the posterior absolute mean after completing has expectation $(|m+\beta|+|m-\beta|)/2=\max(m,\beta)$, hence the gross bit improvement is $(\beta-m)_+/2$. Subtracting $r(\beta-t)/(2d)$ gives exactly $[t_r-\min(m,\beta)]/2$. Its two sign regions are separated at $t_r\in(0,\beta)$. For $J(\beta)<rc<J(0)$ the worst loss is attained on the information indifference surface by taking the wrong optimal-information action there. For $rc\ge J(0)$ the worst miss is at zero bias; at equality the unfavorable tie is to stop. For $rc\le J(\beta)$ overbuying has worst cost $r(\beta-t)/(2d)$ attained at $\beta$, using buy at equality. No extra factor of two or charge for the supplied prefix appears. At fixed $m$ a symmetric preliminary binary observation of a fair source can realize both posterior signs; the example need not condition on an exceptional posterior of zero probability.

Inverting the twice-regret inequalities gives the weak half-line tests stated in RG6. At $t_r+a=\beta$ the lower condition actually disappears, not $c\ge J(\beta)/r$. At $t_r-a=0$ the upper condition disappears as well. In particular an active constraint may vanish **discontinuously** as the tolerance increases even though the error as a function of the price is continuous. The test avoids both endpoint traps. Perfect uniform matching requires all $J(t_r)/r$ to agree. Since $J(\beta)>0$ and $J(\beta-\omega y)$ is concave on $0\le y\le1$, for $x<y$ positive the chord from zero gives $J(\beta-\omega x)>(x/y)J(\beta-\omega y)$. Thus even the first two ratios prevent perfect matching.

## 2. Why truncation cannot beat the full-price optimum

At $r=H+1$ the zero-bias missed gain is $t_{H+1}/2$, also the worst among invisible completions. To test the nontrivial converse, start with an arbitrary truncated price $c$. For a full test with $c'=\max(c,\delta/(H+1))$, the newly visible long completions have $rc'\ge\delta$ and cause at most that same missed gain. For shorter ones, increasing a price cannot increase overbuy harm. If $c'>c$, every $r\le H$ has $rc'=r\delta/(H+1)$, and
$$
 J(\beta(1-r/(H+1)))\ge (r/(H+1))J(0)+(1-r/(H+1))J(\beta)\ge rc'.
$$
This gives the required lower bound on $A(rc')$ **directly**, without any slope bound at $J(0)$. Consequently each newly missed decision costs at most $r t_{H+1}/(2(H+1))$. The case $H=0$ has no such shorter comparisons. This validates the substitution and therefore the exact maximum in RG6.

The FW2 stage charges remain positive and have the required cumulative prices; they need not be equal to one another. For a controller started only at the root, the scalar price $J(t)/d$ also works at full lookahead. Any chosen first purchase implies $m\le t$; after that, both tests strictly buy. This observation is consistent with the impossibility for all supplied prefixes. It does not give an impossibility for all policies or for a single root-reachable set.

## 3. Independent continuum derivation

For an allowance $a$ on **twice** the regret, assume $0<a<\omega$, and let $p=dc$. The common upper obstruction on the total price comes from improving decisions that would be missed:
$$
 U(a)=\inf_{0<y\le1:\,\beta-\omega y>a}
                 \frac{J(\beta-\omega y-a)}{y}
      =
 \begin{cases}
 J(t-a),&a<t,\\
 \omega\delta/(\beta-a),&a\ge t .
 \end{cases}
$$
The ratio decreases by the same intercept-and-chord argument. At an open endpoint take the limiting value. The opposite obstruction is
$$
 L(a)=\omega\sup_{t+a\le m<\beta}\frac{J(m)}{\beta+a-m}.
$$
Indeed in the lower constraints put $m=\beta-\omega y+a$. Feasibility is exactly $L(a)\le U(a)$. Equivalently, on the closed interval $[t+a,\beta]$ test whether the maximum of the concave function
$$
 G_a(m)=\omega J(m)-U(a)(\beta+a-m)
$$
is nonpositive. The closure at $\beta$ is legal by continuity for $a>0$. This is how I checked the price and regret brackets: at a rejected tolerance give one positive value of $G_a$; at an accepted one give an affine tangent nonpositive at **both** ends of the full interval. This does not fit a sampled curve or assume that $\beta$ maximizes it. The continuum tests include interior maxima and both forms of $U$.

To compare with RG7, a positive excess of the information threshold over the decision threshold has $A(yp)>t$. When $p\ge J(t)$ the latest possible time fraction giving that magnitude $m$ is $J(m)/p$, including the top plateau, proving the $F_+$ formula. The negative excess is maximized at the end of the curved part or at $1$, whichever comes first: on the first segment it is convex, starts at zero, and the indicated terminal value is nonnegative. On a subsequent zero plateau it decreases. $F_+$ decreases strictly since $J(m)\ge J(\beta)>0$; $F_-$ increases strictly and is continuous at $\delta$. Earlier prices cannot reduce the excessive-buy obstruction. This proves the unique crossing and matches the independent feasibility interpretation. The derivative of the expression for $F_+$ is $1-\omega\beta\operatorname{atanh}(\beta m)/p$, confirming the stated clamped maximizer.

Finally, rounding $y$ down for excessive buys and up for missed buys leaves the $A$ term favorable and costs at most $\omega/d$ on the linear term. At zero the error is zero, so adding that comparison to the finite set costs nothing. The bounds hold for each fixed price, which is enough before taking the two infima. They require neither a joint optimizer of both grids nor derivative control around the lower clip.


## 4. Stronger finite sandwich as a stress test

Put $z=J(\beta)/\delta$ and $M=\min\{\omega,\beta/2\}$. Then
$$
        (zM-\omega/d)_+\le 2R_d\le 2R_\infty\le M,\qquad
        z\ge1-\beta^2 .
$$
For the continuum lower bound at $p\le\delta$, test $y=\min(1,J(\beta)/p)$ on the high plateau; this costs at least $\omega z$ in twice-regret. For $p>\delta$ test $y=J(\beta)/p,\delta/p$ at the two opposite clips. Twice-regret is at least
$$
   \max\{\omega z\delta/p,\ \beta-\omega\delta/p\}
   \ge \beta z/(1+z)\ge\beta z/2 .
$$
Combine with the grid bound. For the upper bound $p=J(\beta)$ always gives twice-regret $\omega$. If $\omega\ge\beta/2$ also try $p=2\omega\delta/\beta\ge\delta$: excess buying is bounded by $\omega\delta/p$ and missed buying by $\beta-\omega\delta/p$, both $\beta/2$. The series $\Phi(x)=\sum_{k\ge1}x^{2k}/[2k(2k-1)]$ follows by integrating the geometric series for $\Phi''(x)$. It gives $\Phi(\beta^2)\le\beta^2\Phi(\beta)$ and $\beta^2/2\le\delta\le\beta^2/[2(1-\beta^2)]$. In particular, writing $\alpha=t/\beta$ to avoid conflict with the tolerance,
$$
 \sqrt{1-\beta^2}\,(1-\beta^2-2/d)_+
 \le
 \frac{R_d}{\sqrt{2\delta}\min\{1/4,(1-\alpha)/2\}}
 \le 1 .
$$
Here $\omega\le2M$. This proves RG7a independently, even as a uniform relative estimate for $\alpha\in(0,1)$; no fixed separation from $\alpha=1/2$ is needed. The statement concerns this panel's dependence budget, not arbitrary channels with the same budget.

## 5. Outward arithmetic and finite controls

I used a grid of denominator $2^{150}$. Scale a positive rational into $[1,2]$ by a power of two. For $x$ on this interval put $s=1-1/x\le1/2$. Expand $\ln x=\sum_{j\ge1}s^j/j$ through $j=150$. At every floor multiplication the power loses less than two grid units by geometric contraction. Each term therefore loses less than three units, including the floor division. The tail is at most $2^{-150}/151$. Recombine powers of two with signed endpoint order. All printed source constants are enclosed using integer or rational operations; no analytic function calls or machine floating-point inputs are needed.

The continuum test above yields the following strict intervals for **twice** the regret, each with width $2\cdot10^{-12}$. The support is the rational point used for both the witness and the upper tangent, not a claim that every maximizing argument is rational.

| $\beta$ | $t$ | Lower endpoint for $2R_\infty$ | Support | Branch |
|---|---|---|---|---|
| $3/5$ | $2/5$ | .140101361974 | .6 | below $\delta$ |
| $3/5$ | $1/10$ | .237711207877 | .6 | above $\delta$ |
| $19/20$ | $2/5$ | .106367208433 | .813537234915541827 | below $\delta$ |
| $19/20$ | $1/10$ | .191152500566 | .698590995172403575 | above $\delta$ |

The first line and the corresponding bounds on $U(a)$ confirm both original reference intervals. I checked the signs at both original $m$ endpoints as well. A useful negative control: in this same $3/5,2/5$ experiment the sequence of finite full-depth regrets is **not** monotone. For $d=2,3$ let $a=\omega(d-1)/d$. The price interval at this allowance is nonempty. Any smaller allowance would require $c\ge J(\beta)/(d-1)$ and $c\le J(t-a)/d$, with the first quantity strictly larger. Thus $R_2=1/20$ and $R_3=1/15$. At $d=4$ the interval calculation gives $.11703927<2R_4<.11703929$, hence $R_2<R_4<R_3$. This is why I checked the **additive** approximation, not a monotone refinement claim. The earlier endpoint-based argument does not say that $R_d$ increases on every integer step.

The checker enumerates 1,428 actual supplied-prefix laws (all words for lengths 2–6, both prior signs, zero and saturated biases), including direct information and prediction costs, tests the exact interval obstructions and clipped boundaries for 80 depth/horizon combinations, brackets four continuum regimes, and checks 30 finite weak-signal instances. A rational log calculation certifies the stated finite inequalities; the general statements use the preceding analytic arguments.

    python -B -s -S -X utf8 repro/check_referee_panel.py
    PASS RG6-RG7a | 1428 actual prefix laws, 80 finite cap windows, four continuum regimes, 30 weak-signal tests

The ordinary run passed and the extra numeric-probe run also passed. The latter observed 27,635 instrumented division/power operations without a floating result.

