# When does a ranking survive other choices?

## A conditional test with a price

Fix the old sign and let $P$ denote the posterior probability that it is wrong. In the signed-channel model of [PROOF.md](PROOF.md), $P$ has mean $q$ and possible values

$$
l=\frac{j}{1-p-q+2j},\qquad q,\qquad
h=\frac{q-j}{p+q-2j}.
$$

For an informative receipt, $l<q<h$; define $D=E[(P-q)_+]=e[q-j-q(p+q-2j)]>0$. These formulas use the **paired** old-error and live-sign calibration. An uninformative receipt has $P=q$ almost surely and is worth nothing at nonnegative price. When a denominator vanishes on an impossible branch, ignore that branch.

Consider all finite terminal decision problems for the binary state conditional on the fixed cache. Allow any nonnegative finite loss table, including every positive rescaling; do not impose a single upper bound of 1 across tasks. The price of trying A is $u\ge0$ and B is $v\ge0$. For each problem the controller may decline to buy its designated instrument, retaining access to every no-read response.

**Criterion.** For two informative instruments, optional A is at least as valuable as optional B for **every** such task iff

$$
l_A\le l_B,\qquad h_A\ge h_B,\qquad D_A\ge D_B,
\qquad \boxed{vD_A\ge uD_B}.
\tag{9}
$$

Without prices the first three conditions are exactly old-aware stochastic simulation. An informative B cannot be dominated by an uninformative A for all loss scales. An uninformative B is always weakly dominated under the optional-purchase convention. Criterion (9) is not a necessity claim for normalized losses with bounded scale, for the single abstention score alone, or for mandatory purchases.

*Proof.* For a threshold $t$, the gross value of the test with two payoff lines $0$ and $P-t$ is
$$
K(t)=E[(P-t)_+]-(q-t)_+
=D\begin{cases}
[(t-l)/(q-l)]_+ &t\le q,\\
[(h-t)/(h-q)]_+ &t\ge q.
\end{cases}
$$
A constant can be subtracted from all payoffs to represent nonnegative losses. On $t\le q$ use $(P-t)_+=(P-t)+(t-P)_+$ and the mass $D/(q-l)$ at $l$; on $t\ge q$ use the mass $D/(h-q)$ at $h$.

For gross gains $a,b\ge0$ and all scales $s\ge0$,
$$
(sa-u)_+\ge(sb-v)_+\quad\text{for all }s
\iff a\ge b\ \text{and}\ va\ge ub .
$$
For $b>0$, the slope at large scales and the onset of positive net value give necessity; direct substitution gives sufficiency. For $b=0$ the inequalities hold automatically. Applying this fact at $t=q$ and at thresholds outside A's support gives (9). Conversely a wider interval with the same peak gives a pointwise larger tent. Thus under (9), $K_A\ge K_B$ and $vK_A\ge uK_B$ everywhere. Any optimized finite task is a maximum of affine payoffs in $P$, hence a convex polygonal function. Write it as an affine term plus positive parts at its slope jumps weighted by the nonnegative jump sizes. The affine term gives no gain. Adding the two inequalities with those weights and applying the price comparison proves the criterion. The Lean theorem `priced_tents` checks the threshold comparison for every scale.

**Constructive garbling.** Thin A's two extremes with common retention probability $D_B/D_A$ and pool everything else at mean $q$. This leaves masses $D_B/(q-l_A)$ and $D_B/(h_A-q)$. Add portions of the pool to each extreme until its mass equals $D_B/(q-l_B)$ or $D_B/(h_B-q)$ respectively. The new means are exactly $l_B,h_B$; the required portions are nonnegative and fit because the two final masses sum to at most 1. Remaining pool mass forms B's prior branch. This postprocessor can use $C$ but not $Y$. It preserves the labelled conditional distribution of the receipt given $H$; labels with identical posteriors may be resampled according to their calibrated proportions. This is a mathematical simulation for decisions, not a forged lineage receipt or an extra physical observation.

For the main panel, $(l_A,h_A,D_A)=(5/28,3/4,1/20)$ and $(l_B,h_B,D_B)=(1/19,7/13,5/64)$. Neither dominates after conditioning on $C$. B has larger mass-weighted spread around the prior, but A reaches a more decisive challenge posterior.

### General finite posterior criterion used for the four-knot reduction

For two laws of posteriors with the same binary prior, dominance of every hinge expectation implies simulation. Here is one finite proof. Write the more informative law as labelled atoms with weights $p_i$ and posteriors $x_i$. All possible randomized relabellings to the second alphabet yield a compact convex set of vectors $(\sum_i p_i T_{ij},\sum_i p_i x_iT_{ij})_j$ for row-stochastic $T$. If the proposed less informative law of masses $s_j$ and posteriors $y_j$ lies outside, a separating linear functional gives
$$
\sum_j s_j(a_j+b_j y_j)>\sum_i p_i\max_j(a_j+b_j x_i).
$$
For instance the vector from the closest point of the compact convex set to the outside point separates them, by differentiating squared distance along segments. But the left side is bounded above by the expectation of the same convex polygonal maximum at the $y_j$'s, contradicting the hinge comparison. The converse is Jensen's inequality. This argument makes explicit the binary version of [Blackwell's comparison theorem](https://doi.org/10.1214/aoms/1177729032).

## Buying a second signal

**Unrestricted conditional couplings.** If $u\le v$, the first three inequalities of (9) are necessary and sufficient for a menu containing both, even allowing adaptive purchase in either order, to have exactly the A-only optional minimax value for every finite terminal task. Sufficiency: couple B as a garbling of A conditional on the old sign; this is one admissible adverse joint law. Even a free second observation cannot beat seeing A in full, and starting costs at least $u$. Ignoring B attains the bound. Necessity: the menu contains B alone, so (9) is necessary. This collapse uses the entire ambiguity set. If A costs more, the scale-sensitive one-read comparison (9) remains valid, but this minimum-first-price argument is not available. For the fixed abstention task with unequal prices the exact test is (3)–(4).

**Known or constrained joint laws.** A simulation preserving only $(C,Y)$ and the new report does not automatically preserve future evidence. A sufficient composition rule is a common postprocessor with the same conditional law *jointly with* each admissible future trace given $C,Y$, for every compatible continuation, with no more cost, hidden memory or lost legal actions. Then substitute the simulated report before the next decision and run the original continuation. For a passive exogenous future $Z$, joint simulation conditional on $C,Y,Z$ by a processor that does not see $Z$ suffices. In particular it works if the individual signals are each conditionally independent of that future given $C,Y$ and the old-aware simulation is available. One cannot assume that independence from the pass rates.

Here is a failure even with an individually dominant instrument, a common future reading and no change to truth. Take $q=1/4,r=1/3$. Each passing instrument reports the target perfectly; otherwise it erases. All pass indicators are independent of the old sign and truth as a group. A and the compulsory later no-fee report Z have indicators

| $(E_A,E_Z)$ | 11 | 10 | 01 | 00 |
|---|---:|---:|---:|---:|
| Probability | 11/16 | 1/16 | 1/16 | 3/16 |

B passes independently with probability $1/2$. A alone simulates B even conditionally on the cache: retain a passing A with probability $2/3$. Before Z is revealed, pay $3/128$ to attempt either A or B, or decline. Only success on Z failures helps. The gross incremental gains are $q/16=1/64$ for A and $q/8=1/32$ for B. The signed net gains of trying are respectively $-1/128$ and $+1/128$. So decline A, but buy B. This example uses a specified joint law, **not** the unrestricted-coupling minimax collapse above. Distinguishing marginal information from a signal's value in the presence of other signals is classical; see [Comparisons of Signals](https://doi.org/10.1257/aer.20230430) and [When Are Signals Complements or Substitutes?](https://doi.org/10.1016/j.jet.2012.12.012).
