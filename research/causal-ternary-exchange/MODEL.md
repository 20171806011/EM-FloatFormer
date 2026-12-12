# The game and its value

## What is fixed

Take the ternary alphabet $\{0,1,2\}$ and a fixed success event $A\subseteq\{0,1,2\}^n$. Equivalently, $A$ is a complete ternary decision tree with success or failure at each leaf. Branch labels describe **finalized** letters. The order is fixed; arbitrary coordinate permutations are not assumed to preserve values. Independent relabellings of siblings at any prefix do preserve values.

At each position there is an independent uniform proposed letter. A hard budget $(r,s)$ counts remaining attempts of two non-interchangeable kinds, on every path, without borrowing, refunds or retries. The equality/inequality tests are on **attempts**, not the number of letters that actually change. A common strength $u=\lambda\in[0,1]$ applies to every attempt. The success coins of attempts are fresh and independent.

1. **Pre** (if $r>0$): before seeing the proposal choose a target $j$ and spend one pre. With probability $u$ take $j$; otherwise take the uniform proposal. Only the resulting letter is used to proceed; the position is complete.
2. Alternatively inspect a fair proposal $i$. **Keep** it for free and retain both budgets, or (if $s>0$) choose $j$ and spend one post. With probability $u$ take $j$ and otherwise take $i$. No second attempt is allowed. No pre is allowed after inspection.

The controller knows the event, its own history and its budgets. It maximizes the probability $V_{r,s}(A)$ of final membership. Extra independent private randomization cannot improve the maximum: at each information set a probability mixture of continuation values is bounded by the largest one. No anticipatory information about future draws is allowed. We compare

$$
W_n(r,s)=\min_{\lvert A\rvert=3^{n-1}} V_{r,s}(A),\qquad n\ge1 .
$$

A common minimizer uses one **event** for every budget in question, but the optimizing controllers can differ. There is no shared-policy restriction. All comparisons are one-sided success probabilities, not the absolute deviation of a Boolean function from a fair bit.

## Exact recursion and saturation

Use an unnormalized total $v_{r,s}(A)=3^n V_{r,s}(A)$. At a leaf this is 0 or 1. For children $A_i$ let $k_i=v_{r,s}(A_i)$, $p_i=v_{r-1,s}(A_i)$ when available, and $q_i=v_{r,s-1}(A_i)$ when available. Write

$$
T_u(x,y)=(1-u)x+uy,\qquad B_u(x)=T_u\left(\sum_i x_i,3\max_i x_i\right).
$$

The root value is the maximum of the available pre action $B_u(p)$ and the inspection value

$$
\begin{cases}
\sum_i k_i & s=0,\\
\sum_i\max\{k_i,T_u(q_i,\max_j q_j)\} & s>0 .
\end{cases}
$$

After a post failure one must use $q_i$, **not** $k_i$: the attempt was spent. The inspection maximum is inside the sum, while the pre choice is outside. The factor 3 in $B_u$ converts a certain branch to the same scale as the sum of three children.

Induction proves the upper bound for every legal strategy. At a pre decision choose an attaining target before the draw; for each inspected $i$ choose the best keep/spend option and, on spend, an attaining target. Attach attaining subtrees with the resulting residual budgets. This gives equality. [Legal.lean](Legal.lean) formalizes deterministic decision trees, including different inspect continuations indexed by both proposed and finalized letters, and proves upper bound and attainment. Remembering additional irrelevant outcomes of independent draws would not improve the same induction.

If $r+s\ge n$, all feasible child states after zero or one spend still have enough total budget for their remaining depth. Inductively their values coincide with $f_i$. A paid pre gives $B_u(f)$, as does spending a post on every proposal with the best target; this weakly dominates keeping any proposal because $T_u(f_i,\max f)\ge f_i$. The optimal saturated recursion is therefore $f=B_u(f_i)$, for every split and even for $r+s>n$. With no budget, or with $u=0$, the total is simply $|A|$. See [Freedom.lean](Freedom.lean) and [Transition.lean](Transition.lean).

## What is and is not borrowed

* Lichtenstein, Linial and Saks, [Some extremal problems arising from discrete control processes](https://doi.org/10.1007/BF02125896), study fixed-size binary languages with pre decisions, including limited bias in `6. Their binary single-mode extremal problem is a precedent, not a proof of a joint theorem on three letters.
* Etesami, Gao, Mahloujifar and Mahmoody, [Polynomial-time targeted attacks on coin tossing for any number of corruptions](https://opencryptology.org/2021/1464/versions/20240114T061328Z.pdf) (model and `4), include observation before deterministic replacement. Here the pure post game at $u=1$ is a specialization of that timing. Their sharp uniform binary result is not a fixed-mass, partial-strength, two-budget ternary optimizer.
* At saturation, always directing to a maximizing child has the letter law $(1-u)U+u\delta_j$ conditionally on the past. This is the setting of a finite family of conditional distributions as in [Beigi, Etesami and Gohari](https://arxiv.org/pdf/1412.6641) and [Beigi, Bogdanov, Etesami and Guo](https://arxiv.org/pdf/1709.03053). Extraction from a generalized Santha–Vazirani source is a different objective. Our finite budgets additionally restrict when a law can be chosen.
* Harper's [On an isoperimetric problem for Hamming graphs](https://www.sciencedirect.com/science/article/pii/S0166218X99000827) concerns static vertex neighborhoods of products of complete graphs. Non-nesting at different sizes is not the incompatibility here: we hold the size fixed, change only the admissible information and budgets, and do not identify a causal intervention with an arbitrary offline move.

The finite comparisons are proved directly; no novelty or priority claim depends on a search finding no identical result. Neither a ternary asymptotic constant nor a theorem for all alphabets is inferred.
