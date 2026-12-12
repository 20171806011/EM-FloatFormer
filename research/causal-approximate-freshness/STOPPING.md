# A public stopping test for private randomness

## Model and quantifiers

Fix $T\ge1$. The hidden world $h=(h_0,h_1)\in\{-1,+1\}^2$ is selected **once**. At each time:

1. A selector announces $q_t\in\{0,1\}$ from earlier public questions, actions and signs.
2. The controller selects $a_t\in\{-1,+1\}$ using the question, public history and its permitted private resources.
3. A fresh fair truth is observed through the matching sensor. For example, on $a_t=h_{q_t}$ the raw sign is the truth; on a miss it is fresh independent fair noise. The action and sign $Z_t$ become public, not the truth, the match indicator or any feedback about correctness.

The only property needed is that each sign is fair conditional on the source, world and past, including the just chosen action. Equivalently one may presample independent fair public signs, each revealed **after** its action. They are not available before round one. Neither an external randomized controller mixture nor a hidden report channel is allowed. A seeded controller is deterministic given its source, with arbitrary tests on that source. The public record can be retained without cost. The selector has no live readout of a private variable, future sign, or hidden coordinate.

The objective is a guarantee for every pair of a fixed world and a public selector tree. When finding a worst pair we may choose the entire table for that world in advance. This is not a selector changing the world on different branches. Averaging over public selectors cannot hurt more than one deterministic table. The resource restrictions on the controller are not closed under arbitrary mixing.

Let $E_h(P,A)=\mathbb E\sum_t h_{q_t}a_t$ be the signed edge (hits minus misses) of program $P$ against table $A$. Write
$$
D(P)=\max_{h,A} -E_h(P,A)/2.
$$
For each fixed selector the transcript law is independent of $h$. Complementing $h$ negates the edge, hence every edge lies in $[-2D,2D]$ and $D\ge0$. Equivalently, if $S_j(A)=\mathbb E\sum_{t:q_t=j}a_t$, then
$$
2D(P)=\max_A\big(|S_0(A)|+|S_1(A)|\big).
$$
The absolute values are **outside** the expectation. Reporting the raw sign gives expected correct reports $T/2+dH$ for expected hit total $H$ and matched-channel prediction advantage $d>0$; the deficit in that unit is $dD$. Here the unit is a hit. For frozen questions, an initially fair private action repeated forever has $H=T/2$ because only the marginals matter.

## One reference run, two admissible selectors

Run the controller against the all-zero question word. Let $\mathcal F_{t-1}$ be the public history before the $t$th question and let $b_t=\mathbb E[a_t\mid\mathcal F_{t-1}]$ on this run. The quantity
$$
C(P)=\sup_\tau \mathbb E |b_\tau|
$$
is a predictable optimal stopping value: the decision to stop at $t$ is made before observing $a_t,Z_t$. One may also never stop, earning zero.

**Stopping lemma.** $C(P)\le4D(P)$.

For any such stopping rule build two public selectors. Both ask zero until the shared stopping decision. At the stopping round, the first asks zero if $b_t>0$ and one otherwise, and the second asks zero if $b_t<0$ and one otherwise. Both ask one forever after that decision. Up to the stopping prefix they see exactly the same law; in a coupling they have identical transcripts there. If they never stop they agree. In the zero-coordinate score the past cancels, and the post-stop tail contributes nothing. Thus the difference of their two $S_0$ scores is exactly $\mathbb E|b_\tau|$. Each score is between $-2D$ and $2D$. No comparison assumes that post-stop public signs or actions agree.

Equivalently, project each selector's edge onto $S_0$ by averaging the two **fixed** worlds $(+,+)$ and $(+,-)$. Their complements give the reverse inequalities. This is how [Stop.lean](Stop.lean) constructs the two tables directly.

## A finite optimization certificate

For a finite source, use unnormalized weights at a node. Let $m$ be the total compatible weight, $m_0,m_1$ the two action weights, and $\beta=m_1-m_0$. The unnormalized stopping value at a leaf is zero and at a node is
$$
C=\max\left\{|\beta|,\ \tfrac12\sum_{a,z} C_{az}\right\}.
$$
The factor $1/2$ is for the sign; action probabilities have already been included. Conditional probabilities at empty nodes are unnecessary. The root value divided by the original mass is the normalized charge above.

For arbitrary finite seed weights let $C_*$ be the least normalized charge of any reference program and $D_*$ the optimal adaptive hit deficit for that same source. Then
$$
C_*/4\le D_*\le C_*.
$$

For the upper bound, use only the reference program's zero-question subtree, orienting its private tests to handle the requested coordinate. At a node with local charge $C$, carry a public residual vector $v\in[-1,1]^2$, initially zero. Choose the sign of the reference test so that the resulting imbalance $\beta'$ gives $v'_q=v_q+\beta'/C$ still in the interval. This is possible because $|\beta'|\le C$; take the increment zero if $C=0$. Leave the other coordinate unchanged. The sign flip is invertible, so the program can follow the appropriate reference child with the actual public sign. This uses no extra random bit.

For each fixed $h$ the potential $F_h(v)=2+h_0 v_0+h_1 v_1$ is nonnegative. The immediate unnormalized edge is $C(F_h(v')-F_h(v))$. By induction the suffix edge is at least $-\tfrac12\sum_{a,z}C_{az}F_h(v')\ge-C F_h(v')$. This proves a total edge lower bound $-C F_h(v)$, hence $-2C$ at the root. The residual representation is a proof of implementability in the unrestricted model, not a bounded-memory implementation. [Orient.lean](Orient.lean) constructs the actual plan.

For $K$ equiprobable atoms the least **unnormalized** charge satisfies
$$
c(0,K)=0,\quad
c(t,K)=\min_{0\le a\le K}\max\bigl\{|2a-K|,\ c(t-1,a)+c(t-1,K-a)\bigr\}.
$$
A split is determined up to relabelling by its size. Both signs have the same feasible child programs, so minimization can use a least-charge continuation for each sign. This recurrence is for the stopping certificate, **not** an exact formula for $D_*$. For example $(T,K)=(3,4)$ has $c/K=1/2$ and actual deficit $1/4$.

## When no additional seed point helps

If there are at most $K\le T$ positive source points, each conditionally nondeterministic action on the zero-question run strictly reduces the compatible support. Along every positive path there can be at most $K-1$ such strict reductions. The first deterministic node is observable from the public prefix and earns $|b_t|=1$. Hence $C=1$ and $D\ge1/4$. This applies to arbitrary weights. One fair bit gives the matching $1/4$ upper bound for all $T\ge2$, proved in [EXPECTED.md](EXPECTED.md). For a single point, first ask zero and then only one; the magnitude of the expected zero-coordinate contribution is exactly one, forcing $D\ge1/2$. The same lower bound applies to any controller with zero entropy or no fair bits on the first move.
