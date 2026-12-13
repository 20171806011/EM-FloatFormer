# Entropy and expected fair-bit consumption

The [hard bound](HARD.md) counts how many private source points are possible. Now consider two other, distinct restrictions:

* **Entropy:** a finite private source sampled independently at the start, with Shannon entropy at most $r$ bits. Its realized atom may be rare. There is no bound on the number of atoms beyond finiteness.
* **Expected consumption:** the controller draws independent unbiased private bits as needed. For every world and public selector, the number $L$ read over all rounds has $\mathbb E L\le r$. Decisions to read or stop are causal. No private prior seed, uncounted branch choice or other hidden randomization is supplied. The expected bound is not a worst-path cap.

A fair-bit stopping sampler is not generally equivalent to a Shannon budget. In particular entropy alone does not pay for sampling a specified non-dyadic distribution. This proof supplies a common lower bound and a particular exact sampler feasible for both models.

## 1. A lower bound that needs only one fixed question word

Follow the all-zero reference word. Write $a^T$ for the emitted action word and $Z^T$ for all public signs. With $b_t$ the predictable bias in [the stopping proof](STOPPING.md), conditioning on future signs changes no action law. Binary entropy in bits satisfies $h_2((1+b)/2)\ge1-|b|$ (the two chords from its maximum to its endpoints). Thus
$$
H(a^T\mid Z^T)
=\sum_{t=1}^T \mathbb E h_2((1+b_t)/2)
\ \ge\ T-\sum_t \mathbb E|b_t|
\ \ge\ T-4TD .
$$
For the last step a fixed time is a feasible stopping rule, so each expected absolute bias is at most $4D$. This is a sum of unconditional expectations, not a prefixwise bound on every bias.

For an initial source, the actions are determined by the source and signs, so $H(a^T\mid Z^T)\le H(\text{source})$. For an on-demand sampler, fix the full sign word. Any realized execution using $\ell$ coins has the same actions on the whole cylinder of fair tapes agreeing in those first $\ell$ bits. The conditional probability of its action word is therefore at least $2^{-\ell}$. Its self-information is at most $\ell$. Average over tapes and signs. Finite expected consumption implies almost-sure termination on this experiment, and no bounded-length assumption is needed. These arguments give
$$
\boxed{\quad D\ge (T-r)/(4T).\quad}
$$

For finite sources [Entropy.lean](Entropy.lean) proves both the action-information inequality and the source-entropy lower bound with natural logarithms and an explicit factor $\log 2$. The argument for potentially unbounded fair-tape samplers is written here: all action/sign histories are still finite, and their conditional biases and stopping selectors are defined on that finite tree. Alternatively sample, in advance, the finite random table of responses to all possible public histories induced by an infinite tape. There are finitely many deterministic tables at a fixed horizon, so the finite action-information lower bound applies. Unreachable histories can be filled in arbitrarily; for each possible selector and world, nontermination has probability zero and there are only finitely many such pairs. One must bound the **revealed** action information, not the entropy of this larger response table.

## 2. An orientation lemma with a fixed world and an adaptive watcher

A suffix of length $t$ requires no private randomness once its initial orientations $o_0,o_1\in\{-1,+1\}$ are known. At successive requests of coordinate $j$, play $o_j,-o_j,o_j,\ldots$. Put $d_j=h_j o_j$. The realized signed score telescopes: every even-count coordinate contributes zero and every odd-count coordinate contributes $d_j$.

* For odd $t$, the score is at least $\min(d_0,d_1)$.
* For even $t$, it is at least $\min(0,d_0+d_1)$.

For either parity the sum of these lower bounds over the four orientations is $-2$. If the orientations are uniform for a **fixed** $h$, the expected signed edge is at least $-1/2$, hence the hit deficit is at most $1/4$. Each orientation may have a completely different adaptive future question tree. The observation is **not** a conditional guarantee after those orientations are known. It fails if the world may be reset to the worst pair after the orientations are revealed.

One initial private bit suffices: play it as the first action and use that public action and the first raw sign as the two orientations of the remaining suffix. The first hit probability is $1/2$ in every fixed world, and the orientations are independent fair bits. This gives $D\le1/4$ at all positive horizons. At $T=1$ the empty suffix actually gives zero.

With **no** private bit, first play $+1$. For the queried coordinate set the orientation to $+1$, and set the other orientation using the first sign. Continue alternating, counting the first action. This is causal: no use of the first sign is needed until a later move. For odd $T$ either orientation gives edge at least $-1$; for even $T$ only when both effective signs are negative can the pathwise edge be below zero, in which case it is at least $-2$. That event has probability at most $1/2$ for any fixed first question and world. Thus $D\le1/2$, matching the first-coordinate lower bound.

## 3. Spend the selection bits on actual actions

Take $1\le r<T$, $k=T-r$ and a prefix length $2\le M<T$. When $r\ge M$, set
$$
t=T-M,\qquad J=\left\lceil\frac{2^M k}{t}\right\rceil,\qquad
\alpha=J/2^M .
$$
Here $1\le k\le t$ ensures $J\le2^M$.

1. Read and emit one private fair bit at each of the first $M$ rounds. Retain the first two public signs. These actions are fair after any announced question.
2. Mark exactly $J$ of the $2^M$ action prefixes in advance. If the realized prefix is marked, stop reading private bits. For the suffix, alternate by coordinate with the first two public signs as the initial orientations.
3. Otherwise use a fresh private fair action at every remaining step.

The mark decision uses only already charged action bits. It is independent of all signs and of the question policy: the first $M$ actions are literally the first $M$ private bits, not transformed in response to questions. Conditional on a mark and a fixed world, the first two signs are still uniform over four orientations even though the selector has observed both and may have reacted to them. The prefix's **unconditional** expected signed edge is zero; we do not condition that edge on the mark. The orientation lemma bounds the marked suffix, while the unmarked suffix has conditional edge zero. Therefore
$$
\mathbb E L=T-\alpha t\le r,\qquad
D\le\alpha/4\le\tfrac14(k/t+2^{-M}).
$$

For the entropy model, use the stopped fair-bit strings themselves as source atoms. There are $J$ leaves of length $M$ and $(2^M-J)2^t$ leaves of length $T$. Each has probability precisely two to the negative of its length, the leaves are prefix-free, and their probabilities sum to one. Their entropy in bits is exactly $\mathbb E L$. Any selection, storage or generation cost not explicitly represented by the respective model is not being counted as a physical cost.

If $1\le r<M$, use the single-bit construction above. It costs one, and since $k>T-M$ the same upper bound still holds. The one-bit alternative is also available when $r\ge M$. At $r=0$ no nonconstant source or positive-probability fair draw is possible, and the deficit is exactly $1/2$. At $r\ge T$ draw $T$ independent fair bits. For $T=1,2$ these endpoint and one-bit cases cover every integer budget without requiring an invalid prefix.

## 4. Uniform leading constant and numerical separation

For large $T$ take $M=\lceil2\log_2 T\rceil<T$. For both budget models, uniformly in the integer range $1\le r<T$,
$$
1\le \frac{D_*}{k/(4T)}
\le \frac{T}{T-M}+\frac{T}{k\,2^M}
\le 1+\frac{M}{T-M}+\frac1T .
$$
This proves a leading coefficient $1/4$ in the cumulative deficit, not just an order estimate. If the suggested $M$ is too large at a small horizon, the one-bit construction is valid without using that prefix.

At $T=65{,}536,\ r=65{,}535$ we have $M=32$, $t=65{,}504$ and $J=65{,}569$. The expected number of bits is exactly $8{,}795{,}958{,}802{,}465/134{,}217{,}728<65{,}535$, including the selection prefix. The deficit upper bound is $65{,}569/17{,}179{,}869{,}184$. In contrast the hard bound is at least $1/(48\cdot256)=1/12{,}288$. Multiplying the former by 21 still gives a smaller number. No controller with a hard limit of $65{,}535$ bits can implement this performance at this horizon.
