# The missing join between a fresh capture and an available receipt

**“采得够晚”和“交得够早”，是否说的是同一份数据？** 如果每一项都是对同一个来源、同一批可能世界的必然保证，两项当然能合并。问题出在把分开校准的通过率当成这样的保证。下面两套记录机制的全部无路由时刻表分布、每条路由对应的采集时刻、可用时刻和端到端时延分布都完全相同。它们的单项通过率都是 **99.5% 和 99%**，但同一份数据同时过关的概率分别是 **99% 和 98.5%**。因此在 98.75% 的门槛上，结论相反。

**Two different costs.** With two lanes and three possible ticks at each timing stage, a single extra *signed population calibration statistic* can resolve the missing rate. It is not a live certificate. For a given episode, an authenticated route bit followed by two lane-specific latch reads is necessary and sufficient in the worst case; a fixed list needs five bits. More copies of the export stamp cannot replace the missing relation.

[General proof and complete calibration frontier](PROOF.md) · [Formal scope and replay](COVERAGE.md) · [Exact CPU record](EXACT.json)

## 1. What must be true before acting

There are $m\ge1$ named lanes. The controller receives a token naming an export batch but not its physical lane $J\in\{1,\dots,m\}$. The token selects exactly one real lineage. The payload can be consumed only by the later irrevocable action; trial access and a free ready light for the selected lane are not allowed. All labels are authenticated where explicitly stated. This is a sensor and logging model, not a proposed cryptographic protocol.

Let $r,s\ge2$. All combinations of lane timings and binding are legal. The unobserved physical capture and release coordinates are $c_i\in\{0,\ldots,r-1\}$ and $a_i\in\{0,\ldots,s-1\}$. In a common physical time unit set
$$
 C_i=2c_i,\qquad E=2r,\qquad A_i=E+2+2a_i.
$$
Here $C_i$ dates the **source sample actually used**, not its latest copy, $E$ is the common recorded export stamp, and $A_i$ is when the payload is usable by this controller. The two delays $E-C_i$ and $A_i-E$ are positive and may be arbitrarily correlated with each other, the route, and the other lanes. No independent-jitter hypothesis or known live offset is used. Even granting this **perfect shared export clock** does not resolve the binding. Adding a common epoch to all times changes nothing.

A task $(p,q)$, $0\le p\le r-2$, $0\le q\le s-2$, chooses a prior-data endpoint $O=2p+1$ and target time $T=E+3+2q$. The action needs the Boolean answer
$$
 G_J(p,q)=1\{O<C_J,\ A_J<T\}=1\{p<c_J,\ a_J\le q\}.
$$
Since $C_i<E<A_i$, a positive answer is a causal eligibility certificate. It says nothing about how informative the payload is. If a late timestamp on an old sample can masquerade as a trusted source-capture latch, the certificate is not justified.

### Two observation contracts

1. **Population.** The unknown population law on $(J,X)$ is arbitrary, where $X=((c_i,a_i))_{i=1}^m$ is the full named timing inventory. We know its entire marginal law on $X$. Separately, for **each** choice of one feature per lane from $c_i,a_i,a_i-c_i$, the exact joint histogram of $J$ and those $m$ chosen features is known. Thus all ordinary two-time tables without $J$ are known, and even the route-conditioned histogram of every individual time and every pairwise time difference is known. The end-to-end lag is $A_i-C_i=E+2+2(a_i-c_i)$. But the two features of **one lane** are not both linked to $J$ in these histograms. No row key is supplied to recombine different population tables. We ask for $P(G_J=1)$, exactly, for every task in a specified menu. The concrete task can be selected after calibration.
2. **Live.** The current individual token supplies only $E$ and the task, not the episode's full timing inventory. Before action, one may read an authenticated bit $J\le k$ for a chosen lane boundary, a capture latch $p<c_i$, or a readiness latch $a_i\le q$ for a chosen lane. These are separately accessible physical relations, not functions of $E$. A readiness read need not see the future: every release is either by $T-1$ or from $T+1$ onward. Take the side reads between $T-1/2$ and the action at $T-1/4$. Their count is priced, not elapsed implementation time. Every live combination remains possible; a full-support population law, for example, does not identify the current draw. We ask for exact yes/no on every input, not a one-sided abstain-always policy.

## 2. Sharp failure despite all the listed timing checks

First, a limit on the claim. For a fixed nonempty set of possible worlds and the same bound lane in each world,
$$
 [\forall w,\ F(w)\land R(w)]\ \Longleftrightarrow\
 [\forall w,\ F(w)]\land[\forall w,\ R(w)].
$$
Universal proofs of both inequalities cannot fail when combined. Likewise probability-one marginal guarantees imply a probability-one conjunction. What follows concerns **incomplete joint evidence at nonzero error**, not a failure of logic.

Take $r=s=3$ and $(p,q)=(0,0)$. Two candidate laws for one lane put equal mass on the three pairs in their row:

| Law | $(c,a)$ | Fresh | Ready | Both |
|---|---|---:|---:|---:|
| Plus | $(0,1),(1,0),(2,2)$ | $2/3$ | $1/3$ | $1/3$ |
| Minus | $(0,0),(1,2),(2,1)$ | $2/3$ | $1/3$ | $0$ |

Each gives uniform $c$, uniform $a$, and uniform $a-c$ on $\{-1,0,1\}$. Even covariance is fixed by the three second moments. To preserve the **entire unbound inventory**, take any $m\ge2$, choose a uniformly random special lane, draw that lane from Plus and all others independently from Minus. Use the very same timing experiment in both worlds. In world I set $J$ to the special lane. In world II choose $J$ uniformly among the others. Both have uniform $J$, the same inventory law, and identical route-conditioned joint histograms of one feature per lane: each such product distribution is independent of the special lane. Yet selected eligibility is $1/3$ versus 0.

This gap is the largest possible on the three-by-three grid. The difference of any two selected timing laws with equal row, column and lag sums must be $z$ times
$$
 H=\begin{pmatrix}-1&1&0\\1&0&-1\\0&-1&1\end{pmatrix}.
$$
Indeed the extreme diagonals force the two zeros in opposite corners; the row and column sums and the two length-two diagonals give all other entries. The positive and negative parts each have mass $3|z|$, so $|z|\le1/3$. The two nonconstant task discrepancies are $z$ and $-z$, the other two zero. Two levels on either axis are never enough for such ambiguity.

For the high-reliability example in the opening, mix **both** worlds with the same always-good law (every lane $(1,0)$ and uniform $J$), assigning weight $3/200$ to the original world. Each isolated check, all lag histograms and all free tables still agree. The resulting joint rates reach the two elementary bounds $\min(P(F),P(R))$ and $P(F)+P(R)-1$. These are controlled laws, not field rates.

## 3. Exactly how many new authenticated relations?

A **paired population contrast** is one exact scalar $E[b(J)h(X)]$. The route factor and timing factor are selected separately, and may be arbitrary real functions. A **single-lane prefix statistic** instead has the form $E[1\{J\le k\}h(c_i,a_i)]$. Neither is a copy of an unbound histogram. The count is of calibrated scalar expectations, not the number of acquisition samples or transmitted bits. Without a separability restriction an instrument that already reports the selected gate's mean trivially answers that one question.

Let $\mathcal F$ be the registered family of cutoffs. Partition the full cutoff grid by diagonals $D_k=\{(p,q):q-p=k\}$ and put
$$
 \rho=\sum_k \min\{|\mathcal F\cap D_k|,\ |D_k|-1\}.
$$

| Required result | Exact worst-case cost |
|---|---:|
| All population rates in $\mathcal F$, paired contrasts | $(m-1)\rho$ scalars |
| Same rates, single-lane prefix statistics | $2(m-1)\rho$ scalars |
| One live eligibility verdict, adaptive | $\lceil\log_2 m\rceil+2$ bits |
| Same verdict, fixed list of available live tests | $3m-1$ bits |

The population minima hold even for deterministic adaptive selection of the next scalar from earlier values, over arbitrary real probability laws. For all late cutoffs, $\rho=(r-2)(s-2)$. For just one task, $\rho$ is 0 on a singleton diagonal, 1 otherwise. The [proof](PROOF.md) gives an attaining moment menu, an indistinguishable positive perturbation for every smaller adaptive budget, and the live decision-tree lower bound.

For example, with two lanes and the ambiguous three-level task, use the known $E[G_2]$ and add the authenticated signed moment $E[1\{J=1\}(G_1-G_2)]$. A readout that can count only one lane at a time needs **two** corresponding linked counts. Neither tells whether today's proposed payload is usable. For that, resolve the physical lane and check its two latches. If the physical binding is not accessible at all, unlimited repeats of every lane timestamp can leave two opposite live answers on exactly the same timing inventory.

## 4. Boundary to earlier work

* [Q7 source provenance](https://github.com/20171806011/EM-FloatFormer/blob/91769b208d3d0fba92f522429f42026084eb221e/research/dec09_q7_reference_provenance/README.md), [M8 shared-old references](https://github.com/20171806011/EM-FloatFormer/blob/3ef5400b12d721094364edd146a003c9f1619509/research/dec09_m8_lifetime_intervention/README.md) and [quantized receipt mixtures](https://github.com/20171806011/EM-FloatFormer/blob/80bdaf4d6a4b88876cdcfe405188e655d1cfea95/research/dec10_q7_quantized_receipt/README.md) distinguish a live measurement from a reused value. Here timing records are granted; the missing relation is which complete pair belongs to the selected payload.
* [Wrapped-frame matching](https://github.com/20171806011/EM-FloatFormer/blob/2e9f30a42cf04f8476938dee8b935281d5544aab/research/dec10_q7_wrapped_frame_match/README.md), [shared clock reports](https://github.com/20171806011/EM-FloatFormer/blob/ca129c9b90bab9c0d3a191c5f317d11a4bf92dd4/research/q12_shared_clock_certificates/README.md) and [joint clock joins](https://github.com/20171806011/EM-FloatFormer/blob/905d23a771b6d140446130706125c920e9baa859/research/dec09_q15_joint_time_join/README.md) test feasibility on physical alignments. This ambiguity persists with a common export clock and known distributions of all pairwise timing differences. The [late-anchor cache](https://github.com/20171806011/EM-FloatFormer/blob/da0e5fd03b9e923746e70039ee2cf2098eb035a6/research/late-time-anchor-cache/README.md), [ordered receipts](https://github.com/20171806011/EM-FloatFormer/blob/ba09c0fb99322af258a1ca1723a3f77760b76b6b/research/ordered-anchor-receipts/README.md), [interval-meter order](https://github.com/20171806011/EM-FloatFormer/blob/1e5b1a90899b4c2c534db7e00351c686735c80db/research/meter-phase-order/README.md) and [labelled lifting](https://github.com/20171806011/EM-FloatFormer/blob/57610a26d04eceb02ede23976440285c6e2d71e1/research/causal-labelled-lifting/README.md) concern other resources and do not supply these route-binding observations.
* [Q6 binding](https://github.com/20171806011/EM-FloatFormer/blob/f715dae371950a61eb1a88447fd1a32980dad62e/research/q6_provenance_binding/README.md) prices old tag citations; [Q15 unlinked ledgers](https://github.com/20171806011/EM-FloatFormer/blob/d7aa77cf673f68cf0dc001c0d1948b7ff8f1c396/research/q15_blind_natural_ledger/README.md) distinguish event prevalence from detector truth. The mechanism here is the residual row, column and diagonal freedom after even the end-to-end latency histogram is known. The six-cell switch is a classical discrete-tomography ingredient; see [Hajdu and Tijdeman, *Algebraic Aspects of Discrete Tomography*, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/disctom8.pdf). The argument below is self-contained; no literature-priority claim.
* The [RoboMNIST intake](https://github.com/20171806011/EM-FloatFormer/blob/46df25b01665ed0277a5a5719f215b8020db5d79/research/robomnist-independent-witness-audit/README.md) remains locked and unscored. This synthetic model neither reopens those data nor certifies their sensor timing, packet identity or usable support.
