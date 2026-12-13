# Exact finite consequences

## 1. Counting instead of optimizing over splits

Let $S_t(j)=\sum_{0\le i<j}\binom{t}{i}$. Binomial coefficients outside their natural range are zero. The [geometric construction](GEOMETRY.md) selects a last-coordinate section of size $H_{t-1}(n)$ in the first $n$ simplicial subsets of $[t]$, $t\ge1$, $0\le n\le2^t$. Therefore $c_t(n)$ counts sets omitting $t$ minus sets containing it. In particular

$$
 \begin{aligned}
 c_t(2^t-n)&=c_t(n),\\
 c_t(S_t(j+1))&=\binom{t-1}{j},\\
 c_{t+1}(2S_t(j+1))&=2\binom{t-1}{j}.
 \end{aligned}
$$

Complementation reverses the order and swaps the counted signs. A whole $i$-layer contributes $\binom{t-1}i-\binom{t-1}{i-1}$, so summation telescopes. For the doubled identity note that $2S_t(j+1)$ in $t+1$ dimensions consists of every set through size $j$ and all size-$(j+1)$ sets containing coordinate 1. Deleting coordinate 1 leaves two copies of the full lower segment in $t$ dimensions, with the same last coordinate. See [Layers](Layers.lean) and [Center](Center.lean) for the arithmetic proofs of the last two identities.

There is also an **additive** recurrence, for $d\ge1$, $j\ge1$ and $S_d(j-1)\le v\le S_d(j+1)$:

$$
 \boxed{c_{d+1}(S_d(j)+v)=\binom{d-1}{j-1}+c_d(v).}
$$

Indeed the relevant interval of parent sizes runs from $S_{d+1}(j)$ to $S_{d+1}(j+1)$ by Pascal's identity. The first-coordinate sections are the segments of sizes $S_d(j)$ and $v$, in one order or the other. Among the size-$j$ sets, those containing the first coordinate occur first. The last-coordinate contribution of the fixed section is $\binom{d-1}{j-1}$. For a proof entirely in terms of the two integer recurrences see [offset_bill](Offset.lean).

For direct evaluation reduce $N$ modulo $2^T$ to $n$. Return zero if $n=0$. Otherwise choose the least $j$ with $S_T(j+1)\ge n$ and $s=n-S_T(j)$. Let $U(T,j,s)$ count the last coordinate in the first $s$ lexicographic $j$-sets. Then

$$
 c_T(N)=\binom{T-1}{j-1}+s-2U(T,j,s).
$$

The first block, containing coordinate 1, has $M=\binom{T-1}{j-1}$ sets. If the prefix ends inside it, recurse on $(T-1,j-1,s)$. Otherwise count $\binom{T-2}{j-2}$ last-coordinate inclusions from the whole block and recurse on $(T-1,j,s-M)$. Stop before splitting an empty, singleton or full layer. [cube_profile.py](cube_profile.py) updates the binomial counts via exact ratios in $O(T)$ big-integer operations. This does not claim linear bit complexity or constant-time access to an arbitrary strategy table.

## 2. The largest unnormalized bill in a period

For $T=d+1$ the inverse from [GEOMETRY](GEOMETRY.md) implies

$$
 \max_{0\le n<2^T}c_T(n)
 =1+\max_{1\le b\le2^d}(J_d(b)-b)
 =1+\operatorname{bw}(Q_d)
 =1+\sum_{i=0}^{d-1}\binom{i}{\lfloor i/2\rfloor}.
$$

Indeed, just before the feasible minority count rises from $b-1$ to $b$, the source size is $n=b+J_d(b)-1$ and its bill is $1+J_d(b)-b$. Between jumps the bill increases by one per step. These intervals partition the period since $J_d(0)=0$ and $J_d(2^d)=2^d$.

Bandwidth is the minimum, over vertex orderings, of the largest rank distance across an edge. The external vertex boundary of any prefix must lie among the next bandwidth-many positions for that ordering. Conversely for the nested minimizing order, the neighbourhood of its size-$b$ prefix is exactly its size-$J_d(b)$ prefix. Every edge starting at rank $b$ and ending later thus spans at most $J_d(b)-b$. This proves the middle equality. The last sum is the classical bandwidth formula; see [X. Wang and X. Wu, Theorems 5–6 and Lemma 7](https://arxiv.org/pdf/0708.3628#page=2) for the formula and the recursive Hales order, with the coordinate indexing reversed. Dimension zero has bandwidth zero. This peak concerns $c_T(n)$, **not** $c_T(n)/(4n)$.

## 3. A launch-free lower and upper bound

Without any public launch, let $D$ be either deficit of a controller, in hit units. Its first answer to question zero splits the $N$ points into sizes $i,j$. Then

$$
 4ND\ \ge\ \max\{2|i-j|,\ c_{T-1}(i)+c_{T-1}(j)\}. \tag{1}
$$

The second term follows because the reference stopping charge bounds its continuation and each sign child retains the same uniform fiber. To see the first term for an audit, take the first question zero and choose its adverse fixed sign. For a total, ask zero exactly once, first, and one throughout the suffix. Averaging the two choices of the other fixed sign isolates the first contribution, even though following actions can depend on the record. This stronger first-action bound cannot be inserted **conditional on a public launch label** into an unconditional guarantee. See [Gate](Gate.lean).

Conversely, if $N=2m$ with $m>0$, use the first paid bit as the first action, ignoring its question. It has zero expected signed score. Pair that action with the first raw sign to supply two independent public orientations for an optimal suffix on its remaining $m$ points. The first question was chosen before seeing either random symbol, and the suffix guarantee already allows reacting to both. For an audit the only alternative is taking the first stage, whose expected loss is zero. Consequently, writing $D^*_{\rm plain}$ for either optimization,

$$
 \frac{c_T(N)}{4N}\ \le\
 \frac1{4N}\min_{i+j=N}\max\{2|i-j|,c_{T-1}(i)+c_{T-1}(j)\}
 \ \le\ D^*_{\rm plain}
 \ \le\ \frac{c_{T-1}(m)}{4m}.
$$

The suffix upper bound is [bootstrap_upper](Bootstrap.lean). The two sides need not match as numerical expressions for general $T,N$. This is not a general claim that an equal first split is optimal.

## 4. One missing private bit, exactly

Let $N=2^{T-1}$ and put $B_m=\binom{2m}{m}$. The central and doubled layer identities give

$$
 c_{2m+1}(2^{2m})=B_m,\qquad c_{2m+2}(2^{2m+1})=2B_m .
$$

With a public direction pair both horizons therefore cost $B_m/(4\cdot4^m)$. In the no-launch game the bootstrap meets the lower bound for $T=2m+2$. At $T=2m+3$ it again costs $B_m/(4\cdot4^m)$. To show this is sharp rather than a rounding artefact we need a local minimum of the child profile:

$$
 c_{2m+2}(2^{2m+1}+u)\ \ge\ 2B_m\qquad (|u|<B_m). \tag{2}
$$

Here is a counting proof. At the central prefix of $Q_{2m+2}$ all layers through size $m$ are full; exactly the first half of the middle layer is present, namely the $(m+1)$-sets containing 1. The next $B_m$ sets omit 1, contain 2, and have $m$ more elements from the remaining $2m$. In a lexicographic prefix of $m$-sets of $[2m]$, the last coordinate occurs no more often than any earlier coordinate: replace it by that earlier coordinate when absent to obtain an injection. Its frequency is therefore at most half, so the additional signed contribution is nonnegative. Negative shifts follow by complement symmetry. For $m=0$ the strict interval contains only zero. The [formal proof](Valley.lean) instead uses the additive recurrence and the fact that the bill on any layer interval never falls below both endpoint bills, proved in [Interior](Interior.lean) by induction and binomial unimodality.

Now write $i,j=2^{2m+1}\pm u$ in (1). If $|u|\ge B_m$ then $2|i-j|\ge4B_m$. Otherwise (2) gives the same lower bound on the sum of the two child charges. Divide by $4N$ with $N=2^{2m+2}$. This proves the matching lower bound for **both** objectives. The boundary $T=1,N=1$ costs $1/2$ without a launch. The exact no-launch statements are [plain_even](Plain.lean), [plain_odd and plain_one](Odd.lean).

For example, in hit units:

| $T$ | $N$ | Public launch | No launch |
|---:|---:|---:|---:|
| 1 | 1 | $1/4$ | $1/2$ |
| 2 | 2 | $1/4$ | $1/4$ |
| 3 | 4 | $1/8$ | $1/4$ |
| 4 | 8 | $1/8$ | $1/8$ |
| 5 | 16 | $3/32$ | $1/8$ |
| 6 | 32 | $3/32$ | $3/32$ |
| 7 | 64 | $5/64$ | $3/32$ |

The no-launch equality above is specific to the indicated private budget. It does not identify private bits with public bits. It shows precisely when paying for the first fair action and using the resulting public sign recovers the best possible timing.
