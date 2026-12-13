# Scaling for a hard private tape

Take $r$ an integer with $0\le r\le T$, $N=2^r$, $k=T-r$. Let $D_T$ denote the [public-launch optimal deficit](GAME.md) for either objective. These are written consequences of the exact finite formula, not asymptotic Lean statements. Logs without a subscript are natural. Write $h_2$ for binary entropy in bits, $\Phi$ for the standard normal CDF and $\phi$ for its density.

| Regime as $T\to\infty$ | Conclusion |
|:--|:--|
| $k=0$ | Exactly zero |
| Fixed $k\ge1$, $z=\Phi^{-1}(2^{-k})$ | $\sqrt T\,D_T\to 2^k\phi(z)/4$ |
| $k\to\infty,\ k=o(T)$ | $D_T\sim\frac14\sqrt{2k\log 2/T}$ |
| $r/T\to R\in(0,1)$, $h_2(p)=R$, $0<p<1/2$ | $D_T\to (1-2p)/4$ |
| $r/T\to0$ | $D_T\to 1/4$ |

In particular one missing bit costs asymptotically $1/(2\sqrt{2\pi T})$, consistent with the exact central binomial result. With no launch all these limits hold too if $r\ge1$ eventually. Indeed by [the bootstrap bounds](FINITE.md) the plain optimum lies between the public answers at $(T,r)$ and $(T-1,r-1)$, with **the same** shortage $k$. At $r=0$ the no-launch optimum is instead $1/2$: (1) of [FINITE](FINITE.md) gives the lower bound, and the construction below gives the upper bound. Extra fair bits beyond $T$ can be ignored.

To spell out the deterministic case, at odd $T$ alternate signs separately on each coordinate starting positive. The signed sum has exactly one nonzero coordinate of unit magnitude. At even $T$ use the first action positive, then use the first raw sign to randomize the directions of an odd-length suffix: take the first queried coordinate's direction negative and the other direction to be that fresh sign. Alternate within each suffix coordinate. The suffix floor is the minimum of the two signed directions; conditional on a fixed first question it has expectation $-1$ if the first signed action was $+1$, and zero otherwise. Adding the first signed action gives at least $-1$ globally. For one audit the trivial upper bound is $1/2$.

## 1. Controlling the partial layer

For $k\ge1$, let $j$ be the least integer with $A_T(j)=\sum_{i\le j}\binom Ti\ge N$; $A_T(-1)=0$. Write $s=N-A_T(j-1)$ and $W=\binom Tj$. Use $U(T,j,s)$ as in [FINITE](FINITE.md). Then

$$
 c_T(N)=\binom{T-1}{j-1}+s-2U(T,j,s).
$$

Let $M$ be the size of a uniformly selected set among the first $N$ simplicial sets. By symmetry on full layers,

$$
 \frac{c_T(N)}{N}=1-\frac{2\mathbb EM}{T}
 +\frac{2}{N}\big((j/T)s-U(T,j,s)\big). \tag{1}
$$

The correction is nonnegative: swapping the last coordinate for any earlier missing coordinate maps into the lexicographic prefix injectively. If $j/T\in[\epsilon,1-\epsilon]$, it is $O_\epsilon(W\log T/(NT))$, uniformly in $s$.

For the latter estimate sample a uniform $j$-set conditional on containing coordinate $T$. Swap that coordinate with one uniformly chosen absent coordinate. The result is uniform conditional on omitting $T$ by permutation symmetry of the other indices. Consider membership of these two sets in the lex prefix. Unless the replacement index is among the first $L$ coordinates or the initial set agrees with the cutoff on all those coordinates, the two outcomes agree. The first event has probability at most $L/(T-j)$. For $L=O_\epsilon(\log T)$, the conditional chance of matching each prescribed next bit given all previous matches is at most $1-\epsilon/2$ for sufficiently large $T$, by sampling without replacement. Choose $L$ so the second event has probability at most $T^{-2}$. Thus the two conditional prefix probabilities differ by $O_\epsilon(\log T/T)$. Multiplication by $W(j/T)(1-j/T)$ gives the stated discrepancy in counts. Empty or full prefixes have zero discrepancy. Also $W/N$ is bounded in this range, since $N>A_T(j-1)\ge \binom T{j-1}$.

## 2. Fixed, positive shortage

The binomial central limit theorem and continuity and strict monotonicity of $\Phi$ give $(2j-T)/\sqrt T\to z$. Stirling's formula in this central window gives $W\sim 2^{T+1}\phi(z)/\sqrt T$. Hence the complete lower layers contribute

$$
 \binom{T-1}{j-1}=(j/T)W\sim 2^T\phi(z)/\sqrt T .
$$

The partial layer contributes $(1-2j/T)s+O(W\log T/T)=O(2^T/T)$ by the discrepancy bound. Divide by $4N=4\cdot2^{T-k}$.

## 3. Positive or vanishing tape rate

For $j\le T/2$, the bounds $\binom Tj\le A_T(j)\le(T+1)\binom Tj$ give the entropy exponent from Stirling's formula. The same exponent applies to $A_T(j-1)$ away from zero. Since $k\ge1$ implies $j\le T/2$, bracketing $N$ by the adjacent cumulative counts yields $j/T\to p$ when $r/T\to R\in(0,1)$. For every fixed $\eta\in(0,p)$ the fraction of selected sets of size at most $(p-\eta)T$ goes to zero exponentially by the strict increase of $h_2$ there. Thus $\mathbb EM/T\to p$ and the correction in (1) vanishes.

When $r/T\to0$, the same exponent comparison gives $j/T\to0$. The last coordinate is present with frequency at most $j/T$ by the injection above, even if the partial layer is tiny. This proves the endpoint directly. In particular $D_T=1/4$ already holds exactly whenever $2^r\le T$.

## 4. Growing sublinear shortage

Now $k\to\infty$ and $k=o(T)$. The entropy exponent forces $j/T\to1/2$; the central limit theorem forces $\delta\sqrt T\to\infty$ with $\delta=1-2j/T>0$, because the target quantile tends to zero. Consecutive downward binomial ratios starting at $j$ are at most $j/(T-j+1)\le1-\delta$. For the first $\lfloor1/\delta\rfloor$ steps they are also at least $1-C\delta$ for a numerical $C$ and large $T$, since $1/(\delta T)=o(\delta)$. Consequently

$$
 A_T(j-1)\asymp A_T(j)\asymp W/\delta,\qquad N\asymp W/\delta.
$$

The first comparison uses the lower bound on the product of those first ratios, the upper bound a geometric series. Stirling at $j/T=(1-\delta)/2$, with the Taylor expansion of binary entropy, now gives

$$
 k\log 2=T\big(\delta^2/2+O(\delta^4)\big)+\log(\delta\sqrt T)+O(1).
$$

Since $\delta\sqrt T\to\infty$, $\log(\delta\sqrt T)=o(T\delta^2)$, so $\delta\sim\sqrt{2k\log 2/T}$. Also

$$
 0\le j-\mathbb EM\le \frac WN\sum_{u\ge1} u(1-\delta)^u=O(1/\delta).
$$

In (1) this shifts the mean term by $O(1/(T\delta))=o(\delta)$; the partial-layer correction is $O(\delta\log T/T)=o(\delta)$. This proves the moderate-shortage equivalence without assuming a Gaussian relative error far out in the tails.
