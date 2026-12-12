# A stopping-time price for private bits is a cube isoperimetric profile

A controller has one private draw, faces two possible questions at each of $T$ rounds, and receives no correctness feedback. A public evaluator can adapt to previous questions, actions and fair signs. Its hidden test world stays **fixed**. How far below half the hits can it drive the controller? What changes if it scores just one round chosen predictably?

For a uniform private source on $N\ge1$ points and two fair **public** launch bits, the two optimal deficits in hit units are exactly

$$
\boxed{\displaystyle
D_{\rm audit}^*(T,N)=D_{\rm total}^*(T,N)=\frac{c_T(N)}{4N}.}
$$

The total deficit is **not** divided by $T$. The two optimizations have different witnessing policies. The result is not about a post-action audit or a simultaneous optimum.

## What determines the integer $c_T(N)$?

Set $c_0(n)=0$. For $t\ge1$ the direct computation is

$$
 c_t(n)=\min_{i+j=n}\max\{|i-j|,\ c_{t-1}(i)+c_{t-1}(j)\}.
$$

The minimization is over nonnegative integers. There is an independent geometric test. Put $d=T-1$. For $0\le b\le 2^d$ and $a\ge0$,

$$
 c_{d+1}(a+b)+2b\le a+b
 \quad\Longleftrightarrow\quad
 \exists S\subseteq\{0,1\}^d:\quad |S|=b,\quad |N_1[S]|\le a ,
$$

where $N_1[S]$ includes the vertices of $S$ itself. This is a **vertex** problem, not an edge cut. The inverse statement connects actual controller feasibility with the classical cube isoperimetric profile; [geometric_test](Decision.lean) checks both implications for both objectives. The proof of the extremal family is included, not taken as a hypothesis.

Equivalently, reduce $N$ modulo $2^T$ to $n$. List the subsets of $[T]$ by size, then in lexicographic order of their increasing element lists. Count how many among the first $n$ contain $T$, say $B$. Then $c_T(N)=n-2B$. This costs $O(T)$ big-integer operations without generating those subsets. The denominator remains $4N$, not $4n$. The count gives the price; blindly reading the listed subsets as action words need not attain it.

## One bit short

A hard $r$-bit budget means $N=2^r$. Set $r=T-1$ and $H_m=\binom{2m}{m}/(4\cdot4^m)$. Both objectives have the following exact optima:

| Launch timing | Horizons sharing a value | Value |
|:--|:--|:--|
| Uniform public direction pair before the first question | $T=2m+1,\ 2m+2$ | $H_m$ |
| No launch at all | $T=2m+2,\ 2m+3$ | $H_m$ |
| No launch, $T=1$ | first action deterministic | $1/2$ |

Thus the fair raw sign seen after acting cannot always replace a launch even though it suffices together with a paid first action to attain the second row. At $T=3$ the public and plain optima are $1/8$ and $1/4$; at $T=4$ both are $1/8$. As $T$ grows, both are asymptotic to $1/(2\sqrt{2\pi T})$. This closes the constant for one missing bit without changing the fixed-world quantifier.

## Read and replay

* [Game and optimal control](GAME.md): observation order, lower bounds, constructive integer policies, role of public signs.
* [Inverse geometry](GEOMETRY.md): two recurrences, parity and overflow, square transposition, nested extremizers and classical references.
* [Finite consequences](FINITE.md): a faster recurrence, the launch-free theorem and the link to bandwidth.
* [Scaling](LIMITS.md): fixed missing bits, moderate shortages and fixed rates.
* [Proof scope and reproduction](COVERAGE.md), [Lean record](LEAN.txt), [fresh recheck](FRESH.txt), [exact CPU record](EXACT.json), [hashes](SHA256SUMS).

With Python 3.10+ run `bash verify.sh --cpu`. With Lean 4.36.0 and the documented prebuilt mathlib run `bash verify.sh --fresh`.

The [preceding public-audit result](https://github.com/20171806011/EM-FloatFormer/blob/4152843c1f22e19f52029da829df85ca01e603a3/research/causal-public-audit-time/README.md) allows freely chosen private atom weights and separately analyzes fixed cuts. Here the weights are forced equal. Neither a support cap with arbitrary weights nor an expected bit budget is interchangeable with this hard-tape model. The theorem is a finite causal control result, not a universal resource law for physical systems.
