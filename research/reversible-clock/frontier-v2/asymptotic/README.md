# M6. Energy, deadline and retained memory on a clean reversible line

The instance has nodes 1 through $N$. Node 1 is freely toggleable. Node $i>1$ can be toggled iff its predecessor is occupied. The run starts empty and ends with exactly node $N$. A step between configurations of sizes $h$ and $h+1$ charges midpoint occupancy $m=h+1/2$ and peak $h+1$. Each toggle has $\alpha=\gamma=1$. All times and energies below use these normalized units, with $\tau_i>0$ and $\sum\tau_i\le D$ for finite $D>0$. Define $E_*(N,D,M)$ as the infimum over these paths and clocks under peak cap $M$. Monotone changes of the node index outside the predecessor rule are forbidden. Charging stops when the target state is reached. The model includes reversible toggles and the stated per-step power terms.

The [critical-deadline theorem](CRITICAL.md) determines the leading globally minimal energy, peak fraction, and move count at every deadline $D_N\sim c\sqrt N$, with a matching constructive family. It also places loss of the direct shortest path within a window of width $O(N^{-1/2})$.

## Constructive upper bound and global lower bound

**Theorem 1.** For integers $b\ge2$, $k\ge0$, $1\le N\le b^k$, there is a clean bridge with length $L\le\min((2b-1)^k,2^k N)$ and peak $P\le1+k(b-1)$. In particular, for a cap at least this peak,

$$
\max\{(2N-1)^2/D,\ \sqrt2(2N-1)\}
\ \le E_*(N,D,M)\ \le L^2/D+2L\sqrt P.
$$

A bridge of length one toggles the single target, preserving its supplied predecessor. Partition a larger interval into $q\le b$ consecutive positive pieces of lengths $n_j\le b^{k-1}$. Bridge all pieces in order, keeping their final nodes, then reverse the first $q-1$ bridges in backwards order while keeping the very last output. Before unwinding any piece its left endpoint remains present. The predecessor rule depends only on that endpoint and the inside of the piece. Thus induction gives the required legal path, clean except for its output. Each word is a palindrome of toggle indices by induction, since it conjugates the final child word by the earlier words. The inverse can be replayed using the same indices. Depth-zero has $N=1$. Redundant single-child levels can be discarded.

At most $q-1$ external occupied endpoints accompany a child, including its supplied predecessor if internal to the parent. This count also holds on the reverse sweep, which holds the parent's output. There are $2q-1$ child executions. Induction gives the first length bound and the peak bound. For the second length bound, sum $2^{k-1}n_j$ over all forward children and all but the final child again. This avoids a rounding loss for partially filled trees.

Given a path, take all durations $\min(D/L,1/\sqrt P)$. In the binding case its energy is at most $L^2/D+PD$ with $PD\le L\sqrt P$. Otherwise its energy is at most $2L\sqrt P$. The implementation uses the sharper common time based on the actual mean occupancy. For the lower bound, each node must have been placed to reach $N$, and all ancestors must have been removed to finish clean. Hence $L\ge2N-1$. Cauchy–Schwarz gives $\sum1/\tau_i\ge L^2/D$. Each step also satisfies $1/\tau_i+m_i\tau_i\ge2\sqrt{m_i}\ge\sqrt2$. These estimates hold on every path, including paths with repeated vertices. They also give a free-clock global lower bound when the deadline is removed.

This construction belongs to Bennett's reversible checkpointing family. The estimates above apply its move and storage tradeoffs to a midpoint retention energy and a continuous deadline. Bennett's original simulation theorem already establishes linear simulated time with polynomial auxiliary memory for any fixed positive exponent. [Bennett, SIAM Journal on Computing 18 (1989), 766–776](https://epubs.siam.org/doi/10.1137/0218053)

### Consequences for a growing line

* For fixed $k\ge1$ choose $b=\max(2,\lceil N^{1/k}\rceil)$. Then $L\le2^kN$ and $P\le1+kN^{1/k}$. The free-deadline energy is $O_k(N^{1+1/(2k)})$. Taking $k=2$ gives $O(N^{5/4})$ with $O(\sqrt N)$ peak and linear moves. The finite-deadline upper bound is $4^kN^2/D+2^{k+1}N\sqrt{1+kN^{1/k}}$.
* Fix $\rho>0$ and allow $M\ge N^\rho$ eventually. For $D=N^\beta$, fixed $\beta<1$, the global optimum is $\Theta(N^{2-\beta})$. Choose $k$ so $1/k<\rho$ and $1/(2k)\le1-\beta$ and apply Theorem 1 in both directions. For $\beta\ge1$, $\log E_*/\log N\to1$. For each fixed positive $\epsilon$ choose $k$ with $1/(2k)<\epsilon$ and $1/k<\rho$. This proves the exponent, leaving the multiplicative correction open.
* A single choice for the relaxed-cap problem is $k=\lceil\sqrt{\log N/(2\log 2)}\rceil$. With the same $b$, the upper bound is $O((N+N^2/D)(\log N)^{1/4}\exp(\sqrt{2\log 2\,\log N}))$. Indeed $4^k=O(\exp(\sqrt{2\log 2\,\log N}))$, and $2^k\sqrt{kN^{1/k}}$ has the same exponential factor times $O((\log N)^{1/4})$. Its peak is at most $1+kN^{1/k}$. In particular the free-clock optimum is $N^{1+o(1)}$. All logs here are natural.
* More generally suppose $M/\log N\to\infty$. Choose an integer $b$ tending to infinity no faster than $\min(\sqrt{M/\log N},\sqrt{\log N})$, and $k=\lceil\log_bN\rceil$. Then $1+k(b-1)\le M$ eventually, since $b=O(\sqrt{M/\log N})$, and it is $O((\log N)^{3/2})$. As $2^k=N^{o(1)}$, Theorem 1 gives $(N+N^2/D)N^{o(1)}$ as an upper bound, uniformly in $D$. Its global power exponent is sharp. This last estimate permits a subpolynomial loss even for $\beta<1$.

## Exact memory profile and limiting clock cost of a specified family

For the full bridge $N=b^k$ define the generating polynomial $H_k(z)=\sum_{j\ge0}c_jz^j$, counting toggles having midpoint $j+1/2$. Number the child intervals from 0. Forward child $j$ sees $j$ retained external endpoints. On the reverse sweep child $j<b-1$ sees $j+1$, and reversing preserves the midpoint histogram. Hence

$$
H_0(z)=1,\qquad H_k(z)=(1+2z+\cdots+2z^{b-1})^k .
$$

This gives $L=(2b-1)^k$, $P=1+k(b-1)$ exactly. Sample a step uniformly from the word. Its occupation is distributed as $m=1/2+\sum_{i=1}^k J_i$ for independent identically distributed $J_i$ with probabilities $1/(2b-1)$ at 0 and $2/(2b-1)$ at each $1,\ldots,b-1$. Thus $\mu=\mathbb E J_i=b(b-1)/(2b-1)$ and $\bar m=1/2+k\mu$. The histogram also directly yields exact sums of radicals for the deadline-free optimal energy $2\sum_j c_j\sqrt{j+1/2}$ and its duration $\sum_j c_j/\sqrt{j+1/2}$.

**Theorem 2 (fixed-family finite-deadline limit).** Hold $b\ge2$ and $d>0$ fixed. Let $k\to\infty$ and $D=dL/\sqrt{k\mu}$. The fixed bridge's optimal energy divided by $L\sqrt{k\mu}$ tends to $d+d^{-1}$ if $d<1$ and to $2$ if $d\ge1$.

Put $u=k\mu$. For common times $\min(D/L,1/\sqrt{\bar m})$, the normalized energy converges to the displayed quantity since $\bar m/u\to1$. For a lower bound choose the nonnegative multiplier $\lambda=u c$, $c=\max(d^{-2}-1,0)$. By stepwise arithmetic–geometric mean and the deadline, any clock costs at least $2\sum_i\sqrt{m_i+\lambda}-\lambda D$. After normalization this becomes $2\mathbb E\sqrt{m/u+c}-cd$. The variance of $m/u$ is $O_b(1/k)$ and its mean tends to one, so $m/u\to1$ in probability. Because $m/u$ is uniformly bounded for fixed $b$, the expectation tends to $\sqrt{1+c}$. Substitution gives the matching lower limit. Thus the best common clock attains the leading term for this particular family. This limit leaves open the best family of paths.

## A sufficient deadline for uniqueness of the shortest path

Let $A=(+1,\ldots,+N,-(N-1),\ldots,-1)$ be the path through the fully occupied configuration. Its peak is $N$, so statements here assume $M\ge N$. For $x\ge0$ write $G_P(x)=2\sum_{i\in P}\sqrt{x+m_i}$. The achievable time at price $x$ on $A$ is $T_A(x)=\sum_i(x+m_i)^{-1/2}$. Its own price is $0$ when $T_A(0)\le D$ and the positive solution of $T_A(x)=D$ otherwise.

**Theorem 3.** For $N\ge3$ define $x_0=(N-5/2)/3$. If $D<T_A(x_0)$, $A$ is the unique globally optimal path. This holds for every $N\ge28$ when $D=12$, and for $D=o(\sqrt N)$ eventually. The clock on $A$ is unique by strict convexity. The criterion is sufficient and does not determine the precise transition deadline.

Take any clean path $P$ of length $2N-1+2q$ and peak $K$. It has $N+q$ placements because its net occupancy change is one. At the first placement of $N$, each ancestor has already appeared. Every ancestor must also be present at some time at or after that cut. To see this, node $N-1$ is present at the cut. Descend in $i$: once $i+1<N$ is present, it must eventually be removed to reach the clean target, requiring $i$ at that removal. Thus every ancestor missing at the cut is placed again. There are at most $q$ such missing ancestors and $K\ge N-q$. If $q=0$, all nodes are present at the cut and there are no earlier removals. First placements force increasing order. The final removals must be in descending order so that the predecessor of each node remains until its removal. This proves uniqueness of the shortest path.

Going from empty to peak $K$ to final occupancy one requires each midpoint $1/2,\ldots,K-1/2$ on the climb and $3/2,\ldots,K-1/2$ again on the descent. Their contributions equal those from the direct path for $K$. Relative to this common contribution, $P$ has $2(q+N-K)$ further steps, each charged at least $1/2$, and $A$ has $2(N-K)$ further steps, each charged at most $N-1/2$. Since $N-K\le q$, this proves

$$
G_P(x)-G_A(x)\ \ge\
4q\,[2\sqrt{x+1/2}-\sqrt{x+N-1/2}] .
$$

For $x>x_0$ the bracket is positive. If $D<T_A(x_0)$, the binding price $x$ of $A$ satisfies $x>x_0$. Every feasible timed $P$ has energy at least $G_P(x)-xD$, and $A$ with its own clock attains $G_A(x)-xD$. This direct certificate avoids any interchange of the global min and max.

Put $a=(N-1)/3$ and $f(t)=(a+t)^{-1/2}$. The direct-path histogram at $x_0$ gives $T_A(x_0)=f(0)+2\sum_{j=1}^{N-1}f(j)$. This is twice the unit-mesh trapezoidal sum plus $f(N-1)$. Convexity bounds it below by $2\int_0^{N-1}f(t)\,dt+f(N-1)=4\sqrt a+1/(2\sqrt a)$. This exceeds 12 for $a\ge9$, and grows as $\Omega(\sqrt N)$.

When $D=o(\sqrt N)$ and $M\ge N$ the exact global optimum has the sharper leading term $(2N-1)^2/D$. In fact the common deadline-exhausting clock on $A$ gives $(2N-1)^2/D+D(N^2-1/2)/(2N-1)$ by summing its midpoint histogram. The relative excess above the all-path lower bound is $O(D^2/N)=o(1)$.

## CPU reproduction and proof coverage

Run these from the project root with Python 3.

    python3 -B asymptotic/check.py
    python3 -B asymptotic/bridge.py 64 4 --deadline 12 --replay
    python3 -B asymptotic/bridge.py 1000 10 --deadline 100

The second command constructs all 343 toggles, reaches precisely node 64 and verifies peak 10. It returns a feasible uniform-clock energy $829231/84$. The third computes the histogram recursively without expanding the path. With very large arity or depth the histogram or recursion can exhaust machine resources.

The deterministic checker replays 320 paths (110708 toggles), checks 24 full-block histograms, and enumerates every simple clean path for $N=1,\ldots,5$ (1, 1, 2, 16, 6280 paths). The last check tests the peak/length bound, required occupancy crossings, unique shortest path, and strict price ordering at $x=N$ by directed integer square-root enclosures. These are finite tests of the implemented construction. The asymptotic limits, arbitrary-arity induction, and all-$N$ uniqueness argument above are written proofs. The separate Lean inventory identifies the narrower facts checked by the kernel. The multiplicative corrections at the nearly linear frontier and the exact energy penalty under caps of order $\log N$ remain open here.
