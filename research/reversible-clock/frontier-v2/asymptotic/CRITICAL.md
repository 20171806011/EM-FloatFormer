# The global optimum when the deadline scales as the square root of the line length

Use the normalized clean line, midpoint retention costs, unit operation coefficients and $M\ge N$ of [the M6 model](README.md). All statements concern the optimum over **every legal timed schedule**. The arguments use a price to certify lower bounds and legal paths to certify upper bounds. Write $A$ for the direct $2N-1$ move path. Let $G_P(x)=2\sum_i\sqrt{x+m_i}$ and $T_P(x)=\sum_i(x+m_i)^{-1/2}$.

## The sharp leading energy and peak

**Theorem.** Suppose $D_N/\sqrt N\to c$ with $0<c<\infty$. There is a unique $s>0$ solving

$$
c=
\begin{cases}
4(\sqrt{s+1}-\sqrt s), & s\ge1/3,\\
4/\sqrt s-8\sqrt s, & 0<s\le1/3 .
\end{cases}
$$

Set $p_s=\min(3s,1)$ and
$$
g(p,s)=\frac83[(s+p)^{3/2}-s^{3/2}]+8(1-p)\sqrt s.
$$
Then
$$
\lim_{N\to\infty}\frac{E_*(N,D_N,M)}{N^{3/2}}=g(p_s,s)-sc .
$$
For every sequence of optimizers, and even for feasible schedules within $o(N^{3/2})$ of the optimum, the peak divided by $N$ tends to $p_s$ and the move count divided by $N$ tends to $4-2p_s$. The two displayed branches are strictly decreasing in $s$ and join at $c=4/\sqrt3$, with range $(0,\infty)$.

For instance $c=2$ gives $s=9/16$, peak fraction 1 and normalized energy $71/24$. At $c=4$ the price coefficient is $1/4$, peak fraction $3/4$, normalized length $5/2$ and normalized energy $7/3$. These are limits. The path with minimum energy for a particular finite $N$ can have different statistics.

### Uniform lower bound for every path

Take a path of peak $K$ and length $L=2N-1+2q$. Write $p=K/N$, $r=q-(N-K)\ge0$ by the cut argument in [Theorem 3](README.md). Count both the climb to $K$ and the descent, and charge each remaining move at least $1/2$. At $x=sN$ this gives

$$
G_P(x)\ge 4\sum_{j=0}^{K-1}\sqrt{x+j+1/2}-2\sqrt{x+1/2}
             +4(q+N-K)\sqrt{x+1/2}.
$$

After division by $N^{3/2}$ the sum becomes four times the midpoint Riemann sum for $\sqrt{s+y}$ over $0\le y\le p$. Its error is $O_s(1/N)$ uniformly in $K\le N$, because the integrand is Lipschitz with constant at most $1/(2\sqrt s)$ and the mesh is $1/N$. The subtracted term is $O_s(1/N)$. Bound the final positive term below using $\sqrt{x+1/2}\ge\sqrt{x}$. This retains an explicit penalty for excess moves and gives

$$
\frac{G_P(sN)}{N^{3/2}}\ge g(p,s)+4\sqrt s\,r/N-O_s(1/N).
$$

The inequality is uniform even for very long paths. Any clock meeting $D_N$ has $E\ge G_P(sN)-sN D_N$. For fixed $s>0$, $\partial_p g=4\sqrt{s+p}-8\sqrt s$ and $\partial_p^2g=2/\sqrt{s+p}>0$, so the unique minimum on $[0,1]$ occurs at $p_s$. This proves the global lower bound $g(p_s,s)-sc$ in the limit for the specified $s$.

### Matching legal schedules

For a desired fixed $0<p\le1$, allocate $m=\max(1,\lfloor pN\rfloor)$ consecutive final nodes to the tail. Split the first $N-m$ nodes into consecutive blocks of size $\lfloor\sqrt N\rfloor$, allowing a shorter final block. Write $h=O(\sqrt N)$ for their number. Execute a direct clean bridge on each prefix block, retaining just its final node alongside the earlier endpoints. Then execute the direct clean bridge on the entire tail. Reverse the prefix bridges in backwards order with the final target retained. Each bridge uses the predecessor endpoint from the preceding interval. Its reversal preserves that endpoint. Hence all steps are legal and the result is precisely the target node. When $p=1$ there are zero prefix blocks and the construction is $A$.

The prefix work has $4(N-m)-2h$ moves of occupancy at most $h+\lfloor\sqrt N\rfloor+1=O(\sqrt N)$. The tail has $2m-1$ moves with the direct-path midpoint histogram shifted by $h$. Its peak is $m+h$; the prefix peak is $O(\sqrt N)$. Its total move count is $4N-2m-2h-1$. Thus the complete schedule approaches peak fraction $p$ and length fraction $4-2p$.

Assign $\tau_i=(sN+m_i)^{-1/2}$ at the same fixed $s>0$. The normalized prefix price sum tends to $8(1-p)\sqrt{s}$ and its time divided by $\sqrt N$ tends to $4(1-p)/\sqrt{s}$. On the tail use the two Riemann sums for $\sqrt{s+y}$ and $(s+y)^{-1/2}$ on $[0,p]$. The shift $h/N=O(N^{-1/2})$ perturbs each normalized summand by $O_s(N^{-1/2})$ by Lipschitz continuity. The endpoints or incomplete last block affect the stated limits by $o(1)$. Consequently

$$
G_P(sN)/N^{3/2}\to g(p,s),\qquad
T_P(sN)/\sqrt N\to 4(\sqrt{s+p}-\sqrt s)+4(1-p)/\sqrt s.
$$

Set $p=p_s$ and use the $s$ specified by the theorem. The latter limit equals $c$. Multiply all durations by the positive number $D_N/T_P(sN)\to1$. The clock now meets the deadline exactly. Before rescaling the energy equals $G_P(sN)-sN T_P(sN)$; each of its two nonnegative physical components is multiplied by a factor tending to one under rescaling. Both components are $O_s(N^{3/2})$ because their sum is. This proves attainment of the claimed leading upper bound. It does not require an exact finite-$N$ saddle point.

For any near-optimal sequence, the matching upper bound forces both nonnegative penalties $g(K/N,s)-g(p_s,s)$ and $4\sqrt s\,r/N$ to vanish. Compactness and the unique minimizer of $g$ force $K/N\to p_s$. Since $q=N-K+r$, the asserted normalized move count follows.

## The narrow window for losing the unique shortest optimizer

The preceding limit gives the macroscopic behavior of peak and length. A separate finite comparison localizes loss of the **exact** direct path. For $N\ge11$ put $x_+=(N-5/2)/3$, $x_-=(N-21/2)/3$ and
$$
D_-=T_A(x_+),\qquad D_+=T_B(x_-).
$$
Here $B$ runs $+1,+2,-1,+3,\ldots,+N,-(N-1),\ldots,-3,+1,-2,-1$. Node 2 remains present while node 1 is absent, so the central segment is legal. Relative to $A$, its midpoint histogram adds two moves at each of $3/2,5/2$ and removes two at $N-1/2$, as follows by shifting the central segment's occupancy down one and adding the two toggles of node 1.

* If $D<D_-$, Theorem 3 of [the M6 note](README.md) proves $A$ is uniquely globally optimal.
* If $D\ge D_+$, $B$ beats $A$ strictly. Indeed $B$'s own optimal price obeys $0\le\lambda_B\le x_-$ including the slack case. For $0\le x\le x_-$, $2\sqrt{x+5/2}\le\sqrt{x+N-1/2}$, and $\sqrt{x+3/2}<\sqrt{x+5/2}$. Thus $G_B(x)-G_A(x)=4(\sqrt{x+3/2}+\sqrt{x+5/2}-\sqrt{x+N-1/2})<0$. Evaluate this at $\lambda_B$. The fixed-path primal equality for $B$ and lower bound for $A$ show $E_B(D)<E_A(D)$. In this region every global optimizer is longer than $A$.

Both boundaries equal $(4/\sqrt3)\sqrt N+O(1/\sqrt N)$ and $0<D_+-D_-=O(1/\sqrt N)$. To see this, put $a=(N-1)/3$. The expression for $T_A(x_+)$ is twice the trapezoidal sum of $(a+j)^{-1/2}$ on $[0,N-1]$ plus the final endpoint. For a decreasing function the discrepancy of this trapezoidal sum from the integral is bounded in magnitude by the difference between the left and right Riemann sums, at most $1/\sqrt a$. The integral is $2\sqrt a$. Consequently $D_-=4\sqrt a+O(N^{-1/2})$. Changing price by $8/3$ from $x_+$ to $x_-$ changes $T_A$ by $O(N^{-1/2})$ because there are $2N-1$ derivatives each $O(N^{-3/2})$ in magnitude. The histogram difference changes time by a strictly positive $O(N^{-1/2})$ at $x_-$. Both changes increase time. This localizes all ambiguity about optimality of $A$ to a window of width $O(N^{-1/2})$ without assuming a single switch inside the window.

## Finite checks

The M6 reproduction command checks the two-region histogram against all 861 explicit prefix/tail paths with $1\le m\le N\le41$. At $N=16384$ the rescaled feasible clock energies divided by $N^{3/2}$ lie in $[2.958241,2.958242]$ for $c=2$ and $[2.343069,2.343070]$ for $c=4$. All interval comparisons use integer square roots and rational arithmetic. If $g_N=G(sN)/N^{3/2}$ and $t_N=T(sN)/\sqrt N$, the exact energy after deadline rescaling is $g_N(t_N/c+c/t_N)/2-sc$ in these units. The checker also replays the longer witness at five sizes from 11 through 4096 and encloses both finite switch boundaries. The numbers illustrate the upper construction. The all-path lower bound, limit, and narrow window follow from the written proofs.
