# A uniform code for three moving queries

Let $q_0,q_1,q_2$ be any three points of $[0,1]$, each allowed to depend arbitrarily on $r$. The notation indexes the three queries, independently of their spacing. Write $u=F(s)$, $F(s)=s+e^s$ on $[0,\log 2]$, and $\sigma=\sqrt r$. For all sufficiently small $r$, the minimum message count for this menu satisfies
$$
 N\le C r^{-2}B^{1/4}\log(1/r),\qquad B=\sigma\sqrt{8\log(1/r)}.
$$
All constants are independent of the menu. The same bound holds if each query is within $r/(16h)$ of some $q_i$, where $h=\sqrt B/8$. In particular the unrestricted limsup coefficient for three moving queries, and for such clouds with any number of points, is at most $15/16$. For the moving triple used in the earlier restricted converses, this excludes unrestricted saturation at $1$. A grid of step $1/P$ spanning the interval is not contained in the union of three such shrinking clouds.

**A finite integer code.** Set $K=\lfloor\sqrt{h/(64\lambda)}\rfloor$, $D=8K$, $\lambda=100 B$. For small $r$, $K\ge 2$. Put $b_j=D+j$ and use digit vectors $n\in\{0,\ldots,K-1\}^3$. Use action $a_i=i/2$ at query $q_i$. Define the integer
$$
 C_i(n)=\sum_{j=0}^2(j-i)b_j n_j.
$$
If two such integers coincide, put $e_j=n_j-n'_j$. Writing the difference as $D H+J$, we have $H=\sum(j-i)e_j$, $J=\sum j(j-i)e_j$ and $|J|\le 6(K-1)<D$. Since $D\mid J$, $J=H=0$. For the two indices $j,k\ne i$ the resulting homogeneous two-by-two system has determinant $(j-i)(k-i)(k-j)\ne0$. Thus $e_j=e_k=0$. Conversely equal visible digits give equal integers. Distinct visible pairs have integer codes at distance at least one. This argument is uniform in the real query values.

**Translated centers.** Divide the range of $u$ into half-open anchors of width at most $h$, retaining the rightmost endpoint. Let $u_A$ be the left endpoint, $s_A=F^{-1}(u_A)$, $d=F'(s_A)\in[2,3]$. On the anchor,
$$
 \left|s-s_A-(u-u_A)/d\right|\le h^2 .
$$
Indeed Taylor expanding $F$ around $s_A$ uses $F''\le2$, $d\ge2$, and $|s-s_A|\le|u-u_A|/2$. Take $T=8h$ and set $x_j=\lambda b_j$. Relative centers are
$$
 U_n=\sum_j x_j n_j,\quad V_n=d^{-1}\sum_j a_j x_j n_j,\quad Z_n=\sum_j q_j x_j n_j .
$$
Each of $U_n,Z_n,V_n$ lies in $[0,h/2]$, since $3\lambda(8K+2)(K-1)\le30\lambda K^2<h/2$. At action $i$,
$$
 V_n-a_i U_n/d=\lambda C_i(n)/(2d),\qquad
 Z_n-q_i U_n=\sum_{j\ne i}(q_j-q_i)x_j n_j .
$$
The first expression has diameter at most $h<T/2$ on the cube, so its distinct values on the circle of circumference $T$ have distance at least $\lambda/(2d)\ge100B/6$.

Choose translates $p=(p_u,p_z,p_v)$. A translate covers a state if for some digit vector $n$
$$
 |u-p_u-U_n|\le r/32,\quad |z-p_z-Z_n|\le r/32,\quad
 \operatorname{dist}_T(v-p_v-V_n,0)\le B/16.
$$
The modular condition repeats the centers along $v$. Take $p_u$ uniform in $[u_A-h,u_A+2h]$, $p_z$ uniform in $[-1,2]$, and $p_v$ uniform on the circle, independently. For every fixed state inside the anchor the three requirements for a prescribed $n$ occupy a rectangular set of translation probability at least $c r^2 B/h^2$. The intervals fit in the stipulated ranges when $r$ is small and $z\in[0,1]$. Different digit vectors give disjoint translation sets. Indeed simultaneous membership implies $|U_n-U_{n'}|\le r/16$ and $\operatorname{dist}_T(V_n-V_{n'},0)\le B/8$. Choose $i$ other than some index at which $n,n'$ differ. Then their visible pairs differ. Their sensor projections modulo $T$ must differ by at least $100B/6$, but by the triangle inequality this distance is at most $B/8+r/16$. Thus a random translate hits every fixed state with probability at least $p_*=cK^3r^2B/h^2$.

Take $m=\lceil 5\log(1/r)/p_*\rceil$ independent translates per anchor. For any source state its probability of being missed by all $m$ is at most $r^5$. Integrating over the source and fixing the whole finite list gives one deterministic list with unconditional uncovered source mass at most $r^5$. Cache the anchor and the first covering translate's index. Use one exception message for the uncovered states. All membership tests and the choice of first index are Borel. The decoder knows the fixed translate lists, matching the model's convention that the alphabet measures the message storage. There are $O(1/h)$ anchors. The total alphabet size is at most $C r^{-2}(h/(K^3B))\log(1/r)=O(r^{-2}B^{1/4}\log(1/r))$.

**Decoder.** Given $t$, choose a nearest $q_i$ with fixed tie rule. For a covered state take the one legal read with $a_i$ and subtract $p_v-a_i(s_A+(p_u-u_A)/d)$, then reduce modulo $T$. At any covering digit $n$, the result has circular distance at most $B/16+\sigma |G|+h^2+r/32$ from $\lambda C_i(n)/(2d)$. On $|\sigma G|\le B$ this is less than $2B$, so nearest projected center determines the visible pair uniquely. Return
$$
 p_z-q_i p_u +\sum_{j\ne i}(q_j-q_i)x_j n_j-(t-q_i)u_A .
$$
At $t=q_i$ the error is at most $r/16$. At a cloud query with $|t-q_i|\le r/(16h)$, the extra error is at most $r/16$ since $|u-u_A|\le h$. Clip all estimates to $[-3,1]$, and return any value in this interval on the exception message. A normal tail bound gives $\Pr(|\sigma G|>B)\le2r^4$. Each fixed query therefore has MSE bounded by $(r/8)^2+16(2r^4+r^5)\le r^2$. All queries use the same stored message.

### A finite deterministic covering list with no exceptions

There is also a version with the same asymptotic size that covers every source state. It makes the covering step a finite algorithm and yields a conditional MSE bound uniform in the state. For each anchor use a rectangular net in $(u,z,v)$ including its endpoints, with spacings at most $r/256,r/256,B/256$. The original closed support box in these coordinates is a product. There are at most $C r^{-3}$ net points per anchor. On each of the first two translation intervals above use an equally spaced finite grid including endpoints with steps at most $r/256$, choosing the minimum number of intervals that achieves this. On the translation circle use equally spaced points, with step at most $B/256$ and without duplicating zero. Use the uniform law on the product of these three finite grids.

For a single net point and one digit tuple, translate hits with the tighter box radii $r/64,r/64,B/32$ have probability at least $c r^2 B/h^2$. In either interval, a window of length at least eight mesh steps contains at least half its length divided by the step in grid points. These windows lie within the full translation intervals by the center-span margins. On the circle the same count holds across zero. The disjointness proof for the outer boxes applies also to the tighter boxes. At each greedy iteration sum the hit counts over all still-uncovered net points. A maximizing translate covers at least a $p_*$ fraction of these, by the finite average. After $\lceil C\log(1/r)/p_*\rceil$ iterations the number missed is below one. Store the resulting finite translate list as part of the public code specification. Any state in the anchor is within one mesh step per coordinate of a covered net point, giving the original outer box by the triangle inequality. The decoder and the stated message count then apply without the exception message. The conditional risk is at most $(r/8)^2+32r^4$. This argument also works for the variable-radix code by replacing $K^3$ by its actual number of tuples and $h$ by its anchor width.
