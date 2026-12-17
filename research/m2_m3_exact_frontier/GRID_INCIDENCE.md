# An elementary incidence proof for M3

Use the bounded-action A2 model in the question, with $F(s)=s+e^s$, $\varepsilon=r^2$ and $\sigma=\sqrt r$. For $P\ge256$ and $P\sigma\le2$, the following elementary count gives
$$
2^b\ge c r^{-2}\sqrt{P\sigma}/\sqrt{\log(2/\sigma)}.
$$
The argument in [NO_LOG_PROOF.md](NO_LOG_PROOF.md) removes the square-root logarithm by Fourier analysis and extends to other uniformly curved functions. Both estimates imply the same leading coefficient $7/8+\kappa/2$ for the converse at $P=\lceil\varepsilon^{-\kappa}\rceil,\ 0<\kappa\le1/4$. Constants below can depend on the fixed support and upper density bound.

## Two queries and jointly occupied bins

Use the elementary selection proved in Sections 1–2 of [NO_LOG_PROOF.md](NO_LOG_PROOF.md). After fixing independent seeds, it supplies a single query $t_0$ and a retained set $G$ of source mass greater than $1/2$. In each message there is a partner $t_1$ with $1/P\le|\theta|=|t_1-t_0|$ and $D=|a_1-a_0|\le16/P$. Both conditional mean squared errors on these states are at most $256r^2$. The same dyadic argument shows that any two retained states of a common message, with $t_0$-sensor means in the same $\sigma$-bin and $u=|s-s'|\le H=P\sigma/256$, satisfy $u\le C r$. The proof only uses the two differences bounded by $\sigma,H$, so the states need not lie in the same cell of a prescribed $s$-tiling.

Bin both sensor means $w_i=v-a_i s$ at width $\sigma$. At a common query, two retained states sharing that sensor bin have targets separated by at most $C r$ by Gaussian overlap. Indeed the integral of $pq/(p+q)$ for their measurement densities is bounded below by $\Phi(-1)$, and pointwise minimization of their combined squared risk gives the claim. In a joint bin the two query differences imply $|\theta||\Delta F|\le2Cr$. Thus $u\le CPr\le H$ for all sufficiently small $r$, uniformly in $P$. Dyadic crowding gives $u\le Cr$. From $T_{t_0}$ and $w_0$ it follows that $|\Delta z|\le Cr,\ |\Delta v|\le C\sigma$. A joint bin carries at most $C\sigma r^2$ of retained mass.

## Exponential chart and common-neighbor count

Fix a message. If $D\le\sigma$, each $w_0$-bin meets $O(1)$ partner bins because $|w_1-w_0|\le D L$, giving $O(1/\sigma)$ joint bins in total. Suppose $D>\sigma$ and put $N=D/\sigma>1$. Split the $w_0$-bins into consecutive blocks of $\lceil N\rceil$ bins. There are $O(1/D)$ blocks in the fixed support, with $O(N)$ possible $w_1$-bins per block. Index rows and columns by their consecutive integer bin indices, including gaps.

Let $d=a_1-a_0$ retain its sign. With row and column midpoints $x_i,y_j$ and a common block origin $x_*$, put
$$
U_i=(x_i-x_*)/d,\qquad V_j=(y_j-x_*)/d .
$$
The chart coordinates lie in a fixed compact interval for all bins incident to this block. At an occupied pair, $s=U_i-V_j+O(1/N)$. Choose $f_i$ as the target $T_{t_0}$ of any retained state in row $i$, and $g_j$ as $T_{t_1}$ from any retained state in column $j$. Gaussian overlap shows that their respective discrepancies from the two targets of a witnessing state are $O(r)$. Consequently
$$
f_i-g_j=\theta F(U_i-V_j)+O(r+|\theta|/N).
$$
Let $A_i=f_i/\theta-U_i,\ B_j=g_j/\theta-V_j,\ X_j=e^{-V_j}$. Every occupied pair satisfies
$$
|B_j-(A_i-e^{U_i}X_j)|\le C(1/N+rP)\le C'/N.
$$
The last inequality uses $N\le16/(P\sigma)$ and $r\le\sigma$. Both exponentials have derivatives bounded away from zero on the chart range. Rows $i,i'$ at index distance $k\ge1$ give lines differing in slope by at least $ck/N$. Distinct column coordinates have spacing at least $c/N$. A column incident to both lines has $X_j$ in an interval of length $C/k$, because their affine difference has absolute value at most $2C'/N$. The two rows therefore share at most $C(1+N/k)$ columns.

For column degrees $d_j$, double counting now gives
$$
\sum_j {d_j\choose2}\le C N^2\log(2N).
$$
Indeed there are $O(N)$ row pairs at any fixed index distance $k\le C N$. If $E=\sum_j d_j$, then by Cauchy–Schwarz $E^2/(C N)\le \sum_j d_j^2\le C N^2\log(2N)+E$, whence $E\le C N^{3/2}\sqrt{\log(2N)}$. Summing the blocks bounds the joint-bin count per message by
$$
(C/\sigma)(P\sigma)^{-1/2}\sqrt{\log(2/\sigma)} .
$$
The same estimate includes $D\le\sigma$ by $P\sigma\le2$, after adjusting the constant. Combining the count, the joint-bin mass and $\mu(G)>1/2$ proves the theorem. The formal kernels named exponential_chart, thick_line_multiplicity, common_column_bound and two_query_bin in [M2M3Exact.lean](M2M3Exact.lean) check algebra used in this route. The mass selection and graph count are written arguments.

## Nonuniform sets and remaining gaps

For a cardinality $m=\lceil\varepsilon^{-\kappa}\rceil\ge2$, take $Q=\{1\}\cup\{jr/[8(m-1)]:0\le j\le m-2\}$. Use a two-endpoint code with noise fixed at the physical $\sigma=\sqrt r$ and endpoint RMS at most $r/2$. The pinned two-endpoint construction (M2.2) achieves this by shrinking the target residue mesh by a fixed factor and using a sufficiently large Gaussian guard, at cost $(7/8)\log_2(1/\varepsilon)+o(\log(1/\varepsilon))$. Every query in the cluster reuses the answer at 0. Since $\|F\|_\infty<3$, its RMS is at most $r/2+3r/8<r$. The endpoint converse supplies the matching lower bound for every admissible set. The optimal nonuniform exponent is therefore $7/8$. When $\kappa=0$ the literal cardinality one cannot include both endpoints.

For the worst set, the uniform grid with denominator $m-1$ and the direct two-coordinate cache give lower and upper normalized limits bounded below by $7/8+\kappa/2$ and above by $1$, respectively, for $0<\kappa<1/4$. The uniform grid itself has upper bound $\min(1,7/8+\kappa)$ from M3.2. Its maximum residual gap is $1/16$, attained by these bounds at $\kappa=1/8$. At $\kappa\ge1/4$ both worst and uniform slopes equal one, using M3.2 on the uniform mesh (rounding $m-1$ has no exponent cost). For the open interval the precise uniform and worst exponents and their possible equality remain undecided.
