# Sparse blocks improve the moving-triple lower exponent to 17/19

For the unrestricted one-read model on the noise ray $r=\sigma^2$, let $n=1/\sigma$ and $T_r=\{0,\sigma,1\}$. For all sufficiently small $r$,

$$
N_*(T_r;r)\ \ge\ c\,r^{-2}\sigma^{8/19}\,[\log(2/\sigma)]^{-2/19}.
$$

The lower memory coefficient is $17/19$, improving $25/28$ by $1/532$. The bound also holds after adjoining any number of queries. The proof is a written finite-graph argument after the Gaussian and volume reduction in [the triple converse](MOVING_TRIPLE_LOWER.md).

## Geometry used by the count

Fix a seed and message, and consider the good states of that converse. When the near action difference $d=|a_0-a_\sigma|\le\sigma$, their total mass in one message is $O(r^2)$. For $d>\sigma$, fix a nonempty auxiliary height band. Write $E$ for its edge count, $A$ for the sum of its row and column vertex counts, $D=E/A$, and $C$ for scale-independent constants that may increase. The reduction gives four estimates.

1. $E\le Cn$, and over all bands $\sum A\le Cn$.
2. Each edge has mass at most $C\sigma r^2$.
3. Every rectangle of edges on integer labels satisfies $|i-i'|\,|j-j'|\le Cnd$.
4. An axis-parallel square of side $S\ge1$ contains at most $CS/d$ edges.

We prove $D\le C n^{8/19}[\log(2n)]^{2/19}$ uniformly in the band. We can assume $D$ exceeds a sufficiently large absolute constant. Two inequalities used below are $A\le Cn/D$ and $D^2\le Cn$, the latter following from $E\le A^2$.

## A sparse side at any prescribed scale

Partition the integer labels on each axis into blocks of integer length $S\ge1$. Call a block heavy if it contains more than

$$
K=C_0\sqrt{\frac{nS}{D^2d}}
$$

active original labels, with $C_0$ a sufficiently large absolute constant. There are at most $A/K$ heavy blocks on either side. By the square bound their intersections carry at most $C A^2S/(dK^2)\le E/4$ edges, using $A/D\le Cn/D^2$. The remaining edges have a light endpoint. Thus a subgraph with $e\ge 3E/8$ edges exists for which one side uses only light blocks. Its physical labels on that side have at most $K$ entries per block, including when $K>S$. Its two vertex counts are at most $A$.

When a maximum degree is needed, split each vertex into groups of at most $\lceil D\rceil$ incident edges. On either side the number of resulting vertices is at most $A+e/\lceil D\rceil\le 2A$. Each edge still corresponds to a unique original pair. In particular at a fixed clone, the **physical** labels of all its neighbors are distinct. Square counts and area inequalities still hold for the images of cloned edges. This splitting also removes the degree-bucketing logarithm in the older $3/7$ estimate if applied directly to that proof.

## Counting rectangles with a long row displacement

Use $S=\lceil(nd)^{1/3}\rceil$, orient the selected graph so that columns have light blocks, and split vertices as above. If $D\le C_1S$, then $D\le C n^{1/3}$. Otherwise take $C_1$ sufficiently large. For each ordered pair of row clones define $b_{ii'}$ to be their number of common column clones. Summing $b_{ii'}$ is summing squared column degrees, hence gives at least $e^2/(2A)$. The contribution of row pairs with **physical** displacement at most $S$ is bounded by $(2S+1)e$. At a fixed column clone and initial row, each possible second physical label supplies at most one neighbor. Removing these pairs leaves at least $cE^2/A$ wedges. Cauchy–Schwarz over at most $4A^2$ ordered row pairs gives

$$
R_{\rm long}=\sum_{|i-i'|>S} b_{ii'}^2\ \ge\ c E^4/A^4.
$$

For a fixed initial edge, rectangles in this sum with column displacement at most $S$ admit at most $3K$ choices for the opposite column at its initial row clone. There are at most $\lceil D\rceil$ choices for the opposite row at the initial column clone. If both displacements exceed $S$, each is at most $Cnd/S$ by the area inequality. The square bound gives at most $Cn/S$ opposite edges. The initial and opposite clone edges determine the ordered rectangle. Consequently

$$
D^4\le C E(DK+n/S)\le Cn\big(\sqrt{nS/d}+n/S\big)
\le C n^{5/3} d^{-1/3}.
$$

Here $nd>1$ ensures that the ceiling changes $S$ by at most a factor of two. Including the small-$D$ case gives

$$ D\le C\big(n^{1/3}+n^{5/12}d^{-1/12}\big). \tag{1} $$

## A harmonic bound on far common-neighbor pairs

Use the sparse-side selection afresh at $S=\lfloor c_0D\rfloor\asymp D$, where $c_0>0$ is a sufficiently small absolute constant. In this count keep the original vertices and orient the light side as rows. As above the retained row-pair wedges with $|i-i'|>S$ number at least $cE^2/A$. For a fixed such pair the physical labels of its common columns have diameter at most $Cnd/|i-i'|$, by the rectangle bound. Its number of common neighbors is thus at most $1+Cnd/|i-i'|$.

For each fixed row $i$, divide the distances $>S$ into shells $[2^hS,2^{h+1}S]$. There are $O(\log(2n))$ nonempty shells since the source sensor means lie in a fixed bounded interval. Each meets $O(2^h)$ blocks on the two sides combined. At most $O(2^h K)$ row labels contribute, each reciprocal distance being at most $1/(2^hS)$. Summing over all retained ordered pairs yields

$$
c E^2/A\le A^2+C A nd(K/S)\log(2n).
$$

Divide by $A$, use $A\le Cn/D$, $S\asymp D$, and the displayed value of $K$. With $L=\log(2n)$ this gives

$$ D^2\le C n/D+C n^{3/2}d^{1/2} L/D^{3/2},
\qquad
D\le C\big(n^{1/3}+n^{3/7}d^{1/7} L^{2/7}\big). \tag{2} $$

## Summation and comparison

The minimum of the second terms in (1) and (2) is bounded by their weighted geometric mean with weights $12/19,7/19$. The powers of $d$ cancel, leaving $n^{8/19} L^{2/19}$. Thus

$$
\sum_q E_q\le C n^{8/19}L^{2/19}\sum_q A_q
\le C n^{27/19}L^{2/19}.
$$

Multiplying by $C\sigma r^2$ bounds the retained mass in one message by $C r^2 n^{8/19}L^{2/19}$, also covering the easy $d\le\sigma$ case. Summing over messages and integrating over independent protocol seeds covers at least $7/8$ of the source-seed law. This proves the claimed lower bound. With $\sigma=\varepsilon^{1/4}$ it gives the coefficient $1-2/19=17/19$.

For every fixed $m\ge3$ the worst moving $m$-point menu has the same lower bound by adjoining distinct points. For $P=\lceil\varepsilon^{-\kappa}\rceil$ this triple alone raises the inherited worst-set coefficient to at least $\max(17/19,7/8+\kappa/2)$, strictly above the inherited uniform-grid floor when $0<\kappa<3/76$. Coupling two height partitions at four queries raises the floor further to $61/68$. [Four-query proof](FOUR_MENUS.md)

## A limit on nonlinear shearing of the additive-target code

Consider the following enlargement of the construction in [the three-digit code](TRIPLE_CODE.md). Take three finite digit sets of sizes $k_i\ge2$, an arbitrary real function $V$ of the three digits, and centers

$$ U=u_A+\sum_i x_i(n_i),\qquad s=g(U),\qquad g=F^{-1}. $$

Keep all centers in the physical interval for $U$. A fixed compact enlargement, as can occur on boundary anchors, changes only the derivative constants below. Suppose each sensor $W_i=V-a_i g(U)$ has diameter at most $C_0 B$ on every fiber of its invisible digit $n_i$ with the visible digits fixed. At fixed $n_i$, suppose the $k_jk_k$ different visible tuples have sensor values separated by at least $c_0 B$. Circular separation implies this last condition for any real representatives. For the fiber diameter use real representatives with the stated diameter, as in the translated-center construction. The actions may approach each other with $r$.

Write $h_i=\max x_i-\min x_i$. The second derivative of the inverse is $g''(u)=-e^s/(1+e^s)^3\le-1/27$ on this interval. On an $(i,j)$ digit square extending between the extremes on both axes, the absolute mixed difference of $g(U)$ is at least $h_i h_j/27$ by integrating $-g''$ over the rectangle. The mixed difference of $W_i$ has magnitude at most $2C_0B$ by subtracting two $i$-fiber increments. The corresponding $j$-fiber estimate holds for $W_j$. Subtracting them cancels $V$ exactly, giving

$$ |a_i-a_j|h_i h_j\le 108 C_0B. $$

Choose $i$ so that $h_i=H=\max h_j$. On a $j$-fiber, the variation of $W_i=W_j+(a_j-a_i)g(U)$ is at most $C_0B+|a_i-a_j|h_j/2$, using $g'\le1/2$. For $H>0$, the last product is at most both $H$ and $108C_0B/H$. Consequently the variation along either visible axis is $O(B+\sqrt B)$; for $H=0$ it is $O(B)$. Changing the two visible digits successively at fixed $n_i$ bounds the entire sensor diameter there by $C\sqrt B$ for $0<B<1$. The separation requirement implies

$$ k_jk_k\le 1+C/\sqrt B,\qquad \min_\ell k_\ell\le C' B^{-1/4}. $$

In particular, if a translation code uses a common circle of period $T$ with guard separation $c_0B$ for all visible tuples, circle packing at each action gives $k_jk_k\le C T/B$. Thus the packing gain $(\prod k_i)B/T$ of this construction is $O(B^{-1/4})$. The published three-digit construction attains that power. Merely permitting nonlinear sensor shear $V$ or unequal digit ranges in this class cannot lower its $15/16$ coefficient. The argument leaves open codes with nonadditive target centers, incomplete digit products, or different decoding rules.

For any fixed $m\ge 2$ with these same fiber and separation conditions, the proof applies to every pair of axes of an $m$-fold product while the other digits are fixed. Choose $i$ with maximal $h_i$. Changing each of the $m-1$ visible digits in turn at fixed $n_i$ bounds the sensor diameter by $C(m-1)\sqrt B$. It follows that

$$
(\min_\ell k_\ell)^{m-1}\le\prod_{j\ne i}k_j\le 1+C(m-1)/\sqrt B,\qquad
\frac{(\prod_j k_j)B}{T}\le C_m B^{-1/[2(m-1)]}.
$$

In the translated-box model of the construction one can also express this as a message lower bound. Suppose each message has a single product of centers, periodically repeated in $v$ with period $T$, with covering boxes of side lengths $O(r),O(r),O(B)$ in $u,z,v$. Use periods $T$ bounded by a fixed constant, as in both published constructions. At most $O(1/T)$ repeats of each box meet the bounded physical $v$ interval if $B\le T$. The density of $(u,z,v)$ is bounded since $F'\ge2$. Thus one message covers mass at most $C r^2(\prod k_j)B/T$. Covering any fixed positive source mass takes at least $c_m r^{-2} B^{1/[2(m-1)]}$ messages. With the Gaussian guard this gives the genuinely increasing coefficient $1-1/[8(m-1)]$ **within this class**. The variable-prime construction has the matching coefficient. An unrestricted protocol need not have this product representation.

[Finite Lean ingredients](lean/SparseBlocks.lean) include heavy-block counting, the light-endpoint choice, the common-neighbor moment after removing short wedges, and the polynomial cancellation of $d$ in (1) and (2).

The [Gaussian rectangle theorem](lean/GaussianRectangle.lean) starts from four source witnesses with $0\le s\le1$, two actual clipped readers, sensor means within $\sigma/2$ of their bin midpoints, and conditional risks at $t,t+\tau$ bounded by $(L\sigma^2)^2$. It assumes $\tau\ge\sigma>0$, $L>0$ and $d=|a_1-a_0|>\sigma$. Gaussian integration at those midpoints gives the additive labels. The signed shear identifies the nominal location within $\sigma/d$ of each witness, and the real exponential bounds the resulting target displacement. With $C_L=1+2e+2Le^{1/2}$ the orientation-free conclusion for the four physical midpoints is

$$ e^{-1}|p'-p|\,|q'-q|\le 4 C_L\sigma d. $$

For $\sigma$-spaced bins, dividing by $\sigma^2$ gives the product bound on integer labels used above.
