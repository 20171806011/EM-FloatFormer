# A constant-loss step on the physical incidence graph

This is the finite step for the three moving queries on the ray $r=\sigma^2$. Set $n=\lceil1/\sigma\rceil$. Fix a seed, message, action gap $d=|a_0-a_\sigma|>\sigma$, and a nonempty height band. Choose an integer $K\ge1$, independent of all those choices and of scale, large enough for the three geometric estimates below. In any nonempty subgraph $G$ of that band, let $I,J$ be the numbers of incident row and column labels, $A=I+J$, $E=|G|$, $\mu=E/A$ and $D=\lceil\mu\rceil$. The vertex coordinates are the original integer sensor-bin indices. A fixed translation on either axis puts all labels in the natural numbers used by Lean.

* $E\le Kn$.
* The product of the two integer side lengths of each four-edge rectangle is at most $m=\lfloor Knd\rfloor$.
* An axis-parallel square of integer side $w\ge1$ contains at most $Kw/d$ edges. Here a block of width $w$ contains $w$ consecutive integer coordinates.

These bounds apply to every subgraph because deletion removes incidences and rectangles. The graph is simple. The state space for iterating the step consists of all nonempty edge subsets of the band. At each state we discard isolated vertices from its two lists and keep the original coordinates of every incident vertex. Doing so gives the denominator $A$ above, preserves all distances, and permits new choices of the scale and center at the next step.

We will prove, with the integer constants $a=32768K^2$, $C=2304$, that either $D^3\le an$ or a nonempty subgraph $G'$ satisfies
$$
 D\le C D',\qquad E'D^3\le anE. \tag{1}
$$
Here $D'=\lceil E'/A'\rceil$, using just the vertices incident to the edges of $G'$.

## Integer scales and the long-wedge budget

If $\mu<32$, then $D^3\le32^3$. If $\mu\ge32$ and $\mu^3<512E$, then $D\le2\mu$ gives $D^3\le4096Kn$. Both cases satisfy the stopping alternative. Take $\mu\ge32$ and $\mu^3\ge512E$ henceforth. Define
$$
 k=\lfloor\mu/16\rfloor,\qquad
 S=\left\lfloor\frac{1024mE}{\mu^3}\right\rfloor,\qquad w=S+1.
$$
The search radius is $S$ and the width of each central block is $w$. The integer formulas are $k=E\mathbin{\mathrm{div}}(16A)$ and $S=(1024mA^3)\mathbin{\mathrm{div}}E^2$. We have $\mu/32\le k\le\mu/16$ and $k\ge2$.

Call an ordered two-edge path with a common row a long wedge when its two column labels differ by at least $w$. For any such column pair, two common row labels differ by at most $\lfloor m/w\rfloor$. Taking one common label as the origin of the interval gives at most $2\lfloor m/w\rfloor+1$ distinct common row labels. The bound also holds if the common-label set is empty. There are at most $J^2$ ordered column pairs. Exchanging rows and columns gives the other orientation with $I^2$ pairs.

Call an edge good if it sees at least $k$ occupied entries on its row within distance $S$ of its column, and at least $k$ on its column within distance $S$ of its row. The edge itself is included in both counts. At a vertex of degree below $2k$, charge at most $2k^2$ to pay $k$ for each incident failure on that side. At a vertex of degree at least $2k$, an incident edge failing the near test starts at least $k$ long wedges on that side, which pays for it. Summing over both sides, with $E_g$ the good-edge count, gives
$$
 k(E-E_g)\le L:=2Ak^2+
 (I^2+J^2)(2\lfloor m/w\rfloor+1).
$$
Each contribution has a uniform bound. From $k\le\mu/16$ one has $2Ak^2\le kE/8$. The hypothesis $\mu^3\ge512E$ gives $A^2=\mu E\,(E/\mu^3)\le kE/16$. Finally $w>1024mE/\mu^3$ gives $2A^2m/w\le\mu E/512\le kE/16$, also valid when $m=0$. Since $I^2+J^2\le A^2$, these estimates give $L\le kE/4$. In particular $2L\le kE$, the exact integer budget required by the tile theorem, and $E_g\ge E/2$.

## Selecting the child

Partition each axis into the blocks with coordinate quotient $\lfloor i/w\rfloor$. For each tile $b$ formed by two blocks, take its good edges as a candidate child. Write $E_b$ for this count, $A_b$ for the number of its incident vertices on the two sides together, and $E_b^+$ for the number of **parent** edges in the tile enlarged by one whole block on every side. Missing blocks at the boundary contribute zero.

Each active row of a candidate child has a good edge in the tile. The at least $k$ nearby parent incidences on that row lie in the enlarged tile: coordinates at integer distance at most $S=w-1$ have block quotients differing by at most one. Distinct rows charge disjoint incidences. Columns give the same bound separately. Thus $kA_b\le 2E_b^+$. Each parent edge appears in at most nine enlarged tiles, while good edges partition among the central tiles. Therefore
$$
 k\sum_b A_b\le18E\le36\sum_b E_b.
$$
Some nonempty candidate has $kA_b\le36E_b$, by finite weighted averaging. Select its good-edge subgraph as $G'$. In particular $\mu'=E'/A'\ge k/36$, and $D\le2\mu\le64k\le2304D'$.

For $w\ge2$, putting $x=1024mE/\mu^3$ gives $x\ge1$ and $w\le2x$. The physical square estimate yields
$$
 E'\le Kw/d\le 2048K m E/(d\mu^3)
       \le 2048K^2 n E/\mu^3.
$$
Together with $D^3\le8\mu^3$ this gives $E'D^3\le16384K^2 nE$. When $w=1$, simplicity bounds the occupied tile by one edge. Since $E\le I J\le A^2$, $\mu^2\le E$. Also $\mu\le E\le Kn$, so $E'D^3\le 8KnE$. Both estimates imply (1) with the displayed $a$. This treats $S=0$ without absorbing an integer rounding term into $1/d$.

## Finite iteration and formal interfaces

With the above state space, (1) gives exactly the hypothesis named `advance` in `M3Iteration.tile_moment` with $M=an$. Every state has $E\ge1$. A selected subgraph remains in the same band with the same $n,d,K$, and its vertex count in (1) equals the length sum of its new active label lists. At depth $t$ the theorem gives
$$
 D^{3t}\le E(an)^t C^{3t^2}\le K a^t C^{3t^2} n^{t+1}.
$$
The moment holds for each finite $t$ even if some states already meet the stopping condition. The single-message mass reduction and the conversion from these moments to the lower memory coefficient are given separately.

`M3Dec08Wedges.curvature_selection` establishes the two-sided loss bound on the actual Boolean graph, with distinct original labels. `M3WindowTiles.from_graph` takes the rectangle bound, $2L\le kE$, and a uniform per-central-square cap as inputs. It returns an actual tile with positive good-edge count, $kA_b\le36E_b$, and the edge cap. `M3Thresholds.step_arithmetic` proves the complementary stopping case, the integer choices of $k,S$, the budget, and both numerical conclusions of (1). It uses an integer $B$ bounding $E$ and satisfying $E' m\le B w$ for an extracted child. One may take $B=K^2n$, since $E'\le Kw/d$ and $m\le Knd$. Its small-tile input is $S=0\Rightarrow E'\le1$. The physical estimate supplies the integer cap $\lfloor Kw/d\rfloor$; for $w=1$ one may instead supply $1$. `M3Iteration.density_moment` performs the integer induction after (1). The re-indexing and the full extraction are now composed in [GraphMoment.lean](lean/GraphMoment.lean). Its theorem `graph_density_moment` takes the input matrix and its three geometric bounds, with no independent assumption that a child can be selected. The continuum model supplies those bounds as described in [PHYSICAL.md](PHYSICAL.md).
