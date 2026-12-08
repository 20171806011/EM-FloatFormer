# A cubic potential for partitioning a physical bin graph

Write $n=1/\sigma$. The input is a finite nonempty simple bipartite graph with integer labels on each vertex class. Fix $K\ge1$, independent of the scale. Assume that $E\le Kn$, that every square of integer side $b\ge1$ in the label plane contains at most $Kb/d$ edges, and that every rectangle of edges has side product at most $Knd$, where $0<d\le1$. The square contains $b$ labels on each side. Every subgraph inherits the three upper bounds. If $A$ is its total count of incident vertices on both sides, then
$$
            (E/A)^3\le C_K n\log(2n). \tag{1}
$$

Start each step by choosing a nonempty subgraph of maximum density among subgraphs of the current graph. Denote its edge and active vertex counts by $E,A$ for this step and write $D=E/A$. This preliminary choice never decreases density or increases the edge count. Every active vertex has degree at least $D$: deleting a vertex of degree strictly below $E/A$ leaves positive edge count and increases the ratio, even if extra isolated vertices then disappear.

Partition each integer axis into blocks of $b$ consecutive labels; its origin may be chosen freely modulo $b$. For an ordered endpoint pair on one axis with distinct labels separated by $w$, write $c$ for its common-neighbor count. The rectangle constraint gives $(c-1)w\le Knd$ when $c\ge1$, since the extreme labels among the common neighbors differ by at least $c-1$. A uniform block offset separates the endpoints with probability $\min(1,w/b)$; exactly $\min(b,w)$ of the $b$ offsets put a boundary between the two labels. Thus in the sum over all offsets the cost in ordered wedges at this pair is
$$
                  c\min(b,w)\le b+Knd. \tag{2}
$$
Repeated endpoints cost zero, regardless of degree. There are at most $A^2$ ordered pairs per axis. Summing (2) over them and averaging gives an offset with at most $A^2(1+Knd/b)$ cut ordered wedges for that orientation. Make this deterministic choice on both axes.

At every vertex choose one representative neighbor. Under a uniform choice its expected number of neighbors in a different block from the representative is the number of cut ordered wedges based there divided by its degree. A deterministic neighbor attains at most that average. Retain only edges passing both endpoint tests. The number thrown away is at most
$$
                2 A^2(1+Knd/b)/D. \tag{3}
$$
For each surviving vertex all its remaining neighbors are in one block of the opposite axis. Together with its fixed block on its own axis, this gives it a unique tile. The sum of all tile vertex counts is therefore at most $A$. Whenever the retained edge count is positive, one nonempty tile subgraph satisfies
$$
 D'\ge D-\tfrac{2A}{D}(1+Knd/b)
      =D-\tfrac{2E}{D^2}(1+Knd/b). \tag{4}
$$

Set $b=\max(1,\lfloor Ed/(2K)\rfloor)$, which satisfies $b\ge Ed/(4K)$. In (4) the density loss is at most $H/D^2$, where $H=2(K+4K^2)n$. If $D^3\le 2H$, stop. Otherwise (3) is strictly less than $E/2$, so the nonempty tile exists. Its edge count is at most $E/2$ when $b>1$ by $Kb/d\le E/2$. When $b=1$ a tile contains at most one edge by simplicity, which also gives a halving (the continuing case has $D>1$, hence $E>2$). Its density satisfies
$$
                        (D')^3\ge D^3-3H. \tag{5}
$$
Indeed this is immediate if $D'\ge D$, and otherwise factor the difference into $(D-D')(D^2+DD'+(D')^2)\le3H$. At the next step pass again to a maximum-density subgraph.

A sequence of nonempty graphs whose integer edge counts at least halve has at most $1+\lceil\log_2(Kn+1)\rceil$ members. At the stopped graph the maximum density has cube at most $2H$. Telescoping (5) proves (1). In particular the constants are uniform in the action gap.

For the moving triple this argument is applied separately in each auxiliary height band in the large-action-gap branch $d>\sigma$. The Gaussian reduction supplies the three graph inputs, a mass cap $C\sigma r^2$ per edge, and the common active-vertex budget $\sum_q A_q\le C n$ per seed and message. Summing (1) bounds the retained mass per message by $Cr^2(n\log(2n))^{1/3}$. For $d\le\sigma$ the single-row reduction gives $O(r^2)$. The positive joint retained probability yields
$$
 N_*\ge c r^{-2}\sigma^{1/3}[\log(2/\sigma)]^{-1/3}.
$$
The power of $\log$ here is an explicit slack term, without a matching second-order optimality claim.
