### Iterating the tile estimate

Let $n=\lceil1/\sigma\rceil$. Fix any nonempty initial height graph and let the available states be all its nonempty subgraphs with their *original physical labels*. They inherit the rectangle, grid, and window bounds. For each state $x$ write $E_x$ for its number of edges and $D_x=\lceil E_x/A_x\rceil$, where $A_x$ is its number of incident vertices on both sides combined. Ceilings affect only uniform constants: when $D_x\ge2$, its unrounded density is at least $D_x/2$. The preceding extraction, after taking larger integer constants $a,C\ge1$, gives either $D_x^3\le M=an$ or a nonempty child $y$ with
$$
D_x\le C D_y,\qquad E_y D_x^3\le M E_x.
$$
The child may be any of the extracted possibilities. In the first alternative the procedure may stop. The argument uses no hypothesis that a particular trajectory is infinite.

For all positive integer depths $k$, simultaneously over all states,
$$ D_x^{3k}\le E_x M^k C^{3k^2}. $$
Indeed at depth zero $1\le E_x$. The stopping case follows by raising $D_x^3\le M$ to the required power. Otherwise multiply the depth-$k$ bound at $y$ by $C^{3k}D_x^3$ and use the two inequalities at the edge $x\to y$. The additional factor is bounded by $C^{3(k+1)^2-3k^2}$. Consequently $E_x\le bn$ at the original graph yields
$$D_x^{3k}\le b a^k C^{3k^2} n^{k+1}.$$
Taking $k=\lceil\sqrt{\log(2n)}\rceil$ in this explicit inequality gives $D_x\le n^{1/3}\exp(O(\sqrt{\log(2n)}))$. The constants are uniform in the subgraph, actions, message and seeds. Alternatively one may fix $k$, divide by $3k\log n$, first take the upper limit, then take the infimum over $k$.

Let $D_*$ be an integer envelope for the densities (bounding them uniformly; since each is an integer bounded by $bn$, one can take the maximum among attained densities and $1$). In every seed/message the summed number of edges is bounded by $C nD_*$, and by the good-packet estimate the retained mass is at most $C r^2D_*$. The small-action case also satisfies this bound. The joint good mass therefore gives $n^4\le L_0 N D_*$ with a scale-independent integer $L_0$ (using $r^2=\sigma^4$ and $n\asymp 1/\sigma$). Raising to $3k$ and using the density bound yields
$$ n^{11k-1}\le L_0^{3k} b a^k C^{3k^2} N^{3k}. $$
The integral moment and all cancellations, from the stated finite extraction onward, are formalized in Iteration.lean. Since $\log(1/\varepsilon)=4\log n+O(1)$, each fixed $k\ge1$ gives lower limiting coefficient $(11k-1)/(12k)$. Their supremum is $11/12$.

In the compiled [GraphMoment.lean](lean/GraphMoment.lean) the state `Band B m` is an actual finite Boolean graph with duplicate-free coordinate lists, positive edge count, $E\le B$, rectangle product at most $m$, and $m$ times the edge count in every integer block of width $w$ at most $Bw$. Take $m=\lfloor Knd\rfloor\ge1$, $B=K^2 n$ with $n=\lceil1/\sigma\rceil$ and $K$ an integer enveloping the physical constants. The statement `graph_density_moment` proves the bound for all $k$ from this graph data, including the construction of its recursively admissible children.

The checked theorem `band_memory_moment` also performs the sum over the actual finite list. To instantiate its inputs, a seed exists at which at least half the source probability is jointly good, since the joint retained mass is at least $7/8$. One of the $N$ messages then carries at least $1/(2N)$ good mass. In the small-action-gap case [PHYSICAL.md](PHYSICAL.md) directly gives $N\ge c r^{-2}$. Otherwise $C\sigma r^2\sum_q E_q\ge1/(2N)$ and $\sum_q A_q\le P n$. Using $n=\lceil1/\sigma\rceil$ and enlarging an integer constant gives $n^5\le L N\sum_q E_q$, as required by the theorem.
