### I14. Stable mismatch versus zero-distance mismatch

An incompatible list in I9 can have **distance zero** from the two-emitter model. Then no positive measurement radius certifies mismatch, even with perfect arithmetic. We give a criterion separating these boundary cases, prove that a family of strictly positive quadratic certificates is complete for *some* positive rejection radius, and in I15 compute the exact rate of divergence of the required demixing gain.

#### Input and signed constraints

Use I9's unpowered, unrestricted, finite, selected lists in I1 or I8. Write $X$ for the **moment blocks**, not their repeated slices. Work in the Euclidean space of symmetry-consistent lists with one presentation per symmetry orbit and the stacked Frobenius norm. Only allowed cycles are included. Conflicts with required real-linear symmetries or required zeros lie at positive distance from that closed linear subspace (project onto a basis for its orthogonal complement to measure this distance). Let $\mathcal M$ be the set of exactly compatible lists. There are no upper bounds on unmeasured powers, filters or scalar moment coefficients.

View a block of order $p=2,4$ as a tensor with $p/2$ positive and $p/2$ negative positions. The sensor dimension of each position is two. For a subset $S$ of vertices call the positions whose vertex is in $S$ **active**. On an active position $j$ at $f$ let $D_j(T)$ act on that leg by $T_f$ if positive, $\bar T_f$ if negative, with identity on all other legs. Use a traceless complex $T_f$ at each vertex of $S$. Define the **real linear** map $A_S(X)$ by stacking
$$
(D_j(T)-D_k(T))X_i,\qquad j<k\text{ active in block }i.
\tag{68}
$$
Keep every sensor index of the other legs. In particular when removing a vertex, **do not discard a whole fourth block** and do not omit comparisons between two positive or two negative positions. Both are important when the signs of the remaining positions need not be balanced. Write $K_S=\ker A_S(X)$.

Join the vertices of any two active positions of a nonzero block, allowing loops. Each comparison gets a bit $e=0$ at equal signs and $e=1$ otherwise. On $K_S$ the vertex quadratics of (46) are equal across bit zero and conjugate across bit one: square the equality of the two leg actions using commutation on distinct positions, and use $X_i\ne0$. This applies even if the vertices coincide. Call a component **balanced in bits** if one can give vertices bits so that their XOR across every comparison equals its edge bit. This is not the notion of balanced cumulant order.

A normalized tuple means $T\in K_S$ with $q(T_f)=1$ on $S$. On a connected component the I9 test applies: in the balanced case a complex root multiplier $z$ at color zero and $\bar z$ at color one preserves (68), since both leg multipliers agree. Thus a nonzero quadratic value normalizes. Otherwise along a cycle of bit sum one the root value equals its own conjugate. Such a cycle exists by propagating bits along a spanning tree and inspecting a failed edge. In this case one tests positivity of the real form. In particular on a component with **no** normalized tuple,
$$
q(T_f)=-b(T)\quad\text{for every }f,\qquad b\ge0\ \text{a real quadratic form on that kernel}.
\tag{69}
$$
In the balanced case it is identically zero. In the other case it is nonnegative by the absence of a positive direction for $q$. The zero set of $b$ is a linear space: if $b(v)=0$ then the linear term of $b(v+t w)$ is zero for all $w$ by nonnegativity for both signs of $t$. Thus $v$ lies in the kernel of the symmetric matrix of $b$. These are exactly the tuples of square-zero matrices, here called nilpotent tuples.

For all vertices active, a normalized tuple is equivalent to compatibility. Necessity follows from (26)–(27) because on each summand all the leg actions have the same real eigenvalue. The opposite-sign comparisons already suffice by I9. Equivalently, in eigenbases of a normalized tuple with columns ordered by $+1,-1$, using conjugate bases on negative legs, the only nonzero coordinates of a block have a common label on all active positions. This last observation holds for **any** $S$, allowing arbitrary other coordinates.

#### The closure test

**Theorem I14.** The following are equivalent.

1. $X\in\overline{\mathcal M}$.
2. For every nonempty vertex subset $S$, $K_S$ contains a nonzero tuple with all $q(T_f)$ real and nonnegative (zero matrices are allowed at some vertices).
3. The following removal algorithm succeeds. Starting on the entire set, treat each connected component separately. Finish a component having a normalized tuple by keeping that tuple on it. Otherwise take **all vertices on which some nilpotent tuple is nonzero** as a layer, and remove them. Fail if that layer is empty. Recompute components among the remaining positions by (68) and continue to exhaustion.

The algorithm needs at most $F$ removals or terminal components along any branch. No enumeration of subsets is needed. The test in 2 can also be restricted to connected subsets.

**Necessity.** Take a convergent sequence of exactly compatible lists and their normalized tuples. On a fixed nonempty $S$, divide each restricted tuple by its own stacked Frobenius norm (at least one, by the eigenvalues) and take a convergent subsequence on the real unit sphere. The limit satisfies (68) by continuity, is nonzero and has nonnegative real quadratics by homogeneity. This works for every subset. Conversely, tests on connected subsets imply the tests on arbitrary subsets by extending a tuple from one component by zero. This extension is valid because a block involving two different active components would have to be zero. When the recursive algorithm cannot normalize a component, condition 2 applied there and (69) imply a nonzero nilpotent direction. The set removed is nonempty. Choose a **single** nilpotent tuple $N$ nonzero on every vertex of the layer: its space is linear by (69); successively add multiples of directions nonzero on a new vertex, avoiding the finitely many scalar choices that zero out an already covered vertex. Record this tuple, extended by zeros on the remaining vertices of the component.

**Sufficiency: a path back to the physical model.** Use any sequence of removal layers with such recorded tuples (even if not maximal), ending with normalized tuples on the remaining components. At the moment of removal each tuple must solve (68) on the current component with zero on vertices to be retained for later. For a removed vertex choose a basis $v_f,w_f$ with $N_fw_f=v_f$ and $N_fv_f=0$: choose $w_f$ not in the kernel. At a terminal vertex use the two normalized eigenlines, in common order. Assign a positive exponent $a_f$ to each removed vertex, equal within a layer, larger on earlier layers of a branch, with successive differences at least one. Take all $a_f\ge1/2$ and require $a_f\ge1$ if the layer has a terminal descendant. For instance one can start with the integer $F$ at the first layer and subtract one per descent. Put
$$
v_f^\pm(h)=v_f\pm h^{a_f} w_f,\qquad 0<h<1 ,
\tag{70}
$$
and keep the two terminal columns unchanged. These pairs always give invertible steering. Use conjugate vectors for negative positions throughout.

Fix a nonzero block. The still active positions of this block always belong to a single component while any remain. If some positions are removed before others, the tensor is killed by the corresponding $N_f$ on each earlier position: compare that position with one still retained, whose matrix is zero in that layer. Thus the block already factors by $v_f$ on every such earlier leg, since the kernel is exactly that line. This can be seen by expanding in the $v_f,w_f$ bases. There are only two cases.

* **A terminal position remains.** In the terminal eigenbases all terminal labels are equal, with either label allowed on a singleton. The block is a sum of two products with those common labels on the terminal positions and the fixed $v_f$ on the earlier legs. Replace each earlier $v_f$ by (70) with the corresponding label. Every resulting error term has a factor $h^{a_f}$ with $a_f\ge1$, so the error is $O_X(h)$.
* **All positions are removed.** Let $J$ be the last positions removed in this block, $a$ their common exponent. On those legs the actions of the elementary matrix sending $w$ to $v$ and $v$ to zero must all be equal. In the product basis this forces every coordinate with at least two $w$'s to vanish: lower one of them to $v$ and compare with lowering one that must still show $w$ in that output. The single-$w$ coefficients must agree by comparing their contributions to the all-$v$ output. This description also holds for one position. Write $V$ for the all-$v$ product on the full block and $W_j$ for the same product with $w$ at position $j$. Thus the block is $c V+d\sum_{j\in J}W_j$. For $V^\pm$ the two products of (70), use the exact-model approximation
$$
X_i(h)=c\,\frac{V^++V^-}{2}
           +d\,\frac{V^+-V^-}{2h^a}.
\tag{71}
$$
The first expansion retains only even numbers of $w$'s; any nonconstant term costs at least $h^{2a}$. In the second the single-$w$ terms on $J$ are exact, other singletons cost at least $h$ by exponent separation, and terms with three or more $w$'s cost at least $h^{2a}$. Since $2a\ge1$, all errors are $O_X(h)$.

Leave zero blocks zero. The construction respects all required permutations and adjoints: it uses the same real $h$ and bases on repeated vertices with conjugation on negative legs; the unique basis coefficients permute or conjugate accordingly. Alternatively average the approximations over these finitely many symmetries; their real-linear fixed space contains $X$ and averaging preserves each diagonal representation. The per-block coefficients can be arbitrarily large, which is why unobserved powers matter. I1's realizability proof, or I8 at the allowed nodes, gives actual independent source laws **for each** $h$. This proves closure. $\square$

#### An exhaustive family of positive-margin obstructions

Use real coordinates, metric $G_S$ and root form $Q_o$ as in (49), restricted to $S$. Then $X\notin\overline{\mathcal M}$ if and only if for **some** $S\ne\varnothing$, $o\in S$, $w\ge0$ and $\delta>0$,
$$
A_S(X)^\top A_S(X)-16\delta^2G_S-w Q_o\succ0 .
\tag{72}
$$
The displayed test excludes the entire closed raw-block ball of radius $\delta$. It need not decide feasibility at a **given** radius.

Indeed for a block error $E_i$ with $m$ active positions put $u_j=D_j(T)E_i$. Expanding the squares gives
$$
\sum_{j<k}\|u_j-u_k\|^2=m\sum_j\|u_j\|^2-\Big\|\sum_j u_j\Big\|^2
\le16\|E_i\|^2\max_{f\in S}\|T_f\|_F^2 .
\tag{73}
$$
This includes repeated vertices. Apply (73) to the restricted normalized tuple of any exact model in the ball. It contradicts (72) since $q(T_o)=1$, proving exclusion. Conversely if closure fails, use the failing component as $S$. Its kernel is zero or the real quadratic $-q(T_o)$ is positive definite there by (69) and the absence of nilpotents. In the first case take $w=0$. In the second, the same kernel/complement argument as for (49) gives strict positivity with small $w>0$ at $\delta=0$. Then take sufficiently small positive $\delta$. For example one can try $w=2^{-j}$ until the zero-radius matrix passes, then try $\delta=2^{-j}$ until the strict test passes. Rational data allow exact inertia as in I6e. The existence and success of these searches are asserted **after** the algebraic failure, not as an unbounded search for a negative on a compatible input.
