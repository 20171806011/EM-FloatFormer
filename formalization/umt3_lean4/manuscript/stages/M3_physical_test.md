### I11. Sharp identifiability of the constrained one-port model

In the H6 experiment the overall sign of the projectors still matters, but the hardware can now order lines **between disconnected parts**. A CAF tree can sometimes suffice. The unpowered unrestricted design test of I10 is no longer a necessary condition.

**Theorem I11.** Use exact selected blocks as in H6, with all of I9's assembly and symmetry checks. There is an explicit necessary and sufficient test with three outcomes as in I9. Form the following set of allowed values of $s=t^2$ (local notation unrelated to M1). It is an interval in $[0,\infty)$, allowing empty, singleton and unbounded intervals. The test counts solutions at a fixed $t$, distinguishing one, two, more than two and infinitely many. It needs $O(F+B)$ arithmetic and storage in the exact model of I9. Only real rational and Gaussian-rational decisions and scalar radicals are needed for Gaussian-rational data.

#### The decision rule

On each connected part of the **nonzero** graph take the real linear space of pairs $((T_f),t)$ given by (35), trace zero and (50). Project onto $t$. If the projection is zero allow only $t=0$ in that part; otherwise there is a particular direction with $t=1$ and all linear solutions at $t$ are that direction times $t$ plus the zero-$t$ space. It remains to impose
$$
q(T_o)=1
\tag{51}
$$
at a single root $o$ per part; (46) supplies all other normalizations. The following two elementary reductions give both the feasible interval and the solutions at a chosen $t$.

**Part with an odd cycle.** Here $q$ at the root is real. In real coordinates $y$ on the zero-$t$ space, write
$$
q(T_o)= y^\top H y+2 t \ell^\top y+c t^2
$$
with real symmetric $H$. If $t$ is restricted to zero, use $\ell=0,c=0$. Diagonalize $H$ by a real invertible change of variables: choose any nonzero diagonal as pivot and complete its square, or if all diagonals vanish but an off-diagonal is nonzero use the sum of those coordinate vectors for a nonzero pivot. Shift the nonzero-pivot variables by multiples of $t$ to complete the squares with their linear terms. An invertible change on the nullspace leaves at most one surviving linear coordinate there. The equation becomes
$$
\sum_{j=1}^r h_j u_j^2+2 t a\,u_{r+1}=1-c' s,
\qquad h_j\ne0.
\tag{52}
$$
The linear term is absent if there is no such coordinate or $a=0$. The total number of $u$ coordinates is the dimension of the zero-$t$ space, including any unused coordinates.

* For $ta\ne0$ every right-hand side is possible. Choose all other coordinates freely and solve for $u_{r+1}$. There is one solution if this is the only coordinate and infinitely many otherwise.
* If $ta=0$, the range of the square sum is $\{0\}$ at rank zero, a closed half-line for one sign of coefficients, and all real numbers with both signs. Intersect $1-c's$ with that range. These assertions follow by taking a single nonzero coordinate of the appropriate sign. Every unused coordinate is free. With no free coordinates, rank zero gives one solution when feasible. A definite form at right-hand side zero gives one; at a nonzero feasible value it gives two in rank one and infinitely many in higher rank (divide the value between two squares). An indefinite form gives infinitely many, since increasing a positive and a negative contribution by opposite amounts keeps the sum fixed.

This is an interval test: if $a\ne0$ every positive $s$ is allowed and zero is tested separately, unless $t$ was forced to zero. Otherwise there is just a linear equality or inequality in $s$ or no restriction. All coordinates are recovered by undoing the changes. These instructions include the cases $r=0$ and zero linear space.

**Bipartite part.** Write $T_f$ on even vertices and $T_f^*$ on odd vertices. Conditions (35) are complex-linear in these variables by orienting even-to-odd. The first diagonal entries are $it$ on even and $-it$ on odd vertices. Temporarily solve with a complex scalar $t$ and then restrict it to be real; at any permitted real $t$ these substitutions are reversible. At the even root the projected pair of off-diagonal entries has the form
$$
(b,c)=(\beta t,\gamma t)+U,\qquad U\subset\mathbb C^2\text{ a complex linear subspace},
\qquad bc=1+s .
\tag{53}
$$
Here the sum with $U$ denotes an affine space. If $t$ is forced to zero take $\beta=\gamma=0$. Retain also the dimension of the kernel of this projection on the zero-$t$ space: any positive such dimension gives infinitely many lifts for every feasible pair. With zero kernel each pair lifts uniquely by the linear equations.

* Dimension two for $U$ allows every permitted $s$ and infinitely many pairs, by arbitrary nonzero $b$.
* Dimension zero requires $(\beta\gamma-1)s=1$. This is possible only at one strictly positive $s$ with $\beta\gamma-1$ real positive.
* In dimension one take a generator $(v,w)$ of $U$ and write $(b,c)=(\beta t+v z,\gamma t+w z)$. Solve
$$
v w z^2+(\beta w+\gamma v)t z+(\beta\gamma-1)s-1=0
\tag{54}
$$
over the complex numbers. If $vw\ne0$, every permitted $s$ works; there is one pair at a zero discriminant and two otherwise. This follows by completing the square. If $vw=0$, one of the two factors in (53) is constant in $z$ and proportional to $t$. It must be nonzero, which either excludes the whole part or requires $s>0$. When nonzero it determines the other factor uniquely.

These are again interval or singleton tests. A discriminant is an affine function of $s$, even though its coefficients can be complex. Free lifts, if any, are obtained by the homogeneous solution basis. The bipartite reduction also covers isolated vertices.

**Global count.** Intersect all intervals, since a single $t$ must serve the entire receiver. Negating each tuple within a part gives a bijection between its fibers at $t$ and $-t$. An empty intersection means mismatch. More than one allowed $s$ gives inequivalent projectors by (50). At a singleton $s_0>0$ take $t=\sqrt{s_0}$; identifiability holds exactly when **every part has one solution** there. A global exchange would take that choice to negative $t$, not to another solution at the same $t$. At the singleton zero, identification holds exactly for **one connected part with exactly two solutions**. Indeed each part then admits at least the two signs and the sign action is free. All failures with nonempty intersection give two witnesses by the displayed parameterizations, using two different magnitudes, two choices in a multiply-valued fiber, or one partial sign exchange. In the zero singleton case with more than two choices in a single part, choose two from distinct sign pairs (a free real coordinate or a varying division of squares provides more than two). H6 realizes every such choice. This proves the iff independently of the computational bound.

#### Linear work implementation

A dense kernel computation is optional, not necessary. Propagate six real coordinates along each individual-invertible-edge tree of I9. A piece with no external contacts is already a whole connected part. All internal equations and the common diagonal requirement are linear on these six coordinates and one scalar, so all the above reductions have bounded dimension per such part. In the bipartite case the tree expressions are complex-linear in the three root entries after the parity substitution. More precisely at an odd child of an even parent the parent-to-child map for the new variable is similarity by the inverse adjoint of the edge; at an even child of an odd parent it is similarity by the edge. Thus the three-complex-coordinate calculation with a parameter has the same work bound.

For any connected part with external rank-one contacts between pieces first run the anchored affine and sign tests of I9 on that part, ignoring (50). On success fix the propagated piece signs up to the one remaining sign of the whole connected part. For that orientation add (50) to the signed affine equations of each piece. Every such system still has at most seven real unknowns. Its projection onto $t$ is empty, a single **signed** scalar, or the entire real line. Moreover at any fixed $t$ an anchored piece has at most one solution. An anchored line would have to be an eigenline with its chosen sign. If it lies on an axis then the first or second diagonal entry equals $\pm1$, impossible. Otherwise its slope $z$ fixes $b_f=(\pm1-it)/z$ and $c_f'=z(\pm1+it)$ at that vertex; the inverse tree fixes the piece. Hence intersect these affine projections at one orientation and include the overall negative orientation by reflection. This yields either the empty set, a singleton magnitude, or the full nonnegative half-line for $s$. At each $t$ there is one or two feasible orientations, never synonyms since they give different signs on the anchor. For example if the oriented projection is the whole line, there are two at each fixed $t$ and they differ by the global sign **only when $t=0$**. This count agrees with the global fiber rule and avoids a dense solve entirely.

All intersections need only a maximum lower and minimum upper endpoint with open/closed flags, or consistency of signed affine projections. For rational data the scalar coefficients, pivots and interval endpoints are rational. A nontrivial interval supplies two rational interior samples by division or integer offsets. At rational $s$ all count tests are rational, and recovery uses arithmetic and square roots, including complex ones as in I9. Only two global solutions need be constructed, so the work bound follows from the same traversal and incremental elimination as I9. $\square$

**Equivalent affine propagation used by the reference program.** If a whole connected part has even one rank-one block, pick its first endpoint, require eigenvalue $+1$ there and start with the unique matrix just given as an affine function of signed $t$. Propagate to unassigned neighbors. Across an invertible edge use the tree formula. Across a rank-one block require preservation of the indicated column line at the assigned endpoint. The determinant condition is a complex affine equation in real $t$, allowing either no value, one signed value, or all values. On the remaining set the eigenvalue is constant by (46) and continuity, since the assigned matrices square to identity throughout the real line. Propagate that sign and the corresponding column of the adjoint to recover the unique affine matrix at the new endpoint. A line on an axis is impossible. Finally check **every** original block and every first diagonal for the propagated affine expressions, retaining the intersection of the signed affine constraints before reflection. All generated matrices are involutions for all real $t$ by construction; no untested normalization is hidden. Conversely any solution with the first chosen sign must follow every propagation, by the uniqueness of the affine matrix at a given sign and parameter. This justifies the alternative in `oneport.py`. The mathematical counting rule describes entire fibers. The program reports a three-way decision, the feasible parameter range and up to two witnesses, identifying the global sign at zero; it does not expose a general fiber-counting interface. For parts with only invertible edges the root determines all variables, so the extra projection kernel at fixed $t$ in (53) is zero.

#### A decisive difference from arbitrary two-view steering

On three nodes take just two off-diagonal CAF blocks
$$
L_{01}=\begin{pmatrix}1&0\\-2i&1\end{pmatrix},
\qquad
L_{02}=\begin{pmatrix}1&i\\0&1\end{pmatrix}.
\tag{55}
$$
Write $T_0$ with entries $(it,b;c,-it)$ in row order. At a child $j$, $T_j^*=L_{0j}^{-1}T_0 L_{0j}$ must have first diagonal entry $-it$. The two first diagonals are $it-2ib$ and $it-ic$. Hence $b=t,c=2t$, and (51) becomes $t^2=1$. Both signs propagate and (50) holds. The lines are thus unique up to one exchange despite a CAF tree, impossible in the larger model by I10. Two disjoint copies of (55) remain globally ordered by their common nonzero $t$. Replacing the common hardware by separately adjustable column directions would invalidate this comparison.

In contrast, two individually determined isolated vertices with $t=0$ on both permit independent exchanges. One can realize them by a self fourth block on each with both source coefficients nonzero, using the lines $(1,1)^\top,(1,-1)^\top$. The ambiguity is not determined by cochannel intersection size or by a count of the sensors alone.
