### I16. A near-linear exact implementation of the closure and gain tests

A naive implementation of I14–I15 could recompute a large real kernel after every removal. Long paths in I15 make this undesirable. The following procedure computes the same answer with bounded-size linear algebra. The complexity concerns **exact arithmetic operations**, not bit lengths, statistical estimation or a prescribed-radius nearest-model problem.

**Theorem I16.** From $F$ vertices and $B$ pair slices of (68), counting even input zero slices for reading and output, after assembly, one can decide closure in $O(F+B)$ arithmetic operations and storage. One can also find $\nu$ on the closure and a path as in (70)–(71) with that exponent in $O((F+B)\log(2F))$ arithmetic operations, still using linear storage. The path can be specified symbolically by its layers, vertex matrices and the rule for the supplied blocks. For Gaussian-rational data all decisions including the exponent use rational arithmetic. The optional positive-radius certificate (72) with an explicit weight is a separate, potentially dense postcheck.

#### Signed slices and bounded linear systems

Fix the sensor indices except at a compared pair. If its first sign is negative, conjugate the slice. Then (68) is just
$$
T_f L=L T_g^{\# e},\qquad
T^{\# 0}=T^\top,\qquad T^{\# 1}=T^* ,
\tag{78}
$$
using the comparison bit $e$. Reversing the edge applies the same transpose or adjoint to $L$. A rank-one link has $L=a b^{\# e}$ for two columns $a,b$, and its equation is preservation of these lines with equal eigenvalues if $e=0$, conjugate eigenvalues otherwise. This follows as in (48). In particular normalized signs must agree, and nilpotent endpoint matrices must annihilate the lines.

On any active subgraph the *normalized* test of I9 still works in linear arithmetic work. Use trees of **individually** invertible slices, now propagating by $T_f=L T_g^{\# e} L^{-1}$. The propagation is invertible and real-linear on six coordinates. Assign bits by tree XOR, using the actual bit of each slice. Internal comparisons give homogeneous linear equations in the six coordinates. For a piece without external contacts, a failed color check on any internal edge means the real quadratic test; otherwise use the complex scaling of I14. A real basis and pair sums still suffice to test identical vanishing of the complex form. With rank-one contacts, preserve each line and anchor one eigenvalue at $+1$ just as in I9. The bounded linear systems, sign consistency and final recovery are unchanged since $+1,-1$ are real. The construction applies in each connected component and can report which components fail, not just the result of the whole test. Isolated vertices without constraints are normalizable.

#### Removing many layers without repeated factorizations

Fix the invertible-slice pieces once. Any nilpotent tuple nonzero at one vertex of a piece is nonzero at **every** vertex of it by invertible propagation. Thus whole pieces are removed at a time. The remaining signed graph is always induced: every slice with two remaining endpoints is still used regardless of inactive positions elsewhere in its tensor. In particular the invertible pieces never split.

For each piece form the Gram sum of its internal linear equations on the six root variables, using real and imaginary parts. For each external rank-one incidence, add to the endpoint piece the Gram matrix of its own equations
$$
T_f a=0
$$
on that endpoint's propagated column line, using the corresponding $b$ at the other end. All these are $6$-by-$6$ matrices. A Gram sum and its generating rows have the same kernel by the sum of squares.

* With at least one active external incidence, a nontrivial kernel is necessary and sufficient for that piece to be in the maximal nilpotent support. Indeed a nonzero root gives nonzero propagated matrices. Annihilating a nonzero vector forces determinant zero, hence square zero by tracelessness, which propagates throughout the piece. Extending by zero on all other pieces now solves every external comparison. Conversely any nilpotent on the component must satisfy all these annihilation equations. Independently chosen local witnesses work **simultaneously**.
* With no external incidence the piece is a component. Test normalization once. Leave it in place if normalizable. Otherwise (69) applies: remove it exactly if the radical has a nonzero vector, obtainable by a bounded linear kernel calculation. With no such direction it is a failing component.

Run simultaneous rounds of these deletions, even on components that might already normalize while they have external contacts. Initially inspect every piece. For the next round subtract the departing incidence Grams from surviving neighbors, update counts, and inspect only changed pieces. Keep each round's selections fixed before performing its deletions. A queue and a mark per piece per update batch prevent duplicates. Each deletion charges only its incident edges and each inspection after initialization can be charged to an incidence just lost. Nonzero directions may be stored with the round numbers. Total cost is linear, including constructing and updating all fixed-size systems.

When no further deletion is possible run the signed normalized test on what remains. If some component fails, it has no nonzero nilpotent by the two rules, so is an obstruction $S$ in I14. If all pass, the deletion records and these terminal solutions give exactly the sufficiency construction of I14. Deleting in a normalizable component never creates a new obstruction: its normalized tuple restricts to every remaining subset. Thus this is a complete test, not just pruning sufficient cases.

#### Extracting the sharp exponent

On closure, let $l$ be the first number of full rounds after which all remaining components are normalizable. Existence follows from the previous paragraph. The predicate is monotone under restriction and can be tested at any round by the stored removal indices and the linear-work signed test. Binary search needs at most $O(\log(2F))$ such tests. At $l=0$ the exponent is zero. Otherwise test the components just **before** round $l$. Then
$$
\nu=
\begin{cases}
l,&\text{some failing component has a survivor after round } l,\\
l-1/2,&\text{every failing component disappears in round } l .
\end{cases}
\tag{79}
$$
Indeed the removal on every failing component is precisely the maximal layer of I15, even though extra deletions may occur in normalizable components. Just before round $l$ the failing components therefore have values $1$ or $1/2$ exactly as stated. At each earlier step a positive maximum in the next forest necessarily descends from a failing component. By the recursion the previous maximum is that value plus one: no component that disappeared has value greater than $1/2$, and a normalizable part contributes zero. This proves (79).

For a path of optimal order, keep all deletions before round $l$ and in that last round delete only in **failing** components. Normalize all survivors. On a layer removed in round $d$ assign exponent $\nu-d+1$. Consecutive exponents differ by one. If the last exponent is $1/2$, it is used only in whole components that disappear, so no such vertex shares a nonzero block with a terminal descendant. I14's path proof and I15's gain estimate apply. Recovery of terminal eigenbases is constant work per vertex, by applying $I\pm T_f$ to the two coordinates and selecting a nonzero column. All coefficient changes take constant work per block. The symbolic output need not expand powers into dense polynomials in $h^{1/2}$. $\square$

**Interpretation.** I9 decides existence and uniqueness at zero error, I10 asks about the design and sufficient exclusion gates, I14–I16 characterize positive distance and ill-conditioned approximation. None treats measurement uncertainty as a source of extra exact constraints. The path computes nearby model examples with controlled order, not a nearest fit at a fixed radius. Once a particular regular identifiable model has been selected and its conditioning justified, the differentiable separation charts apply under their own hypotheses.
