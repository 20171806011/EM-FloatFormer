### I9. Decide compatibility, uniqueness **and** ambiguity without a supplied factorization

The statement “if compatible” is significant. A small intertwining nullity alone does not tell whether any two emitters can generate the input. We now remove the need to promise compatibility for exact I1 lists, and construct explicit alternatives for every ambiguity decision. The input here does **not** include known powers. I6 remains the compatible-data theorem if all powers are prescribed.

Take a nonempty finite set of vertices and a specified list of off-diagonal CAF and full balanced fourth blocks as in I1. Test consistency of repeated entries, adjoints and slot symmetries, completing the indicated symmetry orbits. A conflict is model mismatch. Work with all their pair slices $L_{fg}$ as in (28). This chapter also decides simultaneous diagonalization of any list of two-by-two complex pair matrices as an algebraic problem; only on a properly assembled moment list does the realizability conclusion follow. For I8 use a list of allowed cycles, or first check that forbidden blocks are zero and remove them.

**Theorem I9.** There is a three-way test:

1. **Incompatible:** no admissible model realizes these population blocks.
2. **Ambiguous:** exhibit two distinct ordered projector families, not related by the single global exchange, both realizable with the same blocks.
3. **Identifiable:** exhibit the only projector family up to that exchange.

It needs $O(F+B)$ arithmetic operations and words after assembling $B$ pair blocks on $F$ vertices, using exact real arithmetic, comparisons and scalar square roots. With Gaussian-rational entries the decisions use rational arithmetic alone and the output can keep square roots unevaluated. The count is not a complexity guarantee in bits. This does not test whether measured floating values are exact population inputs.

#### The quadratic left after linear elimination

For a traceless matrix $T=\left(\begin{smallmatrix}p&b\\c&-p\end{smallmatrix}\right)$ put
$$
q(T)=-\det T=p^2+bc,\qquad T^2=q(T) I.
$$
For each connected component of the graph of nonzero pair blocks (including self constraints), solve (35) over the reals. A self edge counts against bipartiteness. On every nonzero edge,
$$
T_fL=L T_g^* \quad\Longrightarrow\quad
q(T_f)=\overline{q(T_g)} ,
\tag{46}
$$
by applying the equation twice. There is a simultaneous diagonalization **if and only if** there is a solution with $q(T_f)=1$ everywhere. Indeed from a diagonalization take $T_f=A_f\operatorname{diag}(1,-1)A_f^{-1}$. Conversely at $q=1$, $P_f^\pm=(I\pm T_f)/2$ are complementary idempotents of trace one, and choosing their two image lines as columns gives precisely the two distinct eigenvalues. In these bases $A_f^{-1}L A_g^{-*}$ commutes with $\operatorname{diag}(1,-1)$, so is diagonal. I1 then recovers all fourth blocks and gives actual independent source laws. The same sufficiency applies in I8 without powers: use the steering and pulse construction with the two scalar arrays scaled by $T$ there, the physical period.

Let $o$ be a root and $\mathcal K$ the kernel of (35) on one such connected part.

* If the graph is bipartite, $\mathcal K$ has a complex scalar action $z$ multiplying even levels by $z$ and odd levels by $\bar z$. This is an ordinary complex vector space on writing $T_f$ at even vertices and $T_f^*$ at odd ones. The criterion is that the complex quadratic $q(T_o)$ **not vanish identically** on it. Evaluate on basis elements and sums of two basis elements to recover all square and mixed coefficients. A nonzero value can be scaled to one by the inverse square root at the root, with the conjugate factor on odd levels.
* Otherwise $q(T_o)$ is real on $\mathcal K$ by the odd-cycle relation in (46). It must attain a **strictly positive** value. Test this real form by completing squares, then divide the entire tuple by the positive square root. For the test, a positive diagonal already gives a witness; if all diagonal coefficients vanish but a mixed coefficient is nonzero, a sum or difference gives one. For a negative diagonal write its contributions as a negative multiple of a complete square plus a form in the remaining variables. Positivity is then exactly positivity for that remaining form, setting the square to zero when lifting a witness. A zero form never suffices.

In either successful case the only freedom is overall sign **exactly when** the relevant dimension is one (complex in the first case, real in the second). Indeed in a one-dimensional space scaling to $q=1$ gives exactly the two signs. In higher dimension add a sufficiently small real multiple of an independent direction before normalizing; continuity preserves nonzero or positive value and linear independence excludes the old two signs. For a rational implementation no arbitrarily long search is needed. In the bipartite case a polynomial of degree at most two, nonzero at zero, cannot vanish at all of $1,2,3$. In the real case for $q(t)=a+b t+c t^2$, $a>0$, use $t=a/[2(a+|b|+|c|)]$. A connected empty-edge singleton is bipartite and free, as required. Distinct connected parts admit independent signs. This gives a second proof of the unpowered population criterion (36) **once compatibility is established**.

For example let three off-diagonal blocks be
$$
L_{01}=L_{02}=I,\qquad
L_{12}=\begin{pmatrix}1&i\\ i&-1\end{pmatrix}.
\tag{47}
$$
The first two give $T_1=T_2=T_0^*$. The last implies separately $T_0^* Z=Z T_0$ and $T_0^* X=X T_0$ for $Z=\operatorname{diag}(1,-1)$ and the swap $X$: take the adjoint equation and use both its sum and its difference with the original. The first identity gives real $p$ and $c=-\bar b$, the second purely imaginary $p$ and real $b,c$. Thus $T_0$ is real skew with $q(T_0)=-b^2$. This is connected with **nullity one**, but incompatible. A different obstruction, a nonzero kernel with identically zero quadratic, arises on a four-cycle with three identity edges and a single nondiagonal Jordan block with diagonal one. The identities give $T_0$ or $T_0^*$ on alternating vertices; commuting with the Jordan block at the even end forces $p=c=0$. Neither case certifies two sources.

#### A linear-work solver even when every contact has rank one

The preceding global kernel test alone would allow a dense solve. Here is a sparse implementation. For this algorithm only, build components using **individual invertible blocks** across vertices; sums or span tests are not necessary. Call these pieces. Ignore zero blocks. In each piece choose an invertible-edge tree. Propagate the six real coordinates of a traceless root matrix by
$$
T_f=L_{fp}T_p^* L_{fp}^{-1}
$$
from parent to child, using an adjoint if the supplied orientation is reversed. These are invertible real-linear maps of the root coordinates. Cycles, repeats, self edges and all other **internal** blocks yield linear equations on at most six real unknowns. With no external edge, this is a whole connected part: run the quadratic test above. The real basis can be used even for the bipartite quadratic test, taking dimension two over the reals as the uniqueness case. To obtain an independent direction in that case of nonuniqueness, exclude the real span of the first direction and its parity-dependent multiplication by $i$.

Every external contact has rank one, say $L_{fg}=a b^*$ with both vectors nonzero. Its equation is equivalent to
$$
T_f a=z a,\qquad T_g b=\bar{z}\,b . \tag{48}
$$
for a common $z$: equality of the two outer products forces the lines, including the case both products vanish. One can use any nonzero column of $L$ and any of $L^*$ for these two line tests since scalar rescaling is immaterial. Impose **just preservation** of each incident line in its piece by a zero two-by-two determinant. Choose one incident line of that piece as anchor and require eigenvalue $+1$ on it. This affine condition loses only a common sign: every normalized compatible solution has sign $+1$ or $-1$ there. Conversely every solution of the anchored linear equations automatically has $q=1$ at the anchor and hence throughout the piece by the tree. No quadratic test is needed there.

If the affine system is inconsistent, report mismatch. Otherwise each other incident line has a **fixed** sign over the whole anchored affine family. Its eigenvalue depends real-linearly on the matrix (read any nonzero component of the line) and belongs to $\{1,-1\}$ by $q=1$; on any segment it must be constant. This remains true even if both lines are not determined. Now give each piece one sign variable $s_j\in\{1,-1\}$. If a contact has recorded signs $a_e,b_e$, require $s_j a_e=s_k b_e$. Propagate from an arbitrary first sign in each connected part and check all cycles and parallel constraints. A contradiction rules out **all** solutions, not just the current representatives. Otherwise every chosen anchored family with these sign choices solves (48), so the entire list is realized. Any positive-dimensional anchored solution set gives a second solution by adding one nonzero homogeneous direction, without spoiling any contacts. It cannot be the global negative because the anchored eigenvalue was fixed. If all these dimensions are zero, only the common sign per connected part remains. Together with the isolated-piece quadratic tests, this proves the three-way decision and constructs the witnesses.

Each block requires bounded work to propagate its matrix coefficients, extract a line, or add real equations to a system with at most six unknowns. Keep an echelon basis of at most six pivot rows and check every unused equation for consistency. Each graph traversal uses adjacency lists and visits each incidence a bounded number of times. Outputting both families still costs $O(F+B)$. For a Gaussian-rational quadratic $q\ne0$ at an unanchored root, store the numerator tuple and a *single* choice of $\sqrt q$ with the prescribed conjugations, not unrelated square roots at different vertices. Real and imaginary parts of a complex square root are obtainable by solving $x^2-y^2=\operatorname{Re}q,\ 2xy=\operatorname{Im}q,\ x^2+y^2=|q|$, with the usual sign choice on the negative real axis. All line, pivot, sign and positivity decisions precede square roots. Phase lifts, hard graph changes and branch choices are not differentiable operations across rank strata. For noisy data use the local charts and error bounds in I3–I6, not an equality test on a floating array. $\square$
