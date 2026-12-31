### H8. A complete stable moment distance without first separating the emitters

H4 used exact identified lines and logarithms on a fixed support. There is a complementary signature even for ambiguous lists, with a different resource: assume the noise-clean **positive definite** two-view powers at every vertex are known. These may come from a separate calibration. Unsubtracted additive noise does not transform by the same congruence as the signal.

Take any finite list of complex CAF and balanced fourth blocks, with matching frequency and sensor slots in the two datasets being compared. No two-emitter model is assumed. Include the powers $C_f$ as auxiliary blocks and whiten with $W_f=C_f^{-1/2}$, the positive Hermitian inverse square root obtained by unitary diagonalization. Apply a $W_f$ to each positive slot and $\bar W_f$ to each negative one, as in (23), and let $X$ denote the list of whitened blocks. Write $Y$ for the other whitened list, using its own powers. Denote by $\mathcal U$ the corresponding action of one unitary $U_f$ per vertex and define
$$
d(X,Y)=\min_{(U_f)\in U(2)^F}\|X-\mathcal U Y\|_{\mathrm{stack}},
\tag{67}
$$
where the norm is the square root of the sum of squared Frobenius norms.

**Theorem H8.** This is a metric separating all classes on the quotient of lists with their powers by arbitrary independent invertible view maps. It is invariant to independent unknown devices on the two input lists. Its use requires neither a nonzero CAF at any particular cycle nor nonzero fourth-order cumulants.

**Proof.** Under invertible $G_f$ the power becomes $C'_f=G_f C_f G_f^*$. The resulting normalized action is by $C_f'^{-1/2}G_f C_f^{1/2}$, a unitary by multiplication with its adjoint. Conversely any unitary match lifts to $G_f=C_f'^{1/2}U_f C_f^{-1/2}$ with the two power sets in the matching order. A finite product of unitary groups is closed and bounded in a finite-dimensional Euclidean space, and the objective is continuous, so the minimum is attained. The action is isometric on all the tensor legs; composing matches and using the triangle inequality proves the triangle inequality on classes. Taking inverses proves symmetry, and attainment plus the converse lift characterizes distance zero. Combined with H7 this is a complete **universal invariant** in that unrestricted setting, not necessarily a one-stage device match as in (66). $\square$

On **formal arrays** this metric space is also complete in the Cauchy sense. From a Cauchy sequence choose a subsequence with consecutive distances below $2^{-j}$, successively aligning its whitened representatives by minimizing unitaries starting at the first. They form a Cauchy sequence in a finite-dimensional Euclidean space and hence converge entrywise, preserving any closed slot symmetries. Use this limit list with identity powers. The original sequence then converges to its class by the triangle inequality.

This last assertion should **not** be imposed on realizable moment lists. In a finite aligned-frame moment experiment, let $G$ be a standard proper complex Gaussian two-vector and let an independent circular $R_\epsilon$ have modulus $1/\sqrt\epsilon$ with probability $\epsilon^2$ and be zero otherwise, $0<\epsilon<1$. Take $Z_f=G$ and $Z_g=((G_1+R_\epsilon)/\sqrt{1+\epsilon},G_2)^\top$. Their powers are both $I$, and their cross block tends to $I$. But their first-coordinate self fourth cumulants are zero and $(1-2\epsilon^2)/(1+\epsilon)^2$, respectively, by the second and fourth moments of $R_\epsilon$. All selected entries of the two self tensors converge by independence. The limiting cross block and powers force $Z_f=Z_g$ almost surely by taking the mean square difference, contradicting the limiting fourth entries. No equivalent limit can be realizable, since applying the inverse view maps would then realize this one. Thus one has an invariant separating orbits on actual lists but need not have Cauchy completeness there.

**Error budget.** For one list suppose the true and estimated power eigenvalues are all at least $a>0$ and the largest power-block Frobenius error is $e_0$. A verified lower bound for the true matrices may alternatively come from the measured minimum minus $e_0$ by testing unit vectors. For a raw block $K_i$ of order $p_i=2$ or $4$, bound its Frobenius error by $e_i$. Define
$$
D_X=\left[\sum_i a^{-p_i}
\left(e_i+\frac{p_i e_0}{2a}\|K_i\|_F\right)^2\right]^{1/2}.
$$
Then $\|\widehat X-X\|_{\mathrm{stack}}\le D_X$, so the distance error is at most $D_X+D_Y$ by the triangle inequality. One may replace $\|K_i\|_F$ by the measured norm plus $e_i$.

Indeed for two such powers $C,\widehat C$, the difference $V=C^{1/2}-\widehat C^{1/2}$ satisfies $C^{1/2}V+V\widehat C^{1/2}=C-\widehat C$. In eigenbases on the left and right the denominators for entries are at least $2\sqrt a$, so $\|V\|_F\le e_0/(2\sqrt a)$. Subtracting inverses gives inverse-square-root error at most $e_0/(2a^{3/2})$. The norm of each whitening operator is at most $a^{-1/2}$. Acting in one tensor slot multiplies the Frobenius norm by at most the operator norm, by fixing all other indices and summing squared vector bounds. Perturb the raw block, then telescope the leg operators one slot at a time. This gives the displayed estimate. In particular the constants depend on signal power conditioning, not on small nonzero higher-order support values or a tensor eigenvalue gap.

**Finite comparison with a certified search tolerance in exact arithmetic.** Every two-by-two unitary has columns
$$
v=(e^{i\phi}\cos\theta,e^{i\psi}\sin\theta)^\top,\qquad
e^{i\chi}(-\bar v_2,\bar v_1)^\top,\qquad 0\le\theta\le\pi/2 .
$$
The first column determines the magnitudes and phases, and the second spans its one-dimensional perpendicular. Use $k$ equally spaced points on each of the three circles and $k+1$ on the closed quarter interval. By changing one angle at a time, the first-column change to a nearest choice has norm at most $3\pi/k$ and the second at most $4\pi/k$, so the matrix error is at most $5\pi/k$. Thus the minimum $d_k$ on the product grid satisfies
$$
0\le d_k-d(X,Y)\le (20\pi/k)\|Y\|_{\mathrm{stack}}
$$
by the same slot telescoping. The conclusion does not assume convexity of the search. A sufficiently separated positive distance, after deducting both estimation budgets and search and arithmetic errors, certifies inequivalence even under the enlarged hardware group. Equality of partial signatures or failure to prove a positive gap need not do so. The exhaustive grid has $[k^3(k+1)]^F$ points; this optional complete comparison is **not** part of the near-linear separation algorithm. It classifies the supplied lists, not entire protocol laws.
