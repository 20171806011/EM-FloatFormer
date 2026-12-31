### I6. One linear certificate, including a measured-data error bar

I3's basin condition uses true but possibly unknown parameters. Here is an alternative that can be checked from **measured blocks and an external error budget**. It also yields a short independent population criterion. No ground-truth demixer, minimum column angle or initialized error radius enters the test.

For all the pair blocks of I1 (one orientation per supplied equation is enough), on tuples of traceless two-by-two complex matrices define the real-linear operator
$$
\mathcal A_L(T)=(T_f L_{fg}-L_{fg}T_g^*)_{L_{fg}}. \tag{35}
$$
Use real Frobenius geometry on both direct sums, $\langle U,V\rangle=\operatorname{Re}\operatorname{tr}(U^*V)$. Let $\sigma_1\le\cdots\le\sigma_{6F_0}$ denote singular values in **increasing** order, including null directions even for a short-wide operator. Include self edges in deciding bipartiteness: they are odd cycles.

**Theorem I6.** In the compatible I1 population model the projectors are identifiable up to one exchange if and only if the nonzero-link graph is connected and
$$
\dim_{\mathbb R}\ker\mathcal A_L\le 2,\qquad\text{equivalently}\qquad \sigma_3>0. \tag{36}
$$
In the identifiable case the nullity is two for a bipartite graph, one otherwise. The criterion also holds if **all** noise-corrected positive definite signal powers $C_{ff}$ are included as self blocks, with the same unrestricted complex model. In that case every vertex has a nonzero self block.

**Proof without counting group dimensions.** Change coordinates by $T_f=A_f U_f A_f^{-1}$ using (28). The equation becomes $U_fD_L=D_LU_g^*$. Write the diagonal of $U_f$ as $(p_f,-p_f)$. Every nonzero link imposes $p_f=\bar p_g$, including self links. On a connected graph choose a root: on even tree levels the value is $p$, on odd levels $\bar p$. An edge within one parity forces $p$ real; otherwise the graph is bipartite and $p$ is any complex number. Such an assignment diagonal in recovered coordinates always solves the equations.

The off-diagonal equations are independent of the diagonal ones. With $q_f=U_{f,12}$ and $r_f=-\bar U_{f,21}$ they are precisely $d_2 q_f+d_1 r_g=0$ and $\bar d_2 q_g+\bar d_1 r_f=0$ for $D_L=\operatorname{diag}(d_1,d_2)$. They form a **complex** linear system, hence any nonzero solution adds at least two real dimensions. At a passing point its kernel vanishes by the full rank lemma or (34) with true bases. At a failing component I2 constructs a differentiable curve of distinct factorizations with nonzero first-order line variation: choose a shear, rotation or hyperbolic rotation with nonzero derivative at zero. The corresponding traceless involutions $A_f(t)\operatorname{diag}(1,-1)A_f(t)^{-1}$ all solve (35), and their derivative has a nonzero off-diagonal in true coordinates (the commutator with the diagonal has off-diagonals equal to signed twice the mixing increments). This proves (36) on a connected graph. If disconnected one can exchange labels independently as in I2.

For the extra-power version, include the self blocks in I2. No change is needed to sufficiency or to the algebra. For necessity the free-diagonal construction of I1 cannot simply be invoked. In a failing component $\mathcal H$ now contains a positive definite matrix (at the root), so every congruence there is a multiple of the same full-rank form; hence there are no weak contacts to other components. No nonzero fourth tensor involving it is possible: a rank-two tensor would give a passing pair, and a single nonzero source gives a rank-one pair slice, impossible as either a scalar similarity, a multiple of this full form, or an external contact. Thus in the connected failing case all selected fourth arrays vanish. A rotation after absorbing the two diagonal magnitudes as in I2 preserves every observed pair form, including the powers. Realize the rotated models by independent proper Gaussian sources with their prescribed covariances: take the original full signal covariance and apply the new blockwise inverse by congruence. Its two principal submatrices for the two recovered source indices are positive semidefinite and supply every required diagonal coordinate of the transformed blocks. Drop unobserved cross-source entries by taking independent copies. If disconnected, take the original source marginals separately within each connected part and independent copies across parts, exchanging labels within a chosen part. No nonzero selected fourth array crosses parts by (27) and the all-pair slicing rule; zero cross cumulants and covariances are preserved by independence. This proves the necessity statements with the additional powers. $\square$

**A posteriori test.** Let $\widehat L$ have certified stacked error $\|\widehat L-L\|\le\delta$ with the same patterns and multiplicities. Then $\|\mathcal A_{\widehat L}-\mathcal A_L\|\le 2\delta=:\epsilon$ since each $\|T_f\|$ is bounded by the stacked norm. Consequently $|\hat\sigma_j-\sigma_j|\le\epsilon$: the $j$th increasing singular value is the minimum over $j$-dimensional subspaces of the maximum output norm on unit vectors there. In a right singular basis the first $j$ columns attain this bound and every such subspace intersects the span of columns $j$ through the last nontrivially, proving the formula. Apply the triangle inequality in both directions. In particular a spanning tree of measured blocks with Frobenius norms $>\delta$, together with $\hat\sigma_3>\epsilon$, **certifies population identifiability** given compatibility. It is not necessary to know whether a weak link is exactly rank one. For one vertex the tree is empty.

There is also a global order and error check for *any* candidate pair of complementary rank-one projectors $\widehat P_f,I-\widehat P_f$, e.g. from I5. Let $\widehat S_f=2\widehat P_f-I$ so $\widehat S_f^2=I$ and $\operatorname{tr}\widehat S_f=0$. Use $d=1$ if $\hat\sigma_2>\epsilon$, or $d=2$ if the **entire permitted list** is bipartite and $\hat\sigma_3>\epsilon$. In both cases require the spanning tree above. These tests ensure the true nullity is $d$ by (36) and the lower bound from the diagonal solutions. Define
$$
q=\frac{\|\mathcal A_{\widehat L}(\widehat S)\|+\epsilon\|\widehat S\|}{\hat\sigma_{d+1}-\epsilon},\qquad
e=2\|\widehat S_o\|_2 q+q^2
$$
at a root $o$, where $\|\cdot\|_2$ at a single vertex denotes operator norm. If $e<1$, **after one global exchange if necessary**,
$$
\|\widehat P_f-P_f\|_2
\le \frac{q+\|\widehat S_f\|_2\,e}{2\sqrt{1-e}}
\quad\text{at every vertex}. \tag{37}
$$
For the contribution error multiply by the noise-free vector norm and add $\|\widehat P_f\|_2\|W_f\|$, as in (33). No small-initialization assumption is needed for this certificate.

**Proof.** Orthogonally project $\widehat S$ to $T\in\ker\mathcal A_L$. On its perpendicular complement the true operator has gain at least $\hat\sigma_{d+1}-\epsilon$, so $\|T-\widehat S\|\le q$. By the nullspace description $T_f=p_f(2P_f-I)$. At the root, normalized trace of $T_o^2$ gives $p^2$, within $e$ of one by (25). Thus $|p|\ge\sqrt{1-e}$. Choose the global exchange so $\operatorname{Re}p\ge0$, whence $|p-1|\le e$ by factoring $p^2-1$ and $|p+1|\ge1$. The values $p_f$ or their conjugates have the same bound. Compare $\widehat S_f$ with $T_f/p_f$ by adding and subtracting $\widehat S_f/p_f$ to get (37). $\square$

**Nonideal projector inputs.** Numerical tolerance is not exact idempotence. For arbitrary proposed matrices $\widehat P_f$ with proposed complements $I-\widehat P_f$, let $\widehat S_f=2\widehat P_f-I$, $m_f=\operatorname{tr}(\widehat S_f)/2$, $R_f=\widehat S_f-m_f I$. Use $R$ in place of $\widehat S$ in $q$, and take
$$
e=\min_o\left\{\left|\operatorname{tr}(R_o^2)/2-1\right|+2\|R_o\|_2 q+q^2\right\}.
$$
If $e<1$ the bound at $f$ is $|m_f|/2+(q+\|R_f\|_2 e)/(2\sqrt{1-e})$. Indeed project the traceless $R$, and use the extra term inside the minimum in comparing $p^2$ to one. The last step is the triangle inequality from $(I+R_f)/2$ to $\widehat P_f$. This detects even a pure scaling error invisible to a homogeneous linear residual.

With all four pairs of positive and negative slots included once per fourth tensor, one may take $\delta^2=\sum e_C^2+4\sum e_K^2$ from Frobenius error bounds on the original blocks: every tensor entry appears exactly once per pairing. Count any additional adjoint copies separately. Compatibility also requires $\hat\sigma_1\le\epsilon$, and $\hat\sigma_2\le\epsilon$ if the entire list is bipartite, by the diagonal kernel dimensions. Violation means **model or budget mismatch**. Passing these necessary tests alone cannot establish compatibility.

If the parity is uncertain, (36) can be certified even when this particular error check abstains. Vanishing estimated null directions with no separation or an unverified model do not constitute a negative result. Dense SVD for (35) is an optional diagnostic on moderate graphs, **not** a subroutine in I5's near-linear separator. Singular-value arithmetic error must be included for a rigorous numerical interval certificate; ordinary floating spectra are diagnostic only. The rational postcheck below verifies positive gates and candidate bounds for materialized inputs separately.
