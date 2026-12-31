### H7. What every universal device invariant must discard

A physical IQ image map followed by a scalar filter has fewer free parameters than independent two-by-two mixing at every node. Is it possible to keep more information by requiring invariance only to that physical hardware? The distinction between a **single stage** and the transformations an invariant has to ignore gives a sharp answer. This also explains why the structural information in H6 is not obtained by first quotienting out all hardware on unrestricted inputs.

**Domain and hardware.** Use a finite collection of non-mirror representatives as in H6, or in continuous frequency take a compact interval $I$ disjoint from its negative (also a finite union of disjoint compact intervals with no mirror identifications). A smooth function here extends smoothly to a neighborhood. Let $Z$ be an unrestricted augmented dataset, for instance a panel of spectral amplitudes per frequency, or a collection of clean second and fourth arrays transformed on each leg as in (23). Channel composition acts by multiplication of the two-by-two matrices at each frequency. The domain for a universal statistic must be closed under all the following changes of coordinates and their inverses. This is true of arbitrary arrays, and of moment arrays for arbitrary input laws closed under the changes of observation coordinates. We are not imposing invariance just on a noninvariant codebook, a calibrated training pair, or the two-real-source steering family.

Assume the scalar response can take arbitrary smooth nonzero complex values on $I$ and $-I$, or arbitrary nonzero values at the finitely many signed nodes. Use after-image filtering. Even a single fixed imbalance
$$
M=\begin{pmatrix}1&r\\r&1\end{pmatrix},
\qquad 0<r<1 ,
$$
suffices. Thus the actual stage may be only $D(f)M$, with $D=\operatorname{diag}(H(f),\overline{H(-f)})$. For the forward implication it is enough that these stages are included, not that the hardware knows $r$. For equivalence we also require that all admitted stages act by invertible changes, smooth in the continuous-band version. Extra nonsmooth stages could force further invariance, e.g. a nonsmooth nonvanishing multiplier can destroy smoothness of a constant panel.

The response freedom holds, for example, for H1's arbitrary finite tap interpolation at finite nodes. On a continuous signed band it can hold even for a smooth **band-limited** filter. Prescribe the two entries on their two disjoint bands, extend to neighborhoods and multiply by smooth cutoffs equal to one on the bands and zero outside the neighborhoods (as in G8). The resulting $C^\infty$ compactly supported function $H$ is the transform of a finite-measure filter. Indeed $h(t)=(2\pi)^{-1}\int H(x)e^{ixt}dx$ is bounded and $O((1+|t|)^{-2})$ by two integrations by parts. To check its transform, insert $e^{-\sigma^2t^2/2}$, integrate first in $t$ using the Gaussian integral, and obtain $H$ averaged against the variance-$\sigma^2$ Gaussian centered at the requested frequency. This tends to $H$ by uniform continuity and the Gaussian tail. On the time side use dominated convergence by integrability of $h$. This example does not require a nonzero filter outside the analyzed bands, nor assert exact causal ideal band limitation.

**Theorem H7.** Universal invariance to all these single stages is **equivalent** to invariance under arbitrary independent $GL(2,\mathbb C)$ changes at the representative nodes, or arbitrary smooth pointwise invertible matrix functions on the stated band. No continuity of the statistic is needed. Quantitatively, if a statistic into any metric space changes by at most $\eta$ for every admitted stage and every dataset in the domain, its change under any of the latter matrix functions is at most $62\eta$, independent of the number of nodes. If diagonal-only and both $M$ and $M^{-1}$ stages are admitted directly, $31\eta$ suffices. These are upper bounds, not claims of optimal word length.

**Proof.** An inverse stage has the same bound by applying the forward estimate at its inverse image. Since $M$ is included, any $D=(DM)M^{-1}$ costs at most $2\eta$. Hence it suffices to bound the length in diagonal functions and $M,M^{-1}$. Their products need not be single physical stages.

Put $C=M\operatorname{diag}(r^2,1)M^{-1}$. Direct multiplication gives
$$
C=\begin{pmatrix}0&r\\-r&1+r^2\end{pmatrix},\qquad
C\operatorname{diag}(u,1)C^{-1}\operatorname{diag}(1,1/u)
=\begin{pmatrix}1&0\\ (1+r^2)(1-u)/r&1\end{pmatrix}.
\tag{65}
$$
For any desired lower shear with coefficient $w(f)$ take a positive constant $B$ large enough that $u=1-rw/((1+r^2)B)$ never vanishes. Conjugate (65) by $\operatorname{diag}(1,B)$. Both $C$ and $C^{-1}$ use three factors, so this shear takes at most ten. The same is true of upper shears: interchange both axes in **every factor** of the identity, which preserves $M,M^{-1}$ and the diagonal class. No swap operator is required as a primitive. Zero coefficients are allowed.

For a given invertible matrix function $A$ choose a common scalar $z$ such that the first pivot of $(I+zE_{12})A$ never vanishes. At finitely many nodes exclude only finitely many values. On the continuous bands restrict $|z|\le1$. At a bad point one must have $|A_{21}|\ge m/\sqrt2$ where $m>0$ is the minimum norm of the first column. On this closed subset the ratios $-A_{11}/A_{21}$ are Lipschitz by the difference formula for quotients, the bounds on the entries and their derivatives, and the denominator lower bound. Divide each compact interval into $k$ equal pieces. The bad values from each piece fit in one disk of radius $O(1/k)$ by choosing one point of the subset there, if any. The sum of the disk areas is $O(1/k)$ and cannot cover the unit disk for large $k$. This proves existence without assuming a common pivot was available.

For the resulting matrix with entries $(a,b;c,d)$ and $a\ne0$, use the factorization
$$
(I+(c/a)E_{21})\operatorname{diag}(a,d-cb/a)(I+(b/a)E_{12}).
$$
Both diagonal functions are nonzero, and all functions are smooth when appropriate. Undo the preliminary upper shear. There are at most three shears and one diagonal, giving $31$ factors. Triangle inequality proves the claim. The converse is immediate since every admitted invertible stage belongs to the larger action. $\square$

**Weak hardware freedom.** For the exact statement, a neighborhood of the identity in the diagonal group also suffices, for example all sufficiently small deviations in any fixed finite number of continuous derivative sup norms on the signed bands. Each nonzero smooth scalar $h$ on an interval has a smooth logarithm: fix a log of $h(f_0)$ and add $\int_{f_0}^f h'/h$, then compare exponentials by differentiation. Use one choice on each interval. Thus $h$ is a product of $k$ identical factors $\exp((\log h)/k)$ that tend to one with the fixed number of derivatives, by the chain rule. Use the same argument on the other diagonal entry, or arbitrary roots at finite nodes. The number of factors needed can now depend on the response, so the numerical $62\eta$ conclusion is not claimed under this weakening. The fixed nonzero image parameter in (65) can be arbitrarily small but the diagonal factors need not be well conditioned.

#### Exact consequences and the single-stage contrast

For a panel $X_f$ of two rows and any number of aligned recordings at each finite node, its **row space** is a complete invariant of the generated group at that node. Left multiplication preserves it. Conversely, if the row spaces agree, regard the maps from row coefficients to linear combinations of the two rows. Choose in each coefficient plane preimages of a common basis of the image and complete by a basis of the kernel. Sending one such basis to the other is an invertible change of row coordinates. This works also at ranks zero and one. In particular on **one raw realization** the zero/nonzero mask of the augmented vector is the whole invariant in this unrestricted finite-node sense. A universally invariant statistic of single raw pairs cannot distinguish two records with the same nonzero support. Protocol statistics that use a common device over many repeated samples or continuous bands with extra restrictions are different experiments. For exact moments in the identifiable unrestricted model, H4's complete list quotient thus loses no discrimination that a global invariant on this domain could retain.

In the full-row-rank panel case compute the invariant as
$$
P_X=X^*(XX^*)^{-1}X .
$$
It is the orthogonal projection onto the conjugate row space, by multiplication and self-adjointness. If $Y=X+E$ and $\|E\|<\sigma_{\min}(X)=a$ then
$$
\|P_Y-P_X\|\le \|E\|/a+\|E\|/(a-\|E\|).
$$
Indeed $(I-P_Y)X^*=-(I-P_Y)E^*$ and the inverse basis map on the rows has norm $1/a$ by the singular-value decomposition. Bound $(I-P_Y)P_X$ accordingly. Reverse the roles using $\sigma_{\min}(Y)\ge a-\|E\|$ (test $Y^*$ on unit vectors) and add the two bounds using $P_X-P_Y=(I-P_Y)P_X-P_Y(I-P_X)$.

**Known input/output pairs at one stage.** Equality of those row spaces is not a single-device explanation. Suppose the input $X_f$ and output $Y_f$ are measured in exact correspondence, without additive noise, at finitely many non-mirror nodes. Here allow *unknown* constant $\alpha,\beta$ of H1, not necessarily the fixed $r$ of (65). A common single stage exists exactly under the following conditions.

* Row spaces must agree at each node. Rank zero imposes nothing further.
* At rank two compute $A_f=Y_f X_f^*(X_f X_f^*)^{-1}$. Both diagonal entries must be nonzero. Every such node requires the **same** ratio
$$
u=(A_f)_{12}/(A_f)_{11}
=\overline{(A_f)_{21}/(A_f)_{22}},\qquad |u|<1.
\tag{66}
$$
* At rank one write $X_f=(x,y)^\top v$, $Y_f=(x',y')^\top v$ for the same nonzero row $v$. Require $x+u y=0$ exactly when $x'=0$, and $\bar u x+y=0$ exactly when $y'=0$. These tests force or exclude at most one value each, with constant equalities checked directly. Use a common $u$ in the open disk satisfying all tests, excluding zero too if a nonzero image is required.

In fact on the rank-two part $Y_f=A_f X_f$ by equality of row spaces and the projection formula. Factoring out the first and second diagonal entries of $D_f M$ gives precisely (66); take $\alpha=1,\beta=u$ for sufficiency. On a rank-one node the two zero equivalences are precisely the conditions for nonzero diagonal factors to give the prescribed pair. Undetermined factors may be chosen arbitrarily nonzero. The finite filter interpolation realizes all choices simultaneously. A shear with only one nonzero off-diagonal entry can preserve the complete invariant yet fail (66). This does not contradict H7: matching one particular stage is a directed relation, not invariance under compositions.

At a rank-two node with true relation $Y=A X$, input perturbation of size $\epsilon_X<a$ and output perturbation of size $\epsilon_Y$ in operator norm give a fitted $A$ error at most
$$
e=(\epsilon_Y+\|A\|\epsilon_X)/(a-\epsilon_X),
$$
by subtracting $A\widehat X$ from $\widehat Y$ before multiplying by the right inverse. Either fitted ratio differs from its true value by at most $e(1+|u|)/(|A_{jj}|-e)$ if $e<|A_{jj}|$, by subtracting quotients. Neither this bound nor agreement of approximate ratios is a universal causal attribution of protocol differences.
