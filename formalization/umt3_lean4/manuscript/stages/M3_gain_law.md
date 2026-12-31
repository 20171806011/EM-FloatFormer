### I15. A half-integer law for the price of forcing two components

A data analyst can fit an incompatible list to arbitrarily small error when it lies on the boundary detected in I14. What is the smallest possible noise amplification of such a fit? This question differs from I12's local error at a compatible list.

For the same lists and orderings define
$$
\Gamma_X(\delta)=
\inf_{\substack{Y\in\mathcal M,\ \|Y-X\|\le\delta\\
                T\ \mathrm{normalized\ for}\ Y}}
\max_f \|T_f\|_F .
\tag{74}
$$
An empty infimum means $+\infty$. This quantity is equivalent up to absolute factors to minimizing the worst operator norm of either demixing projector over vertices. Indeed $P_f^\pm=(I\pm T_f)/2$ have rank one, equal operator and Frobenius norms, and
$\|P_f^\pm\|_F^2=(2+\|T_f\|_F^2)/4$ by tracelessness. Each $T_f$ has norm at least one. The projector norm is the worst output from unit additive noise for the **linear demixer at that fit**. This is not a lower bound on the risk of a Bayes estimator under a prior.

**Theorem I15.** Off the closure $\Gamma_X(\delta)$ is infinite for all sufficiently small $\delta$. On the closure use the following recursion from I14.

* A union of components takes the maximum of their values. A normalized component has value zero.
* On an unnormalizable component remove the **maximal** nilpotent layer of I14. If nothing is left, assign $1/2$. Otherwise assign one plus the value on the remaining positions, including the case of a normalized remainder.

For the resulting number $\nu(X)$,
$$
\boxed{\displaystyle \Gamma_X(\delta)\asymp_X\delta^{-\nu(X)}
\quad (\delta\downarrow0).}
\tag{75}
$$
In particular the exponent is zero exactly for exact compatibility. Every nonnegative integer and positive half-integer occurs for finite lists, using just a path of CAFs and one self fourth block for the positive values. I10 alone or a count of overlapping frequency bins cannot give the exponent.

**Proof: the upper bound.** For a terminal component use a fixed normalized solution. Otherwise use the assigned value as the exponent in (70) throughout its first layer and recurse on its remaining components. The gap to any later layer on that branch is at least one, and any layer with terminal descendants has value at least one. In the $v,w$ basis the involution for (70) has entries
$$
\begin{pmatrix}0&h^{-a_f}\\ h^{a_f}&0\end{pmatrix},
$$
by acting on the two columns. Each basis change is fixed, so the largest norm is $O_X(h^{-\nu})$. Equations (70)–(71) give $\|X(h)-X\|\le C_X h$ for $h\le1$, with a finite constant, for instance by summing the norms of the finitely many error coefficients. Choose $h=\delta/(1+C_X)$ and use realizability. If $X$ itself is exactly compatible use it unaltered.

**Proof: the lower bound.** Consider a connected part $S$ in the recursion with no normalized tuple. For an exact nearby fit $Y$ take its normalized matrices on $S$ and put $M=\max_{f\in S}\|T_f\|_F$. By (73), $\|A_S(X)T\|\le4\delta M$. Orthogonal projection to $K_S$ gives $U$ with
$$
\|T-U\|\le \xi=C_S\delta M .
$$
Take $C_S=4$ divided by the least positive singular value on the real Frobenius spaces. If the map is zero the part is normalizable, so this case does not occur. The constant is attached to $X,S$, not to $Y$. By (69) write $q(U_f)=-r^2$ throughout $S$ with $r\ge0$. The formula $q(T)=\operatorname{tr}(T^2)/2$ and Cauchy–Schwarz give at **each** vertex
$$
1+r^2\le \xi (2\|U_f\|_F+\xi).
\tag{76}
$$
Since $\|U_f\|_F\le M+\xi$, this already gives $M\ge c_S\delta^{-1/2}$ for small $\delta$, including a layer consuming the entire part.

Now suppose a vertex $f$ survives the maximal layer. The linear projection $U\mapsto U_f$ vanishes on the whole radical of $b$ in (69). On its orthogonal complement $b$ is positive definite, hence $\|U_f\|_F\le C'_S r$ by compactness of the unit sphere there; if the complement is zero take $C'_S=0$. Thus
$$
1+r^2\le 2C'_S\xi r+\xi^2\le r^2/2+(1+2(C'_S)^2)\xi^2 .
$$
Consequently $r\le C''_S\xi$, and all surviving vertices satisfy
$$
\max_{f\ \mathrm{survives}}\|T_f\|_F\le C'''_S\delta M .
\tag{77}
$$
The same nearby fit satisfies the exact active-position equations at every descendant, irrespective of new edges present in $Y$. On a terminal component its maximum norm is at least one. Starting there or with (76) for a last layer, (77) charges one further inverse power per step towards the root. Taking maxima proves the lower bound for every fit and therefore for the infimum. Off the closure use I14. $\square$

#### Sharp examples with arbitrarily many levels

Let $e_1,e_2$ denote the two standard sensor directions. On vertices $0,\dots,m$ put the $m$ off-diagonal CAF blocks
$$
X_{j,j+1}=e_1 e_2^*,\qquad 0\le j<m,
$$
with a possible change to the final one specified below. Include one self fourth block at $m$, treating negative legs by conjugation. Write $V=e_1^{\otimes4}$ and $W_j$ for this tensor with the $j$th leg changed to $e_2$ ($1\le j\le4$). All entries are real.

* For exponent $m+1/2$, use $\sum_{j=1}^4 W_j$ at $m$ and the unchanged path. The self equations at $m$ force precisely $T_m=t E_{12}$, $t$ real, where $E_{12} e_2=e_1$, $E_{12}e_1=0$. Indeed comparing legs 1 and 2 on an output with $e_2$ in legs 1 and 3 forces the lower off-diagonal to vanish. Comparing on just $e_2$ at leg 1 forces opposite diagonals to agree, hence zero. On the all-$e_1$ output comparison with a negative leg forces the upper off-diagonal real. These conditions also suffice. Thus the last vertex never normalizes.
* For exponent $m\ge1$ replace the last incoming block by $e_1(e_1+e_2)^*$ and use $V+e_2^{\otimes4}$ at $m$. The self equations force a real traceless diagonal: on an output with exactly one changed leg compare that leg to an unchanged one to kill each off-diagonal, then compare opposite signs. A normalized such matrix cannot preserve the incoming line $e_1+e_2$. When that edge disappears this last vertex is normalizable.

Indeed across a rank-one edge a nilpotent must annihilate the indicated line at both ends by (48), since its only eigenvalue is zero. While at least one edge remains, the first vertex admits the direction $E_{12}$ supported only there. Every interior vertex must annihilate both coordinate lines, and the last vertex permits no nonzero nilpotent respecting its incoming line. Only the first is removed. After $m$ removals the isolated final vertex gives exactly the specified base case. The zero exponent occurs at any compatible list. These examples concern the cost of fitting an exact model to a **limit of populations**; they are not themselves exact two-source laws at the incompatible endpoint.
