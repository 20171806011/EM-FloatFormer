# How bad can a pairwise test be?

Use the [one-read contract](RADIUS.md). Fix a group $S$ of $n\ge2$ histories. Write $D=D(S)$, $e=\max_{i\ne j\in S} D(\{i,j\})$. Define $C_k(R)$ as the supremum of $D/e$ over finite such groups with $e>0$, at most $k$ labels and tag-probability **contrast** at most $R\ge1$. Finite contrast means that for each label $o$ there is an $\ell_o>0$ with
$$
\ell_o\le q_i(o)\le R\ell_o \quad\text{for all }i .
$$
Drop labels that are identically null. $R=1$ means histories have identical tag probabilities, not necessarily uniform over labels. A finite contrast does not in itself assert strict posterior bounds. All lower constructions here have strictly positive joint tag-bit atoms.

## 1. No contrast assumption

Always
$$
D\le \min\{U, (n-1)e, k e\}.
$$
Indeed choose one report $f_{ij}=f_{ji}$ attaining each pair's radius. For each tag independently, put an interval around $\mu_i(o)$ of radius $\max_{j\ne i}|f_{ij}(o)-\mu_i(o)|$. Any two such intervals meet at their pair report. The largest left endpoint lies in every interval. Use it as that coordinate of a joint report, clipping if needed.

For row $i$ the error contribution on that tag is bounded by the largest single contribution among its pair reports, hence by $e$. Sum over $k$ tags. Alternatively dominate the maximum by the sum over $j\ne i$ before summing over labels, obtaining $(n-1)e$. This works with zero masses. In particular $e=0$ forces $D=0$. If $D=U$, the [active-weight argument](RADIUS.md#active-weights-and-a-dimension-reduction) supplies an attaining subset of size at most $k$. The row-count bound on that subset sharpens $D\le (k-1)e$ in the saturation case.

## 2. A distribution-sensitive contrast bound

Choose a balanced prior $\lambda$ supported on active rows of a minimizing $f_*$ as in [RADIUS.md](RADIUS.md). These are analysis weights, not the probabilities of old histories in the decision criterion. We prove
$$
\boxed{D\le (R+1)\left(1-\sum_i\lambda_i^2\right)e .}
$$
One can take at most $k+1$ positive weights, so $D\le (R+1)k e/(k+1)$. With $R=1$ or $D=U$ one can take at most $k$ positive weights, improving the multiplier to $(R+1)(k-1)/k$. These follow from $\sum_i\lambda_i^2\ge1/|\operatorname{supp}\lambda|$.

**Column inequality.** Divide the probabilities on a fixed tag by $\ell_o$ and write $x_i=q_i(o)/\ell_o\in[1,R]$. Let $y_i=\mu_i(o)-f_*(o)$. Balance says $\sum_i\lambda_i x_i y_i=0$. Put
$$
V=\sum_i\lambda_i x_i y_i^2,\quad M=\sum_i\lambda_i x_i,\quad
\bar y=\sum_i\lambda_i y_i .
$$
For $x,z\in[1,R]$ the following comparison holds:
$$
2(R+1)\frac{xz}{x+z}\ \ge\ R+xz .
$$
After clearing $x+z$ the difference is $z(x-1)(R-x)+x(z-1)(R-z)\ge0$. Also $xz(u-v)^2/(x+z)$ is the minimum of $x(d-u)^2+z(d-v)^2$ over $d$, by completing the square. Therefore for arbitrary pair reports $d_{ij}$ in these translated coordinates,
$$
2(R+1)\sum_{i,j}\lambda_i\lambda_j
\big[x_i(d_{ij}-y_i)^2+x_j(d_{ij}-y_j)^2\big]
\ge
\sum_{i,j}\lambda_i\lambda_j(R+x_ix_j)(y_i-y_j)^2
\ge 4V .
$$
To verify the second inequality, the right sum is
$$
2R\sum_i\lambda_i(y_i-\bar y)^2+2M V.
$$
The $x_i$-weighted mean of the $y_i$ is zero, so
$$
V\le\sum_i\lambda_i x_i (y_i-\bar y)^2
\le R\sum_i\lambda_i(y_i-\bar y)^2.
$$
And $M\ge1$.

Now multiply by $\ell_o$ and sum over tags, choosing $d_{ij}=f_{ij}(o)-f_*(o)$ off the diagonal and $d_{ii}=y_i$. The sum of $\ell_o V$ is $D$, since $\lambda$ lives on active histories. Each off-diagonal sum of two errors costs at most $2e$, each diagonal costs zero. Dividing by 4 proves the displayed result. This proof does not compare each report loss to a single globally minimum tag mass; it uses only within-column ratios.

## 3. A sharp saturating family with $k$ histories and $k$ labels

Take $k\ge2$, $R\ge1$ and $0<a\le1/4$. Let
$$
v=\frac1{R+k-1},\qquad w=Rv,\qquad
q_i(o)=v+(w-v)\mathbf1_{\{i=o\}},\qquad
\mu_i(o)=a(\mathbf1_{\{i=o\}}-w).
$$
Every tag-bit atom has positive probability. The centered mean cancels, and $U=a^2w(1-w)$ for all histories. For an $m$-member group $T$, use
$$
f_T(o)=a\left[\frac{w\,\mathbf1_{\{o\in T\}}}{w+(m-1)v}-w\right].
$$
This table minimizes the uniform **average** of the row errors: in each column take the weighted mean of its posteriors. Every member has the same error, so it also attains the worst-case minimum. On $i$'s own tag the deviation is $a(b-1)$, on the $m-1$ other member tags it is $ab$, and elsewhere zero, where $b=w/[w+(m-1)v]$. Consequently
$$
D_m=a^2w\frac{(m-1)v}{w+(m-1)v},\qquad
D_k=U,\qquad
\frac{D_k}{D_2}=(k-1)(w+v)=\frac{(k-1)(R+1)}{R+k-1}.
$$

The strictly increasing costs give exact old-name width $\lceil k/m_*\rceil$ in this family, where $m_*=\max\{m\le k:D_m\le\epsilon\}$ for $\epsilon\ge0$: partition into groups of at most that size, and count capacities for necessity. At the inclusive threshold $\epsilon=D_2$ all pairs pass but $\lceil k/2\rceil$ names are required.

At $R=1$ the ratio equals the common-mass upper bound $2(k-1)/k$, and every proper subset has smaller radius. Thus both the factor and the size-$k$ witness bound for common masses are sharp. At fixed $k$, sending $R$ to infinity shows that the saturation-case supremum is exactly $k-1$. This is a supremum, not an assertion of attainment by a positive channel. At fixed $R$ the family approaches $R+1$ as $k$ grows, matching the limiting upper bound.

## 4. A sharp jump at identical label probabilities

For $k\ge3$ and **every** permitted $R>1$, the supremum is at least $2k/(k+1)$. This gives the precise right limit at $R=1$ by Section 2. The proof uses a regular simplex, not an assertion that the signs in the rational [strict witness](FRAME.md) are regular in all dimensions.

Let $u=1/k$. In $\mathbb R^k$ take $k+1$ vectors $v_i$ with $\sum_i v_i=0$, $u\|v_i\|^2=1$ and $u v_i\cdot v_j=-1/k$ for $i\ne j$. For example, in the zero-sum subspace of $\mathbb R^{k+1}$ take $\sqrt{k+1}(e_i-\mathbf1/(k+1))$ and apply an isometry to $\mathbb R^k$. Choose a common centered report $f$ with values $-1/4,1/4,0$ at three designated coordinates and zero elsewhere.

For small $\tau>0$ put $\mu_i=f+\tau v_i$. Choose the tag masses by fixing all but the three designated coordinates at $u$ and solving the **linear** system on the remaining masses
$$
\sum_o q_i(o)=1,\quad
\sum_o q_i(o)\mu_i(o)=0,\quad
\sum_o q_i(o)\mu_i(o)^2=u\|f\|^2+\tau^2 .
$$
At $\tau=0$ the matrix has columns $(1,f_o,f_o^2)$ for three distinct values of $f_o$; it is invertible. The solution is uniform there. By continuity of this finite system, for all sufficiently small positive $\tau$ the solution is strictly positive, all joint atoms are positive, and every within-column ratio is at most the prescribed $R>1$. The prior and saving requirements hold **exactly**, not up to a perturbation error.

Write any report as $f+\tau y$. The row error divided by $\tau^2$ is $\sum_o q_i(o)(y_o-v_i(o))^2$. Put $\gamma=\max_{i,o}|q_i(o)/u-1|$, tending to zero. For all $y$ each scaled error is between $(1-\gamma)u\|y-v_i\|^2$ and $(1+\gamma)u\|y-v_i\|^2$. The same bounds pass to maxima and minima without any exchange of limits. For the uniform Euclidean problem the whole radius is 1 by averaging and choosing zero. Each pair has squared radius $(k+1)/(2k)$ by the midpoint. Thus $D/e\to2k/(k+1)$.

At $R=1$ the exact value is $2(k-1)/k$. The right limit exceeds it by $2/[k(k+1)]$. The jump is possible because the comparison normalizes by $e$, which is itself tending to zero. It is **not** an absolute loss instability. For $k=2$, the [binary endpoint argument](RADIUS.md#active-weights-and-a-dimension-reduction) gives $C_2(R)=1$ at every contrast.

## 5. What remains open here

For $k\ge3$ the two lower constructions and the two upper bounds give the interval in the [README](README.md). In particular
$$
\frac13\min(k,R+1)\le C_k(R)\le\min(k,R+1).
$$
For the lower inequality use $(k-1)\ge2k/3$ and $R+k-1\le 2\max(k,R+1)$. Without a contrast cap, allowing holes or insisting on strictly positive joint support, the gap in our general bounds is only one additive unit: $k-1$ versus $k$. The proof has **not** ruled out a larger factor than $k-1$ when $D<U$ and the masses differ. The fact that $k+1$ histories may be needed to certify the exact radius does not decide this sharp factor.
