### I13. A differentiable sparse chart for the regular one-port inverse

I12 identifies a reason not to demand a differentiable exact inverse globally. This chapter supplies a positive algorithm at regular populations, including those not identifiable in the unrestricted model. It does not require differentiating through an equality test, a choice of eigenline or a graph search.

**Parameters.** Use $x=(t,(\operatorname{Re} b_f,\operatorname{Im} b_f)_f)$ of real dimension $d=2F+1$, with the convention
$$
T_f(x)=\begin{pmatrix}
it& b_f\\ (1+t^2)/b_f&-it
\end{pmatrix},\qquad b_f\ne0.
\tag{59}
$$
All constraints except the pair equations now hold identically. Fix the global sign and a population $x_0$ for which I11 identifies the projectors.

**Rank lemma.** The derivative with respect to $x$ of $\mathcal A_L(T(x))$ has full column rank exactly in the regular cases of I12.

**Proof.** The infinitesimal variables in the kernel correspond precisely to $V\in K$ such that $dq_{T_o}(V_o)=0$ on each part. Indeed differentiation of (46) along the line $T+\lambda V$ in the linear kernel propagates this equality. At every vertex the equation $dq=0$ uniquely gives the derivative of the lower off-diagonal in (59) since $b_f\ne0$. At $s_0=0$ the linear projection onto $t$ vanishes; the remaining scalar roots are simple. At $s_0>0$ an active bound in I12 forces the infinitesimal change in $t$ to vanish: in (52) with an active bound the contributing squares are all zero there, so the first variation of $q$ is $2 c'\sqrt{s_0}\,\dot t$, and in (53) for a zero-dimensional projection it is the same expression with $c'=\beta\gamma-1$. This coefficient is nonzero. With $t$ fixed the linear and simple-root cases have injective derivative, whereas a zero definite square sum on at least one variable or a double complex root has a nonzero homogeneous tangent. Such a tangent extends by zero on other parts. This proves the equivalence. $\square$

#### A square system with linear-work Newton steps

Carry out the following selections once at a regular solution. Freeze all choices, including the column numbers, signs, order and selected real equations, throughout the chart. A practical implementation needs a reference solution or a sufficiently close initialization as in I3. The continuous input to the chart is the **measured** list.

1. Use the individual-invertible trees of I9. Within each such piece, if any nonzero rank-one block touches it (internal or external), root the tree at one such endpoint $f$. Orient the block $L$ out of the root, taking the adjoint when necessary. Choose a nonzero column $a$ there. Its first and second components are both nonzero by H6. Record the corresponding eigenvalue $\lambda=\pm1$. Select two real equations from the single complex scalar
$$
(it-\lambda)a_1+b_f a_2=0
\tag{60}
$$
with entries numbered one and two. Use the same column of the measured block in (60), without testing whether it still has rank one. Such pieces are called anchored. An unanchored piece is an entire nonzero connected part.
2. At each nonroot child $f$ with parent $p$, orient $L=L_{fp}$ accordingly. Select the first-row complex entry of $T_f L-L T_p^*$ at a column $j$ with $L_{2j}\ne0$. The coefficient of $b_f$ is $L_{2j}$. Thus each differential step from (60) or from a parent equation solves the two child or root coordinates by a single nonzero complex division, conditional on the parent increment if present and on $\dot t$.
3. Substitute these tree increments, leaving two real root coordinates per unanchored part and one global increment $\dot t$. In each unanchored part select two independent remaining real residual rows on its two root columns at fixed $\dot t=0$. After eliminating all these pairs select one remaining real row with a nonzero coefficient on $\dot t$. These last rows are taken from the original pair residuals.

Here is why step 3 cannot get stuck. For a rank-one contact $a b^*$ the homogeneous derivative of the original equation implies that $\dot T_f a$ lies on the line of $a$. Since $T_f\dot T_f+\dot T_f T_f=0$ and $T_f a=\lambda a$, the coefficient on that line is zero. Thus any kernel direction of the original derivative satisfies the derivative of (60). Appending all the chosen anchor equations preserves full column rank. The anchor and child pivots are independent by their triangular structure. On the remaining variables each unanchored root occurs only in its own component. Failure of either required real rank would contradict full column rank, first at fixed $\dot t=0$ and then on the last column. This proves the selection is possible. All selected equations vanish at the true parameters.

For perturbed inputs the square system retains its sparse pattern: even when a formerly rank-one contact becomes invertible, (60) still contains only one root. Zero blocks at the center have zero differential and are not selected. Every unused row considered for a final pivot involves only boundedly many remaining variables (a constant per tree). Accumulating the affine dependence of tree increments, scanning rows for pivots, solving and substituting back cost $O(F+B)$ arithmetic and storage per step, not the cost of a dense inverse. The pivots stay nonzero on some neighborhood by continuity; equivalently a square nonsingular system with this pattern and nonzero tree pivots can use fresh row pivoting **within its selected equations** without changing the mathematical solution.

#### Explicit bounds and convergence

Write $\Psi(x,L)$ for the selected $d$ real residuals and $\sigma>0$ for the smallest singular value of $\Psi_x(x_0,L)$. On a closed ball of radius $r_0$ around $x_0$, choose $|t|\le U$, $0<m\le |b_f|\le V$ by taking $r_0<\min_f |b_f(x_0)|$. Put
$$
\begin{split}
H_0&=2U+V+(1+U^2)/m,\\
H_1&=3+2U/m+(1+U^2)/m^2,\\
H_2&=2/m+4U/m^2+2(1+U^2)/m^3,\qquad
C_j=2\sqrt d(1+H_j).
\end{split}
$$
The per-vertex Frobenius bounds on $T_f$, its first and its second directional derivatives on unit directions are $H_0,H_1,H_2$, respectively: differentiate $(1+t^2)/b$ using $(1/b)'=-1/b^2,\ (1/b)''=2/b^3$ and use triangle inequalities. Hence the $j$th $x$ derivative of $\Psi(x,E)$, linear in the data $E$, is bounded in norm by $C_j\|E\|$ for $j=0,1,2$ by multiplying the two terms of each entry, also covering (60). For a perturbation of stacked size $\delta$, write $D=C_2(\|L\|+\delta)$ and impose
$$
C_1\delta+D r_0\le\sigma/2,\qquad
D r_0\le\sigma/4,\qquad
C_0\delta\le\sigma r_0/8 .
\tag{61}
$$
For the sparse implementation take the ball and data error small enough to keep the specified tree pivots nonzero; e.g. $\delta$ below half the minimum used column magnitude for the pivot entries $a_2,L_{2j}$ suffices. The two-row root minors may also be checked in the chosen elimination. A singular pivot outside a chart is an abstention.

**Theorem I13.** Under these conditions the selected system has a unique nearby zero $x_*$ in this ball. Newton from any $x^{(0)}$ within $r_0/2$ of $x_0$ satisfies
$$
\|x_*-x_0\|\le 2C_0\delta/\sigma,\qquad
e_{j+1}\le (D/\sigma)e_j^2,\qquad e_j=\|x^{(j)}-x_*\|.
\tag{62}
$$
At every vertex the operator error of either projector is bounded by
$H_1(e_j+2C_0\delta/\sigma)/2$.
This and (33) or (45) bound the error of the separated contributions **on the selected signed bands only**. For the one-port variant project the target, observation and noise onto the union of the selected representatives and their negatives, and put zero in every other output bin. Pairing each retained coefficient with the conjugate of its negative preserves the Euclidean norm, so the same bound follows by Parseval. Adding an arbitrary unmeasured DC component shows why no full-band conclusion follows.

**Proof.** Let $J_0=\Psi_x(x_0,L)$. The derivative of $x\mapsto x-J_0^{-1}\Psi(x,\widehat L)$ has norm at most $1/2$ by (61) and the line integral of the second derivative. Its shift at $x_0$ is at most $r_0/8$. It maps the ball to itself, successive differences decrease geometrically and the limit is its unique fixed point. Summing the differences from $x_0$ gives the first bound in (62), at most $r_0/4$. Throughout the ball the measured Jacobian has gain at least $\sigma/2$ by the triangle inequality. Taylor expansion from a Newton iterate to $x_*$ gives a remainder at most $D e_j^2/2$, proving (62). Initially $e_0\le3r_0/4$; the estimates keep every iterate in the ball and give quadratic convergence. The projector bound follows by integration of the first derivative.

Every finite unrolling from a fixed initialization is real differentiable where its divisions are nonsingular. The zero itself is differentiable: applying the $1/2$ fixed-point comparison at two nearby data sets bounds the change in the zero by $2 C_0$ times the data change divided by $\sigma$. Expand its two equations to first order, use this Lipschitz bound in the remainder and invert the measured Jacobian. The derivative on a data direction $E$ is $-\Psi_x(x_*,\widehat L)^{-1}\Psi(x_*,E)$. A zero of the selected rows need not fit the discarded rows on noisy input. The chart is an error-controlled estimator about its center, not an exact inverse for arbitrary rank changes. $\square$

For $B=O(F)$ supplied moments or an equal number of tuples formed across aligned repeats, the FFT and moment computation of I5 followed by a fixed number of these steps and application to the data costs $O(N\log(2N))$. The estimate does not include blind enumeration of all fourth tuples. Regularity, a branch and an initialization radius are real hypotheses. At the double root of (58) no chart can have the asserted differentiable exact-inverse property on all nearby compatible identifiable lists.

#### A frozen sparse inverse that is exact across nearby rank changes

There is a useful alternative to the anchor substitution when one requires a genuine local inverse on **all** nearby compatible parameter points. It trades quadratic iteration for geometric iteration. Keep the other chosen equations but replace every (60) by two real equations from
$$
\ell\,(T_f L-L T_g^*)e_j=0,\qquad
\ell=(-a_2,a_1)/\|a\|,
\tag{63}
$$
where $a=L_{fg}e_j$ is the chosen **center** column and $L$ in the residual is the variable data block. The row $\ell$ is frozen; it annihilates the entire rank-one image at the center. This equation is now a true linear combination of original residuals even for a measured block of rank two.

At the center the differential in the parameters is $\ell\,\dot T_f a$. By anticommutation $\dot T_f a$ lies on the opposite eigenline, of finite slope $z'$. Thus the differential equals $\ell(1,z')^\top$ times the differential of (60), with nonzero multiplier because the lines are distinct. Hence the **center** Jacobian has exactly the same triangular row structure and is nonsingular. In particular it still uses just one root variable and the common increment per anchor. At a perturbed list the actual Jacobian could couple many roots; directly refactoring that matrix would not justify the same linear-work claim.

Write $\Psi$ now for the new selected rows, recomputing $J_0,\sigma$ at their center. The bounds with $C_j$ are unchanged since $\|\ell\|=1$. Use the iteration
$$
x^{(k+1)}=x^{(k)}-J_0^{-1}\Psi(x^{(k)},\widehat L)
\tag{64}
$$
starting at $x_0$. Only the fixed sparse elimination is required, with $O(F+B)$ cost per step. The contraction proof of (62) gives the same bias bound and
$$
\|x^{(k)}-x_*\|\le 2^{-k}\,\frac{2C_0\delta}{\sigma}
$$
under (61). The finite unrollings and the nearby zero are differentiable by the same argument as above. Any exact physical tuple in this ball at a nearby list solves all the chosen rows, so equals that zero, without a condition that weak contacts stay weak. This proves the local inverse assertion. No uniform statement over changes of root chart, vanishing column slopes, uncontrolled line angles or the singular examples of I12 follows.

#### An identifiable regular center can still have escaping solutions

The parameter neighborhood in I13 and the bounded-candidate qualification in I12 matter even if the differential is injective. In particular, the full data-space inverse on the set of identifiable lists need not even be continuous at a regular list. Here is an example using only off-diagonal CAFs.

Place (55) on vertices $2,3,4$ so that $t=1,b_2=1$ after ordering. For $0\le h<1$ add
$$
L_{01}(h)=\begin{pmatrix}1&h-h^2/2\\1&1\end{pmatrix},
\qquad L_{02}(h)=h\binom{-ih}{1-i}(1,\ 1+i).
\tag{64a}
$$
Write $u=h-h^2/2$. This first link is invertible. Comparing the first diagonal of $L_{01}^{-1} T_0 L_{01}$ to $-i$ gives $b_0-2u/b_0=-2i$. At $h=0$ there is just the one nonzero solution $-2i$; in (53) the upper off-diagonal is fixed and the lower one is determined linearly by (51). The component (55) fixes $t$ regularly, so I13 applies. For positive $h$ the two roots are $-ih,-i(2-h)$. Since $(1,1-i)^\top$ is the plus line at vertex 2, the rank-one bridge requires $(-ih,1-i)^\top$ to lie on the plus line at vertex 0, forcing $b_0=-ih$. This choice solves the first link, with the second vertex determined by similarity and adjoint as in (58). It satisfies all constraints. All lists are thus realizable and identifiable by H6 and I11.

The lists converge to the regular center, but the lower off-diagonal $2i/h$ diverges, also after any global sign change in magnitude. The measured solution selected by a local chart near the center stays bounded; it cannot fit the full perturbed population. This is a reason to output or check the residual on **all** blocks even after the selected equations have converged. A small nonzero residual alone cannot exclude an escaping exact solution. Neither example requires a small-overlap limit or constructs arbitrarily large source power at a fixed power calibration: the powers here are unobserved and unconstrained.
