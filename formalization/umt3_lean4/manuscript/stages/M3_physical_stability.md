### I12. Quantitative one-port stability and a sharp failure of differentiability

The geometry of I11 can turn a unique physical solution into a **double root**. A differentiable inverse at *every* identifiable population in this narrower model is impossible. Here are explicit stability bounds, regular cases and a realizable counterexample.

#### Stability for any bounded candidate

Let $L$ be an identifiable H6 list and $\|\widehat L-L\|\le\delta$ in stacked Frobenius norm. Take any trace-free candidate $\widehat T$ satisfying (50) at a common real parameter and $q(\widehat T_f)=1$, with $\|\widehat T\|\le M$ and $\|\mathcal A_{\widehat L}(\widehat T)\|\le r$. In particular an exact fit to a perturbed compatible list has $r=0$. Constants here are at the true population, not a data-only test. Projectors receive half the involution error after one common choice of order.

**Theorem I12.** At fixed $L,M$ the candidate is within $O_{L,M}(\sqrt{r+2M\delta})$ of the unique tuple up to global sign, for small residual and error. The bound improves to $O_{L,M}(r+2M\delta)$ at the regular points specified below. Here is an explicit recipe.

Restrict the real map $\mathcal A_L$ to trace-free tuples satisfying (50), with the common scalar read from the first matrix, not counted separately in the norm. Write $K$ for its kernel and $\sigma$ for its smallest **positive** singular value. Project $\widehat T$ orthogonally to $V\in K$. Put
$$
e=(r+2M\delta)/\sigma,\qquad a=(2M+e)e .
$$
If the restricted map is zero take $e=0$. By I6's perturbation bound and the singular basis, $\|\widehat T-V\|\le e$. At every root $o$, $|q(V_o)-1|\le a$, since $q(T)=\operatorname{tr}(T^2)/2$ and normalized trace of a matrix product is bounded by the product of Frobenius norms.

Let $s_0$ be the singleton magnitude squared in I11. If $s_0=0$, the linear projection of $K$ onto $t$ must be zero: otherwise every part admits all $t$ linearly and by (52)–(54) each part feasible at zero admits all sufficiently small positive $s$. Finiteness contradicts uniqueness. Thus $V$ already has parameter zero.

If $s_0>0$, orient $V,\widehat T$ together so that $t_V\ge0$. Use the **whole connected part** reductions (52)–(54), not the optional sparse shortcuts. All parts admit all $t$ linearly. Their interval intersection is $\{s_0\}$, so a closed positive lower bound and a finite upper bound at $s_0$ must be active (an equality counts as both). Each is of the form $c s\ge1$ or $c s\le1$ with $c=1/s_0$:

* In (52) a positive lower bound needs a nonpositive square sum and no surviving linear term in a null direction. An upper bound needs a nonnegative sum and no such term. A zero sum gives equality.
* In (53)–(54) only a dimension-zero projection can impose a positive endpoint. Then $c=\beta\gamma-1$ is real positive.

The other interval types cannot impose these endpoints. At $V$ the same two inequalities hold with additive error at most $a$ since only the root quadratics were normalized approximately. Hence
$$
|t_V^2-s_0|\le s_0 a,\qquad |t_V-\sqrt{s_0}|\le\sqrt{s_0}a .
$$
Choose any $D\in K$ with parameter one and add $(\sqrt{s_0}-t_V)D$ to $V$ to obtain $U\in K$ at the exact parameter. For the zero case just set $U=V$. Thus
$$
\|\widehat T-U\|\le E,\quad |q(U_o)-1|\le A,\qquad
E=e+\sqrt{s_0}a\|D\|,\quad A=(2M+E)E ,
\tag{56}
$$
omitting the term with $D$ at zero.

Use each part's coordinates from I11 at fixed $\sqrt{s_0}$. Let $B_j$ denote the operator norm of the lifting map on coordinate **differences** back to the tuple on part $j$, after the indicated linear changes, using Euclidean norms on the real or complex variables. Affine shifts cancel. For each part set $d_j$ as follows.

* At $s_0=0$ there is only one connected part. In the real case (52) must have just one variable and $h_1>0$; in the bipartite case (54) must have $vw\ne0$ and no extra lift kernel. In either case the equation is $\lambda z^2=1$. Take $d_j=A/\sqrt{|\lambda|}$ after choosing the closer sign: the larger distance to the opposite roots is at least $1/\sqrt{|\lambda|}$ by their separation.
* At $s_0>0$ every part has a **single** solution at this parameter. With no free coordinates set $d_j=0$. The only other unique real possibilities of (52) are a single linear equation $\lambda z=\nu$ with $\lambda\ne0$, or a definite square sum with zero right-hand side and no unused variables. In the linear case take $d_j=A/|\lambda|$. For the definite case take $d_j=\sqrt{A/\min |h_i|}$.
* The remaining unique bipartite possibilities of (54) have no extra lift kernel. For a linear equation take the same linear bound. For a double root $z_0$ take $d_j=\sqrt{A/|vw|}$ since the polynomial equals $vw(z-z_0)^2$.

All these estimates follow by applying the scalar inequalities with residual at most $A$ to $U$. Thus for a true normalized tuple $T$,
$$
\boxed{\displaystyle
\min_{\pm}\|\widehat T\mp T\|\le
E+\left(\sum_j B_j^2 d_j^2\right)^{1/2}.}
\tag{57}
$$
For no free coordinates the corresponding term is zero. In the zero case choose order at the single part; in the positive case the parameter fixes the common choice. For $e\le1$ one has $E\le C e$ with $C=1+(2M+1)\sqrt{s_0}\|D\|$ and $A\le (2M+C)C e$, with the same omission at zero. This proves both orders with explicit constants when the regular cases are defined by the absence of square-root steps. As in (37), multiply the projector error by the signal norm for its contribution to separation error and add the projected sensor-noise term. $\square$

#### A physical double root and the optimal Hölder power

Take three vertices and fix the global order by requiring $t>0$ when possible. At vertex 2 give a self fourth tensor with both coefficients nonzero and columns in the lines of
$$
T_2=\begin{pmatrix}i&1\\2&-i\end{pmatrix}.
$$
For instance use both coefficients one and the two columns $(1,\pm1-i)^\top$ in (27). By I2 this fixes $T_2$ up to exchange, hence $t=1$ in the chosen order. On the two other vertices give just
$$
L_{01}=\begin{pmatrix}1&h\\h&1\end{pmatrix},\qquad
h=\frac1{\sqrt2\cosh x},\qquad x\ge0.
$$
Also supply $L_{02}$ as specified below, zero at $x=0$. With $b$ the upper off-diagonal of $T_0$, the lower is $2/b$. From the first diagonal of $T_1^*=L_{01}^{-1}T_0 L_{01}$ one needs
$$
h(b-2/b)=-2i .
\tag{58}
$$
Indeed that diagonal is $(i(1+h^2)+h(b-2/b))/(1-h^2)$ and must be $-i$. Its two solutions are $b=-i\sqrt2 e^{\pm x}$. They coincide at zero, so the center is identifiable **despite disconnection**.

Take the solution $b(x)=-i\sqrt2 e^x$ and supply
$$
L_{02}(x)=x^2 a_0(x)a_2^*,\qquad
a_0(x)=\binom{1}{(1-i)/b(x)},\qquad a_2=\binom{1}{1-i}.
$$
For $x>0$ the prescribed plus eigenline at vertex 2 forces the plus eigenline $a_0(x)$ at vertex 0 by (48). Hence the solution is unique there too. The remaining involution at vertex 1 is given by the invertible link, has the required diagonal and squares to identity. All constraints are met. These are actual H6 populations, with the order-four zero-cycle contribution assumed clean. The finite-frame interpretation alone suffices; the periodic spectral version can use distinct positive representative frequencies differing by integer period harmonics, so all requested cycles are permitted.

The measured-list change is at most $C x^2$ for $0\le x\le1$, by the Taylor formula for $\cosh$ and boundedness of $a_0(x)$; it is also at least $x^2$ by the bridge. Yet the change of the upper off-diagonal in the first projector is $(e^x-1)/\sqrt2\ge x/\sqrt2$. The global reverse sign stays a fixed distance away at vertex 2. All tuple norms remain bounded on this path. Thus (57)'s square-root power cannot be increased in general, even on compatible identifiable lists. A differentiable map of measured entries returning the exact projector pair on every such list would be locally Lipschitz **relative to this center** by the definition of derivative, a contradiction. Nor can an algorithm hide this failure by returning the two noiseless contributions for every input: applying it at two fixed basis inputs would recover both projector columns. The obstruction is singular inverse geometry, not an FFT complexity lower bound.
