## Theorem II-C. A positivity test and the local price of revising an optimal experiment

How does an old optimal archive begin to lose feasibility as a protected revision becomes harder? A zero threshold, a positive threshold and the rate of departure from zero are three different questions. They can be distinguished by tests on the same posterior menu, before any particular bank construction. In this chapter the costs are per symbol.

### GE5. The old optimal face, and an exact positive-cushion criterion

Use a nonempty compact metric menu $\Omega$ of local strategies, with continuous posterior $x(\omega)$ and cost $C(\omega)=D(x(\omega)\Vert\pi)$ as in GE2. The prior is strictly positive. Include an independent set of posterior-mean equations in the old specifications. In general these specifications on a probability mixture $\mu$ are
$$
 E_\mu h=0,\qquad E_\mu d\le0 ,
$$
for finite vectors of continuous functions. They include protected tasks and any conditions on the proportions of actions, centered at their targets. Assume feasibility. Each menu entry includes the actual permitted experiments, prices, reports, stopping and protection. It carries a further continuous **achievable** benefit $b_\rho(\omega)$ for revision at radius $\rho$. Choose its maximum over admissible responses when that is the specification, or include the responses in the menu. The old service can ignore this benefit. Requiring one editor for all questions must already be encoded; an arbitrary unmodeled cross-label coupling would invalidate this formulation. For example ED1's realizable response disk with pointwise protection gives $b_\rho=h_\lambda(m)$ for a sign posterior of magnitude $m$, $\lambda=\min(1,\rho\sigma)$, and a posterior experiment gives its conditional expectation.

Let $\mathcal P$ be the old feasible mixtures, $R_0$ their minimum mean $C$, and define
$$
 \Psi(\rho)=\max_{\mu\in\mathcal P:E_\mu C=R_0}E_\mu b_\rho,\qquad
 H_\rho(v)=\max_{\mu\in\mathcal P}\{v E_\mu b_\rho-(E_\mu C-R_0)\}.
$$
For a benefit threshold $B$ the least increment and the zero-increment test are
$$
 \boxed{\begin{aligned}
 E_{\min}(\rho,B)
 &=\min_{\mu\in\mathcal P:E_\mu b_\rho\ge B} E_\mu C-R_0
   =\sup_{v\ge0}\{vB-H_\rho(v)\},\\
 E_{\min}(\rho,B)=0 &\quad\Longleftrightarrow\quad B\le\Psi(\rho),\\
 \Psi(\rho)&=\lim_{v\downarrow0} H_\rho(v)/v .
 \end{aligned}}\tag{GE5}
$$
The minimum over an empty set is infinite. If $b_\rho$ increases with $\rho$, the zero-price set is an upper interval; joint continuity makes it relatively closed. When GE2–GE4 give the coding match for both frontiers, GE5 is an **operational** label-rate statement. In particular this holds with a private kernel and full-support optimizing mixtures. If not, GE5 concerns the variational relaxation; a cardinality restriction can be stronger. Adding independent primary banks in GE2's joint setting changes both unrestricted intercepts by the same $r_{\rm pair}$, leaving the difference unchanged. At finite reads the four-KL lower cost is still additional.

**Proof.** Work with the compact convex hull of $(h,d,C,b_\rho)$ using M2. Intersect with the old specifications and project to benefit and excess rate. This compact convex set proves attainment, a finite support bound of $\dim h+\dim d+3$, and the zero criterion. Extend it towards lower benefit and higher rate. For any point $(B,r)$ below the lower boundary at $B$ separate strictly, with nonnegative benefit price and nonnegative rate coefficient by the two free directions. When $B$ is feasible the rate coefficient must be positive, so normalization gives $r<vB-H_\rho(v)$. Let $r$ increase to the boundary; weak duality follows by testing feasible pairs. For infeasible $B$, $v(B-\max_{\mathcal P}E b_\rho)\to\infty$ is a lower bound. A maximizing old optimum gives $H_\rho(v)\ge v\Psi(\rho)$. Maximizers at $v\downarrow0$ have excess cost $O(v)$ since the benefits are bounded. Their limit moment vectors belong to the old optimal set and their benefits bound $H_\rho(v)/v$ from above. This proves the last identity. Uniform continuity in $\rho$ locally on a compact interval gives continuity of $\Psi$ when claimed. $\square$

### GE6. A linear versus quadratic law, and its geometric coefficient

Here is a regular-contact theorem for GE5. The hypotheses are local and verifiable from a dual price and a finite list of actions. The benefit need not be measured in nats. For notation write $a=(h,d_{\rm act})$ for all equalities and a chosen set of active old inequalities, and $\nu$ for corresponding prices, unrestricted on $h$ and **strictly positive** on $d_{\rm act}$. Assume:

1. $\ell=C-R_0+\nu\cdot a\ge0$ on $\Omega$, with precisely $k$ zeros $\omega_i$. Positive weights $w_i$ with $\sum w_i=1,\sum w_i a_i=0$, $a_i=a(\omega_i)$, meet all other inequalities strictly. The columns $(1,a_i)$ are independent.
2. Use separate relatively open charts about the zeros with coordinates $y\in\mathbb R^{d_i}$ centered at zero, containing an open ball there. A singleton chart ($d_i=0$) is permitted. The functions $C,a$ are twice continuously differentiable there and $H_i=\nabla^2\ell_i(0)$ is positive definite on each nonzero chart. The benefit is continuously differentiable there. Subscripts on functions indicate their chart.
3. For infinitesimal weight changes $p_i$ and displacements $u_i$, assume the linear map
$$
 \mathsf A(p,u)=
 \left(\sum_i p_i,\ \sum_i[p_i a_i+w_i Da_i(0)u_i]\right)
$$
is onto. Write $\mathcal T=\ker\mathsf A$,
$$
 Q(p,u)=\sum_i w_i u_i^\top H_i u_i,\qquad
 g_\rho(p,u)=\sum_i[p_i b_{\rho,i}(0)+w_i Db_{\rho,i}(0)u_i],
 \qquad
 \mathcal C_\rho=\max_{h'\in\mathcal T:Q(h')\le1}g_\rho(h')^2 .
$$
In these formulas $Da_i$ differentiates the chart function, not just its value at the contact. The quadratic form is positive definite on $\mathcal T$: if all displacements vanish, independence forces all $p_i=0$. Thus the maximum is finite, computable from a restricted positive matrix. The only old optimum is the stated law by nonnegativity of $\ell$, positive prices and independence. In particular $\Psi(\rho)=\sum w_i b_{\rho,i}(0)$.

If $\mathcal C_\rho>0$, then as $t\downarrow0$,
$$
 \boxed{\quad E_{\min}(\rho,\Psi(\rho)+t)
      =\frac{t^2}{2\mathcal C_\rho}+o(t^2).\quad} \tag{GE6}
$$
This result also holds along $\rho\to\rho_0$ with denominator $\mathcal C_{\rho_0}>0$, if the benefits are jointly continuous on the compact menu near $\rho_0$ and the chart derivatives jointly continuous near the contacts. The old constraints and contacts are fixed. Thus a deficit of order $|\rho-\rho_0|^j$ in achievable benefit can have a price of order $|\rho-\rho_0|^{2j}$.

**Upper bound.** Take $h'\in\mathcal T$ with $Q=1$ and positive $g=\sqrt{\mathcal C_\rho}$ (at the limiting radius if it moves). Move the contact weights and points by $\epsilon h'$ and correct by $O(\epsilon^2)$ to keep mass and mean $a$ exact. Explicitly write $F$ for the deviations of mass and these means as a function of weight and coordinate changes, $F(0)=0$, and take a right inverse $L$ of $\mathsf A$. Solve for a vector $z$ by iteration of
$$
 z\ \longmapsto\ z-F(\epsilon h'+Lz).
$$
The derivative in $z$ has norm below $1/2$ on a small ball by continuity; the image of zero is $O(\epsilon^2)$ by the tangent equation. The ball of twice this latter bound is invariant, and successive differences shrink geometrically, giving the solution. Weights remain positive and the other inequalities remain strict. Since $D\ell_i(0)=0$, the excess cost is $\epsilon^2/2+o(\epsilon^2)$ and the benefit increase is $\epsilon g+o(\epsilon)$. Taking $\epsilon=(1+\eta)t/g$ and then $\eta\downarrow0$ proves the upper bound also in the moving regime.

**Lower bound for all mixtures.** Take any sequence of feasible mixtures with $t\downarrow0$ and excess cost $s=O(t^2)$; it suffices to consider such sequences by the upper bound. The identity
$$
 s=E\ell+\sum_{\rm act}\nu_j(-E d_j)
$$
gives $E\ell=O(t^2)$ and $E a=O(t^2)$. Fix disjoint small open balls in the charts with compact closures therein. Mass outside is $O(t^2)$ by compactness and the strict zero set. The integral of $|y|^2$ inside is $O(t^2)$ by the Hessians. Let $w_i'$ be the masses in these balls and $v_i$ the **unnormalized** first moments of $y$ there. They satisfy $v_i=O(t)$ by Cauchy–Schwarz. Expanding $a$ to first order and using column independence yields $p_i=w_i'-w_i=O(t)$, then
$$
 \mathsf A(p,(v_i/w_i)_i)=O(t^2).
$$
The benefit excess is $g_\rho(p,(v_i/w_i)_i)+o(t)$. To see this last remainder with only continuous derivatives, in a smaller fixed ball the error is bounded by an arbitrarily small constant times $|y|$; outside the smaller balls the mass is $O(t^2)$ with a constant depending on them. The same argument is uniform at the moving radius.

Pass to a convergent subsequence of $(p,v_i/w_i)/t$ with limit $h'\in\mathcal T$. Its limiting benefit derivative is at least one. Shrinking any of the fixed balls does not change the limit, since the discarded annuli have mass $O(t^2)$. On sufficiently small balls $\ell_i(y)\ge(1-\eta)y^\top H_i y/2$. Jensen there gives
$$
 \liminf s/t^2\ge (1-\eta)Q(h')/2
 \ge (1-\eta)/(2\mathcal C_{\rho_0})
$$
in the moving case and likewise at fixed $\rho$. Apply the argument on a subsequence attaining the lower limit, then let $\eta\downarrow0$. In particular a tiny amount of arbitrary new off-contact strategies cannot lower the quadratic coefficient. $\square$


**GE6a (the zero-tangent case).** At fixed radius let $\mathcal C_\rho=0$ and assume the chart benefits have first-order Taylor remainder $O(|y|^2)$. Either no improvement at all is feasible, or with
$$
 L_*=\sup_{\mu\in\mathcal P:E_\mu C>R_0}
       \frac{E_\mu b_\rho-\Psi(\rho)}{E_\mu C-R_0}
$$
we have $0<L_*<\infty$ and
$$
 E_{\min}(\rho,\Psi(\rho)+t)\ \sim\ t/L_*.
 \tag{GE6a}
$$
Indeed $g_\rho$ annihilates $\ker\mathsf A$, so it is a linear functional of $\mathsf A$. Comparing weight and displacement coefficients gives $b_{\rho,i}(0)=b_0+v\cdot a_i$ and $Db_{\rho,i}(0)=v\cdot Da_i(0)$ for the same $b_0,v$ at all contacts. Averaging gives $b_0=\Psi(\rho)$. The absolute residual $|b_\rho-b_0-v\cdot a|$ is bounded by a constant times $\ell$ near the contacts by the Taylor remainders and globally by compactness off them. On feasible mixtures $|E a|$ is bounded by a constant times excess cost by the positive old prices. This proves finiteness. A single better mixture gives positive slope. The definition gives the lower bound, and mixing the old optimum with any better mixture in precisely the proportion required for gain $t$ gives the upper bound by taking slopes approaching $L_*$. Neither this case nor GE6 claims a dichotomy for degenerate contacts or actions at nonsmooth boundaries without the stated hypotheses. $\square$

### GE7. A one-sided protected correction changes the exponent

Let a fair sign have a delayed classification task with mean error at most $(1-r)/2$, $0<r<1$. Its signed posterior mean is $m\in[-1,1]$. Take the GE2 menu with $C=\Phi(m)$, $E m=0$, $E(r-|m|)\le0$. Add an immutable old vote and a scalar response, initially zero, to predict the same sign in squared loss. Improvement relative to the initial score is the benefit. The action is a per-record table with maximum radius $\lambda$, $0<\lambda\le1$. The old optimum has masses $1/2$ at $\pm r$ and rate $\Phi(r)$ by strict convexity in $|m|$. Both atoms have full support.

* With the usual symmetric interval, benefit is $h_\lambda(|m|)$. Requiring benefit $B$ near and above $h_\lambda(r)$ costs exactly $\Phi(h_\lambda^{-1}(B))-\Phi(r)$: by Jensen applied first to the concave $y\mapsto h_\lambda(\sqrt y)$ and then to the convex $y\mapsto\Phi(\sqrt y)$, $E m^2\ge h_\lambda^{-1}(B)^2$ and $E C\ge\Phi(\sqrt{E m^2})$. Equal masses at the two opposite larger amplitudes attain it. This is linear to first order in $B-h_\lambda(r)$.
* Suppose the protected response cone permits only $[0,\lambda]$, for example because a preserved zero coordinate may not decrease. The optimal response now clips $m$ on that interval and $b_\lambda(m)=h_\lambda(m_+)$. Hence $\Psi(\lambda)=h_\lambda(r)/2$. The old price is $\Phi'(r)>0$ on the error constraint and zero on the mean. In the charts of the **magnitudes** at $+r,-r$ the Hessians are $\Phi''(r)$, the mass and mean columns are independent and the old constraints have full row rank (vary total mass, relative mass and common magnitude). The tangent displacements are $u,-u$ and the weight changes $-u/(2r),u/(2r)$, so
$$
 Q=\Phi''(r)u^2,\qquad
 g_\lambda=\tfrac12[h_\lambda'(r)-h_\lambda(r)/r]u
            =\frac{\min(r,\lambda)^2}{2r}\,u .
$$
The benefit and derivative are continuous even through $\lambda=r$. For the fixed request $B=r^2/2$ this gives
$$
 \boxed{\quad
 E_{\min}(\lambda,r^2/2)
 \ \sim\ \frac{(r-\lambda)^4}{2r^2(1-r^2)}
 \quad (\lambda\uparrow r),\qquad
 E_{\min}=0\quad(\lambda\ge r).
 \quad}\tag{GE7}
$$
In fact the benefit deficit is $(r-\lambda)^2/2$ from below and GE6 applies. With the **symmetric** interval at its own contact $B=r^2$, the corresponding price is instead asymptotic to $\Phi'(r)(r-\lambda)^2/(2r)$ by the exact formula above.

These rates are operational asymptotic increments, taking blocklength to infinity first. Use GE1 for the converse and GE4 for the old code and the finitely many moving full-support atoms in GE6's upper proof (or the symmetric pair). No coding theorem with a uniform finite-length error at a moving radius is invoked by this comparison. The next application will give a different, genuinely joint quartic law with a deterministic finite-length construction and a two-sided edit disk.


**GE7a (a closed form for the one-sided price).** At $B=r^2/2$ and $\lambda<r$ sufficiently close to $r$, no search over mixtures is needed. Put
$$
 p=\frac{\lambda^2}{2\lambda-r},\quad
 q=\frac{rp}{2p-r},\quad v=\frac{r}{2p}.
$$
Then
$$
 E_{\min}(\lambda,B)=v\Phi(p)+(1-v)\Phi(q)-\Phi(r). \tag{GE7a}
$$
Here $0<q<r<p<1$ and $p>\lambda$. Use posteriors $p,-q$ in signed-mean coordinates with weights $v,1-v$. Indeed $vp=(1-v)q=r/2$ and $v(2\lambda p-\lambda^2)=B$. For a converse minimize $\Phi(m)-\alpha |m|-\chi h_\lambda(m_+)+\nu m$ on both half intervals, where
$$
 J(t)=t\Phi'(t)-\Phi(t),\quad
 \chi=\frac{J(p)-J(q)}{\lambda^2},\quad
 \alpha=\frac{\Phi'(p)+\Phi'(q)-2\lambda\chi}{2},\quad
 \nu=\Phi'(q)-\alpha .
$$
Since $J'(t)=t\Phi''(t)>0$ for positive $t$, $\chi>0$ and tends to zero at contact. Thus $\alpha>0$ and both half-interval objectives are strictly convex. The derivatives vanish at the two indicated posteriors and both minimum values are $-J(q)$. Integration proves GE7a. Also $p-r=(r-\lambda)^2/(2\lambda-r)$, directly explaining why a nonzero benefit change at second order can produce a fourth-order rate. The use of the letter $p$ for a signed amplitude here is local.

### GE8. Exact phase diagram for the entire GE7a problem

We keep the GE7 one-sided interval and the fixed request $B=r^2/2$. Put
$$
 \lambda_0=1-\sqrt{1-r^2},\qquad
 \lambda_1=1-\sqrt{1-r},\qquad
 L(p,q)=\frac{2[J(p)-J(q)]}{\Phi'(p)+\Phi'(q)},
 \quad J(t)=-\tfrac12\ln(1-t^2).
$$
Here $0<\lambda_0<\lambda_1<r$, and $J$ is the same function as in GE7a. For $\lambda_1<\lambda<r$ use
$$
 p_0=\lambda^2/(2\lambda-r),\qquad q_0=r p_0/(2p_0-r).
$$
There is a unique $\lambda_c\in(\lambda_1,r)$ solving $L(p_0,q_0)=\lambda_c$ at that radius. The optimal **total** label rate $R$ (subtract $\Phi(r)$ to get the increment) is as follows:

* $\lambda<\lambda_0$: infeasible. At equality $R=\ln2$. For $\lambda\ge r$, $R=\Phi(r)$.
* For $\lambda_c\le\lambda<r$, put $(p,q)=(p_0,q_0)$.
* For $\lambda_0<\lambda<\lambda_c$, take the unique root with
$$
 \frac{r^2+\lambda^2}{2\lambda}<p<1,\qquad
 q=\frac{B p}{2\lambda p-\lambda^2-B},\qquad L(p,q)=\lambda .
$$
In the last two cases $R=[q\Phi(p)+p\Phi(q)]/(p+q)$. The optimal signed-mean law is supported on $p,-q$. The old posterior Bayes reliability inequality has slack precisely in the low-radius interior branch and at the feasible endpoint $\lambda=\lambda_0$ for this optimum.

**Proof.** For every posterior mean $m$, $h_\lambda(m_+)\le h_\lambda(1)m_+$ and $E m_+\le1/2$. Thus feasibility is equivalent to $h_\lambda(1)\ge r^2$ by perfect revelation, and equality forces $|m|=1$ a.s. For $\lambda\ge r$ use the old optimum.

For $0<q<p<1$ write $P=\Phi'(p), Q=\Phi'(q)$. Then
$$
 L(p,q)=\frac{2\int_Q^P \tanh v\,dv}{P+Q}.
$$
It increases strictly in $p$ and decreases strictly in $q$ since the upper-end value times $P+Q$ exceeds the integral and the lower-end value is positive. With $q$ fixed in $(0,1)$ the limit as $p\uparrow1$ is 2. As $\lambda$ rises from $\lambda_1$ to $r$, $p_0$ decreases from 1 to $r$, $q_0$ increases from $r/(2-r)$ to $r$ and $L(p_0,q_0)$ goes from 2 to zero. This proves existence and uniqueness of the transition.

For $\lambda_0<\lambda<r$ put $p_d=(r^2+\lambda^2)/(2\lambda)$, so $r<p_d<1$ and $h_\lambda(p_d)=r^2$. On $p_d\le p\le1$ the stated formula $q=q_\lambda(p)$ decreases strictly from $p_d$ to a positive number below one. Thus $L(p,q_\lambda(p))$ varies from zero to 2. The solution at $\lambda<\lambda_c$ has $p>q$ and $p>\lambda$. Give mass $q/(p+q)$ to $p$, the rest to $-q$. Its edit benefit is exactly $B$. Its reliability $2Bp/h_\lambda(p)$ is strictly greater than $r$: for $\lambda\le\lambda_1$, $h_\lambda(p)/p<h_\lambda(1)\le r$. For $\lambda_1<\lambda<\lambda_c$ note $h_\lambda(p_0)=rp_0>r^2$ and $q_\lambda(p_0)=q_0$. Since $L(p_0,q_0)>\lambda$, the root is below $p_0$ and again $h_\lambda(p)/p<r$. At $\lambda\ge\lambda_c$ in the remaining branch, the GE7a split meets both targets with equality.

For optimality use the same multipliers as GE7a. In both branches $\chi>0$ and
$$
 \alpha=\tfrac12[\Phi'(p)+\Phi'(q)](1-L(p,q)/\lambda)\ge0.
$$
The price $\alpha$ vanishes whenever the old constraint is slack. The negative half has a strictly convex objective with minimum at $-q$. The positive half has derivative zero at $p$ and equal value $-J(q)<0$ there. Even if $\chi>1/2$, this remains the unique minimum: on $[0,\lambda]$ the second derivative $\Phi''-2\chi$ is increasing, and above $\lambda$ the derivative of the objective is strictly increasing with zero at $p>\lambda$. Thus it decreases then increases in derivative (possibly just increases); the only competing minimum is at 0, worth zero. This checks global support without incorrectly extending strict convexity to very small radii. Integration proves the formula. The limiting coding statement follows from GE4 at the two full-support posteriors and from exact storage at the endpoint. $\square$

### GE9. A sharp finite correction for GE7a, with no private coins

Let $r\in(0,1)$ be fixed and $\lambda$ range over **any compact subset of $(\lambda_0,1]$**. Let $N_n^*$ be the minimum label count for the GE7 one-sided problem at $B=r^2/2$ on iid fair signs, blocklength $n$, uniform independent query, pointwise edit bound and mean performance constraints. There is no auxiliary observation. The following law holds uniformly, even as $\lambda$ crosses $\lambda_c$ or $r$:
$$
 \boxed{\qquad \ln N_n^*=nR+\tfrac12\ln n+O(1).\qquad}\tag{GE9}
$$
Here $R$ is the total rate of GE8. The lower bound admits stochastic encoders and public tapes; the upper bound uses just deterministic encoding. It is not valid at $\lambda_0$, where the exact count is $2^n$. Near $r$ this yields a joint finite-length and moving-radius expansion using GE7a or GE7, not just an iterated coding limit.

**Uniformity.** Use $p=q=r,\chi=\nu=0,\alpha=\Phi'(r)$ at $\lambda\ge r$. Elsewhere take GE8's solution. The roots vary continuously by strict monotonicity and the defining equations: on the inactive branch the denominator of $q_\lambda$ is at least $B$, the diagonal and the $p=1$ limit exclude endpoint escape in the open interval, and the two branches agree at $\lambda_c$. Thus $p,q$ are bounded away from 0 and 1, the weights are bounded away from zero, all prices are bounded, and $J(q)$ is bounded below by a positive constant.

**Converse.** Fix the public tape. Given a label, denote the command at position $i$ by vote $a_i=\pm1$ and edit $b_i\in[0,\lambda]$. One may optimize both conditionally and deterministically, because these two reports do not compete for another resource. For the sign word $X$ set
$$
 S=\sum_i[t_i X_i-\chi b_i^2],\qquad
 t_i=\alpha a_i+2\chi b_i-\nu,\qquad \mu=\alpha r+\chi B.
$$
The unconditional expected score of the executed commands, averaged over the tape, is at least $n\mu$ by the reliability and edit specifications and the fair prior. From the two supporting contacts,
$$
 \mu-J(q)=R,\qquad \ln\cosh t_i-\chi b_i^2\le J(q).
$$
Indeed $\ln\cosh t=\max_{|m|\le1}(tm-\Phi(m))$ by differentiation, and $a_i m\le|m|,\ 2b_i m-b_i^2\le h_\lambda(m_+)$. The contact equality for $R$ follows by complementarity, including the branch with slack.

Under the uniform word law tilt by $e^S/E e^S$ for this **fixed command vector**. There are constants $c,C>0$ such that for every real $x$,
$$
            \Pr(S\ge x)\le C n^{-1/2} e^{nJ(q)-x}.
$$
To see this, choose $c$ so small that $c^2/2\le J(q)/2$ uniformly. If fewer than $n/2$ coefficients have $|t_i|\ge c$, the log-moment bound gains at least $nJ(q)/4$ by $\ln\cosh t\le t^2/2$, which suffices. Otherwise under the tilt these independent signs still have both probabilities bounded below by some $\epsilon>0$ because the coefficients are bounded. Flip their orientations if needed. Each such sign is a mixture of an independent fair sign with probability $2\epsilon$ and a residual sign otherwise. Except on probability $O(1/n)$ by the variance bound, there are at least $\epsilon n/2$ active fair signs. Condition on their indices and all other signs. In any half-open interval of length $c$, their possible plus sets form an antichain since adding a plus increases the score by at least $2c$. With $l$ active signs this has probability at most $\binom l{\lfloor l/2\rfloor}/2^l=O(1/\sqrt l)$: a uniform random ordering's chain meets at most one such set and hits each prescribed size-$j$ set with probability $1/\binom lj$. The central mass for $l=2m$ is $\prod_{j=1}^m(1-1/(2j))\le1/\sqrt{m+1}$, and the odd case is no larger. Undo the tilt on the successive intervals $[x+kc,x+(k+1)c)$, $k\ge0$, and sum the geometric weights. This proves the tail bound.

No encoder can score above the maximum over its $N$ label vectors. Union bound on that maximum, integrate its excess over $n\mu-1$ and average over the tape. This gives
$$
 n\mu\le n\mu-1+C e\,N n^{-1/2}e^{-nR},
$$
as required. No independence between the scores of different labels is used.

**Upper bound: two strips of opposite error.** The old and new constraints need not have the same units, and controlling only their priced sum is insufficient here. Use the two contact commands: predict the sign of the contact, and on its positive branch edit by $\min(p,\lambda)$, otherwise by zero. With $v=q/(p+q)$ the forward probabilities of the positive command at source $+1,-1$ are
$$
     a=v(1+p),\qquad b=v(1-p).
$$
Both and their complements are bounded away from zero. Let $D_+,D_-$ denote the KL of these two Bernoulli rows from $\operatorname{Bern}(v)$. Then $R=(D_++D_-)/2$. For a fixed input word with $j$ positive signs and a command sequence, let $e,d$ count the positive commands on the positive and negative source positions respectively. Under the forward product law they are independent binomials. The log density from the iid command law of marginal $v$ is
$$
 \imath=jD_++(n-j)D_-+c_+(e-ja)+c_-(d-(n-j)b),\quad
 c_+=\ln\frac{1+p}{1-q}>0,\qquad c_-=\ln\frac{1-p}{1+q}<0.
$$
These coefficients are uniformly bounded and $c_+$ is bounded below. Set
$$
 T=j-n/2,\quad d_0=(n-j)b,\quad e_0=ja-T(D_+-D_-)/c_+.
$$
Then $\imath=nR+c_+(e-e_0)+c_-(d-d_0)$ and the unconditional means of $e_0,d_0$ are $na/2,nb/2$.

Draw $\lceil \sqrt n\,e^{nR}\rceil$ iid command vectors with independent entries of positive probability $v$, the same list for the whole cube. For $|T|\le n^{2/3}$, $0\le g\le \lfloor n^{1/3}\rfloor$ integer and a fixed large constant $A$, set $l=A(1+T^2/n)+g$. Use two strips, one on each side of $d_0$, each containing all integers with $\sqrt n/8\le |d-d_0|\le\sqrt n/4$ on that side, setting
$$
 e=\left\lfloor e_0+\frac{-l-c_-(d-d_0)}{c_+}\right\rfloor .
$$
These counts are admissible for large $n$. Every pair has $nR-l-c_+<\imath\le nR-l$. Under the forward law the mass of **each** strip is at least
$$
 c n^{-1/2}\exp[-C(1+T^2/n+l^2/n)]
$$
for constants independent of $A$ (the threshold length may depend on $A$). In fact a binomial of length $m$ at count $i$ is a mode at parameter $i/m$ and has mass at least $1/(4\sqrt m)$ there by the variance bound in a radius-$\sqrt m$ interval. Changing to parameter $a$ multiplies mass by $e^{-mD(i/m\Vert a)}$, at least $\exp[-(i-ma)^2/(ma(1-a))]$ by $\ln x\le x-1$, and similarly for $b$. Here both lengths are at least $n/3$, deviations are $O(|T|+\sqrt n+l)$ and there are order $\sqrt n$ distinct pairs per strip. This proves the stated bound.

Undoing the density ratio now gives expected list occupancy per strip at least $c\exp[l-C(1+T^2/n+l^2/n)]$. First choose $A>2C$ and then take $n$ large, so $l^2/n=O_A(n^{-1/3})$ uniformly. Both strips are occupied except with probability at most $2\exp(-c' e^g)$ by independence over list entries. Use the first $g$ with both occupied; choose any one available vector from each strip. The successful $g$, set to zero on failure, has expectation $O(1)$ uniformly by summing the bounds for failure at each individual $g$; independence between strips or different $g$ is not needed. Failure for all $g$ has probability at most the bound at the last one. Also $\Pr(|T|>n^{2/3})\le2e^{-2n^{1/3}}$ by $E e^{sT}=\cosh(s/2)^n\le e^{ns^2/8}$ and optimization. Since $E T^2=n/4$, averaging over list and input gives a fixed list for which the mean of $1+l$ on success plus $n$ times the combined exceptional probability is $O(1)$. Use an arbitrary index on exceptions.

On all successful words choose between the two stored candidates **deterministically** in any fixed order over the input cube. If the cumulative deviation $d-d_0$ is positive choose the lower strip, otherwise the upper one. Absolute cumulative deviation stays at most $\sqrt n/4$. The word law is uniform, so the mean deviation on successes (without renormalization) is $O(\sqrt n\,2^{-n})$. Since $|c_+(e-e_0)+c_-(d-d_0)|\le l+c_+$ and exceptions contribute $O(1)$ to either mean, both $E d-nb/2$ and $E e-na/2$ are $O(1)$. Each total expected service score is linear in $n,j,e,d$ at the two commands, so both targets are missed by at most a fixed constant in **total**, not per-coordinate, units. Exact storage on a fixed number of reserved coordinates suffices: apply the list argument to the rest. It improves reliability by $1-r>0$ and benefit by $h_\lambda(1)/2-B>0$ per reserved coordinate uniformly on the specified compact set. The log label cost is $nR+\tfrac12\ln n+O(1)$. If desired use the true posterior for the final vote and edit separately; neither modification worsens its own constraint. There is no demand here that each label realize the ideal posterior exactly. This proves the sharp finite correction. $\square$

**A finite cushion relative to the old finite optimum.** The same proof with $p=q=r$, $\alpha=\Phi'(r)$, $\chi=\nu=0$ and no edit gives $\ln N_n^{\rm old}=n\Phi(r)+\tfrac12\ln n+O(1)$. Thus
$$
 \ln N_n^*-\ln N_n^{\rm old}=n[R-\Phi(r)]+O(1).
$$
In particular along $\lambda\uparrow r$ the additional total log-cardinality is asymptotic to $n(r-\lambda)^4/[2r^2(1-r^2)]$ if $n^{1/4}(r-\lambda)\to\infty$. If $n^{1/4}(r-\lambda)$ remains bounded, only a bounded additive overhead is needed; this does not prove it is exactly zero.

**Why compactness above the endpoint matters.** At $\lambda_n=\lambda_0+n^{-2}$ for large $n$, any feasible posterior has $r^2\le h_{\lambda_n}(1)E|m|$ by GE8, hence $(1-E|m|)/2\le 1/(r^2n^2)$. Concavity of binary entropy gives $nR(\lambda_n)\ge n\ln2-n h(1/(r^2 n^2))=n\ln2-O(\ln n/n)$. Since $\ln N_n^*\le n\ln2$, the half-log lower gap cannot have a uniform bounded remainder on the whole open range even if $\lambda_0$ itself is excluded.

**Interface with the primary bank theorem.** In GE2's independent joint setting, append these deterministic labels to FW5. For $(p_{\rm bank},q_{\rm bank})$ in the noncritical FW4 neighborhood, both endpoint requirements and a deployed error cap $q_{\rm bank}\le D_{\rm target}\le e_*-\gamma$, the joint optimum is $r_{\rm pair}+R+\Theta_\gamma(f_n(k))$ under the corresponding fixed bank cap, with constants also depending on $r$ and the specified compact set. The lower order uses GE1 and AR1K, not the half-logarithm just proved for the isolated sign word. Giving the editor an additional observation of the sign not simulable from the full bank and label, or controlling one global norm across hidden coordinates instead of the pointwise response interval, would be a different problem.
