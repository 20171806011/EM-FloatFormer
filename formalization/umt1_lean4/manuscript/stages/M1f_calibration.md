## Theorem I-F. One price for every binary prior

The rule of RG5 may adjust the conversion to the **current posterior**. A common price manual cannot. We solve both orders of calibration at small diameter, and the common-price problem exactly at every diameter. Even when two prices have the same physical units, interchanging the infimum over price conversion and the supremum over prior can cost a strictly positive amount.

### PC1. The margin coordinate and the last information with no bit gain

Use binary error, the full posterior-domain experiment of RG4–5 at path log-likelihood diameter $B>0$, and predictable nonnegative prices. Write $\mathcal R_{p,B}(\lambda)$ for RG4's worst regret in decision units at prior $p$ and conversion $\lambda>0$. In particular the transfer retains the Bayes report for the decision loss. Define
$$
 \begin{aligned}
 L_B&=\sup_{0\le p\le1}\inf_{\lambda>0}\mathcal R_{p,B}(\lambda),\\
 U_B&=\inf_{\lambda>0}\sup_{0\le p\le1}\mathcal R_{p,B}(\lambda).
 \end{aligned} \tag{PC1}
$$
Reflect labels to take $p\le1/2$ and put $m=1-2p$. First take $B$ finite. Write $q=B/2$, $x=\tanh q$, $v=\operatorname{atanh}m$ for $m<1$, and
$$
 g(s)=\frac{\Phi(\tanh s)}{\tanh s}
     =s-\frac{\ln\cosh s}{\tanh s}\quad (s>0),\qquad g(0)=0 .
$$
The function $g$ is strictly increasing and strictly concave for $s>0$. Indeed $g'(s)=\ln\cosh(s)/\sinh^2 s$ is positive, with limit $1/2$ at zero. It decreases strictly because $2\ln\cosh s>\tanh^2 s$, as seen by differentiating the difference. In particular $0<g(s)<s/2$. The entropy identities use
$$
 \Phi(z)=z\operatorname{atanh}z+\tfrac12\ln(1-z^2),\qquad
 \max_{0\le z\le1}\{\gamma z-\Phi(z)\}=\ln\cosh\gamma
 \quad(\gamma\ge0),
$$
with the first identity inside $(-1,1)$ and the second maximized at $z=\tanh\gamma$ by differentiation.

Let $S_B(m)$ denote the **most information that can be acquired with zero decision gain**, and put $M_B=\max_{0\le m\le1}S_B(m)$. Then
$$
 S_B(m)=
 \begin{cases}
  m g(q+v)-\Phi(m),&0\le m\le x,\\
  \Phi(x)-\Phi(mx),&x\le m\le1 .
 \end{cases}
 \qquad
 M_B=\max_{0\le m\le x}\{m g(q+v)-\Phi(m)\}. \tag{PC1a}
$$
For $m<x$, set $a=1-2l=\tanh(q+v)$ and $b=2u-1=\tanh(q-v)$ with the notation of RG5. Substitution in $s_0$ gives the first formula. Also
$$
                \kappa=g(q+v)+g(q-v)\le2g(q).
$$
At $m\ge x$, the upper posterior endpoint is at most $1/2$. Every experiment stays in the old decision cell. Its maximum information is achieved by spreading to the interval endpoints. The endpoints are the posteriors of a binary symmetric observation of crossover $(1-x)/2$, since its two log-likelihood ratios are $\pm B$. That observation has output bias magnitude $mx$ and conditional bias magnitude $x$, proving the second formula, including the deterministic limit. At $m=x$ the two calculations coincide because the zero-gain chord uses both endpoints, the upper one exactly $1/2$. The second expression decreases on $[x,1]$.


**An optimizer simplification for RG5.** If $t_*>t_0$ then the folded-error branch is active and $t_*=p-(1+e^\kappa)^{-1}$. In particular the branch constrained by the upper endpoint can be optimal only at the kink. To prove it take $m<x$ and let $z=1-2y\ge b$ on the constrained branch of RG5, including a join. If $S'(t)\le\kappa$, use
$D(\mathrm{Ber}(u)\Vert\mathrm{Ber}(y))=\Phi(b)-\Phi(z)+(z+b)\Phi'(z)$ to get
$$
 \frac{\Phi(a)}a\ge\Phi'(z)+\frac{z\Phi'(z)-\Phi(z)}b
      \ge z+\frac{z^2}{2b}\ge\tfrac32 z .
$$
Here $z\Phi'(z)-\Phi(z)=-\ln(1-z^2)/2$. The positive series for $\Phi(a)/a^2$ increases to $\ln2<3/4$, by integrating the series of $\operatorname{atanh}a$ and taking the endpoint limit. Thus $a>2z$. But $a=\tanh(\operatorname{atanh} b+2\operatorname{atanh}m)\le b+2m$, so $m>z/2$. The information $S(t)$ plus $\Phi(m)$ is a convex combination of $\Phi(z)$ and $\Phi(b)$, at most $\Phi(z)<3z^2/4<m\Phi(a)/a$. This gives $S(t)<s_0$, as required. The case of a missing constrained branch needs no such calculation.

**A fixed positive margin.** Fix $0<p<1/2$, put $A_0=\ln((1-p)/p)$ and take $B\downarrow A_0$ from above. Then
$$
 \inf_{\lambda>0}\mathcal R_{p,B}(\lambda)
       \sim p(1-p)(B-A_0),\qquad
 \lambda_*(p,B)\sim\frac{B-A_0}{2\ln\cosh A_0}. \tag{PC1b}
$$
Indeed $b=\tanh((B-A_0)/2)$ tends to zero, $l\to l_c=p^2/(p^2+(1-p)^2)$ and $(p-l)/(u-l)\to2p(1-p)$. All positive gains are on the constrained branch. There $S'(t)\ge D(\mathrm{Ber}(u)\Vert\mathrm{Ber}(p))/b\to\infty$, while $\kappa$ stays bounded. Thus $t_*=t_0$ and $S(t_{\max})-S(t_0)=\kappa t_{\max}=O(b)$ implies $t_{\max}-t_0=O(b^2)$. The upper posterior mass $t_0/b$ tends to $2p(1-p)$, hence $y(t_0)\to l_c$. Directly $D(\mathrm{Ber}(1/2)\Vert\mathrm{Ber}(l_c))=\ln\cosh A_0$. Apply RG5a. The conversion tends to **zero** here, whereas it diverges at the fair bit when the diameter shrinks.


### PC2. Exact common conversion and the cost of not knowing the prior

Let $\gamma_B>0$ solve $\ln\cosh\gamma_B=M_B$. For every $0<B<\infty$,
$$
 \boxed{\qquad
    \lambda_B=\frac1{2\gamma_B},\qquad
    U_B=\frac{M_B}{2\gamma_B},\qquad
    0<L_B<U_B .
 \qquad}\tag{PC2}
$$
Here $\lambda_B$ is the unique minimizer for the common price. The largest price of information-licensed **premature stopping** and the supremal loss below doing nothing from a strictly profitable information optimizer are both $U_B$ at this conversion. The greatest decision regret of any information optimizer is also $U_B$, **not** their sum. These extrema are over all priors and experiments in PC1, not over prices at one common prior. Each kind of failure is witnessed, or approached, by just one column, so no positive conditional dependence budget is needed. At $B=\infty$ the formula extends with
$$
 M_\infty=\ln(5/4),\qquad \gamma_\infty=\ln2,\qquad
              L_\infty=U_\infty=\frac{\ln(5/4)}{2\ln2}.
$$
At $B=0$ no information or decision gain is possible and every positive conversion has zero regret.

**Proof, two lower bounds.** Write $\gamma=\gamma_B$, $M=M_B$ for finite positive $B$. By the entropy maximization in PC1,
$$
              g(q)<\gamma\le g(2q)<q .
$$
For the first inequality, evaluate the expression for $M$ at $m=\tanh g(q)\in(0,x)$ and use the strict increase of $g$. The middle inequality uses $g(q+v)\le g(2q)$ on $0\le m\le x$. For every conversion $\lambda$ the prior realizing $M$ and its zero-gain experiment force width at least $\lambda M$, by comparison with stop. The fair prior forces width at least
$$
           \max_{0\le z\le x}\{z/2-\lambda\Phi(z)\},
$$
using symmetric posteriors $(1\pm z)/2$ and stop. At $\lambda_B$ the maximizer is $z_0=\tanh\gamma<x$, and the value equals $\lambda_B M$. For every smaller $\lambda$ that same pair gives a strictly larger value; for every larger $\lambda$ the zero-gain bound is strictly larger. It remains to prove that no prior costs more at $\lambda_B$.

**Proof, upper bound.** The regret at each prior is the width of $\Delta-\lambda_B I$. For $m\ge x$ this is $\lambda_B S_B(m)$. For $m<x$ the lower ordinate in RG5 and $2\gamma>\kappa$ show that the least residual is exactly $-\lambda_B S_B(m)$. For the upper end put $z=m+2\Delta$, so that $z$ is the final mean absolute posterior bias. Jensen gives $I\ge\Phi(z)-\Phi(m)$, and hence
$$
 \Delta-\lambda_B I\le
 \lambda_B\{\gamma(z-m)-\Phi(z)+\Phi(m)\},\qquad m\le z\le1 .
$$
When $m\ge z_0$ the right side is nonpositive, proving the upper bound there. Otherwise apply the identity of PC1 and add $\lambda_B S_B(m)$. The width is at most
$$
           \lambda_B\{ M + m[g(q+v)-\gamma]\}.
$$
This is at most $\lambda_B M$. In fact substituting $z_0$ into the expression defining $M$ gives
$$
 z_0 g(q+\operatorname{atanh}z_0)-\Phi(z_0)
      \le M=z_0\gamma-\Phi(z_0),
$$
and $g$ is increasing. It follows also that for $0<m<z_0$ the bound is strict. This argument does not exchange the order of the adversarial choice of prior and the choice of slope. Charging the fair experiment its full information permits a premature stop losing exactly $U_B$; charging the zero-gain experiment slightly less than $M$ forces a strictly profitable but harmful information purchase approaching the same loss. This proves the claims on the two errors and the unique common price.


**Proof, strict price of a common slope.** At $m=0$ the unique minimizing slope of RG5b is $1/(2g(q))>\lambda_B$. Thus the local optimum there is strictly below $U_B$. We already have strict inequality at $0<m<z_0$. If $m=z_0$, equality would require $S_B(z_0)=M$, hence $g(q+\operatorname{atanh}z_0)=\gamma$. But then $S_B'(z_0)=z_0 g'(q+\operatorname{atanh}z_0)/(1-z_0^2)>0$, contradicting maximization at an interior point. If $z_0<m<x$, decrease the price conversion slightly to $\lambda'$ with $\gamma<1/(2\lambda')<\operatorname{atanh}m$. The Jensen upper end is still zero and the lower end is $-\lambda'S_B(m)$, strictly improving on the common worst bound. For $m\ge x$ the local infimum is zero.

These pointwise strict inequalities imply a strict inequality of suprema. For fixed $\lambda$, the largest residual difference over two posterior splits is upper semicontinuous in $p$: each extremizer uses at most three points by DR1 (take its information coordinate), so along a convergent sequence of priors take subsequences of both sets of weights and posteriors. The diameter inequalities are closed; the entropy-difference and Bayes-gain expressions are continuous even at the deterministic priors, where the mean condition forces a constant supported posterior. The infimum of upper semicontinuous functions is upper semicontinuous, so its maximum on $[0,1]$ is attained. Positivity follows from the fair prior. This proves strictness.

For infinite diameter, $S_\infty(m)=m\ln2-\Phi(m)$ from DR3, maximized at $m=\tanh(\ln2)=3/5$. Thus $M_\infty=\ln\cosh(\ln2)=\ln(5/4)$. Use the same width proof with $x=1$, $g(q\pm v)=\ln2$, $\kappa=2\ln2=2\gamma_\infty$ for $m<1$ (equality of the lower slopes suffices). The deterministic priors are trivial. Now the fair prior by itself has the common optimal width, so the strict gap disappears. $\square$

### PC3. Locating the worst zero-gain prior

There is a single transition in PC1a. Let $B_c$ be the unique positive root of
$$
          (2\cosh B-1)\ln\cosh B=B\sinh B . \tag{PC3}
$$
For $0<B\le B_c$, $M_B=\Phi(x)-\Phi(x^2)$ and the unique maximizing bias magnitude is $m=x$. For $B>B_c$ it is $m=\tanh v$ at the unique $0<v<q$ solving
$$
           q=\sinh q\,\cosh(q+2v)\,g'(q+v).
$$
Consequently the common conversion and value can be computed by monotone scalar equations without any optimization over observation trees. As $B\downarrow0$,
$$
 \lambda_B=1/B+B/6+O(B^3),\qquad
 U_B=B/8-5B^3/192+O(B^5). \tag{PC3a}
$$

**Proof.** Differentiate PC1a for $0\le m\le x$ from its first branch:
$$
 S_B'(m)=g(q+v)+\sinh v\cosh v\,g'(q+v)-v
          =q-\sinh q\,\cosh(q+2v)\,g'(q+v).
$$
Use $\sinh(q+v)\cosh(q+v)-\sinh v\cosh v=\sinh q\cosh(q+2v)$. The subtracted expression is strictly increasing in $v$. Its log derivative, with $s=q+v$, is
$$
 2\tanh(2s-q)+\frac{\tanh s}{\ln\cosh s}-2\coth s>0 ,
$$
since $2s-q\ge s$ and $\sinh^2s>2\ln\cosh s$ by differentiation. Thus $S_B$ is strictly concave on this interval. Its initial slope is $g(q)>0$. The slope from the left at $m=x$ is
$$
  \frac{B\sinh B-(2\cosh B-1)\ln\cosh B}{2\sinh B}
$$
by the double-angle identities. For $f(B)=(2\cosh B-1)\ln\cosh B-B\sinh B$,
$$
 f'(B)/\sinh B=2\ln\cosh B+1-1/\cosh B-B\coth B .
$$
This last expression increases from $-1$ to infinity: its derivative is at least $2\tanh B-\coth B+B/\sinh^2 B\ge\tanh B>0$, using $B\ge\tanh B$. Since $f(0)=0$ and $f$ eventually grows without bound, it has a unique positive root. This proves the location claims. Finally $\tanh(B/2)=B/2-B^3/24+O(B^5)$ and $\Phi(x)=x^2/2+x^4/12+O(x^6)$. It follows that $M_B=B^2/8-3B^4/64+O(B^6)$. Solving $\ln\cosh\gamma_B=\gamma_B^2/2-\gamma_B^4/12+O(\gamma_B^6)=M_B$ gives $\gamma_B=B/2-B^3/12+O(B^5)$, proving PC3a. $\square$


**Numerical checks at finite diameter.** We have
$$
   1.517886336690<B_c<1.517886336691 .
$$
For $B=\ln3$, $m=x=1/2$ maximizes the zero-gain information and
$$
 1.104028420707<\lambda_B<1.104028420708,\qquad
 .109550635399<U_B<.109550635400 .
$$
In contrast the fair-prior conversion in RG5b at $B=\ln3$ is in $(1.9111391257,1.9111391258)$ and its minimized regret is in $(.06467321750,.06467321751)$. For the first bracket test $f(\ln R)$ at $R=4.562571256686,4.562571256687$, using $\cosh(\ln R)=(R+1/R)/2$, $\sinh(\ln R)=(R-1/R)/2$ and the FW8 log bounds. For the common price take $M_B=\Phi(1/2)-\Phi(1/4)$, bisect $-\ln(1-z^2)/2=M_B$ on $[0,1/2]$ for 59 steps and use $\gamma_B=\operatorname{atanh}z$. For the fair price $e^\kappa=27/16$ so $\ln\cosh(\kappa/2)=\ln(43/24)-(\ln3)/2$.

### PC4. The local alternative has three small-diameter regimes

Here $x$ is a normalized information coordinate, **not** the endpoint in PC1. At the exact no-crossing boundary use the minimizing slope zero of the closed problem, i.e. an infimum for strictly positive conversions. We show
$$
       L_B=\tfrac12(\sqrt2-1)^2\,B+O(B^3),\qquad
       U_B-L_B=\left[\tfrac18-\tfrac12(\sqrt2-1)^2\right]B+O(B^3).
       \tag{PC4}
$$
For sufficiently small diameter, the maximizing priors for the local problem are neither the fair bit nor the maximizers of the no-gain information in PC3.


Let $B\downarrow0$, $0<p\le1/2$, $r=B^{-1}\ln((1-p)/p)\in[0,1]$, and normalize the gross pair as $(x,T)=(8I/B^2,2\Delta/B)$. In these units the price slope is $\nu=\lambda B/4$. Uniformly in $r$, the normalized feasible set is within $O(B^2)$ in both directions of
$$
 C_r=\{(E Z^2,E(Z-r)_+): E Z=0,\quad -1\le Z\le1\}.
$$
Indeed $Z=4(X-p)/B$ for posterior $X$ has mean zero and is bounded by one in magnitude since the derivative of the logistic function is at most $1/4$. Its allowed interval contains $[-1+O(B^2),1-O(B^2)]$ with a common inward shrinkage: over the whole logit range $[-2B,2B]$ the derivative differs from $1/4$ by $O(B^2)$. Every limiting law can therefore be shrunk by the same factor $1-O(B^2)$ to give a feasible posterior split. Taylor expansion $h(1/2+u)=\ln2-2u^2+O(u^4)$ and $4(p-1/2)/B=-r+O(B^2)$ give the two normalized coordinates, uniformly since $Z$ is bounded. Finite realizations suffice for the moment hull.

The lower ordinate of $C_r$ is $(x-r)_+/2$ on $[0,1]$. Use $(Z-r)_+\ge(Z-r)(Z+1)/2$ and nonnegativity. The law on $-1,r$ of mean zero has $x=r$ and zero gain. Mix it with zero or the symmetric endpoints. The upper ordinate is
$$
 U_r(x)=
 \begin{cases}
 (\sqrt{x+r^2}-r)/2,&x\le1-2r,\\
 (1-r)x/(1+x),&x\ge1-2r.
 \end{cases}
$$
In the first case $2T+r=E|Z-r|\le\sqrt{x+r^2}$, with equality at a mean-zero mixture on $r\pm\sqrt{x+r^2}$, including the degenerate zero law when needed. Otherwise use $(Z-r)_+\le(1-r)(Z+x)^2/(1+x)^2$: on $Z>r$ the ratio $(Z-r)/(Z+x)^2$ is increasing up to one because $x+2r\ge1$. Equality in expectation is attained on $-x,1$ with weights $1/(1+x),x/(1+x)$.

The normalized strip width for bounded $\nu$ differs from its $C_r$ counterpart by $O(B^2)$ uniformly. All minimizing nonnegative slopes can be kept in a fixed bounded interval: there is a point with $x=1+O(B^2)$ and bounded $T$, as well as the origin, while slope zero has bounded width. The profile at $r<1$ has a unique minimizer by strict concavity of the upper boundary and agreement of derivatives at the join. At $r=1$ the optimum is zero slope. For any sequence with $r$ tending to a point in $[0,1]$, compactness of the slopes and continuity of the two limiting ordinates force convergence to that minimizer (for $r=1$ itself use the relaxed slope). The vertical width for $r<1$ is maximized at $x_*=\max(r,1/4-r^2)$: differentiate the upper branch against slope $1/2$ above the kink at $r$, and below it use monotonicity. This gives with $r_c=(\sqrt2-1)/2$ and $\mathcal R_* = \inf_{\lambda>0}\mathcal R_{p,B}(\lambda)$
$$
 \begin{array}{c|c|c}
  \text{range of } r & \mathcal R_*/B\ \text{to } O(B^2)
      & \lambda_* B\ \text{to } o(1)\\ \hline
  0\le r\le r_c & 1/16+r^2/4 & 2\\
  r_c\le r\le1/3 & (\sqrt{r+r^2}-r)/4 & 1/\sqrt{r+r^2}\\
  1/3\le r\le1 & r(1-r)/(2(1+r)) & 4(1-r)/(1+r)^2 .
 \end{array}
$$
For $r>1$ the infimum regret is zero. In particular the hardest prior if the price conversion can depend on it has $r\to\sqrt2-1$ by the derivative in the last row, and $\sup_p\mathcal R_*/B\to(\sqrt2-1)^2/2$. It is not the fair bit.

Indeed the first row increases, and so does the second because $1+2r>2\sqrt{r+r^2}$. The third row has derivative with the sign of $1-2r-r^2$, giving its unique peak at $\sqrt2-1$. The uniform $O(B^2)$ normalized error survives maximization. Combining with PC3a proves PC4. The normalized optimal slopes converge uniformly to the displayed continuous piecewise function: otherwise take a violating sequence, extract a convergent subsequence of $r$ and bounded normalized slopes and use the uniqueness argument just given. $\square$
