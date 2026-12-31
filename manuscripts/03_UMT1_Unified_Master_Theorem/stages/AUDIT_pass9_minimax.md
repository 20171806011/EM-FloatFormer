# Pass 9 · Minimax price conversion under a posterior diameter

**Verdict: pass for RG4, RG5, RG5a–b in their stated experiments.** I checked the supporting claims in DR1, DR3/DR3b and RG2a. No appeal to a greedy coefficient, an unfinished bank law or a trained decision procedure is necessary. My review reads [M1a](M1a_transfer.md) (SHA-256 prefix A420B776881F8D4A) and [M1e](M1e_regret.md) (CC5BCEBB4768893C and the same pricing and width arguments in BC6F58BC4576BC74). I am not vouching for numerical deployment or reviewing the newly added mean-tolerance paragraph in RG3. The [independent arithmetic](../repro/check_referee_minimax.py) imports no production modules.

The most consequential scope restrictions are **plan-independent availability**, **predictable nonnegative prices at each history and address**, **Bayes reports reoptimized after transferring just the read tree**, and **worst choice among maximizing plans**, ties included. A common tariff per address in a general fixed experiment need not realize the width. A cap on one-column odds is not a cap on a long correlated transcript. The one-read attainment construction at the posterior level does not require the latter inference.

## 1. Attempted failures of RG2a and RG4

1. Prices may create a different strategy, but must not remove a plan from the feasible set. Write $v_i=I_i-n_i\cdot c$. If $v_i=V$, then
$$
 0\le W-(\lambda v_i+d_i)
   =\max_j[d_j-d_i+\lambda(v_j-v_i)]\le d^+-d^- .
$$
The conditional edge prices in RG2 all exist under the true experiment because the next posterior is conditioned on the actual positive history. On that history a chosen edge has the same conditional law whichever deterministic plan led there. The telescoping sums hold term by term; this neither assumes fresh conditional independence nor prices the last realized reward after seeing it. Charging information increments realizes $v_i=0$ for **all** trees simultaneously. Charging the decision increments divided by $\lambda$ similarly makes every decision net zero. These two arrays give all three equalities. A minimizing error $d_i<0$ implies $I_i>0$; a common percentage discount on its visited edges gives it strictly positive maximum net because no other deterministic tree can collect more of the discounted mass. If the individual discounts are disallowed these attainments no longer follow.

2. A publicly sampled plan can be optimized by a pure maximizer. Nevertheless the best constant conversion problem depends on the **convex hull** $C$ of the gross pairs, because only two affine extrema are needed for each proposed slope, not a realized plan at a given net. Compactness of the DR1 version follows from the finite-dimensional posterior moment hull, section at the supported prior and projection. Any point in this projected hull has a finite realization by the finite-mixture lemma. For the two slope extremizers one can even select endpoints of the corresponding vertical sections, using DR1's $m+1$ outputs. In DR1 the posterior mean equations already include total mass. With an additional information equation the number of independent linear constraints is at most $m+1$; moving the weights both ways forces zero objective change until an atom disappears. At an entropy endpoint there need not be a finite Lagrange multiplier, but separation from a strictly external height and an infimum/supremum avoid assuming one.

3. Attainment for two split laws does not assume a free channel index. For each chosen address separately use $W(z\mid k)=w_z x_z(k)/p_k$ and take their conditional product. Each column has the proposed posterior law, and all row ratios on a given output respect the cap by the defining linear inequalities of $P_B$. At most one address may be read; the joint product is not itself charged only the single-column diameter. The stop plan supplies the zero pair. At the maximizing vertical section with positive width, $s>0$ since the expected nonnegative KL vanishes only at the prior. The two zero-price choices with the same information yield strict continuation, but selecting the less useful one loses the full gap. For fixed $\lambda>0$ one can infinitesimally increase just the price of the better one, removing the tie at a loss of at most $\lambda$ times the increment.

4. The two different uses of compactness in RG4 are valid. The largest vertical section has length $w$ exactly when $(0,w)$ is the highest vertical-axis point in $C-C$. For any $\epsilon>0$ separate $(0,w+\epsilon)$; comparison with $(0,w)$ gives a strictly positive vertical coefficient, hence normalization to $(-\lambda,1)$ works even for nonsmooth or lower-dimensional hulls. Its support is the range of $v-\lambda s$. If the separating slope is negative, the range at zero cannot be larger: all points have nonnegative coordinates and stop is in the set. Width is Lipschitz in the slope by boundedness of the first coordinate. It grows to infinity at positive infinity whenever any positive information occurs. Thus the relaxed minimum at a nonnegative slope is attained, though the strictly positive problem may have only an infimum.

   Two tests expose invalid strengthenings. For points $(0,0),(1,1),(2,1)$ the width is $1/2$ even though no two specified points have the same abscissa. The chord through $(0,0)$ and $(2,1)$ is essential. For $(0,0),(1,1),(2,0)$ the only minimizing slope is zero. Both examples can be realized up to scaling using two independent fair bits and bit loss for only the first. Allow one read between two columns: for the **first** example take the first bit noiselessly or both bits noiselessly, scale information by $\ln2$ and decision gain by $1/2$. For the **second** take the first bit with half erasure or the second noiselessly, with scales $(\ln2)/2$ and $1/4$. The source is the whole pair in both tests.

## 2. Independent derivation of the finite-cap inversion

Let $p\le1/2$ and $A=e^B$. For $0<p$ and $A<\infty$ the endpoints are $l=p/(p+(1-p)A)$ and $u=pA/(pA+1-p)$, so $l\le1-u$. At $A=1$ there is a singleton. At $u\le1/2$ there may be information but never any bit gain; allowing $\lambda\downarrow0$ is necessary if $I_{\max}>0$. For the rest assume $l<1/2<u$ and use $l=0,u=1$ at infinite diameter.

* The gain is the expectation of $(2X-1)_+$, a convex kink. The endpoint chord strictly dominates it at every interior point, so the maximum gain is attained at the endpoint law only, with right mass $(p-l)/(u-l)$. For any fixed gain $t$, the expected negative and positive parts of $2X-1$ are $1-2p+t,t$. Replacing each side by a pair of endpoints preserves its mass and first moment and cannot increase entropy. This fixes endpoint weights $(1-2p+t)/(1-2l)$ and $t/(2u-1)$, with the remaining mass assigned to $1/2$. Their sum is at most one precisely when $t\le t_{\max}$. The resulting **maximum information** is the affine function $s_0+\kappa t$.
* For minimum information, maximize entropy instead: use constant posteriors on each side at fixed mass. The Jensen-optimal folded error $p-t$ can be constant on both sides if $p-t\ge1-u$ and $p-t\ge l$. The second condition is automatic. For $t>0$ the upper posterior must then equal $1-p+t$ and have mass $t/(1-2p+2t)$. When $1-p+t>u$, this desired mass is below the allowed range; the entropy perspective in DR3b is concave and therefore maximized at the left endpoint there. In all cases the upper atom is $\min(u,1-p+t)$ with mass $t/(2\min(u,1-p+t)-1)$. The lower atom is obtained by the mean condition. At $t=0$ the constant posterior works and avoids $0/0$. This is RG5.
* On the capped piece $y=(p-uv)/(1-v)$ decreases and $S'(t)=D(u\Vert y)/(2u-1)$ increases strictly since $\partial_y D(u\Vert y)=(y-u)/(y(1-y))<0$. At $y=1-u$ it equals $\ln(u/(1-u))$, matching the folded-error branch. That branch has derivative $h'(p-t)$, likewise strictly increasing. No denominator $1-v$ vanishes: at maximal gain $v=(p-l)/(u-l)<1$. The possibly infinite terminal derivative when the cap is absent is harmless. Since $t_{\max}>0$ and both information bounds coincide there, strict convexity gives $S'(t_{\max}-)>\kappa$. In particular the optimum is not a terminal endpoint.
* The upper and lower ordinates at fixed information are $S^{-1}(s)$ and $(s-s_0)_+/\kappa$. The difference is strictly concave in supplied information on the positive-length domain and zero at both endpoints. Maximizing in the gain coordinate yields the stated root or kink prescription. For the minimizing width to equal the optimal vertical gap the two points at that gap must be, respectively, affine maximizing and minimizing for the chosen slope. The upper derivative is unique, finite and positive at that interior abscissa; it belongs to the lower subgradient set. This proves uniqueness even when $t_*=t_0$. At $B=\infty$ the first branch gives the folded-error cutoff $r=\min(1/5,h^{-1}(2p\ln2))$, as required.

At the fair prior the cap branch has no interior. Here $\kappa=(\ln2-h(l))/(1/2-l)$, and the worst conversion regret is $\ln\cosh(\kappa/2)/\kappa$ by direct substitution of $r=(1+e^\kappa)^{-1}$. The linear lower ordinate implies all decision-minus-scaled-information residuals are nonnegative. Thus a strict information-optimal purchase is safe but need not be optimal. The small-$B$ scales follow from $\kappa\sim B/2$ and $\ln\cosh x\sim x^2/2$. At unrestricted diameter the regret is $\ln(5/4)/(2\ln2)$.


## 3. Three stress tests and further consequences, separate from the verdict

These deductions are not premises of the reviewed theorem. They are included to test which limits and optimizers actually occur.

### The strictly active tilt cannot lie on the cap branch

For finite $B$ set $a=1-2l$, $b=2u-1$, $m=1-2p$ and $F(x)=\ln2-h((1+x)/2)$. Then $a=\tanh(\operatorname{atanh} b+2\operatorname{atanh} m)\le b+2m$, and $s_0=mF(a)/a-F(m)$. On the capped branch, including its join when present, put $z=1-2y\ge b>0$. Suppose $S'(t)\le\kappa$. Since $D(u\Vert y)=F(b)-F(z)+(z+b)F'(z)$, this forces
$$
 \frac{F(a)}{a}\ge F'(z)+\frac{zF'(z)-F(z)}{b}
 \ge z+\frac{z^2}{2b}\ge\frac32 z .
$$
Here $F'(z)=\operatorname{atanh}z$ and $zF'(z)-F(z)=-\ln(1-z^2)/2$. The positive power series for $F(x)/x^2$ increases to $\ln2<3/4$ at one. Thus $a>2z$ and $m>z/2$. It follows that
$$
 S(t)+F(m)=(1-v)F(z)+vF(b)\le F(z)<3z^2/4<m F(a)/a=s_0+F(m).
$$
This excludes $t\ge t_0$. In particular **a maximizer strictly beyond $t_0$ must be on the folded-error branch** and then $t_*=p-(1+e^\kappa)^{-1}$. The capped maximizer is always a kink. There is no need for a second transcendental root on that branch.

### Near the first crossing at a fixed biased prior

Let $0<p<1/2$ be fixed, $A_0=\ln((1-p)/p)$, and $B\downarrow A_0$ from above. Then $b=2u-1=\tanh((B-A_0)/2)$ tends to zero, $l\to l_c=p^2/(p^2+(1-p)^2)$, and $v_{\max}=(p-l)/(u-l)\to2p(1-p)$. All positive gains are now on the capped branch. Since $S'(t)\ge D(u\Vert p)/b\to\infty$ while $\kappa$ stays bounded, $t_*=t_0$. The identity $S(t_{\max})-S(t_0)=\kappa t_{\max}$ implies $t_{\max}-t_0=O(b^2)$ by the derivative lower bound. Hence $y(t_0)\to l_c$, $D(1/2\Vert l_c)=\ln\cosh A_0$, and
$$
 \mathcal R_* \sim p(1-p)(B-A_0),\qquad
 \lambda_*\sim\frac{B-A_0}{2\ln\cosh A_0}.
$$
Thus the limit at fixed nonzero margin is not uniform toward the fair bit. In particular the optimal price conversion tends to zero here but diverges at the fair bit as its diameter shrinks.

### Joint small-diameter and small-margin profile

This gives an independent check on that nonuniformity. Let $0<B\to0$, $0<p\le1/2$, $r=B^{-1}\ln((1-p)/p)\in[0,1]$, and normalize the gross pair as $(x,T)=(8I/B^2,2\Delta/B)$. In these units the price slope is $\nu=\lambda B/4$. Uniformly in $r$, the normalized feasible set is within $O(B^2)$ in both directions of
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

The normalized strip width for bounded $\nu$ differs from its $C_r$ counterpart by $O(B^2)$ uniformly. All minimizing nonnegative slopes can be kept in a fixed bounded interval: there is a point with $x=1+O(B^2)$ and bounded $T$, as well as the origin, while slope zero has bounded width. The profile at $r<1$ has a unique minimizer by strict concavity of the upper boundary and agreement of derivatives at the join. At $r=1$ the optimum is zero slope. For any sequence with $r$ tending to a point in $[0,1]$, compactness of the slopes and continuity of the two limiting ordinates force convergence to that minimizer (for $r=1$ itself use the relaxed slope). The vertical width is maximized at $x_*=\max(r,1/4-r^2)$: differentiate the upper branch against slope $1/2$ above the kink at $r$, and below it use monotonicity. This gives with $r_c=(\sqrt2-1)/2$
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

If instead **one** slope must serve all priors at the same $B$, the leading answer is $B/8$. For the upper bound choose $\lambda=1/B$, i.e. $\nu=1/4$. On $C_r$ the minimum of $T-x/4$ is $-r/4$, and the upper bound $(\sqrt{x+r^2}-r)/2$ gives a range at most $(1-r+r^2)/4\le1/4$ by maximizing at $x=1-r^2$. For $r>1$ all gains vanish and $I\le B^2/8$ because binary KL is the Taylor remainder of the log-partition function $\ln(1+e^z)$ over a logit displacement at most $B$, with second derivative at most $1/4$. This covers the exterior priors too. For the lower bound use $r=0$ and $r=1$: the normalized endpoint pairs $(1,1/2)$ and $(1,0)$ with the origin force width at least $\max(1/2-\nu,\nu)\ge1/4$ up to the uniform $O(B^2)$ perturbation. Slopes outside a bounded range cannot help by the endpoint argument. Consequently
$$
 \inf_{\lambda>0}\sup_p\mathcal R_p(\lambda)=B/8+O(B^3)
$$
in the RG4 posterior experiment at binary loss, and any slope attaining this uniformly to $o(B)$ satisfies $\lambda B\to1$. These deductions are additional stress tests, not part of the initial acceptance request or a general claim about refusal loss.


## 4. Independent replay

Run `python -B -s -S -X utf8 repro/check_referee_minimax.py`. The verifier also refuses execution with disabled assertions. Observed:

    PASS RG2a/4/5: 729 tariffs, 1820 polygons, 11 posterior menus, 8 moving-prior checks

* The tariff check reconstructs the actual leaf partitions of the fair two-bit source with two exact, optional reads and decision loss on its first component. It compares all three RG2a extrema using all $3^6$ assignments of prices $0,\ln2,2\ln2$ at the two first edges and four second edges, with $\lambda\ln2=1/4$. This grid includes the supporting arrays. The planar check independently computes vertical ranges from all chords at the original abscissae, and parallel widths from every nonnegative chord slope plus zero, over all four-element subsets of $\{1,2,3,4\}\times\{0,1,2,3\}$ with stop appended. Integer scale 12 clears every possible denominator. These are geometry checks, not an assertion that every polygon is itself an experiment.
* For logs, reduce a rational argument with powers of two to $u\in[1,2]$ and enclose the first sixty odd powers in $2\operatorname{atanh}((u-1)/(u+1))$ on the grid $2^{-170}$. All products are rounded outwards. One upper enclosure of the 121st power covers the entire tail since $2/(121(1-1/9))<1$. Entropies and divergences are then independently formed. At nine gains per menu, the script builds the two extremal channel columns, checks their means, ratio caps and exact bit gains, compares KL to entropy calculations, and tests three further atom mass assignments against both envelopes. Bisection uses directed signs, a second interior point if the first cannot be separated, and strictly checked endpoint signs. A separate branch tests degenerate and exact no-crossing cases. The $10^{12}$ floors of width and slope are checked for all eleven menus; examples are:

| $p$ | $e^B$ | Regime | $\lfloor10^{12}\mathcal R_*\rfloor$ | $\lfloor10^{12}\lambda_*\rfloor$ |
|---:|---:|---|---:|---:|
| $1/4$ | 4 | Capped kink | 44408035227 | 218951274338 |
| $3/8$ | 9 | Folded kink | 125393210988 | 908504085845 |
| $1/2$ | 3 | Folded tilt | 64673217506 | 1911139125703 |
| $1/2$ | $\infty$ | Folded tilt | 160964047443 | 721347520444 |

* The additional boundary check takes a rational base $u=1+2^{-17}$, $e^B=u^m$ and $p=1/(1+u^k)$. For eight pairs $(k,m)$ with ratios $0,1/5,1/4,1/3,2/5,12/29,3/4,19/20$ the finite scaled optimum and slope differ from the limiting predictions above by less than $10^{-6}$ each. Square roots are enclosed by integer squares on the same grid. Neither small numerical differences nor the finite list of optimizer regimes prove a limit or exclude a missing branch; those require the analytic arguments above.

