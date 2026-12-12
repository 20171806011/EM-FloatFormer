# Two witnesses, a uniform relative estimate, and their switching layer

The goal here is an **upper** bound on the minimum over balanced events. It suffices to exhibit an event and bound what even its optimal controller can do. The two events are a coordinate and an odd majority. All choices below are in the [same model](MODEL.md).

## 1. A finite count bound, with its exact range

Let $m$ be the largest odd integer at most $n$, $k=(m+1)/2$, $r'=\min(r,m)$ and $p=(1+\lambda)/2$. Ignore the final observation if $m<n$. For independent binomials put
$$
 C(m,r,s,j)=\Pr\left\{
 B_{m-r',1/2}+B_{r',p}+B_{s,\lambda}\ge j
 \right\}.
$$
For the event “at least $j$ ones in $m$ rounds,” **not necessarily balanced**, this is always an upper bound. It is exact if $s=0$ or if $j+r+s\le m+1$. The count bound makes sense for any nonnegative $m,j$; the special odd choice only enters the majority example.

To prove the upper bound, use induction on $m$ for every $r,s,j$. Write $f_j=C(m-1,r,s,j)$ and use the convention $f_{-1}=f_0$. At a fair step $\tfrac12(f_j+f_{j-1})\le C(m,r,s,j)$: adding the next bit either adds a fair Bernoulli or replaces that addition by the more favorable $p$. If pre is available, spending it toward one uses exactly the $p$ step on the remaining $(r-1,s)$ proxy; the reverse tilt cannot be better since the tails decrease with $j$.

For a proposed zero the post-attempt expression using the $(r,s-1)$ proxies is exactly $f_j$: a success counts as one, a failure as zero. For a proposed one, an attempt cannot beat $f_{j-1}$, since it can only lower the current bit and removes one nonnegative future count. Thus even the maximum chosen separately at each proposal fits the two fair-step terms. At zero remaining rounds the proxy dominates the terminal indicator. This proves the upper bound without a conditional independence assumption about **adaptively selected** input bits. [Counts.lean](Counts.lean) and [Quorum.lean](Quorum.lean) implement the commuting Bernoulli operators and this induction.

For attainment when $j+r+s\le m+1$ and $j\ge1$, spend $r$ pre opportunities toward one, then attempt post changes only on proposed zeros, up to $s$. Pre-sample the $s$ independent success indicators for analysis. If at least $s$ zeros occur in the fair tail, all indicators are used. Otherwise the tail already has at least $m-r-s+1\ge j$ ones. So the event is exactly the proxy event even if the unused success indicators are included. For $j=0$ it is certain. With no post, spending the first $r'$ pre opportunities attains the bound for every threshold. A separate Bellman proof of attainment is in [Quota.lean](Quota.lean).

Outside this range the proxy need **not** be tight: $m=j=r=s=1$ with $0<\lambda<1$ gives actual success $p$ but proxy $p+(1-p)\lambda$. Adding a dummy final bit leaves the value unchanged by [pad_value](Quorum.lean). For $r+s>0$ the coordinate value is $p$. Accordingly the balanced minimum excess satisfies
$$
 D_n(r,s,\lambda)\le \min\{\lambda/2,\ C(m,r,s,k)-1/2\}. \tag{U}
$$
For $r+s\le k$ the comparison in (U) is between two **attained event values**, not two relaxations. This still does not make the minimum of the two an exact minimax formula at finite $n$.

## 2. Relative accuracy, including vanishing strength and budget

Write $w=r+2s$, $z=w/\sqrt n$ and $M=\min(\Phi(\lambda z)-1/2,\lambda/2)$. Fix any $A>0$. For $0<z\le A$ and all sufficiently large $n$, $r'=r$ and $r+s\le k$. Treat the proxy probability as a polynomial in the strength $v\in[0,1]$. Its derivative is
$$
 \tfrac r2\Pr\{T_{\rm pre}=k-1\}
 +s\Pr\{T_{\rm post}=k-1\},
$$
where $T_{\rm pre}$ omits one biased pre Bernoulli and $T_{\rm post}$ omits one post Bernoulli. A term with zero multiplier is omitted. This follows by conditioning separately on each Bernoulli. The derivative, rather than an additive CLT on the original tail, matters near zero.

Each displayed point mass is
$$
 \frac{2}{\sqrt n}\left[\phi(vz)+O_A(n^{-1/4})\right]
$$
uniformly for $v\in[0,1]$. Indeed condition on the nonfair summands $Y$ still present. The fair term has $f=m-r=n+O_A(\sqrt n)$ trials. The target $(k-1)-Y$ is within $O_A(\sqrt f)$ of $f/2$ for **every** realization. Uniformly in this compact standardized range, Stirling with remainder gives
$$
 2^{-f}\binom fj=\frac{2}{\sqrt f}\phi((2j-f)/\sqrt f)\left[1+O_A(f^{-1})\right].
$$
For example, expand the log factorial ratio at $j/f=1/2$: the entropy term has quadratic term $-(2j-f)^2/(2f)$ with fourth-order remainder $O_A(f^{-1})$, and the square-root prefactor has relative error $O_A(f^{-1})$. Replacing $Y$ by its mean moves the standardized argument by $O_A(n^{-1/4})$ in mean absolute value using $\mathrm{Var}(Y)\le(r+s)/4$. The mean argument is $-v(w-1)/\sqrt f$ in the pre omission, $-(1+v(w-2))/\sqrt f$ in the post omission. Both are $-vz+O_A(n^{-1/2})$. Use evenness and the bounded derivative of $\phi$.

At $v=0$ the probability is exactly $1/2$. Integrating proves
$$
 C(m,r,s,k)-1/2=\Phi(\lambda z)-1/2+O_A(\lambda z n^{-1/4}). \tag{R}
$$
Since $M\ge\lambda z\min(\phi(A),1/(2A))$, this is a relative error bound on the relevant scale even along sequences with both $\lambda\to0$ and $z\to0$.

For $z>A$ the coordinate witness alone gives ratio to $M$ at most $1/(2\Phi(A)-1)$: concavity of $\Phi(t)-1/2$ for $t\ge0$ gives $M\ge\lambda(\Phi(A)-1/2)$. Take $n$ large for fixed $A$, then $A$ arbitrarily large. Together with the [uniform lower bound](LOWER.md) this proves
$$
 \lim_{n\to\infty}\ 
 \sup_{\substack{r,s\ge0\ {\rm integers},\ r+s>0\\0<\lambda\le1}}
 \left|D_n(r,s,\lambda)/M-1\right|=0.
$$
There is no uncontrolled division by a vanishing baseline. For each fixed finite tree and budget there are finitely many deterministic strategies, hence a right derivative at zero (finite maxima and minima of polynomials). Passing to that derivative in the uniform sandwich yields the same relative asymptotic with $D_n$ replaced by $\partial_+ D_n(r,s,0)$ and $M$ by $\min(z/\sqrt{2\pi},1/2)$. This derivative is not the actual excess at zero strength.

## 3. Which witness is smaller at the crossover?

For $0<\lambda<1$ the first-order switch is at
$$
 z_*=\Phi^{-1}((1+\lambda)/2)/\lambda .
$$
Below it the Gaussian expression is smaller; above it the coordinate expression is smaller. At equality both are asymptotically optimal in value. The threshold tends to $\sqrt{\pi/2}$ as $\lambda\downarrow0$ and to infinity as $\lambda\uparrow1$. For $\lambda=1$ there is no finite crossover of the two first-order expressions. These facts concern the principal terms, not an exact finite selection rule.

For $0<z\le A$ let $t=\lambda z$. A sharper **additive**, uniform two-witness comparison is
$$
 C(m,r,s,k)-1/2=\Phi(t)-1/2+
 \frac{t\phi(t)}{2n}\,[\lambda^2 r-4\lambda(1-\lambda)s]+O_A(n^{-1}). \tag{S}
$$
It is separate from (R); its additive remainder does not replace (R) at tiny strength.

To see (S), condition on $Y=B_{r,p}+B_{s,\lambda}$. By symmetry the fair binomial has continuity-corrected tail $1/2$ at its central half-integer boundary for odd $f$. For even $f$ use half the central atom on each side. Sum the local estimate in Section 2 from the center to the required cut using the grid of step $2/\sqrt f$. There are $O_A(\sqrt f)$ terms, all in a bounded standardized interval. The accumulated point-mass error is $O_A(f^{-1})$. The midpoint quadrature error is also $O_A(f^{-1})$ by bounded second derivative, including the possible half central cell by symmetry. Since the boundary is $k-Y-1/2=m/2-Y$, the conditional tail is
$$
 \Phi((2Y-r)/\sqrt f)+O_A(f^{-1}).
$$
Put $c=\lambda w/\sqrt f$ and $U=2(Y-\mathbb EY)/\sqrt f$. Then
$$
 \mathbb E U=0,\quad \mathbb E U^2=[r(1-\lambda^2)+4s\lambda(1-\lambda)]/f,
 \quad |\mathbb E U^3|+\mathbb E U^4=O_A(n^{-1}).
$$
The signed third moment has only single-index terms after centering; the fourth also has pairs of indices. The summands are independent and bounded. A third-order Taylor expansion with bounded fourth derivative gives $\mathbb E\Phi(c+U)=\Phi(c)-c\phi(c)\mathbb E U^2/2+O_A(n^{-1})$. Substitute $c=t[1+(r+n-m)/(2n)+O_A(n^{-1})]$, use $n-m\in\{0,1\}$, and simplify.

In particular, for fixed $0<\lambda<1$, if $w-z_*\sqrt n\to h$, $r/\sqrt n\to R$ and $s/\sqrt n\to S$, then the difference between majority and coordinate values, multiplied by $\sqrt n$, tends to
$$
 \lambda\phi(\lambda z_*)\left[h+\tfrac{z_*}{2}
    \{\lambda^2 R-4\lambda(1-\lambda)S\}\right].
$$
When this coefficient is zero, use the exact finite comparison, not its sign. Choose any sequence of **even** $w\to\infty$ and $n=(w/z_*)^2+O(1)$ rounded to integers. Then $h=0$: in the pre-only case $(w,0)$ the coordinate eventually wins, while in the post-only case $(0,w/2)$ the majority eventually wins. One can round strictly above or below the crossing, so the leading-order ordering can fail in either direction.

For example, at $\lambda=1/2$, $w=128$, the following are ratios to the coordinate **excess**, rounded from [rational enclosures](EXACT.json):

| $n$ | leading Gaussian | majority, $(128,0)$ | majority, $(0,64)$ |
|---:|---:|---:|---:|
| 9003 | 1.000022 | 1.001558 | 0.996984 |
| 9005 | 0.999926 | 1.001462 | 0.996889 |

The second-order term and the examples compare two explicit events. They are **not** a second-order minimax formula or a classification of finite optimizers.
