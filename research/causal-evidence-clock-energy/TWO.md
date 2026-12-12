# Two mandatory reads: exactly when retention creates value

In the [model](MODEL.md) put $\alpha=D=1$, $f(t)=1-t$, $H=\gamma m$, and $s=1/\sqrt H$. Thus $s$ is the individually cheapest duration, not necessarily the available time. Use $p$ for the **mean miss cap**, and write $c(t)=1/t+Ht$. A deterministic two-read plan chooses $x$ first, $y$ after an erasure and $z$ after a hit, with $x,y,z>0$ and $x+y,x+z\le1$. Its failure and mean charge are

$$
P(x,y)=(1-x)(1-y),\qquad K(x,y,z)=c(x)+(1-x)c(y)+x c(z).
$$

The common prefix $x$ cannot depend on the receipt. Giving the controller separate choices of $z$ at the two possible true signs does not help: each solves the same minimization. All formulas below also lower-bound the conditional execution cost for either fixed truth. Preallocation imposes $z=y$.

## 1. A holding-power transition

For $s\ge1$ there is no feedback gain by last-slot padding. If $s\le1/2$, the unconstrained energy minimizer uses $(s,s)$. Every attainable cap below $(1-s)^2$ forces some positive-mass preallocated word to have a duration longer than $s$. Put such a duration second. After a first hit, shorten it to $s$; this is feasible and strictly reduces expected cost. The compactness argument in [MODEL](MODEL.md) justifies taking an optimal mixture.

The intermediate regime $1/2\le s\le1$ is subtler. For $p\ge1/4$, two halves meet the cap and minimize energy pathwise. For $0<p<1/4$ define

$$
q=s(1-s),\quad b=\min(1-s,\sqrt2-1),\quad
G_s(x)=\frac{s x(1-x)}{s-(1-s)x+x^2},\qquad p_c=G_s(b).
$$

**Threshold theorem.**

1. Minimum preallocated cost, even with randomization, is $1/p+H$.
2. Deterministic feedback is strictly cheaper than this iff $p<q$.
3. Randomized feedback is strictly cheaper than this iff $p<p_c$.

There is no feasible $p=0$. If $s\ge2-\sqrt2$, then $p_c=q$. Otherwise $p_c>q$, and a nonempty interval of gains requires a lottery when $1/2<s<2-\sqrt2$. If $p_c\ge1/4$, part 3 still only applies for $p<1/4$; at $1/4$ the uniform energy floor binds.

### Proof

Write $r_x=x(1-x)$, $L=1/p^2\ge16$. A full preallocation has failure $r_x$ and cost $1/r_x+H$. To minimize charged cost plus $L$ times failure among preallocations, making $y$ equal to $1-x$ is optimal. The excess for an earlier finish is
$$
(1-x-y)\left[\frac1{y(1-x)}-H+L(1-x)\right]\ge0.
$$
For $1-x\le1/2$ the reciprocal is at least 4, otherwise $L(1-x)\ge8$; $H\le4$. The full-word supporting slack relative to the point at $p$ is
$$
1/r_x+H+L r_x-(1/p+H+L p)=\frac{(p-r_x)^2}{r_xp^2}.
$$
Take expectations and use the cap. Equality is attained by $x=(1-\sqrt{1-4p})/2$, $y=1-x$.

If $p<q$, this same $x$ is less than $1-s$, so $z=s<1-x$ saves strictly. Suppose now $p\ge q$. For $x\ge1-s$, both remaining possible durations lie in the decreasing part of $c$, so $K\ge1/r_x+H$. Also $r_x\le P(x,y)$. For $x<1-s$, we have $K\ge c(x)+c(s)>c(1-s)+c(s)=1/q+H$. This latter case cannot arise when $q=0$ in the intermediate regime. These bounds prove part 2 for plans with $P\le p$; the last qualification matters when mixing.

For a randomized support test, do not restrict each seed to $P\le p$. At price $L$, for any $x,z$ choosing $y=1-x$ after an erasure minimizes $K+LP$. The excess for choosing smaller $y$ is
$$
(1-x)(1-x-y)\left[\frac1{y(1-x)}+L-H\right]\ge0.
$$
The best hit continuation is $z=\min(1-x,s)$. For $x\ge1-s$ this is a full preallocation. For $0<x<1-s$, relative to that full preallocation the hit branch saves
$$
x[c(1-x)-c(s)]=\frac{x(1-x-s)^2}{s^2(1-x)}.
$$
Since $r_x<q\le p$, compare this saving with the squared supporting slack above by taking nonnegative square roots. The preallocated support remains valid precisely when
$$
p-r_x\ \ge\ (xp/s)(1-x-s),\quad\text{i.e.}\quad p\ge G_s(x).
$$
The denominator $s-x(1-x-s)$ is positive. Differentiation gives the sign of $G_s'$ as the sign of $1-2x-x^2$, proving the maximum and the claimed threshold. If all the supports remain valid, averaging proves no gain. If one fails, take the offending left point with failure $r_x<p$. Mix it with a full preallocation having failure $p+\varepsilon<1/4$, with weight $\varepsilon/(p+\varepsilon-r_x)$ on the left. The left point has fixed strictly negative supporting slack; the right has slack $\varepsilon^2/((p+\varepsilon)p^2)$. The weighted sum is negative for small positive $\varepsilon$. The mean failure equals $p$. This proves necessity as well as sufficiency without assuming an optimal deterministic word can be improved at its own failure probability.

## 2. Complete randomized curve at one holding power

Take $s=15/28$, $H=784/225$. Define
$$
x_0=5/12,\quad p_L=35/144,\quad J=704/45,\quad
W(x)=K(x,1-x,s)=\frac1x+\frac{784x^2+56x+1009}{225}.
$$

For positive caps, the exact minimum mean energy under feedback is
$$
E_{\rm fb}(p)=
\begin{cases}
W((1-\sqrt{1-4p})/2),&0<p\le p_L,\\
4+H+J(1/4-p),&p_L\le p\le1/4,\\
4+H,&p\ge1/4.
\end{cases}
$$

The preallocated curve is $1/p+H$ up to $1/4$, then $4+H$. The two formulas agree at their own internal joins. The first causal segment uses the indicated $x$, $y=1-x$, $z=s$. The second uses a binary lottery: weight $144(1/4-p)$ on $(x_0,1-x_0,s)$ and the balance on $(1/2,1/2,1/2)$.

**Supporting chord.** For $x\le1-s=13/28$ reduce the erasure and hit continuations as above (only $J\ge H$ is needed). Direct expansion gives
$$
W(x)+Jr_x-(4+H+J/4)=\frac{(12x-5)^2(9-19x)}{225x}\ge0.
$$
For $x\ge1-s$, use $K\ge1/r_x+H$, $P\ge r_x$, and $1/r_x-4\ge16(1/4-r_x)$ with $16>J$. Equality at $x_0$ and $1/2$ proves the whole chord after mixing. Each interior point requires both endpoints in an optimal mean-cost plan, since these are the only first durations with zero slack.

**Supporting curve.** Set $0<u\le x_0$ and
$$
L_u=\frac{1/u^2-2Hu-56/225}{1-2u}.
$$
Then
$$
L_u-J=\frac{(5-12u)(15+36u-152u^2)}{75u^2(1-2u)}\ge0.
$$
For $0<x\le x_0$, replacing the two continuations by $1-x,s$ minimizes the charged score at $L_u$. Its slack relative to the tangent at $u$ is
$$
W(x)+L_ur_x-W(u)-L_ur_u=(x-u)^2
 \left[\frac1{xu^2}+H-L_u\right].
$$
The bracket equals $\big((1-2u)/x-1+(56/15)u^2\big)/(u^2(1-2u))>0$: substitute $x_0$ for $x$ in the numerator for a lower bound, decreasing in $u$ through $x_0$ and positive there. For $x>x_0$ with $P\ge p_L$, the chord inequality plus $L_u\ge J$ lower-bounds the score by $W(x_0)+L_up_L$, so the same tangent applies. If $x>x_0$ and $P<p_L$, then $r_x\le P$ forces $x>1-x_0$. The cost is at least $1/r_x+H\ge W(1-x)$ and $P\ge r_{1-x}$. Apply the small-$x$ result at $1-x$. Averaging proves the lower curve, including against any lottery of feasible paths. The uniform energy floor proves the last segment.

### Exact lottery-only witness

Set $p=110/441$; $q=195/784<p<1/4$. The preallocation $(10/21,11/21)$ is optimal even against **deterministic feedback**. Its energy is $37093/4950$. The two feedback components have

| First / erasure / hit durations | Failure | Mean energy | Lottery mass |
|---|---:|---:|---:|
| $5/12,\ 7/12,\ 15/28$ | $35/144$ | $15376/2025$ | $4/49$ |
| $1/2,\ 1/2,\ 1/2$ | $1/4$ | $1684/225$ | $45/49$ |

The mean is $743524/99225$ at **exactly** the same failure cap. The improvement is $97/436590$. The second component has failure strictly above the cap, so this does not hold for a per-seed risk guarantee. On the first component's hit path total time is $20/21$, not one; holding is indeed saved. The number of executed slots is two on every path. There is no analogous advantage over preallocation when only the maximum path energy is constrained.

All durations in this witness, including the deterministic optimum, lie on a common 84-tick clock. The [independent exact oracle](oracle.py) includes every legal ordered pair and every sign-symmetric legal feedback triple on that grid, including slack.
