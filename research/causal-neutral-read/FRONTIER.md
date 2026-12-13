# Exact allocation frontier at the free-private-key schedule

Here and only here, the gate and all within-block exclusive keys are free and every other sensor costs one in normalized units. See [the test schedule and its dual](THRESHOLD.md). This does **not** prescribe the adversary's worst price list for the full quantitative regret.

Assume $s=M+d$ with $1\le d\le M$ and $0<\rho\le1/2$. Put $h=1-\rho$ and $\ell=\lfloor1/\rho\rfloor$. Activate exactly $t$ cells. The $M-t$ unsplit unit masses, $t$ heavy masses $h$ and $t$ light masses $\rho$ may be assigned arbitrarily to the $M+d$ labels, including putting both pieces of a split on the same label. This is executable because each assignment tells the controller which exclusive key to use at that branch and observed outcome. For an occupied label let $m_i$ denote its total raw mass ($q_i=m_i/M$).

If $t<d$ coverage fails and the optimal gross saving is zero. Otherwise, define
$$
r=\min(t,d\ell),\qquad r=jd+k,\qquad 0\le k<d .
$$
The **minimum reciprocal cost** over assignments occupying all labels is
$$
\boxed{F_t=\min\sum_i\frac1{m_i}
      =M-r+\frac r h+\frac{d-k}{j\rho}+\frac{k}{(j+1)\rho}.}
$$
In particular the optimum normalized gross saving at exactly $t\ge d$ is $1/(M F_t)$. Net improvement with freely chosen activation count is
$$
P_d(a)=\max\left(0,\ \max_{d\le t\le M}\left[\frac1{M F_t}-\frac{at}{M}\right]\right).
$$
The initial zero is attainable by not entering. For the maximum, only multiples of $d$ through $r_*=\min(M,d\ell)$ and the endpoint $r_*$ need be tested: up to that endpoint $F_t$ is positive and affine between successive multiples of $d$, so its reciprocal minus a linear fee is convex there. After that endpoint $F_t$ is constant and the fee nondecreasing. This does not assert uniqueness at ties.

### Attainment

Use $M-r$ units and $r$ heavy pieces as separate labels. Distribute the $r$ light pieces across $d$ additional labels as evenly as possible: $d-k$ groups of $j$ and $k$ groups of $j+1$. If $t>r$, replace $t-r$ units by split pairs $h+\rho$ kept on their respective labels. This realizes the same masses while charging for **all** $t$ activated cells. Use the equalizing reports from the test schedule. To see why making heavy-heavy collisions, or treating a light as part of a heavy bin in other ways, cannot do better, a global lower certificate follows.

### Supporting prices for arbitrary assignments

Write $x=j\rho$. We will choose $B,C$ satisfying
$$
B\ge1/h,\quad C\ge3/(2h),\quad C=1/x+Bx,\quad
Bx(x-\rho)\le1\le Bx(x+\rho).
$$
For any nonempty label containing $u$ units, $v$ heavy and $w$ light pieces, these conditions imply
$$
\frac{1}{u+vh+w\rho}\ \ge\ C+u(1-C)+v(1/h-C)-Bw\rho. \tag{4}
$$

* For a pure light bin of mass $y=w\rho>0$, this is $(x-y)(1-Bxy)\ge0$ after multiplying by $xy$. Use $y=x$, $y\le x-\rho$, or $y\ge x+\rho$, the crucial integer step.
* For a bin containing a large piece (unit or heavy), start with one such piece, where (4) is exact. At current mass $m\ge h$, adding another large piece $b\ge h$ is justified by $1/m+1/b-1/(m+b)\le3/(2h)$, since the left side is decreasing in each variable on that region. Add all remaining lights one at a time, using $1/m-1/(m+\rho)=\rho/[m(m+\rho)]\le \rho/h\le B\rho$.

Sum (4) over all labels, using totals $M-t,t,t$. The lower bound is
$$
M+dC+t(\rho/h-B\rho). \tag{5}
$$
There are two choices of the line:

* **Moving region** $t<d\ell$. Here $x=j\rho\le h$ and $x+\rho\le1$. Set $B=1/[x(x+\rho)]$ and $C=1/x+1/(x+\rho)$. Then $B\ge1/h$ and $C\ge1/h+1\ge3/(2h)$ since $h\ge1/2$. The remaining conditions hold with equality at the next light mass. In (5) substitute $t\rho=dx+k\rho$ to get $M+t\rho/h+(d-k)/x+k/(x+\rho)$, as claimed.
* **Flat region** $t\ge d\ell$. Here $x=\ell\rho$ satisfies $h\le x\le1$, $2\rho\le x$. Set $B=1/h$ and $C=1/x+x/h$. The step bounds follow from $x-\rho\le h$, $x+\rho\ge1$, and $h\le x\le1$. For the intercept, $2h+2x^2-3x\ge2(1-x)^2$ since $x\ge2\rho$. Formula (5) now gives $M+d(1/x+x/h)$, which is the claimed plateau at $r=d\ell$.

This proves the exact allocation law. The supporting prices here are **analysis multipliers**, not extra controls or quoted sensor prices.

### Break-even fee per actual use

At $t=d$ write $A_d=M F_d=M(M-d+d/(\rho h))$. For $d\le t\le d\ell$, the $d$ light-bin counts $n_i\ge1$ in the optimum sum to $t$, so Cauchy gives
$$
t F_t=tM+t^2\rho/h+(t/\rho)\sum_i 1/n_i
  \ge tM+t^2\rho/h+d^2/\rho\ge d F_d .
$$
After the plateau begins $tF_t$ only increases. Thus the maximum gross benefit per activation probability $t/M$ is attained at $t=d$:
$$
a_d=\frac{M}{d A_d}=\frac{1}{d(M-d+d/(\rho h))},\qquad
P_d(a)>0\ \Longleftrightarrow\ a<a_d.
$$
The activation count maximizing **net** benefit can differ. At $M=4,d=1,\rho=1/10$, the exact optima for fees $0,1/40,1/25,1/12$ use respectively $4,2,1,0$ cells (see [exact output](EXACT.json)). The choice is not in general “always buy” or “never buy”.
