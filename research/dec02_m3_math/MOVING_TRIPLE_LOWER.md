# A moving triple costs strictly more than a fixed triple

Take the unrestricted model of the report, put $n=1/\sigma$, $r=\sigma^2$, and let $T=\{0,\sigma,1\}$. There is a scale-independent constant $C>0$ such that, for all sufficiently small $r$,
$$
 N_*(T;r)\ge C r^{-2}\sigma^{4/9}.
$$
Consequently the lower memory exponent on this triple is at least $1-\tfrac14\cdot\tfrac49=8/9$. The estimates below are uniform in three arbitrary actions chosen separately for each seed and message. Only one action is used on each query.

## Reduction to good rows

Condition on the independent protocol seeds when describing the cells. In the joint law of seeds and source keep those states whose conditional noise MSE at **each** of the three queries is at most $24r^2$. Markov and the union bound retain at least $7/8$ of total mass. Clip readers to the bounded target interval. For a selected seed and message let $g_t(y)$ be the conditional mean of the clipped reader under a fresh Gaussian with mean $y$. At a good state, when the sensor mean differs from $y$ by at most $D\sigma$, Cauchy–Schwarz with the likelihood ratio gives
$$
 |g_t(y)-(z-tF(s))|\le\sqrt{24}\exp(D^2/2)r.
$$
This is the Gaussian midpoint estimate in the [grid converse](https://github.com/20171806011/EM-FloatFormer/blob/9a38f46b3780847b35eae28e5edb62718181ed03/research/m2_m3_sharp_closure/M3_SHARP.md). Throughout the proof the constants denoted $D$ are absolute. Half-open bins of width $\sigma$ for the sensor means $v-a_t s$ have midpoints $y_i=(i+1/2)\sigma$, $i\in\mathbb Z$, and bounded support intersects $O(n)$ such bins.

Fix a message and seed. In one bin at both near queries, the spans of $z$ and $z-\sigma F(s)$ are $O(r)$; hence the span of $s$ is $O(r/\sigma)=O(\sigma)$ since $F'\ge2$. The far-query means $v-a_1s$ then have span $O(\sigma)$ by comparison with $v-a_0s$, so $z-F(s)$ also has span $O(r)$. This reduces the $s$-span to $O(r)$. With coordinates $(s,v-a_0s,z)$, Jacobian one, the mass for that bin pair is at most $C\sigma r^2$. The bounded source density suffices; all volume estimates are upper bounds on measurable fibers.

## Small action difference

Write $d_0=a_\sigma-a_0$, $d=|d_0|$. For $d\le\sigma$, partition only by the primary mean $w_0=v-a_0s$ into bins of width $\sigma$. Throughout one such bin the second mean $w_\sigma=w_0-d_0s$ spans at most $(1+L)\sigma$, since $s\in[0,L]$. The two-stage span argument just given works unchanged with this constant: $z$ and $z-\sigma F(s)$ first vary by $O(r)$, then the far mean spans $O(\sigma)$, giving both $s$ and $z$ spans $O(r)$. Each row has mass $O(\sigma r^2)$, hence one message has mass $O(r^2)$, as required.

## Rectangle counting when the actions jump

Suppose $d>\sigma$. Group the good states by the auxiliary height bin $q=\lfloor z/\sigma\rfloor$. This grouping counts the mass in the proof. The encoder does not send $q$. In group $q$, place a single edge $(i,j)$ if a state realizes near-query bins $i$ at 0 and $j$ at $\sigma$. Write $I_q,J_q,E_q$ for the numbers of distinct first bins, second bins and edges. A given $i$ occurs at $O(1)$ heights $q$, since $z=g_0(y_i)+O(r)$; a given $j$ does too, since $z=g_\sigma(y_j)+\sigma F(s)+O(r)$ and $F(s)$ is bounded. Thus $\sum_q(I_q+J_q)\le Cn$. For fixed $q$ and far-query sensor bin $k$, $F(s)=z-g_1(y_k)+O(r)$ varies by $O(\sigma)$. This determines $s$, then $v$, to $O(\sigma)$; hence only $O(1)$ near bin pairs occur. In particular $E_q\le Cn$, independently of $q$. These are upper counts and allow one pair to occur at several heights or far bins.

For any edge $(i,j)$, the nominal $s_{ij}=(y_i-y_j)/d_0$ differs from a witness coordinate by at most $\sigma/d\le1$. Hence $s_{ij}$ lies in $[-1,L+1]$ and
$$
 \left|F(s_{ij})-\big(g_0(y_i)-g_\sigma(y_j)\big)/\sigma\right|\le C\sigma/d.
$$
The midpoint readouts give error $O(r/\sigma)$ and displacing $s$ gives $O(\sigma/d)$. On every four-edge rectangle $(i,j),(i',j),(i,j'),(i',j')$, the additive readout labels have zero mixed difference. Orient the two index axes independently so that the smallest of the four nominal arguments is $s_*$, with the others $s_*+X,s_*+Y,s_*+X+Y$, where $X=|i-i'|\sigma/d$, $Y=|j-j'|\sigma/d$. This orientation works for either sign of $d_0$. Row and column labels remain additively separated after the orientation. The linear part of $F$ cancels, so the absolute mixed difference equals $e^{s_*}(e^X-1)(e^Y-1)$. Since $s_*\ge-1$ and $e^t\ge1+t$ for $t\ge0$, this is at least $e^{-1}XY$. Combining gives
$$
 |i-i'||j-j'|\le Cdn\le Cn . \tag{R1}
$$
For a window of side at most $2U$ in each index, with $U\ge1$, all its witnesses have near means within intervals of width $O(\sigma U)$. The true identity $s=(w_0-w_\sigma)/d_0$ implies their $s$-span is $O(\sigma U/d)$; also $w_1=w_0+(a_0-a_1)s$ has that span. At most $O(U/d)$ far bins occur. The fixed $(q,k)$ bound gives at most $C U/d$ **edges** of a given height within the entire window.

Let $A=I_q+J_q$ and omit empty groups. Write $E=E_q$ and $R$ for the number of ordered rectangles, allowing either side to have length zero. If $b_{ik}$ counts common column neighbors of rows $i,k$ and $D_j$ counts neighbors of column $j$, then $\sum_{ik}b_{ik}=\sum_jD_j^2$ and $R=\sum_{ik}b_{ik}^2$. Cauchy–Schwarz applied to these sums yields
$$
 E^4\le (I_qJ_q)^2 R\le A^4 R.
$$
Fix an initial corner edge and a real number $U\ge1$. Ordered rectangles with either row difference or column difference at most $U$ admit at most $(2U+1)(I_q+J_q)$ opposite corners. This uses the integer bin indices and is valid for nonconsecutive supports. For the remaining rectangles both differences exceed $U$; (R1) bounds both by $V=Cdn/U$. If such a rectangle exists then $V\ge1$, so the window bound limits the possible opposite **edges** to $CV/d=C'n/U$. An initial corner and an opposite corner determine an ordered rectangle uniquely, including repeated vertices. Summing gives
$$
 R\le CE(AU+n/U).
$$
Take $U=\max(1,\sqrt{n/A})$. Since $A\le Cn$, $AU+n/U\le C'\sqrt{nA}$, including when $A>n$. Thus $E^3\le C A^{9/2} n^{1/2}$ and
$$
 E\le C A^{3/2}n^{1/6},\qquad E\le Cn.
$$
For $A\le n^{5/9}$ the first bound gives $E/A\le C n^{5/18+1/6}=C n^{4/9}$; for $A>n^{5/9}$ the second gives the same bound. Sum over heights using $\sum_q A_q\le Cn$: all counted edges together number at most $C n^{13/9}$. Multiplication by the bin-pair mass bound gives $Cr^2 n^{4/9}$ per message in the large-action-difference case as well. Summing over the alphabet and averaging over seeds proves the theorem from the retained mass $7/8$. The constants are uniform over messages, seeds and legal action schedules.

At polynomial cardinalities use the larger of this triple lower bound and the previously established uniform-grid lower bound. In particular the triple alone strictly raises the worst-set lower exponent $7/8+\kappa/2$ when $0<\kappa<1/36$. The finite Cauchy–Schwarz bound, its integer rectangle moment, the exponential mixed-difference algebra and its comparison with the four label errors are checked in [FourCycles.lean](lean/FourCycles.lean), [Opposite.lean](lean/Opposite.lean) and [RectangleGeometry.lean](lean/RectangleGeometry.lean). The Gaussian change of measure, the real exponential addition law and tangent inequality, geometric bin counting, and passage from retained mass to the exponent are written arguments.

Dyadic degree selection strengthens the leading lower exponent to $25/28$, at the cost of a logarithm. [Refined bound](DEGREE_REFINEMENT.md)
