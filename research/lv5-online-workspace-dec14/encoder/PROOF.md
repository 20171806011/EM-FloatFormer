# Delayed noisy thresholds with a sealed response book

## 1. World, information cuts and theorem

Let $m\ge3$ and $q=2^b\ge8m$ be integers. Draw mutually independent triples with independent entries

$$
 X_i\sim\mathrm{Unif}\{0,\ldots,q-1\},\qquad
 T_i\sim\mathrm{Unif}\{1,\ldots,q-1\},\qquad
 \Pr(J_i=-1,0,+1)=(1/8,3/4,1/8).
$$

Here the last notation lists the three masses. The latent truth is $Y_i=1[X_i+J_i\ge T_i]$. Clipping the perturbed level to the level alphabet would not affect the answer. The $J_i$ are never given to the agent or to its full-history benchmark.

A finite-state device receives $X_1,\ldots,X_m,T_1,\ldots,T_m$, in that order. Its last transition produces a label from at most $M$ possibilities. **Only then** a single coordinate $i$ is requested. Its answer uses only $i$ and this label. The objective is

$$
 R=\max_{1\le i\le m}\Pr(\widehat Y_i\ne Y_i).
$$

The maximum is over fixed queries, not queries chosen after looking at hidden truths, observed data, the label or the random seed. We also write $\bar R$ for mean risk over an independent uniform coordinate. Throughout $R\ge\bar R$. Identical peak conclusions hold for $\bar R$ alone.

At each packet boundary the device has at most $K$ states, counting the seal (the allowed alphabet $M$ need not be used in full). The peak bit budget is $\lceil\log_2 K\rceil$. A fixed initial state and the slot number are public. Each transition can be an arbitrary stochastic table of prior state and current packet. No revisiting earlier packets, data-dependent timing, access to old random draws without storing them, or variable-size side channels. The upper bounds need only randomization at the last transition. The lower bounds hold even for mixtures specified by independent public randomness. This is a **width** model: turnover inside a transition, code size, and literal machine-word arithmetic are not charged. For an autonomously clocked machine, encoding the fixed slot adds at most an $O(m)$ factor to width, not part of the exact bit claims.

Put

$$
 Q=q^m,\quad u=1-2/q,\quad
 R_*=\frac1{4q}+\frac{3+u^m}{8m},\qquad
 c_m=\frac1{32m(16m)^{m-2}}.
$$

For the delayed order, write $K_M(q,\delta)$ for the minimum peak width subject to $R\le R_*+\delta$ and at most $M$ sealed labels. Subscripts count **labels**, not bits.

**Theorem.** For $M=2^{m-1}$:

1. $R_*$ is the unconstrained-width optimum. For $0\le\delta<c_m/q^2$,
   $Q/4<K_M(q,\delta)\le Q/2$. Thus exactly $mb-1$ peak bits are necessary and sufficient. At $\delta=0$ the lower bound improves to $(q-2)^m/2$, so the ratio to $Q/2$ tends to one for fixed $m$.
2. Uniformly for $0\le\delta\le1$, with constants allowed to depend on $m$,
   $K_M(q,\delta)=\Theta_m((q^{-2}+\delta)^{-m/2})$.
3. At the same risk target, $K_{2^m}(q,\delta)=O_m(1)$. For $m=3$ the first claim holds throughout $0\le\delta<1/(2304q^2)$, and in this interval three sealed bits require exactly three peak bits, instead of $3b-1$ with two sealed bits.
4. Interleaving the packets $X_1,T_1,\ldots,X_m,T_m$ leaves the optimum $R_*$ unchanged with $M=2^{m-1}$, but in the small-slack interval of part 1 the minimum peak width is $\Theta_m(q)$.

The constants are conservative. Part 1 claims exact **bits**, not exact labels for every $q$. Part 2 does not give sharp leading constants. The upper bound in part 3 does not target the unrestricted Bayes risk.

## 2. From a terminal label to a geometric obstruction

Fix all independent random choices in advance, including one draw for every potential decoder input. A deterministic label prescribes a response vector in $\{0,1\}^m$; denote the set of distinct vectors by $C$, the response book. Its size is at most $M$. Two level strings in the same state after the $X$ packets induce identical response vectors for every common suffix $t$ of thresholds. In the converse the suffix computation can even be unconstrained. The resulting bounds below are on $\bar R$ and are uniform over deterministic tables, so they average over randomness without assuming that a seed can be fixed without increasing a maximum of risks.

Write $B_i=1[X_i\ge T_i]$ for the nominal bit and $F_i=1[T_i\in\{X_i,X_i+1\}]$ for the soft-margin flag. Among the $q(q-1)$ scalar pairs, exactly half have each nominal bit. For every threshold one level on each side is soft. Thus the $B_i$ are independent fair bits, the $F_i$ are independent Bernoulli variables of mean $2/q$, and the vectors $B,F$ are independent.

Conditional on the packets, the Bayes error at $i$ is $F_i/8$. A deviation from $B_i$ adds $(4-F_i)/4$. The unrestricted full-history risk is $1/(4q)$. Define quarter-unit toll, response-independent floor and regret at one history by

$$
 A(y)=\sum_{i:y_i\ne B_i}(4-F_i),\quad
 L_C=1[B\notin C]\min_i(4-F_i),\quad
 H=A(\widehat Y)-L_C.
$$

For feasible answers $H$ is a nonnegative integer. Its definition subtracts a universal lower bound, not necessarily the best loss this book can attain. Using $\mathbb E\min_i(4-F_i)=3+u^m$,

$$
 \bar R=\frac1{4q}+
 \frac{(1-|C|/2^m)(3+u^m)+\mathbb E H}{4m}.
 \tag{1}
$$

The half-book floor is therefore $R_*$. A parity book (all words of one selected parity) reaches the floor on each history by retaining a represented word and otherwise flipping a cheapest bit. Equalizing the coordinate risks and doing this with limited workspace are separate requirements, addressed in §3.

If $|C|<2^{m-1}$, (1) charges at least $3/(4m\,2^m)$ above $R_*$. For a half-book call a direction **rigid** if some edge in that direction has both endpoints in $C$, and **flexible** otherwise. A flexible flip interchanges $C$ and its complement: the involution maps $C$ injectively into a set of the same size. A rigid direction also has a fully omitted edge, by applying the same argument to the complement. With rigid signs fixed the membership function alternates with the parity of all flexible signs. In particular no rigid directions means a parity book.

For a nonparity half-book choose a fully omitted edge $a,a\oplus e_i$. On the event $B=a$ with $i$ the only soft coordinate the floor is 3 but any available word costs at least 4. Therefore

$$
 \bar R-R_*\ge\frac{u^{m-1}}{2m\,2^m q}
 \ge\frac{3}{8m\,2^m q},
 \tag{2}
$$

since $(1-2/q)^m\ge 1-2m/q\ge3/4$. This gap is enough for small slack but not for the entire scale law.

## 3. One controller attaining the optimum

Use the even book. For the first level store only $a=2\lfloor X_1/2\rfloor$ and store the other levels exactly. This costs $Q/2$ states at the delayed cut. After $T_1$, store one of five symbols:

| Symbol | Condition | Information retained |
|:---|:---|:---|
| S | $T_1=a+1$ | Both levels soft; the sign is unknown. |
| D with sign | $T_1=a$ or $a+2$ | Shared sign, one soft and one hard. |
| H with sign | Otherwise | Shared sign, both hard. |

Only legal thresholds occur. For later axes replace a received level by its sign and soft flag once its threshold arrives. After $j\ge1$ thresholds before the seal this uses at most $5\cdot4^{j-1}q^{m-j}$ states, at most $Q/2$; earlier and final widths also fit.

Forcing an axis means keeping all the other signs and filling that one by even parity. At the seal choose the forced axis as follows, *without using the true first sign in S or its hidden soft flag in D*:

1. In S force axis 1.
2. Otherwise, if any of axes $2,\ldots,m$ is soft, choose uniformly among those soft axes.
3. Otherwise in D force axis 1.
4. Otherwise all are hard. Choose axis 1 with probability $\lambda$, and split the rest uniformly over $2,\ldots,m$.

Transmit the even word as its first $m-1$ bits. In all cases an even nominal word is preserved and an odd word is corrected at the least possible toll. For S, filling in the unknown bit by parity has exactly this property for both hidden signs. The procedure pays zero regret pointwise.

It remains to make the first axis no worse than the others. S, D, H have probabilities $1/(q-1)$, $2(q-2)/[q(q-1)]$, $(q-2)^2/[q(q-1)]$ by counting scalar pairs. The unobserved first toll in D has conditional mean $7/2$. The parity of the other signs is fair even conditional on their soft flags. Consequently axis 1 has mean quarter toll

$$
 \frac12\left[\frac3{q-1}
 +u^{m-1}\frac{7(q-2)+4\lambda(q-2)^2}{q(q-1)}\right]
 =\frac{3q^m+7(q-2)^m+4\lambda(q-2)^{m+1}}{2q^m(q-1)}.
$$

The mean sum of tolls is $(3+u^m)/2$ and axes $2,\ldots,m$ are symmetric. Equate the display to $1/m$ of that sum:

$$
 \lambda=
 \frac{(3q^m+(q-2)^m)(q-1)-m(3q^m+7(q-2)^m)}
      {4m(q-2)^{m+1}}.
 \tag{3}
$$

This probability lies strictly between 0 and 1. Indeed $3(q-1)>10m$, and $4q^m(q-1)<3m(q-2)q^m\le4m(q-2)^{m+1}$ by the Bernoulli bound in (2). All query risks now equal $R_*$. The lottery is local to the final transition; the decoder never needs to know its outcome separately.

## 4. Charging merged histories

For each prefix $x$ let $h(x)=\sum_t H(x,t)$ over all $(q-1)^m$ legal threshold suffixes. Its contribution to excess mean in (1) is $h(x)/[4m Q(q-1)^m]$. Restrict to the interior box

$$
 I_d=\{d,\ldots,q-1-d\}^m,\qquad N=|I_d|=(q-2d)^m,
$$

where $d\ge1$. On any axis of any pair $x,z\in I_d$ we can force a **common** nominal sign with at least $d$ choices of threshold: $1,\ldots,d$ for 1, or $q-d,\ldots,q-1$ for 0. Alternatively $D_i=|x_i-z_i|$ distinct thresholds split axis $i$, with one sign fixed for $x$ and the opposite for $z$.

For a positive integer $1\le r\le q$ set $w=d^{m-2}r^2$. Call $x$ good if $2h(x)<w$. Two good points sharing a state cannot have $w$ or more common suffixes on which their combined regret is at least 1: their sum $h(x)+h(z)$ is less than $w$. If at most $V$ good points share any state then

$$
 wN\le 2\sum_{x\in I_d} h(x)+wKV.
 \tag{4}
$$

Suppose first that the book is parity. Two types of forcing suffixes are essential:

* **Large single gap.** Orient $x_i<z_i$ and choose $t_i=x_i+2,\ldots,z_i$. This splits the signs with $x$ hard on $i$. On any distinct axis $j$ take $t_j=x_j$ if $x_j\le z_j$, otherwise $t_j=x_j+1$. These are legal, keep the same sign at $j$, and make $x$ soft there. Fix common signs on all other axes so $B(x)$ is omitted and $B(z)$ retained; at least one further axis exists. A shared answer either misses the retained word or corrects a hard sign in the presence of a soft one. This gives $d^{m-2}(D_i-1)_+$ conflicts.
* **Two changing signs.** Split both $i$ and $j$. Choose the other common signs to make both nominal words retained; their parities agree. A shared answer cannot equal both. This gives $d^{m-2}D_iD_j$ conflicts.

These counts are separate lower bounds and need not be added. Within one good cell every $D_i\le r^2$ and every $D_iD_j<r^2$ for distinct axes. At $r=1$ two different points can differ only by one unit on one axis, so the parity of $\sum_i x_i$ distinguishes them. In particular $V=2$.

Take $d=\lfloor q/(8m)\rfloor\ge q/(16m)$. Then $N\ge 3Q/4$ by Bernoulli. If $K\le Q/4$ and $r=1$, (4) charges $\sum h\ge wQ/8$, so

$$
 \bar R-R_*\ge \frac{d^{m-2}}{32m(q-1)^m}\ge \frac{c_m}{q^2}.
$$

For other books the earlier gaps are larger. This proves the small-slack bound. At zero slack any parity table reaching the floor has $h(x)=0$ for all $x$; at $d=1$ the interior count gives $K\ge(q-2)^m/2$. The other books cannot attain equality, so mixing does not weaken this conclusion.

For $m=3$, take $d=q/16$ instead. Then $N=(7q/8)^3\ge 2Q/3$. At $K\le Q/4$, (4) gives $\sum h\ge dQ/12=q^4/192$ and the risk gap is at least $q/[2304(q-1)^3]>1/(2304q^2)$. Equation (2) gives at least $1/(64q)$ in the nonparity case. For all $m$ the width interval $(Q/4,Q/2]$ rounds to precisely $mb-1$ bits, since $Q=2^{mb}$.

## 5. The whole slack spectrum: converse

Keep $d=\lfloor q/(8m)\rfloor$ and $1\le r\le q$. Let $C_m=(32m)^m$. We show

$$
 K\le\frac{Q}{2C_m r^m}
 \quad\Longrightarrow\quad
 \bar R-R_*\ge c_m r^2/q^2.
 \tag{5}
$$

Smaller-than-half books already pay a constant gap. For nonparity half-books if $r^2\le q$ use (2). The remaining cases require a bound of $C_m r^m$ good points per cell; then $KV\le Q/2$, so (4) yields (5).

**A packing observation.** In a projection on $j\ge2$ coordinates suppose every pair has products $D_iD_k\le r^2$ for all distinct projected axes, and each coordinate span is at most $r^2$. The two largest spans $A\ge B$ satisfy $AB\le 5r^2$. To see this, suppose $A>0$, and pick two points realizing $A$. In the second coordinate they differ by at most $r^2/A$. Each endpoint of a pair realizing $B$ is at least $A/2$ away in the first coordinate from one of the two $A$-extremes. In the second coordinate it must therefore be within $2r^2/A$ of that extreme. The triangle inequality gives the claim (the case $A=0$ is immediate). Thus $B\le 3r$, $(A+1)(B+1)\le8r^2$, and there are at most $8r^2(4r)^{j-2}$ projected points. By §4 this handles the entire parity case.

**Nonparity, $r^2\ge q$.** In any rigid direction $i$, split on $i$ and fix the remaining common signs to the ends of a retained edge. There are $D_i d^{m-1}$ conflicts. The number of possible values on each rigid axis in one good cell is therefore at most

$$
 L_0=1+r^2/d\le(16m+1)r^2/q.
$$

Write $j$ for the number of flexible axes. There is at least one rigid axis.

* If $j=0$, $L_0^m\le (16m+1)^m r^m$. If $j=1$, the volume is at most $L_0^{m-1}q\le(16m+1)^{m-1}r^m$, because $r\le q$.
* If $j\ge3$, split any two flexible coordinates, fixing common signs on the remaining axes. Toggling an extra flexible sign makes both split words represented: the two split words differ by two flexible flips and membership changes on each. This gives $D_iD_k d^{m-2}$ conflicts as before. Spans are automatically at most $q\le r^2$. Apply the packing observation on the full flexible projection, and multiply by $L_0^{m-j}$.
* If $j=2$, there may be no third flexible sign to toggle. Fix one rigid-sign pattern, realized simultaneously for every pair using the exterior threshold choices. In this section the two retained flexible sign patterns are either $00,11$ or $01,10$. In the latter case reflect the second flexible level $x\mapsto q-1-x$ (equivalently reflect a split threshold $t\mapsto q-t$ and complement its nominal sign). In these coordinates, points strictly increasing on both axes force two represented words upon splitting both. Their product of gaps must be less than $r^2$. **No product bound in the other orientation is assumed.** Partition the projection into squares of side $r$ with integer indices $i,k$ from 0 to $\lceil q/r\rceil-1$. At most two occupied squares lie on each diagonal $i-k=\mathrm{const}$: among three ordered indices the first and last are at least two squares apart in both coordinates and hence yield gaps greater than $r$. The projection has at most $4\lceil q/r\rceil r^2\le8qr$ points. Multiplying by $L_0^{m-2}$ gives at most $8(16m+1)^{m-2}r^m$ since $(r/q)^{m-3}\le1$.

These bounds fit $C_m r^m$, completing (5). The special diagonal argument avoids silently assuming that every response book is parity when appreciable error is permitted.

For $m=3$ the same argument with $d=q/16$ gives a convenient stronger version of (5). The parity volume is at most $32r^3$; two or more rigid directions cost at most $(17r^2/q)^2q\le289r^3$; one rigid direction costs at most $(17r^2/q)8qr=136r^3$. Therefore

$$
 1200Kr^3\le q^3\quad\Longrightarrow\quad
 \bar R-R_*\ge r^2/(1536q^2).
$$

Indeed at most $Q/4$ points can be good in the packing cases, so at least $Q/4$ are not good and (4) charges at least $q^4 r^2/128$ in total. The nonpacking cases follow from the direct book gaps.

For $\delta<c_m$ take $r=\lfloor q\sqrt{\delta/c_m}\rfloor+1\le q$ in (5). Its right side strictly exceeds $\delta$; hence $K>Q/(2C_mr^m)$. Since $r/q\le q^{-1}+\sqrt{\delta/c_m}$, this is the desired lower order. For $\delta\ge c_m$, $K\ge1$ suffices for the order statement with an $m$-dependent constant.

## 6. The whole slack spectrum: achievability

Quantize each level into consecutive bins of length at most $g$ (last bin possibly shorter). With left edge $a$, mark the axis active when $a\le T_i\le a+g$. Outside this interval the nominal sign is known and hard for every possible level in the bin. Replace the bin by one of three symbols: inactive zero, inactive one, or active. The peak is at most $\max(3,\lceil q/g\rceil)^m$.

At the seal, if there are active axes, choose uniformly among the even words agreeing on all inactive signs. With none active, keep an even word or flip one uniformly chosen sign of an odd word. The rule is permutation symmetric, so worst fixed-query risk equals the mean. With at most one active axis it pays the exact floor: the only possible uncertain sign is inferred by parity and is no more expensive than the other hard signs. The excess in normalized mean loss on any row is at most 1. Independence and a union bound now give

$$
 R-R_*\le\Pr(\text{at least two active})
 \le {m\choose2}\left(\frac{g+1}{q-1}\right)^2.
$$

Set $a_0=(q-1)\sqrt{\delta/\binom m2}/2$ and $g=\max(1,\lfloor a_0\rfloor)$. If $g=1$ use §3 instead, in which case $\delta=O_m(q^{-2})$ and $Q/2$ fits the claimed order. Otherwise $g+1\le2a_0$ and $g\ge a_0/2$, so the risk bound is at most $\delta$ and the width is $O_m((q^{-2}+\delta)^{-m/2})$. Together with (5) this proves part 2.

## 7. A spare sealed bit and the role of packet order

With $m$ sealed bits take $L=2^{\lceil\log_2(4m)\rceil}\le q$ equal bins per level. Use the left endpoints as estimates and convert each to a single guessed sign when its threshold arrives. Each estimate crosses at most $q/L-1$ thresholds relative to the level, so excess above Bayes per coordinate is at most $(q/L-1)/(q-1)\le1/(4m)<(3+u^m)/(8m)$. Peak width is at most $L^m$.

For three coordinates use only two bins, estimates $q/4,3q/4$ according to the high bit. A level and its estimate differ by $s$ units, crossing $s$ thresholds, exactly one of them soft if $s>0$. Compared with the Bayes decision the extra conditional error summed over thresholds is $s-\frac14 1[s>0]$. Here $\mathbb E s=q/8$ and $\Pr(s>0)=1-2/q$. Hence

$$
 R_{\mathrm{three}}=\frac1{4q}+
 \frac{q/8-(1-2/q)/4}{q-1}
 =\frac{q^2+2}{8q(q-1)}<\frac16
 <R_*=\frac{q^3+3q-2}{6q^3}.
$$

The peak is at most three bits: replace a pending high bit by a sign bit on each threshold. Two peak bits would imply at most four labels at the seal, impossible at this target by part 1. Thus the peak is exactly three. At $q=32$, (3) gives $\lambda=62969/202500$; the two-sealed-bit optimum is $5477/32768$, while the three-bit rule achieves $513/3968$.

Lastly, in the interleaved order run §3 online, retaining the five-way status, processed sign/flag pairs, and at most one pending level. This needs at most $5\cdot4^{m-2}q$ states. Conversely an interleaved machine of width $K'$ can be emulated in delayed order: retain its state after $X_1$, buffer $X_2,\ldots,X_m$, and when $T_i$ arrives simulate the threshold transition and, if applicable, the next buffered level transition. There are at most $K'q^{m-1}$ states. No threshold or randomness is reused, and a composite transition is allowed by the model. Part 1 gives $K'>q/4$. The same offline floor (1) applies to either order. In particular terminal risk and the optimal number of sealed bits do not characterize peak workspace.

## 8. Strict noise floor and boundaries

The jitter model is informative but has hard rows and a Bayes error tending to zero as resolution increases. To remove both features let the unseen truth additionally be independently inverted with fixed probability $0<\rho<1/2$ after thresholding. No controller sees the inversion. For each controller, every coordinate error and hence the maximum transform by the same increasing affine map:

$$
 R^{(\rho)}=\rho+(1-2\rho)R.
$$

The same formula holds for the mean. Thus replace the floor by $\rho+(1-2\rho)R_*$ and the slack by $(1-2\rho)\delta$ in all comparisons, leaving the policies, widths and lower-bound arguments unchanged. For example $\rho=1/8$ gives conditional Bayes errors $1/8$ and $7/32$, both strictly between zero and one half. The result does not assume public access to perturbations, a data-dependent clock, or consistency of many adaptive queries. Nonuniform thresholds, correlated errors, arbitrary terminal rates, resource costs inside transitions, adaptive query selection and experiment acquisition are not covered by this theorem.
