# M3 on a growing uniform grid

Let $N=2^b$, $F(s)=s+e^s$, $L=\log 2$, and $\sigma=\sqrt r$. The source density is bounded above on the fixed support box. Write $Q_P=\{j/P:0\le j\le P\}$ and let all unmarked logarithms be natural. Constants below are independent of $P,r$.

## A logarithmically earlier saturation scale

For all sufficiently small $r$ and all $P\ge256$, the risk condition on $Q_P$ implies

$$
 N\ \ge\ c r^{-2}\min\{1,\sqrt{P\sigma}\,[\log(1/r)]^{1/4}\}. \tag{1}
$$

In particular, $P\sigma\sqrt{\log(1/r)}\ge c_0>0$ gives $b_*=2\log_2(1/r)+O_{c_0}(1)$. For $P=\lceil\varepsilon^{-\kappa}\rceil$, $0<\kappa<1/4$, (1) gives

$$
 b_*\ge (7/8+\kappa/2)\log_2(1/\varepsilon)
           +\tfrac14\log_2\log(1/\varepsilon)-O(1).
$$

The extra term diverges. The leading coefficient on this power-law family remains subject to the gap below.

### Selection and two estimates for a Gaussian shift

Apply the query selection in §1 of the [grid converse](../m2_m3_exact_frontier/NO_LOG_PROOF.md) to the $P$ queries $j/P$, $0\le j<P$. This step has no condition on $P\sigma$. For clarity, its input is the risk averaged over these queries. Freeze any independent seeds at a value attaining at most that average budget. Call a query good at a state if its risk over fresh noise is at most $256r^2$. The mean bad fraction is at most $1/256$. For each message pair consecutive actions in sorted order and discard pairs at distance $>16/P$ and any unmatched query. This costs at most $1/8+1/P$ of query mass. Discard a query if it or its partner is bad, costing at most $2/256$ in joint mass. Of the dyadic action bins down to depth $\lceil\log_2(4P)\rceil$, discard queries whose action lies in a bin of query mass $<|I|/8$ or bad-query mass $>\mu_m(I)/4$. The two families of maximal violating bins are separately disjoint and cost at most $1/8$ and $4/256$ on average. A fixed primary query $t_0$ thus retains source mass $>1/2$. For each retained message its partner $t_1$ is fixed, and

$$
 |d|=|a_1-a_0|\le16/P,\qquad |D|=|t_1-t_0|\ge1/P.
$$

On its retained states both queries are good. Every dyadic ancestor $I$ of $a_0$ through the specified depth has query mass $\ge|I|/8$ and bad fraction at most $1/4$ at each retained state. We may clip all readouts to $[-3,1]$. For the clipped readout $f$ at one message and query put $g(y)=\mathbb E f(y+\sigma G)$. If the target at a good state of mean $y$ is $A$, Cauchy–Schwarz with the likelihood ratio of $N(y',\sigma^2)$ against $N(y,\sigma^2)$ gives

$$
 |g(y')-A|\le16r\exp((y'-y)^2/(2\sigma^2)). \tag{2}
$$

Indeed the second moment of that ratio is $\exp((y'-y)^2/\sigma^2)$ by completing the square. At two good states with means separated by at most $2B$, using their midpoint in (2) bounds their target difference by $32r\exp(B^2/(2\sigma^2))$.

### Coarse exclusion followed by fine localization

Use the scales

$$
 W=\tfrac14\sigma\sqrt{\log(1/r)},\qquad H=\min(1,PW)/256 .
$$

Take $r$ small enough that $W\ge\sigma$. For each message put $w=v-a_0s$, and tile the $(s,w)$ plane by half-open rectangles of width $H$ and height $W$. Two retained states in one rectangle have $u=|s-s'|\le H$. If $u>0$, choose the largest dyadic width $h\le\min(1,W/u)$; it is greater than half that minimum, and $Ph\ge128$. The ancestor of $a_0$ of width $h$ is within the selected depth. Common good queries in it have mass $\ge h/16$ since the two states each lose at most a quarter of the ancestor mass. The number of these queries is at least $Ph/16\ge8$, hence two differ in $t$ by at least $h/32$. Their sensor means differ by at most $W+hu\le2W$ at each query. Subtract the two target differences to cancel $z-z'$ and use $F'\ge2$. The midpoint version of (2) gives

$$
 \min(u,W)\le 2048r\exp(W^2/(2\sigma^2))=2048r^{31/32}.
$$

For all sufficiently small $r$ the right side is $<\sigma\le W$. Thus $u<\sigma$ throughout the coarse rectangle, including $u=0$.

Now cut its $w$-interval into $\lceil W/\sigma\rceil$ strips of height at most $\sigma$. For any pair in one strip, at **every** query the sensor means differ by at most $\sigma+u\le2\sigma$. The full action interval is a retained ancestor, so at least half the queries are good at both states. Two of them differ by at least $1/3$ for $P\ge256$. Apply (2) at their midpoints with $B=\sigma$ and subtract again to obtain $u=O(r)$. At the good primary query this also gives $|z-z'|=O(r)$ by $F'\le3$. Each strip therefore carries retained mass at most $C\sigma r^2$, using the bounded density and the unit Jacobian of the shear. The whole rectangle carries at most $CW r^2$. This second use of the risk bound avoids multiplying the packet mass by the exponential in the coarse exclusion estimate.

### Extending the occupied rectangles

Take one retained point in each occupied rectangle for a given message. For every $(s',w')$ in that entire rectangle, the two means $w',w'-ds'$ are respectively within $W$ and $W+|d|H\le(17/16)W$ of the witness means. Let $g_i$ be the shifted readout at $t_i$. By (2), both errors are at most $16r\exp(2W^2/\sigma^2)=16r^{7/8}$. Subtract and divide by $D$, and use the bounded derivative of $F$ on $[-1,L+1]$. The result is

$$
 \left|F(s')-g_0(w')/D+g_1(w'-ds')/D\right|
       \le C(H+P r^{7/8}).
$$

First consider $PW\le 2$. Here $Pr^{7/8}/H\le512r^{7/8}/W=o(1)$ uniformly. The rectangles thus all lie in a sublevel set of tolerance $CH$. Its area is at most $C'\sqrt H$ by §4 of the [uniform curvature sublevel estimate](../m2_m3_exact_frontier/NO_LOG_PROOF.md), with $f=g_0/D$, $g=g_1/D$ on fixed intervals. The estimate is uniform in both measurable functions and in $d$. There are at most $C'/(W\sqrt H)$ disjoint full rectangles, so the retained mass per message is at most $Cr^2/\sqrt H$. Summing proves (1) in this range.

For $PW>2$ use the same coarse and fine localization with $H=1/256$. The full rectangles lie in a fixed bounded $(s,w)$ box of area $O(1)$, so a message meets $O(1/W)$ rectangles merely by their sizes. Their mass bound $CW r^2$ gives the claimed $N\ge c/r^2$ directly. Direct quantization of $z,F(s)$ to step $r/2$ gives $N\le C/r^2$.

## An explicit residue upper bound at the Gaussian guard scale

Put $\Delta=r/32$ and $B=K\Delta$ with $K=\lceil 128\sigma\sqrt{\log(e/r)}/\Delta\rceil$. Cache four indices:

1. The source interval of width $h=\sqrt B/8$ containing $s$, with left endpoint $s_i$, slope $d_i=F'(s_i)$ and intercept $c_i=F(s_i)-d_is_i$.
2. A midpoint quantization $q$ of $z-d_iv$ at step $B/8$.
3. The nearest integer $n_z$ to $z/\Delta$, reduced modulo $K$.
4. The nearest integer $n_u$ to $F(s)/\Delta$, reduced modulo $PK$.

Choose deterministic tie rules. At $t=j/P$, the rounded target $U=\Delta(n_z-(j/P)n_u)$ is known modulo $B$, since adding $PK$ to $n_u$ changes it by $-jB$. It differs from the true target $T$ by at most $\Delta$. Read at $a=t$ and compute $X=q+d_iY-tc_i$. Taylor's theorem and $d_i\le3$ give

$$
 |X-U|\le B/16+h^2+\Delta+3\sigma|G|.
$$

On $|G|\le\sqrt{8\log(e/r)}$ this is $<B/2$ for small $r$. Return the nearest member of the known arithmetic progression to $X$ and clip it to $[-3,1]$. The result is within $\Delta$ of the target on the guard event and at most 4 away on its complement. The Gaussian tail bound $2\exp(-4\log(e/r))$ gives MSE at most $r^2$ uniformly. The grid uses the noisy read to choose a residue representative. The final estimate therefore need not have the variance of the intermediate linear statistic.

For each anchor $F$ ranges over an interval of length at most $3h$. The number of realized $n_u$ residues on that anchor is at most $\min(PK,2+3h/\Delta)$. Consequently the same four-index code uses at most $C h^{-1} B^{-1} K\min(PK,h/\Delta)=C r^{-2}\min(1,P\sqrt B)$ messages at small $r$. This gives

$$
 N_*\le C r^{-2}\min\{1,P\sqrt\sigma\,[\log(e/r)]^{1/4}\}. \tag{3}
$$

For fixed denominator this upper bound and the fixed-endpoint lower bound agree through $O(1)$ bits. For any fixed set of real queries, the pinned finite-set construction uses separated projections of a finite constellation followed by noisy nearest-value decoding; the arithmetic-progression residue above uses the denominator of a uniform grid. See [Theorems M3.1 and M3.2](../stage8_math_optimal/theory/M1_M2_M3_M4_FRONTIER.md).

## Exact rate whenever the cache localizes the source coordinate

Suppose that, for each message and seed, its source values $s$ lie almost surely in one interval of width at most $h_*$, possibly different for each message. Then an arbitrary reader attaining the required grid risk satisfies

$$
 N\ge \frac{c r^{-2}}{1+h_*/\min(1,PW)}. \tag{4}
$$

Indeed the preceding coarse exclusion and fine localization proof gives retained mass at most $CW r^2$ per occupied rectangle for every $P\ge256$. The message's horizontal interval meets at most $2+h_*/H$ columns of the tiling. Its $w$ range has bounded length, hence meets $O(1/W)$ rows. Multiplying and summing over messages covering the retained mass $>1/2$ gives (4). Null exceptional source values may be removed before counting. This argument needs no further conditions on the message geometry, the actions or the readouts.

In particular, for $h_*\le C_0\sqrt W$, equation (4) gives

$$
 N\ge c_{C_0}r^{-2}\min(1,P\sqrt W).
$$

The upper construction has anchor width $\sqrt B/8=O(\sqrt W)$ and attains this bound within a constant factor. For any prescribed $C_0>0$, shortening its anchors to $\min(\sqrt B/8,C_0\sqrt W)$ increases their number by at most a constant factor and decreases the Taylor error. For the class of protocols localizing $S$ at this scale the exact exponent is $\min(1,7/8+\kappa)$. Any strict exponent improvement over (3) in the full model must use messages with wider $s$-ranges. More quantitatively, if $N\le r^{-2}/A$ with $A\to\infty$, (4) requires $h_*\ge c A\min(1,PW)$ for sufficiently small $r$.

**Localization using the read itself.** Equation (4) also holds if an auxiliary decoder can estimate $S$ from the same message, query, seeds and noisy observation with mean squared error at most $h_*^2$ averaged over the uniform law on the $P$ selected queries. This permits arbitrarily wide cache cells. To see this, perform the initial query selection jointly over the independent seeds, sources and queries (regard the fixed seed as part of the description of the message's action map). Remove also pairs $(x,t)$ at which the conditional squared error of the auxiliary estimate, averaged over noise, exceeds $256h_*^2$. Markov's inequality costs at most $1/256$ in joint mass. A fixed $t_0$ still retains mass $>1/2$ over seeds and sources. Clip the auxiliary estimate to $[0,L]$. Within each message, seed and primary $w$-bin of width $\sigma$, smooth that estimate at the bin midpoint. By (2) with target $S$ and error scale $h_*$, all retained $s$ in that bin lie within $16 e^{1/8}h_*$ of the resulting number. The row therefore meets $O(1+h_*/H)$ horizontal columns. Each resulting $H$-by-$\sigma$ rectangle has mass $O(\sigma r^2)$ for a fixed message and seed: the coarse exclusion for a pair uses only $u\le H$ and $|w-w'|\le W$, and the fine localization then applies since $|w-w'|\le\sigma$. There are $O(1/\sigma)$ rows per message. Summing and averaging over seeds proves (4). For $h_*=0$ the same proof uses an arbitrarily small positive bound.

For instance, suppose that for each message and seed the $P$ selected queries admit a permutation $\pi$ with no fixed point and with identical actions at $t$ and $\pi(t)$. Both reconstructions can be evaluated on the one observation. Subtract them, divide by $\pi(t)-t$, clip to the range of $F$, and apply $F^{-1}$ to estimate $S$. The denominator has magnitude at least $1/P$, and $F^{-1}$ has Lipschitz constant at most $1/2$. At fixed source and seed, uniform averaging over $t$ also averages the permuted risks uniformly. The triangle inequality in mean square thus gives auxiliary RMS at most $Pr$. If $PW\le1$, then $Pr/(PW)=r/W=o(1)$ in (4); if $PW>1$, (1) already gives saturation. Thus this form of action reuse costs $\Theta(r^{-2})$ messages.

## An elementary obstruction from separated target projections

Here is a counting obstruction that also covers nonlattice constellations. Fix $0<B\le1$ and a constant $C_0$. Consider protocols with the following geometric properties per message, conditionally on any independent seeds.

* The $(u,z)=(F(s),z)$ projection of the message is covered, up to null sets, by boxes of radius $C_0 r$ in the maximum norm around a set of centers $(U_i,Z_i)$. The $U_i$ lie in one interval of length $h_m\le C_0\sqrt B$ and the $Z_i$ lie in a fixed bounded interval.
* At every $(s,z)$, up to null sets, the set of $v$ values carrying the message has Lebesgue measure at most $C_0 B$.
* At every grid query $t$, two distinct values among the center projections $Z_i-tU_i$ are at least $B$ apart. Coincident projected values are allowed.

Every full-mass cover by $N$ such messages satisfies

$$
 N\ge c r^{-2}\min(1,P\sqrt B). \tag{5}
$$

In fact only $t=0$ and $t=1/P$ are needed for this class converse. Split the horizontal anchor into at most $1+2h_m/(PB)$ intervals of length at most $PB/2$, using one interval also when $h_m=0$. Within one interval two distinct centers cannot have equal height $Z$: their projection difference at $1/P$ would be nonzero of magnitude at most $B/2$. At $t=0$, all remaining heights are separated by at least $B$. The bounded height range therefore permits at most $C/B$ centers in that interval. Thus a message has at most $C(1+h_m/(PB))/B$ distinct centers. Since $F'\ge2$, the inverse image of each center box has $(s,z)$ area $O(r^2)$. Integrate the vertical $v$-section bound and multiply by the upper source density. The message mass is at most

$$
 C r^2\big(1+h_m/(PB)\big)\le C' r^2\big(1+1/(P\sqrt B)\big).
$$

The messages cover probability one, which proves (5), also after averaging over independent seeds.

The residue code above belongs to this class with its specified $B$. Use centers $(\Delta n_u,\Delta n_z)$ for rounded coordinate pairs realized by the message. Their boxes have radius $\Delta/2$. The rounded horizontal coordinates span at most $3h+\Delta=O(\sqrt B)$, and the rounded heights are bounded. For fixed $(s,z)$, the $q$-bin restricts $v$ to an interval of length at most $B/(8d_i)$. In a message, differences of $n_z$ are multiples of $K$ and differences of $n_u$ are multiples of $PK$, so at $j/P$ the projected-center differences are integer multiples of $B$. These checks include anchors touching the source boundary and queries with repeated projected values.

For $B\asymp\sigma\sqrt{\log(e/r)}$ with the guard constant used by the construction, (3) and (5) recover the same exact class count by an elementary argument using two projections. Changing only the arrangement of centers, including using nonlattice centers, cannot lower this exponent while keeping the three properties. The full model permits arbitrary measurable message cells.

For unrestricted codes and $0<\kappa<1/4$, the polynomial exponents in (1) and (3) remain $7/8+\kappa/2$ and $\min(1,7/8+\kappa)$. The lower bound uses good queries at multiple action widths for packet localization. Only the subsequent curvature condition uses the fixed primary query and its nearby-action partner.
