# One noisy read on moving finite query sets

## Model, normalizations and the two exponent questions

Write $L=\log 2$, $u=F(s)=s+e^s$, $T_t=z-tu$, $r^2=\varepsilon$ and $\sigma=\sqrt r$. The source has a probability density bounded above on $[0,L]^2\times[0,1]$ in coordinates $(s,v,z)$. The encoder sends a finite message before learning $t$. The decoder chooses $a(m,t)\in[0,1]$, sees one $v-a(m,t)s+\sigma G$ with fresh standard Gaussian $G$, and estimates $T_t$. Independent protocol seeds are allowed. The requirement is $\sup_{t\in T}\mathbb E|\widehat T_t-T_t|^2\le r^2$. Let $N_*(T;r)$ be the minimum alphabet size and $b_*=\lceil\log_2 N_*\rceil$. Define $N_{\rm worst}(P;r)=\sup_{T\subset[0,1],\,|T|=P+1}N_*(T;r)$. The set in this supremum can vary with $r$. Allowing sets without endpoints does not weaken any lower bound obtained by exhibiting a set with endpoints.

Use $W\asymp\sigma\sqrt{\log(1/r)}$. In a converse its leading constant may have to be small, and in a construction the guard $B\asymp W$ has a large leading constant. For $P=\lceil\varepsilon^{-\kappa}\rceil$, $0<\kappa<1/4$, the bounds for unrestricted codes established here and in the cited baseline imply the following. Each interval bounds the liminf from below and the limsup from above, without asserting that they coincide.

| query geometry | interval for $\log N_*/\log(1/\varepsilon)$ |
|---|---|
| uniform $Q_P=\{j/P:0\le j\le P\}$ | $[7/8+\kappa/2,\ \min(1,7/8+\kappa)]$ |
| supremum over all $P+1$ points | $[7/8+\kappa/2,\ 1]$ |
| infimum over all $P+1$ points containing both endpoints | $\{7/8\}$ |

The last row follows by clustering the other queries near zero and using the endpoint converse. The worst-case upper bound uses the quantized pair $(z,u)$ and the lower bound uses the uniform grid. The proofs below sharpen the picture for specified geometries and specified protocol families. They leave both unrestricted intervals in the first two rows open. [Grid converse](../m2_m3_exact_frontier/NO_LOG_PROOF.md) · [Point-set comparisons](../m2_m3_exact_frontier/GRID_INCIDENCE.md) · [Guard-scale bounds](../m2_m3_sharp_closure/M3_SHARP.md)

### Why curvature cancellation does not provide the fine residue

Within an anchor of width $h$, put $d=F'(s_0)$, $k_0=F(s_0)-ds_0$, $R(s)=F(s)-ds-k_0$. Taylor gives $0\le R\le h^2$ on the support. At action $a=t$, a quantized value $q$ of $z-dv$ gives
$$
q+dY-tk_0=T_t+(q-z+dv)+tR(s)+d\sigma G .
$$
This yields a *coarse* estimate within $B/2$ with a sufficiently large Gaussian guard, $h\le c\sqrt B$, and coarse mesh $cB$. Even perfect knowledge of $R$ in this statistic leaves the sensor noise and the coarse cache error. For a concrete failure of the residual-only fine step, take $s=s_0$, move $v$ by $\delta$ and $z$ by $d\delta$ in the interior, with $\delta\asymp\sigma$. The coarse value $z-dv$ and residual are identical. At $t=0$ the observations have overlapping Gaussian laws and the targets differ by order $\sigma$. If $z\bmod B$ is also sent, this particular pair is resolved, but an unknown linear term in $F$ remains for nonzero $t$.

With rounding step $\Delta\asymp r$, the two transmitted fine indices are $n_z\bmod K$ and $n_u\bmod(PK)$, for $K=B/\Delta$ integral. The lift $(n_z,n_u)\mapsto(n_z+K\ell,n_u+PKk)$ changes the rounded target at $j/P$ by $B(\ell-jk)$. Rounding $u$ costs at most $\Delta/2$ in the unscaled variable. Equivalently $u/P\bmod B$ uses step $\Delta/P$ on an interval of length $B$. Both counts are $PB/\Delta$. The realized horizontal count on an anchor is also bounded by $O(1+h/\Delta)$. At $h\asymp\sqrt B$ the count is
$$
O\!\left({1\over h B}{B\over r}\min\{PB/r,h/r\}\right)
=O\!\left(r^{-2}\min\{1,P\sqrt B\}\right).
$$
Taking $B$ larger only increases this bound until the direct-cache branch. Reducing the gain for small $t$ can help those queries; a single common-gain tangent predictor spanning both endpoints has $|c|\ge F'(s_0)$ for exact tangent matching, since $|a_1-a_0|\le1$. This statement about the predictor does not constrain all nonlinear readers. [M6 construction with $2B$ at three queries](../stage8_math_optimal/theory/M6_M7_T11_HOST_FRONTIER.md) · [Grid construction and Gaussian tail constants](../m2_m3_sharp_closure/M3_SHARP.md)

There is a finite arithmetic obstruction to using a smaller approximate denominator in this same lift. If $q$ is an integer and $\max_{0\le j\le P}{\rm dist}(jq/P,\mathbb Z)<1/3$, then $P\mid q$. In fact choose the nearest integers $k_j$. The integer $k_{j+1}-k_j-k_1$ has absolute value less than one by the three residual bounds. Induction gives $k_P=Pk_1=q$. Equality at $1/3$ is possible for $P=3,q=1$. For a hypothesized lift of horizontal period $qB$, an unknown wrap offset $k-\ell$ contributes at most $B|k-\ell|\,{\rm dist}(qt,\mathbb Z)$ after subtracting an integral period. The obstruction concerns this uniform phase criterion. It does not imply that every working code must satisfy the criterion.

The baseline localized converse uses a different width $H\asymp\min(1,PW)$, the **width of an exclusion rectangle**, independent of the chosen curvature anchor. After selecting a good primary query $t_0$, in each row of $w=v-a_0s$ of width $\sigma$, one horizontal interval of width $H$ carries at most $C\sigma r^2$ retained mass from one message. Its proof uses simultaneous good queries at a sequence of action scales. If every message restricts $s$ to an interval of length $h$, a row meets $O(1+h/H)$ columns. There are $O(1/\sigma)$ rows. This yields $N\gtrsim r^{-2}/(1+h/H)$, which at $h=O(\sqrt W)$ matches the grid upper bound. Without that hypothesis the previous curvature argument bounds the *area* of all occupied $H$-by-$W$ rectangles by $O(\sqrt H)$. This yields only $N\gtrsim r^{-2}\sqrt H$. Also, sorting actions gives $|a_1-a_0|\le16/P$ and $|t_1-t_0|\ge1/P$; the partner need not be adjacent in query order. [Selection and occupancy proof](../m2_m3_sharp_closure/M3_SHARP.md)

### Testing the residual-only code at its actual mean squared error

There is also an integrated obstruction to the proposed replacement of the horizontal fine index by $R(s)$ rounded at step $\Delta_R$. Retain the anchor of width $h$, and allow the other indices to be **arbitrary functions of the anchor, $v,z$, and the seed**. Thus the test covers sending the full $z$, a fine $z$ residue and any coarse precision for $z-dv$. Suppose that after fixing the anchor, $v,z$ and seed, these indices together with the residual quantizer partition the anchor into at most $K$ intervals of constant message, counting disconnected components separately. Let $R_1$ denote the achieved **RMS** at $t=1$. For $0<h,\sigma\le1$ every reader satisfies
$$
 R_1\ \ge\ {c\over \sigma^{-1}+K/h}. \tag{4}
$$
Indeed the joint mass of seed-source pairs with conditional RMS over fresh noise at most $2R_1$ is at least $3/4$ (if $R_1=0$, use an arbitrarily small threshold). Fix a seed and $v,z$. There are $O(K/h)$ intervals on the entire horizontal support. Refine by the regular mesh of width $\sigma$: in one dimension each additional cut adds at most one positive-length interval. The total is $O(K/h+1/\sigma)$. In a resulting piece two good states have the same message and means separated by at most $\sigma$; the two-normal bound used in (1) gives $|F(s)-F(s')|\le C R_1$. Since $F'\ge2$, the good horizontal section there has length $O(R_1)$. Integrate over the fixed $v,z$ box and seeds using the upper density bound. The total good mass $3/4$ gives (4).

On each side of $s_0$, $R(s)$ is monotone and its range on the anchor is at most $h^2$. Its ordinary uniform quantizer therefore gives $K\le C(1+h^2/\Delta_R)$, including the case of an interior anchor center. For $h\asymp\sqrt W$, $\Delta_R\asymp r$, (4) gives $R_1\gtrsim r/h$, so even its MSE at a single query exceeds the required $r^2$ by a diverging factor. Conversely $R_1\le r$ forces $\Delta_R=O(hr)$ in this architecture because $r/\sigma+r/h=o(1)$. For a full anchor, $F''\ge1$ gives residual range at least $h^2/8$ (one end is at least $h/2$ from the tangent point). Such a fine residual mesh uses order $h/r$ or more horizontal bins. The disconnected repetitions produced by a wrapped $F(s)$ index are precisely what a count of distinct message values alone would miss.

## A multi-query converse on collision cycles

For fixed seed and message let $x_i=(s_i,v_i,z_i)$, $u_i=F(s_i)$, $\mu_{it}=v_i-a_t s_i$, and let $R_{it}$ be the conditional MSE over fresh noise. An edge $i\to j$ labelled $t$ has drift $d_{ijt}=t(u_j-u_i)$ and residual $z_j-z_i-d_{ijt}$. Each edge refers to one query in two possible source states. No reader in this proof receives multiple observations.

**Gaussian cycle inequality.** For any nonempty finite closed walk $C$ of such edges let $D_C=\sum_{e\in C}d_e$, and put $\alpha_e=\Phi(-|\mu_{it}-\mu_{jt}|/(2\sigma))$. Then, counting occurrences with multiplicity,
$$
 {D_C^2\over\sum_{e\in C}1/\alpha_e}
 \ \le\ \sum_{(i,j,t)\in C}(R_{it}+R_{jt}).
 \tag{1}
$$
Indeed for two normal densities $p,q$ the minimum of $p(y)(f-A)^2+q(y)(f-B')^2$ at each $y$ is $\frac{pq}{p+q}(A-B')^2$. Integrating uses $pq/(p+q)\ge\frac12\min(p,q)$, and the integral of the latter minimum is $2\alpha_e$, by splitting at the midpoint of the two means. The $z$-increments telescope. Weighted Cauchy–Schwarz gives (1). This argument also allows a conditional randomized readout by averaging its squared error.

One can use fractional counts of cycles. For nonnegative weights on finitely many walks, if the sum of weights over all endpoint incidences at $(i,t)$ is at most $p_{it}$, multiplying (1) by those weights gives a lower bound on $\sum p_{it}R_{it}$. For continuous sources the same statement holds for a nonnegative measure on labelled cycles whose endpoint-incidence measure is dominated by the source-query law (including seed and message). Integrate the pointwise nonnegative inequality and apply that domination. Producing such a measure with sufficiently large integrated drift is an additional problem.

**Exact finite bin LP.** Fix finitely many base points $(s_i,v_i)$, actions, and a partition into sensor bins at each query. Take $u_i$ as prescribed. Allow arbitrary real heights $z_i$ and one arbitrary real output for each query-bin pair. The least possible worst absolute error for these unknowns is
$$
 E_*={1\over 2}\max_C {|\sum_{e\in C}t_e(u_{j_e}-u_{i_e})|\over |C|},
 \tag{2}
$$
where each bin gives both orientations between every distinct pair in it. Parallel edges of different query labels are kept; the empty maximum is zero. To prove necessity, values in one bin must have spread at most $2E$, and the height differences telescope. Conversely introduce directed lower bounds $z_j\ge z_i+d_{ijt}-2E$. At the right-hand side of (2) no cycle has positive adjusted weight. The maximum adjusted weight of a path ending at $j$ starting anywhere, including the length-zero path, is finite and attained with at most $n-1$ edges because cycles can be removed. These maxima satisfy every directed bound by appending its edge. In each bin use the midpoint of the extreme target values. This realizes $E$. Decomposition of a walk at a repeated vertex shows a maximizing nonzero mean is attained by a nonempty simple cycle of length at most $n$, including two-edge cycles. This proves the dynamic-programming length cutoff. The heights in this LP are free, and binning the sensor is a finite auxiliary model. Formula (1) is the bridge in the necessary direction for noisy measurements.

**A triple that every two-query subproblem misses.** Use $(s_i,v_i)=(0,1/4),(1/4,1/4),(1/2,1/2)$ with $a_t=t$ at $0,1/2,1$. At width $1/32$ the only shared bins occur on edges $1\! \to\!2$ at $0$, $2\!\to\!3$ at $1$, $3\!\to\!1$ at $1/2$, with equal means on each. Any two queries leave a forest after reversing duplicate orientations, so (2) gives zero. With all three,
$$
 E_*={F(0)+F(1/2)-2F(1/4)\over 12}={(e^{1/4}-1)^2\over12}>0 .
$$
The midpoint identity cancels the affine part of $F$. Each two-query minimization is allowed to choose its own heights. For the same three base points, $a_t=1/4$ at all three queries separates all sensor bins and gives finite LP value zero. This is an explicit obstruction to extrapolating a fixed-action example to all schedules.

**Triangle with arbitrary actions.** For edges $12,23,31$, write their actions $a,b,c$ and queries $A,B',C'$, respectively. Assume $a<b$, $A<B'$, $c\in[a,b]$, $C'\in[A,B']$, and put $\lambda=(c-a)/(b-a)$, $\nu=(C'-A)/(B'-A)$. Suppose each sensor difference is at most $S_0$ and each target difference at most $E_0$. Telescoping $v$ gives
$$
 |s_2-\lambda s_1-(1-\lambda)s_3|\le3S_0/(b-a).
$$
Telescoping $z$ gives the analogous bound $3E_0/(B'-A)$ for $u_2-\nu u_1-(1-\nu)u_3$. Convexity of $F(s)-s^2/2$ and $F'\le3$ therefore imply
$$
 \tfrac12\lambda(1-\lambda)|s_1-s_3|^2
 \le {9S_0\over b-a}+{3E_0\over B'-A}
       +3|\lambda-\nu|\,|s_1-s_3|.
 \tag{3}
$$
Indeed insert $F(s_2)$ in the strong Jensen gap at $\lambda s_1+(1-\lambda)s_3$, then change the weight on the two endpoint ordinates from $\lambda$ to $\nu$. When both spans and $\lambda(1-\lambda)$ are bounded below, and $\nu=\lambda$, a good triangle has span $O(\sqrt{S_0+E_0})$. Action order and normalized query order need not agree in general. Even aligned actions supply this bound only for triples **on the required edges**.

Conditioning on a third sensor bin alone does not construct the cycle. In a primary shear rectangle of width $H$ and height $W$, the third mean $w-(a_2-a_0)s$ has full image width $W+|a_2-a_0|H$. For $|a_2-a_0|\asymp1$, $H\asymp PW$, its image meets order $P$ bins of width $W$, or more bins at width $\sigma$. The small horizontal diameter resulting from two transverse bin conditions has to be multiplied by the number of joint bins actually occupied. Sparse occupied sets can lack the closing edges needed in (3).

## Uniform grids and messages near a convex or concave graph

Write $u=F(s)$ and $W=\sigma\sqrt{\log(1/r)}/4$. Suppose that for every seed and message the realized $(u,z)$ lie, up to null sets, in
$$
             |z-\phi(u)|\le h
$$
for one continuous convex or concave function on the closed range of $u$. The functions can depend on the seed and message, with measurable descriptions. Neither the slope nor the horizontal diameter is bounded. For all sufficiently small $r$ and all sufficiently large $P$, an arbitrary grid reader then satisfies
$$
 N\ \ge\ \frac{c r^{-2}}{1+(h+r)/\min(1,PW)}. \tag{G}
$$
Moreover, if $N_{\rm graph}(h)$ is the minimum in this class, there is a matching construction throughout $r\le h\le\sqrt W$:
$$
       N_{\rm graph}(h)\asymp r^{-2}\min(1,PW/h). \tag{G'}
$$
In particular $h\asymp\sqrt W$ gives the exact restricted exponent $\min(1,7/8+\kappa)$. The upper construction uses horizontal strips, the special case of constant $\phi$.

*Proof of (G).* Split the domain at a minimizer of $\phi(u)-u/2$ in the convex case, or at a maximizer in the concave case. On one piece all secant slopes of $\phi$ are at most $1/2$ and on the other all are at least $1/2$. This follows from the monotonicity on either side of the extremum; ties can be assigned to either eligible side. At least one of these two types has joint seed and source mass $\ge 1/2$. For the low-slope type take the fixed grid subinterval $I=[3/4,1]$; for the high-slope type take $I=[0,1/4]$. On the chosen piece each $u\mapsto\phi(u)-tu$, $t\in I$, has absolute secant slopes at least $1/4$.

Here are the selection details, since the more frequent piece can vary with the message. Draw a query uniformly from the $n\asymp P$ indices in $I$, independently of source and seeds. A query is good at a seed and source if its conditional risk over fresh noise is at most $4096r^2$. The mean bad fraction is at most $1/4096$. For each seed and message use the dyadic action bins through depth $\lceil\log_2(4P)\rceil$ and their empirical query law $\mu$. Discard a primary query when any ancestor $J$ of its action has $\mu(J)<|J|/32$, or when more than a quarter of that ancestor's mass is bad at the source. Maximal violating bins in each family are disjoint. The first deletion costs at most $1/32$; the second costs at most four times the mean bad fraction. Also discard a bad primary query. These deletions cost less than $1/8$ in the full joint law. Intersecting with the chosen type and averaging fixes a primary $t_0$ with retained seed-source mass at least $3/8$.

For completeness, put $w=v-a(m,t_0)s$, $H=\min(1,PW)/65536$. Two good states at a shared query with sensor means within $2B'$ have target difference at most $C r\exp((B')^2/(2\sigma^2))$. Indeed the Gaussian-shift likelihood ratio at their midpoint has second moment at most $\exp((B')^2/\sigma^2)$, so Cauchy–Schwarz bounds each deviation of the midpoint mean readout from its target. In one horizontal $w$-row of height $\sigma$ this test at $t_0$ gives $|\Delta(z-t_0u)|\le Cr$. The secant bound and the two vertical tube errors therefore imply $|\Delta u|\le 4(Cr+2h)$. Since $F'\ge2$, the entire row meets $O(1+(h+r)/H)$ columns of width $H$ in $s$.

Each intersection of one row and one column has mass $O(\sigma r^2)$. To verify this uniformly on the subgrid, take two retained states there with $d_s=|\Delta s|>0$, and choose the largest dyadic width $b\le\min(1,W/d_s)$. It occurs in the selected tree. At least $nb/64$ indices at this ancestor are good at both states. For sufficiently large $P$ this is at least two, since $d_s\le H$, $n\ge P/4$, and $b>\min(1,W/d_s)/2$. Their query span is at least $c b$ by the original mesh $1/P$. At these queries the means differ by at most $\sigma+b d_s\le2W$. Subtract the two target differences to get $\min(d_s,W)\le Cr\exp(W^2/(2\sigma^2))=Cr^{31/32}<\sigma$. Hence $d_s<\sigma$. Now *all* means differ by at most $2\sigma$; at least half of the full subgrid is good in common by the root ancestor test. Two such queries have separation bounded below by an absolute constant. The same subtraction at scale $\sigma$ gives $|\Delta s|=O(r)$, and the primary target gives $|\Delta z|=O(r)$. The shear has unit Jacobian, proving the mass bound. There are $O(1/\sigma)$ rows per message. Sum the bounds over messages and integrate over the independent seeds to obtain (G). This proof uses the localization argument in [M3_SHARP.md](../m2_m3_sharp_closure/M3_SHARP.md) on a subinterval of fixed length.

*Construction for (G').* Use the guarded grid residue code in [M3_SHARP.md](../m2_m3_sharp_closure/M3_SHARP.md): its fine mesh is $\Delta=r/32$, its period is $B=K\Delta\asymp W$ with a sufficiently large guard constant, and its $s$-anchor has width $h_s=\sqrt B/8$ with left endpoint $s_i$. In particular $h\le C h_s$. In addition send a $z$-anchor with left endpoint $z_k$ and width $h$. Write $d_i=F'(s_i)\in[2,3]$ and $q$ for $z-d_iv$ rounded to the nearest multiple of $B/8$. Transmit the integer index of $q$ modulo $M$, where
$$
 M=\left\lceil 128(h+h_s+B)/(B/8)\right\rceil.
$$
Keep the original two fine residues of the rounded $z/\Delta$ and $F(s)/\Delta$, modulo $K$ and $PK$ respectively.

At $t=j/P$ take $a=t$. Given the same noisy $Y$ used by the grid code, compute $q_0=z_k-d_i(Y+t s_i)$. On $|G|\le\sqrt{8\log(e/r)}$,
$$
 |q-q_0|\le B/16+h+3h_s+3\sigma |G| < M(B/8)/2
$$
for the guard constant of the cited construction. Thus nearest lifting of the additional residue recovers $q$ exactly. Now $q+d_iY-t(F(s_i)-d_is_i)$ differs from the rounded target by at most $B/16+h_s^2+\Delta+3\sigma |G|<B/2$, by Taylor's theorem. Nearest lifting of that target from its known residue gives target error $\le\Delta$. Clipping to $[-3,1]$ bounds the squared loss on the common guard complement by 16, whose probability is at most $2(r/e)^4$. Both lifts use the same sample and the same guard event.

The two anchors and the extra residue together have at most $C h_s^{-1}h^{-1}(h_s/B)$ combinations. The two fine residues have at most $C(B/r)(PB/r)$ combinations, even counting unrealized ones. Their product is $O(r^{-2}PB/h)$. A direct quantization of $u,z$ at step $r/2$ has $O(r^{-2})$ messages and lies in horizontal strips of half-width at most $h$, since $h\ge r$. Taking the smaller count proves the upper bound. For the lower bound, (G) gives (G') because $h+r\le2h$, $h\le1$, and $B\asymp W$.

## A moving three-point test for the worst set

Let $D_F=F(L)-F(0)$, fix $b=1/(8(1+D_F))$, and put $\tau=bB$, where $\sigma\le B\le 1$. Any family of $P+1$ points containing $\{0,\tau,1\}$ has the following property. Suppose for each seed and message there exists a set of heights, mutually separated by at least $B$, such that every realized $z$ is within $K r$ of a height, up to null sets. Then
$$
                              N\ge c_K r^{-2}. \tag{Z}
$$
Arbitrary actions and measurable readouts are allowed, and the $s$ support may be disconnected. A direct cache of $z,F(s)$ attains the reverse order and has one height per message. This solves the worst exponent in the stated height class, including common $z$-residue caches at their Gaussian guard scale.

*Proof.* Retain states and seeds good at both $\tau,1$, for example with each conditional risk at most $16r^2$. Their joint mass is at least $7/8$ by Markov's inequality. In a width-$\sigma$ row of $w_\tau=v-a(m,\tau)s$ the midpoint Gaussian test gives $|\Delta(z-\tau u)|\le Cr$. Hence $|\Delta z|\le Cr+\tau D_F$; the two height centers are at distance at most $(2K+C)r+B/4<B$ for small $r$, uniformly for $B\ge\sigma$. They coincide. Thus $|\Delta z|\le2Kr$, and $|\Delta s|\le C_K r/\tau\le C'_K\sigma$. At query $1$ the mean difference is now at most $\sigma+|\Delta s|$. Another use of the midpoint test gives $|\Delta(z-u)|\le C''_K r$ and so $|\Delta s|=O_K(r)$. Each row has mass $O_K(\sigma r^2)$ by the unit shear Jacobian. Summing the $O(1/\sigma)$ rows per message proves (Z). The decoder need not actually compute height centers. Their separation is a hypothesis on the cache.

There is also a purely geometric, stable form of the three-projection calculation. Suppose a set of centers $(U_i,Z_i)$ is in a fixed bounded box, with $U_i$ in the range of $F$. At every one of $0,\tau,1$, every absolute pairwise projection difference belongs to $[0,e]\cup[B,\infty)$. Assume $e=O(r)$ and $e/B^2\to0$. Whenever $|\Delta Z|\le e$, the difference at $\tau$ is bounded by $e+\tau D_F<B$, so it is at most $e$, giving $|\Delta U|\le2e/\tau$. At query 1 the difference is at most $e+2e/\tau<B$, hence at most $e$; this yields $|\Delta U|\le2e$. For small $r$, the relation $|\Delta Z|\le e$ is transitive since $2e<B$ and intermediate gaps are excluded at 0. There are $O(1/B)$ classes, each of diameter $O(e)$ in both coordinates. If their radius-$O(r)$ center boxes cover a message and its $v$-sections have length $O(B)$, the mass is consequently $O(r^2)$. This argument accommodates projected values that agree only to the reconstruction tolerance. Neither this dichotomy nor the height assumption in (Z) follows for general measurable caches.

## A limitation of a scalar multi-query Fourier test

For $k\ge2$ distinct actions $a_1,\ldots,a_k$, every polynomial in $s$ of degree $<k$ is exactly a sum $\sum_i G_i(w-a_i s)$ of univariate polynomials. To see this for $s^d$, choose any $d+1$ actions. Lagrange interpolation of $x^j$ at these nodes, followed by extraction of the coefficient of $x^d$, gives weights $c_i=1/\prod_{\ell\ne i}(a_i-a_\ell)$ on the subset, with $\sum_i c_i a_i^j=0$ for $j<d$ and 1 for $j=d$. The binomial theorem now gives $\sum_i c_i(w-a_i s)^d=(-s)^d$; use zero weights outside the subset and add the monomials.

Take the Taylor polynomial of $F$ at an interior $s_*$ through degree $k-1$. The remainder is bounded by $C_k|s-s_*|^k$ on the source interval. Consequently the sublevel set $|F(s)-\sum_iG_i(w-a_i s)|\le\eta$ can have area at least $c_k\eta^{1/k}$ on a fixed rectangle for small $\eta$. Already for three actions $0,1/2,1$, the identity $w^2-2(w-s/2)^2+(w-s)^2=s^2/2$ permits quadratic cancellation. A proposed uniform $O(\sqrt\eta)$ estimate for a *single* unrestricted three-ridge sublevel would fail. This example leaves intact arguments that impose separate, compatible target constraints at each query.

## A separated sample in a shrinking cloud

Let the query set contain $n\ge256$ points $t_0',\ldots,t_{n-1}'$ with mutual distances at least $\eta/n$, $0<\eta\le1$. Suppose it also contains a query $t_\star$ at distance at least $d_\star>0$ from each of these points. Extra queries impose no further hypotheses. Let $0<A\le1$ be an upper bound on the diameter of the actions on the sample of $n$ queries, separately in every message and seed. The choice $A=1$ always works. Fix $0<\gamma<1/2$, and suppose

$$
 \eta\ge r^{1/2-\gamma},\qquad
 W=c_\gamma\sigma\sqrt{\log(1/r)},\qquad
 H=\tfrac1{256}\min(1,nW/A).
$$

Here and below $\log$ in guard widths is natural. For example, take $c_\gamma=\sqrt{\gamma}/4$. For all sufficiently small $r$, uniformly over the sample, $n,A,\eta$, every admissible code satisfies

$$
 N\ \ge\ c\,r^{-2}\min(1,\sqrt{nW/A}).
 \tag{C1}
$$

The constants and smallness threshold may depend on the source box, density bound, $d_\star$ and $\gamma$. If the cluster actions all coincide, any positive upper bound $A$ can be used. This statement concerns the actual number of separated sample points, which can be smaller than the total query count.

**Proof.** Freeze the independent seeds at an outcome where the sum of the sample-average risk and the risk at $t_\star$ is at most $2r^2$. At a source state call a query bad when its conditional MSE over the fresh noise exceeds $1024r^2$. The average bad fraction over the sample and the bad probability of the extra query are each at most $1/512$. Clip all readouts to the target range. In each message normalize the sampled actions to $\alpha=(a-a_{\min})/A\in[0,1]$. Pair consecutive normalized actions, omitting any unmatched query and pairs with gap larger than $16/n$. This costs at most $1/n+1/8$ of sample indices. Discard a candidate if it or its partner is bad, losing at most $2/512$ in joint source-index probability.

For the dyadic ancestors of its normalized action down to depth $\lceil\log_2(4n)\rceil$, discard a candidate if on some ancestor $I$ the sample mass is below $|I|/8$ or the fraction bad exceeds $1/4$. In either test the maximal offending bins are disjoint, costing respectively at most $1/8$ and four times the bad fraction with expectation at most $4/512$. Exclude also states bad at $t_\star$, losing at most $1/512$. Some fixed primary query $t_0$ retains source mass $>1/2$. Its partner $t_1$ depends on the message, with $|a_1-a_0|\le16A/n$ and $|t_1-t_0|\ge\eta/n$. Both are good on the retained states of that message. This is the selection in [the grid converse](../m2_m3_exact_frontier/NO_LOG_PROOF.md), on the normalized action axis.

Tile $(s,w=v-a_0s)$ in full half-open $H\times W$ rectangles. Two retained states there have $u=|s-s'|\le H$. If $u>0$, choose the largest dyadic $h\le\min(1,W/(Au))$. Then $nh\ge128$, and the retained ancestor of width $h$ supplies at least $nh/16$ common-good queries. Two differ in query by at least $\eta h/32$, using the stipulated minimum spacing. Their sensor means each differ across the states by at most $W+Ahu\le2W$. At good states with means within $2b$, the targets differ by at most $64 r\exp(b^2/(2\sigma^2))$. Indeed, the smoothed readout at the midpoint differs from each target by at most its conditional RMS times $\exp(b^2/(2\sigma^2))$, by Cauchy–Schwarz on the Gaussian likelihood ratio. Subtracting the target differences at the two queries and using $F'\ge2$ gives

$$
 \min(u,W/A)\ \le\ C r\exp(W^2/(2\sigma^2))/\eta=o(\sigma).
$$

The little-oh is uniform by $2c_\gamma^2<\gamma$, and $W/A\ge\sigma$ eventually. Hence $u<\sigma$. Split each rectangle vertically into $\lceil W/\sigma\rceil$ strips of height at most $\sigma$. At $t_0,t_\star$ the two means of points in the same strip differ by at most $2\sigma$ at each query. The midpoint estimate now gives differences $O(r)$ at each target. Since $|t_0-t_\star|\ge d_\star$ and $2\le F'\le3$, the diameters in $s$ and $z$ are $O_{d_\star}(r)$. Each strip thus carries mass at most $C\sigma r^2$ by the unit shear Jacobian and upper density bound, and the full rectangle carries at most $CW r^2$.

When $nW/A\ge1$, a message meets $O(1/W)$ rectangles, which proves saturation. Otherwise extend from one retained witness in each occupied rectangle to every point $(s',w')$ of that rectangle. At the primary and partner, the new means $w', w'-(a_1-a_0)s'$ are within $2W$ of the respective witness means. With $g_i$ the Gaussian-smoothed readouts and $D=t_1-t_0$, the shifted-readout bound gives

$$
 \left|F(s')-
  \frac{g_0(w')-g_1(w'-(a_1-a_0)s')}{D}\right|
 \le C\big(H+(n/\eta)r\exp(2W^2/\sigma^2)\big)\le C' H .
$$

The first term uses bounded $F'$ on the slightly enlarged fixed domain. For the last inequality use $H=nW/(256A)$, $A\le1$, and $r\exp(2W^2/\sigma^2)/\eta=o(\sigma)$. Section 4 of [the grid converse](../m2_m3_exact_frontier/NO_LOG_PROOF.md) bounds this sublevel area on that fixed domain by $C\sqrt H$, uniformly in the functions and action difference (use the trivial area bound for tolerance at least one). The disjoint occupied rectangles number at most $C/(W\sqrt H)$ per message. Multiplication by their mass bound and summation over the retained half of the source prove (C1).

For example, take the $P$ points $j\eta/P$, $0\le j<P$, and the endpoint $1$, with $\eta=r^\beta$ and $0<\beta<1/2$. They converge in Hausdorff distance to $\{0,1\}$, while (C1) with $A=1$ still gives the uniform-grid lower exponent $7/8+\kappa/2$ for every fixed $0<\kappa<1/4$, including the positive quarter-log-log term in bits. If actions on that cloud have range $O(\eta)$, (C1) saturates as soon as $P W\gtrsim\eta$. The unrestricted assertion in this example is the lower bound with $A=1$.

## Queries close to a reference grid

Suppose every $t\in T$ is within $\eta\ge0$ of some $q=j/D$, $0\le j\le D$, $D\ge1$ integer. Let $B\asymp\sigma\sqrt{\log(e/r)}$ have a sufficiently large fixed guard constant. There is an unrestricted code with

$$
 N\le C r^{-2}\min\!\left\{1,\ D\max\!\left(\sqrt B,\frac{B\eta}{r}\right)\right\}.
 \tag{C2}
$$

This includes exact grids and arbitrarily many perturbed points per reference query. To prove it, choose a nearest $q$ with a deterministic tie rule. Use the four-index residue code of [M3_SHARP.md](../m2_m3_sharp_closure/M3_SHARP.md) for this denominator, with fine step $\Delta=r/128$, guard $B$ rounded up to a multiple of $\Delta$, and anchor width $h=\min(\sqrt B/8,r/(32\eta))$, omitting the second term when $\eta=0$. The encoder gives the anchor with reference $s_i$, the coarse $z-F'(s_i)v$ bin of width $B/8$, and the rounded $z,F(s)$ indices modulo $B/\Delta,DB/\Delta$, respectively. At query $q$, use action $q$. Taylor's bound $|F(s)-F(s_i)-F'(s_i)(s-s_i)|\le h^2$, coarse rounding and the Gaussian guard ensure the correct lift on $|G|\le\sqrt{8\log(e/r)}$, exactly as in the cited code. There its absolute error is at most $\Delta$. For the actual query return the lift minus $(t-q)F(s_i)$, clipped to the fixed target range. The extra error is at most $3\eta h\le3r/32$. The squared range diameter times the tail probability is $O(r^4)$, so the risk is at most $r^2$.

If $D B/h<1$, then $h>B\gg\Delta$. There are $O(1/h)$ anchors, $O(1/B)$ coarse bins per anchor, and $O((B/\Delta)(DB/\Delta))$ residue pairs. Otherwise use the direct two-coordinate cache. These counts, or simply the better of the two constructions with the indicated absolute constants, give (C2).

## A moving three-query obstruction and exact boundary layer for regular actions

Suppose $\{0,\eta,1\}\subseteq T$, $0<\eta<1$, and in every message and seed $|a(m,\eta)-a(m,0)|\le K_0\sigma$ for a fixed $K_0$. Then

$$
 N\ge c_{K_0} r^{-2}\min\{1,\eta\sigma/r\}.
 \tag{C3}
$$

Freeze seeds at three-query average risk at most $r^2$. By Markov and the union bound the states good at all three queries at threshold $16r^2$ have mass at least $1-3/16$. In a primary row of width $\sigma$ in $w=v-a(m,0)s$, any two such states have sensor-mean difference at most $\sigma$ at zero and $(1+K_0 L)\sigma$ at $\eta$. The Gaussian midpoint estimate bounds each target difference by $C_{K_0}r$. Consequently $|z-z'|\le Cr$ and $|s-s'|\le Cr/\eta$. In this particular row the support meets $O(1+r/(\eta\sigma))$ bins of $s$-width $\sigma$. Inside each bin the sensor means at $1$ also differ by at most $2\sigma$. The common-good outputs at $0,1$ force the diameters in $z$ and $s$ to be $O(r)$. Each bin carries at most $C\sigma r^2$, and the number of primary rows is $O(1/\sigma)$. Summing proves (C3).

Fix any $K>0$ and require $|a(m,t)-a(m,t')|\le K|t-t'|$ on the query set for every message and seed. Let $T$ contain $0,\eta,1$ and be contained in $[0,\eta]\cup[1-\eta,1]$. For $\eta=r^\beta$ and fixed $\beta\ge1/2$, the optimal bit coefficient within this class exists and equals

$$
 \max\{7/8,\ 5/4-\beta/2\}.
 \tag{C4}
$$

Indeed $\eta\le\sigma$ makes (C3) applicable. Combine it with the inherited two-endpoint curvature converse, as used in [the sharp closure](../m2_m3_sharp_closure/M3_SHARP.md). For the upper bound apply (C2) with $D=1$. To meet the prescribed $K$, use actions $0,g$ on the respective clouds, where $g=\min(1,K/2)>0$. For small $r$, cross-cloud separations are at least $1/2$. In the residue code replace the coarse bin by $z-(F'(s_i)/g)v$, use sensor gain $F'(s_i)/g$, and increase the guard constant by a factor depending only on $g$. The same Taylor residual, bin count up to $K$-dependent constants, and corrected endpoint lift apply. Direct quantization admits constant action. Substituting $\varepsilon=r^2$ gives (C4), uniformly over the number and positions of additional queries in the two clouds.

At $\eta=\sigma$, (C3) forces $N\asymp r^{-2}$ already on three moving queries for every such fixed $K$. Any required $P+1\ge3$ is obtained by appending distinct points in $[0,1]$. Monotonicity and direct quantization prove that the **worst exponent within the bounded-Lipschitz action class is one**. Arbitrary measurable actions may jump by much more than $\sigma$ between $0$ and $\eta$. Neither (C3) nor this restricted worst-case result yields the unrestricted worst exponent.

## What the finite checks establish

For three fixed reports $y_0,y_1,y_2$ at increasing query times with middle barycentric weight $\lambda\in[0,1]$, the least uniform perturbation putting the reports on one affine target line is
$$
 \tfrac12|y_1-((1-\lambda)y_0+\lambda y_2)|.
$$
Necessity follows by comparing the middle error with the weighted endpoint errors. For sufficiency shift both endpoint reports by half the signed discrepancy; the remaining middle error is its negative half. More generally if $w_i\ge0$, $\sum w_i(t_i-c)=0$, then
$$
 \sum w_i(z-t_i u)^2=(\sum w_i)(z-cu)^2+u^2\sum w_i(t_i-c)^2.
$$
Expansion cancels the cross term. Thus all-query quadratic tests at a *single pair of states* control $u^2$ by the error energy divided by the unnormalized weighted time variance when positive. In contrast, a circulation in (1) links different pairs. For independent incidence counting, if $\sum_j p_j x_{ji}\ge1$ at every vertex of a set and $\sum_i x_{ji}\le c_j$, $p_j\ge0$, summing the cover and reversing the two finite sums gives the cardinality bound $\sum_j p_j c_j$.

[verify.py](verify.py) solves (2) in integer/rational arithmetic. It maximizes drift along closed walks of each length through $n$ and independently reconstructs feasible heights at the reported optimum. At each rational coordinate it rounds $F$ to the nearest $10^{-8}$ with an explicit Taylor-series remainder bracket. The difference between the rounded and unrounded optima is at most $5\cdot10^{-9}$, since changing the ordinates by at most that amount perturbs every target by at most the same amount. No rational approximation is needed for the analytic three-point formula.

* In the three-state example, the best-pair LP values are all zero; the rounded triple has $E_*=8067043/1200000000$. The recorded walk supplies a lower certificate; the feasible heights checked at the same value supply the upper certificate.
* On a separate 12-point base grid the program compares each five-query geometry with its strongest two-query subproblem. It also minimizes the all-query value over $3^5=243$ schedules from the specified action menu, independently for each geometry. On the nine-time mesh it exhausts the 21 four-point sets containing the endpoints at prescribed identity actions. The largest bin-LP value occurs at $\{0,6/16,10/16,1\}$. The maximizing set is specific to this source grid, binning, and schedule.
* On another nine-point base grid the action interval is exhausted exactly for three queries. A bin assignment is constant between consecutive breakpoints $a=(v_i-kb)/s_i$, for bin width $b$ and $s_i>0$. The program tests each breakpoint and one interior point per interval, including the endpoints of the action domain. A partition with extra collision edges can be discarded when a legal partition with a subset of those edges is available at that query. This leaves five inclusion-minimal graphs and $5^3=125$ schedules per triple. This exhaustiveness concerns actions in the finite bin LP, with unbounded unknown heights.
* For integer-scaled cycle drift $d$, the mean of $|1-\exp(2\pi i\ell d/101)|^2$ over the 101 frequencies is zero if $101\mid d$, otherwise two. Expand the square and sum the geometric series. The example gives residues 0 and 71 for the pair-only retracing walks and the positive triple walk, respectively. The Fourier computation checks this finite identity; the analytic obstruction for a three-ridge sublevel is proved above.
* On the horizontal mesh $s=1/4+i/32768$, $0\le i\le8192$, the script also counts the sublevel points for the two-ridge tangent and three-ridge quadratic examples. The exact residual at positive offset $x$ is $e^{1/4}(e^x-\sum_{j=0}^d x^j/j!)$ for $d=1,2$. Positive rational Taylor bounds certify each comparison in the monotone search at four tolerances.
* The arithmetic checks enumerate smaller approximate denominators, signed residue lifts, and both stages of the small-query gap test. A separate rational Taylor-polynomial fixture exercises both nearest lifts of (G') using one sensor value, including nonzero wrap indices. Its sampled offsets and noise values do not certify a Gaussian tail or a continuum risk bound.

**An action-uniform finite-scale consequence for actual Gaussian reads.** Set $\sigma=1/12$, $r=1/144$, and use $t=0,1/2,1$. Take the nine base points $(i/8,j/8)$, $0\le i,j\le2$. For each choose any physical $(s,v)$ within $1/1000$ in maximum norm and any height $z$ in the support. If all nine states share one message at a fixed seed, some state-query conditional RMS exceeds $r$, for every legal choice of the three actions and every measurable Gaussian reader. To see this, use the partitions of the *nominal* base points at the actual actions, with bins of width $\sigma$. Their rounded, free-height minimax value is at least $5162969/160000000>0.032$ by the exact exhaustive certificate. Perturbing the ordinates changes this value by at most $0.003+5\cdot10^{-9}$ since $F'\le3$. Consequently for the actual heights some edge in a nominal bin has target difference at least $2(0.032-0.003-5\cdot10^{-9})$. Its actual mean difference is at most $\sigma+4/1000<2\sigma$. The Gaussian overlap bound implies that one endpoint has RMS at least $\sqrt{2\Phi(-1)}(0.032-0.003-5\cdot10^{-9})>1/144$. Even $\Phi(-1)>1/20$ suffices, which follows by integrating the standard normal density from $1$ to $3/2$. The statement excludes this single-message arrangement of nine neighborhoods at one scale. An asymptotic message lower bound would require a covering or packing argument for the source law.

All model parameters and rational values are in [results.json](results.json). [M3GridFrontier.lean](M3GridFrontier.lean) proves 16 supporting statements covering centered-query transfer, centered wrap drift, uniqueness of a guarded lift, conditional sensor diameter, the third-sensor window, three-report minimax compatibility, two weighted query-energy statements, approximate-denominator rigidity, a fractional covering certificate, the robust projection-gap test, triangle telescoping and barycentric normalization, two Jensen-span consequences, and the finite closed-walk drift bound. The Jensen kernels assume the strong convexity inequality derived here from $F''\ge1$. The difference-constraints sufficiency, Fourier and Gaussian integrals, weighted continuous cycles, source selection and asymptotic rate proofs are mathematical arguments in this document. [Compiler output](LEAN_CHECK.txt)

The unresolved step on the converse side is to force enough mutually compatible collisions across several queries in a positive-mass collection of messages with arbitrary actions. A pointwise restriction such as (3) has no mass count built into it. On the coding side, smaller denominators with uniformly tiny drift, changing the guard inside a localized anchor, and convex or concave graph tubes of thickness $O(\sqrt W)$ do not improve the uniform exponent. These obstructions still allow disconnected, vertically interlaced message cells with irregular query actions.
