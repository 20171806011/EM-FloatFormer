# Pass 5 · Referee report: binary exchange, a sharp endpoint and adaptive row changes

**Disposition: accept GR1–GR5 with the specified quantifiers.** I verified the two-probe cutoff $3/4$ **including equality**, the changed-row argument and the general-horizon comparison. I found no blocking gap. The matching order is for the supremum over arbitrarily many finite ports, finite outcome sets, binary targets, zero prices and worst maximizing greedy ties, under a **root** conditional-total-correlation cap. It is not a lower bound on each greedy policy of each experiment. The general-horizon claim does not determine the exact cutoff for $k\ge3$.

I also verified the finite parts a second way. The alternative compact proof below **integrates out one coordinate** and uses a two-dimensional cover. The independent program uses the alternating series for $\ln(1+x)$, rather than the odd-power log expansion used in the first certificate. The implementation does not read any other script or proof file. A separate rare-event test below shows why dropping the compensation would invalidate the pointwise row argument.

| Reviewed input | SHA-256 at inspection |
|---|---|
| `stages/AUDIT_pass4_greedy.md` | `03FBFA88E60B29B660DCF8EB001221B04883D1E571DB5EFD2EB1112408901FB2` |
| `stages/M1d_greedy.md` | `E776888583D8BDAEFD2ABC76824F8B877056225C086D23C168A7122E66C574D3` |
| `stages/M1b_bellman.md` | `7E1B22D6771D6C312B9A76DE0376CB656CE107D8A87C6146E926A6F78074281C` |
| `repro/check_review_greedy.py` | `6F6C6917379609F1227E5699CE1D00081A77BAEF68B18A143737E8793F87D2CB` |
| Independent `repro/check_referee_exchange.py` | `F969B1AFF88D07FFD7E30C0E77E204917F4A7DC61263EB37E2EFCD110C81D0B9` |

I compared the first two inputs. The staged chapter takes §2 of the referee note with a new introduction and heading; at the snapshots above the mathematical text matches. This review uses no other project's ongoing work.

## 1. GR2: reduction and a second complete interval argument

The extremal experiment comparison is valid on both sides of the starting prior. For $x>p$ the posterior entropy after changing the prior has integrand $f(z)=D(z)h(Az/D(z))$ with $A=x/p$, $B'=(1-x)/(1-p)$, $D(z)=Az+B'(1-z)$. Differentiation gives $f''/h''=AB'/D$. In the interpolation at $0,v$ with tangency at $v$, the residual second derivative changes sign from negative to positive once before $v$. Indeed the interpolation matrix has nonzero determinant, the two roots and one tangency give the intermediate zero by Rolle's theorem on the open interval, and the strictly decreasing ratio and $h''<0$ force this orientation. The residual stays nonnegative, also beyond $v$. The other tangency at $w$ with root 1 gives the nonpositive residual, also to the left of $w$. This is a moment comparison for all finite alphabets, not an assumption that the channels have binary outputs. A smaller-information channel $C$ can be raised to the information of $G$ by a marked independent lottery with perfect revelation. This can only make the proposed lower bound on $D_*$ harder. References in the proof to both channels being perfect when $b=0$ concern these upgraded **extremizers**; the original $C$ may itself have less information.

Using the notation of GR2, $F'(s)=\ell(s)$ and $\partial_b[bF(s/b)]=u(s/b)$. Thus $U=T+4B_s-3A_s$ with $T=d(x\Vert p)/x$, and the claimed signs of the two information contributions are correct. In the small-$r$ region one has $Q/P\ge\ell(r)/\ell(s)$ from $Q\ge y$ and $P\le y\ell(s)/\ell(r)$. In the nontrivial branch where the coefficient $4\ell(r)/\ell(s)-3$ is negative, replacing $A_s$ by its upper bound $F(s)$ yields the asserted lower bound. The minimum of the resulting expression $(64/65)e^v+4-5v$ is $9-5\ln(325/64)>0$. At $s=0$ use the endpoint directly. For $y\ge3/4$ the same $Q\ge y$ and $P\le1$ prove $U\ge T$ and $U=d_*$ at $y=1$. The equality case of GR2 is exactly as stated.

### Alternative to GR2c: remove the information coordinate

On $1/64\le r\le256$ write $Z(r,v)=F^{-1}(v F(r/v))$ for $0<v\le1$. Differentiate the non-detection formulas with respect to their common parameter $v$, using
$$
 \partial_v Z(r,v)=u(r/v)/\ell(Z(r,v)).
$$
For $0\le y\le3/4$ define the **pointwise** ratios
$$
 P_0(t,y)=L(yt)/L(t),\qquad Q_0(t,y)=u(yt)/u(t)
 \quad(t>0).
$$
These are not the averaged $P,Q$ in GR2. Both increase with $t,y$ by the logarithmic derivative calculation in GR2. Since $A_s,B_s$ vanish at $b=1$, integration gives exactly
$$
 3A_s-4B_s =
 \int_b^1 u(r/v)
 \left[3P_0(Z(r,v),y)-4Q_0(r/v,y)\right]\,dv .
$$
The identity extends to $b=0$ by bounded ratios and integrability of $u(r/v)$, whose primitive in $v$ is $J(r,v)=vF(r/v)$ with $J(r,0)=0$. Replacing the bracket by its positive part and integrating from zero removes $b$. This bound is particularly useful because the bracket increases with $v$: $Z$ increases while $r/v$ decreases.

Consider a closed rectangle $r_-\le r\le r_+$, $y_-\le y\le y_+$. Let $v_j=j/16$ for $j=0,\ldots,16$ and $\bar Z_j$ an upper bound for $Z(r_+,v_j)$. The following inequality suffices:
$$
 T(r_-,y_+) >
 \sum_{j=1}^{16}
 [3P_0(\bar Z_j,y_+)-4Q_0(r_-/v_j,y_-)]_+
 [J(r_+,v_j)-J(r_+,v_{j-1})].
$$
Indeed $Z$ is increasing in $r,v$, the weight increases with $r$, and $T$ is increasing in $r$ and decreasing in $y$ by the integral in GR2c. An upper bracket $\bar Z_j$ is obtained from at most 11 bisections of $[0,r_+]$, retaining the existing bracket upon any interval ambiguity. The upper sum runs from $j=16$ downwards and may exit when an **upper** enclosure of the bracket is nonpositive. By monotonicity of the true bounding bracket all earlier terms then vanish. An early exit for a nonpositive partial margin causes subdivision, never acceptance.

Use the 14 initial rectangles $[2^i,2^{i+1}]\times[0,3/4]$, $-6\le i<8$. Bisect a noncertified rectangle in $r$ if $(r_+-r_-)/(r_++r_-)>(y_+-y_-)/y_+$, in $y$ otherwise. The independent test accepts **1,510 rectangles**, maximum depth 11. The sum of their areas equals $(256-1/64)3/4$. The floor of $10^{12}$ times the smallest computed lower margin is $43{,}944{,}738$. This is a lower enclosure in the compact region, not a universal positive lower bound on $D_*$ near the trivial equality cases.

### GR2b: large odds and a separate quintic certificate

For $r\ge R=256$ and $1/8\le b\le3/4$, the two Jensen bounds on $F$ follow by integrating $\ln(t+s)$ once as a concave function of $s$, once as a convex function of $\ln s$. Applying them in the opposite directions to $F(ar)=bF(r/b)$ gives the required lower bound for $\ln(ab)$ and upper bound for $eab/2$. The use of weighted arithmetic–geometric mean on $(X+D)+(1-D)$ includes the endpoint $\kappa=1$; $0<D<1$ comes from $W>0$. The term $\ln(1-e^{-v}/2)$ is bounded below by $-1/(2e^v-1)$. For verification it suffices to replace $e^v$ by the **smaller** degree-five Taylor sum rather than degree twelve, weakening the bound. Both $V,W>0$ throughout; $V$ increases and $W$ decreases. Starting with $[1/8,1/2]$ and $[1/2,3/4]$, use the lower coefficient and endpoint signs of GR2b and subdivide only when the margin over $1/16$ is not proved. The result is **53 closed intervals** of total length $5/8$. The floor of $10^8$ times the smallest certified lower value is $6{,}256{,}122$, above $6{,}250{,}000$. For the two outer $b$ ranges, the inequalities $\ln257>\ln8+1$ and $\ln257>4+3\ln(4/3)$ suffice.

### Arithmetic independence

All logs in the new program are evaluated on grid $1/S$, $S=2^{63}$. Reduce a positive rational to $2^k z$, $1\le z<2$, and set $i=\lfloor8z\rfloor$. Sum $\ln(1+1/j)$ for $8\le j<i$ to obtain $\ln(i/8)$, and add $\ln(8z/i)$; use all eight bins for $\ln2$. Each remaining increment is $\ln(1+t)$ with $0\le t\le1/8$. Use the first 20 alternating powers. The discarded scaled tail is below $S(1/8)^{21}/21<1$. Scaled powers formed recursively with a floor lose less than $8/7$ units by a geometric sum. Dividing the $j$th power by $j$ with a floor gives a total error below three units per term. Thus the interval from 60 units below the computed sum to 61 above it is outward. Signed addition and multiplication by nonnegative rationals then use endpoint bounds; all later ratios and decisions are exact integers or fractions.

I also inspected the original program: its odd-power Horner recurrence with an integer common denominator is the stated truncated $\operatorname{atanh}$ expansion, the unused tail at $1/3$ is below one grid unit, and flooring adds at most another. Its compact and tail tests use the proper directions on every endpoint, including the $b=1$ limits and the ambiguous bisection case. I reproduced the original counts of 9,638 compact boxes and 160 tail intervals. The new count is not intended to coincide: the reduction and subdivision differ.


## 2. GR3 and GR4: the endpoint under dependence

**Hypotheses carried forward.** GR3 retains GR2's ordering $I_G(p)\ge I_C(p)$ at the *starting* prior, not at the changed prior. Without that hypothesis GR3 would be false, as $D_*$ could be negative. The two coefficients $c_C=0,c_G=1/2$ attach to **roles**, not physical addresses, so the proof can use them separately even at a history with $C=G$. They are neither the approximation factor $c$ nor query prices. The exponents $\alpha=1\pm\eta$ of BK5 are local to the score comparison; no hypothesis relates them to the factor, to a state probability or to an exponent from the rare-prior split. The small parameter $\epsilon$ of GR3 denotes an error in this score comparison, not archive slack.

For each $t$ with $x_t>0$ one has $V_i^t\ll W_i^t\ll r_i(x)$ and $W_i^t\ll r_i(p)$. If $x_t=0$, drop the term **before** computing its scores. This also handles posterior endpoints. The upper ratio $W/R\le e^L$ in GR3a is sufficient; rows need not have common support. In BK5 the inequality of the second derivatives for $\alpha=1\pm\eta$ extends after integration to zero by continuity. For $D=D(W\Vert R)$ the two uniform comparisons $d^-\le D\le d^+$ and $d^+\le(1+\epsilon')d^-$ give $0\le d^+-D,D-d^-\le\epsilon' D$. Thus the two entropy inequalities for $V$ yield GR3a without any lower likelihood bound. The second ratio in the decomposition uses **mixtures** at $x,p$; their divergence is bounded by $d(x\Vert p)$, not by a divergence between individual state rows. For the changed mixture one uses convexity in the pair of distributions to charge at most $K_i$. No reference fixed after seeing an output is used.

**Profile and rare-prior split.** I checked the integration-by-parts step in GR3b: a finite channel yields an entropy derivative with singularity at worst a constant times $|\ln t|+|\ln(1-t)|$, and the affine endpoint factors of the Green kernel kill the boundary terms. For each output, the nonconstant parts of the curvature ratios are $t/r_i(t)$ and $(1-t)/r_i(t)$, with derivatives $W_i^0/r_i(t)^2$ and $-W_i^1/r_i(t)^2$ on the output, respectively. Weight the Green kernel at $p$ by the reference curvature, then compare the kernel ratios by the covariance-of-differences argument; this gives the asserted sandwich, with reversal when $x<p$. Zero profiles are identically zero. Near $x=p$ with $p$ bounded away from the endpoints, the ratios tend uniformly to one. Away from that diagonal, compactness applies to the *three scalars* $(p,x,g)$ and the explicit extremizers, not to an unbounded union of channel alphabets.

At small $p$, the region $x\le p^{9/8}$ gives $h(x)=o(p)$ and $d(x\Vert p)\ge p/2$. For $p^{9/8}\le x\le p^{7/8}$, the profile comparison gives $4I_G(x)-3I_C(x)\ge (4-27/7)I_G(x)=I_G(x)/7$. In the remaining region $x>p^{7/8}$, write $l=\ln(W_i^1/W_i^0)$ under $W_i^1$. Even with holes, $E e^{(-l)_+}=\sum_z\max(W_i^1(z),W_i^0(z))$ **over the support of $W_i^1$** is at most 2. The error estimate for a nonnegative $l$ uses $\max(1,xe^l)\le 1-x+xe^l\le2\max(1,xe^l)$, with the infinite ratio interpreted by continuity. Thus all three $O(1)$ terms in GR3c are uniform. The state-zero term exceptionally needs only the weighted upper bound $-(1-x)\ln(1-x)\le x$; no unweighted estimate as $x\to1$ is needed.

The normalized lower bound $F_*$ is continuous and nonnegative on the compact rectangle $[0,7/8]\times[0,1]$ and has unique zero $(1/2,1/2)$. Outside GR3d it is separated from zero; inside, its left and right slopes in $a$ satisfy $4t-3\le-3/5$ and $4t\ge8/5$. On that box, $b=1-a_*+O(1/L_0)$ puts $b$ within $[1/8,3/4]$ for sufficiently small $p$, and $r\ge256$. By the **uniform** GR2b margin $D_*/x\ge1/16$, an additive error $O(1/L_0)$ can be absorbed in $O(D_*/(xL_0))$. In GR3e the only potentially negative difference is $\min(a_*,t)-E m_C$, and it is bounded below by $-O(1/L_0)$ using the root ordering. The two second moment estimates then use
$$
 (t-m_C)^2\le t-m_C,\qquad
 (m_G-Z_G/2)^2\le2(m_G-tZ_G)+2(t-1/2)^2 .
$$
For $|\eta|\le1/4$ and any remainder with $E e^{|Z|/2}\le4$, the centered log moment is at most $\eta^2 E[Z^2e^{|Z|/4}]$, uniformly $O(\eta^2)$, by the exponential remainder bound and $\ln u\le u-1$. These remainders and the state-zero scores therefore cost arbitrarily little times $x$ plus a fixed multiple of $K_i$. For the main scores, the two signs with $\eta=e_0/L_0$ yield a bound by a constant times $e_0D_*+(L_0/e_0)K_i$. The diameter in GR3d must be at least of order $L_0$ because $I_G(p)/p\le B+1$. For $B=\infty$ we instead have $L_b=L_0$ directly. Choosing the small costs and $e_0$ after the desired $\epsilon$ is fixed proves uniformity of GR3. This is an existence argument for finite constants, not a numerical value of $C_\epsilon$.

### Stress test: the coefficient $1/2$ cannot be replaced by another fixed coefficient in GR3

For $m\ge8$ integral take $x=2^{-m}$, $p=x^2$. Use three ports $A,G,C$. At their original one-column channels $G$ detects state one with probability $1/2$ and $C$ detects state zero with probability $1-x$, neither with false detections. The probability of $A=1$ is $a_0=x/[2(1+x)]$ under state zero and $1/2$ under state one. The posterior on $A=1$ is exactly $x$. Given state one let detection by $G$ have probability $1/2-1/m$ on $A=1$ and $1/2+1/m$ on $A=0$, preserving its marginal. Keep $C$ independent of the other ports given $T$.

As a *marginal channel*, $A$ is a garbling of $G$: return one with probability $a_0$ on a miss and $1-a_0$ on a hit. This is not an assumption on the actual joint law. With $r=(1-p)/p$,
$$
 I_G(p)/p=F(r)-F(2r)/2>\ln(1/x)>F(r)-F(xr)=I_C(p)/p.
$$
Indeed $1+\ln r\le F(r)\le1+\ln r+1/(2r)$ by the integral formula, so the first difference exceeds $\ln(1/x)$ by at least $(1-\ln2+\ln(1-x^2))/2-1/(8r)>0$. The other strict inequality uses $tF'(t)<1$. Thus $G$ is a maximizing root. On $A=1$, putting $s=(1-x)/x$, one obtains
$$
 \frac{D_*}x=\frac{d(x\Vert p)}x+F(s)-2F(2s)+3F(xs)
 \ \in\ (1/16,7).
$$
The lower bound uses GR2b with $b=1/2$; the upper bound follows from $d/x\le m\ln2$, $F(xs)\le F(1)=2\ln2$ and the same integral bounds, giving at most $-1-\ln(1-x)+1/(2s)+4\ln2$. Also $K_G/x=d(1/2-1/m\Vert1/2)\le4/m^2$ by $\ln u\le u-1$. The root conditional TC is $p\, d(1/2-1/m\Vert1/2)$ since only $A,G$ are dependent given $T$.

For a proposed fixed correction coefficient $\beta$ the absolute $G$ drift in GR3, divided by $x$, equals
$$
 \frac1m\left|m\ln2+\ln(2-x)-\beta[2m\ln2+\ln(2-p)]\right|.
$$
This tends to $|1-2\beta|\ln2$ whereas $(1+L_0)K_G/x\to0$. For every $\beta\ne1/2$ choose $\epsilon<|1-2\beta|\ln2/7$. No finite $C_\epsilon$ can then work uniformly. For $\beta=1/2$ the leading drift cancels. This tests the **pointwise** compensation at a realizable posterior, not optimality of choosing $A$ first. The independent certificate evaluates seven such instances, up to $m=2048$; the necessity for all fixed $\beta$ follows from the displayed limit, not those instances.

### Averaging the compensation

The exact changed-information identity has the signed score drift plus $K_i$ minus the mixture KL, leaving a remainder in $[0,K_i]$. For $G$ the average correction vanishes because
$$
 \sum_a P(A=a)x_t(a)\,V_G^t(z\mid a)=P(T=t)W_G^t(z).
$$
This cancellation would not be justified for the selected port $C(a)$, for which the correction is **zero**. For each strategy $A,G$ and $A,C(A)$ separately, BK3 charges the expected changed-row KL at most $\delta$; no claim that the *sum* of both charges is at most $\delta$ is necessary. With $\epsilon=1/8$ the total error in $D_*$ units is $(3+4)/8$, leaving $D_*/8$. Observing the fixed pair $G,A$ instead of $A,G$ does not change its mutual information even for correlated ports. Greedy's final read optimizes over a set including that fixed second choice. If $A=G$ it optimizes the same last step as the optimum. Independent tie seeds can be conditioned on in all these comparisons.

Consequently the endpoint inequality with penalty $O((1+\min(B,\ln(1/p)))\delta)$ is valid for the actual law. The root floor permits $\ln(1/p)\le\ln(1/\pi)$. For $p<d_0$, use $O_2\le h(p)\le d_0(1+\ln(1/d_0))$ in addition to the other cuts; for $p\ge d_0$ use $\ln(1/p)\le\ln(1/d_0)$. BK5d's parity and selector lower constructions do work at equality, since their only factor requirement for the selector is that its integer size exceed $\max(3,4/c)$. The former uses a worst maximizing tie. None of this implies equivalence to a risk-optimal or paid stopping rule.


## 3. GR4a: barrier and smoothing

For every fixed $k\ge2$, the test gain divided by $p$ is strictly less than $(\ln r)/k$ because $tF'(t)<1$ on the entire interval of integration; the decoy gain divided by $p$ is strictly greater. On the all-erasure path the prior stays fixed; off that path entropy is zero at the unsmoothed law. Using the $k$ test ports leaves entropy $pF(1)$, since the ambiguous branch has mass $2p$. The two-sided ratio in GR4a follows by using both $O_k\le h(p)$ and this fixed experiment as a lower bound on $O_k$. In particular for $k=2$ the supremal uniform exponent-free approximation factor is exactly $3/4$ by GR2. For $k\ge3$ GR4a alone gives a barrier, not a matching lower guarantee.

For $k=2$ and any chosen $c>3/4$ one fixes the odds **first**, then the independent uniform contamination of each row. Every deterministic tree belongs to a common finite set. A subsequentially constant sequence of greedy trees as the contamination goes to zero must respect all strict greedy comparisons at positive-probability informative nodes in the limit. Information of its transcript is continuous there as a function of the finite joint law, including zeros, by the entropy formula. This gives a single positive-row, zero-TC example with strictly positive deficit for all $d_0>0$ after the prior and diameter budgets are fixed. It does not assert that *every* fixed floor and diameter work.

The independent finite test uses odds $r=2^{36}$, $p=(1+r)^{-1}$, two half-revelation decoys and two tests of state zero with miss probability $2^{-18}$. The contamination is $p^2$, so $B\le\ln(3/p^2)$. It directly sums likelihood-score contributions on each first-reply cylinder for both possible types of second read. The sum of the separately maximized **upper** bounds after a decoy start is compared to the **lower** bound for the two fixed tests. It proves the strict root preference and $G_2/O_2<792322/10^6$ for this one finite example. The arbitrary-$c$ assertion rests on the limit and continuity argument, not a finite sample.

## 4. GR5: adaptation, larger horizons and a second prior cover

**The prior envelope.** In the notation of GR5 take $C_0=17/16$, $a=\ln(1/p)$ and $b=f(1-p)/p$. The common affine majorant of slope $z/p$ is obtained by maximizing $-q\ln q-uq$ separately after setting $q=X$ or $q=1-X$. The two inequalities on its value at the mean are equivalent, for $0\le z\le1$, to
$$
 (1-z)a-1<\ln(a(C_0-z)),\qquad
 zb-1<\ln\{b[z+(C_0-z)p]\}.
$$
For $0<p\le1/512$ the choice $z=1$ in the original exponential form suffices. The first excess is at most $3/(8\ln512)$ since $e>8/3$ by its Taylor sum, and the second at most $1/1022$ using $e^{-v}\le1-v+v^2/2$ at $v=1-b$ and $1-p\le b\le1$. Both are strictly below $1/16$.

For $1/512\le p\le1/2$ the independent calculation works in the displayed log coordinates, without exponential evaluation. The left-minus-right surplus of the first inequality is convex in $a$, so test both endpoints of an enclosure. The surplus of the second decreases separately in $b$ and $p$ (the $b$ derivative is $z-1/b\le0$). Therefore use the lower bound for $b$ at the right endpoint and $p$ at the left endpoint, since $b$ decreases with $p$. For each candidate interval let $a_{\rm hi}$ be the upper bound for $a$. Seek $z$ by up to 17 midpoint steps on $[0,1]$. If $z<C_0-1/a_{\rm hi}$ increase it. Otherwise test both surplus upper bounds $f_1,f_2$ and accept only when **both are negative**. If not, decrease $z$ when $f_1>f_2$ and increase it otherwise. On search failure bisect the prior interval and repeat for both closed children. The search rule need not find an optimal slope. The independent certificate accepts **744 intervals**, maximum depth ten, total length $1/2-1/512$. This confirms the uniform bound for *every* mean-$p$ law, including posteriors with masses at 0 or 1. I also checked the original 660-interval exponential upper proof: rounding down the positive Taylor terms for $e^v$ before reciprocation has the correct direction.

**Adaptive quantifiers.** At a fixed positive-mass starting history $h$ with a nondegenerate posterior, let $g$ be the largest actual one-step gain, $U_i^t$ the local rows and $W_i^t$ the original rows. If no addresses remain, set $g=0$ and the continuation gain is zero. The displayed bound with $r-1$ later reads is used for $r\ge1$. Degenerate starts give zero information. A posterior $X$ at a fixed later step has mean $p$ after retaining stopped paths at their last posterior. Every possible chosen port at that step has its **fixed-$U$** information bounded pointwise by $R(X,p)g$. Taking expectations therefore works for adaptive choices; conditioning first on the selected port and declaring its posterior still mean $p$ would not be valid.

The reference $r'_i$ depends on the **predictable posterior** at that descendant, but not on its new reply or the hidden state. GR5 uses only BK4's one-step inequality with this reference; it does not substitute a changing law into a frozen multi-step row sum. At active $(t,i)$ one has $V^t\ll U_i^t\ll W_i^t$ and $r'_i\ge l r_i$, so BK5 applies with upper ratio $e^L/l$. For the term with weight $1-l$, when applying convexity in the reference one drops all inactive $X_t=0$ terms before any ratios. For the weight $l$ term the statewise top $r-1$ lists have union size at most $2(r-1)$; extending to both states is legitimate by nonnegativity. The charges on $D(V^t\Vert W_i^t)$ sum in expectation to at most $R(h)$ by BK3. The $D(U_i^t\Vert W_i^t)$ terms, averaged over the true state and the path, also sum to at most $R(h)$ by nonrepetition and BK3. The combined coefficient on $R(h)$ is at most
$$
 1+1/\eta+C(1/\eta-1)+lC\le1+(1+C)/\eta .
$$
The first step itself uses its true information, at most $g$. This verifies the asserted continuation bound even when $r$ exceeds the number of remaining ports.

The prefix argument simulates the optimal tree on the **same** word, reusing known replies, and compares against $r=k$ extra steps. For the prior cut $\theta=t\pi^2$ the expected mark cost is at most $\kappa G_j\le\kappa G_k$ by BK5d, **not** a posterior floor inherited from the root. The budget cut uses $\theta=d_0/2$. Writing $X_0=C[(1-l)17/16+2l]$, iteration with $A=1+(k-1)X_0$ gives a prefactor $\rho_k(A)/(1+\kappa\rho_k(A))$ in the prior cut and $\rho_k(A)$ otherwise. Taking $l,\epsilon$ small and then $t$ small gives each asserted *strictly interior* $c$; the uniform bound uses $k/A\ge1/X_0$. At zero TC the fixed-$U$ argument directly gives the endpoint in GR5 without perturbing $X_0$. This does not settle the same endpoint with a uniform linear-log penalty when $k\ge3$.

**Selector lower family.** With $k\le d_0^{-1/2}$ the proposed $p=\max(\pi,kd_0)$ satisfies the floor for large $L_*$, and $\ln(1/p)\ge L_*/2$. The observation of the selector as a port is crucial for the stated conditional-TC identity. The activation representation gives $\delta\le p\,d\,r h(1/d)\le d_0$; the $d$ in the perturbation denominator and the $1+\ln d$ in $s$ serve distinct purposes. Following $m$ distinct zero indicators, the likelihood in state one relative to the common false-positive law is $1-mr/d$. Hence $q$ and the two selector groups in GR5 have exactly the claimed weights. The quadratic KL bound follows from $\ln u\le u-1$. The selector gain is at most $4qs/d$ using $r\le2s$, $mr/d\le1/2$ and $s\le1/(4k)$. The untested indicator's gain exceeds it once $L>\ln6+5$. This argument tests all index choices related by symmetry. Independently I evaluated the actual selector and indicator informations by separating the tested and untested groups for **140 histories** ($k=2,3,8,31,96$); these finite checks do not prove the uniform statement.

Fix any tie seed and its all-zero set $S$. The extended observer is valid because outside $S$, conditional on the selector value, replies on $S$ are independent false positives, independent of the remaining indicator vector and of $T$. A hit in $S$ is then an independent gate of probability at most $ke$; without a hit the entire greedy transcript is known. For $J\in S$ the observer already sees the full experiment. Its conditional information given any selector value when all indicators are supplied is exactly $O_k$ by symmetry and sufficiency of the selected indicator. This yields $(k/d+ke)O_k\le(2k/d)O_k\le(c/2)O_k$, with no assumption on greedy's behavior after a hit. At bounded $L_*$ the parity construction uses **$k-1$** decoys and a worst maximizing tie. For fixed $k>d_0^{-1/2}$ it also suffices because $L_*\le2\ln k$. I found no inference of an exact optimal factor for $k\ge3$ from these two-sided bounds.

## 5. Replay and evidentiary scope

From the isolated workspace root:

~~~text
python -B -X utf8 repro/check_review_greedy.py
python -B -X utf8 repro/check_referee_exchange.py
~~~

I ran both assertion-enabled programs. The independent verifier also passed with the site directories disabled. It uses standard-library integers and fractions, rejects disabled assertions, and guards the minimum margins and exact coverage counts. The closed covers in §§1 and 4 are parts of proofs by exhaustive intervals, not samples. The rare perturbations, the finite positive-row barrier and the selector histories are separate regression tests. No numerical evaluation is used as a proof of an asymptotic limit, the $O_\epsilon$ constants, equality of the two-probe cutoff, or the uniform large-horizon bounds. There is no claim of a full formalization or of automatic decision-risk transfer.

