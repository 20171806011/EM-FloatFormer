# Pass 5 — adversarial rederivation of the CFO interior profile

**Disposition.** I accept CL1–CL4, CL6 (including CL6a) and CL7 in the stated three-time experiment, and BL6 at its specified endpoint. I found no mathematical step requiring withdrawal. I do **not** infer either a universal profile in the acquisition budget alone or a universal active-read law from them. I checked the interface to CL5, not the entire moving-alias relative equivalent; its dedicated audit is separate.

I read the proofs and the finite implementation before writing an independent certificate, [check_referee_profile.py](../repro/check_referee_profile.py). In particular it does not import the previous checker. It integrates a different, **unnormalized** representation over a nearest-representative fundamental domain, rather than propagating a grid of posterior ratios. It gives
$$
 .993278<\mathcal D_1(2)<.993282,\qquad
 .996359<\mathcal D_2(2)<.996364 .
$$
These are interval bounds on the **limiting normalized** utilities, not on $G$ at any particular $m,M,N$. They independently imply the discrimination at $.995$.

## Scope and version boundary

I checked [the originating derivation](AUDIT_pass4_limits.md), [the profile chapter](M3f_profile.md), the displayed results and their prerequisites in [EQ7–EQ10](M3_quotient.md), [BL1–BL6](M1c_blind.md), and [the pass-4 checker](../repro/check_review_limits.py). The pass-4 CL body and the integrated chapter agreed except for the new lead-in. Snapshot identifiers (SHA-256 prefixes) were respectively 85690CD5EE65, 7EBD08E61C47, DAD27BBBB76A, 8A38582D0ED3 and B40DF69857AF. The fresh checker was 3BFC210171A4. These identify what was read, not constraints against subsequent editorial changes.

* The benchmark has **one** pilot at zero and $m$ independent circle targets, no CFO, the same finite $N$, and the same energies. The actual encoder sees three groups of $m$ private roots, not three pilots. Only the time-1 group is queried, uniformly and independently of all randomness. CL1 needs $M,m\to\infty$, limiting rate in $(0,\infty)$ and $|\ln A|=o(M\ln M)$. The compact positive interior meets the last condition automatically; it cannot just be dropped in small-gain relative comparisons. CL6 additionally fixes the complete row $N_m$ independent of $M$ to define the minimum.
* EQ7 supplies the exact posterior score and independent angular Fourier expansion; EQ8 supplies the *finite comparator* definition and its positive-rate limit; EQ9a supplies the harmonic tail and EQ9b both endpoints. The radial series estimate for EQ9a is uniform on $X\le 2k$ via the summable majorant, with the separate sixth-moment controls for the normalized expectation. Its positive asymptotic equivalent implies $v_{k+1}/v_k\sim\gamma/(k+1)$. EQ10 uses the **unhalved** squared Hellinger distance: the leading angular square is $8v_M\sin^2(u/2)$, its density denominator tends to four on the central region, and the affinity exponent has coefficient one. This agrees with the distance between complex Gaussian means in CL1. EQ10 is not a premise for the profile proof. In particular no multiplication of a relative affinity error by an arbitrary $m$ is being used to deduce total-variation convergence. None of these steps depends on an unproved archive, stopping or editing result.
* Editorial clarifications: read EQ9's “We do not claim a limiting profile there” locally as “EQ9 alone does not identify the interior profile; see CL3 and CL7.” Read “the profiles differ” as nonconstancy in $\tau$, **not** pairwise injectivity; the endpoint phases are identified. When the CL4 upper bound ignores a strip test, retain the union $|x|<1$ before summing. In CL1 take a fixed common phase at a zero factor, or simply drop that zero score. These conventions remove ambiguities without altering the conclusions.

## Attempts to break the reduction

**CL1: conditional independence and rate.** After fixing the carrier line and CFO, residual root $V$ and the products $VS_i$ have product Haar law, because for each fixed $V$ the conditional product law is identical. This would fail for a shared payload symbol. It justifies the conditional posterior product, but not independence of the observed pilot and *all* inferential quantities. The single-pilot substitution is legitimate: if two joint laws differ by $L^1$ distance $d$, the mean difference of their conditional means of a common unit-bounded variable, under the first marginal, is at most $2d$. Insert the second numerator into the first ratio, bounding the normalizer change by the marginal $L^1$ distance. Only the pilot is replaced at the joint-law level. The posterior substitution for a time-1 target is averaged over the delayed query, never multiplied by $m$.

For the factorized proxy, independent $C_M$ rotations at the individual time-1 coordinates preserve the joint law and $Q$, not just its magnitude. Thus Jensen over those rotations is valid conditional on the original data, even though $|Q|$ may select unusual amplitude lists. The amplitude error is integrated using $D\le1$, not by postulating an independent maximum. For the first log-moment derivative the extra factor $U$ is harmless only because the exponential is truncated at degree $M-2$; degree $M$ aliases, explicitly tested. A row successful under the tilt has score at most $L'+4\epsilon$ and its empirical log normalizer at least $L-2\epsilon$, leaving exactly $\epsilon$ in the exponent after the stipulated rate slack. The codebook is sampled without side information. The benchmark comparison is therefore at the actual row rate, not at a limiting $R$ whose convergence could be arbitrarily slow.

**CL1: likelihood and covariance.** At scale $L=M\ln M$, ignoring $o(L)$ in the exponents, $m$ has exponent $+1$, $v_M$ exponent $-1$ and $v_{2M}$ exponent $-2$. Summing the absolute values of all high-harmonic perturbations **before** centering could give order one. Instead each summed complex harmonic has deviation bounded by $\sqrt{m v_{\ell M}}$ and mean modulus $m v_{\ell M}$. With the square term $\sum B^2$ the different bound $m\sqrt{E a_M^4\,v_{2M}}+\sqrt{m E a_M^4}$ applies. This yields the claimed $-1/2+o(1)$ upper exponent for the good-event likelihood remainder. The radius complement costs at most a constant times $m e^{-cM^2}$, not a weighted likelihood under every hypothesis. For the centered Gaussian replacement the two error exponents are at most $-1+1/8$ and $-1/2+2/8$, both below $-1/8$. The proper complex variance has real halves; the sufficient statistic has mean $H^2e^{i\alpha_t}$ and centered complex variance $H^2$, hence equals $HX_t$ in law. Neither the derivatives in the replacement nor the good-event bound requires a reciprocal lower bound on the marginal data density in the tails.

I checked the nonasymptotic implementation separately. For $|z|\le1/2$ the logarithmic remainder after the quadratic term is at most $2|z|^3/3$. Writing $|z|\le2a_M+C$ and $C\le1$ gives the pass-4 $32a_M^3+5C^2+2a_MC$ bound including cross terms. Derivative bounds for the smoothed norm composed with the posterior use $4^2+24=40$ and $6\cdot4^3+3\cdot4\cdot24+208=880$. The finite check at 192 and 384 controls the posterior-modulus comparison, **not** the separate coding error. My check uses different lengths 128 and 256, $A$ near two, and a distinct finite smoothing scale $2^{-28}$ to stress the replacement terms; it makes no finite utility claim.

## Arithmetic and interior scaling

**CL2.** The possible small denominator is $1+w$, not $w$. A global bound $|\operatorname{sinc}(\pi(1+w))|\le 2/|w|$ follows by splitting at $|w|=2$. For $|w|<2$, $|l|\gtrsim M$ makes both the $l^2d_M/M$ bound and, on Pell alphabets, the $(L/M)/|w|$ bound valid by the trivial bound one. With $\Delta\asymp M/L$ spacing and exclusion of zero, the sorted distances on each half-line are at least $c j\Delta$; hence their inverse squares are summable at scale $(L/M)^2$. The second independent large order in the product is essential: fourth-power decay alone leaves a logarithmic divergence on the Pell shells. The power eight from distinct radii removes it.

For the lower comparison use the **magnitudes** $u=|w_j|$, $v=|w_{j+1}|$ so $u=\lambda v$. If the nearest integers $p,q$ are not both zero, then
$$
 1\le |p-\lambda q|\,|p-(1-\sqrt2)q|
    \le C\max(\|u\|_{\mathbb Z},\|v\|_{\mathbb Z})\,M/H
$$
because $M/H\ge1$. If both vanish the distances themselves are bounded below. The half-Pell case additionally needs the odd-index denominator; both consecutive denominators are not odd. The finite check ranges over all $2\le M\le128$ and dyadic $H\le M$ plus $H=M$, and tests the separate Pell and half-Pell distance controls. The analytic proof, not this grid, gives the uniform orders.

**CL3.** I tried the seam where $r+s$ crosses the principal interval. Let $d_1=|r|$, $d_2=\operatorname{dist}(r+s,2\pi H\mathbb Z)$ and $d_3=|r+\sqrt2 s+2\pi\sqrt A\,y|$. Then $|s|\le d_1+d_2$ since $s$ is principal. Also $4\pi^2 A y^2\le3(d_3^2+d_1^2+2s^2)$. Thus
$$
 r^2+s^2+A y^2\le4(d_1^2+d_2^2+d_3^2).
$$
The chord bound and $-\|W-z\|^2\le\|W\|^2-\|z\|^2/2$ permit $c=1/20$ in CL3a. This envelope is for fixed noise, **not** to be integrated as $e^{\|W\|^2}$; after taking the ratio one uses its unit bound. The coordinates $(r,s)$ have Jacobian $1/(HT)$ and the principal folds are disjoint except on null seams. For the finite lattice the term $+y/(2\sqrt2 M^2)$ in $x$ has positive sign, tested directly by $2\sqrt2 M k=M(b+c\lambda)\lambda^j+y$. The determinant of $B^\top B$ and squared normal length both equal $6-2\sqrt2$. The projected third shift is $2\pi\sqrt{a/\kappa}\,y$ and the scalar projected variance is $1/2$. The parity reflection affects neither the expectation nor the endpoint identification. The countable set of strip equalities is null for $U$; this is exactly where the uniform absolutely continuous prior is used.

**CL4.** The norm inequality applies to differences as well as points. A candidate on $|x|=1$ has zero prior width, so the unit selection must use strict inequality. I tested the value $\tau=\lambda^2/(2\sqrt2)$ and both sides; replacing the strict inequality by a weak one gives the wrong shortest admissible height there. For the two explicit phases I used $.414<\sqrt2-1<.415$, $|x|<6/7$ at $\tau=1$, and $1/6$ spacing. At $a=16$ the lower product can be taken as
$$
 \frac{7}{200\,3^{10}}\frac17\frac2{25}\left(\frac27\right)^2>10^{-10}.
$$
The other side is bounded by $8(3/8)^{32}/(1-(3/8)^{10})<10^{-12}$. Constants in the fixed-phase asymptotics are not uniform through a strip collision. The moving-budget set in CL5 must not be replaced by the limiting lattice here.

## CL6 and CL7: strictness rather than monotonicity by analogy

**Periodization.** The shifts are $(x,-y)$, not $(x,y)$. With this sign a simultaneous shift of the argument of $\Psi$ merely relabels the index. Its absolute majorant is the periodized positive density, so integrating the modulus over a fundamental domain indeed eliminates the ratio. In the vertical convolution equality would force collinearity of almost every value on the full vertical line since the kernel is positive everywhere. Gaussian tails allow the independent-frequency argument at imaginary arguments; no lower bound on the separation of the horizontal phases is needed. This gives actual strictness, not just a non-strict data-processing bound.

**Endpoints and thresholds.** The diagonal argument works even if the phases vary: for each prescribed $(\tau_i,a_i)$ choose arbitrarily large $M_i$ and $m_i$ with the phase and budget within $1/i$ of the prescribed pair and the finite ratio within $1/i$ of its profile, possible by the fixed-pair limit. If $a_i\to0$ or $\infty$, EQ9b applies to this diagonal; the positive benchmark prevents a spurious zero denominator. This proves uniform endpoints. Compactness then bounds the inverse levels away from zero and infinity at fixed interior $\xi$. For a proposed early minimum with bounded $m$, the EQ9 alias averaging bound is uniform in the decision rule and excludes the positive target; for unbounded $m$ pass to a diverging subsequence. Monotonicity of the finite code sizes or finite gains in $m$ is unnecessary.

**CL7.** After the $(s,v)$ change, the Jacobian in the profile is $1/(2\sqrt2)$ and the scaled parallelogram has area $2\sqrt2$. No vertical edge has positive length. Even though moving endpoints are dense, the total difference quotient of omitted motion is bounded by the height times the tail of the summed coefficient suprema, independently of the step. This justifies finite-band analysis. With membership fixed, the modulus derivative is legitimate almost everywhere because the Gaussian sum in $v$ is analytic and nontrivial for each $s$; isolated zeros do not have to be uniformly separated. For a leaving term $b$ and entering term $a$ at a collision, both positive after rotation, the right derivative contributes $|Z+a+b|-|Z+a|$, the oriented left derivative $|Z+b|-|Z|$. Their difference is nonnegative by convexity and strictly positive for non-real $Z$. At the collision through $s=0$ at least one remaining phase has nonzero imaginary part, and distinct Gaussian translates cannot cancel identically. The positive section survives integration. This argument also explains why a discontinuity in the strip membership need not give a discontinuity of the profile itself.

As an independent local check use $t=3$, $s=v=0$, $a=2$. Among $0<X<3$ only $X=1+\sqrt2$ has $|Y|<1$: write $X=m+n\sqrt2$, $Y=m-n\sqrt2$ and solve the two inequalities, obtaining $m,n\in\{0,1\}$. Its imaginary phasor exceeds $3/4$ by the sine chord. All other translates combined, in units of this term's Gaussian weight, contribute at most
$$
 2(3/8)^{22}/(1-(3/8)^{21})<10^{-8},
$$
since $9h/8>27$, the first squared-height excess exceeds $1-.415^2$, and same-side spacing exceeds $1/3$. This checks orientation and strictness at one different collision; the dense result is analytic.

## Independent enclosure of CL6a

The original checker uses normalized vectors $F=g_h\sum p_y e^{2\pi ix}$ with derivative bounds on $F$, not differentiability of $|F|$. Indeed $\sum|p'_y|\le 2h\sqrt{\operatorname{Var}(y)}\le4h$ and $\sum|p''_y|\le8h^2\operatorname{Var}(y)\le32h^2$ on the stated truncation. The original midpoint lower and chord upper bounds remain valid even at a zero. I checked the signs of the exponential recurrence, the factor of two for half-interval integration, and the scaling of the positive denominator and complex-norm grid errors. Rather than reuse them I obtained the following check.

**A different domain.** For $\tau=1,2$ select a representative of each orbit of the shifts $(x,-y)$ with $0\le u<1$ and **smallest $|z|$** among representatives satisfying this strip condition. Existence follows because there is at least one strip representative by horizontal density, and all candidates in any bounded vertical segment form a finite set by discreteness. Ties occur only on countably many horizontal lines since distinct candidates have distinct $y$. At fixed $u$, let $y_-$ be the largest negative and $y_+$ the least positive $y$ with $0\le u+x<1$. Comparing $|z|$ and $|z-y|$ gives the representative interval
$$
                   y_-/2\le z\le y_+/2.
$$
These statements specify a measurable fundamental domain up to null sets. A periodic integral over it equals the CL6 integral by partitioning it into translates of pieces of a parallelogram.

The program uses $X=m+n\sqrt2$, $Y=m-n\sqrt2$ in the lattice formula $x=X/(2\sqrt2\tau)$, $y=\tau Y$. For $|x|<1$, $|y|\le2$, the inverse map implies $|m|<4$, $|n|<3$. Nine points survive for each phase. Between successive distinct cuts $-x,1-x$ in $(0,1)$ there are eight chambers for $\tau=1$, nine for $\tau=2$. Every chamber supplies both signs with $|y|\le2$, so the finite points already determine the exact nearest domain; $|z|\le1$. Its area checks to exactly one in the quadratic field for each phase.

Omit $|y|>2$ **only in the integrand**. Since $24<h<25$, $\sqrt{h/\pi}<3$ and same-side spacing exceeds $1/6$, the modulus changes pointwise by at most
$$
 6e^{-24}\sum_{k\ge0}e^{-8k}
 \ \le\ 6(3/8)^{24}/(1-(3/8)^8)<10^{-9}.
$$
This is also an integral error since the area is one. There is no posterior normalizer and no external Gaussian $z$-tail to truncate. On each chamber integrate
$$
 \sqrt{h/\pi}\ |V(z)|,\qquad
 V(z)=\sum_{i\ {\rm active}}e^{-2\pi i x_i} e^{-h(z-y_i)^2}.
$$

**Enclosures.** For $d$ active summands, $|V''|\le 50d$: writing $q=h(z-y)^2\ge0$, the absolute second derivative of one weight is $2h|1-2q|e^{-q}\le2h$ (the secondary maximum is $2e^{-3/2}<1$). For a panel of length $l$ at midpoint $z_0$ write $V_0=V(z_0)$. Taylor expansion of the vector and Jensen on a linear vector and on its squared length give
$$
 |V_0|-\frac{50d l^2}{24}
 \ \le\ \frac1l\int_{\rm panel}|V(z)|\,dz
 \ \le\ \sqrt{|V_0|^2+\frac{l^2}{12}|V'(z_0)|^2}
                   +\frac{50d l^2}{24}.
$$
Indeed the average squared distance from the midpoint is $l^2/12$ and the linear term integrates to zero. Use $|V'|\le50\sum|z-y_i|e^{-h(z-y_i)^2}$. Each chamber uses 4096 panels across its own exact interval.

The integer grid has denominator $10^{24}$. Surd comparisons floor the common-denominator numerator via integer square root, correcting the negative irrational sign before integer division. The $\pi$ interval uses $\pi/4=4\arctan(1/5)-\arctan(1/239)$, verified by the double-angle law in the first quadrant and alternating sums. At each node enclose each exponential separately by its degree-three and degree-four Taylor polynomials at nonnegative argument divided by $2^{16}$, then square outwards 16 times. Enclose the squared norm at the **lower** weights by pairwise cosines, with degree-47 Taylor remainder and argument allowance; enclose its square root by integer squares and enlarge by the sum of all weight widths. All widths, chamber lengths and the normalizing square root are rounded outward. The two resulting intervals each have width below $4\cdot10^{-6}$ and are inside the enclosures at the start of this report.

## BL6 and replay

On a slice, signs of $Kv$ partition only the $v$ simplex and signs of $u^\top K$ only the $u$ simplex. On each product cell the two compared quantities are bilinear. At a zero denominator restrict to the two positive supports before using the BL5 matrix-pencil argument: transcendence makes every larger minor identically zero, so the nearby pivot continuation and differentiation are valid. This handles arbitrary tags in joint null cells as well. If $D=D(P\Vert Q)$, $z=p_C+q_C$, $T_C=\sum_C|P-Q|$, the inequalities actually give $z\le (1+4\rho L)T_C\le(1+4\rho L)\sqrt{2zD}$. Treat $z=0$ separately; an admissible coefficient is $2d_0(1+4\rho L)^2$. The chain rule for the unconditional TC dominates the conditional pair mutual information **averaged** over slices, not necessarily separately on every slice. The argument requires exact maximum information; moving off the vertex face is not covered.

In the switch example the two branches have identical one-port distributions except for the first port, which reveals the branch. Against the product of the actual marginals, the likelihood ratio is one on the inactive branch and $4w_j$ on active tag $j$; the latter cells carry probabilities summing to $\epsilon w_j$. This gives the exact excess by the KL definition. The rational tests use $\rho=7/3,11/4$ to exercise this algebra, all maximal proper subpanels for $d=2,3,4$, and two switch probabilities. They do **not** replace transcendence in the converse.

Commands completed with assertions active and no external packages or data:

    python -B -s -S -X utf8 repro/check_review_limits.py
    python -B -X utf8 repro/check_referee_profile.py
    python -B -s -S -X utf8 repro/check_referee_profile.py

The independent checker returned PASS on 1704 blind slices, 9876 Laurent terms, 896 harmonic pairs and the two nearest-strip enclosures above. AST inspection found an optimization guard and no floating or complex literals in either checker. The finite tests do not establish dominated convergence, rank constancy at transcendental parameters, or the general asymptotic quantifiers.
