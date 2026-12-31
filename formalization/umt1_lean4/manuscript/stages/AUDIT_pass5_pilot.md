# Pass 5: moving CFO aliases and the independent two-date pilot problem

**Disposition.** CL5 and PL2–PL4 pass in the stated Gaussian experiments. PL1's **value** passes, including coincident dates; one sentence about making the probability constraint tight needs the qualification below. Ancillary randomness must be jointly independent. I condition on CL1 and the CL3 coordinate change, not on a CL3 limit with the order of limits reversed. This is not a second review of CL1–CL4, CL6–CL7, interleaved archive coding or a non-Gaussian experiment.

Reviewed material (SHA-256 at inspection):

| File | Digest |
|---|---|
| stages/AUDIT_pass4_limits.md | 85690CD5EE651228884BDBE66ABD072E4B6C752BF8718E7F1AA76C4D85F6BB9B |
| stages/AUDIT_pass4_interleaving.md | 31EE5364AFD270FB46A5180A8BD917250CB533002C6AE8136BBE91BB41D22799 |
| stages/M3f_profile.md | 7EBD08E61C473309720D702A36C64EC51BAE81C4E3D9941BD8AC81446CC0F37A |
| stages/M3g_release.md | 05A02BBBC08219D411171F53B66E1BD85673545629287983A663E1A6C031D3A6 |
| repro/check_review_limits.py | B40DF69857AFD4F3283088A794010D74CC6007D9F7B4C1EDB1BC61CFB18A31B5 |
| repro/check_review_interleaving.py | 1BE5D5E47E186F5F5092FAA4EC18D2A3A3A2E9702C40440B5363C7A301C7B0DC |

CL5 and its coefficient calculation agree in the report and chapter. PL1–PL4 at inspection differ from the report only in headings, tags, the fixed-$p$ convention and certificate pointers. I replayed the relevant existing functions and wrote an independent [rational verifier](../repro/check_referee_pilot.py). The numerical checks below concern specific expressions and examples, **not** the asymptotic implications.

## 1. CL5: two terms above the interior window

### What has to be relative

Keep the EQ9 and CL1 hypotheses, in particular $M,m\to\infty$, fixed positive energies, $(\ln N)/m\to R\in(0,\infty)$, $A\to\infty$ and $\ln A=o(M\ln M)$. The benchmark is the *same finite* $G_*$, bounded away from zero eventually. The CL1 error is $o(T^{-2})$ since $T^2=AM^4$ and the last half of the factorial alone suffices. The claimed equivalent is relative to the **sum**, not an expansion to accuracy $o(\min\{\Pi_M,T^{-2}\})$. In particular it does not resolve the smaller summand after subtracting an estimate of the larger one.

I checked the following possible failures.

* **Double counting, winding, growing alphabet.** $s=T(\Omega'-\Omega)-2\pi Hk$ is principal in units of $H$, not $T$. Thus $|k|\le M$ and the third component's residual offset is $2\pi H(\sqrt2 k-l)=2\pi\sqrt A\,y$. The second component $r+s$ need not be principal, but its circular distance plus $|r|$ controls $|s|$. This is enough for CL3a. For distinct indices the norm $|2(\Delta k)^2-(\Delta l)^2|$ is a positive integer. Consequently
  $$
  1\le |\Delta y|\big(2\sqrt2|\Delta x|+|\Delta y|/M^2\big).
  $$
  Hence $|\Delta y|>1/7$ for $|\Delta x|\le2$, and $|\Delta x|>1/64$ if $M\ge32$ and $|\Delta y|\le16$. This applies against the origin too. The number of branches at $|y|\le8$ is bounded independently of alignment.
* **Linearization versus a very small deficit.** With $B_0^2=40\ln T$ the large-noise exception has probability at most $3T^{-40/3}$. The separated $y$ sum in CL3a is bounded for $A\ge1$, even before restricting to finitely many aliases. Against the origin lower bound on the normalizer, increasing the absolute constant in the truncation makes each discarded fraction $o(T^{-4})$. On the retained region all three unwrapped entries are $O(B_0)$ and the log likelihood distortion is $O(B_0^3/H)=o(1)$ since $T\le H^2$. An additive TV estimate of this order would fail. Normalizing two positive kernels whose ratio is in $[1-\eta,1+\eta]$ bounds every nonnegative expected cost between factors $(1-\eta)/(1+\eta)$ and its reciprocal. Taking the infimum over the *same* unit actions preserves both inequalities. This justifies the relative comparison even on noisy records where the best action changes.
* **Missing or spurious slope variance.** Center $t=(0,1,\sqrt2)$ to $w=t-\bar t\mathbf1$. Then $\|w\|^2=\kappa/3$, the fitted slope is the inner product with $w/\|w\|^2$, and its third coefficient is $(2\sqrt2-1)/\kappa$. This vector is orthogonal to $(\sqrt2-1,-\sqrt2,1)$. The outer fitted shift $\mu$ and inner slope residual $e$ each have variance $3/(2\kappa)$, but only the latter affects the modulus after removal of the common phase. The shift of the strip and the phasor is **the same** $x_i'=x_i-d_*y_i/M^2$. Integration over the uniform true $\Omega$ gives $h_T(u)$, not a uniform law conditional on the fitted slope. The Gaussian factor is $\exp(-3/(4\kappa T^2))$; there is no second independent copy of the variance in the exponent.
* **Clipping and endpoints.** Under the true density $h_T(u)\phi(W)$, the origin contribution is exactly that density in the posterior denominator. Multiplying the bounds $p_i\le1$ and $p_i\le h_T(u+x_i')\phi(W-b_i)/(h_T(u)\phi(W))$ by the true density gives the overlap bound in CL5a. Integrating $e^2$ against the unnormalized branch instead gives the stated weighted second-moment bound. This remains true after any deletions retaining zero. A Pell denominator in $[M/6,M/2]$ exists for large $M$ since consecutive positive denominators have ratio below three; the norm identity gives $|y|\le3$. Thus the $|y|>8$ tail is negligible against $\Pi_M$. For the remaining strips $M\zeta=O(1/M+\sqrt{\ln T}/H)=o(1)$, while $\ell_i\ge1/M$ and $|\sin\pi x_i|\ge2/M$ at the interior nonzero indices. At $|k|=M$, $\sin^2\pi x_i'=O(M^{-4})$, so the endpoint error divided by $T^{-2}$ is $O(\zeta\sqrt A e^{-cA})=o(1)$. Dropping these endpoints merely because they have zero limiting strip length would not suffice. Off the strips, for unnormalized masses $m,n$ the TV distance of their normalizations is at most $\|m-n\|_1/m(\mathrm{all})$; the true density cancels this denominator bound. There is no assumed uniform bound on the other likelihood ratios.

### Overlaps: a uniform alternative to the subsequence step

Put $d=1/64$, $w_i=\ell_iD(x_i)e^{-b_i^2/4}/|b_i|$. The two-point loss has $\sin^2(\pi x_i')$ in its numerator after rationalization. In the substitution $q=2b_iW-b_i^2$ the density is
$$
\frac{e^{-b_i^2/4}}{2\sqrt\pi |b_i|}\exp[-q/2-q^2/(4b_i^2)].
$$
This checks both the power of $|b_i|$ and the factor of two. Dividing the loss by its sine squared leaves an integrable envelope after weighting, including at a vanishing sine, and a positive integral bounded away from zero. Also $|\sin(\pi x_i')|/|\sin(\pi x_i)|=1+O(1/M)$. The same substitution bounds the integral of $\sin^2(\pi x_i')\min(1,e^{q_i})$ by $Cw_i$, and its integral outside $|q_i|\le A^{1/4}$ by $Cw_i e^{-A^{1/4}/2}$. The windows are disjoint: their centers are separated by order $\sqrt A$ and their radii are $O(A^{-1/4})$. On the window for $i$, with no closer present competitor, the other likelihood ratios are $O(e^{-cA})$. The pair action is within $4|\sin(\pi x_i')|$ of one by radial projection, so its perturbation cost has the sine-squared factor needed even when $M$ is extremely large.

Suppose a present competitor $j$ lies strictly between zero and $b_i$. Then
$$
\frac{b_i^2-b_j^2}{4}\ \ge\ \frac{3\pi^2}{49\kappa}A\ >\ A/8.
$$
If $\ell_j\ge d e^{-A/32}$, then $|x_j|\ge d$ and $\ell_j\sin^2(\pi x_j)\ge4d^3 e^{-3A/32}$. Thus $w_i\le C e^{-A/32} w_j$. Otherwise $\ell_j<d e^{-A/32}$. If the intervals overlap in positive length, $\ell_i>d$: on the same side use the $x$ spacing, and on opposite sides use $\ell_i+\ell_j>1$. The overlap is then at most an $e^{-A/32}$ fraction of $i$'s interval. The upper envelopes above depend on $u$ only through presence, so either argument saves an exponential. Summing over boundedly many ordered pairs gives $O(e^{-A/32}\Pi_M)$ for these bad portions. This proves the needed negligibility without any assumption about how fast an alias approaches an endpoint. It is not an exponential error estimate for the *entire* equivalent.

### Independent verification of the seven finite coefficients

The script checks the finite strip using $\lfloor\sqrt{2(Mk)^2}\rfloor$ and evaluates $y$ by the integer norm divided by $k\sqrt2+l$. In 22 choices of $M$ there are 720 strip points including origins, 22 endpoints, 16 one-cell edges and 3,498 ordered positive-length overlaps with a closer competitor, 98 of them with $\ell_j<1/64$. These counts test the geometry; they do not establish the uniform argument.

For an independent calculation of $D$ set $t=\sin^2\pi x$ and
$$
K(t)=\int_0^{\pi/2}\frac{du}{\sqrt{1-t\sin^2u}},\qquad F(t)=2K(t)/\pi .
$$
For $0<t<1$, integrate the symmetrized $z$ integral for $D$ by parts and put $z=\cot u$. This gives $(2t/\sqrt\pi)\int_0^{\pi/2}\cos^2u/\sqrt{1-t\sin^2u}\,du$. Integrating the derivative of $\sin u\cos u/\sqrt{1-t\sin^2u}$ identifies that integral as $2(1-t)K'(t)$. Differentiation is justified on compact subintervals of $t<1$. With $\lambda=(1-\sqrt{1-t})/(1+\sqrt{1-t})$ the substitution $\sin u=(1+\lambda)\sin v/(1+\lambda\sin^2v)$ gives $K(4\lambda/(1+\lambda)^2)=(1+\lambda)K(\lambda^2)$, since the square root in the original integrand is $(1-\lambda\sin^2v)/(1+\lambda\sin^2v)$. Consequently
$$
D=\frac{2\sqrt\pi\,\lambda(1-\lambda)}{1+\lambda}
\left[F(\lambda^2)+2\lambda(1+\lambda)F'(\lambda^2)\right].
$$
The coefficients of $F$ are $\binom{2n}{n}^2/16^n$ by the binomial expansion and the integration-by-parts recursion for even sine moments. They are at most one, so the tails at $z=\lambda^2$ are bounded by $z^{144}/(1-z)$ and its derivative. At $t=1$ direct integration gives $2/\sqrt\pi$. At $A=16$, $|y|>2$ implies $b_i^2/4>192$, so each such term is at most $2(10/27)^{192}$ using $e>27/10$. All other nonspecial evaluations in this table have $z<1/2$. The seven exact floors of $10^{18}\Pi_M(16)$ agree with the chapter; both signed branches were added separately. These are not evaluations of a finite optimal delayed code.

## 2. PL1–PL3: optimal release, uniformity and the second lattice

### PL1 proof correction and independence

**If $P=L$, every admissible rule has $\Pr(N\le P)=1$.** For $p>0$ the statement that equality in that constraint is harmless cannot literally mean equality is feasible. Replace it by: “For $P<L$, thin the early flag by independent coins down to mass $1-p$; the nonnegative conditional cost of release cannot increase. For $P=L$ stop at $L$, the conditional cost is identically zero, and PL1 holds directly.” Splitting an artificial flag at coincident dates has no effect on the observable stopping time. At $P=0<L$ the early flag is just an independent coin. Deferral first to $P$ or $L$ is admissible by simulating the old rule, and posterior projection at those dates cannot hurt. The optimal conditional-cost threshold is rotation invariant, the report is equivariant and atom splitting can use an invariant coin. Thus both the release probability and the conditional-on-frame risk are constant in the frame, proving the worst-frame statement from the Haar lower bound.

Read ancillary independence as independence of the **joint** extra tape from the tuple consisting of frame and all pilot noises. Separate marginal independence of individual ports is insufficient: for a fair sign frame $g$ and independent fair $h$, ports $h$ and $gh$ each have the required marginal independence but together reveal $g$. The verifier includes this witness. PL1 is about squared frame error with the posterior mean available, not unit-modulus reports or a clipped radius below one.

### PL2 uniform screening

* For a nearest pair the transverse coordinate integrates to one. The one-dimensional denominator gives $e^{-x}\operatorname{sech}(2\sqrt x\,t)/(2\sqrt\pi)$ times $e^{-t^2}$; hence the pair integral is asymptotic to $\sqrt\pi e^{-x}/(4\sqrt x)$. The count $Mr_M/2$ is essential at $M=2$. For a competing root with $r=v_j/u\ge1$ the midpoint comparison reduces to $5r^2-1\ge\sqrt{1+2r^2}$, whose squared difference is $r^2(25r^2-12)>0$. Nonadjacent pairs have exponent at least $4xj^2/\pi^2$, and $\sum_{j\ge2}j^2 e^{-4xj^2/\pi^2}=O(e^{-16x/\pi^2})$ for $x\ge1$. No factor proportional to the alphabet size was lost.
* The best adjacent displacement is $2\sqrt{x}(-u,\pm c)$. In true coordinates its log likelihood ratio is $-4x-4\sqrt x(uX-c|Y|)$. For $M=2$ there is only one displacement. On the stated good event the nonadjacent tail, even with its $r^2$ factor, is exponentially smaller than $T$ uniformly, because $4(4/\pi)^2-(2/5)(4/\pi)>5>4.4$. The posterior displacement squared is at most the off-atom probability times the posterior second moment about truth. This keeps the small factor $u^2$ before truncation.
* The density formula for $Z$ follows on $Y\ge0$ by the orthogonal coordinates $(uX-cY,cX+uY)$. Fixed $0<p<1/2$ keeps its lower $p$-quantile uniformly within a compact negative interval. For **signed** $Y$ the joint density of $(Z,Y)$ is $e^{-Y^2-(Z+c|Y|)^2/u^2}/(\pi u)$. It is uniformly bounded near that interval and $Y=0$ even for $u\to0$. On $|Y|\le x^{-1/4}$ a threshold discrepancy requires a $Z$ interval of width $O(x^{-1/2})$, costing $O(x^{-3/4})$. On the complement either there is no second neighbor or $c\ge1/2$. Thus the CDF error is $o(x^{-1/2})$, which is stronger than simple convergence in probability. The quantile shift is $o(x^{-1/2})$ by the positive density bound. The Stieltjes integrand after extracting its exponential factor has bounded variation from this cutoff upward, so cutoff atoms, shifts and CDF replacement all contribute $o(x^{-1/2})$. Charging exceptional probability times a unit loss instead would be invalid here.
* For $x_P\ge x_L/3$ the screened early component is negligible. Otherwise, in the future pair bound put $t=x_L-x_P$ and $b=1-\max\pi_i$. Then $R_P\ge2u^2 b$; removing terms involving a largest atom bounds each cyclic affinity by $2\sqrt b+b$. The sum over displacements gives $C u e^{-t}\sqrt{R_P}$, so the subtracted contribution divided by $\Delta(L)+B_P$ is $O(x_L^{1/4}e^{-x_L/6})$. This lower argument uses an optimizer, not an assumption that the prefix-risk ranking is always optimal. The transition for $a=4x_P+4\sqrt{x_P}z_{M,p}-x_L=O(1)$ uses $\sqrt{x_L/x_P}\to2$. The ratio and the order criterion are correct for integer dates with fixed $p$; there is no uniform claim in $p\to0$ or $p\to1/2$.

### PL3: why the conditional mixture is correct

On compact noise sets the rescaled displacements obey the two-sided chord comparison in the chapter. It bounds the Gaussian sums through second moments; at vanishing mesh their tails are bounded by integrals of a Gaussian times a quadratic, uniformly once the mesh is at most one. The moment estimate follows from $sR\le E(|W|^2\mid U)$ and conditional Jensen. Rotation invariance transfers it to the actual-truth coordinates. In the cases $\rho=0$, $a=0$ with $\rho>0$, and $\rho=1$, respectively, the scaled conditional future costs are $0$, $\rho/2$, and $D_a(Y)$ in the limit. The first uses $s_L\Delta(L)\le1$ and does not require any finite limit for $x_L$. The last uses periodicity.

For $a>0$, $0<\rho<1$, there is a useful posterior consistency check. Given $y$, draw $J$ with probabilities $w_j^{(a)}(y)$ and put $h=2\sqrt a$, $Z=\sqrt{(1-\rho)/\rho}\,hJ+Y'$. Multiplying the prefix and new likelihoods gives posterior weights in $k$ proportional to
$$
\exp\!\left[-\left(\sqrt\rho\,y+\sqrt{1-\rho}\,Z-hk/\sqrt\rho\right)^2\right].
$$
This just completes a square. The variance of $h k$ has an outside factor $\rho$; subtracting $hJ/\sqrt\rho$ from the argument leaves it unchanged by periodicity and gives precisely PL3's mixture. In particular $0\le B_{a,\rho}(y)\le D_a(y)$ by total variance. For a check of the mean, fold $Y$ modulo $h$. Given its residue, $Y-hJ$ has the law of a Gaussian with that residue, so after averaging it is again $\varphi$-distributed. Hence $E B_{a,\rho}(Y)=\rho d_{a/\rho}$. Neither identity licenses using the unobservable true noise as the release statistic.

The script compares the two centered finite weight systems on 245 triples with $a=\ln2,\rho=1/2$, prefix and fresh imaginary noises integer multiples of $\sqrt{\ln2}$, and indices $-5,\ldots,5$ shifted with the origin. Common half-integer exponents cancel upon normalization. These rational tests check signs, centering and scaling, not convergence of a discrete surrogate to a Gaussian.

## 3. PL4: independent enclosures

### The binary screen actually minimizes the full objective here

Let $m$ be the prefix posterior mean for $C_2$ and let $S$ be the posterior mean based on the future observations alone under a fresh fair prior. Its fair predictive law is symmetric; with the prefix the density multiplier is $1+mS$ and the new mean is $(m+S)/(1+mS)$. Thus for $|m|<1$ the conditional expected variance reduction is
$$
(1-m^2)^2 E_{\rm fair}\frac{S^2}{1-m^2S^2}.
$$
This follows by squaring the update minus $m$ and averaging the two signs of $S$. For $r=m^2<1$, the derivative of $(1-r)^2/(1-rS^2)$ is $-(1-r)(2-(1+r)S^2)/(1-rS^2)^2<0$. With nontrivial future information the reduction is strictly decreasing in $|m|$. Hence the PL4 magnitude screen minimizes PL1's exact conditional cost, not just its early component. This is a binary symmetry calculation only. Nine finite rational threshold/dual comparisons include uninformative, noisy and mixed future experiments.

At $P=36,L=120,\Gamma=1$ write $S_j$ now for the real pilot sum. Release means $|S_P|\ge30$. Given $S_L=s$, the prefix is Gaussian of mean $3s/10$ and variance $63/5$: subtract $(P/L)S_L$ from $S_P$ to obtain a Gaussian residual uncorrelated with the total and independent of the sign. The release probability is at most $2e^{-250/7+5|s|/7}$ by the exponential Gaussian tail bound, using $(30-3|s|/10)_+^2/(126/5)\ge250/7-5|s|/7$. Multiplying the symmetric predictive density of $S_L$ by $\operatorname{sech}^2(2s)$ gives $e^{-120-s^2/120}\operatorname{sech}(2s)/\sqrt{120\pi}$. Therefore the late risk removed on early records obeys
$$
0\le e^{120}E[R_L\,\mathbf1_{\rm release}]
\le\frac{8 e^{-250/7}}{(2-5/7)\sqrt{120\pi}}.
$$
Subtract this contribution from $e^{120}(\Delta(L)+B_P)$. The following give independent arithmetic bounds:

* At 11 the scaled Gaussian tail $e^{121}\int_{11}^\infty e^{-t^2}dt$ is bounded by truncating after terms 19 and 20, starting with term zero $1/22$ and multiplying by $-(2j-1)/242$ for term $j$. Integration by parts on $\int_{11}^\infty t^{-2j}e^{-t^2}dt$ leaves a remainder of alternating sign. For $e^{120}B_P$ multiply that tail by $4e^{-1}/\sqrt\pi$ and by an interval $[1-e^{-120},1]$ from the hyperbolic cosine. For the late probability use $\int_0^1e^{-t^2}dt=e^{-1}\sum_{j\ge0}2^j/(2j+1)!!$ by expanding $e^{1-t^2}$ and integrating $(1-t^2)^j$ by parts. Beyond term 41 the tail is bounded by twice the first omitted term.
* For $e^{120}\Delta(L)$ integrate Taylor polynomials of degrees 19 and 20 for $\exp(-v^2/480)$ against $\operatorname{sech}(v)/(2\sqrt{120\pi})$ over the line. The integral remainder has the sign of the next term at every nonnegative argument. For each $j$, on $v\ge0$ expand
  $$
  \operatorname{sech}v=e^{-v}\sum_{k\ge0}\big[(1-e^{-2v})/2\big]^k .
  $$
  Expanding the first 96 powers and integrating $v^{2j}e^{-(2m+1)v}$ by parts gives the integer weights in the script. The discarded geometric tail is at most $2^{1-96}e^{-v}$, so the full moment divided by $4(2j)!$ has error at most $2^{-96}$.

This yields the strict floor certificates
$$
\lfloor10^{25}p\rfloor=786496035251425653293896,\qquad
\lfloor10^{13}\mathcal R/\Delta(L)\rfloor=14669249745756.
$$
They are interior to the PL4 enclosures.

### A product check of the lattice constant

Use PL4's periodized Gaussian $Q$ and $q=e^{-\pi^2/4}$. To avoid truncating $1/Q$ in powers of $Q-1$, consider
$$
P(z)=\prod_{r\ge1}(1+q^{2r-1}z)(1+q^{2r-1}/z).
$$
The Laurent expansion converges absolutely and uniformly on every closed annulus away from zero, by summability of the absolute deviations of the factors from one. Shifting indices gives $P(q^2 z)=P(z)/(qz)$. Comparing coefficients gives $a_{n+1}=q^{2n+1}a_n$, so $P(e^{it})=a_0 Q(t)$ with $a_0>0$ by positivity of the coefficients. Expanding the logarithms of the individual factors on the circle is absolutely summable through two derivatives since $q<1$. For $m\ne0$, the coefficient of $\log Q$ is $(-1)^{|m|-1}q^{|m|}/(|m|(1-q^{2|m|}))$. Thus, writing CT for constant coefficient,
$$
\operatorname{CT}(Q'^2/Q)=-\operatorname{CT}\big(Q(\log Q)''\big)
=2\sum_{m\ge1}(-1)^{m-1}\frac{m q^{m^2+m}}{1-q^{2m}} .
$$
The term ratios in absolute value are at most $2q^4<1$. Eight terms and the next-term bound, substituted in $d_1=1/2-(\pi^2/4)\operatorname{CT}(Q'^2/Q)$, give
$$
\lfloor10^{45}d_1\rfloor=464256057069581487316463701950816717524360723 .
$$

### Replay details

The verifier uses exact integers and fractions with outward rounding to a $10^{-66}$ grid. Square roots are bracketed by integer squares; $\pi$ uses $6\arctan(1/\sqrt3)$ and the alternating series. Cosines on the reduced positive quadrant use alternating Taylor bounds. For $0\le x\le256$ the positive exponential at $x/256$ is enclosed by degree 48 and twice the next term, then inverted and raised to 256. No random sampling or file inputs are needed. Both standard and site-disabled runs passed:

    python -B -X utf8 repro/check_referee_pilot.py
    python -B -s -S -X utf8 repro/check_referee_pilot.py
