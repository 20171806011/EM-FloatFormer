### O1. A global orbit loss is not the same as a registered row loss

G1 and G2–G5 register the target. We now **also quotient the loss** by a common phase or a sampled carrier ramp. This is potentially easier. Giving the minimizing orientation to each row tree would change the information structure.

Use W with $P$ chips per row. At a given budget let $f=(f_i)_{0\le i<n}$ be the word obtained by invoking the prescribed row rules from scratch on the same index and observation with a public tape including any per-row independent coins. Each invocation sees at most $k$ raw samples and no other row outputs. The evaluation loss is
$$
d_{\mathcal H}(X,f)^2=\min_{H\in\mathcal H}\frac1n\sum_i |X_i-H_i f_i|^2,\qquad
H_i=e^{\mathrm{i}(\phi+\omega i)}, \tag{13f}
$$
with either $\omega=0$ (phase quotient) or both angles arbitrary (ramp quotient). Take expectation **after** this minimization. The full decoder has its own minimizing orientation. This is not an independent phase choice per row. Time registration and gain units are fixed by the experiment: a time tag and a positive amplitude reference can remove them in G1; in G5 use the registered pre-channel target in its source units without any supplied references.

**Theorem O.** In W with either quotient the endpoint is $b$, the sharp order for flat chips is exactly that of W for $0<\tau\le\tau_0<v-b$ and small $h_*$, and at fixed $k\ge P$ the vanishing-slack limit is $v$ (at zero reads, one). The same endpoint and read order hold for the quotient version of G5 by the known-offset subexperiment and the absolute-loss upper bound. For fixed $P$ and a fixed chip vector (nonzero entries in G5), the ADC expansion (9) and its two strict-margin implications still hold for both quotient versions. This is word-consistent loss, not online recovery of the minimizing phase.

**Preliminaries.** Write $\|z\|_n=\|z\|_2/\sqrt n$. Bounded expected loss implies bounded $E\|f\|_n^2$ by the triangle inequality. A phase grid of spacing at most $1/n$ and a frequency grid of spacing at most $1/n^2$ need only $O(n^3)$ combinations. Every allowed orientation is then within $2/n$ in sup norm of a grid member (use a reduced grid for phase only). A best grid orientation $H_B$ increases expected loss by $o(1)$ by the $L^2$ triangle inequality. Conditioning additionally on the measurable grid selector $B$ costs $H(B)=O(\log n)$ nats. It need not be independent of the source or observations. In particular W1 implies
$$
h(X^n|W,C^s,B)\ge n\log(\pi e v)-nR+L(s)-o(n).
$$
Comparing to the Gaussian centered at $H_B f$ proves (1) for the posterior with $B$ included. Apply separately to full and local decisions. This gives the full lower bound and $L(s)/n\le h_*/b+o(1)$, so the W1 degradation still applies to the **original** Markov index. For zero reads, $B$ is a function of $W,X^n$ alone. Hence $I(W,B;Y_s)\le L(s)+O(\log n)$, and the W1 conditional mean bound with $(W,B)$ gives the zero-read limit. Absolute-loss achievability suffices throughout.

**Three comparison tools.**

1. **Validation with an independent noisy copy.** Choose $t_0=s+\delta_0$ in W1 with $d(t_0)\ge v-\zeta$ and $\delta_0=O_\zeta(h_*)$, and put $t=t_0+h_*$ at fixed positive tolerances in the length limit. All choices of comparison channel, including the precision in O2, are deterministic for each code and length, made after averaging over all random variables. Auxiliary Gaussian draws are fresh and independent of the original code, tapes and noises. A full observer at $t_0$ can simulate $C^t$ and an extra $Y'=X^n+\sqrt{t'} Z'$ with independent noises given $X^n$, $t'=t t_0/(t-t_0)$. Indeed add $\sqrt{t-t_0}\,Z$ to the matched observation and subtract $t_0 Z/\sqrt{t-t_0}$ from it for the second copy. The Gaussian noises have zero cross covariance. Keep the transverse chips with the first copy. For any rule $f(W,C^t)$ bounded by $M$ per coordinate, choose the grid orientation minimizing its distance to $Y'$. Excess loss against the source over the oracle grid optimum is at most
$$
4\max_B |n^{-1}\operatorname{Re}[(Y'-X^n)^* H_B f]|,
$$
where $H_B$ acts by diagonal multiplication and the real part is of the full scalar product. Conditional on the source, index and first copy, the real terms inside the absolute values are centered Gaussian with variance at most $t'M^2/(2n)$. The expected maximum tends to zero: for $l$ centered Gaussians of variance $\le a^2$ the positive exponential moment of the maximum absolute value is at most $2l e^{u^2a^2/2}$ at $u>0$ by summing both signs. Apply log and Jensen and minimize in $u$ to get $a\sqrt{2\log(2l)}$ for the mean. Here $t'$ is bounded at fixed $h_*$; the validation error is $O(M\sqrt{\log n/(n h_*)})$, which uses the length-first convention. Grid approximation and the full-observer risk therefore give
$$
E d_{\mathcal H}(X,f(W,C^t))^2\ge v-\zeta-o(1). \tag{13g}
$$

2. **Fixed-query approximation of orbit distance.** For $|x_i|,|y_i|\le M$ let $a_i=\bar x_i y_i$, $A(\omega)=n^{-1}\sum_i a_i e^{\mathrm{i}\omega i}$. Write $B_*=\max|A(\omega)|$ over the allowed frequencies. The squared orbit distance is $\|x\|_n^2+\|y\|_n^2-2B_*$ by optimizing the constant phase. In ramp scoring for an integer $l\ge2$ put
$$
J_l(a)=l\cdot n\int_0^{2\pi}|A(\omega)|^{2l}\frac{d\omega}{2\pi},\qquad
B_*^{2l}\le J_l(a)\le l M^4 B_*^{2l-2}. \tag{13h}
$$
The polynomial $A^l$ has at most $l\cdot n$ coefficients. Apply Cauchy–Schwarz to the sum with phase factors and integrate the square by harmonic orthogonality. The upper bound uses $\int |A|^2\,d\omega/(2\pi)=n^{-2}\sum |a_i|^2$. Thus $J_l^{1/(2l)}$ approximates $B_*$ uniformly in length. Indeed after dividing by $M^2>0$ the upper estimate is $l^{1/(2l)}b_1^{1-1/l}$ for $b_1=B_*/M^2\in[0,1]$. Uniform convergence follows first away from zero and then by $b_1^{1-1/l}\le\sqrt{b_1}$. For phase-only scoring use $J_l=|A(0)|^{2l}$.

Sample $i_1,\ldots,i_l,j_1,\ldots,j_{l-1}$ independently and uniformly and set $j_l=\sum i_h-\sum_{h<l}j_h$. Return zero if out of range, otherwise $l$ times the real part of $\prod_h a_{i_h}\bar a_{j_h}$. The expectation equals $J_l$ by expanding the integral, and each index has point probabilities at most $1/n$ counting only valid samples (condition on all but one summand for the computed index). For phase only take $2l$ independent indices and omit the prefactor $l$. Each result is bounded by $lM^{4l}$. Average $q$ independent repetitions conditional on the word, replace negative averages by zero, then take the $2l$th root. Expected absolute error from $J_l^{1/(2l)}$ is at most $(l^2 M^{8l}/q)^{1/(4l)}$ by the variance bound and $|x^\alpha-y^\alpha|\le|x-y|^\alpha$ for nonnegative inputs and $0<\alpha\le1$ (integrate the decreasing derivative). Norm squares are estimated by uniform rows with error at most $M^2/\sqrt q$. A bounded statistic therefore approximates expected squared orbit distance to arbitrary fixed precision with a constant number of row evaluations independent of $n$.

3. **Nonnegative discrepancy for rare-event transfer.** Use the same index configuration as in tool 2. On valid configurations put $P(x)=\prod_h x_{i_h}\bar x_{j_h}$ and output $l|P(x)-P(y)|^2$, zero on invalid configurations; again omit the prefactor for phase only. Its conditional expectation is
$$
J_l(|x|^2)+J_l(|y|^2)-2 J_l(\bar x y). \tag{13i}
$$
Products in the arguments are coordinatewise. The statistic is bounded by $4l M^{4l}$ and invariant under independent allowed orientations of each vector. Telescoping the products after optimal alignment, Cauchy–Schwarz on the $2l$ terms and the marginal index bound give an upper bound $4l^3 M^{4l-2}d_{\mathcal H}(x,y)^2$ on (13i). Conversely if $d_{\mathcal H}(x,y)^2\ge c_0$ for $0<c_0\le2M^2$, put $H=\max(\|x\|_n^2,\|y\|_n^2)$. Then $H\ge c_0/2$ and the cross maximum is at most $H-c_0/2$. The self terms sum to at least $H^{2l}$ by frequency zero. The subtracted term divided by $H^{2l}$ is at most
$$
2l M^4(2/c_0)^2(1-c_0/(2M^2))^{2l-2}.
$$
Use the same looser estimate for phase only. For fixed $M,c_0$ take $l$ large enough to make this at most $1/2$. Then (13i) is at least $(c_0/2)^{2l}/2$ on that separated set. This avoids searching a growing grid in the local test.


**Constant-gap lower bound.** Take $\zeta$ a small fixed fraction of $v-b-\tau_0$. Clip $f$ coordinatewise to a large disk and call it $f^M$. Disk clipping commutes with both orientations. As in W3, clipping raises the root expected loss at $s$ by at most $\|(|X_J|-M)_+\|_2$. In comparing the two experiments also clip $X$ to the same disk; this changes either root expected loss by at most the same amount by triangle inequality. Equation (13g) at $t$ therefore leaves a fixed positive gap between expected clipped losses for large fixed $M$. Use tool 2 with smaller fixed approximation error than one fourth of this gap. All row evaluations together need at most a constant times $k$ probes; they share the same tape. With $X,W$ and all coins in the calculation background, W2 and bounded-statistic comparison as in W3 force $\mu k h_*^2\ge c>0$. This also proves the stated fixed-depth limit using the absolute-risk upper bound. To resolve the small-$\tau$ logarithm a fixed additive comparison error is not enough.

### O2. Rare failure under an unobserved continuous alignment

Return to the **unclipped** local decision $f$ and let $B$ be its best grid orientation at $s$. Conditioning the posterior on $B$ costs few nats but might change its mean sharply at one noise level. The following smoothing step deals with this dependence.

Given $D=(W,C^s)$ add an independent observation $U_\lambda=X^n+Z/\sqrt\lambda$. For $1/s\le\lambda\le3/s$,
$$
\int_{1/s}^{3/s} E\|E[X^n|D,B,U_\lambda]-E[X^n|D,U_\lambda]\|_2^2\,d\lambda
\le H(B). \tag{13j}
$$
Indeed apply the convolution differentiation in W1 at each fixed $D$ to $I(B;U_\lambda|D)$ and change variables from noise variance $t'=1/\lambda$ to precision. The unconditional prior at this step need not be Gaussian: its smoothed score is still the conditional average of the scores given $B$, and the squared mean gap gives the derivative. Conditional on a tape and the original $C^s$, the input law before the two finite labels is a product posterior Gaussian with a finite translated center. Conditioning further on positive-probability labels preserves the domination argument in W1. Integrate the nonnegative derivative over $D$ and bound the information increase by $H(B)$.

Choose a precision in this interval giving squared mean gap $O(\log n)$, and put $r=(1/s+\lambda)^{-1}\in[s/4,s/2]$. Conditional on $D$, $U_\lambda$ is equivalent to the matched statistic
$Y^r=r(Y^s/s+\lambda U_\lambda)$.
Its noise variance is $r$ and its noise covariance with $Y^s$ is $r$. Add the transverse part of $C^r$ by the Gaussian bridge in W3: on each transverse coordinate take $r/s$ times its value at $s$ plus independent variance $r(1-r/s)$ noise. This gives the W3 joint law, with $C^s$ conditionally degraded from $C^r$, and adds no information in (13j). Write
$$
g=E[X^n|W,C^r],\qquad g_B=E[X^n|W,C^s,C^r,B].
$$
Thus $E\|g_B-g\|_n^2=o(1)$. Here $B$ may depend on the *whole* local output word. The refinement kernel $P(C^r|X^n,D,B)$ still equals $P(C^r|X^n,C^s)$, since $B$ is determined by $X^n,D$.

Use W3 with the constants there evaluated at this $r$; denote its regression coefficients by $A_r,B_r$ to distinguish the label. They and $A_r^{-1}$ are bounded uniformly on the interval. The posterior comparison with reference mean $H_B f$ now yields (4) with $g_B$ in place of $g$ and $H_B f$ in place of $f$. Replacing $g_B$ by $g$ costs $o(1)$ in root mean square. With
$$
T_z=A_r^{-1}\left[g-B_r(Y^r-(r/s)Y^z)\right],\qquad z=s,t,
$$
this proves $E\|T_s-H_B f(W,C^s)\|_n^2\le C\tau+o(1)$. **Only $g$, not $g_B$, is used for the probe comparison.** Couple the increased channel by adding independent variance $t-s$ noise in each matched direction. Then
$$
(E\|X^n-T_t\|_n^2)^{1/2}\le
\sqrt{b+\tau+o(1)}+C\sqrt\tau+C\sqrt{t-s}+o(1).
$$

Clip $T_z,f(W,C^z)$ to radius $M$, obtaining $T_z^M,f_z^M$. At $s$ the expected squared orbit discrepancy is $\le C\tau+o(1)$ by nonexpansion. At $t$, $f_t^M$ is subject to (13g) because the coupled observation has the right marginal. Clipping $T_t$ increases its root error against $X$ by at most the Gaussian tail norm used above. Hence by the triangle inequality
$$
(E d_{\mathcal H}(T_t^M,f_t^M)^2)^{1/2}
\ge \sqrt{v-\zeta-o(1)}-(E\|X^n-T_t^M\|_n^2)^{1/2}.
$$
Take fixed large $M$, then small enough $\tau,h_*$. The right side is bounded below by a positive constant since $v-\zeta>b$. As the squared distance is bounded by $4M^2$, it exceeds some fixed $c_0>0$ with probability bounded below by a positive constant.

Run tool 3 for this $c_0,M$ and divide the statistic by $4lM^{4l}$ to obtain a number in $[0,1]$. Accept if an independent uniform number is below it. Acceptance probability is $O(\tau)+o(1)$ at $s$ and bounded below at $t$. W2 applies to added noise with common background $C^r,W,X^n$ and the tapes. The test uses at most $2l$ local calls and the $2l$ matched rows of the comparison vectors, at total squared chip weight at most $2l(\mu k+1)$. The validation and refinement couplings need only agree on the marginal $(X,W,C^t)$ and $h_*$ is taken small enough that $t-s\le s-r$. The weight bound is also valid for overlapping paths by taking the union of queried addresses. Thus as in (5) and the binary event bound of W3,
$$
C h_*^2(\mu k+1)\ge c\log(1/\tau)-O(1)
$$
after the length limit. This proves the required order. A drawn grid selector depending on every answer was **never** supplied as common background to W2.

**ADC endpoint.** At fixed mesh in W, a best orientation for a full word of outputs can be replaced, at $o_n(1)$ expected loss cost, by a selector using only all source and side **labels** and the tape. To see this, replace $X_i$ in choosing the grid optimum by its conditional mean given those labels. The residuals are independent centered given the labels; at fixed mesh they have uniformly bounded fourth moments over the finitely many label combinations. Write the centered residuals as $R_i$. Conditional on both label sets and the tape the outputs are fixed and
$$
E\left|\frac1n\sum_i \bar R_i H_i f_i\right|^8
\le C_\Delta n^{-8}\left(\sum_i |f_i|^2\right)^4
=C_\Delta n^{-4}\|f\|_n^8
$$
for each fixed grid orientation. Indeed the conditional eighth moments are bounded at fixed mesh. In the expansion, a singleton index contributes zero. For any remaining pattern of index multiplicities $a_j\ge2$ summing to eight, the absolute coefficient sum is at most $\prod_j\sum_i |f_i|^{a_j}\le(\sum_i |f_i|^2)^4$ by normalizing the squared magnitudes to sum to one. Sum over the bounded number of multiplicity patterns. Taking the maximum over the $O(n^3)$ grid members by summing eighth moments and taking eighth roots **conditionally**, the expected maximum absolute residual correlation is $O_\Delta(n^{-1/8})E\|f\|_n=o_n(1)$. The selector's excess is at most four times this maximum since all orientations have equal norm. The selector costs only $O(\log n)$ nats and, unlike a phase chosen from analog values inside a cell, it preserves the original product law inside the cells given both sets of labels. Therefore (11) and its within-cell score argument apply with $B$ included in the posterior, costing $o_n(1)$ extra per symbol. Use the resulting conditional mean if that lowers the aligned risk. This gives the same ADC lower coefficient. Q1 or G5 gives the upper coefficient and the strict-margin upper cost; the analog quotient lower bound applies by simulation. This proves O. $\square$

O concerns the change to a **common phase/ramp orbit score**. It does not apply a per-row phase genie, a per-word unbounded attenuation of the target, or a cost-free rescheduling of arbitrary erasure addresses. The proof above does not by itself establish the exact finite ADC variational formula (12) for this changed scoring rule. The next section resolves that point in W, not in unknown-calibration G5. G5's masked absolute-risk threshold should not be transferred to a quotient score.
