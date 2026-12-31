### W6. The approach to the critical edge: all power exponents

This supplement concerns the analog one-chip W experiment, not a uniform-in-aperture ADC claim. Let $0<\eta\le\eta_0<v-b$ be the **improvement over the no-index side estimate**. Put $\tau=v-b-\eta$ and $L_\eta=\log(e/\eta)$. There are positive constants depending on the fixed $s,R,\eta_0$ such that
$$
1\le K^*\le C\left(1+\frac{\eta^2}{\varepsilon^2}\right),\qquad
\eta\le C\varepsilon\left(L_\eta^2+\sqrt{K^*+1}\,L_\eta^{3/2}\right) . \tag{8a}
$$
These bounds hold for sufficiently small $\varepsilon>0$. In particular $\eta=\varepsilon^\alpha$, $\alpha>0$, gives the **exact logarithmic power**
$$
\lim_{\varepsilon\downarrow0}\frac{\log K^*}{\log(1/\varepsilon)}
=2(1-\alpha)_+ .
$$
For fixed positive improvement W already gives the exact order. We do **not** claim matching logarithmic factors throughout the shrinking critical band.

**Upper proof.** Pick a fixed $\eta_1\in(\eta_0,v-b)$. On a fraction $p=\eta/\eta_1$ of positions use W4 with local improvement $\eta_1$ and full slack $\min(c_1,\varepsilon/(2p))$ for a small fixed $c_1$. On the remaining positions use a full-read code with arbitrarily small slack and for local decisions just read the requested side symbol. Combining the two independent indices costs the weighted rate and maximum depth, with fractions implemented by lengths tending to the desired ratio. The risks have the required bounds. W1 excludes $k=0$ for small slack since $v<1$. This proves the upper statement.

**Lower proof.** Fix a length, a code, and a tree achieving the improvement up to a vanishing error. Append the requested side sample if absent, and pad to $m=k+1$ fresh variance-$s$ noise draws (independent dummy draws permitted). Include the question and all public coins. At the base noise level let
$$
h=E_s[X_J\mid\text{observable transcript}]-Y_{s,J}/(1+s),\qquad g=E_s|h|^2 .
$$
The conditioning includes $W$, not $X^n$. By projection $v-g$ is the resulting risk, so $g\ge\eta-o(1)$. Also $g\le v$ and $E_s|h|^4\le C$ by conditional Jensen. Use this same measurable function of the observations at other noise levels. Fix $g>0$, $A=\log(e/g)$, $\ell=(s/8)\min(1,\sqrt{A/m})$.

Condition on $X^n,W,J$ for a likelihood computation, not for the decoder. At each fresh index the innovation is independent of the past with variance $s$. Thus under the base law their total standardized energy $V$ has $E_s e^{uV}=(1-u)^{-m}$ for real $u<1$, by integrating the exponential density. At extra variance $x\ge0$ the dummies too use variance $s+x$. The conditional likelihood of this augmented transcript given the source and initial variables is the real specialization of
$$
\Lambda(z)=(1+z/s)^{-m}\exp\{z V/(s+z)\},\qquad
F(z)=E_s\!\left[\bar h\left(X_J-\frac{Y_{s,J}}{1+s+z}\right)\Lambda(z)\right].
$$
In this definition $Y_{s,J}$ is the realized coordinate argument, not re-drawn as $z$ changes. Initial data have the same law, and the conditional choice rules cancel, just as in W2. For $0\le x\le\ell$, $F(x)$ is therefore the corresponding correlation at $t=s+x$. In particular $F(0)=g$. Conditioning on the whole record, with the dummies independent, gives
$$
|F(x)|^2\le E_{s+x}|h|^2\,[v_{s+x}-d(s+x)]. \tag{8b}
$$

We need two elementary analytic estimates. First on $|z|\le2\ell$, $E_s|\Lambda(z)|^2=(1-|z|^2/s^2)^{-m}\le\exp(C A)$ by the displayed moment generating function. Cauchy–Schwarz and the fourth moments give $|F(z)|\le C e^{C A}$. It has a convergent power series there: on the larger disk of radius $s/3$ the absolute power expansions of the rational factors and exponential are bounded by constants depending on $m,s$ times $e^{V/2}$, integrable even with the input factors by Hölder using all fixed moments of conditional Gaussian averages. More explicitly use any exponent strictly between one and two on the exponential and the conjugate exponent on $|h|(|X_J|+|Y_{s,J}|)$. Extract each coefficient by integrating against the opposite Fourier harmonic on $|z|=2\ell$, which bounds its modulus by $C e^{C A}(2\ell)^{-j}$. Hence a Taylor polynomial $P$ of degree $d=\lceil C_1 A\rceil$ has $P(0)=g$ and uniform error $\le C e^{C A}2^{-d}$ on $[0,\ell]$.

Second, for $0<x\le\ell$ put $p=\max(2,\ell/x)$, $u=x/s$. Then $pu\le1/4$ and
$$
\log\|\Lambda(x)\|_p=-m\log(1+u)-(m/p)\log(1-pu/(1+u))
\le C m p u^2\le C A x/\ell .
$$
Here use $-\log(1-y)\le y+2y^2$ for $0\le y\le1/4$ and $\log(1+u)\ge u/(1+u)$ by integration. Hölder and interpolation give
$$
E_{s+x}|h|^2\le\|\Lambda(x)\|_p
\,g^{1-2/p}(E_s|h|^4)^{1/p}
\le C g \exp(C A x/\ell).
$$
Indeed the interpolation inequality follows by splitting powers between first and second moments of $|h|^2$ using Hölder, and $1/p\le x/\ell$. This estimate includes $x=0$ by continuity.

For completeness, a degree-$D$ polynomial $Q$ satisfies
$$
|Q(0)|^2\le (D+1)^2\ell^{-1}\int_0^\ell |Q(x)|^2 dx .
$$
On the unit interval take $p_j=(d/dt)^j[t^j(t-1)^j]/j!$. Integration by parts $j$ times gives orthogonality to all lower degrees, since the first $j-1$ derivatives and the polynomial vanish at the ends for $j>0$. Its constant is $(-1)^j$ and leading coefficient $\binom{2j}{j}$. The same integration against $p_j$ gives norm squared $\binom{2j}{j}\int_0^1 t^j(1-t)^jdt=1/(2j+1)$; integrate by parts repeatedly for the factorial ratio $(j!)^2/(2j+1)!$. Expanding $Q(\ell t)$ in these polynomials and applying Cauchy–Schwarz proves the inequality since $\sum_{j=0}^D(2j+1)=(D+1)^2$.

Apply this evaluation bound to $Q(x)=(1-x/\ell)^l P(x)$ with $l=\lceil C_2 A\rceil$, $C_2$ large enough to absorb the growth in (8b) when squared. Choose $C_1$ sufficiently large that the Taylor error on this interval is $\le g/[4(d+l+1)]$; this is possible uniformly since $A\ge1,g=e^{1-A}$ and exponential decay beats the linear degree factor. The inequalities $|Q|^2\le2(1-x/\ell)^{2l}|F|^2+2|P-F|^2$ and $1-y\le e^{-y}$ now imply
$$
g^2\le C\frac{A^2}{\ell}\,g\int_0^\ell (v_{s+x}-d(s+x))\,dx+g^2/8 .
$$
By (2) the integral is at most $(s+\ell)^2 L(s)/n\le C(\varepsilon+o(1))$. Divide by $g$, take the length limit with fixed positive $\eta$, and use $g\ge\eta-o(1)$ and $\ell^{-1}\le C(1+\sqrt{m/A})$. This proves (8a). For $0<\alpha<1$ the first term of (8a) is $o(\eta)$, giving the lower order $\eta^2/(\varepsilon^2 L_\eta^3)$ and hence the asserted logarithmic exponent by squeezing. For $\alpha\ge1$ the upper bound is constant. $\square$

### J0. Same correlated pair, different encoder

For direct comparison, take W at $P=1$ but allow the encoder to see both $X^n,Y^n$. Conditional on $Y$, $E=X-Y/(1+s)$ is an independent proper Gaussian of variance $v$ by completing the square. Quantize the innovation at rate $R$ and add the surviving row's conditional mean at the reader. This needs one read. To see attainment without an external Gaussian coding theorem, take W4's sphere selection steps 1–3 on $E/\sqrt v$ with $l=\sqrt{1-e^{-R'}}$, send the unbinned index, and predict by $\sqrt v\,l U$. The mean squared innovation error tends to $v(1-l^2)=v e^{-R'}$ by the cosine and norm estimates. Send $R'\uparrow R$. The entropy comparison conditional on $Y$ still gives $D_{\mathrm{all}}\ge b$ because $I(X^n;M|Y^n,\text{tape})\le nR+o(n)$ without a Markov assumption. With no reads, $D_0\ge e^{-R}$ by the unconditional entropy comparison. Thus one read is sharp for $\tau<e^{-R}-b$ even at zero asymptotic slack. This pairs the **same** analog measurement law with W, without imposing J's symmetric two-erasure objective.

A sequence of iid copies of any nonsingular jointly proper scalar Gaussian pair with positive variances and nonzero correlation reduces to W's channel after centering and rescaling if the encoder has only the first component: normalize it to variance one, divide the second by its regression coefficient on the first, and the uncorrelated proper Gaussian residual is independent (the joint Gaussian density factors). If the magnitude correlation is $\rho$ then $s=(1-\rho^2)/\rho^2$. At $\rho=0$ the side is independent, and at $\rho=1$ it is noiseless after scaling; the strict-gap W theorem assumes neither endpoint. The chart ADC is defined **after** this choice of units.
