## Theorem III-B. A joint physical law: pilots alter the rate needed for a protected edit

Here a frame is not a separate accuracy checkbox. It multiplies the very score that is revised. The pilot posterior therefore enters the **minimum label rate**, even though the pilots are taken after archiving. We first prove the general transformation and then solve a contact where both protected classification and revision bind.

### GX1. Editing in an unknown output frame

Keep FW1–FW3 with the following changes.

* The two primary banks are observed and accessed through independent raw cells as in EQ4. The MAP crossover is denoted by $\vartheta$ to distinguish it from the calibration correlation $\beta$. Assume a pathwise invariant binary symmetric MAP statistic only for the upper bound. A noiseless observable quotient is included by $\vartheta=0$. Given the raw banks no side tape additionally reveals the latent signs or sensor noises. Such information would have to be included in the declared experiment.
* The calibration signs are still observed at encoding, iid and independent of the banks and sensor randomness. As in FW1 the primary transcript is frozen before the calibration panel, and the protected paid vote cannot see a new frame. After both decisions, a fresh frame $g$ is uniform on $G=C_M$ or $U(1)$ and independent of everything so far. Up to $P$ pilots are available **only for the revision**, each $\sqrt{\Gamma}\,g+W$ with independent proper complex standard noise. Use integer $P\ge0$ and $\Gamma>0$.
* The revised target for the polarity request is now the complex number $yB_i Z_i g$. The scalar unit response in FW1 is replaced by a disk $|v|\le\lambda$ in the complex plane, $0\le\lambda\le1$. The unedited service is frozen exactly. A concrete linear implementation uses a protected coordinate fixed at zero and two orthogonal free real components with Euclidean output and shared radius $\rho_{\rm edit}=\lambda$. The admissible ideal reader supports a fixed measurable rule of the accessible transcript, including pilots, with that pointwise cap. The editor selects the response law for the requested polarity, not an offset indexed by any unobserved variables. For $\lambda=1$ this is ordinary estimation of a unit phasor under squared error. No extra amplitude can help. Only the output and its pilot input transform with this fresh frame. The old raw cells may independently carry their own nuisance action.

Put $s_g=P\Gamma$ and, for $P>0$, let $U$ be the pilot sum divided by $\sqrt P$. Given $g$, $U$ has law $\sqrt{s_g}g+W$. Write
$$
 Q_g=E(g\mid U),\qquad V=|Q_g|,\qquad \Delta_g=1-E V^2 .
$$
Take $Q_g=0$ at zero pilots. For the circle, $Q_g$ has the phase of $U$ and magnitude $I_1(2\sqrt{s_g}|U|)/I_0(2\sqrt{s_g}|U|)$. For finite $G$ it is the mean of the roots weighted by $\exp(2\sqrt{s_g}\operatorname{Re}(\overline U g))$. Both follow by expanding the joint Gaussian log density, which depends on $g$ only through this sum. The posterior mean transforms pathwise, including zero, since the prior is uniform.

In FW2 replace each $\psi(x)$ by
$$
 \psi_G(x)=E\,\psi(|x|V). \tag{GX1}
$$
There are no other changes to the posterior menu. **Proof.** For any rule stopped earlier, providing all $P$ pilots permits simulating it. The full posterior mean of the target is $yB_i\, E(Z_i\mid\text{panel transcript})\,Q_g$ by independence. Radially project this vector to the allowed disk; this minimizes $1-2\operatorname{Re}(\overline v\,E[\mathrm{target}\mid\mathrm{data}])+|v|^2$ and gives GX1. The rule is equivariant and its frame-conditional loss is constant, so the Haar Bayes value also solves the worst-frame problem. It can be implemented with a fixed radial map, a measurable function of the record returning its posterior coefficient and a common polarity switch. In the FW5–FW6 construction the coefficient table before pilots is finite; arbitrary raw records need not have finitely many posterior values. The pilots neither identify an old nuisance nor retroactively improve the protected vote. $\square$

For all $|x|\le1$,
$$
 \lambda x^2\Delta_g\le\psi_G(x)-\psi(x)\le x^2\Delta_g .
$$
Indeed the negative derivative of $\psi(\sqrt{u})$ in $u\in(0,1)$ is $\min(1,\lambda/\sqrt{u})\in[\lambda,1]$. In particular at $\lambda=1$ and $P>0$,
$$
 \psi_G(x)=1-(1-\Delta_g)x^2,\qquad
 T_{\rm eff}=1-\frac{1-T}{1-\Delta_g}.
 \tag{GX1a}
$$
The entire calibration rate formula is exactly FW3 with tolerance $T_{\rm eff}$ instead of $T$. With no frame information the conditional expected squared target loss is at least one; at $s_g=0$ use $\Delta_g=1$ directly. Even a perfect calibration record cannot meet $T<\psi_G(1)$. For $P>0$ the correlation $E[g\overline U]=\sqrt{s_g}$ implies $E V^2>0$.


### GX2. Frame loss in both resolution regimes

Let $\mathsf Q(z)$ be the upper tail of a real standard normal. For $G=U(1)$,
$$
 \Delta_g\asymp(1+s_g)^{-1},\qquad
 s_g\Delta_g\longrightarrow\tfrac12 \quad(s_g\to\infty).
 \tag{GX2}
$$
For $G=C_M$, $M\ge2$, put $u=\sin(\pi/M)$, $x=s_g u^2$. With **absolute** comparison constants,
$$
 \Delta_g\asymp
 \begin{cases}
 (1+s_g)^{-1},&x\le1,\\
 u^2 e^{-x}/(1+\sqrt x),&x\ge1 .
 \end{cases} \tag{GX2a}
$$
The formulas agree in order at the interface. They concern posterior squared error, not probability of a wrong phase cell.

**Proof.** The posterior mean has risk $\Delta_g$ by expanding the square, constant for all frames. Compare two possible frames at chord separation $2v$. Classifying by which is closer to the estimate incurs loss at least $v^2$ on a misclassification. The smallest equal-prior classification error is $\mathsf Q(\sqrt{2s_g}\,v)$: compare the two Gaussian densities by projection on their mean difference, whose real noise variance is $1/2$. Thus $\Delta_g\ge v^2\mathsf Q(\sqrt{2s_g}\,v)$ for every available chord. An upper bound is $\min(1,1/s_g)$ by using zero or $U/\sqrt{s_g}$.

On the circle take $v=1/\sqrt{1+s_g}$. For $C_M$ at $x\le1$, if $u\ge1/(2\sqrt{1+s_g})$ take $v=u$; otherwise take the first $\sin(j\pi/M)$ reaching $1/(2\sqrt{1+s_g})$ on the increasing half. This is possible since the largest sine there is at least $1/2$ and each increment is at most $u$, by subtraction of the sine values. In either case $s_g v^2\le1$, giving the claimed lower order.

At $x\ge1$ take the adjacent pair for the lower bound. A nearest-root decision gives an upper bound
$$
 8\sum_{j=1}^{\lfloor M/2\rfloor}
        v_j^2 \mathsf Q(\sqrt{2s_g}\,v_j),\quad v_j=\sin(j\pi/M),
$$
since choosing a wrong candidate requires it to beat the truth in their pair comparison, with at most two candidates per distance. For $z\ge0$, $\mathsf Q(z)\asymp e^{-z^2/2}/(1+z)$: integrate over the next $1/(1+z)$ for the lower bound and use the first tail moment divided by $z$ at $z\ge1$ for the upper bound. The first term has the asserted order. For $j\ge2$, $(2/\pi)ju\le v_j\le ju$ by the chord bound for sine and the increment inequality. Relative to the first term, the remaining sum is at most an absolute constant times $\sum_{j\ge2} j^2 \exp[-(4j^2/\pi^2-1)]$, which converges.

Finally on the circle let $\hat g=U/|U|$ except at zero. At true frame one, $\sqrt{s_g}(\hat g-1)\to i\operatorname{Im}W$ pointwise, bounded in modulus by $2|W|$ by nearest-point projection onto the circle. Integrating the square (or truncating the Gaussian tail first) gives limiting scaled risk $1/2$. The excess over posterior mean risk is $E(1-V)^2$ by orthogonality. Since $1-V=E(|g-\hat g|^2|U)/2$, its squared mean in this expression is at most $E|g-\hat g|^4/4=O(s_g^{-2})$. This proves the exact constant. $\square$


### GX3. The sensor and the correction compete for a single archive

In entropy expressions below $M$ is the label and $W=(M,R)$ the free record as in FW1; the subscript in $C_M$ denotes a group order and the noise in GX1 is a fresh Gaussian, not that record. Use $p,q,k_0,\gamma$ in the range of FW4, and let $\mathsf R_G$ be FW3 with the edit function GX1. For **every** feasible joint code, with $c_s=c(1-2\vartheta)$ as in EQ3,
$$
 r\ \ge\ \mathsf R_G+
 \max\left\{\frac{r_{\rm pair}(p,q)}{c_s},\
     r_{\rm pair}(p,q)+c_\gamma\frac{\ln(e k_0)}{k_0}\right\}.
 \tag{GX3}
$$
Zero $c_s$ gives impossibility since $r_{\rm pair}>0$. If $\vartheta$ is sufficiently small, a matching upper bound for the invariant symmetric MAP case at large $n,k_0$ (denote the infimum rate by $r^*$) is
$$
 r^*\le \mathsf R_G+
 r_{\rm pair}\left(\frac{p-\vartheta}{1-2\vartheta},
                   \frac{q-\vartheta}{1-2\vartheta}\right)
 +O(\ln(e k_0)/k_0).
 \tag{GX3a}
$$
For this upper bound take fixed feasible menu parameters, with $D>0$ and $T>\psi_G(1)$; the uniform moving regime of GX4 is stated separately. In particular the excess over $r_{\rm pair}(p,q)+\mathsf R_G$ is of order $\vartheta+\ln(e k_0)/k_0$. A fixed-action impossibility or a failure to observe the calibration signs at encoding is not covered by this construction.

**Proof.** Write $O=(O_1,O_2)$ for the raw banks and $S=(S_1,S_2)$ for their latent signs. Given $O,W$, a pre-panel record can be simulated without the calibration signs, so FW4b applied with $O$ in place of the primary data proves $H(M|O,R)\ge n\mathsf R_G$. Hence
$$
 I(O;M|R)\le n(r-\mathsf R_G).
$$
Conditional on $O$, the encoder is still a channel independent of $S$, since the calibration signs and coins are independent of the primary experiment. Use the two triangular applications of EQ3 from EQ4, now retaining the actual mutual-information cost. This gives
$$
 n[2\ln2-h(D_0)-h(D_n)]\le c_s I(O;M|R).
$$
Here $D_0,D_n$ are evaluated on the latent targets using zero or all raw survivor cells. This proves the first term. Replacing the conditional cost $I(O;M|R)$ by the nominal label cap at this step would erase the correction charge.

For the second term pre-sample a table $T'$ of all cells for the two possible signs independently of $S,Z^n,R$, as in EQ4. Simulate the same code and readers. Conditional on $S,T',W$ the actual pre-panel record can still be simulated; importantly the **reader need not see** the table. Thus $H(M|S,T',R)\ge n\mathsf R_G$ by the same information argument evaluated at the original posterior. For a lower bound only, give the table to the primary comparator; the optimal endpoint errors can only improve and the deployed raw tree is simulable from the same number of clean probes. Now use GE1 with this enlarged independent tape and the two normalized bank references, or repeat the entropy argument of FW4 using the last conditional charge. AR1K gives the second term, with no need to assume that a decision certificate valid before revealing the table is valid afterwards.

Conversely use FW5 on the independent hard signs at the two transformed endpoints; $\vartheta$ is small enough that they are still in its interior neighborhood. The independent-flip identity gives the required latent errors including that of the local decoder. Append FW6's control of the true calibration posteriors. The map $\psi_G$ has the same Lipschitz bound and $\psi_G(1)$ is the exact-record edit loss. The reserved exact positions therefore cover the rounding errors as before. GX1 realizes each edit, leaving the service and all reference outputs untouched. Finally $c_s=1-2\vartheta$ near zero and the endpoint derivatives stay bounded, giving the asserted order. $\square$


### GX4. A solved contact with a gauge-dependent minimum cushion

Take $\beta=3/5$, $t=2/5$, $D=1/5$ as in FW8, but now take $\lambda=1$, $T=1/2$. The two priors, prices, and panel remain fixed while $P,\Gamma,G$ may vary. Write
$$
 U_*=\frac{1}{2(1-\Delta_g)} .
$$
If $\Delta_g>1/2$ the edit is impossible even with a perfect archive (interpret $U_*=\infty$ at $\Delta_g=1$). For $0\le\Delta_g\le1/50$, the following formulas are exact:
$$
 \boxed{
 \mathsf R_G=
 \begin{cases}
 \dfrac{\Phi(m)}{5(m-t)},& \ell,H\ge d,\\[2mm]
 \Phi(\sqrt{U_*}),& \ell<d\ \text{or}\ H<d,
 \end{cases}\qquad
 \beta^2+\frac{m^2-\beta^2}{5(m-t)}=U_*,\quad
 \frac45\le m\le \frac{17}{20}.} \tag{GX4}
$$
At the endpoint $\Delta_g=0$ interpret the edit as having a known frame. The finite-order comparison in GX3 is uniform in this interval, including over $M\ge2$ and the panel length $d\ge2$.

**Proof.** The required expected squared terminal calibration mean is at least $U_*$ by GX1a. In the stop mode the squared mean equals the squared pre-panel bias $z^2$. On a read, using the two posterior means of FW2 gives
$$
 g_1(z)=\beta^2+\frac{(1-\beta^2)^2z^2}{1-\beta^2z^2}.
$$
If only stopping is available, $\Phi(\sqrt v)$ is increasing and convex in $v$, since $\operatorname{atanh}x/x$ is increasing. Jensen proves the lower bound and $\sqrt{U_*}>3/5>t$ is sufficient for the protected vote and sound stopping. With the full menu, mix read at zero with stop at $m$ of weight $1/[5(m-t)]$. This binds the reliability $1-2D=3/5$ and squared mean $U_*$ exactly. The left side of the root equation increases strictly on the displayed interval because its derivative is
$$
 \frac{(m-t)^2+\beta^2-t^2}{5(m-t)^2}.
$$
It starts at $1/2$, and its end exceeds $25/49$, proving the root assertion.

For a matching dual let
$$
 \chi=\frac{(m-t)\Phi'(m)-\Phi(m)}{(m-t)^2+\beta^2-t^2},
 \qquad \alpha=\Phi'(m)-2m\chi .
$$
Here $\alpha$ prices reliability rather than error; $\chi$ prices squared mean. Both are positive and $\chi<2/5$. Indeed the numerator is increasing and positive at $4/5$ by FW8. At $17/20$ it is less than $0.14$ (the log series after FW8), whereas the denominator is at least $9/25$ and $\Phi'(4/5)=\ln3>1$. Minimize $\Phi(z)-\alpha\,(\text{reliability})-\chi\,(\text{squared mean})$. On the stop interval its second derivative is at least $1-2\chi>0$ and its first derivative vanishes at $m$. On the read interval it is minimized at zero since $\Phi(z)\ge z^2/2$ and
$$
 \chi(1-\beta^2)^2/(1-\beta^2 t^2)<1/2 .
$$
The two minima agree by the formula for $\chi$. Integrating gives the converse for every competing posterior distribution. In FW6 the nontrivial stop and read biases here lie in compact subsets away from one and from the wrong decision regions. The exact-record slack in both constraints is bounded below. One common choice of the balancing and rounding constants therefore works throughout the interval. $\square$

**GX4b (the complete frame-loss diagram).** The solution extends to every feasible $\Delta_g\in[0,1/2]$, not just the small-loss regime. Put $F(v)=\Phi(\sqrt v)$,
$$
 A(m)=\beta^2+\frac{m^2-\beta^2}{5(m-t)},\qquad
 (m_c^2-\beta^2)\Phi'(m_c)=2m_c\Phi(m_c),\qquad U_c=A(m_c).
$$
Here $m_c$ is the unique root in $(\beta,1)$ and $.96<m_c<.97$. For a short or unavailable panel the answer remains $F(U_*)$. For $\ell,H\ge d$ it is
$$
 \mathsf R_G=
 \begin{cases}
 \Phi(m)/(5(m-t)),\quad m=A^{-1}(U_*),& 1/2\le U_*\le U_c,\\
 F'(m_c^2)(U_*-\beta^2),& U_c\le U_*\le m_c^2,\\
 F(U_*),& m_c^2\le U_*\le1 .
 \end{cases} \tag{GX4b}
$$
Thus the rate has two transitions: first the reliability constraint ceases to bind, then using even a sound paid panel ceases to save archive rate. The transition values of $\Delta_g$ are respectively in $[.1118362691,.1118362692]$ and $[.4656527802,.4656527803]$, by bisecting the root and substituting into $1-1/(2U)$ at $U_c,m_c^2$.

**Proof.** The strictly increasing function $(v-\beta^2)F'(v)-F(v)$ on $v>\beta^2$ starts negative and diverges at one by the strict convexity of $F$ and the derivative of $\Phi$. Its signs at $.96^2,.97^2$ follow by the log bounds of FW8. On $4/5\le m\le m_c$, the numerator of $\chi$ in GX4 stays positive and
$$
 \alpha=\frac{(\beta^2-m^2)\Phi'(m)+2m\Phi(m)}{(m-t)^2+\beta^2-t^2}\ge0,\qquad
 \chi\le F'(m^2)\le F'(.97^2)<1.1 .
$$
Consequently with $\kappa=(1-\beta^2)^2/(1-\beta^2 t^2)$ we have $\chi\kappa<1/2$; the read minimum still occurs at zero. On stops the derivative $\operatorname{atanh}z-\alpha-2\chi z$ is strictly convex on $[0,1)$, nonpositive at zero and zero at $m$. It is negative between the two and positive beyond $m$ by strict convexity and the secant slopes. Thus the same support proof works up to $U_c$; the mixing weights are valid and $U_c<m_c^2$ since $5(m_c-t)>1$.

At $m_c$ we have $\alpha=0$ and $\chi=F'(m_c^2)$. Use the same line with stop weight $(U_*-\beta^2)/(m_c^2-\beta^2)$ at $m_c$, the rest reading at zero. Reliability increases from $3/5$, and the line proves optimality throughout the second interval. In the third interval stop at $\sqrt{U_*}$. The tangent of $F$ at $U_*<1$ supports all stops and prices the squared-mean constraint with a positive multiplier. All reads have second moment at most $\beta^2+\kappa t^2<m_c^2$, where this tangent lies below the tangent at $m_c^2$ (compare values there and slopes). Thus every read also lies above the newer line. At $U_*=1$ only exact records work. For the short or unavailable panel use the stopping-only argument of GX4. This proves the entire diagram. For fixed feasible points FW6 supplies achievability; the following one-sided refinement gives uniformity even near the endpoint. $\square$

**Uniform finite rates.** Every optimal law just used is either all stop, or a mixture of read at zero with a stop at $m\ge1/\sqrt2>\beta$ of weight $w\ge1/[5(1-t)]$. Allocate $l=\lceil nw\rceil$ stops and leave the read coordinates wholly unencoded (exact posterior zero before the panel). Put $j=\lfloor l(1-m)/2\rfloor-1$. For $j<20$ send the stops exactly: the extra rate per stop is at most $h(21/l)=O(\ln l/l)$ for large $l$. Otherwise $20\le j\le l/2$ so $\binom lj\ge\binom l{20}$. In FW6 even the expected number of coordinate mismatches is at least a constant times $l^{11}$ uniformly. Thus the concentration exponent with relative tolerance $l^{-2}$ dominates the log of the number of tests, and the same balancing lemma applies. Actual stop biases are at least $m$, by $1/l>10/l^2$, and rounding changes entropy by at most $h(2/l)$. Both reliability and squared mean can only improve with the stop bias and stop weight since $m>\beta>t$. This proves the rate overhead $O(\ln(e n)/n)$ uniformly throughout GX4b, for both menus.

Return to the small-loss range $0\le\Delta_g\le1/50$. Let $\chi_0$ denote this multiplier at $4/5$. Differentiating the optimal rate with respect to $U_*$ gives $\chi$ by dividing its $m$-derivative by the derivative of the root equation. Smoothness and a derivative bounded away from zero there give
$$
 \mathsf R_G=\tfrac12\Phi(4/5)+\tfrac12\chi_0\,\Delta_g+O(\Delta_g^2)
 \quad(\ell,H\ge d).
$$
Thus for a Haar-pair Gaussian primary sensor, for sufficiently large linear SNR $\gamma_s$, sufficiently large $n,k_0$, the noncritical parameters of FW4 and the indicated range of frame loss,
$$
 \boxed{\quad r^*-r_{\rm pair}(p,q)-\tfrac12\Phi(4/5)
   \ \asymp_\gamma\
   e^{-\gamma_s}+\frac{\ln(e k_0)}{k_0}+\Delta_g
   \quad(\ell,H\ge d).\quad} \tag{GX4a}
$$
Here $\gamma$ is the **fixed gap** below $e_*$, not an SNR. This is a joint bound for raw storage, arbitrary overlapping primary reads, a correlated paid panel, an immutable reference branch and a frame-covariant new score. No separate perfect gauge decision is assumed. The no-read and short-test branch costs at least $\Phi(1/\sqrt2)>\Phi(4/5)/2$ (use $\Phi(x)\ge x^2/2$ and FW8). Thus to approach the known-frame intercept both sufficient panel capacity and sufficient lookahead are necessary under the specified test, even though its conditional total correlation stays fixed. The known-frame increment above the **clean protected** rate is the strictly positive number in FW8.

For instance, write $s>0$ for a small rate allowance above the left-hand intercept in GX4a. A circle requires $P\Gamma=\Omega(1/s)$ and $P\Gamma\gtrsim 1/s$ with a large enough constant suffices for its share. For fixed finite $M$, the analogous boundary for $P\Gamma\sin^2(\pi/M)$ is $\ln(1/s)-\tfrac12\ln\ln(1/s)+O_M(1)$ by GX2a, obtained by substituting into $x+\ln(1+\sqrt{x})$. This is a continuous energy threshold. Rounding up to an integer number of pilots adds less than $\Gamma\sin^2(\pi/M)$ in that energy coordinate, not uniformly bounded for arbitrary $\Gamma$. With a common hard cap the displayed construction uses $k+d+P$ reads. Within the fixed allocations each of these costs must fit; concatenation suffices with the corresponding constants. EQ6 gives a different interleaved protocol for an explicit frame-success objective. Neither assertion makes this pilot tax universal for invariant tasks.


**A computable circle example.** At $s_g=32$ the full-menu formula gives, in nats for the last coordinate,
$$
 \Delta_g\in[0.015743986,0.015760441],\quad
 m\in[0.818213826,0.818233638],\quad
 \mathsf R_G\in[0.185813051,0.185815158].
$$
Here is a way to certify these ranges without sampling phases or trusting floating-point Bessel functions. Put $s=s_g$, $X=|U|^2$ and $b_j(v)=\sum_{k\ge0}v^k/[k!(k+j)!]$. The density of $X$ is $e^{-s-x} b_0(sx)$: in polar coordinates the angular average of $e^{\sqrt{sx}e^{i\theta}}e^{\sqrt{sx}e^{-i\theta}}$ pairs exactly the equal powers. Pairing powers one apart gives $I_1/I_0=\sqrt{sx}\,b_1(sx)/b_0(sx)$. Thus $X$ has a mixture of gamma densities $e^{-x}x^k/k!$ with weights $e^{-s}s^k/k!$. Integration by parts gives survival at $x$ equal to
$$
 \sum_{k\ge0}\Pr\{\mathrm{Pois}(s)=k\}\Pr\{\mathrm{Pois}(x)\le k\}.
$$
The conditional loss $1-sx(b_1/b_0)^2$ decreases from one: differentiating the tilted cosine mean in its tilt gives a nonnegative variance. Use endpoint losses on each interval of length $1/16$ up to 128, and zero and the final endpoint loss beyond 128. In `repro/check_physical.py` the omitted mixture mass beyond 180 is bounded by one minus the sum of the lower weights; the two series for $b_j$ stop at 180 with tail at most the last term since subsequent ratios are below $1/2$. All exponential factors are powers of $e^{-1/16}$ bracketed by the alternating Taylor polynomials of degrees 89 and 88. Those sums and products are rounded outward on the $10^{-120}$ grid. Finally bisect the monotone rational root equation at both error endpoints and evaluate the increasing rate by the log enclosure in FW8. This calculation illustrates the contact, not its optimality proof.
