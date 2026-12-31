### W1. Entropy, degradation and the zero-read endpoint

Write $Y_t=X^n+\sqrt t\,Z^n$ with standard proper noise; $d(t)$ is optimal full MSE given $W,Y_t$, and $L(t)=I(W;Y_t)$. All statements allow a tape, with expectations over it. Completing the square gives $X_i|Y_{t,i}\sim\mathcal{CN}(Y_{t,i}/(1+t),v_t)$. Conditional independence $W-X^n-Y_t$ gives
$$
h(X^n|W,Y_s)\ \ge\ n\log(\pi e v)-nR+L(s)-o(n).
$$
Consequently $d(s)\ge b\exp(L(s)/n-o(1))$. More precisely, for any vector $f$ of row estimates from $W,C$ of mean risk $D$, realized by running the row trees separately, one has
$$
E\,{\mathrm{KL}}\big(P_{X^n|W,C}\ \|\ \mathcal{CN}(f,bI)\big)
\le n(D-b)/b-L(s)+o(n). \tag{1}
$$
Indeed the cross-entropy is $n\log(\pi b)+nD/b$ and the transverse noises supply no information. This also applies to estimates using a quantized record by giving the observer the analog record. Thus if both budgets are met then $L(s)/n\le h_*/b+o(1)$. Also, comparing $P_{Y_s|W}$ with its unconditional Gaussian and splitting the log density at the Gaussian with the same covariance but translated to the conditional mean yields
$$
L(s)\ge E\|E[Y_s|W]\|^2/(1+s)=n(1-D_0)/(1+s).
$$

For $t_1>t_0>0$,
$$
L(t_0)-L(t_1)=n\int_{t_0}^{t_1}\frac{v_t-d(t)}{t^2}\,dt. \tag{2}
$$
**Proof.** In $2n$ real coordinates the variance-$t$ kernel solves $\partial_t p=\tfrac14\nabla^2 p$ by differentiation, where $\nabla^2$ denotes the Laplacian. Each conditional convolution density $p_w$ satisfies the same equation. Integration by parts in its entropy gives $\frac14\int p_w|\nabla\log p_w|^2$. For a fixed tape and a positive-probability cell, the conditional input is dominated by the Gaussian prior divided by that cell probability. On compact positive time intervals the convolution and its first two spatial and first time derivatives have Gaussian upper tails times polynomials by completing the square. Positive conditional mass on some bounded ball gives $-\log p_w(y)\le C_w(1+|y|^2)$ there and globally (with enlarged $C_w$); the density is bounded above as well. These estimates justify the time differentiation and the vanishing boundary term on expanding balls. The score obtained by differentiating the convolution is $-2(y-E[X^n|w,y])/t$; it is square integrable against $p_w$ by conditional Jensen. The unconditional score is its conditional average given $y$. Subtraction of the entropy derivatives for $Y_t$ and for $Y_t|W$ therefore gives minus one quarter the expected squared score difference. Orthogonal projection gives (2). First do this for a fixed tape (a finite sum); then integrate the nonnegative difference form (2) over tapes. $\square$

In particular, for any fixed $\zeta>0$, for sufficiently small $h_*$ and large $n$ there is some $t=s+\delta$ with $0<\delta\le C_\zeta h_*$ and $d(t)\ge v_t-\zeta\ge v-\zeta$. Otherwise (2), with $t\le2s$ and $C_\zeta>8s^2/(b\zeta)$, contradicts $L(s)/n\le h_*/b+o(1)$. If the cap is zero use an arbitrarily small positive upper cap first. We shall increase noise in **only the matched direction** in each chip group: replace its covariance by $sI+\delta u_i u_i^*$. This realizes precisely the degraded experiment above with unchanged transverse channels.

### W2. Adaptive chip lemma

**Claim.** Conditional on a background with the same law in two experiments, suppose the groups are independent proper Gaussian, with common known means (possibly functions of that background) and within-group covariances $wI$ versus $wI+\delta u_i u_i^*$ respectively, $0\le\delta\le w$, $w>0$. Include the background in the transcript even if the algorithm sees only part of it. For any adaptive depth-$k$ observer,
$$
{\mathrm{KL}}(\mathcal L_{\mathrm{increased}}\|\mathcal L_{\mathrm{base}})
\ \le\ 9(\delta/w)^2\mu k . \tag{3}
$$
This is a statement about the observed transcript and background, not the entire array. The means must stay the same **conditional on that background**.

**Proof.** Remove means and divide by $\sqrt w$ in the calculation. Write $a=\delta/w$. In one group let $r=\sum_{\text{seen}} |u_p|^2$ and $S=\sum_{\text{seen}}\overline u_p z_p$. Under the increased law represent $z_p=\xi_p+\sqrt a\,u_p G$ for independent standard proper Gaussians. Completing the square for $G$ gives the predictive mean $a u_p S/(1+a r)$ and variance $1+a|u_p|^2/(1+a r)$ for a fresh $p$. Selection imposes no further constraint given the observed history and coins; this follows also by factoring the likelihood of a path. The divergence to standard proper noise is $|m|^2+x-\log(1+x)$ for mean $m$ and variance $1+x$, hence at most
$$
a^2\big(|u_p|^2 |H|^2+|u_p|^4/2\big),\qquad H=S/(1+a r).
$$
Under the increased law $H$ is a complex martingale across the **entire** adaptive history: at this read its increment is $\overline u_p$ times the innovation divided by $1+a(r+|u_p|^2)$. Its conditional squared increment is at most $2|u_p|^2$. It stays fixed while other groups are queried. Stop at the budget, padding idle steps. For completeness $E\max |H|^2\le4E|H_{\mathrm{end}}|^2$: stopping at the first crossing of $z$ gives $z\,P(\max|H|\ge z)\le E[|H_{\mathrm{end}}|1_{\{\max|H|\ge z\}}]$ by conditional Jensen and finite-time iteration. Integrating in $2\,dz$ and applying Cauchy–Schwarz proves the bound. Orthogonality of increments gives $E|H_{\mathrm{end}}|^2\le2E r_{\mathrm{end}}$. Thus the expected sum of the first terms over each group without $a^2$ is at most $8E r_{\mathrm{end}}$, since total squared chip weight per group is at most one. The second terms sum to at most $\sum_i r_{i,\mathrm{end}}/2$. Finally $\sum_i r_{i,\mathrm{end}}\le\mu k$. The log density ratio of a transcript is the sum of predictive log ratios (query choices have identical conditional rules); averaging proves (3). $\square$

### W3. Matching lower bound, including the small-tolerance logarithm

First let $g_0=v-b-\tau_0>0$ and choose $\zeta=g_0/8$. At the worse noise in W1 no decision can have risk less than $v-\zeta$. A row estimator with risk $\le b+\tau+o(1)$ at $s$ would transfer to a strictly better decision there if (3) were too small. To see this quantitatively, clip the estimator to the complex disk of radius $L$. Projection to a disk is 1-Lipschitz (the projection residual has nonpositive inner product with any direction into the disk, and adding the two such inequalities gives nonexpansion). Hence clipping increases root MSE by at most $(E(|X_J|-L)_+^2)^{1/2}$. Choose a fixed large $L$ so the MSE increase at $s$ is $<g_0/8$. Truncating the clipped decision's loss on $|X_J|>H$ costs at most $E[(|X_J|+L)^2 1_{\{|X_J|>H\}}]$, below $g_0/8$ for fixed large $H$ under either law. For a loss in $[0,(H+L)^2]$ the difference of expectations is at most $(H+L)^2$ times total variation (integrate level sets). KL is at least twice squared total variation: reduce to an event by data processing, then differentiate binary KL twice in its first argument to get $1/[p(1-p)]\ge4$, and take the supremum. Use (3) with background $X^n,W,J$, $w=s$. Thus $\mu k h_*^2\ge c>0$ is necessary, uniformly up to $\tau_0$.

For small $\tau$ that argument loses a logarithm. A sharper comparison must transfer a **rare failure**, not the average risk of a decoder. The device is an enhanced common observation.

Let $r=s/2$, take $C^r_{ip}=u_{ip}X_i+Z^r_{ip}$ with noise variance $r$, and generate $C^s=C^r+$ independent variance-$(s-r)$ noise. Write $Y^r,Y^s$ for matched projections, $a=1-r/s$, and
$$
B=\frac{b}{ab+r},\quad A=1-Ba=\frac{r}{ab+r},\qquad
g=E[X^n|W,C^r].
$$
At the base law, conditional on $X^n,C^s$, $Y^r-(r/s)Y^s=aX^n+\xi$ with variance $ra$ per independent coordinate. This follows by subtracting the regression of the $r$ noise on its sum with the extra noise; the Gaussian residual is independent. The transverse part of $C^r$ adds no conditional information about $X^n$. Feed this same conditional kernel to the reference Gaussian in (1) centered at the vector $f(W,C^s)$ of local estimates. Its posterior is a product Gaussian with variance $bA$ and mean $Af+B(Y^r-(r/s)Y^s)$. The actual enhanced posterior mean is $g$ by $X^n,W\to C^r\to C^s$ (conditional independence given $C^r$). KL splits into marginal and conditional KL by the log chain rule, and KL to a Gaussian is at least squared mean mismatch divided by its variance, by translating that Gaussian to the true mean. Therefore (1) yields
$$
E\left|g_J-A f_J-B\big(Y^r_J-(r/s)Y^s_J\big)\right|^2
\le A\tau+o(1). \tag{4}
$$
The argument does not condition on success of any queried path.

Keep the enhanced background fixed in law and increase the **added** covariance in direction $u_i$ by $\delta$ from W1. Call the resulting record $C^t$. The observable comparison variable
$$
T_t=A^{-1}\{g_J-B(Y^r_J-(r/s)Y^t_J)\}
$$
for this proof needs just the background $(C^r,W,J)$ and all $P$ chips of row $J$ in addition to the tree. For the KL calculation we may include $X^n$ as well. The algorithm need not have this extra information. Applying W2 to the extra noise costs at most
$$
9(\delta/(s-r))^2(\mu k+1), \tag{5}
$$
since the appended chips add squared weight at most one, as the proof of (3) shows. At $s$, $P(|T_s-f_J|>\ell)\le(\tau/A+o(1))/\ell^2$ for any fixed $\ell>0$.

At $t$ the same failure event, using the same formula for $T$ and decoder on the new observation, has probability at least a constant $p_0>0$ for fixed sufficiently small $\ell,\tau,h_*$. Indeed couple $C^t=C^s+\sqrt\delta\,u_i G_i$ per group. Then
$$
\|X_J-T_t\|_{L^2}\le\sqrt{b+\tau+o(1)}
+\sqrt{\tau/A+o(1)}+\frac{Br}{As}\sqrt\delta .
$$
Let $p$ be the failure probability at $t$. With $\Pi_L$ disk projection, the $L^2$ distance of $\Pi_L f_J$ to $X_J$ is at most the last display plus $\|(|X_J|-L)_+\|_2+\ell+2L\sqrt p$, by comparing first with $\Pi_L T_t$. The decision $\Pi_L f_J$ uses only the original tree. Its root risk is at least $\sqrt{v-\zeta}$. Choose $L$ large, then $\ell$ small, then $\tau,h_*$ small relative to $\sqrt{v-\zeta}-\sqrt b>0$; this forces $p\ge p_0$.

Binary KL of the failure indicator is at least $p_0\log(1/q)-\log2$ for base probability $q<1$ (binary entropy is at most $\log2$). Thus (5) is at least $p_0\log(1/\tau)-O(1)$ after the length limit. Absorbing constants for small $\tau$, and using the previous constant-gap estimate otherwise, proves
$$
k\ \ge\ c\,\mu^{-1} h_*^{-2}\log(e/\tau).
$$
All transfers are between laws of a **single** question and its adaptive transcript, not the union of $n$ row trees. For the infimum in closure take approximating sequences, or first enlarge both tolerances infinitesimally. Setting $\tau\downarrow0$ excludes equality at finite depth. For fixed $k$ no positive improvement below $v$ survives $\varepsilon\downarrow0$ by applying the constant-gap bound to every fixed gap. Reading all $P$ chips of the requested row gives $v$ even if the index is ignored. Existence of admissible archives follows next. $\square$
