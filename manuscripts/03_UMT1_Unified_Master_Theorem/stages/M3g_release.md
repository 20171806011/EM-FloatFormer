## Theorem III-G. The sharp early-release rule for the phase reference

FI3 used a simple screen to give most paths time for bank reads. Here the frame problem can be solved directly with a prescribed early-release probability. Unlike the CFO profile in CL3 this is an experiment with independent Gaussian measurements of **one** frame. It identifies a different, local lattice in the transition from discrete to continuous frames. This chapter is not needed by FI1 or QC3.

### PL1. Exact two-time reduction

Use the GX1 pilot experiment and squared frame loss alone. Let $P,L$ be integers with $0\le P\le L$ and let $p\in(0,1/2)$ be fixed. Optimize over all adapted stopping times $N\le L$ with $\Pr(N\le P)\ge1-p$ and all reports, with independent random coins allowed. Other experiments whose entire potential data are jointly independent of the frame together with **all** the pilot noises are harmless additional coins, including when adaptively interleaved. Write $\mathcal F_j$ for pilot data to time $j$, $R_j=1-|E(g\mid\mathcal F_j)|^2$, $\Delta(j)=E R_j$. For an integrable random variable $D$ define the lower partial expectation
$$
 \mathfrak T_q(D)=\inf_{0\le b\le1,\ E b=q} E[bD],\qquad 0\le q\le1.
$$
This is the integral of the lower $q$ quantiles, not their conditional mean. One can always take $b=1$ below a threshold and $0$ above, splitting its atom to get mass $q$: subtract the threshold in the integrand to prove optimality. It follows also that $|\mathfrak T_q(X)-\mathfrak T_q(Y)|\le E|X-Y|$ on any coupling, since optimizing over that common space gives the same answer.

Here $p$ is a fixed probability, and $O_p$ below allows constants depending on $p$, not a stochastic order. The optimal squared loss is exactly
$$
 \mathcal R(P,L,p)=
 \Delta(L)+\mathfrak T_{1-p}\big(R_P-E[R_L\mid\mathcal F_P]\big).\tag{PL1}
$$
If $P=L$, every policy is early with probability one, reading to $L$ is optimal and the partial expectation vanishes identically. For $P<L$ one may defer each early stop to $P$ and each late stop to $L$, using the posterior report. The event of early release is measurable by $P$, allowing coins. The conditional improvement is nonnegative by the squared projection identity, so equality in the probability constraint is harmless. Conversely the threshold rule implements this optimum. The rule is invariant and the posterior report equivariant; by invariance the same answer holds if the risk and probability requirements are worst-frame rather than Haar-averaged.

### PL2. Discrete, well-resolved case: threshold and constants

For $C_M$ write $u=\sin(\pi/M)$, $c=\cos(\pi/M)$, $s_j=j\Gamma$, $x_j=s_j u^2$, and $r_M=1$ for $M=2$, $r_M=2$ for $M\ge3$. For independent real variables $X,Y$ of density $\varphi(y)=e^{-y^2}/\sqrt\pi$, let $z_{M,p}$ be the $p$-quantile of
$$
 Z=uX-c|Y|.
$$
Its density is $f_M(z)=2\varphi(z)\int_{cz/u}^\infty\varphi(v)\,dv$. This follows by rotating $(X,Y)$ on $Y\ge0$ and using reflection. In particular $\varphi(z)\le f_M(z)\le2\varphi(z)$ on $z\le0$. The quantile lies in a compact subinterval of $(-\infty,0)$ depending only on $p$; for the upper endpoint compare $Z$ with $uX-cY$ under the same coupling. On that compact interval, slightly enlarged inside $(-\infty,0)$, the densities are uniformly bounded below and uniformly Lipschitz, since $(c/u)\exp[-(cz/u)^2]$ is bounded.

As $x_P\to\infty$ one has, **uniformly in $M\ge2$, $L\ge P$ and $\Gamma>0$**,
$$
 \Delta(L)\sim \frac{r_M\sqrt\pi}{2}\,u^2 \frac{e^{-x_L}}{\sqrt{x_L}},
 \qquad
 \mathcal R(P,L,p)\sim
 \Delta(L)+ u^2 f_M(z_{M,p})
 \frac{\exp(-4x_P-4\sqrt{x_P}z_{M,p})}{\sqrt{x_P}} .
$$
Here a ratio equivalent applies to the whole sum; it does not assert equivalence of its difference from $\Delta(L)$ if the second term is negligible. In particular $\mathcal R=O_p(\Delta(L))$ holds **if and only if**
$$
 4x_P+4\sqrt{x_P}z_{M,p}\ge x_L-O_p(1).\tag{PL2}
$$
This places the critical fractional pilot expenditure at $1/4-z_{M,p}/(2\sqrt{x_L})+O_p(1/x_L)$ in the continuous energy coordinate. If $a=4x_P+4\sqrt{x_P}z_{M,p}-x_L$ stays bounded, the ratio is
$$
 \frac{\mathcal R}{\Delta(L)}
 =1+\frac{4 f_M(z_{M,p})}{r_M\sqrt\pi}e^{-a}+o(1).
$$
All integer choices are tested by the original energy inequality, not by rounding a fractional expansion with an unpriced error. The necessity concerns the pilot-only service with a prescribed early-release probability; it does not assert that a particular fraction of the path budget is necessary in every architecture.

**Proof of the full-pilot equivalent.** Use a single normalized pilot at energy $s$ and $x=su^2$. For center $a_i=\sqrt s\,g_i$, write $p_i$ for the translated Gaussian density. Posterior variance gives the pair formula
$$
 \Delta=\frac1M\sum_{i<j}|g_i-g_j|^2
      \int\frac{p_i p_j}{\sum_k p_k}.
$$
For an adjacent pair at half-distance $\sqrt x$, the same integral with denominator $p_i+p_j$ is
$$
 \frac{e^{-x}}{2\sqrt\pi}\int_{\mathbb R} e^{-t^2}\operatorname{sech}(2\sqrt x\,t)\,dt
 \ \sim\ \frac{\sqrt\pi}{4\sqrt x}\,e^{-x}
$$
by centering on the midpoint, integrating the orthogonal coordinate, and using $\int_{\mathbb R}\operatorname{sech}(v)\,dv=\pi$ (substitute $e^v$). The full denominator changes this by a relative $o(1)$ uniformly. In fact inside the ball of radius $\sqrt x/10$ about the midpoint $a$, any third center at circular index distance $j$ from the first center satisfies
$$
 |a_k-a|^2=
 \tfrac12(|a_k-a_i|^2+|a_k-a_{i+1}|^2)-x
 \ge x\left(1+2(v_j/u)^2\right),\qquad v_j=\sin(j\pi/M).
$$
For $r=v_j/u\ge1$ the competing exponent exceeds the first-pair exponent by at least
$x[(\sqrt{1+2r^2}-1/10)^2-(11/10)^2]\ge x r^2$.
Since $2j/\pi\le r\le j$ and there are at most two such roots per index distance, their total relative likelihood is $o(1)$. Outside the ball the numerator divided by $p_i+p_j$ is bounded by $\sqrt{p_i p_j}/2$, so its discarded mass is at most $e^{-x-x/100}/2$. Finally all nonadjacent pairs cost only $O(u^2\sum_{j\ge2}j^2e^{-4xj^2/\pi^2})$ using the same square-root bound. This is negligible relative to the nearest terms. There are $Mr_M/2$ unordered adjacent pairs, giving the claimed constant.


**Proof of the screened prefix equivalent.** Put $x=x_P$ and work in coordinates relative to the true root, so the observation noise is $X+iY$. On $|X+iY|\le\sqrt x/10$, the nearest competitor has relative likelihood
$$
 T=\exp(-4x-4\sqrt x\, Z).
$$
For $M\ge3$ the other adjacent competitor has likelihood $T e^{-8\sqrt x c|Y|}$, and for $M=2$ there is no second one. All competitors with $j\ge2$ have likelihood at most $\exp[-x(4r^2-.4 r)]$, $r=v_j/u\ge2j/\pi$. Even after multiplication by $r^2$ their sum is $O(Te^{-c_0 x})$ for an absolute $c_0>0$, since $T\ge e^{-4.4x}$ and $4(4/\pi)^2-.4(4/\pi)>5$. The posterior variance is its second moment about the true root minus its squared posterior displacement. The latter is at most the total posterior mass off that root times the second moment, by Cauchy–Schwarz. This yields
$$
 R_P=4u^2T\left(1+\mathbf 1_{\{M\ge3\}} e^{-8\sqrt x c|Y|}
                          +O(e^{-c_0' x})\right)
$$
uniformly on this good event for some $c_0'>0$. The exceptional probability is $e^{-x/100}$.

To justify quantile selection rather than thresholding on the unobservable $Z$, define the **observable**
$$
 D_x=\frac{-\ln(R_P/(4u^2))-4x}{4\sqrt x}.
$$
On the good event $|D_x-Z|\le C/\sqrt x$. Moreover, uniformly over the compact negative interval around $z_{M,p}$,
$$
 \sup_a|\Pr(D_x\le a)-\Pr(Z\le a)|=o(x^{-1/2}).
$$
For $M=2$ the approximation error on the good event is exponentially small. For $M\ge3$, when $|Y|>x^{-1/4}$ the error is exponentially small in $x^{1/4}$ since $c\ge1/2$. The remaining possible differences require both $|Y|\le x^{-1/4}$ and $|Z-a|\le C/\sqrt x$. Their joint density is bounded there uniformly: it is at most $(\pi u)^{-1} e^{-(Z+c|Y|)^2/u^2}$, and the numerator in the exponent stays separated from zero. The probability is therefore $O(x^{-3/4})$. This proves the assertion without replacing an observable threshold by an oracle one.

Select the largest $1-p$ mass of $D_x$ (with ties split), which is the lowest $1-p$ of $R_P$. The cutoff is $z_{M,p}+o(x^{-1/2})$. On the interval from the cutoff to a fixed slightly larger negative point, replacing the distribution function of $D_x$ by that of $Z$ in the integral of $e^{-4\sqrt x(D_x-z_{M,p})}$ costs $o(x^{-1/2})$: integrate by parts, using the bounded variation of the integrand there. Cutoff atoms have mass $o(x^{-1/2})$ by the same distribution-function estimate. Shifting the cutoff back to $z_{M,p}$ costs that same order. The remaining upper tail costs exponentially little in $\sqrt x$. Integrating the uniformly Lipschitz density from $z_{M,p}$ upwards now gives $f_M(z_{M,p})/(4\sqrt x)+o(x^{-1/2})$. Thus
$$
 B_P:=\mathfrak T_{1-p}(R_P)
 \sim u^2 f_M(z_{M,p})
            e^{-4x-4\sqrt x z_{M,p}}/\sqrt x.
$$
Exceptional observations could not have been dropped by multiplying their probability by a trivial unit loss; the cutoff argument is essential when $u$ itself vanishes rapidly.

**Why the two costs add asymptotically.** A policy using the prefix test just constructed has loss at most $\Delta(L)+B_P$. If $x_P\ge x_L/3$, $B_P=o(\Delta(L))$ by the two equivalents, so the lower bound $\Delta(L)$ suffices. Otherwise $t=x_L-x_P\ge2x_L/3$. Conditional on the prefix, let $\pi_i$ be the frame probabilities and $b=1-\max_i\pi_i$. Then $R_P\ge2u^2 b$ by the pair formula. Applying the pair formula to the future experiment with prior $\pi$ and using the arithmetic-geometric mean bound in each denominator gives
$$
 E[R_L\mid\mathcal F_P]\le
 \tfrac12\sum_{i<j}|g_i-g_j|^2\sqrt{\pi_i\pi_j}
                      e^{-t\,|g_i-g_j|^2/(4u^2)}
 \le C u e^{-t}\sqrt{R_P}.
$$
For the last inequality, at each displacement $j\ne0$ modulo $M$ one has $\sum_i\sqrt{\pi_i\pi_{i+j}}\le2\sqrt b+b$: remove the two pairs involving a largest atom and apply Cauchy–Schwarz to the rest. The remaining geometric sum is $O(u^2 e^{-t})$ as in the full-energy comparison.

For an optimizing early event $D$ one has $B_P\le E[R_P1_D]\le\Delta(L)+B_P$. Hence, by Cauchy–Schwarz, the subtracted late risk on that event is at most $C u e^{-t}\sqrt{\Delta(L)+B_P}=o(\Delta(L)+B_P)$ by the full-pilot lower equivalent and $t\ge2x_L/3$. This proves the equivalent of the sum. Finally divide $B_P$ by $\Delta(L)$. A bounded ratio forces $4x_P+4\sqrt{x_P}z_{M,p}\ge x_L-O_p(1)$; conversely this inequality forces $x_P$ comparable with $x_L$ and suffices. Expanding the positive quadratic root proves the transition and ratio formulas.


### PL3. Circle and unresolved angular cells: the lattice crossover

Here is the complementary high-energy law. Suppose $s_P=P\Gamma\to\infty$, $x_P\to a\in[0,\infty)$ and $P/L\to\rho\in[0,1]$. For the circle use $x_j=0$. For $a>0$ let
$$
 w_j^{(a)}(y)=
 \frac{\exp[-(y-2\sqrt a\,j)^2]}{\sum_{k\in\mathbb Z}\exp[-(y-2\sqrt a\,k)^2]},
 \qquad
 D_a(y)=\operatorname{Var}_{w^{(a)}(y)}(2\sqrt a\,j),\qquad
 d_a=E D_a(Y).
$$
Take $D_0(y)=d_0=1/2$. Here $Y,Y'$ independently have density $\varphi$. Define $B_{a,0}=0$, $B_{0,\rho}=\rho/2$, and for $a,\rho>0$ put
$$
 B_{a,\rho}(y)=
 \rho\sum_{j\in\mathbb Z} w_j^{(a)}(y)
 E_{Y'}D_{a/\rho}
 \left(\sqrt{\rho}(y-2\sqrt a\,j)+\sqrt{1-\rho}\,Y'\right).
$$
Then
$$
 s_P\Delta(P)\to d_a,\qquad
 s_P\mathcal R(P,L,p)\longrightarrow
 E B_{a,\rho}(Y)+\mathfrak T_{1-p}(D_a(Y)-B_{a,\rho}(Y)).\tag{PL3}
$$
For a circle or $a=0$ the second limit reduces to $(1-p+p\rho)/2$. Thus a nonvanishing fraction of early releases on a circle cannot preserve the full leading constant when $P/L$ stays below one. The conditional mixture over $j$ in $B_{a,\rho}$ is important: the realized noise in a frame oriented to the unknown truth is not an observable pilot statistic.

**Proof.** Consider first any single energy $s\to\infty$ with $x=s\sin^2(\pi/M)\to a<\infty$. Conditional on the true frame, rotate it to one and use $U=\sqrt s+X+iY$. Then $s R$ is exactly the posterior variance in the complex plane of $d_j=\sqrt s(e^{2\pi i j/M}-1)$ under weights proportional to $\exp(-|X+iY-d_j|^2)$, with indices centered on zero. For fixed $j$, $d_j\to 2i\sqrt a\,j$, and for $a>0$ the uniform lower bound $|d_j|\ge(4/\pi)\sqrt x |j|$ and the upper bound $|d_j|\le2\sqrt x |j|$ dominate the weight sums through second moments on compact sets of $(X,Y)$. Thus $sR\to D_a(Y)$ locally uniformly. If $a=0$, multiply all sums by mesh $2\pi\sqrt s/M$. With $t=2\pi\sqrt s\,j/M$, $d_j\to it$ locally uniformly in $t$, and $2|t|/\pi\le |d_j|\le |t|$. Gaussian domination of tails makes these Riemann sums converge to the variance of the continuous normal kernel proportional to $\exp[-(y-t)^2]$, namely $1/2$. For the circle use the same integral with $t=\sqrt s\,\theta$ directly. All the convergences hold in mean as well, since by comparison to the estimator $U/\sqrt s$ and conditional Jensen,
$$
 E[(sR)^2]\le E|X+iY|^4=2.
$$
In particular the formulas apply to both the prefix and the final experiment. The functions $D_a$ for $a>0$ are continuous, bounded and periodic, by the same local convergence of the defining sums and by translating the index.

For $\rho=0$ the $s_P$-scaled future risk tends to zero in mean since $s_L\Delta(L)\le1$. For $a=0,\rho>0$ the scaled future risk tends to $\rho/2$ in mean, hence so does its conditional expectation. For $a,\rho>0$, condition on the prefix and average over possible true orientations indexed by $j$ relative to the actual orientation in the foregoing coupling. For candidate $j$ the normalized prefix noise in its own coordinates is
$$
 e^{-2\pi i j/M}(X+iY-d_j).
$$
The future normalized noise at time $L$ is this vector times $\sqrt{P/L}$ plus a fresh Gaussian times $\sqrt{1-P/L}$. Replace $s_L R_L$ by $D_{a/\rho}$ of the final imaginary noise, first in the actual-truth coupling. This replacement has vanishing mean error, hence also after conditioning on the prefix. Its conditional expectation is the mixture over candidates just described. The prefix posterior weights converge to $w_j^{(a)}(Y)$ with summable tails for each fixed prefix noise, and $D_{a/\rho}$ is bounded and continuous. Thus $s_P E[R_L\mid\mathcal F_P]$ converges to $B_{a,\rho}(Y)$ in mean in this coupling. The Lipschitz property of $\mathfrak T_q$ and the exact two-time reduction prove the result. No assertion here uses Gaussian tails in an arbitrary non-Gaussian sensor.


### PL4. Two finite pilot certificates

Both enclosures use the integer and rational arithmetic in `repro/check_review_interleaving.py`.

**A nonasymptotic early-screen interval.** Take $M=2,\Gamma=1,P=36,L=120$. At the prefix release on $|\operatorname{Re} U_P|\ge5$ and let $p$ be the resulting late probability. Then
$$
 .0786496035251<p<.0786496035252,\qquad
 1.4645395<\mathcal R(P,L,p)/\Delta(L)<1.46894695 .
$$
These bounds refer to the **optimal constrained risk**, not a numerical simulation. For $C_2$ the posterior magnitude is $|\tanh(2\sqrt P\,\operatorname{Re}U_P)|$, so this event indeed minimizes the early *component* and $p=\Pr(-11<X<-1)$. The full risk is between
$$
 e^{-L}\frac{\pi-2/L}{2\sqrt{\pi L}}
 \quad\text{and}\quad
 e^{-L}\frac{\pi}{2\sqrt{\pi L}}
$$
by the exact two-root integral, $e^{-v^2/(4L)}\ge1-v^2/(4L)$ and $\int v^2\operatorname{sech}(v)\,dv\le8$ over the real line. At the prefix,
$$
 B_P=\frac{2e^{-P}}{\sqrt\pi}\int_5^\infty e^{-v^2}\operatorname{sech}(2\sqrt P\,v)\,dv
 \in [1-e^{-120},1]\cdot\frac4{\sqrt\pi}\int_{11}^\infty e^{-v^2}\,dv .
$$
The interval follows by factoring the larger exponential out of the hyperbolic cosine. Bound $\int_b^\infty e^{-v^2}dv$ between $e^{-b^2}/(2b+1/b)$ and $e^{-b^2}/(2b)$ by one integration by parts. For the optimum, at each prefix the future pair bound in the proof above reduces to $E[R_L\mid\mathcal F_P]\le e^{-(L-P)}\sqrt{R_P}$. For any candidate early contribution $B\ge B_P$, total risk is therefore at least $\Delta(L)+B-e^{-(L-P)}\sqrt B$. The latter increases over this range, since $B_P>e^{-2(L-P)}/4$ by the given lower bound. The constructive upper bound is $\Delta(L)+B_P$. Cancel the common $e^{-120}$ before arithmetic. The code uses the alternating Gaussian integral up to one, integer square-root bracketing, a Machin identity with alternating arctangents, and alternating Taylor intervals reduced to $[0,1]$ with outward squaring. The tail estimates just proved control the residuals.

**A resolved value of the crossover constant.** For $a>0$, the lattice quantity $d_a$ equals $E\operatorname{Var}(Y\mid Y\bmod 2\sqrt a)$: at a given residue $y$, the alternatives $y-2\sqrt a\,j$ have the weights in the formula. In particular $0<d_a<1/2$. The upper bound is strict, for $E[Y\sin(\pi Y/\sqrt a)]\ne0$ by differentiating the Gaussian characteristic function. To see that transform directly, integrate by parts with $\varphi'=-2y\varphi$. The function $F(t)=E e^{itY}$ satisfies $F'=-(t/2)F$, $F(0)=1$.

At $a=1$ the certificate gives
$$
 .464256057069581487316 < d_1 < .464256057069581487317.
$$
On $[-1,1)$ the residue density is $\rho(y)=\tfrac12 Q(\pi y)$,
$$
 Q(t)=1+\sum_{k\ne0}q^{k^2}e^{ikt},\qquad q=e^{-\pi^2/4}.
$$
Indeed periodize $\varphi$ and integrate against each complex exponential to obtain these coefficients. This series converges absolutely with all derivatives. Equality follows also without appealing to a Fourier inversion assumption: a continuous periodic difference with zero coefficients has zero convolution with each kernel $N^{-1}|\sum_{j=0}^{N-1}e^{ijt}|^2$. Their average is one and they are $O(1/N)$ outside any neighborhood of zero mod $2\pi$ by the geometric series, so convolution converges uniformly to the difference. Now $E[Y\mid y]=-\rho'(y)/(2\rho(y))$ by termwise differentiation of the Gaussian sum. Taking its mean square gives
$$
 d_1=\tfrac12-\tfrac{\pi^2}{4}\,[e^{0it}]\,(Q'(t)^2/Q(t)).
$$
Here the brackets mean the constant Fourier coefficient. Put $A=Q-1$. Retain frequencies through four and round each positive coefficient with error at most $2\cdot10^{-25}$. Both $A$ and $A'$ have absolute coefficient sum below $1/5$, and both rounding-plus-tail errors are below $\epsilon=40\cdot10^{-25}+20(.09)^{25}<10^{-23}$ since $q<.09$ and the omitted derivative terms have ratios below $1/2$. The same absolute bounds hold for the approximations. Thus replacing the numerator and denominator in $Q'^2/Q$ costs at most
$$
 \left(\frac{2/5}{4/5}+\frac{1/25}{(4/5)^2}\right)\epsilon
 \le\epsilon .
$$
Discarding terms of degree at least 30 in the geometric reciprocal in $A$ costs at most $1/(20\cdot5^{30})$ after multiplication by the numerator. The code computes the remaining constant coefficient by exact Laurent-polynomial convolution. This is a finite enclosure of the analytic limit constant; the convergence to that constant was proved separately.
