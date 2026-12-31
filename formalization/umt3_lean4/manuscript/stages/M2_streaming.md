## M2. Eight-layer complex streaming operators

### S1. Definition, exact hold and work

This is an analytic family, **not** a modification of the pretrained host. Take eight layers $\ell=0,\ldots,7$, a fixed bank of time scales $T_j>0$ and a fixed bank of angular carriers $\omega_b$. A branch mixes scales at the same carrier using fixed nonnegative row-stochastic weights $W_{\ell,jk}$. Let $q\in\mathbb C^2$ be unit, $0\le\lambda\le1/8$, and $\Pi$ projection onto the unit disk. A positive input reference $r$ transforms by $r\mapsto gr$. With $r=1$ fixed at both gains the family need not be gain-invariant. Write $z=\Pi(x/r)$, including zero. Suppress carrier subscripts.

Use complex row states $S=S_{\ell j}\in\mathbb C^{1\times2}$ and inputs
$$
v_{0j}=z,\qquad v_{\ell j}=(1-\lambda)z+
\lambda\sum_k W_{\ell,jk}\Pi(S_{\ell-1,k}q)\quad(\ell>0).
$$
For $|v|\le1$ define the unit column, projector, gate and write
$$
k(v)=\frac{(1,|v|^2/4)^\top}{\sqrt{1+|v|^4/16}},\quad
P=kk^*,\quad \eta=\tfrac12+|v|^2/8,\quad M=I+\eta P,\quad H=\eta v k^* .
$$
The continuous comparison equation is
$$
\dot S=i\omega S+T^{-1}(H-SM). \tag{14}
$$
It is a leaky complex delta rule: $H-SM=-S+\eta(v-Sk)k^*$. Successive projectors need not commute. Solve in layer order. For bounded continuous inputs the linear integral equation in each layer has a unique solution on any compact interval: iterating its integral right side gives successive differences bounded by $C B^m t^m/m!$ after $m$ iterations on an interval of duration $t$ with coefficient bound $B$, by repeated integration. Uniform convergence solves the equation; iterating the same difference estimate gives uniqueness. The same proof works for bounded measurable inputs with Lebesgue integrals and absolutely continuous solutions: the integrands remain measurable and bounded on each compact at each iterate, the factorial bound is unchanged, and uniform convergence permits integration of the limit. In that case the differential equations and derivative inequalities are understood almost everywhere, with estimates integrated using absolute continuity. This covers even a bounded normalized signal oscillating near a zero of its normalizer.

**Streaming algorithm.** At step $n$ use the current $z_n$ and already updated lower states at that tick. For a cell hold $v(t)=e^{i\omega(t-t_n)}v_n$ over the preceding interval of length $h$. Define
$$
a=e^{-h/T},\quad b=e^{-(1+\eta)h/T},\quad
d=\eta(1-b)/(1+\eta),\qquad Z=e^{i\omega h}.
$$
With $S^-$ the old state, update by
$$
S^+= Z S^-[a I+(b-a)kk^*]+d v k^* . \tag{15}
$$
This is the **exact** endpoint of that held-input cell, not exact for arbitrary analog $x$. Demodulation by $e^{-i\omega(t-t_n)}$ removes the carrier; the complementary projectors evolve at rates $1/T,(1+\eta)/T$, and integration along $P$ gives $d$. The delayed Hermitian resonant readout is $R_n=\bar z_n Z S^- q$; its instantaneous version is $\bar z_n S^+q$. A soft two-scale Vernier feature is $B_{jk}=\overline{S_jq}\,S_kq$; a fixed stored lag can use a known carrier transport as above. These bilinears avoid hard peak selection; they do not assert that any CFO can be uniquely decoded.

For $J$ scales, $B_f$ carriers and at most $w$ nonzero couplings per row, eight layers require $O(8N J B_f(1+w))$ operations in the fixed-cost elementary-function model. Dynamic state is $2J B_f$ complex words per layer plus fixed scratch, excluding input, emitted outputs, training tape and any downstream attention cache. This count assumes sparse evaluation and a bounded number of readouts per branch. The reference Python implementation stores an additional residual array and a delayed-output buffer and multiplies a dense scale matrix ($O(J^2)$ per carrier and layer); forming every scale pair is also quadratic in $J$. Work is $O(N)$ and state per layer $O(1)$ in $N$ for fixed banks and precision, including $10^3\le N\le10^7$.

### S2. Uniform contraction, Lipschitz constants and covariance

**History convention for S2–S6.** Every reference initial row in a unit-norm, speed or input-perturbation estimate is in the closed unit ball, normally zero or from a compliant history. A two-unit reset bound assumes both histories are so bounded. For perturbed storage use the specific extra allowances of S4. A bound on initial *differences* alone would not control the speed or the forcing from a changed coefficient.

**Theorem S.** In exact arithmetic unit-ball states stay there under (14) and (15). In the following bounds $L=3$ and $\chi=L\lambda\le3/8$. Integer translation and matched modulation are exact on corresponding histories; fractional translation and unmatched parameters have the S3 error envelope.

**Proof.** For a homogeneous difference the squared norm derivative is $-2T^{-1}S M S^*\le-2\|S\|^2/T$, as the imaginary carrier cancels. A forcing of norm $F(t)$ contributes at most $\int_{t_0}^t e^{-(t-u)/T}F(u)\,du$ by superposition of the homogeneous flow (differentiate the integral to verify the inhomogeneous solution). Since $\|H\|\le5/8$ the unit ball is invariant. In the step rule $0<b\le a<1$, $d\le\eta(1-a)$ by integration, so $a+d\le1$. For $A=Z[aI+(b-a)P]$ one has $I-AA^*=(1-a^2)(I-P)+(1-b^2)P$. With $\mathcal P_0=I$, $\mathcal P_{j+1}=\mathcal P_j A_j$, summing differences gives
$$
\sum_{j<m}\mathcal P_j(I-A_jA_j^*)\mathcal P_j^*=I-\mathcal P_m\mathcal P_m^* .
$$
This complex quadratic flux identity uses no commutation or normality of the product.

The map $y\mapsto(1,y)^\top/\sqrt{1+y^2}$ has derivative norm $1/(1+y^2)$ for real $y$. The inequality $||v|^2-|v'|^2|\le2|v-v'|$ gives Lipschitz constants $1/2,1,1/4$ for $k,P,\eta$ (expand the outer products). Hence $M,H$ have constants at most $7/8,19/16$ by the product inequality, with $\|M\|\le13/8$. For a reference state of norm $\le1$ the sum $7/8+19/16<3$ bounds the forcing discrepancy in units of $1/T$. For matched poles this gives
$$
\|S^+-\widetilde S^+\|\le a\|S^--\widetilde S^-\|+(1-a)L|v-\widetilde v|. \tag{16}
$$
In subtracting equations keep the perturbed homogeneous coefficient on the difference and the **reference** bounded state in the forcing; only the latter needs the bound. Disk projection is nonexpansive by W3. Let $E_\ell$ be the maximal state discrepancy over branch and time in a layer, $e=\sup |z-\tilde z|$, $I_\ell$ the corresponding initial discrepancy. Unrolling gives
$$
E_\ell\le I_\ell+L e+\chi E_{\ell-1},\qquad E_{-1}=0.
$$
The same estimate holds for (14) by integration. With matched initial states the input Lipschitz constant is at most $L(1-\chi^{\ell+1})/(1-\chi)$, with $e\le\sup|x-\tilde x|/r$ for a common reference. A reference error alone contributes at most $|\log(r'/r)|$ to $e$, since $a\mapsto\min(1,|x|e^{-a})$ is 1-Lipschitz. For identical data the maximal discrepancy $D_n$ across all layers satisfies
$$
D_n\le Q_hD_{n-1},\qquad Q_h=\max_j\frac{a_j}{1-(1-a_j)\chi}<1 .
$$
Indeed use (16) at a maximizing branch with the current lower-layer difference bounded by $D_n$. This quantifies missing prehistory: insert a bound of two at a reset. In continuous time the maximum decays at least as $e^{-(1-\chi)t/T_{\max}}$: at an active maximizer its upper derivative is at most $-(1-\chi)D/T_j$ by the same energy estimate (at zero use the forcing norm); the right derivative of a finite maximum takes the maximum over active indices. Integrate on compact intervals using absolute continuity.

For $x'(t)=g e^{i(\phi+\nu t)}x(t-u)$ and $r'=gr$, let $\omega'=\omega+\nu$. Then the transformed trajectory is $\widetilde S(t)=e^{i(\phi+\nu t)}S(t-u)$ in the $\omega'$ branch. Substitution into (14) proves it: $M$ is invariant, $H$ acquires the same phase, and differentiation gives the extra $i\nu$. Lower-layer inputs obey the same law by radial projection. In (15) for $u=mh$ the previous phase is transported by $e^{i(\omega+\nu)h}$; cancellation gives the same formula at each tick including the current lower-layer coupling. Carrier labels can be taken modulo $2\pi/h$ in (15). Prehistories, origin phases and masks must correspond. The state is degree zero in gain and degree one in phase, or multiply by $r$ for a degree-one amplitude output. This is a pathwise identity on corresponding inputs, not a coupling of fresh post-gain noises in G2 or a consequence of the pilot estimator. Hermitian readouts are phase/gain invariant at corresponding ticks with carrier **relabeling**, not equality of unrelated fixed bins. Products of two unit-bounded outputs have error at most the sum of factor errors by expanding the difference; an unmatched one-step rotation after accounting for modulation incurs at most the chord of its phase mismatch. $\square$

### S3. Two clocks, spectral roll-off and grid mismatch

**Theorem S3.** Compare each grid to (14) at a specified physical time, with the S2 unit-ball reference history. Suppose $x(t)=\int e^{i\xi t}\,d\mu(\xi)$ with finite complex measure $\mu$ (integrable spectra and tones are included). A bound on the demodulated input modulus of continuity over an interval of length $h$ is
$$
B_\omega(h)=\min\left(2,\frac{1}{r}\int\min(2,h|\xi-\omega|)\,d|\mu|(\xi)\right)
\le \frac{h}{r}\int_{|\xi-\omega|\le\pi/h}|\xi-\omega|d|\mu|+
\frac2r|\mu|\{|\xi-\omega|>\pi/h\}. \tag{17}
$$
Use the largest $B$ over compared reference carriers. Let $T'_j,\omega'$ be deployed counterparts, with matched coupling weights and labels. Put $\rho=\max|\log(T'_j/T_j)|$, $\delta_\omega=\max|\omega'-\omega|$ in the continuous comparison (choose a representative before sampling), $T'_{\max}=\max T'_j$. One valid bound for the state discrepancy at ticks is this recursion:
$$
H_h=B+3h/T_{\min},\qquad
e_{-1}=0,\quad e_\ell=I_\ell+\chi e_{\ell-1}
 +L(H_h+h\delta_\omega)+T'_{\max}\delta_\omega+3(e^\rho-1).
\tag{18}
$$
Here $T_{\min}=\min T_j$ in the reference; $I_\ell$ bounds initial discrepancy. With common $I$, sum the constant forcing including $I$ times $(1-\chi^8)/(1-\chi)$. For a time between ticks, demodulate, hold the preceding sample, and remodulate by $\omega'$; add $3h/T_{\min}+h\delta_\omega$. For two numerical clocks, e.g. $h$ and $h/\lambda_s$ under $f_s\mapsto\lambda_s f_s$, sum the two bounds after mapping both to the same continuous trajectory. For fractional $u$ compare at $t$ and $t-u$ by S2. Include both history errors if the records are cropped. An ADC-response perturbation of normalized samples by $\sigma_z$ adds $L\sigma_z$ in each layer.

**Proof.** Demodulation commutes with clipping, and $|e^{i\xi t}-e^{i\xi t'}|\le\min(2,|\xi||t-t'|)$ gives (17). Out-of-band frequencies folded by multiples of $2\pi/h$ can change the demodulated normalized analog waveform by at most twice that tail mass divided by $r$, since each changed phasor differs by at most two. This uses absolute spectral mass, not power substituted for amplitude. In (14) the demodulated state has speed $\le(13/8+5/8)/T\le3/T$. Thus the reference $v$ in its rotating frame has modulus of continuity bounded by $H_h$ using the convex weights. Over a hold interval the deployed input differs from the reference by at most $\lambda e_{\ell-1}+H_h+h\delta_\omega$ plus any sample error. Subtract the equations keeping the deployed homogeneous term on the difference. The extra forcing due to carrier is at most $\delta_\omega$; due to scale it is at most $3|1/T'-1/T|$ by the reference norm bounds. The integrating contraction has integral at most $T'$. This proves (18) using $|1-T'/T|\le e^\rho-1$. The preceding-sample estimate follows from the demodulated speed. The sum rule is the triangle inequality. $\square$

**Interpretation and limits.** For a uniform log-scale grid of spacing $\xi_T$ and angular grid of spacing $\xi_\omega$, nearest in-range errors satisfy $\rho\le\xi_T/2,\ \delta_\omega\le\xi_\omega/2$ if corresponding coupling stencils match. There is no half-cell bound outside the covered region. For arbitrary CFO on a single clock one may reduce the mismatch modulo $2\pi/h$: compare two (15) recursions directly, adding $\max_j|e^{i(\omega'-\omega)h}-1|/(1-a_j)$ to the S2 layer bound for unmatched branches, by geometric summation. True dilation $x(\lambda_s t)$ is not resampling: the exact poles transform as $T/\lambda_s,\lambda_s\omega$ by the chain rule. For arbitrary finite vectors without a tail hypothesis, analog tones $e^{i\xi(t-t_0)}$ and $e^{i(\xi+2\pi/h)(t-t_0)}$ agree at all ticks $t_0+jh$ and differ by two halfway between. There is no universal vanishing fractional-shift error. For bounded piecewise continuous inputs replace (17) by their actual demodulated modulus or two; length-uniform stability is not a promise of analog recovery.
