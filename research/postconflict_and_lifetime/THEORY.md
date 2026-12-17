# Re-locking after a conflict and certifying the lifetime of waveform memory

## Theorem 1. Post-conflict re-locking

### Experiment and risk

Set the slot origin to the conflict boundary after timing acquisition. Let
$\mathcal S_M=\{e^{2\pi i k/M}:0\le k<M\}$, $A>0$, $\beta=\Delta\omega\,\Delta T$,
$\phi=\Delta\phi\pmod{2\pi}$, and $\gamma=A^2/\sigma^2$. The equalized complex baseband observation is

$$
Y_t=Ae^{i(\phi+t\beta)} S_t+W_t,\qquad
W_t\stackrel{\mathrm{iid}}{\sim}\mathcal{CN}(0,\sigma^2),\qquad
p_W(w)=(\pi\sigma^2)^{-1}e^{-|w|^2/\sigma^2}.
$$

Unknown data at $t=1,\ldots,L$ are independent and uniform on $\mathcal S_M$ and independent of the noise. An optional known pilot $S_0=p\in\mathcal S_M$ has its own independent noise. The affine carrier and gain persist through all scored slots. The physical state here is the effective common phase and its time slope after equalization. Splitting common phase into propagation and oscillator contributions would require additional measurements. Throughout this section logs are natural. A bit report $q$ incurs $-\log q$ on a one and $-\log(1-q)$ on a zero, with infinite loss on a true event assigned probability zero.

The carrier-power construction follows the classical use of PSK rotational symmetry in burst carrier estimation. The bounds below specify the observation law, the phase orbit and the timing of the anchor. [Viterbi & Viterbi, IEEE Transactions on Information Theory (1983)](https://cris.technion.ac.il/en/publications/nonlinear-estimation-of-psk-modulated-carrier-phase-with-applicat/)

### Theorem 1a. Orbit symmetry, bit risk and observable carrier

For every $L\ge1$, the blind joint data likelihood has an exact global $\mathbb Z_M$ symmetry. Let $R$ be uniform on $\{0,\ldots,M-1\}$, independent of the remaining parameters and data, and write $\phi=\phi_0+2\pi R/M$. Even conditional on $\phi_0$ and $\beta$, each balanced label of a single data symbol has posterior probability $1/2$ for every observation (up to null sets). Every measurable decoder has bit error $1/2$ and expected bit NLL at least $\ln 2$ under that orbit prior. This gives the same lower bounds on **worst-case** risk over every phase orbit. Both QPSK Gray bits are balanced.

**Proof.** For $r\in\mathbb Z_M$ put $\zeta=e^{2\pi i/M}$. The mapping
$(\phi,s_1,\ldots,s_L)\mapsto(\phi+2\pi r/M,\zeta^{-r}s_1,\ldots,\zeta^{-r}s_L)$ preserves every conditional complex mean. It permutes the $M^L$ equiprobable symbol strings in the marginalized likelihood

$$
M^{-L}\sum_{s\in\mathcal S_M^L}\prod_t p_W(y_t-Ae^{i(\phi+t\beta)}s_t).
$$

More explicitly, $T_t=\zeta^R S_t$ is independent of $R$ jointly over all slots, and $Y$ depends on $(T_{1:L},\phi_0,\beta,W_{1:L})$. Given even these variables, $S_t=\zeta^{-R}T_t$ visits every constellation point once. A predicate true on half the constellation therefore remains fair. Conditional on the decoder's observations and independent randomization, its binary decision errs with probability $1/2$ and its conditional cross entropy is

$$
-\tfrac12\log(q(1-q))\ge \ln2,
$$

because $q(1-q)\le1/4$. The constant report $q=1/2$ attains the bound. The worst risk is at least the orbit-average risk. A pointwise lower bound for **every fixed** $(\phi,\beta)$ would be false. For example, a decoder tuned to a particular phase and slope has the coherent AWGN risk at that parameter. A pre-conflict prior concentrating on a quadrant also changes the average. Joint bit relations can remain informative even when each absolute bit has this floor. $\square$

**Identifiable coordinates and Fisher information.** Let $Z_t=Y_t^M$ and $\xi=M\phi$. Circular noise has $\mathbb E W_t^k=0$ for integer $k\ge1$, so
$\mathbb E Z_t=A^M e^{i(\xi+Mt\beta)}$. For $L\ge2$ the ratio of consecutive means fixes $M\beta\bmod 2\pi$ and any one mean then fixes $\xi\bmod 2\pi$. Conversely, shifting $\Delta\omega$ by $2\pi/(M\Delta T)$ is absorbed by a slot-dependent rotation of the unknown symbols. Taking $\lvert\Delta\omega\rvert<\Omega$ and $\Omega\Delta T<\pi/M$ selects one representative. One slot alone identifies only one phase combination.

For fixed $0<\gamma<\infty$ write $J=J_M(\gamma)$ for the single-slot Fisher information in $Z$ for its phase coordinate $u=M(\phi+t\beta)$. This is a rotation family, so $J$ is constant in $u$. The Gaussian mixture is smooth and dominated locally, also after multiplication by any fixed polynomial in $|Y|$. Its likelihood is constant on the fibers of $Y\mapsto Y^M$, so the density of $Z$ off zero is the density of any one preimage times the sum of the $M$ inverse Jacobians, independent of $u$. Equivalently the observed score for $Z$ is the conditional expectation of the complete-data score. The latter, given $S$, has variance $2\gamma/M^2$ by the complex Gaussian location formula ($2|\partial_u\mu|^2/\sigma^2$). At $u_0$ the derivative of $\mathbb E[\operatorname{Im}(e^{-iu_0}Z)]$ equals $A^M$. Differentiating under the Gaussian integral and applying Cauchy–Schwarz to the centered statistic times the score gives

$$
0< A^{2M}/\mathbb E|Z|^2\ \le J\le 2\gamma/M^2<\infty .
$$

Independent slots have centered scores. Their information matrix for $(\xi,\Delta\omega)$ and its two nuisance-adjusted Schur complements are

$$
\mathcal I=J\sum_{t=1}^L
\binom{1}{Mt\Delta T}(1,\ Mt\Delta T),\qquad
\mathcal I_{\Delta\omega\mid\xi}=JM^2\Delta T^2\,\frac{L(L^2-1)}{12},
\qquad
\mathcal I_{\xi\mid\Delta\omega}=J\,\frac{L(L-1)}{2(2L+1)} .
$$

These identities follow by summing $t,t^2$ in the two-by-two matrix. Thus the local information orders are $\Theta(L^3)$ and $\Theta(L)$ for fixed spacing and positive SNR. The corresponding inverse-information standard deviation scales are $L^{-3/2}$ and $L^{-1/2}$. These are local quantities on an alias-free branch. They give no ability to choose its missing absolute quadrant.

### Theorem 1b. One absolute reference, finite-sample re-lock and differential data

On the above pull-in interval a single known pilot at slot zero identifies absolute phase in law, since $\mathbb E[Y_0\bar p]=Ae^{i\phi}$. In the noiseless experiment two consecutive data phasors identify the quotient carrier and this pilot selects exactly one of its $M$ phase branches. Zero absolute references leave the group symmetry of Theorem 1a. This minimality concerns the number of absolute references in the stated blind-data design. At finite SNR there is overlap between pilot likelihoods.

If the pilot is used to estimate phase as well as to select a branch, even its first moment at slot zero plus the powered mean of **one** data slot at time one identify both parameters in law on the pull-in interval. Subtract the pilot phase from $\arg\mathbb E[Y_1^M]/M$ modulo $2\pi/M$. This two-slot identifiability result does not confer high precision from two noisy samples. The following estimator fits both carrier parameters from data before it reads the pilot, and so uses two or more data slots.

**What a differential constraint measures.** Under the same global rotation,
$(\zeta^{-r}S_t)\overline{(\zeta^{-r}S_{t-1})}=D_t$. Hence every known transition between two unknown post-conflict symbols, even an entire known transition sequence, preserves the global ambiguity. For example, the QPSK pairs $(1,1)$ and $(i,i)$ both have $D_t=1$ and produce the same noiseless observations after compensating the carrier phase. A differential **payload** has a different estimand: $Y_t\overline{Y_{t-1}}$ has conditional mean $A^2 e^{i\beta}D_t$, so with a known slope the noiseless relative payload is recoverable. A specified transition to an independently known absolute previous symbol instead fixes $S_t=D_t S_{t-1}$ and supplies a genuine pilot. For a pilot whose angle has absolute error strictly less than $\pi/M$ relative to the true candidate, the nearest of $M$ exact candidates is unique. With a noisy carrier fit the sum of both angular errors must be below $\pi/M$. Positivity of an inner product alone permits two QPSK candidates, for instance a reference at angle $\pi/8$ has positive cosine with candidates at zero and $\pi/2$.

**Finite-$L$ construction.** Let $b$ be a design upper bound with $|\beta|\le b<\pi/M$ and $L\ge2$. Define

$$
\bar t=(L+1)/2,\quad D=\sum_{j=1}^L(j-\bar t)^2=L(L^2-1)/12,\quad
H_L=\sqrt{1+3(L+1)/(L-1)} .
$$

Choose a design angle $a>0$ with $b+2a<\pi/M$ and $(1+H_L)a<\pi/M$. Compute $x_t=\operatorname{unwrap}(\arg Y_t^M)/M$ by choosing each successive lifted difference in $(-\pi/M,\pi/M]$. Fit $x_j$ to an affine line by ordinary least squares and write its prediction as $f(t)$. Among the $M$ offsets $2\pi r/M$, choose the one making $f(0)+2\pi r/M$ nearest in circular angle to $\arg(Y_0\bar p)$. Call the resulting line $\hat f$. Decode $Y_t e^{-i\hat f(t)}$ by nearest PSK phase, resolving ties in a fixed order. The zero-observation event is null.

For any one bit of any in-block decoded data symbol put

$$
B_L=(L+1)e^{-\gamma\sin^2 a},\qquad q_L=\min(1/2,B_L),\qquad
h(q)=-q\log q-(1-q)\log(1-q).
$$

The raw hard-decision bit error is at most $\min(1,B_L)$. Use its decision with reported probability $1-q_L$ and report $1/2$ when $q_L=1/2$ (use an independent fair hard decision in this case). The resulting bit error is at most $q_L$ and its **expected NLL is at most $h(q_L)$**. The same construction scores an independent next-slot symbol with $L+2$ in place of $L+1$. A forecast uses the single pilot and the first $L$ data symbols to fit the line before the target arrives.

**Proof.** The closed disk of radius $A\sin a$ around a noiseless signal of radius $A$ subtends half-angle $a$ at the origin by the tangent right triangle. Thus $|W_t|<A\sin a$ ensures an angular error $|e_t|<a$. Circular Gaussian noise has $\Pr(|W_t|\ge A\sin a)=\exp(-\gamma\sin^2 a)$. A union bound over the pilot and all used data, including a possible next-slot target, bounds failure by $B_L$ with the stated count. On the complementary event

$$
x_j=\phi+j\beta+2\pi k/M+e_j\quad (1\le j\le L)
$$

for one common integer $k$. Indeed, raising to the $M$th power removes each transmitted symbol, and $|\beta+e_{j+1}-e_j|<\pi/M$ ensures that the unwrapping induction takes the correct increment. The fitted phase error relative to this line at $t$ is $\sum_j w_j(t)e_j$, where

$$
w_j(t)=1/L+(t-\bar t)(j-\bar t)/D,\qquad
\sum_j |w_j(t)|\le \sqrt{L\sum_jw_j(t)^2}
=\sqrt{1+L(t-\bar t)^2/D}\le H_L\qquad(0\le t\le L+1).
$$

The last bound is attained by the squared-leverage expression at either extrapolation endpoint. Hence the fitted branch closest to the noisy pilot is the true lift mod $2\pi$ because its distance is at most $(1+H_L)a<\pi/M$. All competing offsets are at least $2\pi/M$ away from that lift. The same angular bound on residual plus target noise proves correct nearest-symbol decoding at every scored slot. In particular the fitted absolute phase error is at most $H_La$ and
$|\widehat{\Delta\omega}-\Delta\omega|\le a\sqrt{L/D}/\Delta T$ by Cauchy–Schwarz on the slope weights $(j-\bar t)/D$. When $B_L<1/2$, smoothing a hard decision of error $p_e\le B_L$ gives cross entropy $-(1-p_e)\log(1-q_L)-p_e\log q_L\le h(q_L)$ by monotonicity in $p_e$. At $q_L=1/2$ the loss is exactly $\ln2$. $\square$

**Relation to the coherent bit entropy.** Write $H_{\rm AWGN}(\gamma)=H(B_t\mid Y_t,\phi,\beta)$ for a QPSK Gray bit in the known-state experiment. This is achieved by the ordinary AWGN bit posterior. Given the carrier, the other observations are independent of that symbol and noise, so even the full-block receiver has expected log loss at least $H_{\rm AWGN}$ by the conditional entropy inequality. Define $\mathrm{SNR}_{\rm eff}=\gamma\sin^2 a-\ln(L+1)$ for the in-block bound. Since $-q\log q\le (2/e)\sqrt q$ and $-(1-q)\log(1-q)\le q$,

$$
0\le \mathbb E[\mathrm{NLL}]-H_{\rm AWGN}(\gamma)
\le h(q_L)-H_{\rm AWGN}(\gamma)
\le 2 e^{-\mathrm{SNR}_{\rm eff}/2}.
$$

Here the exponential is a conservative **high-SNR, finite-block** certificate obtained from the absolute log-loss bound. For example, $M=4$, $L=8$, $b=0.15$ rad/slot, $a=0.23$ rad and $\gamma=128$ in linear units give $q_L=0.011616$ (rounded) and $h(q_L)=0.06330$ nat/bit. The next-slot bound is $h(10e^{-128\sin^2(0.23)})<0.070$ nat/bit. Additional data help estimate the quotient carrier but a single finite-SNR pilot has an irreducible error probability: under a uniform QPSK orbit, grant a genie all rotated transmitted data $T_t$, the quotient carrier and the parity of $R$. Two equiprobable antipodal pilot means remain, for which the optimum binary error is $\Phi(-\sqrt{2\gamma})$ by projection along their connecting line. Both Gray bits flip between the hypotheses. Thus even the genie has positive bit error and log loss (the latter at least $2\ln2\,\Phi(-\sqrt{2\gamma})$ by binary-entropy concavity). Adding blind data alone cannot make this branch-selection error vanish.

**Wider pull-in and dual spacings.** Suppose exact powered phase differences are observed at lags $d_1h,d_2h$, integer $d_1,d_2\ge1$ on a common physical clock $h$. A frequency offset $v$ is invisible iff $Mv d_jh/(2\pi)\in\mathbb Z$ for both $j$. Bézout's identity gives precisely

$$
v\in \frac{2\pi}{M h\,\gcd(d_1,d_2)}\mathbb Z.
$$

Coprime lags give the full *powered* clock interval of width $2\pi/(Mh)$; a half-open interval of that width, or any narrower known band, selects one frequency. This extends pull-in beyond $\pi/(M d_1h)$ if the nominal first spacing is $d_1h$. Integer lags of an original clock $h=\Delta T$ still retain its fundamental $M$-fold CFO alias. To cover the **unpowered** clock interval, combine a powered lag $d_bh$ with an unpowered known phase difference at $d_ph$ (e.g. two known pilots, or a known differential transition observable in the raw product). Now the period is $2\pi/[h\,\gcd(Md_b,d_p)]$ by the same integer argument. Full-clock pull-in requires and is achieved by $\gcd(Md_b,d_p)=1$. One time-zero pilot alone supplies no unpowered slope. In particular QPSK on the original clock cannot use two powered integer lags to resolve offsets differing by $\pi/(2\Delta T)$. These identifiability statements concern noiseless means; reliable finite-noise unwrapping also needs separation from competing aliases.

**435 MHz interpretation.** The recorded burst loss of 2.7289 nat/bit is a Stage 8 benchmark for a particular outdated readout. The constant report gives 0.693147 nat/bit exactly. The last transition depends on pilot SNR, pull-in margin, phase coherence and the validity of the slotted observation model. In particular an FFT timing slip beyond the cyclic prefix introduces impairments outside that model. The synthetic experiment in this directory and the proposed held-out recording test in the README address those two settings separately.

## Theorem 2. Observable lifetime and the cost of an incorrect switch

At a specified age and in a specified operating stratum, let $A=1$ select the cached-waveform route and $A=0$ select the deployed fixed window. Set the baseline utility to zero. Assume $\alpha>0,\ 0<\rho_*<1$ and that the conditional mean incremental payoff on a switch is $g(r)=\alpha(r-\rho_*)$ given $r$ and the validation data. An independent scoring block conditional on the state, with this mean, suffices. Knowledge of an *unconditional* gain alone would allow selection on negative residual payoffs. The gain curve is a hypothesis about the two routes. M8, Theorem 4 derives other crossings for a specified distortion and read budget. Its effective squared correlation and its threshold must be converted to the utility of the deployed receiver before applying this gate.

### Observation model and a sharp distinction about energy (2a)

Use $B=B_{\rm cal}$ independent, aligned pairs. Each old/current latent pair has zero mean, unit power, proper complex Gaussian law and $\mathbb E[\bar X X']=r$ with $r\in[-1,1]$. Add independent proper complex noises in the two frames and across pairs, each of unknown variance $\nu^2$. Proper complex variance means $\mathbb E|Z|^2$. Thus $U,V$ have common variance $v=1+\nu^2$, and $\mathbb E[\bar U V]=r$. The unit latent power is a calibration of physical units. Only calibration pairs are inputs to the gate. Unknown variance can vary between decisions but is common within each decision.

* **One window.** The entire marginal vector $U_{1:B}$ has law $\mathcal{CN}(0,v I)$ for every $r$, as does $V_{1:B}$. Every measurable feature of either window alone, including an estimated covariance matrix, has identical pushforwards and KL divergence zero between hypotheses with matched marginal powers. Its population AUC with half credit for ties is $1/2$, by exchanging two independent identically distributed scores. The same proof applies when a preprocessing operation genuinely replaces the pair law by the product of its marginals.
* **Two energies.** Separate computation followed by joint scoring can retain dependence. Write $V=(r/v)U+\sqrt{v-r^2/v}\,Z$ with $Z\sim\mathcal{CN}(0,1)$ independent. Since $\mathbb E|U|^4=2v^2$, $\operatorname{Cov}(|U|^2,|V|^2)=r^2$. Independently scrambling the two phases preserves these energies. For a contrasting exact two-energy null, use unit-modulus latent PSK in *both* windows and independent circular noises. Conditional on any latent phases, the two noisy magnitudes have the same fixed product law, hence even joint magnitude scores are blind in this model.
* **One paired coordinate.** When $0<|r|<v$, joint coherent Gaussian observations already carry information. The log density ratio to the $r=0$ model integrates to $-\log(1-r^2/v^2)>0$ since the trace of the null inverse covariance times the alternative covariance is two. Both densities are everywhere positive, so a single pair cannot decide without error. This also excludes an exactly zero stale-loss guarantee with nonzero activation power at any finite $B$ for regular alternatives. If a strictly stale state has zero expected loss under the linear payoff, its activation set has probability zero and therefore also probability zero under the fresh alternative. Singular noiseless endpoints are separate.

Stage 9A measured near-chance adjacent/distant discrimination for selected CTTC panels. Its reserve-panel combined scores gave 0.4898 and 0.5120 in the two transfer directions; the features included cross-window statistics. Those labels indicate time separation. Neither the true $r$ nor the cause of that performance was identified by the labels.

### A gate with unknown noise variance (2b)

Define the directly observable quantities
$$
 G=B^{-1}\sum_b\operatorname{Re}(\bar U_b V_b),\qquad
 W=B^{-1}\sum_b|U_b|^2 .
$$
Here $\mathbb E G=r$. Ordinary normalization by the noisy marginal variance instead targets $r/v$. For loss budget and miss tolerance $0<\delta<1$, put
$$
 \eta=\min\{\delta,\delta/[\alpha(1+\rho_*)]\},\quad
 x=\ln(3/\eta),\quad d=\sqrt{2x/B},\quad h=d+x/B .
$$
For $d<1$ use $v_U=W/(1-d)$ and activate iff
$$
            G>\tau=\rho_*+h v_U. \tag{G}
$$
For $d\ge1$ use the fixed window and set the certified capture margin to infinity. The formulas require no online input $\nu$. If $v$ is known, use $v$ in place of $v_U$, with margin $2v h$.

For every $v\ge1$ and $r\in[-1,1]$, let $R=(1+h)/(1-d)$ when $d<1$. Then
$$
\begin{array}{ll}
r\le\rho_*:&
 \Pr(A=1)\le\eta,\qquad \mathbb E[A g(r)]\ge-\delta,\\[2mm]
r\ge\rho_*+\Delta_{\min},\quad
  \Delta_{\min}=v h(1+R):&
 \Pr(A=1)\ge1-\eta,\qquad \mathbb E[A g(r)]\ge(1-\delta)g(r).
\end{array} \tag{E}
$$
A margin larger than $1-\rho_*$ certifies no active state. For $B$ large relative to $x$ the margin is $O((1+\nu^2)\sqrt{\ln(3/\eta)/B})$. Unknown noise without any upper bound makes a power guarantee with a noise-independent, vanishing margin impossible. Indeed the preceding KL for $B$ pairs is $-B\ln(1-r^2/v^2)\to0$ for fixed $B,r$ as $v\to\infty$. A guarantee in expected normalized utility permits occasional harmful switches. It is a per-decision guarantee uniform in the parameter. Simultaneous claims over a predeclared sequence of decisions need an allocation such as $\sum_j\delta_j\le\delta$.

**Proof of concentration.** For real $r$, the variables $(U+V)/\sqrt2$ and $(U-V)/\sqrt2$ are independent proper complex Gaussians of variances $v+r,v-r$. A squared unit complex Gaussian magnitude is exponential with mean one, by integrating its circular density. A single summand of $G$ therefore has law $aE-bF$, $a=(v+r)/2,\ b=(v-r)/2$, for independent unit exponentials. Zero coefficients include singular endpoints. Set $T=a(E-1)-b(F-1)$. For $0<t<1/v$,
$$
 \ln\mathbb E e^{\pm tT}\le
 \frac{(a^2+b^2)t^2}{2(1-vt)}\le\frac{v^2t^2}{2(1-vt)} .
$$
Indeed $-\ln(1-u)-u\le u^2/[2(1-|u|)]$ follows by the logarithm series. Independence gives for the centered average the same inequality with variance factor $s^2=v^2/B$ and scale $c=v/B$. In the exponential Markov bound choose $t=\sqrt{2x}/(s+c\sqrt{2x})$. Substitution gives a bound $e^{-x}$ on either tail at $s\sqrt{2x}+cx=v h$. For $W$ the positive-tail calculation is the same with $a=v,b=0$. The lower tail uses $u-\ln(1+u)\le u^2/2$ for $u\ge0$, giving $\Pr(W\le v(1-d))\le e^{-x}$. Thus $v_U\ge v$ except on an event of probability at most $e^{-x}$, and $v_U\le Rv$ except on another such event.

For an expired state intersect $G<r+vh$ with $W>v(1-d)$. On this intersection (G) cannot fire. For an active state intersect $G>r-vh$ with $W<v(1+h)$. At the stated inclusive margin $G>\rho_*+vRh\ge\tau$. Each intersection fails with probability at most $2e^{-x}\le\eta$, without any independence between $G$ and $W$. Multiplying the switch probability by $g$ gives (E) since the largest stale loss is $\alpha(1+\rho_*)$, attained at $r=-1$. The sign of the payoff reverses the relevant probability inequality on stale states. Within the unresolved band $0<r-\rho_*<\Delta_{\min}$ the regret relative to always switching is at most $\alpha\Delta_{\min}$. These statements also cover equality at the utility crossover. $\square$


**What a fallback says about lifetime.** Using both cross tails and the lower tail for $W$ in the same union bound gives the observable confidence interval $[G-hv_U,G+hv_U]\cap[-1,1]$ with coverage at least $1-\eta$. If the upper endpoint is at most $\rho_*$, the receiver can label the reference expired. If the interval straddles the threshold, it can use the identical fallback action while reporting that the lifetime is unresolved. Clip the two endpoints individually to $[-1,1]$ when emitting an interval so that a rare out-of-range observation still yields well-defined endpoints.

**How much separation is necessary?** A testing converse applies even with known $v$. Let $r_0=\rho_*$ and $r_1=r_0+\Delta\le1$, with $0<\Delta\le(v-r_0)/2$ and $\eta<1/2$. Suppose any gate activates with probability at most $\eta$ at $r_0$ and at least $1-\eta$ at $r_1$. In the sum/difference basis the two variance ratios at $r_1$ relative to $r_0$ are $1+u_\pm$ where $u_+=\Delta/(v+r_0)$ and $u_-=-\Delta/(v-r_0)$. For a complex Gaussian with variance ratio $1+u$ the KL is $u-\ln(1+u)$ by direct integration. This is at most $u^2$ on $|u|\le1/2$ by the same log series. Thus the joint KL for $B$ pairs is at most $2B\Delta^2/(v-r_0)^2$. Grouping the likelihood ratio integral on the activation event and its complement, Jensen's inequality lower-bounds this KL by the Bernoulli KL of their activation probabilities. For $p\ge1-\eta>\eta\ge q$, the binary KL $p\ln(p/q)+(1-p)\ln[(1-p)/(1-q)]$ increases in $p$ and decreases in $q$ by differentiation. Consequently
$$
 \Delta\ \ge\ (v-r_0)\sqrt{\frac{(1-2\eta)\ln((1-\eta)/\eta)}{2B}} .
$$
Away from the singular boundary this gives the same dependence on sample count and confidence as (E). The explicit sufficient margin in (E) need not be the smallest attainable constant.

### Exact population AUC of the coherent score

For a fresh law with coefficient $r$ and a matched $r=0$ independent reference, compare independent blocks of size $B$, each with marginal variance $v$. Let $H_1,\dots,H_4$ be independent unit-scale $\mathrm{Gamma}(B,1)$ variates (sums of $B$ exponentials). Then $2B(G_r-G_0)$ has law
$$
             D=(v+r)H_1+v H_2-(v-r)H_3-v H_4 .
$$
Let $X,Y$ be independent $\mathrm{Beta}(B,B)$, $a=v+rX,\ b=v-rY$. The exact finite-$B$ curve is
$$
      {\rm AUC}_B(r;v)=\mathbb E_{X,Y}\!\left[I_{a/(a+b)}(2B,2B)\right]. \tag{A}
$$
Here $I_z(k,l)$ is the regularized beta integral over $[0,z]$. To prove (A), change variables in the first pair of gamma densities to $S=H_1+H_2,\ X=H_1/S$. The Jacobian is $S$, so the density factors into a $\mathrm{Gamma}(2B,1)$ density and a $\mathrm{Beta}(B,B)$ density. Repeat for $T=H_3+H_4,\ Y=H_3/T$. Conditional on $X,Y$, $D>0$ iff $T/(T+S)<a/(a+b)$. This last fraction is independently $\mathrm{Beta}(2B,2B)$ by the same calculation. In particular ${\rm AUC}_B(0;v)=1/2$, negative $r$ reverses the ranking, and for $r>0$ the AUC tends to one by the law of large numbers. The score tests a specified coefficient against zero; AUC alone does not certify utility at a deployment threshold.

An equivalent one-dimensional integral used for numerical evaluation is
$$
 \phi_D(t)=\left[(1-i(v+r)t)(1+i(v-r)t)(1+v^2t^2)\right]^{-B},\qquad
 {\rm AUC}=\tfrac12+\tfrac1\pi\int_0^\infty \operatorname{Im}\phi_D(t)\,dt/t. \tag{A'}
$$
Independence gives the characteristic function by integrating the gamma densities. Insert $e^{-\epsilon t}$ in the integral and average $\int_0^\infty e^{-\epsilon t}\sin(tD)\,dt/t=\arctan(D/\epsilon)$, obtained by differentiating in $D$. As $\epsilon\downarrow0$, the bounded arctangent tends to $\pi\operatorname{sgn}(D)/2$, with zero tie probability. Dominated convergence on the characteristic-function side follows from the finite first moment at zero and the displayed decay at infinity. This proves the inversion here without a normal approximation.

### Complex coherence, unknown scale and leakage

For $c_0=\mathbb E[\bar U V]\in\mathbb C$, a fixed deployed phase correction $\psi$ has coherent payoff governed by $r=\operatorname{Re}(e^{-i\psi}c_0)$ if the stated utility law holds in that frame. Use $G_\psi=B^{-1}\sum\operatorname{Re}(e^{-i\psi}\bar U_b V_b)$. The concentration proof extends to this projection. In the rotated frame write $e^{-i\psi}c_0=r+i q$; for $z=(U,e^{-i\psi}V)$ the summand is the Hermitian form $z^*Hz$ with $H_{12}=H_{21}=1/2$, diagonal zero. Whiten by writing $z=\Sigma^{1/2}w$ for standard proper complex Gaussian $w$. The Hermitian matrix $\Sigma^{1/2}H\Sigma^{1/2}$ has trace $r$ and determinant $-(v^2-|c_0|^2)/4$; its eigenvalues are $(r\pm\sqrt{v^2-q^2})/2$. Unitary invariance produces the same exponential difference with both coefficient magnitudes at most $v$ and their squares summing to at most $v^2$. The same $h$ and (E) follow. Formula (A) was for a real aligned coefficient.

If the receiver can also *apply* the estimated phase, let $C=B^{-1}\sum\bar U_bV_b$. Use $x=\ln(6/\eta)$ and the resulting $d,h,v_U$. Except with probability $\eta$, both real and imaginary errors are strictly smaller than $vh$, and $v\le v_U\le Rv$, by the four projection tails and two energy tails. Hence $\ell=|C|-\sqrt2\,h v_U$ lower-bounds $|c_0|$. It also lower-bounds the *achieved coherent projection* $\operatorname{Re}(e^{-i\arg C}c_0)$, because it differs from $|C|$ by at most $|C-c_0|$. With $\arg 0=0$, switching on $\ell>\rho_*$ certifies positive aligned gain on that event. Capture of the **switch** holds for $|c_0|\ge\rho_*+\sqrt2\,v h(1+R)$. If payoff is a function of the achieved projection, its gap to the perfectly phase-corrected payoff on the good event is at most $2\sqrt2\,\alpha v h$ by two triangle inequalities. On an expired state the same $-\delta$ envelope follows by the worst-loss cap. A magnitude-only oracle and a signed fixed-phase route can disagree even at $c_0=-1$. Without a phase convention the representations $(r,\theta)$ and $(-r,\theta+\pi)$ give identical complex covariance.

If both latent power $P$ and noise power $N$ are unknown, the normalized physical coefficient generally cannot be inferred from data pairs alone. With uncorrelated noises their Gaussian law identifies $v=P+N$ and the cross covariance $P r$. For example $v=2,\ P r=0.4$ arises at $(P,N,r)=(1,1,0.4)$ and $(0.5,1.5,0.8)$; a crossover at 0.6 separates these identical observations. Noise cross covariance $\lambda$ changes the observable to $P r+\lambda$, the M8 Theorem 5 confounding mechanism.

A **paired noise-only guard** restores an explicit certificate when its covariance matches the additive noise in the validation coordinates. Assume independent coordinates within each of the data and guard blocks, signal independent of noise, matched complex Gaussian powers $v_D=P+N,\ v_N=N$, common aligned cross-noise contribution $\lambda$, and $P>0$. Let $G_j,W_j$ denote the aligned cross score and old energy for each block $j=D,N$. Define $x=\ln(8/\eta)$ and form $h_j,d_j,v_{U,j},R_j$ with the corresponding block size. Fall back if either $d_j\ge1$. Compute
$$
 T=G_D-G_N-\rho_*(W_D-W_N),\quad
 K=(1+\rho_*)\sum_{j=D,N}h_j v_{U,j}.
$$
Here $\mathbb ET=P(r-\rho_*)$. Switch iff $T>K$. Intersect, in each block, the two cross tails and the two energy tails used above. The union bound gives probability at least $1-\eta$; within this event
$$
 |T-P(r-\rho_*)|\le(1+\rho_*)\sum_j v_j h_j\le K,\qquad
 K\le(1+\rho_*)\sum_j R_j v_j h_j .
$$
For $N=0$ the guard contributes identically zero. For the nonzero data block the inequalities for estimation errors can be taken strict on the good event. Thus the same utility conclusions hold, with sufficient capture margin $(1+\rho_*)\sum_j v_j h_j(1+R_j)/P$. The test never divides by an estimated signal power. Arbitrary signal-like leakage with no matched guard or independent bound can duplicate the joint law under distinct gains. In that case a low-risk positive-capture certificate requires additional observations or a restricted leakage model.

Finally, (G) tests **use at this age**. A single lifetime $\sup\{t:r(t)>\rho_*\}$ is an expiry time only if states beyond the crossing remain expired (for example under monotone decay). With oscillatory coherence the usable ages may form several intervals. On a finite predeclared age grid, confidence bounds per age with a shared error budget identify certified usable and expired ages and can leave intermediate ages undecided. New physical states, shared pilots, correlated subcarriers and repeated payloads require renewed calibration of the sampling model.

