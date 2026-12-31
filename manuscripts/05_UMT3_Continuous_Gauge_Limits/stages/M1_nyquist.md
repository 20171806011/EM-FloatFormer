### G10. Unmarked ideal Nyquist pulses: a dense fractional delay without a change of power

The example in G8 folds different spectral copies into one sampled band. Does a fractional delay on the *entire* ideal Nyquist band by itself have that effect? Consider three observation conventions. Time is in sample spacings, $X_0,\ldots,X_{n-1}$ are iid standard proper Gaussians, the analog target is $X_J$, and
$$
 C_a=g e^{i(\phi+\omega a)}x(a-u)+Z_a,\qquad 0\le a<n,\quad
 1\le g\le g_{\max},\quad |u|\le U,\qquad Z_a\sim\mathcal{CN}(0,s)
 \tag{13z}
$$
with iid independent noise. The offsets, including arbitrary phase and carrier, are common, unknown to both ends and fixed before the data and tape; the caps are uniform over them. There are **no pilot samples**. Write $\operatorname{sinc}(t)=\sin(\pi t)/(\pi t)$ with value one at zero.

* **Zero exterior:** $x(t)=\sum_{j=0}^{n-1}X_j\operatorname{sinc}(t-j)$. The integer samples outside the register vanish, not the waveform.
* **Independent exterior:** sum the same series over the integers with independent iid exterior symbols, in mean square at the specified times. Neither terminal receives the exterior symbols.
* **Periodic interpolation:** sum over the register with $\operatorname{sinc}$ replaced by
$$
 p_n(t)=\frac1n\sum_{\ell=-\lfloor n/2\rfloor}^{\lceil n/2\rceil-1}e^{2\pi i\ell t/n}.
$$
The *carrier* is applied at the actual sample addresses, not inside a circular shift of already modulated samples.

Use W's source-only encoder, registered loss, rate and local probe rules. At ADC use Q1 on **both** the source register and the raw ticks with mesh boundaries at integer multiples of $\Delta$ and last positive boundary $T_\Delta$ the first one at or above
$\sqrt{100(1+s+g_{\max}^2)\log(1/\Delta)}$.
Reading a tick gives only its two axis labels. Write $M_\Delta$ for midpoints with boundary values on overflow, $M_0$ for the identity and $d_\Delta=\Delta^2/6$. Let
$$
 m_* = h_*^{-2}\log(e/\tau),\qquad h_*=\min(\varepsilon,\tau).
$$

**Theorem G10.** For $U=1$, all three conventions have full endpoint $b$ in analog and expansion (9) at ADC. For fixed $0<\tau_0<v-b$, $0<\eta<1$, $0<\tau\le\tau_0$ and small $h_*$,
$$
 K^*\asymp m_* \qquad\text{if}\quad C_Q\Delta^2\le(1-\eta)h_* . \tag{13aa}
$$
The opposite strict-margin impossibility in Q1 holds too. Constants may depend on $s,R,g_{\max},\eta,\tau_0$. The same upper bound holds on smaller known ranges; zero offsets already give the lower bounds. G11–G12 will lift the one-tick bound on the **unknown** delay and distinguish a large fixed range from a range growing with the record.

We prove a little more for that use. Suppose $U=U_n=o(n)$ and an initial procedure, not using the question or the coding tables, returns a **common integer** $d$, $|d|\le\lceil U\rceil+1$. It may look at extra source information within the archive rules and at common raw receiver samples. Its reads must be repeated and counted on *every* question. If
$$
 \sup P(|u-d|>1)\le h_*^8+o_n(1),
$$
the upper bound needs only $O(m_*)$ **additional** reads and $o(n)$ auxiliary nats beyond W4. In G10 take $d=0$. Uniformity includes arrays of admissible meshes, with $h_*,\tau$ fixed in the length limit. The offset selection need not be independent of the subsequent observations.

#### Interpolation and interior comparisons

Let $U_n(w)$ here denote the square matrix $[p_n(a-j-w)]_{aj}$, not the range. It is unitary since the $n$ discrete Fourier vectors are orthonormal by a geometric sum. Its Fourier multipliers give $\|U_n(w)-U_n(w')\|\le\pi|w-w'|$. For real $t$, let $\|t\|_n$ denote distance to $n\mathbb Z$. The geometric sum and $|\sin(\pi t/n)|\ge 2\|t\|_n/n$ give
$$
 |p_n(t)|\le \min(1,1/(2\|t\|_n)).
$$
An infinite upper bound at a zero denominator is allowed. On compacts $p_n(t)\to\operatorname{sinc}(t)$ by the Riemann integral over $[-\pi,\pi]$ divided by $2\pi$. Indeed the absolute Riemann error is $O((1+|t|)/n)$, by the integrand derivative and the at most one mesh shift of the endpoints. For bounded $a,b$,
$$
 \sum_{j\in\mathbb Z}\operatorname{sinc}(a-j)\operatorname{sinc}(b-j)
 =\operatorname{sinc}(a-b).
$$
For the proof first sum $p_n(a-j)\overline{p_n(b-j)}$ over one centered period, obtaining $p_n(a-b)$ by Fourier orthogonality. Outside $|j|\le H$ the absolute tail is $O(1/H)$ for large $H$ uniformly for $n>2H$, by the preceding bound and Cauchy–Schwarz. Pass to the limit. This also proves the required square summability.

For each *deterministic* correct $d$, consider the virtual samples at address $a$ given by the actual $C_{a+d}$. They have residual delay $w=u-d$, $|w|\le1$, and phase intercept $\phi'=\phi+\omega d$. Use consecutive full inner blocks of an even size $m$ in the source register after omitting at least $\lceil\sqrt n\rceil+\lceil U\rceil+4m+10$ positions at both ends (omit just enough more for whole blocks). Predict zero on omissions. All samples and source lags below fit in the available registers, and any used virtual time or source position is at least $\sqrt n$ from the ends. Extend the *periodic virtual model* to all $n$ virtual ticks with independent noise for analysis.

Any fixed-size collection of interior source symbols and virtual samples has law within $o_n(1)$ total variation of that periodic model, uniformly in locations, correct $d$ and nuisance values. Discard duplicate variables first. In source-to-output covariance the entries agree to $o_n(1)$: on $|t|\le n-\sqrt n$ use compact convergence on each fixed compact and the two tail bounds elsewhere. Output-to-output covariance agrees exactly with periodic for independent exterior by the identity just proved; for zero exterior each missing row tail has squared norm $O(n^{-1/2})$, so the covariance error is $O(n^{-1/2})$ entrywise. All these centered proper Gaussian covariances have eigenvalues between positive constants. Indeed the noiseless map has norm at most $g_{\max}$ by orthonormal rows on the full line or period followed possibly by restriction, and a linear functional with coefficients $(z,y)$ on the selected sources and measurements has variance
$\|P^*z+V^*y\|^2+s\|y\|^2$
for the source selector $P$ and noiseless measurement map $V$. Use $\|z\|\le\|P^*z+V^*y\|+g_{\max}\|y\|$. Whiten by one covariance and diagonalize: for relative eigenvalues $\lambda_i$ the Gaussian KL is $\sum_i(\lambda_i-1-\log\lambda_i)$ by integrating the densities. Thus vanishing Frobenius error implies vanishing total variation by W3. This comparison precedes ADC, table lookups and all decisions. Normalized energies used below have bounded second moments in all three models by Gaussian fourth moments, $|M_\Delta(t)|\le |t|+\Delta$ per real axis and the contraction bounds. Hence truncation transfers the expectations too.

#### Sparse internal phase and delay measurements

Number the interior blocks consecutively. On each reserved block in (13e) and its two source neighbors on either side (two **symbols** suffice), add the complex source quadrant labels to the archive. These labels are known even at ADC. Their total cost is $o(n)$ for fixed $m$. Here **every** interior block, reserved or not, is also coded by W4. For each target block choose one of its $\lfloor\sqrt q\rfloor$ disjoint reference triples uniformly with independent public randomness, $q$ the number of whole blocks. Use the same choices on full read. Estimates need not be independent between blocks or independent of the target.

At reference block start $a_0$ put $t=a_0+j$, $0\le j<m$. Write $A_i^\circ$ for the conditional mean of $X_i$ in its quadrant and $\zeta=E|A_i^\circ|^2>0$. For $r=-1,0,1,2$ use
$$
 V_{j,r}=\overline{A^\circ_{t-r}}\,M_\Delta(C_{t+d})/\zeta .
$$
For any fixed deterministic weights $|\gamma_j|\le1$, in the periodic virtual model
$$
 \left|\frac1m\sum_j\gamma_j
 \left(V_{j,r}-g e^{i(\phi'+\omega t)}p_n(r-w)\right)\right|
 \le C(r_\Delta+y)
 \tag{13ab}
$$
except with probability $Ce^{-cmy^2}$, $0<y<y_0$. Throughout this argument $r_\Delta=o(d_\Delta)$ collects Q5 remainders and is zero at analog. We may replace $p_n$ here by $\operatorname{sinc}$ up to $o_n(1)$. Also $m^{-1}\sum|V_{j,r}|\le C$ outside probability $Ce^{-cm}$ by the raw energy bound.

For (13ab) first replace the raw samples by their conditional means given $X$ **before rounding**. The stated subtrahend is then the expectation by quadrant orthogonality. The unnormalized scalar sum is a bilinear form between the quadrant sequence and $X$ with matrix norm $O(1)$ and squared Frobenius norm $O(m)$ by the two row selectors and unitarity. The two sequences are dependent. For each real or imaginary part, group the two axes of each source site together. The centered same-site terms are independent with small-argument log moment generating function bounded by $Cz^2$ times the sum of squared diagonal block norms, by W4 step 1. Split different-site terms by the fair subset of Q5 step 1, now a coin **per site**. Conditional on the quadrant values on one side, the source entries on the other are independent centered Gaussians. Integrating those, then using the auxiliary Gaussian calculation of Q5 for the remaining independent bounded quadrant axes, gives the same $Cmz^2$ bound for small $z$. For the actual raw values add the conditional rounding bias and the centered conditional residual exactly as in Q5 steps 2–3, with the raw row selector in place of $T$ and the bounded weighted quadrant vector of norm $O(\sqrt m)$. Markov's inequality gives (13ab). The proof also works for any fixed integer lag within the source register in the periodic model and any interval of comparable length. No white rounding-error hypothesis has been used.

Here is an explicit two-resolution fit. Distances of carrier frequencies are circular modulo $2\pi$.

1. Maximize the modulus of the average demodulated by $e^{-i\theta j}$ over $r=-1,0,1$ and a circular grid of spacing at most $c_0/m$ and at least $c_0/(2m)$. The nearest lag has sinc at least $2/\pi$, whereas $|r-w|\ge3/4$ gives magnitude at most $4/(3\pi)$. Also the modulus of $m^{-1}\sum_j e^{i\delta j}$ is uniformly below one for $|\delta|\ge1/(4m)$ on the circle, for all large $m$. For $m|\delta|$ in a compact subinterval of $(0,\infty)$ this follows by uniform Riemann convergence to $\left|\int_0^1 e^{i m\delta t}dt\right|<1$; above a large constant use $\pi/(m|\delta|)$. Compare with the *best* lag at a closest frequency, where the modulus is at least $1-c_0$. Choose $c_0$ small, then a fixed small tolerance in (13ab) and small enough mesh. A union over $O(m)$ weights costs $Ce^{-cm}$. Except there the chosen lag has $|r-w|<3/4$ and the frequency error is below $1/(4m)$.
2. At the chosen frequency demodulate the first and second halves separately. In the ideal sinc formula the two half means are bounded away from zero and their phase quotient is $e^{i(\omega-\theta)m/2}$. Use the principal phase difference divided by $m/2$ to correct $\theta$. Apply (13ab) to all coarse candidates in the good window, only a **constant** number, using both half masks. The corrected slope has error at most $C(y+r_\Delta+o_n(1))/m$ outside probability $Ce^{-cmy^2}$, since the true phase difference has magnitude at most $1/8$. This is where searching the whole grid at *fine* stochastic accuracy could have inserted a false logarithm.
3. Take the whole demodulated averages at this refined slope for the chosen lag and the next one. Compare to demodulation at the true slope using the bound on $m^{-1}\sum |V_{j,r}|$ and $|e^{ix}-1|\le |x|$, then apply (13ab) at that true slope. The ideal ratio next/current, for $z=r-w$, is
$$
 \frac{\operatorname{sinc}(z+1)}{\operatorname{sinc}(z)}
 =-\frac z{1+z},\qquad z=-\frac{\text{ratio}}{1+\text{ratio}}.
$$
Use its real part for inversion of noisy data. Both denominators are bounded away from zero on the good interval at small error. Recover the gain from the current modulus divided by the positive sinc at the estimated argument, and the starting phasor by normalization. Clip $w,g$ to the allowed ranges, use bounded defaults on singular computations, and keep phasors unit. The maps on a fixed small tube of the good interval are Lipschitz by the displayed formulas. Errors in all three estimates are $O(y+r_\Delta+o_n(1))$ with the same tails.

Take the first two start phasors times the conjugate of the third. Equation (13e) extrapolates the phase to the target start exactly at truth, since $j+2j-3j=0$ in **block** steps. Use just the first fitted slope across the target and an $m$-tick halo on each side, and its gain and delay. The fitted phase diagonal $\widehat D$ on this halo-inclusive interval differs in norm from the true one by at most $C(y+r_\Delta+o_n(1))$ with the stated tails. No slope error is multiplied by the distance to the reference triple.

#### Inverting only the local halo

Let $P$ select the target $m$ rows and $S$ be the diagonal mask of those rows and the two halos. Let $D$ denote the virtual carrier diagonal and $C'$ the virtual observations. Decode with
$$
 B=\widehat g^{-1} P U_n(\widehat w)^* S\widehat D^* M_\Delta(C').
 \tag{13ac}
$$
Only the $3m$ masked observations are required besides the $3m$ reference probes. This same **periodic** inverse is used for all three conventions. There is no restoration noise in (13ac).

First work at true parameters in the periodic model and remove $S$. With $A=E[X|Q_\Delta X]$ or $A=X$ in analog, W4's six moments on $PX,PA,B$ meet (13x) to $O(r_\Delta+y)$ with the Q5 tails, except that the side energy needs only the **upper** bound. Indeed $T=g^{-1}P U_n(w)^*D^*$ has $gTDU_n(w)=P$. Removing synthesis in Q5 changes none of the cross-moment arguments. The side energy expectation is
$1+(s+d_\Delta)/g^2+o(d_\Delta)\le1+s+d_\Delta+o(d_\Delta)$
with the same concentration. For the omitted part,
$$
 \|P U_n(w)^*(I-S)\|_F^2\le C m\sum_{j\ge m-1}(1+j)^{-2}\le C'
$$
by the circular tail bound. Thus with the same tails its applied norm divided by $\sqrt m$ is at most $C(m^{-1/2}+y)$. To see this, the independent centered raw midpoints obey the linear subgaussian bound of Q5. The auxiliary Gaussian integral there gives $E\exp(c\|L M_\Delta(C')\|^2)\le C$ for this omitted map including the phase and gain, because its squared singular values sum to $O(1)$ and its norm is bounded. Finally restoring the mask and using fitted rather than true parameters costs $C(r_\Delta+y+o_n(1))$ in normalized norm, by the $\pi$ Lipschitz bound, the gain floor, the phase estimate and the $O(\sqrt m)$ raw halo norm outside probability $Ce^{-cm}$. No operator acting on a data-dependent vector of length $n$ has been bounded by a fixed-entry rounding estimate.

By Cauchy–Schwarz the six moments thus meet the one-sided specification to width $C(m^{-1/2}+r_\Delta+y+o_n(1))$. At all parameter defaults, normalized squared norms still have bounded second moments by the halo bound. For the other observation conventions transfer the conclusions for the **masked** algorithm by the finite interior comparison. The hypothetical full-period vector was only a proof device.

#### Spherical coding and repair despite shared supports

Use W4 with nominal moments (13x), spherical tables and random labels independent of every calibration tape and observation. Only a lower bound on the selected cosine with $B$ is needed: its numerator has the nominal positive limit to the indicated precision by W4 steps 2–3, and we have the required upper bound on the denominator. The actual norm of $B$ is also bounded below on the good event by its cross moment with $PX$. In the recovered quadratic risk the coefficient of the side energy is $(f/d_{\mathrm{W4}}-\lambda\theta)^2\ge0$, where $d_{\mathrm{W4}}$ denotes W4's nominal side energy. Thus its upper bound suffices there too. In particular, writing $D_*$ for (6) at the nominal moments and $R'$, and $L_b$ for the normalized squared loss on one block **if the selected codeword is returned**, we have
$$
 E(L_b-D_*)_+\le C(m^{-1/2}+r_\Delta)+o_n(1).
$$
This follows by integrating the moment and sphere tails, using the bounded second moments on the large-deviation event. Equation (8) holds above a shift $C(m^{-1/2}+r_\Delta)+o_n(1)$ in its per-row threshold, with an additional $o_n(1)$ in probability allowed from the interior comparison. For label rate $R'+z$, take $z$ greater than four times this width. Then the local label error is at most $Ce^{-cmz^2}+o_n(1)$. Moreover the expected **within-label log rank** is $\le C\sqrt m+o_n(1)$, not $m$ times a fixed tolerance: use W4's conditional Jensen bound $\log2+E(\log D_{\mathrm{rank}}-m(R'+z))_+$ and integrate the shifted (8), with the deterministic $O(m)$ truncation. The constants in the length errors may depend on $m$.

For full repair we justify concentration of the mean log rank. Fix a correct integer $d$ before looking at any data. A block log rank uses its own spherical and first-label tables, its independently chosen triple, and a footprint of $O(m)$ source and virtual observations in four bounded neighborhoods. It does **not** use the tuple hash. For two independent uniform block numbers the probability that any two neighborhoods across footprints are within wrapped distance $H$ is $O_m((1+H)/\sqrt q)$. For two targets this follows by uniformity; for a triple versus any given neighborhood condition on the other footprint's layout and use that its own $\lfloor\sqrt q\rfloor$ possible triples are disjoint, so at most $O_m(1+H)$ choices approach that neighborhood. Include the event of equal targets. For separated footprints in the periodic model the cross covariance is entrywise $O(1/H)$ by the kernel bound and independence of each separate input or output sequence. Both single-footprint covariances have the lower eigenvalue bound already shown. The same Gaussian KL argument compares the joint law to the product within $o_{H\to\infty}(1)$ at fixed $m$; use the two-footprint interior comparison for the other models. Conditional here means given only the **layouts**, never the reference labels. The layouts and private block tables of distinct blocks are independent. Since log ranks are bounded by $O(m)$, the second moment of their average differs from the square of its expectation by $o(1)$, first $n\to\infty$, then $H\to\infty$. This argument allows arbitrarily many uses of a single measured tick across questions. W4's deterministic rank-list count and independent tuple hash now give full recovery except with probability $o_n(1)$.

Use $z$ a sufficiently small fixed multiple of $\eta h_*$ and $R'=R-2z$, and let $m$ be an even rounding up of a sufficiently large fixed multiple of $m_*$. The nominal risk is $b+C_Q\Delta^2+O(z)+o(d_\Delta)$ by G2s. The width, repair rate and recovered excess bounds can be made smaller than any prescribed small multiple of $\eta h_*$ as needed; the local label failure contributes $Ce^{-cmz^2}+o_n(1)$ to expected risk by Cauchy–Schwarz with a possibly smaller $c$.

If an initial selector is used, there are at most **three** correct integers for a given $u$. Apply all estimates to each of their deterministic virtual problems, with the same archive, and sum only the **positive excesses** and failure probabilities. In particular the recovered baseline $D_*$ is paid once. On the event of an incorrect selector the mean loss over *all questions* is bounded by a constant times
$$
 1+\|X\|^2/n+\|M_\Delta(C)\|^2/n .
$$
Indeed each codeword norm is bounded in normalized units even on default, and each raw tick occurs in at most three translated target-plus-halo intervals for a common $d$; reference values enter only through clipped parameters. This bound has bounded second moment uniformly, so the extra risk is $O(h_*^4)+o_n(1)$. Choose the constants above with room for these factors. The two caps and the rate now follow. This proof did not condition on the selector's correctness.

At zero nuisance the channel is exactly W with one chip, and Q1 applies at the enlarged cutoff. These give both lower bounds. At full read take both tolerances equal, first just above the asserted ADC cost by an arbitrary fixed relative margin, then send the margin to zero; analog uses arbitrarily small tolerances. This proves G10 and the stated selector extension. $\square$
