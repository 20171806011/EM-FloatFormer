## M3. Hardware deconfounding and overlapping sources

### H1. Keep the conjugate image

Use the channel $y=h*(\alpha x+\beta\bar x)+w$, with constant complex $\alpha,\beta$, $|\alpha|>|\beta|$, and independent additive noise. Reverse order of imbalance and filtering is allowed by reversing the factors below. We give two precise population interpretations:

1. A periodic length-$F$ complex record with circular convolution and translation-invariant noise moments through the required order. Its unitary DFT is $X_f=F^{-1/2}\sum_n x_n e^{-ifn}$ at $f=2\pi j/F$; the filter multiplier is the **unnormalized** transform of $h$. Population averages are over aligned independent realizations, not the DFT values of one realization taken as expectations.
2. Jointly measurable continuous-time signal and noise processes with uniformly bounded fourth absolute moments, a filter given by a finite complex Borel measure (including absolutely integrable kernels), and the cyclic lag assumptions below. Frequencies here are radians per second. Frequency cycles in the periodic case are taken modulo $2\pi$.

Use the augmented pair $Z_f=(X_f,\overline{X_{-f}})^\top$, which is the transform of $(x,\bar x)^\top$. At each frequency the transfer is
$$
A_f=D_f M,\quad D_f=\operatorname{diag}(H(f),\overline{H(-f)}),\qquad
M=\begin{pmatrix}\alpha&\beta\\\bar\beta&\bar\alpha\end{pmatrix}. \tag{22}
$$
For the finite model this follows by substitution and periodic index shift. The pair is not two independent physical receivers. Use non-self-mirror representatives for any separation claim requiring two independent complex coordinates.

Let $C_{ac}=E[Z_aZ_c^*]$ after centering. Define the $4$-by-$4$ matrix
$$
K_{ab|cd}[(i,j),(k,l)]={\mathrm{cum}}(Z_{a,i},Z_{b,j},\bar Z_{c,k},\bar Z_{d,l}).
$$
The fourth cumulant of four centered, possibly complex variables is the fourth product moment minus the three products of the two pair moments over all pairings. There is **no automatic conjugation** inside this definition. It is multilinear. Terms involving independent groups vanish: a singleton factors with mean zero, while a two-two split cancels exactly the corresponding pair product. This proves additivity for independent sources, including independent device noise. A jointly Gaussian vector has zero such fourth cumulant: expanding $\exp(t^\top\Sigma t/2)$ to degree four in the real Gaussian moment generating function supplies just those three pairings (the moment formula itself follows by completing the square, with singular cases by a linear image). Complex linearity extends the result.

Use nonzero cycles $a-c\ne0$ for $C$ and $a+b-c-d\ne0$ for $K$, unless noise terms are known and subtracted or, for order four, Gaussian. With translation-invariant moments a time shift by one sample multiplies a noise entry by the unit phasor of the negative cycle, so it is zero if that phase is not one. All stationarity statements here include the augmented moments being used. For instance independent real signs multiplied by $e^{i\theta n}$ have ordinary white covariance but periodic or quasiperiodic pseudo-variance $e^{2i\theta n}$. A PSD alone is insufficient. Colored **second-order** stationarity alone does not eliminate non-Gaussian fourth cycles. In the allowed cases the observed matrices satisfy
$$
\widetilde C_{ac}=A_a C_{ac} A_c^*,\qquad
\widetilde K_{ab|cd}=(A_a\otimes A_b)K_{ab|cd}(A_c\otimes A_d)^*. \tag{23}
$$
The first is a spectral form of cyclic autocorrelation (CAF): expanding the DFT pair and setting the first time equal to the second plus lag gives the lag Fourier transform of the time-harmonic covariance, with cycle $a-c$. The second is the corresponding fourth-order lifted relation.

**Continuous version and proof.** Work directly with $(x(t),\overline{x(t)})^\top$, not random Fourier values of an infinite stationary waveform. For $p=2,4$ let $\epsilon_j=+1$ in unconjugated slots and $-1$ in conjugated slots, and $\xi=\sum\epsilon_j f_j$. Assume existence of the time means over $[-T,T]$, $T\to\infty$, of the corresponding joint cumulants at times $(t+\ell_1,\ldots,t+\ell_{p-1},t)$ multiplied by $e^{-i\xi t}$, for all needed lags, as measurable functions $c^\xi(\ell)$. Assume these are absolutely integrable in the $p-1$ lags componentwise. Define the spectral entry by integrating $c^\xi(\ell)e^{-i\sum_{j<p}\epsilon_j f_j\ell_j}$. For discrete infinite streams use integer time averages and absolutely summable lag sequences instead. Stationary noise cumulants have zero mean at nonzero cycle by integration of the oscillation. In convolution introduce delays $d_j$ in the slots. Shifting $t$ by $d_p$ changes the mean over a bounded interval at its ends by $o(1)$ for each fixed delay and gives $e^{-i\xi d_p}$; the input lags are $\ell_j-d_j+d_p$. Bounded moments and absolutely integrable filters justify taking the time mean through the delay integrals by domination; lag integrability and translation invariance of its integral justify the next interchange. The transformed lag factor combines with the last phase to give $\prod_j e^{-i\epsilon_j f_j d_j}$. Integrating the filters now gives $A_{f_j}$ on positive slots, $\bar A_{f_j}$ on negative ones, exactly (23). This proves the same algebra for the continuous spectra under explicit hypotheses; it does not identify the finite-block periodogram with a consistent estimator. $\square$

### H2. Loop and tensor invariants

**Theorem H.** Assume each needed $A_f$ is invertible and use only the noise-clean matrices just specified. For available edges with the indicated inverses define
$$
L=C_{ab} C_{cb}^{-1} C_{cd} C_{ad}^{-1},\qquad
J=K_{ab|cd}\,(C_{ac}\otimes C_{bd})^{-1}. \tag{24}
$$
Then the characteristic coefficients, in particular normalized traces, of $L$ and $J$ are independent of the imbalance and the filter, with **no slowly varying approximation**. A fourth-only loop is obtained by using four pair-vertices and their $K$ blocks in place of $C$ in $L$ if those denominators are invertible. Inverses need not exist for every signal.

**Proof.** In (23) every adjacent endpoint cancels its inverse. Thus $\widetilde L=A_a L A_a^{-1}$ and $\widetilde J=(A_a\otimes A_b)J(A_a\otimes A_b)^{-1}$. Apply multiplicativity of determinant to the characteristic polynomial; trace invariance also follows by swapping the two factors in a trace. The fourth-only proof substitutes $A_a\otimes A_b$ at each pair-vertex. This accommodates any invertible per-frequency linear change of augmented coordinates, including the reversed order $M D_f$. Phase, gain and a common delay act in this manner too. A CFO generally moves the frequency labels, possibly differently in the image channel; use registered labels. No blind CFO alignment follows. The invariants are nonconstant: for CAF edges proportional to identity, changing just the nonzero scalar on edge $ab$ changes $\operatorname{tr}L$. Such edges are realizable by enlarging the diagonal covariance blocks until positive definite (the realization argument in M3-I below also applies). $\square$

These are **partial invariants**: equal traces need not mean the same protocol. The positive claim is that changes in the stated hardware alone cannot move their population values, not that a black-box classifier cannot use source power, capture provenance or other hardware-correlated inputs. The framework of [spectral correlation](https://www.sciencedirect.com/science/article/pii/0165168486900927) is background; the cancellation and hypotheses used here are given explicitly.

### H3. Conditioning, leakage and impossibility

Let $h_-,h_+$ bound the minimum and maximum magnitudes of both filter legs at the used frequencies, and put
$$
m=h_-(|\alpha|-|\beta|),\qquad M_+=h_+(|\alpha|+|\beta|).
$$
The imbalance singular values are $|\alpha|\pm|\beta|$, by taking eigenvalues of $M^*M$ (diagonal $|\alpha|^2+|\beta|^2$ and off-diagonal modulus $2|\alpha\beta|$). Thus $\sigma_{\min}(A_f)\ge m$ and $\|A_f\|\le M_+$. Transforming an edge multiplies its least singular value by at least $m^2$ and for a square fourth block by at least $m^4$, since $\|Av\|\ge \sigma_{\min}(A)\|v\|$ and Kronecker singular values multiply (tensor the two orthonormal singular bases). There is no assertion of equality when the worst directions differ.

**Explicit error calculus.** Use spectral norm for matrices. Assign to a true input factor its norm bound $b_j$ and error $e_j$. For an inverse with true minimum singular value $s_j>e_j$ use
$$
b'_j=1/s_j,\qquad e'_j=e_j/[s_j(s_j-e_j)].
$$
Indeed the perturbed norm below is at least $s_j-e_j$ on unit vectors, and the difference of inverses is $-A^{-1}(\widehat A-A)\widehat A^{-1}$. A product, including a tensor product, has norm bound $\prod b_j$ and error at most
$$
\prod_j (b_j+e_j)-\prod_j b_j. \tag{25}
$$
Expand by multilinearity, removing the term with no error. For a sum add the bounds. Normalized trace error is at most the resulting operator error since each diagonal element is bounded by the norm. Equations (22)–(25) are an explicit bound even when the signal matrices are nonnormal. If $|H'|\le L_H$ on intervals of bin radius $\delta_f$, holding slots at their central transfer changes each transfer by at most $(|\alpha|+|\beta|)L_H\delta_f$ by integration. For a weighted average of nearby entries with nonnegative weights summing to one and input block norms $\le B$, (25) thus gives transfer-only error
$B[(M_++(|\alpha|+|\beta|)L_H\delta_f)^p-M_+^p]$ for order $p$. This compares to the *same averaged input* with central transfer, not to an arbitrary point spectrum. Window leakage, source variation, and estimated noise subtraction require separate errors.

**Two-sided information boundary.** Invertibility on the measured frequencies is necessary and sufficient for information preservation on **unrestricted pointwise augmented amplitudes** (finite or independently specified spectral nodes) by the noiseless linear front end, not for every individual feature to exist. Sufficiency is matrix inversion. If a leg has a kernel choose two different inputs differing along it; for non-self-mirror frequencies extend the opposite bin by conjugate swapping. For example at $\alpha=\beta=1$ an imaginary-valued waveform vanishes. When $H$ nulls a needed leg $e_j$ with nonsingular $M$, the hidden direction is $M^{-1}e_j$ for $D M$ but $e_j$ for $M D$, where $D$ is the diagonal transfer in (22). For example with $\alpha=1,\beta=1/2,D=\operatorname{diag}(0,1)$, $DM e_1=(0,1/2)^t$, not zero; $MDM^{-1}e_1=(-1/3,-2/3)^t$ is not zero either. Modulate a hidden amplitude by a shared centered scalar also present in a visible bin to change a cyclic covariance with no observed change, or simply vary its law. If $H$ nulls the entire occupied support of the waveform **entering the filter**, including any image support, the whole signal is hidden. Losing a single edge does **not** prove that every other statistic fails.

For contrast, on a continuous $L^2$ frequency band with bounded measurable multiplier the a.e. notion is different. With nonsingular imbalance, injectivity holds exactly when both scalar transfer legs are nonzero almost everywhere: divide pointwise on that set; if one leg vanishes on a set of positive measure, take a finite-measure positive subset, put its indicator in the null leg and apply $M^{-1}$ (swap the order for reversed hardware). One uses a half-band of independent augmented coordinates with the reflected partner defined by conjugate swap. A bounded inverse on the range requires and suffices that the essential infimum of both leg magnitudes be positive. Sufficiency follows from the pointwise bound; if the essential infimum is zero, the same normalized indicator construction on sets where one leg has modulus below $1/j$ gives unit inputs with output norm tending to zero, up to fixed nonsingular constant factors. Isolated zeros alone need not destroy $L^2$ injectivity.

The conditioning loss is necessary, not just an artifact of (25). In an independent variance-$\sigma^2$ proper Gaussian measurement of a deterministic vector compare zero and a unit right singular vector of the weakest transfer. With $q$ replicas the equal-prior Gaussian test error is $\Phi(-\sqrt q\,\sigma_{\min}/(\sqrt2\,\sigma))$ by the projection proof in G3. Thus resolving this contrast at any fixed error strictly between zero and $1/2$ needs and suffices with order $\sigma^2/\sigma_{\min}^2$ as $\sigma_{\min}\to0$. Taking constant $H$ or a scalar attenuator shows the two factors in $m$ can each be sharp. This is not an assertion that every normalized trace has minimax condition number $m^{-4}$.

Even at $m>0$, an arbitrary source cannot be separated from its device as an absolute law: for an invertible smooth response $D$ preserving the admissible source and filter classes (e.g. a nonzero constant or a time shift with admissible inverse), $X'=D X,H'=H/D$ at $\beta=0$ gives identical data. With imbalance, moving an invertible constant widely-linear map between a compatible source class and its front end gives the analogous ambiguity (take one candidate device to be identity). An uncalibrated stationary Gaussian source component can also be reassigned to an unknown colored Gaussian noise floor with the same sum covariance. Thus an absolute protocol label varying within such a fiber has no uniformly correct decoder. These are law-level counterexamples; moment equality alone would not prove that stronger claim. $\square$
