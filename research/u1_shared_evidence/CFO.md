# Frequency uncertainty, pilot placement and alias risk

Write $\omega=\omega_{\max}>0$, $\chi(u)=\sin(\omega u)/(\omega u)$, with $\chi(0)=1$. The $k$ independent pilot observations $Y_l$ have means $\sqrt{\Gamma_l}\exp(i(\Theta+t_l\Omega))$. All active windows and pilots below have positive finite energy. Zero-energy pilot times can be deleted. A zero-energy target has zero gain. In the binary lattice below, also delete every other zero-energy business window. We assume independent fair binary signs in Model B.

Use $u_j$ for the posterior mean of $e^{i\Phi_j}$ in A and of the sign $S_j$ in B. Full-information expected utility in A is $\mathbb E|u_j|$. Full-information improvement in error probability over a fair choice in B is $\delta_j\mathbb E|u_j|/2$. Thus blindness means $u_j=0$ almost surely, equivalently zero gain at every cache budget. In the formulas with phase alignment, angles are modulo $2\pi$.

## Continuous local phases

For $y_l=r_l e^{i\beta_l}$, set $c_l=2\sqrt{\Gamma_l}r_l$. Let brackets denote the independent prior average over $(\theta,v)=(\Theta,\Omega)$. Write

$$
 P_j(y)=\frac{\langle e^{-i(\theta+\tau_jv)}
           \exp(\sum_l c_l\cos(\beta_l-\theta-t_lv))\rangle}
                 {\langle\exp(\sum_l c_l\cos(\beta_l-\theta-t_lv))\rangle}.
$$

Each business observation is circular after marginalizing its independent local phase. The whole vector of business observations is independent of the pilot data and of $(\Theta,\Omega)$. Conditional on $(\Theta,\Omega)$, the posterior of a private local phase is von Mises. Consequently, with $h(s)=I_1(s)/I_0(s)$,

$$
 u_j=e^{i\arg Z_j}h(2\sqrt{\gamma_j}|Z_j|)P_j(Y).
$$

For one pilot at $t_1=0$, $P_j=e^{-i\arg Y_1}h(c_1)\chi(\tau_j)$. The signed first harmonic has exactly the frequency multiplier $\chi(\tau_j)$; its optimized utility has multiplier $|\chi(\tau_j)|$. Thus the first zero is at $\omega\tau_j=\pi$, every positive integer multiple of $\pi$ is blind, and every noninteger multiple is visible, including those above the first zero.

For several pilots, expand each likelihood by the absolutely convergent Fourier–Bessel series of $e^{c\cos x}$. In the numerator of $P_j$, choose the terms $I_{|n_l|}(c_l)e^{-in_l\beta_l}e^{in_l(\theta+t_lv)}$. The Haar average retains exactly $\sum_l n_l=1$. Its integrated coefficient is

$$
 \left(\prod_l I_{|n_l|}(c_l)\right)
        \chi\left(\tau_j-\sum_l n_lt_l\right).
$$

At positive observed radii, every Bessel factor is strictly positive. Distinct multi-indices are orthogonal as functions of the pilot observation angles. The strictly positive observation density gives the following exact criterion, with $\operatorname{span}_{\mathbb Z}$ denoting integer linear combinations:

$$
 L_A=\operatorname{span}_{\mathbb Z}\{t_l-t_1\},\qquad
 j\text{ blind in A}\quad\Longleftrightarrow\quad
 (\tau_j-t_1)+L_A\ \subset\ (\pi/\omega)(\mathbb Z\setminus\{0\}).
$$

For two pilots at $0,d>0$, set $p=\omega\tau_j/\pi,\ h_d=\omega d/\pi$. Blindness requires all of $p-qh_d,\ q\in\mathbb Z$, to be nonzero integers. Equivalently $p,h_d\in\mathbb Z$ and $p\notin h_d\mathbb Z$. Thus $h_d\notin\mathbb Z$ or $h_d=1$ covers every time. With $h_d=2$, a target at $d/2$ is exactly blind even for noiseless pilots of arbitrary energy.

## Binary local polarities

Expand also each business likelihood in the observation angle $\arg Z_i$. Its order $v_i$ contributes the factor $S_i^{v_i}$. In the numerator for $u_j$, averaging over the independent signs retains odd $v_j$ and even $v_i$ for $i\ne j$. Pilot orders $n_l$ are arbitrary subject to $\sum_l n_l+\sum_i v_i=0$, from the Haar integral. The product of the positive radial Bessel factors is multiplied by $\chi(\sum_l n_lt_l+\sum_i v_i\tau_i)$. Again each multi-index labels a distinct observation-angle mode. With $x_i=\tau_i-t_1$, the frequencies present form exactly the following coset:

$$
 L_B=\operatorname{span}_{\mathbb Z}\big(\{t_l-t_1\}_l\cup\{2x_i\}_i\big),
 \qquad
 j\text{ blind in B}\quad\Longleftrightarrow\quad
 x_j+L_B\ \subset\ (\pi/\omega)(\mathbb Z\setminus\{0\}).
$$

Indeed choose $v_j=1+2z_j$, $v_i=2z_i$ for $i\ne j$, and eliminate $n_1$ with the zero-order condition. No signed coefficient can cancel a different Fourier mode. With one pilot at 0, set $p_i=\omega\tau_i/\pi$. The criterion reduces to $p_j\in\mathbb Z$, every $2p_i\in\mathbb Z$, and $p_j\notin\gcd_i(2p_i)\mathbb Z$. For just one business window, all the odd harmonics $\chi((2s+1)\tau_j)$ enter. With several, frequencies from other business windows can restore a missing first harmonic.

For example, take $\tau_2=2\tau_1,\ \omega\tau_1=\pi$. Both isolated first harmonics vanish. Target 1 is blind and target 2 is visible, since

$$
 \mathbb E[S_2 Z_2\overline{Z_1}^{\,2}Y_1]
          =\sqrt{\gamma_2}\,\gamma_1\sqrt{\Gamma_1}>0.
$$

In that monomial the orders sum to zero, the frequency cancels, and proper complex Gaussian noise has vanishing analytic moments of positive order. This example rules out a universal coordinatewise sinc factor for B.

## Simultaneous positive gains and the number of pilots

In A let $X_j=\operatorname{Re}u_j$; in B let $X_j=u_j$. On flipping any observation $Z_i\mapsto-Z_i$, the observation law is invariant, $X_i$ changes sign, and the other $X_j$'s are unchanged. This follows by shifting $\Phi_i$ by $\pi$. For visible targets the real-analytic posterior numerator of $X_j$ is nonzero on a set of positive measure (in A the private observation angle is uniform). Its zero set has Lebesgue measure zero. Conditional on the vector of absolute values, the signs of the $s$ visible targets are independent fair signs. The one-bit encoder $\operatorname{sgn}(\sum_{i\ {\rm visible}}\operatorname{sgn}X_i)$, with a fixed tie convention, makes a common binary choice for all targets. Use actions $0,\pi$ in A. For each visible $j$ its expected signed alignment or sign correlation is

$$
 c_s\mathbb E|X_j|,\qquad
 c_s=2^{-(s-1)}\binom{s-1}{\lfloor(s-1)/2\rfloor}>0.
$$

To see this, condition on all other signs. A sign is pivotal when their sum is 0 for odd $s$, or when their sum equals one specified sign for even $s$. In B multiply the displayed gain by $\delta_j/2$. In A the cost of using real binary actions is explicitly included in $\mathbb E|\operatorname{Re}u_j|$. Hence exact posterior observability is equivalent to simultaneous strict positivity with any $b\ge1$ and a finite list of queries. A zero-bit cache always gives zero. At fixed $b$ a positive lower bound uniform in growing $m$ is impossible even with perfect observations: independence, the entropy budget and Pinsker give the equal-weight mean signed alignment or sign correlation at most $\sqrt{2b\log(2)/m}$. Indeed for each bit cell each optimized payoff is bounded by twice the total variation from the prior, and $\sum_j I(\Phi_j;B)\le H(B)$.

* For a mandatory first pilot at zero, $k_{\min}=1$ when the one-pilot test passes for every positive-energy target, and $k_{\min}=2$ otherwise, provided a second time is free on a nontrivial interval. Any positive energy split and $\omega d/\pi\notin\mathbb Z$ work in both models. With no pilots, the common transformation $\Theta\mapsto\Theta+\pi,\ \Phi_i\mapsto\Phi_i+\pi$ leaves all observations unchanged and reverses the desired sign or real alignment.
* When even the first time may be freely placed, a generic single pilot avoids the countable union of sinc zeros for any prescribed finite target list. Thus $k_{\min}=1$ for this interpretation. For a continuum of possible target times over the closed horizon $[0,T]$ in A, one freely placed pilot gives positive per-target full-information gain throughout the horizon exactly when $T<2\pi/\omega$. The largest zero-free sinc interval is the open central interval of that length. Centering the time at $T/2$ attains this coverage criterion. For two pilots whose coset test passes at every time, the map $\tau\mapsto\mathbb E|P_\tau(Y)|$ is continuous by dominated convergence, hence has a positive minimum on a compact horizon. With common private SNR $\gamma>0$, the full-information per-target gain is that map times $H(\gamma)$. For **a finite list of $s$ independent private states**, the simultaneous one-bit construction gives an additional factor $2c_s/\pi$ in A by the independent uniform private angle. This factor tends to zero as $s$ grows; compactness of the time domain alone supplies no fixed positive gain margin for a growing number of independently drawn private states.
* For exact recovery of the entire noiseless reference trajectory, aliases are shifts $\Delta$ satisfying $\Delta L_A\subset2\pi\mathbb Z$. If $L_A=d_*\mathbb Z$, its first positive alias is $Q=2\pi/d_*$. A prior of width $2\omega\le Q$ is a.e. unaliased, including equality up to its endpoints. A dense $L_A$ has no nonzero alias. Two close enough anchors suffice on a bounded band. With forced endpoints $0,T$ and $2\omega>2\pi/T$, a third time $c$ with $c/T$ irrational removes every exact alias. A rational $c/T=a/q$ in lowest terms raises the alias period to $2\pi q/T$ and also suffices whenever that covers the prior width. Thus coprime or noncommensurate schedules are possible designs for exact identification. Simultaneous positive routing can already hold in the presence of nonzero aliases.
* Fixing total energy changes finite-SNR magnitudes. It does not change the criteria as long as every counted anchor receives strictly positive energy. For the objective of strict positivity every successful placement and positive split attains it. A unique optimal geometry or split for a stronger objective requires specifying that objective (e.g. worst-target mean alignment versus weighted mean bit-error improvement), its action budget and allowed times.

## Exact irreducible alias loss and finite-energy pair bound

In A use $L=L_A$. In B use $L=L_B$, because an unknown sign lets a business-window axis be identified only modulo $\pi$. If the nonzero lattice is discrete $L=d_*\mathbb Z$, set $Q=2\pi/d_*$, $a=2\omega/Q=N+s$, $N=\lfloor a\rfloor,\ 0\le s<1$, and $z_j=Q(\tau_j-t_1)$. Define $D_0(z)=0,\ D_h(z)=|\sum_{n=0}^{h-1}e^{inz}|$ for integers $h\ge1$ and

$$
 F_j=\frac{(1-s)D_N(z_j)+sD_{N+1}(z_j)}{a}.
$$

For noiseless observations with unlimited memory, $F_j$ is the exact expected alignment in A and the exact sign correlation in B. For each CFO residue $v\bmod Q$, the prior gives equal posterior weight to the admissible shifts $v+nQ$ in its interval. To see the fiber directly, retain the first noiseless pilot phase $\Theta+t_1\Omega$ and all pilot phase differences; in B also double each business phase after subtracting that pilot phase. These differences specify the CFO modulo the displayed period, independently of the uniform first phase. In A the free private phases are uniform; in B each shift compensates business phases by sign flips of equal prior weight. The target phases among the possible worlds differ by $n z_j$. In B, $2(\tau_j-t_1)\in L_B$ gives $z_j\in\pi\mathbb Z$, hence every transformed sign is legal. The conditional modulus is $D_h/h$ when $h$ shifts fit. Over one fundamental period of length $Q$, the fiber cardinality is $N$ on length $Q(1-s)$ and $N+1$ on length $Qs$. Its probability density is $h/(2\omega)$; integration gives $F_j$. When $h=0$, the interval of empty fibers contributes zero.

Adding Gaussian noise and compressing the result are degradations of this oracle. The A alignment loss against perfect information is therefore at least $1-F_j$, and the residual B error probability above the good-window error is at least $\delta_j(1-F_j)/2$. These floors are strictly positive precisely when $a>1$ and $z_j\notin2\pi\mathbb Z$. Commensurate target times can be immune to a genuine frequency alias. For $L_A=\{0\}$ with one pilot the corresponding noiseless oracle gives $F_j=|\chi(\tau_j-t_1)|$. If $L$ is dense, the noiseless oracle identifies $\Omega$ and $F_j=1$.

Finite-energy pilots can also barely distinguish nearby folded trajectories. For any shift $0<\Delta<2\omega$, let $\ell=\min(\Delta,2\omega-\Delta)$ and

$$
 D^2=4\sum_l\Gamma_l\sin^2\big(\Delta(t_l-t_1)/2\big),\qquad
 e_\Delta=\Phi_{\rm N}(-D/\sqrt2)
$$

with $\Phi_{\rm N}$ the standard real normal cdf. Pair the intervals $[-\omega,-\omega+\ell]$ and its translate by $\Delta$. Their total prior mass is $\ell/\omega$. Transform each world in the first to the second by increasing $\Omega$ by $\Delta$, decreasing $\Theta$ by $t_1\Delta$, and decreasing each $\Phi_i$ by $(\tau_i-t_1)\Delta$. This measure-preserving pairing leaves all business means identical. It is always admissible in A; in B it is admissible if all private phase changes belong to $\pi\mathbb Z$. Reveal by oracle the unordered pair of possible worlds on these intervals and the exact world elsewhere. Each retained pair has equal prior, and the Bayes error of distinguishing the pilot vectors with proper unit-variance complex Gaussian noise is $e_\Delta$ (the projected real noise variance is $1/2$). For posterior binary branch weight $p$, convexity of the complex modulus on each side of $p=1/2$ gives

$$
 1-|p+(1-p)e^{iz}|
 \ \ge\ 2\min(p,1-p)(1-|\cos(z/2)|).
$$

Thus every cache and every A decoder has per-target alignment loss at least

$$
 \frac{\ell}{\omega}\,2e_\Delta
       \left(1-\left|\cos\left(\Delta(\tau_j-t_1)/2\right)\right|\right).
$$

In B, whenever the pairing is admissible and the target polarity flips, the residual error probability above $p_{g,j}$ is at least $(\ell/\omega)\delta_j e_\Delta$. This is a prior-integrated two-world lower bound with explicit interval mass and Gaussian testing error. The exact oracle formula can be stronger for multiple equal-likelihood aliases. A simple energy-only lower bound in B follows by revealing $\Omega,\Theta\bmod\pi$: the residual global sign has coherent pilot reliability $\operatorname{erf}\sqrt{\sum_l\Gamma_l}$, and the independent private hard-sign reliability is $\operatorname{erf}\sqrt{\gamma_j}$. Their product upper-bounds any sign correlation. In A, revealing $\Omega$ combines the pilots into a scalar pilot of energy $\sum_l\Gamma_l$; writing $H(g)=\mathbb E[h(2\sqrt g\,|\sqrt g+W|)]$, the full-observation alignment is at most $H(\sum_l\Gamma_l)H(\gamma_j)$. Together these estimates separate the effects of exact aliases, overlapping noisy likelihoods and a finite cache.
