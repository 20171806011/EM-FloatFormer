# Pass 4: finite blindness, the missing CFO profile and the phase of the alphabet

**Scope and verdict.** I reviewed the Pass 3 blind and two-scale extensions independently. The quadratic obstruction, four-symbol example, irrational stopping boundary, nonempty loss of an endpoint interval, uniform affinity, and both sides of the two-scale bound pass. No open archive or Theory B tail enters this assessment. Below are new calculations, including an exact answer to the intermediate-offset question in the three-time experiment: **there is a family of limits, not a single curve in $A$**. The extra coordinate is a phase on a logarithmic scale in $M$; two different limits already occur at $A=16$, and dense derivative jumps imply nonuniqueness at every finite positive budget. BL6 and CL1–CL7 below are independent extensions, not assumptions in my review. CL3 and the fixed-budget separation in CL4 require only CL1 and the preceding EQ results.

Reviewed snapshots (SHA-256 recorded at inspection; some stages are being edited independently):

| Source | SHA-256 |
|---|---|
| `stages/AUDIT_pass3_blind.md` | `16AF7CF3B80D976149BAEDFA3ED2794DCDB51FB1DE6B0A1F1FB7C7E564C278AD` |
| `stages/M1c_blind.md` (with BL4 and BL5) | `16A1820E5AC8239F2A68497E93D2AE4D85F570A09DDE6756084F9F6356981C33` |
| `stages/M3_quotient.md` (through EQ10) | `DAD27BBBB76AA94DAAF27AA31EFD7574A5E30D2783DCB4BC4F3411EA84C91B49` |
| `stages/AUDIT_pass2_circle.md` | `D0AC311A1429D797F83F9BD367948D8E7B8DF4A68D863CC566A34EF7CD2DB74B` |

## Checks against possible failure modes

* **BL4.** For fixed column signs the polytope in row law and tag weight really has linear absolute residuals, including zeros. At each vertex the row masses on its positive support sum to one. If the weight is interior, there must be as many additional independent tight column equations as positive masses. The transformed row norms are $\sqrt r,\sqrt{r+1},\ldots,\sqrt{r+1}$ and the determinant multiplier is $2^{r-1}$, not $2^r$. In particular $B_3=3,B_4=6$. The sign-chamber estimate is an **average over vertices** followed by choosing some vertex; it does not make the original weight rational off the equality face. The two absolute residuals are bounded separately by TV, so the factor in $(D'_q)^2/2$ is correct. In the four-symbol example the product mark mass is $6/25+4/25=2/5$ and all rows and columns have that conditional mass. After reweighting, the KL cost is exactly the binary KL. For the stopping counterexample it is the **strong** blindness class which cannot attain the entropy chord; the weak construction with irrational tag weights is a genuine finite lift. Both checks survive allowing arbitrary stochastic channels in the target-to-observations direction.
* **BL5.** The four vertices all have the same entropy, the mean imposes exactly $w_2+w_4=w_1+w_3=1/2$ and $\rho w_3=w_4$, and the sole strictly improved action is at vertex four. The rank argument does not differentiate the stochastic channel: it differentiates a formal matrix pencil and a local right null vector of it. The pivot extension requires no positivity or normalization near the chosen transcendental parameter. For finite ports, each positive slice can first discard null rows and columns. This is a compact-domain counterexample, not specifically a likelihood-diameter endpoint claim.
* **EQ9–EQ10.** The frequency perturbation enters the last group's normalized phase as $2\pi(\sqrt2 Q-P)$, with neither extra $M$ nor pilot power. Relative error in the angular affinity exponent is sufficient in the stated bounds. The Pell lower cut is a bound with squared affinity, not a sharp error exponent. In the local paired oracle the branch posterior uses the target observations; independence of that posterior and the maximal score is **not** needed. Replacing the payload posterior by a circle posterior inside the true conditional expectation uses the tower property before the codebook maximum. For $0\le W\le1$, $E[Wz(1-z)]\ge(EW-\Pr(\text{unpaired}))/4-E[1_{\rm paired}(z-1/2)^2]$ proves the proposed bound after the TV cut. In the no-CFO comparison, replacing each marginal with score oscillation $2/m$ avoids a false claim that the product laws are close in TV.
* **Pass 3 upper estimate.** In a tilted real row the log normalizer error is at most the unnormalized error since each normalizer is at least one. The two numerator errors cost at most twice that amount after division. Rotating the proxy row to the true frame costs at most the squared angular error divided by two plus the absolute imaginary score. The variance and tilt slack fit the stated $4\Lambda+3$ margin. Thus the signed two-scale comparison is valid, with an alphabet remainder, in the indicated windows. It alone does not fix a profile for bounded $A$.

## A stronger endpoint calculation

### BL6. A sharp dependence modulus for the lost endpoint

In BL5 fix any of the stated transcendental $\rho$, keep $s=s_{\max}$ exactly, and require only target blindness. For every $q$ there is a finite constant $C_{q,\rho}$ such that for every $d\ge2$ and every such panel with at most $q$ values per port, its **full-panel gross** risk gain satisfies
$$
 \Delta \le C_{q,\rho}(\delta_Y-s_{\max}). \tag{BL6}
$$
For $q\ge6$ this is sharp in order as the permitted excess decreases to zero, uniformly in $d$. The result is not a statement that a weakly blind reader must pay for every port on every path.

**Proof.** Fix any slice leaving two ports, write $P$ for their joint law, $Q=u\otimes v$ for the product of the actual marginals, $A,B$ for tags three and four, $C=A+B$, and $K=\rho A-B$. Assign arbitrary allowed tags at joint nulls. Conditional target blindness gives zero row and column sums of $P_{ij}K_{ij}$. Consider
$$
 E_K(u,v)=\sum_i u_i|(Kv)_i|+\sum_j v_j|(u^\top K)_j|.
$$
For any product laws of these sizes,
$$
 u^\top C v\le L_{q,\rho}E_K(u,v).
$$
Indeed subdivide each simplex by the signs of its own linear expressions. On any pair of closed sign cells both sides are bilinear. At a pair of vertices with $E_K=0$, the submatrix on their positive supports has a positive left and right null vector. The rank argument of BL5 gives $u^\top C v=0$ there. Take the maximum of the ratios at all vertex pairs with nonzero denominator (or zero if none), over the finitely many sizes, patterns and signs. Decomposing the two laws as independent mixtures of vertices proves the inequality throughout.

Write $p_C,q_C$ for the two probabilities of the marked cells. With $D=D(P\Vert Q)$,
$$
 E_K\le2\rho\sum_C |P_{ij}-Q_{ij}|,\quad
 |p_C-q_C|\le\sum_C |P_{ij}-Q_{ij}|
 \le\sqrt{2(p_C+q_C)D}.
$$
The last inequality follows by Cauchy–Schwarz and $\sum(\sqrt P-\sqrt Q)^2\le D$, from $-\ln t\ge1-t$ applied to $\sqrt{Q/P}$. Thus $p_C+q_C\le2(1+4\rho L_{q,\rho})^2D$. Average over the other ports and use BL1's excess TC bound on the conditional mutual information of the pair, as in BL2. Since the gain is $d_0$ times the probability of tag four, BL6 follows.

For attainment in order, use an independent switch of probability $\epsilon$ encoded in the first port. On the inactive branch take a fair bit there and independent uniform residues modulo four at the other ports; let parity of the sum choose between tags one and two. On the active branch take the BL1a construction modulo four with one residue per tag and the BL5 weights at $t=1/4$. Each of the other ports has four possible values and the first has $2+4=6$. Both branches give prior $p$ after any strict subpanel, even if the switch itself is unknown. The unconditional product of the actual marginals equals the mixture with this same switch and independent uniform inputs within both branches, since the other marginals coincide and the switch is in the first port. Hence $\delta_Y-s_{\max}=\epsilon D(w\Vert\mathrm{Unif}_4)$ while $\Delta=\epsilon d_0/4$. The multiplier of $\epsilon$ in the excess is positive. $\square$

## The three-time circle problem: resolving the intermediate scale

Keep **exactly** EQ9's three times $0,1,\sqrt2$, Gaussian cells, common positive fixed energies, uniform carrier and uniform CFO $\Omega\in[-\pi,\pi]$, independent private $C_M$ symbols, delayed uniform independent time-1 index and $C_M$ actions. Throughout CL1–CL7 take $M,m\to\infty$ and $R_m=(\ln N)/m\to R\in(0,\infty)$. Write
$$
 G=G_{M,m,N},\quad G_*=G^0_{\infty,m,N},\quad
 A=m v_M/M^2,\quad H=M\sqrt A,\quad T=MH,\quad \kappa=6-2\sqrt2 .
$$
Here $H$ is a signal scale and $T$ a local inverse width, not a stopping horizon or a truth variable. The benchmark $G_*$ uses the **same finite** $m,N$ but no CFO; by EQ8 it tends to $F_\infty(R)>0$. The calculations below concern an optimal value of noisy delayed compression, not a bound on an idealized estimator with independent frequency pilots.

### CL1. Scalar factorization and a three-complex-number comparison

Let $\alpha$ be uniform on the circle, independent of $\Omega$, and $W_t$ independent standard proper complex Gaussians of density $\pi^{-1}e^{-|w|^2}$ independent of both. Define the auxiliary experiment
$$
 X_t=H e^{i(\alpha+t M\Omega)}+W_t,\qquad
 \mathcal J(M,A)=E\left|E(e^{-i\Omega}\mid (X_t)_{t=0,1,\sqrt2})\right|.
$$
If $|\ln A|=o(M\ln M)$, then
$$
 \boxed{\quad G=G_*\,\mathcal J(M,A)+O((M!)^{-1/8}).\quad} \tag{CL1}
$$
No distributional approximation of the entire collection of $3m$ payloads in total variation is asserted.

**Proof, posterior and codebook.** Write $L_M=M\ln M$, $Z$ for all payloads, $Y$ for the actual pilot, and $Q(Z)=E(e^{-i\Omega}\mid Z)$. For one independent uniform-root Gaussian experiment at fixed energy $g$ write $p_M$ for its output density relative to the circle reference. By the EQ7 angular expansion, the orders in $p_M$ are multiples of $M$, and those in $p_M d_{M,g}$ are $1$ modulo $M$. The leading terms are respectively one and $d_{\infty,g}$, with the remaining coefficients of order $k$ bounded in mean by $\sqrt{v_{|k|}(g)}$ by Cauchy–Schwarz. EQ9a and the consecutive ratio bound therefore give
$$
 \int |p_M-1|+ E_M|d_{M,g}-d_{\infty,g}|
 \le \exp[-L_M/2+O(M)] .
$$
For the second term integrate $|p_M d_{M,g}-p_M d_{\infty,g}|$ against the reference; there is no division by an arbitrarily small density.

Given $\alpha=M\Theta$ modulo $2\pi$ and $\Omega$, an $M$-th root $\zeta$ of $e^{i\alpha}$ leaves the independent uniform residual carrier root of EQ8. Conditional on these two parameters, the pilot and all payloads are mutually independent after integrating the symbols and carrier root. The posterior of the time-1 symbol at $j$, if the parameters are given in addition to the data, is
$$
 \overline{d_{M,\Gamma}(\bar\zeta Y)}\,d_{M,\gamma}(\bar\zeta e^{-i\Omega} Z_{1,j}).
$$
Replace both factors by circle maps and average back. The true posterior differs in mean absolute value from
$$
 \overline{d_{\infty,\Gamma}(Y)}\,d_{\infty,\gamma}(Z_{1,j})\, Q(Z)
$$
by $O(\exp[-L_M/2+O(M)])$. To see the last substitution, the joint distribution of $(Y,\alpha,\Omega,Z)$ differs in $L^1$ by at most the pilot density error from the experiment replacing $Y$ by an independent circle-law pilot. The mean distance of the two conditional expectations of $e^{-i\Omega}$ given $(Y,Z)$ is at most twice this bound: compare both unnormalized integrals and the two normalizers. In the second law the conditional expectation is $Q(Z)$. This proves the substitution without assuming that the observed payloads do not update frequency.

Let $a_j=|d_{\infty,\gamma}(Z_{1,j})|$, $a$ a variable with this law, and define
$$
 L(\lambda)=E\ln I_0(\lambda a),\qquad P(\lambda)=\lambda L'(\lambda)-L(\lambda).
$$
The $a_j$ are iid, since the conditional radial laws do not depend on the nuisance variables. $P$ increases strictly from zero by the positive tilted variance. Also $L(\lambda)/\lambda\to Ea$ by the Bessel equivalent in EQ9a and bounded convergence. If $P\le C$ then integrating $(L/\lambda)'=P/\lambda^2$ to infinity gives $\lambda Ea-L\le C$, contradicting $s-\ln I_0(s)\to\infty$ at $s=\lambda a$ by nonnegativity, $a>0$ almost surely and truncation. Choose $0<\lambda_-<\Lambda$, $\Lambda\ge1$, with $P(\lambda_-)<R/2$ and $P(\Lambda)>2R$. Set
$$
 \epsilon=\max\big\{m^{-1/3},\,2 e^\Lambda\Lambda^{M-1}/(M-1)!\big\},\qquad
 P(\lambda)=R_m-(4\Lambda+3)\epsilon
$$
with $\lambda$ in this interval, possible eventually. By EQ9a, $\ln m=(1+o(1))L_M$, so $\epsilon=O((M!)^{-1/4})$.

Factor the proxy score into a modulus $D=|d_{\infty,\Gamma}(Y)|\,|Q(Z)|$ and marks $V_j$ obtained by rotating $d_{\infty,\gamma}(Z_{1,j})$ by the common phase of $\overline{d_{\infty,\Gamma}(Y)}Q(Z)$, using any unit phase when the factor vanishes. Then $E D=\mu_\Gamma E|Q(Z)|$ since the pilot radius is independent of the payloads. For a uniform $C_M$ action $a_{\rm act}$ write $U=\operatorname{Re}(\bar a_{\rm act}V_j)$. The averages of $e^{\lambda U}$ and $Ue^{\lambda U}$ differ from their circle averages by at most $\epsilon$: truncate the exponential at degree $M-2$, since Laurent orders of magnitude at most $M-1$ are integrated exactly by roots. Taylor's remainder bounds each tail. Normalizers are at least one by Jensen. Hence the one-coordinate log normalizer and its derivative differ from $\ln I_0(\lambda a_j)$ and its derivative by at most $\epsilon,2\epsilon$ respectively.

For the upper bound, independently multiply the time-1 observations by uniform roots, which preserves their joint law, $D$ and $Q(Z)$ (the exact likelihood uses only powers of order divisible by $M$). Only the corresponding marks rotate. Apply the log-sum and Jensen bound of EQ8 to any fixed codebook under these independent rotations. After integrating, the expected proxy gain is at most
$$
 E D\,(R_m+L(\lambda))/\lambda+O(\epsilon)
 =E D\, L'(\lambda)+O(\epsilon);
$$
the empirical circle log normalizers have mean absolute error $O(m^{-1/2})$ and $D\le1$. This avoids incorrectly factoring a maximum that can be correlated with $Q$.

For attainment draw $N$ rows independently with iid uniform root actions. Outside a set of probability $O(1/(m\epsilon^2))=O(\epsilon)$, the empirical circle log normalizer and its derivative are within $\epsilon$ of their expectations by bounded variances. Given the data on this event, tilt each coordinate by $e^{\lambda U}$ divided by its normalizer. The mean row score differs from $L'$ by at most $3\epsilon$, and variance of the row average is at most $1/m$. Thus with tilted probability at least $1/2$ eventually the average lies within $4\epsilon$ of $L'$. Undoing the tilt gives probability at least
$$
 \tfrac12 e^{-m[P(\lambda)+(4\Lambda+2)\epsilon]}
   =\tfrac12 e^{-m(R_m-\epsilon)}
$$
under the uniform row. Failure of all rows costs at most $\exp(-e^{m\epsilon}/2)=O(\epsilon)$. Choosing the best row gives the matching expectation up to $O(\epsilon)$, hence some deterministic codebook does as well. The same arguments for circle actions and independent circle payloads with $Q=1$ give $G_*=\mu_\Gamma L'(\lambda)+O(\epsilon)$. The mean posterior errors control each maximum by EQ7. This proves $G=G_* E|Q(Z)|+O(\epsilon+\exp[-L_M/2+O(M)])$.

**Proof, uniform likelihood reduction.** In one group let $B=a_M(r)e^{iM\theta}$ be the mark of EQ9 and $S_t$ its sum over the $m$ payloads at time $t$, with true normalized phase $\alpha_t=\alpha+tM\Omega$. For fixed $p=2,3,4$,
$$
 E a_M^p\le e^{-pL_M/2+O(M)} .
$$
Indeed $a_M\le(\sqrt\gamma r)^M/M!$, $r\le\sqrt\gamma+|W|$ in distribution, and the $2j$-th moment of $|W|$ is $j!$; round $pM/2$ up and bound powers below one by one. The log of the single-group likelihood for **every candidate** $\beta$ is, up to a data-only constant,
$$
 2\operatorname{Re}(e^{-i\beta} S_t)+\mathcal E_t(\beta),
 \qquad E[1_{\rm good}\sup_\beta|\mathcal E_t(\beta)|]
 \le e^{-(1/2+o(1))L_M}.
$$
Here good means all payload radii are at most $M/(12\sqrt\gamma)$; its complement has probability at most $3m e^{-c_\gamma M^2}$. To verify the display expand $\ln p_\beta$ to second order on this event, where $|p_\beta-1|=O(4^{-M})$ uniformly by EQ9c. The sum of the linear harmonics at orders $\ell\ge2$ in the normalized angle has expected supremum at most
$$
 2\sum_{\ell\ge2}\left(m v_{\ell M}+\sqrt{m v_{\ell M}}\right)
 \le e^{-(1/2+o(1))L_M};
$$
the individual complex sums have these mean-modulus and standard-deviation bounds by angular orthogonality, and EQ9a controls the tail. For the remaining Taylor errors let $C=2\sum_{\ell\ge2} a_{\ell M}(r)$, so $E C^2\le4(\sum_{\ell\ge2}\sqrt{v_{\ell M}})^2\le e^{-2L_M+O(M)}$. The expectation of the sum on the good event of $a_M C+C^2+a_M^3$ has the desired bound by Cauchy–Schwarz. In the leading quadratic term, after dropping the constant, one needs only $|\sum B^2|$. Its expectation is at most $m\sqrt{E a_M^4\,v_{2M}}+\sqrt{m E a_M^4}$ since $E B^2=e^{2i\alpha_t}E(a_M^2 a_{2M})$. This proves the uniform log approximation. In particular the discarded higher-order linear terms are bounded **after** summation, not by multiplying a pointwise angular error by $m$.

For $s\in\mathbb C^3$ let $f(s)$ be the posterior mean of $e^{-i\Omega}$ using the original uniform priors and likelihood proportional to
$$
 \exp\left(2\operatorname{Re}\sum_t e^{-i(\alpha+tM\Omega)}s_t\right).
$$
A uniform additive log error $d$ changes a posterior mean of a unit variable by at most $\min(2,e^{2d}-1)\le C'd$ for $d\ge0$. Thus $E|Q|=E|f(S)|+O(e^{-(1/2+o(1))L_M})$.

Finally conditional on $(\alpha,\Omega)$ replace the independent summands of $S$ one at a time by complex Gaussians of means $v_M e^{i\alpha_t}$ and centered complex variance $v_M$ with independent equal-variance real and imaginary parts. All real derivatives of $f$ up to degree three are uniformly bounded: differentiating an expectation subtracts a product of expectations and inserts a factor bounded by two, so repeated differentiation gives a bounded number of bounded products. Smooth the modulus to $(|f|^2+\eta^2)^{1/2}$ at $\eta=(M!)^{-1/8}$. This changes it by at most $\eta$ and derivatives of orders two and three are $O(\eta^{-1})$ and $O(\eta^{-2})$ by scaling the smooth norm. Expand at the other summands plus the common mean to order two. First-order terms cancel; each real covariance entry differs by at most $C(v_M^2+|E B^2|)$ and the centered third absolute moments are bounded by $C(E a_M^3+v_M^{3/2})$. The total replacement cost is at most
$$
 C m\left[\eta^{-1}\left(v_M^2+\sqrt{E a_M^4\,v_{2M}}\right)
         +\eta^{-2}(E a_M^3+v_M^{3/2})\right]=o(\eta).
$$
The resulting sums have law $H X_t$, and $f(H X)$ is exactly the Gaussian experiment's posterior by expansion of its squared distances. This proves CL1. $\square$

### CL2. Sharp subcritical orders and the arithmetic phase

In CL1's window set $d_M=\operatorname{dist}(M\sqrt2,\mathbb Z)$. Uniformly along sequences in the indicated ranges,
$$
 \begin{array}{ll}
 H\le1:& G/G_*\asymp H^2 d_M/M,\\
 1\le H\le M:& c A\le G/G_* \le C\sqrt A .
 \end{array}\tag{CL2}
$$
Both powers in the second line are attained. Writing $P_j+Q_j\sqrt2=(1+\sqrt2)^j$ as in EQ9, $M=Q_j$ gives order $A$, while $M=Q_{2j}/2$ gives order $\sqrt A$. These orders hold even on the whole indicated second range, not just at one fixed $A$. CL2 does not assert either power for an arbitrary single specified sequence of alphabets.

**Proof.** Work first with $\mathcal J$. Given the three radii $r_t=|X_t|$, the three angular noises are independent with Fourier coefficients
$$
 c_n(r)= I_{|n|}(2Hr)/I_0(2Hr).
$$
These radii are iid and independent of the nuisance. Integrate the likelihood against $e^{-i\Omega}$ over $\alpha,\Omega$, using angular Haar reference. The integral of the modulus of this **unnormalized** moment over observed angles equals the conditional expectation of the posterior modulus, by cancellation of the density. Its Fourier coefficients indexed by integers $k,l$ at the two nonzero times have magnitudes
$$
 c_{k+l}(r_0)c_k(r_1)c_l(r_{\sqrt2})\,
 \left|\operatorname{sinc}\big(\pi[1+M(k+\sqrt2\,l)]\big)\right|,
 \qquad \operatorname{sinc}(x)=\sin(x)/x.
$$
Indeed the zero-time order must be $-k-l$, and one may reverse all three signs. Absolute summability at fixed radii follows by the exponential series. Thus the angular integral is at least any coefficient and at most both the sum of coefficients and the square root of the sum of their squares, by termwise orthogonality and Cauchy–Schwarz.

Put $w=M(k+\sqrt2\,l)$. The case $l=0$ contributes nothing for $M\ge2$. For $l\ne0$, $|w|\ge c M/|l|$ by $|k^2-2l^2|\ge1$ when $|k+\sqrt2 l|<1$, with the other case immediate. In particular $d_M\ge c/M$. The sinc factor is at most $C l^2 d_M/M$: for $|w|\ge2$ use $|\sin(\pi w)|\le\pi |l|d_M$, and otherwise $|l|\ge c'M$. When $H\le1$ the series bound and the Gaussian even moments give $E c_n(r)\le(2H)^{|n|}/\sqrt{|n|!}$, since $E r^{2j}\le4^j j!$ for $j\ge1$. Sum the coefficients using independence and $|k+l|+|k|+|l|\ge2$ to get the first upper order. Conversely $E c_1(r)\gtrsim H$ by restricting to $1\le r\le2$, an event of probability bounded below by the translated Gaussian density. Use $k=0,l=1$ and $|\sin(\pi M\sqrt2)|\ge2d_M$ for the lower bound.

For $H\ge1$, $E c_l(r)^2\le C(H/|l|)^4$. To see this, integrate the angular density proportional to $e^{s\cos\theta}$ by parts twice, $s=2Hr$. Its normalized second derivative has $L^1$ norm at most $s+s^2 E_s\sin^2\theta\le2s$ since integrating the derivative of $\sin\theta\, e^{s\cos\theta}$ gives $s E_s\sin^2\theta=E_s\cos\theta$. Now use $E r^2=1+H^2$. Among all $k$ and $0<|l|\le L$, the $w$ have distance at least $cM/L$ from zero and that order of pairwise spacing by applying the integer bound to differences. Thus the sum of squared sinc factors over this set is $O((L/M)^2)$ by $|\operatorname{sinc}(\pi(1+w))|\le C/|w|$ and summing inverse squares. For $M=Q_j$, $d_M\le C/M$ and the earlier sine estimate improves this sum to $O((L/M)^4)$. In this last bound use $|\operatorname{sinc}|\le C(L/M)/|w|$ also at $|w|<2$ by spacing from zero. To sum this stronger bound over dyadic shells, one needs more than the fourth-power decay. Independence supplies it: at least one of $|k|,|k+l|$ is at least $|l|/2$, so the expectation of the squared product of the three coefficients is at most $C\min(1,(H/|l|)^8)$. Split at $L=H,2H,4H,\ldots$, use the bound at the lower endpoint of each shell and Jensen's square root. This proves the stated upper orders.

For a lower bound there is an absolute $\epsilon_0>0$ such that $E c_n(r)\ge c_0>0$ whenever $|n|\le\epsilon_0 H$ and $H$ is large. On $r\ge H/2$ the angular second moment on $[-\pi,\pi]$ is at most $C/s$, by $2\theta^2/\pi^2\le1-\cos\theta\le\theta^2/2$ and Gaussian integration (use $|\theta|\le1/\sqrt s$ for the denominator). Then $1-c_n(r)\le n^2 E_s\theta^2/2$. The event has probability bounded below by the Gaussian tail estimate. For $H$ in any fixed compact subset of $[1,\infty)$ and a fixed finite list of orders, use positivity, continuity and a fixed radial interval instead.

Set $\lambda=1+\sqrt2$. Choose two consecutive Pell pairs $k=P_j,l=-Q_j$ and $k=P_{j+1},l=-Q_{j+1}$ with $\lambda^j\asymp H$ and all involved orders at most $\epsilon_0 H$ for large $H$, choosing $j=1$ for bounded $H$ if necessary. Their $w$ have magnitudes $M/\lambda^j,M/\lambda^{j+1}\asymp M/H$. At least one of the two distances to integers is $\gtrsim H/M$: otherwise the nearest integers $p,q$ would have $|p-\lambda q|$ too small, since
$$
 |p-\lambda q|\,|p-(1-\sqrt2)q|=|p^2-2pq-q^2|\ge1
$$
unless both vanish. If both vanish the distances themselves are bounded below by a constant because $M/H\ge1$. Thus one sinc magnitude is $\gtrsim (H/M)^2$. For $M=Q_{2j'}/2$ the integer $P_{2j'}$ is odd and $Q_{2j'}$ even by the recurrence, so $M\sqrt2$ is within $C/M$ of a half-odd integer. Choose the odd Pell index in the two comparisons; its $Q_j$ is odd, and by taking the fixed proportionality in $\lambda^j\asymp H$ sufficiently small, $|l|C/M<1/4$ eventually even for $H=M$. The sine is then bounded away from zero and the sinc magnitude is $\gtrsim H/M$. This proves the second line and its sharpness for $\mathcal J$. All the lower scales dominate $(M!)^{-1/8}$ under CL1's hypotheses, so the same holds for the cache. $\square$

### CL3. Exact interior profiles: the arithmetic survives the noisy limit

Set $\lambda=1+\sqrt2$, $j=\lfloor\log_\lambda M\rfloor$ and $\tau_M=M/\lambda^j\in[1,\lambda)$. For $a>0$, $1\le\tau\le\lambda$ let
$$
 \mathcal L_\tau=
 \left\{\left(\frac{b+c\lambda}{2\sqrt2\,\tau},\
                   \tau(b-c/\lambda)\right): b,c\in\mathbb Z\right\},\qquad
 h=\frac{4\pi^2 a}{\kappa}.
$$
This is a lattice in the plane, distinct from the earlier harmonic subgroup in EQ7. Let $U$ be uniform on $(0,1)$ and $W$ real with density $\pi^{-1/2}e^{-w^2}$, independently. Define
$$
 \mathcal D_\tau(a)=
 E\left|
 \frac{\displaystyle\sum_{(x,y)\in\mathcal L_\tau:\ -U<x<1-U}
              e^{-(W-\sqrt h y)^2}e^{-2\pi i x}}
      {\displaystyle\sum_{(x,y)\in\mathcal L_\tau:\ -U<x<1-U}
              e^{-(W-\sqrt h y)^2}}
 \right| .
$$
The sums converge absolutely, the denominator includes the origin, and $\mathcal D$ is continuous in $(\tau,a)$ for $a>0$, with the two ends of the $\tau$ interval identified. Along **every** sequence with $A\to a\in(0,\infty)$ and $\tau_M\to\tau$,
$$
 \boxed{\qquad G/G_* \longrightarrow \mathcal D_\tau(a),
 \qquad G\longrightarrow F_\infty(R)\mathcal D_\tau(a).\qquad} \tag{CL3}
$$
Equivalently $G/G_*-\mathcal D_{\tau_M}(A)\to0$ uniformly along sequences with $A$ in a compact subinterval of $(0,\infty)$. The set of possible limits at fixed $a$ is the entire image of $[1,\lambda]$ under $\mathcal D_\cdot(a)$, hence a closed interval. Its nondegeneracy need not be presumed; CL4 proves it for a concrete fixed $a$, and in two ranges.

**Proof.** Use CL1. Draw true $\alpha,\Omega$ and rotate the three Gaussian errors into their respective true frames. The resulting vector $W^{(3)}$ has the same independent complex Gaussian law, independent of $U=(\Omega+\pi)/(2\pi)$. In the integral for the Gaussian posterior consider a candidate $\alpha',\Omega'$. Use $r=H(\alpha'-\alpha)$ with the angle difference in $[-\pi,\pi)$, and
$$
 s=T(\Omega'-\Omega)-2\pi H k\in[-\pi H,\pi H),
 \qquad (x,y)=\big(k/M,\ M(\sqrt2 k-l)\big).
$$
Take $l$ so that the third entry of
$$
 D=(r,\ r+s,\ r+\sqrt2 s+2\pi \sqrt A\, y)
$$
lies in $[-\pi H,\pi H)$. Ties are null sets. Then $|k|\le M$ and candidate likelihood, prior truncation and relative phasor are respectively
$$
 L_H(D)=\exp[-\|W^{(3)}-H(e^{iD/H}-1)\|^2],\quad
 0\le U+x+s/(2\pi T)\le1,\quad e^{-2\pi i x-i s/T}.
$$
The exponentials of vectors act componentwise. The common Jacobian cancels. Sum the integrals over these $(k,l)$ domains and take the modulus of numerator divided by denominator. The second entry of $D$ need **not** be principal; its distance to $2\pi H\mathbb Z$ is at least $|s|-|r|$ by the triangle inequality on the circle. Therefore the chord bound gives
$$
 L_H(D)\le
 \exp\big[\|W^{(3)}\|^2-c(r^2+s^2+A y^2)\big]
 \tag{CL3a}
$$
for an absolute $c>0$: the first principal entry controls $|r|$, the first two control $|s|$, and these and the third control $\sqrt A|y|$.

For $P_j+Q_j\sqrt2=\lambda^j$ the integer pairs $(Q_j,P_j),(Q_{j+1},P_{j+1})$ form an integer basis, since the step matrix has determinant $-1$ and the first two pairs have determinant of absolute value one. Write $(k,l)$ as their combination with coefficients $b,c$. Using $P_j-\sqrt2 Q_j=(-1)^j\lambda^{-j}$ gives exactly
$$
 y=(-1)^{j+1}\tau_M(b-c/\lambda),\qquad
 x=\frac{b+c\lambda}{2\sqrt2\,\tau_M}+\frac{y}{2\sqrt2\,M^2}.
$$
Thus the only additional sign is a reflection in $y$. These linear maps have uniformly bounded inverses for large $M$ by the displayed formulas, and genuine candidate indices satisfy $|x|\le1$. It follows that for $A$ bounded below the right side of CL3a, restricted to $|x|\le1$, is dominated for each fixed noise vector by a summable and integrable multiple of $\exp[-c'(r^2+s^2+b^2+c^2)]$ for some $c'>0$. Here the last $c$ inside the square is the integer coefficient. The same reasoning gives absolute convergence of the limiting sums.

On an even- or odd-index subsequence the map on each fixed integer pair converges. For almost every $U$ none of the limiting strip boundaries lies on any lattice point. All principal-domain constraints disappear pointwise at each fixed $r,s$, and $H(e^{iD/H}-1)\to iD$ with $D$ evaluated at the limit. Dominated convergence therefore gives the ratio of the limiting integrals, whose denominator is positive by the zero pair. In the imaginary noise coordinates write
$$
 B=\begin{pmatrix}1&0\\1&1\\1&\sqrt2\end{pmatrix},\qquad
 n=(\sqrt2-1,-\sqrt2,1)^\top,\qquad B^\top n=0,\quad \|n\|^2=\kappa.
$$
Integrating out $(r,s)$ projects the imaginary residual onto $n/\sqrt\kappa$; explicitly translate $(r,s)$ by the least-squares solution, leaving the same centered Gaussian integral for every $y$. The real-coordinate factor also cancels. Thus each weight is proportional to $\exp[-(W-2\pi\sqrt{a/\kappa}\,y)^2]$, where $W=n^\top\operatorname{Im} W^{(3)}/\sqrt\kappa$ has the stated law. Reflection of $y$ has no effect on the expectation since $W$ is symmetric. Ratios in modulus are at most one, giving CL3 by bounded convergence. The same summable domination and the null-boundary observation prove continuity of $\mathcal D$. Multiplying $b+c\lambda$ by the unit $\lambda$ is an integer basis change and multiplies its conjugate $b-c/\lambda$ by $-1/\lambda$, identifying $\tau=\lambda$ with $\tau=1$ after reflection.

Compactness gives the equivalent formulation by subsequences. Conversely approximate any desired $\tau$ by choosing $M$ near $\tau\lambda^j$, using the appropriate side at endpoints. Take $m$ nearest $a M^2/v_M$ and $N$ nearest $e^{mR}$ (or integer floors); rounding errors vanish. The limiting values are strictly between zero and one by EQ9b, and the interval assertion follows by continuity. $\square$

### CL4. Proving genuine nonuniqueness

There is no universal limit curve in $A$ alone. At the explicit fixed budget $a=16$,
$$
 1-\mathcal D_1(16)>10^{-10},
 \qquad
 1-\mathcal D_2(16)<10^{-12}. \tag{CL4}
$$
In fact for each fixed $\tau$ let $\nu$ be the largest integer with $\lambda^\nu<2\sqrt2\,\tau$ and $d_\tau=\tau/\lambda^\nu$. Then
$$
 1-\mathcal D_\tau(a)
 \asymp_\tau a^{-1/2}\exp\big[-\pi^2 a d_\tau^2/\kappa\big]\quad(a\to\infty).
 \tag{CL4a}
$$
The strict inequality defining $\nu$ is important; a candidate with $|x|=1$ is available with prior probability zero. In particular the profiles differ at every sufficiently large fixed $a$. CL2 applied along the Pell and half-Pell subsequences and CL3 also give nonuniqueness for every sufficiently small fixed $a>0$.

**Proof.** In the limiting lattice every nonzero point has $|xy|\ge1/(2\sqrt2)$ by taking the norm of $b+c\lambda$. Thus the $y$ coordinates in $|x|<1$ have pairwise spacing greater than $1/(4\sqrt2)$. The smallest nonzero $|y|$ there is $d_\tau$. Indeed write $b+c\lambda=\lambda^\nu z$ for $z=m+n\sqrt2$ with integers $m,n$ and $0<|z|<2\sqrt2\tau/\lambda^\nu\le\lambda$. Its conjugate $z'=m-n\sqrt2$ cannot satisfy $|z'|<1$: the two bounds would force $|n|\le1$, and when $n=1$ one would need $m=1$ or $2$ and $z\ge\lambda$; the negative case follows by symmetry and $n=0$ is immediate. Equality $|z'|=1$ occurs at $z=\pm1$. This proves the claim.

For a nonzero candidate with $b_*=\sqrt h y$ let $p_y$ be its normalized posterior weight in CL3. Ignoring the strip restriction for an upper bound,
$$
 E p_y\le \int \min\{\phi(w),\phi(w-b_*)\}\,dw
 =2\int_{|b_*|/2}^\infty\phi(w)\,dw
 \le \frac{2 e^{-b_*^2/4}}{|b_*|\sqrt\pi},
 \qquad \phi(w)=\pi^{-1/2}e^{-w^2}.
$$
The first inequality uses the weight at the origin. The deficit is at most twice the sum over nonzero candidates. Spacing gives the upper order in CL4a. For the lower order take the point with $y=d_\tau$, available on a set of $U$ of length $1-|x|>0$. Require
$$
 d_\tau/2\le W/\sqrt h\le d_\tau/2+1/h .
$$
Both its weight relative to the origin and the total sum of relative weights are bounded above and below by positive constants for large $a$, by spacing and the Gaussian tail. For any probabilities on unit phases the deficit of the mean modulus is at least $2p_0p_y\sin^2(\pi x)$, by expanding its square. This is bounded below by a positive number depending on $\tau$. The probability of the noise interval has the order in CL4a.

For CL4 use $192<h<200$ by $3.14<\pi<22/7$ and $1.414<\sqrt2<1.415$. At $\tau=1$ one has $d_1=\sqrt2-1\in(.41,.42)$, $|x|=\lambda/(2\sqrt2)\in(1/2,7/8)$. On the displayed interval, with $w=W/\sqrt h$, the nearest relative weight is in $[1,e^{2d_1}]\subset[1,3]$. All other positive $y$ exceed $d_1+.17$ and all negative ones are at most $-d_1$. In both tails the exponents $h y(y-2w)$ begin above $10$ and increase by more than $10$ per step of size $.17$, by $2w\le d_1+2/192$. Thus the total relative weight is below five. The conditional deficit is at least $1/200$ since $\sin(\pi|x|)\ge2(1-|x|)>1/4$. The prior mass is above $1/8$ and the noise probability exceeds $6/(200\cdot 3^{10})$ by the density $\sqrt{h/\pi}e^{-h w^2}$ and $h(d_1/2+1/h)^2<10$. Their product proves the first inequality. At $\tau=2$, $d_2=2(\sqrt2-1)>.82$ and $h d_2^2/4>32$. Successive exponents $h y^2/4$ on either side increase by more than ten, so the upper estimate is at most $8(3/8)^{32}/(1-(3/8)^{10})<10^{-12}$. $\square$

### CL5. Two contributions with their coefficients above the interior window

This calculation resolves the passage from rare wrong aliases to ordinary local uncertainty. It refers to the **moving finite** alias set, not to taking the CL3 limit first. Suppose $A\to\infty$ and $\ln A=o(M\ln M)$. Use
$$
 \mathcal I_M=\{(x,y)=(k/M,M(\sqrt2 k-l)):k,l\in\mathbb Z,\quad 0<|x|<1,\quad |y|\le8\}.
$$
For $i=(x_i,y_i)$ put $\ell_i=1-|x_i|$, $b_i=2\pi\sqrt{A/\kappa}\,y_i$, and define
$$
 \begin{aligned}
 D(x)&=\frac1{2\sqrt\pi}\int_{\mathbb R} e^{-q/2}
  \left(1-\sqrt{1-\frac{\sin^2(\pi x)}{\cosh^2(q/2)}}\right)dq,\\
 \Pi_M(A)&=\sum_{i\in\mathcal I_M}\ell_i D(x_i)\,e^{-b_i^2/4}/|b_i|.
 \end{aligned}
$$
The sum includes **both** signs. Then
$$
 \boxed{\quad 1-G/G_*
  =(1+o(1))\left(\frac{3}{4\kappa A M^4}+\Pi_M(A)\right).\quad} \tag{CL5}
$$
In particular $A/\ln M\to\infty$ gives the equivalent $3/(4\kappa A M^4)$; $A\to\infty$ with $A=O(\ln M)$ gives $\exp[-\Theta(A)]$. No rate of convergence of $(\ln N)/m$ is required. Replacing the benchmark by its limiting value inside the deficit could swamp both terms.

**Proof, uniform comparison with a linear experiment.** By CL1 it suffices to prove the result for $1-\mathcal J$, since $(M!)^{-1/8}=o(T^{-2})$. In CL3's change of variables, include indices with $|k|\le M$ and all $l\in\mathbb Z$. Their $y$ have pairwise spacing at least $1/7$: a nonzero difference of $k$ has modulus at most $2M$, and if $|y-y'|<1$, the nonzero integer norm of the difference gives $1\le |y-y'|(4\sqrt2+1)$; at equal $k$ the spacing is at least $M$. For bounded $|y|$ it also follows that nonzero points have $|x|$ bounded below and different points with bounded $y$ have $|x-x'|$ bounded below independently of $M$ for large $M$. Indeed $|y|(2\sqrt2|x|+|y|/M^2)\ge1$ and likewise for differences.

Let $B_0=\sqrt{40\ln T}$. The event $\|W^{(3)}\|>B_0$ has probability $o(T^{-4})$, for example by a union bound on the three squared moduli. On its complement replace $L_H(D)$ by
$$
 L^0(D)=\exp[-\|W^{(3)}-iD\|^2]
$$
and drop all principal-domain restrictions, retaining the actual strip $0\le U+x+s/(2\pi T)\le1$. For both kernels the integrated mass outside $|r|+|s|+\sqrt A|y|\le C B_0$ is at most $C' e^{B_0^2-c'C^2B_0^2}$ by CL3a (also immediate for $L^0$), spacing and $A\ge1$. Both normalizers are at least $c''e^{-C'' B_0^2}$ from the origin with $|r|\le1$ and a one-sided unit interval of $s$ toward the prior interior. Thus a fixed sufficiently large $C$ makes both discarded fractions $o(T^{-4})$. On the retained region all principal restrictions are automatic and the kernels have ratio $1+O(B_0^3/H)=1+o(1)$ by Taylor's formula; here $\ln T=2\ln M+\tfrac12\ln A$ and $H=M\sqrt A$. A **relative**, not merely additive, comparison of the risks follows: for a random unit phasor $Z_0$, $1-|E Z_0|=\min_{|a|=1} E(1-\operatorname{Re}(\bar a Z_0))$ is an infimum of nonnegative integrals. Therefore the expected deficit for $L_H$ is the expected deficit for $L^0$ times $1+o(1)$, plus $o(T^{-2})$.

**Projection and clipping.** Keep the matrix $B$, unit normal $n/\sqrt\kappa$ and noise $W$ from CL3. Set
$$
 \sigma^2=3/(2\kappa),\qquad d_*=(2\sqrt2-1)/\kappa,\qquad
 \mu=\big[(B^\top B)^{-1} B^\top\operatorname{Im} W^{(3)}\big]_2 .
$$
The subscript selects the second component. Orthogonal Gaussian coordinates give independent $W\sim N(0,1/2)$ and $\mu\sim N(0,\sigma^2)$; this follows also by rotating the radial standard real Gaussian density. Conditional on one index $i=(x_i,y_i)$ before imposing the strip, Gaussian integration of $L^0$ gives relative mass proportional to $\phi(W-b_i)$ and
$$
 s=\mu-2\pi\sqrt A\,d_* y_i+e,\qquad e\sim N(0,\sigma^2).
$$
Indeed $\det B^\top B=\kappa$, the $(2,2)$ entry of the inverse is $3/\kappa$, and the second coefficient of the projection of the third coordinate vector is $d_*$. Put
$$
 u=U+\mu/(2\pi T),\quad x_i'=x_i-d_* y_i/M^2,\qquad
 h_T(t)=\Pr(0\le t+e/(2\pi T)\le1).
$$
After removing the common phase $e^{-i\mu/T}$ the phasor is $\exp[-2\pi i x_i'-i e/T]$. The outer variables $(u,W)$ have joint density $h_T(u)\phi(W)$ by convolution. The posterior on $(i,e)$ has unnormalized mass
$$
 \phi(W-b_i)\,\Pr_e(de)\,\mathbf1_{\{0\le u+x_i'+e/(2\pi T)\le1\}},
$$
where $\Pr_e$ is the centered Gaussian of variance $\sigma^2$. In particular, writing $p_i$ for the normalized branch mass, its true-measure integral over $u$ in any bounded set $E$ is bounded by
$$
 E_{\rm true}[\mathbf1_{\{u\in E\}}p_i]
 \le |E|\int\min\{\phi(w),\phi(w-b_i)\}\,dw
 \le 2|E| e^{-b_i^2/4}/(\sqrt\pi |b_i|) \tag{CL5a}
$$
for nonzero $b_i$. This uses the origin in the denominator and $0\le h_T\le1$. The integral of the corresponding posterior second moment of $e$ **weighted by $p_i$** is at most $|E|\sigma^2$ by the same origin bound and dropping the indicator. Both observations remain valid after deleting any branches except the origin.

The function $D(x)$ is comparable by absolute constants to $\sin^2(\pi x)$, since $z/2\le1-\sqrt{1-z}\le z$ on $[0,1]$ and $e^{-q/2}/\cosh^2(q/2)$ is integrable. A Pell denominator $Q\in[M/6,M/2]$ has $|M(\sqrt2 Q-P)|\le3$ for large $M$ by the integer norm identity. Thus
$$
 \Pi_M(A)\ge c A^{-1/2}e^{-9\pi^2 A/\kappa}.
$$
Delete all $|y|>8$. Their expected posterior mass on $u\in[-1,2]$ is $O(A^{-1/2}e^{-64\pi^2 A/\kappa})$ by CL5a and spacing. Outside this interval the true probability is $o(T^{-4})$ by the Gaussian tail. Deletion and renormalization change any posterior deficit by at most twice the deleted mass. This costs $o(\Pi_M+T^{-2})$.

**Boundary control.** Only a bounded number of indices remain, including the origin and possibly $x_i=\pm1$. Around each endpoint $-x_i,1-x_i$ delete from $[-1,2]$ an interval of radius
$$
 \zeta=C_1(M^{-2}+\sqrt{\ln T}/T)
$$
with $C_1$ fixed sufficiently large. Their union has length $O(\zeta)=o(1/M)$. On this set upper-bound the posterior deficit by using action one after the common phase removal. Its loss is at most $C(\sin^2(\pi x_i')+e^2/T^2)$ for each $(i,e)$. By CL5a the integrated cost of the first term on the indices in $\mathcal I_M$ is $o(\Pi_M)$, because each $\ell_i\ge1/M$, $|\sin(\pi x_i)|\ge2/M$ and $|x_i'-x_i|=O(M^{-2})$. For $|x_i|=1$ the cost is $O(\zeta M^{-4}e^{-cA}/\sqrt A)=o(T^{-2})$; at the origin it is zero. The second term contributes $O(\zeta/T^2)$ by the weighted moment bound. This step is needed when the closest ambiguity lies almost at the prior edge.

Off these boundary intervals, for $u\in[0,1]$, replace the strip test by $\mathbf1_{\{0\le u+x_i\le1\}}$ and set the true density factor $h_T(u)$ to one. The discrepancy probabilities under $\Pr_e$ and for the true density are $O(T^{-6})$ by the choice of $C_1$. This gives integrated error $O(T^{-6})$ even if individual likelihood ratios are large: the original denominator is at least $h_T(u)\phi(W)$, so in the true-measure integral a normalized total variation change is bounded by the sum of the branchwise unnormalized $L^1$ changes, and $\int\phi(w-b_i)dw=1$. The remaining exterior region with $u\notin[0,1]$ off the excluded intervals has true mass $O(T^{-6})$. Restore the deleted intervals in the new model at cost $o(\Pi_M+T^{-2})$ by the same first and second moment estimates, now with no clipping. The indices with $|x_i|=1$ are absent almost surely. Gaussian integration in $e$ now gives a common magnitude factor $\exp(-\sigma^2/(2T^2))$ (differentiate the Gaussian Fourier integral and integrate by parts). Hence it remains to show that the expected **alias-only** deficit in this model is $(1+o(1))\Pi_M$. The common factor then contributes $\sigma^2/(2T^2)=3/(4\kappa AM^4)$ to first order.

**Resolved pair contributions.** Now $u$ is uniform on $[0,1]$, independent of $W$ with density $\phi$. Nonzero candidate $i$ is present exactly on an interval of length $\ell_i$. Its weight relative to the origin is $e^{q_i}$ with
$$
 q_i=2b_i W-b_i^2,\qquad z_i=e^{-2\pi i x_i'},\qquad s_i=|\sin(\pi x_i')|.
$$
With just the origin and $i$, its deficit is
$$
 F_i=1-\frac{|1+e^{q_i}z_i|}{1+e^{q_i}}
     =1-\sqrt{1-s_i^2/\cosh^2(q_i/2)} .
$$
On changing variable from $W$ to $q_i$, its integral over presence and noise is
$$
 \frac{\ell_i e^{-b_i^2/4}}{2\sqrt\pi |b_i|}
  \int_{\mathbb R} e^{-q/2-q^2/(4b_i^2)}
        \left(1-\sqrt{1-s_i^2/\cosh^2(q/2)}\right)dq
   \ \sim\ \ell_i D(x_i)e^{-b_i^2/4}/|b_i|. \tag{CL5b}
$$
The bracket divided by $s_i^2$ is bounded by $\cosh^{-2}(q/2)$ and continuous in $s_i\in[0,1]$ with its limit at zero, by rationalizing the square root. Its weighted integral is bounded below by a positive constant. This proves the relative equivalent uniformly since $|b_i|\gtrsim\sqrt A$, $s_i/|\sin(\pi x_i)|\to1$ uniformly and the number of indices is bounded. The same substitution shows that $s_i^2\min(1,e^{q_i})$ integrates to at most an absolute multiple of the right side of CL5b; outside the region $|q_i|\le A^{1/4}$ the integral is little-oh of it, because $e^{-q/2}\min(1,e^q)=e^{-|q|/2}$.

These regions for distinct $i$ are disjoint for large $A$, by spacing of $y$. The full deficit is at most $2\sum_i p_i s_i^2$ by action one, with $p_i\le\min(1,e^{q_i})$ on presence and zero otherwise. Thus outside the corresponding regions the integrated upper contributions are negligible. Within the region for $i$ on its presence interval, call an overlap bad if another present $j$ has $b_j$ strictly between zero and $b_i$. If this does not occur, every other present nonzero $j$ has
$$
 q_j=b_j(b_i-b_j)+(b_j/b_i)q_i\le-c A
$$
by spacing and bounded nonzero $|y_j|$. Thus their total posterior probability $\rho$ is exponentially small. The full loss is at least $(1-\rho)F_i$ because it is a minimum of nonnegative losses. Using the action optimal for the pair gives an upper bound
$$
 F_i+C\rho s_i^2+C\sum_{j\ne0,i}p_j s_j^2.
$$
Indeed this pair action is within $4s_i$ of one by projection of its posterior mean to the circle, using any unit action at a zero mean. The middle term is $o(F_i)$ because $F_i\ge c s_i^2 e^{-A^{1/4}}$ there. The sum is negligible on integration, being outside each $j$'s own region.

For completeness the bad overlaps cost $o(\Pi_M)$, not necessarily a uniformly small pointwise error. Pass on an arbitrary subsequence to a further subsequence with constant index count and convergent $(x_i,y_i)$ for each labelled point. If the closer competitor $j$ has $|x_j|$ bounded away from one, its length and sine are bounded below, and the $i$ term of CL5b is exponentially smaller than its $j$ counterpart because $b_i^2-b_j^2\ge c A$. If instead $|x_j|\to1$, its presence interval has length tending to zero. For $i$ bounded away from these endpoints the overlap is then a vanishing fraction of $i$'s own presence interval. If $|x_i|\to1$ as well, the limits must be opposite by separation of different $x$ entries, so their intervals are eventually disjoint. The same comparisons apply to the integral of the upper bound $s_i^2\min(1,e^{q_i})$ on the bad sets. Because there are boundedly many candidates and this works on every subsequence, the claim follows. Summing CL5b now proves the equivalent and hence CL5. The stated regimes follow from spacing, the Pell lower estimate, and $T^2=AM^4$. $\square$

### CL6. Inverting the critical law for a fixed desired gain

The CL3 profiles are strictly increasing in $a$ from zero to one, for every $\tau$. For any $0<\xi<1$ write $a_\tau(\xi)$ for the unique solution of $\mathcal D_\tau(a)=\xi$. Fix a sequence $N=N_m$ independent of $M$ with $\ln N_m/m\to R\in(0,\infty)$. For all sufficiently large $M$ the minimum below exists and satisfies
$$
 \boxed{\quad
 \min\{m\ge1:G_{M,m,N_m}\ge \xi F_\infty(R)\}
   =\frac{M^2}{v_M}\big(a_{\tau_M}(\xi)+o(1)\big).
 \quad}\tag{CL6}
$$
Thus a phase fluctuation in the window is also a fluctuation of the **acquisition threshold**, not merely a feature of rescaling a bounded utility. For instance $a_1(1-10^{-11})>16>a_2(1-10^{-11})$ by CL4. This is a sample threshold in the three-time experiment, not a read-depth threshold for individual symbol ports.

**Proof.** Write $g_h(z)=\sqrt{h/\pi}\, e^{-h z^2}$, $h=4\pi^2 a/\kappa$, and let $F$ be a half-open fundamental parallelogram of the lattice of shifts $(x,-y)$ with $(x,y)\in\mathcal L_\tau$. On this torus set
$$
 \Psi_h(u,z)=\sum_{(x,y)\in\mathcal L_\tau}
 e^{-2\pi i(u+x)}\,\mathbf1_{\{0\le u+x<1\}}\,g_h(z-y).
$$
The sum is periodic by reindexing. Omitting the phase gives a positive periodic function $P_h$. The ratio $|\Psi_h|/P_h$ is exactly the integrand in CL3 at $(U,W)=(u,\sqrt h z)$ off strip boundaries. Split its integral against $\mathbf1_{\{0\le u<1\}}g_h(z)$ over the translates of $F$; the periodized density is $P_h$. Thus
$$
 \mathcal D_\tau(a)=\int_F|\Psi_h| .
$$
For $0<h_1<h_2$ complete the square to see $g_{h_1}=g_{h_2}*g_{h_3}$ with $1/h_3=1/h_1-1/h_2$. Hence $\Psi_{h_1}$ is the vertical convolution of $\Psi_{h_2}$ with $g_{h_3}$. The integral of the modulus cannot increase by averaging translations. Translation preserves the integral of a periodic function over $F$ by tiling, and all interchanges follow from Gaussian summability on bounded sets and the integrability of the periodized absolute majorant.

In fact the triangle inequality is strict. At any fixed $u$, equality at some convolution point would require all values $\Psi_{h_2}(u,z)$ to lie in one real line through zero, first almost everywhere and then everywhere by continuity in $z$. Resolve perpendicular to this line, multiply by $e^{h_2 z^2}$ and absorb constants. This would give
$$
 \sum_{y:\,0\le u+x<1} c_y e^{-h_2 y^2}e^{2h_2 y z}=0\quad(z\in\mathbb R),
$$
where $c_y$ is the perpendicular component of the phase at $(x,y)$. The sum remains zero for complex $z$: its power series is absolutely convergent at every modulus by Gaussian tails, and every coefficient vanishes by differentiation at zero. Set $z=it/(2h_2)$, multiply by $e^{-it y_0}$ and average over $[-B_0,B_0]$ as $B_0\to\infty$. Since the $y$ are distinct and the coefficients absolutely summable, only the $y_0$ term survives. Thus every phase would lie in that line. But the lattice's horizontal projections contain all integer multiples of $\lambda^{-j}/(2\sqrt2\,\tau)$ for each positive integer $j$ since $\lambda^{-1}=\sqrt2-1$. Their strip phases are dense on the circle, a contradiction. This proves strict increase.

The endpoint limits follow already from EQ9b and CL3 by a diagonal choice of finite systems for a sequence of fixed $a$'s tending to the respective endpoint. The same argument allows changing $\tau$, so the endpoints are uniform. Joint continuity and strict increase then give continuity of the inverse by subsequences. For the upper bound of CL6 round up $(a_{\tau_M}(\xi)+\epsilon)M^2/v_M$ for fixed $\epsilon>0$ and use CL3 on each converging phase subsequence. For the lower bound suppose the target is met along a sequence with $A\le a_{\tau_M}(\xi)-\epsilon$. Fixed bounded $m$ gives zero limiting gain by EQ9's alias argument. Otherwise take a subsequence with $m\to\infty$ and both $A,\tau_M$ convergent. If $A\to0$ apply EQ9b; otherwise apply CL3 and strict increase. Both contradict the target. This argument does not assume that the finite optimal gain is monotone in the group length. $\square$

**Effectivity.** For computable positive $a$ and computable $\tau\in[1,\lambda]$, the integral defining the profile can be enclosed to arbitrary accuracy. For $Y\ge1$ retain all lattice coefficients $|b|,|c|\le5(Y+1)$, which include all points with $|x|\le1,|y|\le Y$ by solving the two coordinate equations. Deleting the rest costs at most
$$
 \frac{8 e^{-h Y^2/4}}{\sqrt{\pi h}\,Y(1-e^{-hY/12})}
$$
in expected modulus, by twice the deleted mass, the CL4 overlap bound and vertical spacing exceeding $1/6$. Truncate $W$ by its Gaussian tail. No exact equality test on the remaining strip endpoints is needed: remove neighborhoods of the finitely many endpoints of arbitrarily small total length. Away from these neighborhoods the index sets are decidable at sufficient precision; in each set the modulus of the normalized sum is Lipschitz in $W$ with constant at most $4\sqrt h\max |y|$, by differentiating the ratio before taking the modulus. This gives a finite mesh bound with elementary series enclosures. For a computable interior $\xi$ the inverse can be found by searching for pairs of rational endpoints with certified strict inequalities and arbitrarily small separation.

**A directly enclosed profile.** Away from the almost-saturated example of CL4 one obtains the stricter operational separation
$$
 .99319<\mathcal D_1(2)<.99345,\qquad
 .99628<\mathcal D_2(2)<.99653,\qquad
 a_1(.995)>2>a_2(.995). \tag{CL6a}
$$
Here are reproducible interval details for `repro/check_review_limits.py`. Use $w=W/\sqrt h$ so $24<h=8\pi^2/\kappa<25$, and keep $|w|\le1$, $|x|<1$, $|y|\le2$. The combined deletion cost is below $9(3/8)^{24}$ by the preceding tail estimate and the Gaussian tail. The two lattices each leave nine possible points, including zero. Enumerate their integer coefficients through absolute value 15, and partition the $U$ interval at the exact strip changes $-x,1-x$ in $(0,1)$, coalescing coincidences in $\mathbb Q(\sqrt2)$. On each subinterval the active set is fixed. Conjugation and $(U,w,x,y)\mapsto(1-U,-w,-x,-y)$ give symmetry after averaging the subintervals. For $0\le w\le1$ put $p_y\propto e^{-h(w-y)^2}$ over the active points and
$$
 F(w)=g_h(w)\sum_y p_y e^{2\pi i x}.
$$
The desired integrand is $|F|$. Since $p_y'=2h(y-E_p y)p_y$ and $p_y''=4h^2((y-E_p y)^2-\operatorname{Var}_p y)p_y$, the sums of absolute derivatives are at most $4h$ and $32h^2$. Using the Gaussian derivatives yields $|F''|\le (52h^2+2h)g_h\le32550 g_h$.

Use $n=4096$ equal panels on $[0,1]$. On a panel of length $l$ with $|F''|\le B$, a lower integral bound is $l|F(\mathrm{mid})|-B l^3/24$ by the modulus of the integral and Taylor expansion. An upper bound is the trapezoid on endpoint moduli plus $B l^3/12$: linear interpolation of the vector has norm bounded by interpolated norms, and the pointwise error is at most $B x(l-x)/2$ at distance $x$ from the left, by Taylor expansion there toward both endpoints. This uses no differentiability of the modulus at zero. By monotonicity of $g_h$ the sum of the panel $B$'s is at most $32550(n/2+3)$.

The implementation rounds outwards on the $10^{-76}$ grid. For step $d=1/(2n)$ propagate each weight $w_y(v)=e^{-h(v-y)^2}$ from $v=0$ by its first ratio $e^{h(2dy-d^2)}$, multiplying the ratio each step by $e^{-2hd^2}$. Initial exponentials use degree 48 at argument divided by 256 with twice the first omitted magnitude as error then eight outward squarings. For unit phases use degree 70 at an interval midpoint with the next absolute Taylor bound plus half the interval width. The argument brackets are rounded outward to $10^{-25}$. Compute complex component errors before taking lengths by integer squares, use positive denominator intervals, then average the exact strip lengths by enclosures. The verifier compares the resulting rational bounds with CL6a. These are **limiting** gains divided by the positive-rate no-CFO benchmark, not finite-sample simulations or the CL5 large-$A$ approximation.

**Evaluating the CL5 coefficient.** For $t=\sin^2(\pi x)$,
$$
 D(x)=\sqrt\pi\sum_{n\ge1}r_n t^n,\qquad
 r_1=1/2,\qquad r_{n+1}/r_n=(2n-1)^2/[4n(n+1)] .
$$
Indeed symmetrize $e^{-q/2}$ to $\cosh(q/2)$, substitute $z=\sinh(q/2)$, and obtain $\pi^{-1/2}\int_{\mathbb R}(1-\sqrt{1-t/(1+z^2)})\,dz$. Expand $1-\sqrt{1-v}$ in its positive series (differentiate and use the binomial series or the recurrence from $(1-v)f'=(1-f)/2$). The coefficient ratio is $(2n-1)/(2n+2)$. Integration by parts gives the ratio $(2n-1)/(2n)$ for consecutive integrals of $(1+z^2)^{-n}$, starting at $\pi$. The expansion may be integrated termwise by positivity. For $t<1$ the tail is bounded by the first omitted term divided by $1-t$. For $t=1$ the integral gives $D=2/\sqrt\pi$ directly by integrating $1-|z|/\sqrt{1+z^2}$. In particular $D\le2t/\sqrt\pi$. The exact floors of $10^{18}\Pi_M(16)$ below concern the finite **expression** in CL5, not values of the optimal finite-sample gain.

| $M$ | 34 | 41 | 68 | 82 | 96 | 198 | 406 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Floor | 1746166146418 | 203177077941 | 137 | 1753413980736 | 357479061058 | 1752183211330 | 24 |

### CL7. No universal interior profile at any fixed positive budget

For every fixed $a\in(0,\infty)$ the function $\tau\mapsto\mathcal D_\tau(a)$ is locally Lipschitz and has finite one-sided derivatives at each point of $(1,\lambda)$. Its derivative jumps satisfy
$$
 \boxed{\quad
 \partial_+\mathcal D_\tau(a)-\partial_-\mathcal D_\tau(a)>0
 \quad\Longleftrightarrow\quad 2\sqrt2\,\tau\in\mathbb Z[\sqrt2] .
 \quad} \tag{CL7}
$$
Here $\partial_\pm$ denote right and left derivatives in the **same oriented coordinate** $\tau$; off the displayed set they agree. Since the set is dense, the CL3 limit interval is nondegenerate at **every** fixed $a>0$, even restricting $\tau$ to any nontrivial subinterval. For every fixed $0<\xi<1$ the operational threshold coefficient in CL6 is likewise nonconstant on every such interval. The sharp strip edges come from the specified uniform bounded CFO prior. This conclusion is not asserted under smoothing of that prior.

**Proof.** Use CL6's periodization with $t=2\sqrt2\,\tau$, $s=t u$, $v=2\sqrt2 z/t$, and fixed lattice coordinates
$$
 X=b+c\lambda,\qquad Y=b-c/\lambda,\qquad b,c\in\mathbb Z .
$$
Take the fixed half-open fundamental parallelogram $P$ for shifts $(X,-Y)$ centered at zero with edges parallel to $(1,-1),(\lambda,1/\lambda)$. It has no vertical boundary segment. Removing the common phase in the modulus, the profile equals
$$
 \frac{1}{2\sqrt2}\int_P
 \left|\sum_{i:\,-X_i\le s<t-X_i} c_i(t,v)\right|ds\,dv,\qquad
 c_i(t,v)=e^{-2\pi i X_i/t}\, g_h\big(t(v-Y_i)/(2\sqrt2)\big).
$$
Here $i$ ranges over the fixed integer pairs. In a compact neighborhood of a chosen $t_0>0$, only bounded $|X_i|$ matter on $P$. For these indices the $Y_i$ are separated by a positive constant from one another since nonzero differences satisfy $|\Delta X\,\Delta Y|\ge1$. Consequently the sums over those indices of the suprema on the neighborhood and $P$ of $|c_i|$ and $|\partial_t c_i|$ are finite by Gaussian decay.

In a difference at $t=t_0\pm\epsilon$ first vary the coefficients with membership fixed at $t_0$; then vary membership at these new coefficients. The first term of this telescoping difference is Lipschitz and differentiable after integration. Indeed the sum with membership fixed is differentiable, and at $t_0$ it is nonzero for almost every $(s,v)$: for fixed $s$ it is a nontrivial analytic combination of distinct Gaussian translates in $v$, by the same independent-coefficient argument as in CL6. The active set is nonempty by density of the $X_i$. A nontrivial analytic function has isolated zeros, by expanding at a zero to the first nonvanishing coefficient, so the assertion follows by integration over $s$. The derivative may therefore pass under the integral by domination.

For the membership change only **right** endpoints $s_i=t_0-X_i$ move. For a finite set of moving indices their bands of width $\epsilon$ are disjoint for small enough $\epsilon$, since the $X_i$ are distinct. The omitted moving indices can be ignored up to an error in either difference quotient bounded by the vertical height of $P$ times the sum of their coefficient suprema, using the norm inequality and the band widths. This bound tends to zero along an exhaustion; all the stationary memberships in the first term remain in place. It also proves local Lipschitz control, without needing separation of the full set of endpoints. For each retained index substitute $s=s_i\pm\epsilon r$, $0<r<1$. Its quotient has a limit by dominated convergence: the membership-fixed sum has right and left limits by uniform summability, and the cross sections of $P$ have the same one-sided indicator limit at almost every $v$ since no side is vertical.

A right endpoint not meeting a left endpoint gives identical contributions to both derivatives: adding one term on the right changes the norm by the negative of the change when removing it on the left. A collision occurs exactly when some $j$ has $X_j=X_i-t_0$, possible precisely for $t_0\in\mathbb Z[\sqrt2]$. At a collision the two coefficients at $t_0$ have the **same phase**. After rotating this phase to one, let $b_0>0$ be the size of the term leaving membership at $s_i$ as $s$ increases, $a_0>0$ the size of the term entering there, and $Z$ the sum of all other active terms at that line. The right-derivative contribution minus the left-derivative contribution, before integrating over $v$ and the constant factor, is
$$
 |Z+a_0+b_0|-|Z+a_0|-|Z+b_0|+|Z|\ge0 .
$$
Indeed the norm along this real direction is convex, strictly so if $\operatorname{Im} Z\ne0$. The sign follows also directly: an increase in $t$ creates a band with **both** terms instead of just the entering term, and a decrease creates a band with **neither** instead of just the leaving term. The series of contributions is absolutely bounded by twice the earlier sum of suprema times the height.

For strictness choose the collision $X_i=t_0,X_j=0$ at $s_i=0$, whose vertical section contains an interval. The other active $X$ lie strictly between zero and $t_0$ and have dense phases. The imaginary sum is not identically zero on any interval, by independence of Gaussian translates as in CL6. Hence the integrated jump is strictly positive. Returning to $\tau$ multiplies derivatives by a positive constant. Density of $\mathbb Z[\sqrt2]$ follows from its arbitrarily small positive units and their multiples. This proves CL7. If the inverse coefficient at one $\xi$ were constant on an interval then the direct profile at that constant budget would be identically $\xi$ there, impossible. $\square$

## Audit implementation and scope

The script `repro/check_review_limits.py` checks finite algebra and enclosures, not asymptotic truth by extrapolation. Its BL tests use exact polynomial or rational witnesses. Its CL tests include a separate quadratic-field calculation of the nuisance projection and the lattice change of basis, exact rational inequalities proving the nonuniqueness example, and finite kernel and pair-integral tests. The log-likelihood, convergence, Gaussian reduction and clipping arguments above are analytic. CL5 resolves the three-time crossing **in the stated joint window** only. At arbitrary clock sets, unrestricted observation models or more extreme relative growth it gives no universal polynomial, exponent or limiting function.


**Additional certificate details.** In the CL1 finite bounds at $\gamma=1$ take $M=192,384$ and $m$ nearest $16 M^2/v_M$. For $F_j=E|1+W|^{2j}=\sum_{k=0}^j\binom jk^2 k!$, use $v_j\ge1/F_j$ from EQ9 and $v_j\le F_j/(j!)^2\le2^j/j!$ (expand $F_j/j!=\sum\binom jk/k!$). The fourth angular moment is at most $F_{2M}/(M!)^4$. These give a finite bound on $m$ and square-based bounds on all the expected absolute errors in CL1. For these two lengths one may enlarge the good radius to $M/3$: each $a_{\ell M}$ is bounded there by $(11/12)^{\ell M}$, using $e<11/4$. In the second-order log calculation the ignored Taylor terms on $|p_\beta-1|\le1/2$ cost at most $2a_M C+5 C^2+32a_M^3$ since $C\le1$. For directional derivatives of the normalized Gaussian posterior $f$ in one complex coordinate, the first three bounds $4,24,208$ follow by differentiating the product of the normalizer and $f$; each normalizer derivative divided by the normalizer is at most $2^j$. Smoothing the modulus at $2^{-80}$ yields second- and third-order bounds $40\cdot2^{80},880\cdot2^{160}$ by differentiating the norm, whose first three bounds on vectors of length at least $r$ are $1,1/r,6/r^2$. The script compares the resulting probability and replacement terms by exact fractions. This is a check of the Gaussian approximation to the **posterior modulus**, not a finite error claim for the separate coding comparison.

The Pell and projection checks use an independent ordered quadratic field implementation. For CL4, enclose $\pi/4=\arctan(1/2)+\arctan(1/3)$ by alternating sums. The CL5 coefficient test uses exact strip enumeration, alternating sine and reduced exponential series followed by interval squaring, and the positive $D$ recurrence with a geometric tail, rounding outwards on a $10^{-40}$ grid. It includes both signs and uses $D\le2/\sqrt\pi$ on terms with $|y|>1$. The CL7 collision check at $a=16,t=4,s=v=0$ isolates the single translate $X=1+\sqrt2$ with $0<X<4,|Y|<.58$. Its imaginary component per unit weight is $-\sin(\pi X/2)>.4$ by the sine chord bound. Every other active term has absolute imaginary contribution at most its weight, and their combined weights relative to this one are below $1/100$ by vertical spacing greater than $1/4$ and $192<h<200$. This finite example only checks one jump; the dense set is proved analytically.

Both invocations completed with assertions active:

    python -B -X utf8 repro/check_review_limits.py
    python -B -s -S -X utf8 repro/check_review_limits.py
    PASS BL4-6 CL1-7 | 1381 active systems; 346 cells; 2016 rows; 502 Pell witnesses; 493 strip points; distinct critical profiles; 7 exact overlap floors

