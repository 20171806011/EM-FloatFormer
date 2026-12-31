### Q5. Leading raw-ADC loss for arbitrary growing unitary mixing

Even a dense mixing matrix with no bounded packet description permits an aperture-independent *full* quantization theorem. It is not permissible just to quantize the matched outputs of a unitary inverse when the ADC actually precedes the inverse.

Use G7 with known unitary $U=U_n$ and measurements $C=UX+Z$ with post-channel variance $s>0$. Observe the labels $A_0=Q_\Delta X$ at the encoder and $B_0=Q_\Delta C$ at the decoder, using Q1's symmetric grid, including saturation (or its larger G2s cutoff). Here $X,C,A_0,B_0$ denote entire words; the target is still analog. Rates, tape and full risk are as in W.

**Theorem Q5.** For **any sequence of square unitaries**, the full endpoint is
$$
\mathcal D_{\Delta,U}(R)=b+C_Q\Delta^2+o(\Delta^2)
\tag{13t}
$$
with (9)'s coefficient and remainder uniform in the sequence. Every fixed finite mesh has a strictly positive gap above $b$. Neither a uniform local cost nor a single-letter formula at nonzero mesh is asserted here. The proof gives quantitative tools for a blind, packet-local result next.

#### Converse: put the analog record back inside the source cells

Write $A=E[X|A_0]$ and $m=E[X|W,B_0]$, where $W$ is the index with its coding tape. The entropy comparison of (11) holds with first information term $I(X;C|B_0)/n$. That term is exactly the scalar Q1 quantity: $U X$ is iid standard proper and the noise and ADC act independently on its coordinates. In particular the fixed-mesh assertion follows. The second, posterior KL in (11) is subtler. At nonzero mesh the posterior need **not** factor after conditioning on all source labels. Split the KL on $A_0$ and discard the nonnegative label term. For the remaining expected conditional KL, let $G_{A_0,m}$ denote the law of $\mathcal{CN}(m,bI)$ restricted and renormalized in the specified product cell. Then
$$
\begin{split}
E\,{\mathrm{KL}}(P_{X|A_0,W,B_0}\|G_{A_0,m})
={}& E\,{\mathrm{KL}}(P_{X|A_0,C}\|G_{A_0,m})\\
&-I(X;C|A_0,B_0).
\end{split}\tag{13u}
$$
To see this, insert $C$ in the true conditioning and split the log ratio at the old posterior. Given source labels the tape and message are independent of $X,C$; $B_0$ is a function of $C$. The Gaussian reference **has not changed** and retains the original $m$.

The information penalty in (13u) is $O(n\Delta^4)$ uniformly. Compare $P_{C|X,B_0}$ to the independent, cell-restricted variance-$s$ Gaussian noise channel with mean $U A$ at the specified $A_0,B_0$. Expected KL to any such reference dominates the information by the chain rule. In one real cell $I$ of a variance-$a=s/2$ Gaussian, restricted densities with means $z,z'$ have
$$
{\mathrm{KL}}(p_{z,I}\|p_{z',I})
\le\frac{(z-z')^2}{2a^2}\sup_{\theta}\operatorname{Var}_{\theta,I}(T)
\le\frac{(z-z')^2}{2a^2}\begin{cases}
\Delta^2,& I\text{ ordinary},\\
a,& I\text{ overflow}.
\end{cases}
\tag{13v}
$$
Indeed the log normalizer of the weights $e^{\theta t-t^2/(2a)}$ on $I$ has first derivative the mean and second derivative the variance by differentiation; expand to second order from $\theta=z/a$ to $z'/a$. For the last bound let $m_I$ be the restricted mean. Integration of $-(t-m_I)p'(t)$ gives $\operatorname{Var}(T)/a=1-[(t-m_I)p(t)]_{\partial I}\le1$, since the two endpoints straddle the mean and infinite boundary terms vanish.

Now $E\|U(X-A)\|^2=n(d_\Delta+o(d_\Delta))$ by Q1, $d_\Delta=\Delta^2/6$. Every real component of $U(X-A)$ has bounded fourth moment uniformly: $UA=E[UX|A_0]$ and apply Jensen to the Gaussian coordinate. On each overflowing axis of $C$, Cauchy–Schwarz and the individual tail $O(\Delta^{100})$ make the expectation in (13v) at most $O(\Delta^{50})$. Sum over axes, without bounding the probability that **some** axis anywhere saturates. This proves the penalty bound.

The true distribution in the first term on the right of (13u) is now a product of variance-$v$ Gaussians with means $(U^* C)_i/(1+s)$ restricted to the source cells, because the analog inverse restores the independent channel. The reference also factors. Use (10) on a uniform coordinate with $X_i,(U^* C)_i,m_i$ in fixed compacts and discard all other nonnegative terms. The squared complex score difference averaged over all coordinates tends to $1/b-1/v$ along any codes with risks tending to $b$: exactly as in (11) the cross moment is the risk up to $O(\Delta)$, since
$$
E\|U^*(C-E[C|B_0])\|^2/n=O(\Delta^2)
$$
and the residual $X-m$ is orthogonal to functions of $W,B_0$. All fourth moments at the uniform coordinate are bounded, so the compact restriction can then be removed. This uses no dimension-dependent Taylor estimate. With (13u), and making the rate and length errors $o(\Delta^2)$ along a putative violating sequence as in Q1, we recover the same two lower contributions as in (9). The argument works with the matrix sequence itself varying with $\Delta$.

#### A projected-moment lemma for raw samples

We give a more general upper bound than needed for (13t). Allow the actual channel to be
$$
C=g V X+Z,\qquad 1\le g\le g_{\max},
$$
where $V$ is any square unitary, including any diagonal carrier rotation. Use the larger symmetric cutoff of G2s to cover variance $g_{\max}^2+s$ (Q1's cutoff suffices for $g_{\max}=1$). Let $M_\Delta$ be the G2s real midpoint rule applied on every axis. Let $P$ here select **any** $m_0$ distinct source coordinates as rows, and $T$ be a complex $m_0$-by-$n$ matrix satisfying
$$
TT^*\le I,\qquad \|gTV-P\|\le \xi .
$$
Both matrices are deterministic or fixed by conditioning on calibration that is independent of **all** ordinary source symbols, their labels, receiver noises and synthesis draws. They are not chosen by inspecting the ordinary observations or their archive. Put
$$
X'=PX,\quad A'=PA,\quad
B=T M_\Delta(C)+\sqrt{s+d_\Delta}\,(I-TT^*)^{1/2}Z',
\tag{13w}
$$
where $Z'$ is independent standard proper Gaussian; a positive semidefinite square root is defined by unitary diagonalization. Other Gaussian syntheses with this same covariance suffice.

There is $r_\Delta=o(d_\Delta)$, independent of all sizes and matrices, with the following property. Each of the six empirical moments in W4 on $(X',A',B)$, in W4 order, differs from the corresponding nominal value
$$
(1,\ 1-d_\Delta,\ 1+s+d_\Delta,\ 1-d_\Delta,\ 1,\ 1-d_\Delta)
\tag{13x}
$$
by at most $C(\xi+r_\Delta)+y$ except with probability at most $C e^{-c m_0 y^2}$ for $0<y<y_0$. Normalized squared norms have uniformly bounded second moments even without the bound on $\xi$. Constants depend only on the fixed variance and gain bound. The six moments **need not be formed from independent rows**.

We prove this directly. All real coordinates in $M_\Delta(C)$ are independent, centered, have a common second moment $(g^2+s+d_\Delta)/2+o(d_\Delta)$ and a uniform exponential moment of their squares. These follow from iid proper Gaussian marginals, symmetry, G2s's scalar rounding calculation and $|M_\Delta(t)|\le |t|+\Delta$. In particular all statements here are marginal over the ordinary source. The source-only moments concentrate by W4 step 1, with means from orthogonality and Q1. Three elementary concentration arguments handle the rest.

**1. Quadratic forms.** If $L$ is a real matrix with at most $2m_0$ rows and bounded operator norm, and $D$ has independent centered coordinates with a uniform exponential moment of their squares, then
$$
P\big(\big|\|L D\|^2-E\|L D\|^2\big|>m_0 y\big)\le C e^{-c m_0 y^2},\qquad 0<y<y_0 .
$$
Here and in the next steps constants multiplying $y$ can be absorbed by changing $c,y_0$. A centered scalar with this moment has $E e^{zD_j}\le e^{Cz^2}$ for every real $z$: for small $z$ use W4 step 1, otherwise absorb $|zD_j|\le c D_j^2+C_c z^2$. Write $H=L^\top L$; its norm is bounded and $\sum H_{ij}^2=\operatorname{tr}(H^2)\le C m_0$. The centered diagonal sum has log moment generating function at most $C z^2\sum H_{ii}^2$ for $|z|\le z_0$ by W4's same Taylor estimate on $D_i^2-E D_i^2$.

For the off-diagonal sum, choose an independent fair random subset $S$ of indices by independent coins. The sum equals four times the conditional average of $D_S^\top H_{S,S^c}D_{S^c}$ given $D$, by counting the two endpoint events in each ordered pair. Jensen and conditional integration of $D_{S^c}$ bound the exponential moment by the average over $S$ of $E\exp(C z^2\|H_{S^c,S}D_S\|^2)$. With $M=H_{S^c,S}$ introduce an independent standard real Gaussian vector $G$. This last expectation is
$$
E\exp(\sqrt{2C}\,zG^\top M D_S)
\le E\exp(C'z^2\|M^\top G\|^2)
\le e^{C'' z^2 m_0}
$$
for small fixed $|z|$. Indeed in the singular-value coordinates the Gaussian integral is the product of $(1-2C'z^2\sigma_i(M)^2)^{-1/2}$, with bounded largest squared singular value and sum $O(m_0)$. Markov on both signs for each part proves the tail. The argument also gives variance $O(m_0)$ by the moment generating function at zero, or by expanding the centered square.

Apply this to the real representation of the two concatenated linear maps in (13w) and their independent entries. Its norm is uniformly bounded. The normalized expected squared norm of $B$ is
$$
s+d_\Delta+g^2\operatorname{tr}(TT^*)/m_0+o(d_\Delta)
=1+s+d_\Delta+O(\xi)+o(d_\Delta),
$$
since $PP^*=I$ and $\|g^2TT^*-I\|\le (g_{\max}+1)\xi$. This gives the side energy estimate and the stated bounded moments.

**2. The conditional rounding bias.** Define the vector function
$$
h(VX)= E[M_\Delta(C)|X]-g V X .
$$
It is uniformly Lipschitz as a function of the real vector $VX$. In one axis differentiate the variance-$a$ Gaussian kernel in its mean $\mu$. For scalar noise $N$ the derivative of the smoothed midpoint is
$$
E[(M_\Delta(\mu+N)-M_\Delta(\mu))N]/a .
$$
Its magnitude is uniformly bounded, because clipping is nonexpansive and midpoint rounding differs from clipping to the outer boundary by at most $\Delta$. Subtract the linear term and include $g\le g_{\max}$. Derivatives and Gaussian integration are justified by at most linear growth.

Each axis of $h$ is centered by symmetry, independent of the other axes and has root second moment $o(d_\Delta)$. On the unbounded midpoint lattice the uniform mean error given $X$ is $O(\Delta^3)$: Taylor expand the shifted Gaussian density in each cell and sum as in G2s, using that its first derivative integrates to zero and the sum of the suprema of the second derivative times $\Delta$ is bounded independently of the translation (bound each supremum by its cell average plus the integral of the absolute next derivative). Saturation changes the conditional expectation by a term of root second moment $O(\Delta^{25})$ by conditional Jensen, the unconditional fourth moment and the single-axis tail. Thus $E\|T h(VX)\|\le\sqrt{m_0}\,o(d_\Delta)$ by the trace bound.

For completeness, if $F$ is a differentiable real function of standard Gaussian $G$ with $\|\nabla F\|\le K$, then
$$
E e^{z(F(G)-E F(G))}\le e^{\pi^2 z^2 K^2/8}.
$$
Use Jensen with an independent copy $G'$ in place of the mean. Along $G'\cos\theta+G\sin\theta$ from $0$ to $\pi/2$, write the difference as the integral of the derivative. Apply Jensen to the uniform angle. For each angle the rotated vector and its derivative are independent standard Gaussians, so the derivative of $F$ has conditional exponential moment bounded by that of a centered Gaussian of variance $K^2$. This gives the formula with the factor $\pi/2$ in the exponent argument. Here it suffices to use smooth functions with bounded gradients. Apply it to the norm of $Th(VX)$, first using $(\|\cdot\|^2+\delta)^{1/2}$ and then sending $\delta\downarrow0$; the real standardization changes constants only. Thus $\|Th(VX)\|/\sqrt{m_0}\le o(d_\Delta)+y$ with the claimed probability. Likewise
$\|(gTV-P)X\|/\sqrt{m_0}\le C\xi$
except with probability $C e^{-c m_0}$ by the same argument and the expected squared norm bound $m_0\xi^2$ (trivial for $\xi=0$).

**3. Cross moments.** Conditionally on $X$, each centered raw output $M_\Delta(C)-E[M_\Delta(C)|X]$ has independent real axes with uniformly bounded exponential moments of their squares, by subtracting $M_\Delta(gVX)$ before centering and the same clipping bound. Include the independent synthetic Gaussian variables. The linear-form bound in step 1 therefore gives for either $Q=X'$ or $A'$
$$
P\{|\operatorname{Re} Q^*(B-E[B|X])|>m_0 y\mid X\}
\le 2\exp(-c m_0^2 y^2/\|Q\|^2)
$$
with the natural zero convention. Outside an event of probability $C e^{-c m_0}$ the denominator is at most $C m_0$ by the source moments. Step 2 and Cauchy–Schwarz allow replacing $E[B|X]$ here in the empirical cross moment by $X'$ at cost $C(\xi+o(d_\Delta)+y)$. The remaining two moments are source-only. Taking the finite union and enlarging $r_\Delta$ proves (13x)'s assertion. In particular no factor $\sqrt{n/m_0}$ is incurred by projecting a large packet onto a small block. $\square$

#### Attainment of (13t)

Take $m_0=n,\ T=U^*$ and $g=1,V=U$. Use W4 with the nominal moments (13x) and **one** inner code, with no tuple repair needed at full read. More explicitly set $R'=R-2z$ with $z=o(d_\Delta)$ positive but dominating $r_\Delta$ as in G2s. For fixed small $\Delta$ let $n\to\infty$. W4 steps 2–4 require only the empirical moments above and independence of the original sphere from the data: the winning cosine and inner products meet the same estimates outside width $C r_\Delta$, the expected recovered risk differs from (6) by $O(r_\Delta+n^{-1/2})$ by integration and the norm bounds, and the chance of a wrong label match at rate $R'+z$ tends to zero. The latter changes the prediction only through a bounded normalized codeword difference. The cost at (13x) has the expansion (9) by the computation in G2s. Rates are strictly feasible and the constants were independent of $U,n$. This proves (13t). $\square$

The exact single-letter Q4 analysis used additional product structure at fixed mesh. Equation (13t) is a uniform leading full-risk expansion despite a possible **absence** of that structure, not a claim of product structure after raw rounding.
