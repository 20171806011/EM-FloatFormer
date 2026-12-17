# M2 on and above the critical ray

Let $r^2=\varepsilon$, $\sigma=\kappa r$, $F(s)=s+\delta e^s$, $d(s)=1+\delta e^s$, $D^2=\mathbb E d(S)^2$, and $e=(\kappa D)^2-1$. We take $\delta\in\{0,1\}$ and the product priors in the question. Write $N$ for the number of possible messages. Actions may depend arbitrarily on the message, the query and independent seeds. All results concern a single read. Constants below are uniform on $0\le e\le 1/4$.

## A critical window with an explicit code

Set $n_1(r)=r^{-12/7}$ and $n_0(r)=r^{-4/3}$. There is a continuum protocol with affine readouts and

$$N\le C\big(n_\delta(r)+e/r^2\big),\qquad 0\le e\le 1/4. \tag{1}$$

In particular, a ray approaching the threshold from above with $e\asymp r^\nu$, $\nu>0$, has upper slope $\max(6/7,1-\nu/2)$ for $\delta=1$ and $\max(2/3,1-\nu/2)$ for $\delta=0$. For fixed positive $e$ this result controls the prefactor of $r^{-2}$. The distinction between a shrinking window and a fixed supercritical ray matters here.

**Proof.** Take $\gamma_1=2/7$, $\gamma_0=2/3$, and $p=\max(2e,r^{\gamma_\delta})$. For small $r$, $r\le p\le1/2$. Give the strip $Z\le p$ its own messages. Midpoint quantization of $Z,F(S)$ at step $r/4$ uses $O(p/r^2)$ messages there and has conditional risk at most $r^2/4$ at every query. On the complement use a left anchor $s_i$, slope $d_i=d(s_i)$ and intercept $c_i=F(s_i)-d_i s_i$. Cache the anchor and a midpoint quantization $q$ of $Z-d_iV$ at step $\Delta=r\sqrt p/4$. Read with $a=t$ and output $q+d_iY-tc_i$. For $\delta=1$, use anchor width $h=\sqrt{r\sqrt p}/4$. As $F''\le2$, the deterministic error is at most $\Delta/2+h^2\le r\sqrt p/2$. For $\delta=0$ one anchor suffices and the Taylor remainder vanishes. On the complement the noise contributes at most $(1-p)\kappa^2D^2r^2$ to unconditional risk by independence of $S,Z$, the centering of $G$, and $d_i\le d(S)$. The sum of all contributions divided by $r^2$ is at most

$$p/4+(1-p)(1+e)+p/4\le 1+e-p/2\le1.$$

The complement uses $O(r^{-3/2}p^{-3/4})$ messages in the curved case and $O(r^{-1}p^{-1/2})$ in the affine case. Monotonicity in $p$ bounds these by $O(n_\delta(r))$ and the strip costs $O(n_\delta(r)+e/r^2)$. At $e=0$ this is the [baseline critical-strip construction](../m2_m3_exact_frontier/README.md).

## Sharp converse for readers with a bounded number of affine pieces

Suppose each of the two endpoint decoders, as a function of its one real observation, is affine on at most $K$ intervals, for each message and independent seed. The coefficients, breakpoints and jump sizes can all depend on the protocol and on $r$. Null endpoint values do not affect positive-noise risk. Other query decoders have no restriction. Then, with constants uniform on $0\le e\le 1/4$,

$$ NK\ge c\,e/r^2,\qquad
 N\ge \begin{cases}
 c\,r^{-12/7}K^{-3/7}&(\delta=1),\\
 c\,r^{-4/3}K^{-1/3}&(\delta=0).
 \end{cases} \tag{2}$$

For every fixed $\kappa D>1$ the first inequality still holds with a constant depending on $\kappa$. In particular the optimal count with affine endpoint readers ($K=1$) is $\Theta(n_\delta(r)+e/r^2)$ throughout this critical window. The upper bound in (1) even uses affine readers at all queries. For $K=r^{-o(1)}$ the same exact exponents follow. In this class any fixed supercritical ray has slope one and the equality slopes are exactly $6/7$ and $2/3$, respectively. For unrestricted readers (2) puts a necessary growth rate on the number of affine pieces in any such implementation. It allows arbitrary measurable cache cells and independent shared randomness.

### Gaussian smoothing and the weighted source volume

Fix the seeds and one message. For endpoint $i\in\{0,1\}$ let $f_i$ be the readout, $a_i$ its action, $y_i=v-a_i s$, $g_i(y)=\mathbb E f_i(y+\sigma G)$, and $c_i=g_i'(y_i)$. Each $f_i$ has at most linear growth, with constants allowed to depend on the message and seeds. Differentiation of the Gaussian kernel gives $\sigma c_i=\mathbb E[G f_i(y_i+\sigma G)]$. The squared conditional risk $R_i$ therefore satisfies, by Cauchy–Schwarz,

$$R_i\ge E_i^2+\sigma^2 c_i^2,\qquad E_i=z-iF(s)-g_i(y_i). \tag{3}$$

Define $U=E_0^2+E_1^2$ and $W=\sum_{i=0}^1(d(s)^2-c_i^2)_+$. We show that for all $u>0$,

$$ \mathbb E[ W\,\mathbf1_{U\le u}]\le C NK u . \tag{4}$$

For a fixed $i$ keep the partner sensor mean $y_{1-i}$ fixed and use coordinates $(s,y_{1-i},z)$ with unit Jacobian. Set $b=a_1-a_0$ and

$$J(s)=E_0-E_1=F(s)-g_0(y_0)+g_1(y_1),\qquad J'(s)=d(s)-b\,g_i'(y_i).$$

Indeed $y_0=y_1+bs$ if $y_1$ is held fixed, and $y_1=y_0-bs$ if $y_0$ is fixed. Since $|b|\le1$ and $d\le3$,

$$(d^2-c_i^2)_+\le 6(d-|c_i|)_+\le6(J')_+.$$

On $U\le u$ we have $|J|\le\sqrt{2u}$, and at each fixed $(s,y_{1-i})$ the possible $z$ lie in an interval of length at most $2\sqrt u$ from $|E_0|\le\sqrt u$. On each interval where $J$ increases, the integral of $(J')_+$ over $|J|\le\sqrt{2u}$ is at most $2\sqrt{2u}$ by the fundamental theorem of calculus. The next lemma gives $O(K)$ monotonicity intervals. We may integrate over the full slice containing the retained points since the integrand is nonnegative. The primary coordinate $y_{1-i}$ ranges over a bounded interval and the joint source density has a uniform upper bound. Summing over $i$, all $N$ messages and averaging over the frozen seeds proves (4).

### Monotonicity after Gaussian convolution

Here is a proof of the $O(K)$ bound uniform in the sensor spacing and noise level. For $b=0$ we have $J'=d>0$. For $b\ne0$, write $y=y_i$ along the slice. It is an invertible affine function of $s$ with slope either $b$ or $-b$. Thus $J'$ as a function of $y$ equals

$$H(y)=1+A e^{\alpha y}-b\,g_i'(y),\qquad \alpha=\pm1/b,\ A\ge0.$$

Let $u_1,\ldots,u_m$ be the distinct knots of $f_i$, $m\le K-1$. The function is a sum of an affine function, translated hinges and translated steps, up to null point values. After Gaussian convolution $g_i'$ is a constant plus a linear combination of $\Phi((y-u_j)/\sigma)$ and $\phi_\sigma(y-u_j)$, where $\phi_\sigma$ is the centered normal density at variance $\sigma^2$. Differentiating once more gives

$$ e^{y^2/(2\sigma^2)} H'(y)= A\alpha e^{y^2/(2\sigma^2)+\alpha y}
          +\sum_{j=1}^m P_j(y)e^{\lambda_j y},\qquad
 \deg P_j\le1,\quad \lambda_j=u_j/\sigma^2. \tag{5}$$

If $A>0$, apply the commuting operators $(\partial_y-\lambda_j)^2$ for all $j$. Each polynomial-exponential term vanishes. The remaining result is the exponential of the quadratic in (5) times a nonzero polynomial of degree $2m$. Each first-order operation raises this degree by one, with leading factor $1/\sigma^2$. The final expression has at most $2m$ distinct real zeros. For any differentiable function $h$, $(\partial_y-\lambda)h=e^{\lambda y}(e^{-\lambda y}h)'$, so Rolle's theorem bounds the zero count of $h$ by one plus that of the transformed function whenever the latter has finitely many zeros. Reversing the $2m$ operations bounds the zero count in (5) by $4m$. One more use of Rolle bounds the number of zeros of $H$ by $4m+1$.

If $A=0$ and the sum in (5) is nonzero, keep a nonzero $P_j$ and apply the operators for every other nonzero term. The surviving polynomial times its exponential is nonzero of degree at most one, because the $\lambda_j$ are distinct. Reversing Rolle bounds the zeros of (5) by $2m-1$ and the zeros of $H$ by $2m$. If (5) vanishes identically, $H$ is constant, which gives one monotonicity interval for $J$. All cases allow at most $4K+2$ intervals. Constants in this count are independent of how close two knots are.

### Risk and bit count

Write $B=\mathbb E U$. Since $0\le W\le18$, (4) and Markov's inequality imply

$$ \mathbb E W\le C NK u+18B/u\le C'\sqrt{NKB} \tag{6}$$

where the second bound takes $u=\sqrt{B/(NK)}$. At $B=0$ the bound follows by $u\downarrow0$. Taking expectations in (3) and summing the two endpoints gives the budget

$$ B+2er^2\le\kappa^2 r^2\,\mathbb E W\le C'\kappa^2r^2\sqrt{NKB}. \tag{7}$$

Completion of the square in $\sqrt B$ gives $NK\ge c e/(\kappa^4r^2)$. Dropping the nonnegative $2er^2$ also yields $B\le C\kappa^4 NK r^4$.

For clarity, the independent lower bound on $B$ uses the *noiseless* endpoint problem. Keep the same cache and actions and evaluate the deterministic maps $g_i$ at the exact sensor means. Its total endpoint risk is $B$. At $\delta=0$, fixing $s,v$ and the seeds leaves at most $N$ possible estimates for the independent uniform $z$ at query zero. The mean squared distance to $N$ reconstruction points is at least $1/(12N^2)$ by intervals of nearest points and convexity of the cube. Thus $B\ge c N^{-2}$. At $\delta=1$, the event $U\le 2B$ has mass at least one half. In one message its $z$-sections have length $O(\sqrt B)$ and its $(s,y_0)$ projection satisfies $|F(s)-g_0(y_0)+g_1(y_0-bs)|\le 2\sqrt B$. The [uniform curvature sublevel estimate, Section 4](../m2_m3_exact_frontier/NO_LOG_PROOF.md) bounds that projection's area by $O(B^{1/4})$, uniformly in the readouts, actions and seeds. For $B\ge1$ the same bound follows from bounded support. Summing over messages and averaging seeds gives $1/2\le C N B^{3/4}$, so $B\ge c N^{-4/3}$. If $B=0$, applying the same sublevel argument at arbitrary positive tolerances and sending them to zero rules it out. Combining these estimates with (7) proves (2).

## What the damped tangent can achieve

For a local affine approximation of slope $d$, a fixed gain $c$, and an arbitrary linear term already stored in the scalar invariant, the residual slopes at the two endpoints differ by $d-c(a_1-a_0)$ up to sign. At least one has magnitude $\ge(d-|c|)_+/2$. Even allowing separate offsets at both endpoints, a uniformly distributed source displacement on a bin of width $h$ contributes mean squared residual at least $h^2(d-|c|)_+^2/48$ at one endpoint in this local model. Shrinking the gain by a fixed amount consequently requires $h=O(r)$ there. The weighted volume proof makes the count precise across source cells, for nonuniform priors, and with different endpoint gains. The unrestricted model allows readers with arbitrarily many pieces, so the class converse alone cannot determine the fixed-ray transition for those readers.

## Arbitrary nonlinear readers with regular action curves, affine target

The following independent converse restricts the action as a function of the query. The readout and encoder may be arbitrary measurable maps. For $\delta=0$, fix $\kappa>1$. Suppose $a_m(t)$ is twice continuously differentiable, $|a_m'(t)|\ge l>0$, and for almost every $(\omega_v,\omega_z)$ each level of $a_m(t)\omega_v+t\omega_z$ has at most $J$ preimages. These conditions apply to every message and seed with $l,J$ fixed as $r\downarrow0$. In the multiplicity assumption it also suffices to count preimages with nonzero derivative. Examples include $a=t$, affine rescalings of either orientation with slope bounded away from zero, and strictly convex or strictly concave monotone curves with $|a'|\ge l$. Then $N\ge c_{\kappa,l,J} r^{-2}$. In particular its exact supercritical exponent is one whenever the class contains $a=t$, by using direct quantization and ignoring the read.

**An oracle and its Fourier estimate.** Use a uniform query independent of all other variables. Freeze the seeds and put $c(t)=1/a_m'(t)$ within each message. For $W=V-a_m(t)S$ give the decoder the extra scalar $Q=Z-tS-c(t)W$. Denote the subprobability density of $(Q,Y)$ for this message and fixed query by $w_m(q,y;t)$, and the subprobability source density by $f_m(s,v,z)=\rho(s,v,z)\mathbf1_{M=m}$. A Fourier transform in $(q,y)$ gives, with conjugate variables $(\eta,\xi)$,

$$ \widehat w_m(\eta,\xi;t)=e^{-\sigma^2\xi^2/2}
 \widehat f_m(-a_m(t)\omega_v-t\omega_z,\omega_v,\omega_z),\qquad
 \omega_z=\eta,\quad\omega_v=\xi-c(t)\eta .$$

For each $t$, the transformation from $(\xi,\eta)$ to $(\omega_v,\omega_z)$ has absolute determinant one. Holding $(\omega_v,\omega_z)$ fixed, the derivative of the first spatial frequency in $t$ is $-a_m'(t)\omega_v-\omega_z=-a_m'(t)\xi$. Thus $\xi^2 e^{-\sigma^2\xi^2}\le (C/(l\sigma))|a_m'(t)\xi|$. The one-dimensional change of variables with multiplicity at most $J$, followed by Plancherel, yields

$$ \sum_m\int_0^1\int_{\mathbb R^2}|\partial_y w_m|^2\,dq\,dy\,dt
 \le \frac{C J}{l\sigma}\sum_m\|f_m\|_2^2
 =\frac{C J}{l\sigma}\|\rho\|_2^2. \tag{8}$$

The change of variables follows by splitting the open set where the derivative is nonzero into its countably many monotone components. Points of zero derivative carry zero weight. The density in $(q,y)$ exists since $Q$ has coefficient one on $Z$ and the independent Gaussian smooths in $y$. Plancherel can equivalently be applied with finite frequency cutoffs followed by monotone convergence. The constants in (8) are uniform over the seeds.

**Why the posterior Gaussian score disappears.** Write $H=\mathbb E[G\mid Q,Y,t,M,\text{seeds}]$. Gaussian differentiation gives $H w_m=-\sigma\partial_y w_m$ almost everywhere. Also $\mathbb E H^2\le1$ and $\mathbb E H^4\le3$ by conditional Jensen. Take the original estimate and form $\widehat Q=\widehat T-c(t)Y$. Its root mean squared error is at most $(1+\kappa/l)r$. Choose $A>1$, and consider the event $|Q-\widehat Q|\le A r$, $|Y|\le3$. For each fixed seed, its volume in $(m,t,q,y)$, with counting measure on messages, is at most $12N A r$ since $\widehat Q$ involves $m,t,y$ and the seeds alone. By (8) and Cauchy–Schwarz, the contribution of this event to $\mathbb E|H|$ is at most $C_{l,J}\sqrt{NA r\sigma}$. The complement contributes at most $(1+\kappa/l)/A+o(1)$ by Markov, Cauchy–Schwarz and the Gaussian tail beyond the bounded noiseless range of $W$. The same bounds hold after averaging the seeds. Along any sequence with $N r^2\to0$, take $A\to\infty$ sufficiently slowly. This gives $\mathbb E|H|\to0$ and $\mathbb E H^2\to0$ by interpolation with the fourth moment.

Finally $T=Q+c(t)Y-c(t)\sigma G$. Even an oracle-aided estimator has risk at least its expected conditional variance,

$$\sigma^2\big(\mathbb E c(t)^2-\mathbb E[c(t)^2H^2]\big).$$

Here $M$ and the seeds are independent of the uniform query. For each message curve, $a_m'$ has constant sign, so $\int_0^1 |a_m'|\,dt\le1$ by the bounded action interval. Jensen gives $\int_0^1 c(t)^2\,dt\ge1$. Also $|c|\le1/l$. The risk is consequently at least $\kappa^2 r^2(1-o(1))$ on any sequence with $Nr^2\to0$, contradicting the assumed risk for $\kappa>1$. A failure of the asserted uniform lower bound would furnish exactly such a sequence. The frequency change in (8) uses $F(s)=s$ and the stated action regularity.

**Curved sources localized by the cache.** The same regular-action conclusion holds with arbitrary nonlinear readouts at $\delta=1$ and $\kappa D>1$ if, for each original message and seed, its source states lie almost surely in a prescribed $s$-interval of width at most $C_0\sqrt r$, with fixed $C_0$. Subdivide each such interval into $j$ shorter intervals and grant the refinement as an additional message, multiplying $N$ by at most $j$. Keep the original actions. At the new left anchor $s_i$ use the affine tangent $d_i s+k_i$; its error from $F(s)$ is at most $C_0^2r/j^2$. Thus the same estimate, viewed as an estimate of $Z-t(d_i S+k_i)$, has root mean squared error at most $(1+C_0^2/j^2)r$. Subtracting the known intercept in the oracle only translates the $q$ coordinate. In (8) use $c=d_i/a_m'$, replace $t\omega_z$ in the frequency by $t d_i\omega_z$ and the absolute derivative is again $|a_m'\xi|$. The same multiplicity bound holds since $d_i>0$ is fixed within each refined message. The posterior-score argument goes through with $|c|\le3/l$, and $\mathbb E c^2\ge\mathbb E d_i^2\to D^2$ by uniform continuity of $d$. Given $\kappa D>1$, choose a fixed $j$ large enough that $1+C_0^2/j^2<\kappa D$. Then $Nr^2\to0$ would still imply $jNr^2\to0$ and contradict the risk bound. This argument applies in particular to $a=t$ with an explicitly cached tangent-scale anchor.

## Prescribed action $a=t$ for the curved target

With the action $a=t$ at every message and query, every measurable encoder and readout satisfies $N\ge c_{\kappa}r^{-2}$ on a fixed ray $\kappa D>1$. The matching direct cache can take this prescribed action. We prove the converse by contradiction along any sequence with $Nr^2\to0$. Give $t$ the independent uniform distribution and condition throughout on the independent protocol seeds, integrating the estimates over seeds at the end.

Partition $s$ into intervals $i$ of width at most $h$, with $O(1/h)$ intervals, and choose tangent lines $d_i s+c_i$ at the left anchors. Define $R_i(s)=F(s)-d_i s-c_i$, so $|R_i'|\le 2h$. In addition to $M,Y,t$, grant the decoder $i$ and the noisy oracle
$$
 W=q_t+\tau Z',\quad q_t=z-d_i v-tR_i(s),\quad \tau=\lambda\sigma,
$$
where $Z'$ is an independent standard Gaussian and $0<\lambda\le1$. Let $X_t=v-ts$. Then $T_t=q_t+d_iX_t-tc_i$. With $w=w_{m,i,t}(w_0,y)$ the **unnormalized** joint density of the message, slab and observations $W,Y$, the normalized score $H=\sigma\partial_y w/w$ equals $-\mathbb E[G\mid M,i,W,Y,t,\mathrm{seeds}]$ wherever $w>0$. Its fourth moment is at most 3. The oracle MMSE for $W+d_iX_t-tc_i$ is $\sigma^2(\mathbb E d_i^2-\mathbb E d_i^2 H^2)$ by conditional orthogonality. The physical estimate already attains RMS at most $r+\tau$ for this quantity, by the triangle inequality.

Here is a bound on $\mathbb E|H|$. Write $f_{m,i}(s,v,z)$ for the restricted source density at fixed seeds. The cells are disjoint, so $\sum_{m,i}\|f_{m,i}\|_2^2\le C$. Use frequencies $\eta,\xi$ of $W,Y$, respectively, and denote by $\widehat f_s$ the Fourier transform in $v,z$ at fixed $s$ and cell. Then
$$
 \widehat w(\eta,\xi)
 =e^{-(\tau^2\eta^2+\sigma^2\xi^2)/2}
  \int \widehat f_s(\xi-d_i\eta,\eta)
         e^{it(\xi s+\eta R_i(s))}\,ds .
$$
Take a fixed smooth compactly supported cutoff $\chi$ equal to 1 on $[-1,1]$ and zero off $[-2,2]$. Write $M_0\ge1$, $B=8hM_0/\tau$, $L_0=\chi(\xi/B)$, and $U=\chi(\tau\eta/M_0)$. Split the derivative using the multipliers $L_0,(1-L_0)(1-U),(1-L_0)U$.

For the first piece its total $L^1(dw_0\,dy)$ norm is at most $CB$ times the cell mass. Indeed the derivative of the convolution kernel for $L_0$ has $L^1$ norm $B\|(\check\chi)'\|_1$, and $w$ is nonnegative. For the second piece the bound is $C b(M_0)/\sigma$ times the cell mass, where $b(M_0)\to0$. To see this, convolve the noiseless joint measure with the two separate filtered Gaussian kernels. The $y$-derivative kernel has $L^1$ norm $O(1/\sigma)$ since $1-L_0$ is the identity minus an $L^1$-bounded convolution. On rescaling the oracle coordinate, $(1-\chi(\theta/M_0))e^{-\theta^2/2}\to0$ in Schwartz space, hence its inverse transform tends to zero in $L^1$.

On the support of the third multiplier $|\xi|\ge B$ and $|\eta|\le2M_0/\tau$, so $|\xi+\eta R_i'(s)|\ge|\xi|/2$. On each slab $s\mapsto \xi s+\eta R_i(s)$ is therefore monotone. Change variables in the last displayed integral, apply Plancherel over real $t$, and bound the integral on $t\in[0,1]$ by the full integral. For the squared $L^2$ norm of the third derivative piece $D_3$ this gives
$$
 \sum_{m,i}\int_0^1\|D_3\|_2^2\,dt
 \le C\sum_{m,i}\int |\xi|e^{-\sigma^2\xi^2}
          |\widehat f_s(\xi-d_i\eta,\eta)|^2\,ds\,d\xi\,d\eta
 \le C/\sigma .
$$
The last step uses the unit-Jacobian shear separately for each cell and Plancherel in $v,z$.

The original risk bound gives $\|W-(\widehat T_t-d_iY+tc_i)\|_2\le r+3\sigma+\tau$. For $K\ge1$, keep $|W-(\widehat T_t-d_iY+tc_i)|\le Kr$ and $|Y|\le L+2$, where $L=\log 2$. The discarded probability is $O_\kappa(K^{-2})+o(1)$ by Markov's inequality and the Gaussian tail. Its contribution to $\mathbb E|H|$ is $O_\kappa(K^{-1})+o(1)$ by Cauchy–Schwarz. The retained region has total Lebesgue volume $O(NKr/h)$ in $(m,i,t,w_0,y)$ with counting measure on the discrete indices. Each fixed $m,i,t,y$ allows just one oracle-coordinate interval of length $2Kr$. Multiplying the three derivative bounds by $\sigma$ and using Cauchy–Schwarz on the third piece now gives
$$
 \mathbb E|H|\le C_\kappa/K+o(1)+C h M_0/\lambda+C b(M_0)
                 +C\sqrt{NKr\sigma/h}.
$$
All estimates are uniform over the seeds, and probability bounds use the original risk averaged over them.

For fixed $\lambda>0$, take $K,M_0$ large and then $h$ small. Along the hypothesized sequence the last term vanishes for each such fixed choice. Interpolation gives $\mathbb E H^2\le 3^{1/3}(\mathbb E|H|)^{2/3}$. Since $1\le d_i\le3$ and $\mathbb E d_i^2\to D^2$ as $h\to0$, the oracle risk comparison forces $1/\kappa+\lambda\ge D$. Sending $\lambda\downarrow0$ contradicts strict supercriticality.

## A universal cutoff from nested Gaussian overlaps

For both priors and both curvatures, every measurable protocol on a fixed ray with
$$
                    \kappa D\ \ge\ 409/100
$$
has $N\ge c_\kappa r^{-2}$ for sufficiently small $r$. Quantizing $Z,F(S)$ directly gives the matching upper order. Independent shared seeds are allowed. The number $4.09$ is a sufficient cutoff. The argument uses two states and many nested groups of queries. The overlap of their Gaussian laws is larger for the inner groups.

### Selecting all prefix budgets with a single test

Use $P=\lceil r^{-2}\rceil$ queries $j/P$ for $0\le j<P$. Split the source $s$-axis into finitely many positive-mass intervals of probabilities $\pi_i$ and put $m_i=\inf_i F'$, $D_*^2=\sum_i\pi_i m_i^2$. These partitions can make $D_*$ arbitrarily close to $D$. One interval and one realization of all independent seeds have conditional grid-averaged risk at most $\tau^2=r^2m_i^2/D_*^2$, by integrating over intervals and seeds. Write $\mu_m$ for the uniform query distribution pushed forward to the actions of message $m$. For a state $x$ let $\nu_x$ be the same discrete measure weighted by conditional risk divided by $\tau^2$. Its expected total mass on the chosen interval is at most 1.

Fix $A<1$ close to 1 and then $\ell>0$ with $A[2(1+\ell)+1]/3<1$. Retain a query at $x$ if, for its action $\alpha$, every prefix $I=[\alpha,\alpha+h]$, $0<h\le\ell$, satisfies
$$
             p=\mu_m(I)\ \ge\ A(2h+\nu_x(I))/3.                 \tag{9}
$$
For each failing action atom choose a violating prefix. Starting with the leftmost remaining failing atom, select its prefix and skip all atoms covered there. The selected intervals are disjoint and cover all failing atoms. Their total length is at most $1+\ell$. Summing the failed tests and averaging over states bounds the lost joint probability by $A[2(1+\ell)+1]/3$. The test is measurable since the actions form a finite list and prefix masses are constant between successive action atoms. There is a fixed query $t_0$ at which a positive fraction of the chosen slab is retained. The fraction is uniform in $r$.

### Nested collision inequalities

For this group of states, bin the primary mean $v-a(m,t_0)s$ at width $\eta\sigma$, with fixed $\eta>0$ small. Take two states of one message and bin, and set $u=|s-s'|$. Put $d_j=j/64$ for $1\le j\le256$. If $u\ge4\sigma/\ell$, every $h_j=d_j\sigma/u$ is a legal prefix length. Write $I_j=[\alpha,\alpha+h_j]$, $p_j=\mu_m(I_j)$. At queries in $I_j$ the two means differ by at most $(d_j+\eta)\sigma$. Use the Gaussian overlap
$$
 H(d)=\tfrac12e^{-d^2/8}\mathbb E[\operatorname{sech}(dG/2)] .
$$
Pointwise minimization of the sum of two risks gives $R_t(x)+R_t(x')\ge H(d_j+\eta)(\Delta z-t\Delta F)^2$ on $I_j$, by completing the square in the two Gaussian densities. [Baseline two-state argument](../m2_m3_exact_frontier/RAY_LOWER.md)

Take decreasing positive weights $w_j<H(d_j)$, constructed below. Finiteness and continuity allow a single $\eta>0$ so that $w_j\le H(d_j+\eta)$ for all $j$. Define the positive linear functional
$$
 L_j(B)=w_jB_j+\sum_{k<j}(w_k-w_{k+1})B_k .
$$
In a prefix with $k=Pp_j$ queries, the sum of squared deviations from any center, divided by $P$, is at least $(p_j^3-p_j/P^2)/12$. Indeed the variance of $k$ distinct grid values is at least $(k^2-1)/(12P^2)$ by the pairwise variance identity and comparison with consecutive indices. Apply this to the squared target differences, with $|\Delta F|\ge m_i u$. Decomposing the lower staircase on $I_j$ into nonnegative multiples of prefix indicators gives
$$
 2\tau^2(3p_j/A-2h_j)
 \ \ge\ m_i^2 u^2 L_j(p^3-p/P^2)/12.                          \tag{10}
$$
The left side bounds the integrated risk sum from above by (9) for the two states. Each prefix variance on the right has a nonnegative coefficient.

Set $M_j=p_j u/\sigma$. After dividing by $2\tau^2\sigma/u$, (10) gives
$$
 3M_j/A-2d_j\ \ge\ {(\kappa D_*)^2\over24}
                 \left[L_j(M^3)-O(r)\right].                   \tag{11}
$$
The subtracted term is at most $w_1(u/\sigma)^3/P^2=O_\kappa(r)$, uniformly since $u\le\log 2$. The diagonal term $w_jM_j^3$ shows that any feasible $M_j$ remains bounded for $A$ near 1, $D_*$ near $D$ and small $r$.

### Exact finite obstruction and its stability

At $\kappa D\ge K_0=409/100$, the limit-point system with $A=1,D_*=D,r=0$ would imply for $j=1,\ldots,256$
$$
 M_j\ \ge\ b_j+c_jM_j^3,\qquad
 c_j=K_0^2 w_j/72,\qquad
 b_j=2d_j/3+(K_0^2/72)\sum_{k<j}(w_k-w_{k+1})M_k^3.           \tag{12}
$$
Also $0\le M_{j-1}\le M_j$. Build certified lower bounds on earlier $M_k$ and substitute them on the right to obtain $\underline b_j$. The maximum of $x-c_jx^3$ on $x\ge0$ is $2/(3\sqrt{3c_j})$, so $27c_j\underline b_j^2>4$ excludes the prefix. Otherwise start at the previous mass lower bound and iterate $x\mapsto\underline b_j+c_jx^3$ up to 400 times, rounding down to multiples of $10^{-8}$ and retaining the larger of successive lower bounds. Monotonicity gives a valid bound at every iteration.

The integer certificate first excludes index 249, at $d=249/64$. Its lower bound at the preceding index is $582945541/10^8$, and $27c_{249}\underline b_{249}^2-4>571471/10^9$. To reconstruct the weights, integrate on $[0,8]$ the decreasing function $2e^{-(x^2+d x)/2}/(1+e^{-dx})$ by right endpoints at spacing $1/384$. The discarded tail is positive. Multiply by $e^{-d^2/8}\,250/627$, using $\sqrt{2\pi}<627/250$. In all exponentials enclose the argument on the mesh $1/4096$. Alternating Taylor sums of orders three and four enclose $e^{-1/4096}$. Iterated multiplication with integer rounding outward at scale $10^{15}$ encloses each power. Numerators round down and denominators up when bounding the integrand from below. This produces positive decreasing $w_j$ strictly below the true overlaps. The integer loops and exact rational cubic test are given in [verify.py](verify.py). The floating quadrature is an independent diagnostic.

By compactness in the finite list of $M_j$, infeasibility persists for some fixed $A<1$ sufficiently near 1, some fixed partition sufficiently fine, and all sufficiently small $r$. Otherwise successively taking those parameters to their limits would give a feasible vector for (12). Choose $\ell$ after fixing $A$. Thus two retained states in one primary bin have $u<4\sigma/\ell$.

Finally use the prefix of length $\ell$ for this same pair. Its mass is at least $2A\ell/3$. Its conditional average risk sum is $O(\tau^2)$ by (9). All mean differences there are at most $(4+\eta)\sigma$, so positive Gaussian overlap implies that at least one query has $|\Delta z-t\Delta F|=O(r)$. Hence $|\Delta z|=O(r)$ and $|\Delta v|=O(\sigma)$. Each retained message-bin set fits in volume $O(r^2\sigma)$. There are $O(1/\sigma)$ primary bins per message. The joint density is bounded and the selected slab has uniformly positive probability because the partition is fixed. The positive retained probability now yields $N\ge c_\kappa r^{-2}$.
