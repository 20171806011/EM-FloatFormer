### S8. Mean-square clock bounds and the price of a Gaussian fade

A long stationary Gaussian record need not obey an amplitude cap or a positive lower bound on **every** triplet. Here are two alternatives for S1 and S6. All signal transformations and clocks are coupled on a common probability space; separate fresh receiver draws are not the same waveform. We bound a supremum of expectations, **not** the expectation of a sample-path maximum.

**Power spectral version of S3.** Suppose a jointly measurable reference process has finite second moments and
$$
E[x(t)\overline{x(u)}]=\int e^{i\xi(t-u)}dF(\xi)
$$
for a finite positive spectral measure $F$, with a deterministic reference $r>0$. This is an assumption on the second moment, not an invocation of a spectral representation theorem. Write $\|X\|_{(2)}=(E\|X\|^2)^{1/2}$. In the estimates (16)–(18) use the supremum over deterministic branches and times of the $L^2$ errors. For (17) one can now take
$$
B_{\omega,2}(h)=\min\left(2,\frac{1}{r}
\sqrt{\int\min(4,h^2|\xi-\omega|^2)\,dF(\xi)}\right).
\tag{21d}
$$
The expression under the root is bounded by $h^2$ times the in-band second spectral moment about $\omega$ plus **four times the out-of-band power** outside $|\xi-\omega|\le\pi/h$.

**Proof.** Expand the squared $L^2$ difference of two demodulated samples using the assumed correlation. The integral multiplier is $|e^{i(\xi-\omega)(t-u)}-1|^2\le\min(4,h^2|\xi-\omega|^2)$ for $|t-u|\le h$. Use nonexpansion of clipping and its unit range. The homogeneous kernel norm bounds and demodulated state speed of S2–S3 are deterministic on every admissible history. Take $L^2$ norms in the pathwise integral comparisons before taking the supremum; $\|\int Y(t)\,dt\|_{(2)}\le\int\|Y(t)\|_{(2)}dt$ follows by expanding the squared norm of the integral and applying Cauchy–Schwarz to the two-time expectation. Use the triangle inequality in sums over ticks and convex mixtures as well. This proves the same recursions and geometric factors including the two-clock comparison. The resulting bound also controls expected time-averaged squared error by its square. It need not control the maximum on a randomly selected extreme tick. $\square$

**Gaussian triplet without a deterministic floor.** At a pair of corresponding endpoints or hold times let $X\in\mathbb C^3$ be the reference triplet and $X+D$ its perturbed version, after removing the relevant gains and affine phases. Suppose $(X,D)$ is centered jointly proper Gaussian, possibly singular, $\operatorname{rank}(E XX^*)=d\ge1$, every positive eigenvalue of $E XX^*$ is $\ge\lambda_*>0$ and $E\|D\|^2\le\sigma^2$. No independence of $D$ and $X$ is assumed. Put $q=\sigma^2/\lambda_*$ and
$$
J_d(q)=
\begin{cases}
0,&q=0,\\
q(2+\log(1/q)),&d=1,\quad 0<q\le1,\\
1,&d=1,\quad q>1,\\
\min(1,q/(d-1)),&d\ge2,\quad q>0.
\end{cases}
$$
For the normalized vectors of (21a) the squared $L^2$ difference is at most
$$
D_z^2=\min\{4,\,8[q+J_d(q)]\}.
\tag{21e}
$$
Use $2D_z$ for the root-mean-square error of a power and $\min(2,32D_z)$ for the complex drive, then (18) with this input error in place of $B$ for the invariant stack as in S6. For a uniform result use uniform bounds at all the deterministic comparison pairs. For example for clocks as in S6 and a centered proper Gaussian process with the displayed spectrum one may take
$$
\sigma_{\mathrm{clock}}^2=3\int\min(4,(h+2|a'-a|)^2|\xi-\omega_*|^2)\,dF(\xi)
$$
by the same second-moment comparison after demodulation. Independent centered proper Gaussian errors add in squared mean. This requires no floor on a random Rayleigh magnitude along a growing observation.

**Proof.** Write $X=L G$ with $G$ a vector of $d$ independent unit proper Gaussians, $L^*L\ge\lambda_* I$, obtained by normalizing the positive covariance eigen-coordinates. Regress $D=H G+Z$ with $H=E[DG^*]$. The proper joint Gaussian residual $Z$ is independent of $G$ because the cross covariance and cross pseudo-covariance vanish (the real Gaussian characteristic function factors). Thus $\|H\|_F^2+E\|Z\|^2\le\sigma^2$. For $S=\|G\|^2$, the normalization proof of S6 bounds the squared error by
$$
4\min(1,\|D\|^2/\|X\|^2)
\le 8q+8\min(1,\|Z\|^2/(\lambda_* S)).
$$
Given $G$, use concavity of $\min(1,x)$ to replace $\|Z\|^2$ by at most $\sigma^2$. Each $|G_i|^2$ has density $e^{-x}$ for $x>0$ by polar integration. Convolution by induction gives density $s^{d-1}e^{-s}/(d-1)!$ for $S$. Thus $E[1/S]=1/(d-1)$ for $d\ge2$ by integration by parts. At $d=1$ integrate $\min(1,q/s)e^{-s}$ over $(0,q),(q,1),(1,\infty)$ for $q\le1$ to get $q+q\log(1/q)+q$ as an upper bound. The bound one is always available. This proves (21e), and S6's pointwise output bounds pass to $L^2$.

**Sharp change at rank one.** Take $X=(G,G,G)$, $G\sim\mathcal{CN}(0,1)$, and $D=(\sigma W,0,0)$ with an independent standard proper $W$. This is a single-triplet example, e.g. from a constant random tone and a perturbation at the current tick. For $4\sigma\le r=|G|\le1$ require $1\le |W|\le2$ and the angle of $W$ relative to $G$ within $\pi/3$. Given $G$ this has a fixed positive probability. Write $a=|G+\sigma W|^2-r^2\ge r\sigma$, and $a\le4r\sigma+4\sigma^2\le 5r^2/4$. The first normalized power changes by
$$
\frac{r^2+a}{3r^2+a}-\frac13=\frac{2a}{3(3r^2+a)}
\ge c\,\sigma/r .
$$
The density of $r$ is $2r e^{-r^2}$. Integrating the squared change gives a lower bound $c'\sigma^2\log(1/(4\sigma))$. Here $d=1,\lambda_*=3$; (21e) matches the logarithmic order. Thus a linear root-mean-square Lipschitz constant independent of the noise level would be false at rank one in general. This assertion is for a local normalized feature, not an unavoidable downstream risk for every network. $\square$

**Leading coefficient for this example.** Write $R=|W/G|$, $\theta=\arg(W/G)$, and $y=\sigma R$. By conditioning on $|G|^2$, $P(R>r)=1/(1+r^2)$, and $\theta$ is independent uniform by circular symmetry. The power difference is $2a/[3(3+a)]$ with $a=2y\cos\theta+y^2$. For $y\le1$, $3+a\ge2$, so this equals $4y\cos\theta/9+O(y^2)$ uniformly. Its conditional second moment is $8y^2/81+O(y^3)$. The truncated second moment of $R$ through $1/\sigma$ is
$\log(1+\sigma^{-2})+1/(1+\sigma^{-2})-1$
by integrating $2r^3/(1+r^2)^2$. The truncated third moment is $O(1/\sigma)$ since $2r^4/(1+r^2)^2\le2$; the omitted tail probability is $O(\sigma^2)$ and the difference is bounded by one. Thus the mean squared power error is
$$
E[(p'_0-p_0)^2]=\frac{16}{81}\sigma^2\log(1/\sigma)+O(\sigma^2).
\tag{21f}
$$
At ranks two and three use $X=(G,H,G)$ and $X=(G,H,J)$ respectively, with $G,H,J,W$ independent unit proper normals and the same perturbation. Require all moduli in $[1,2]$ and the same relative angle condition. This has fixed positive probability. For $0<\sigma\le1$ the numerator increment is at least $\sigma$, the combined power of the other two slots is at least two, and the old and new total powers are at most 12 and 24 since the perturbed first modulus is at most four. The same fraction subtraction therefore gives absolute change at least $2\sigma/(12\cdot24)$, matching the order of the squared upper bound $O(\sigma^2)$ at these ranks. $\square$
