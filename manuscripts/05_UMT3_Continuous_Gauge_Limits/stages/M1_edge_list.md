### W8. A shorter code for small improvements at growing depth

We next improve the upper estimate in (8a) by a logarithmic factor in its growing-depth regime. Still in analog one-chip W, take $0<\eta\le\eta_0<v-b$, local cap $v-\eta$ and $L_\eta=\log(e/\eta)$. For sufficiently small $\varepsilon>0$,
$$
K^*\le C\left(1+\frac{\eta^2}{\varepsilon^2 L_\eta}\right). \tag{12p}
$$
This combines a list code with W7. This is an achievability bound; the distinction between a block-local design and an arbitrary adaptive decision tree matters for a converse.

**A list auxiliary.** Choose $R'=R-c\varepsilon\ge R/2$ with $c>0$ small so that $v e^{-R'}\le b+\varepsilon/2$. Use the Gaussian auxiliary $V$ of W7 with this $R'$. Take blocks of $m$ iid rows, abbreviating the words by $X,Y,V$. Plant $V$ in an ordered list $T$ of length $N_0$ at a uniform hidden position. Fill all other positions with independent words from its marginal law $P_V$, independent of the planted triple. The local reader is to get $T$ from the message and use the $m$ entries of $Y$; the full reader also recovers $V$.

For these ideal predictions the required rate per block is at most
$$
mR'+I(Y;T)
$$
up to arbitrarily small margins. This is the same operational argument as W7, with the sign replaced by a list: first quantize $T$ itself to finitely many rectangles in its finite block dimension. On the original joint law, $X-V-T$ and $I(Y;Q T)\le I(Y;T)$. With finite side and refinement partitions the W7 inequality therefore bounds the sum rate by $I(X;V)-I(QY;QV)+I(Y;T)$ in the limit of source refinement. The first two terms tend in difference to $mR'$ by the same Gaussian rectangular argument. For the resampling coupling keep the planted position and filling words, use the same $N'$ on the resampled source, and note that all cell boundaries have zero probability. Local and full conditional means are approximable in squared mean by bounded rectangular functions of their inputs: for the full one use linear regression; locally average the regressions at list members with weights proportional to the strictly positive Gaussian likelihood ratios below, by Bayes' formula. This function is continuous on compacts and square integrable by conditional Jensen. This proves the stated rates with small risk margins via two clock races across many independent blocks. Operationally the two recoveries concern **finite labels** with arbitrarily small approximation error, not exact real values. The singularity of $(V,T)$ would make $I(V;T)$ infinite; neither race uses it. The block count tends to infinity with $m,N_0$ and partitions fixed. The planted position is **not** given to the local decoder. The list may be exponentially long.

Write $i(y,z)=\log(dP_{Y,V}/d(P_Y P_V))(y,z)$. The density ratio of $(Y,T)$ to its product law is
$N_0^{-1}\sum_j e^{i(Y,T_j)}$
because the planted position is uniform. Conditional on the planted pair, the other ratios have mean one. Jensen gives
$$
I(Y;T)\le E\log(1+\exp(i(Y,V))/N_0). \tag{12q}
$$
Let $J=-\log(1-\rho^2)$, $\rho=1/\sqrt{(1+r)(1+s)}$ and $r=v/(e^{R'}-1)$. The information density under the planted joint law is $mJ+Z$ with
$$
Z=\rho\sum_{j=1}^m(E_j-F_j),\qquad E_j,F_j\ \text{independent mean-one exponentials}.
$$
Indeed after normalizing both variables, the sum and difference axes divided by $\sqrt{2}$ have independent proper variances $1+\rho,1-\rho$. The Gaussian log density ratio is the determinant term plus $\rho$ times the difference of the standardized squared magnitudes on these axes. Here $\rho$ lies in a fixed compact subinterval of $(0,1)$.

**Quantile estimate.** For $0<p\le1/4$, put $B=\log(e/p)$ and take $m\ge C_0 B$. Let $\Psi(x)=P(Z\ge x)$ and choose $t>0$ with $\Psi(t)=p$. We claim
$$
E\log(1+2 e^{Z-t})\le C p\sqrt{m/B}. \tag{12r}
$$
Here is a proof with constants uniform on the stated compact range of $\rho$; $C_0$ need not stay bounded as $\rho\downarrow0$. The density of each difference after scaling is $e^{-|x|/\rho}/(2\rho)$ by integration. It is positive and log concave; so are its convolutions. For clarity, a positive continuous log concave $f$ has nonnegative two-by-two minors of $f(x-y)$ on increasing pairs of row and column indices: the two diagonal arguments are between the off-diagonal extremes with the same sum. The converse follows by taking equal gaps to get midpoint concavity of the log and then iterating and using continuity. The minors for a convolution kernel are integrals over $z_1<z_2$ of the products of the corresponding two minors for $f(x-z)$ and $g(z-y)$, by expanding the determinant and exchanging integration variables on half the plane. This proves the convolution assertion. For a positive log concave density $f$, $f(x+u)/f(x)$ decreases in $x$ for $u\ge0$ by the same inequality. Integrating over $u\ge0$ shows $\Psi(x)/f(x)$ is nonincreasing, so $(\log\Psi)'=-f/\Psi$ is nonincreasing. The tail is log concave too.

The moment generating function $(1-\rho^2 z^2)^{-m}$ has log at most $C m z^2$ for small real $z$. Markov with $z$ proportional to $\sqrt{B/m}$ gives $t\le C\sqrt{m B}$. Concavity of $\log\Psi$ and $\Psi(0)=1/2$ imply
$$
\Psi(t+u)\le p\,e^{-u\log(1/(2p))/t},\qquad u\ge0.
$$
Hence $E(Z-t)_+\le C p\sqrt{m/B}$.

We also need an **upper** hazard bound up to $t$. Choose small fixed $a>0$ and change just the $E_j$ to exponential means $1+2a/\rho$. The altered sum has mean $2am$ and variance $\le C m$. Its probability of $Z\ge am$ is at least $1/2$ for large $m$ by Chebyshev. The divergence from the old law is $m(2a/\rho-\log(1+2a/\rho))\le C a^2 m$ by direct integration. Applying the binary KL comparison of W3 shows $-\log\Psi(am)\le 2C a^2m+2\log2\le am/4$ for small enough fixed $a$ and large $m$. Enlarge $C_0$ so $t\le am/2$. For $x\le t$, convexity of $-\log\Psi$ bounds its derivative by the secant to $am$, hence by $1/2$. Thus $\Psi(t-u)\le p e^{u/2}$ for $u\ge0$. In particular
$$
E[e^{Z-t}1_{\{Z<t\}}]\le\int_0^\infty e^{-u}\Psi(t-u)\,du\le 2p .
$$
The first inequality follows by writing the exponential as an integral from $t-Z$ to infinity on this event. Above $t$ the logarithm in (12r) is at most $\log 3+Z-t$, and below it at most $2e^{Z-t}$. This proves (12r).

**Local gain.** Set $N_0=\lfloor e^{mJ+t}\rfloor$. By (12q)–(12r), the extra rate per coordinate is at most $C p/\sqrt{m B}$. Put
$$
U(y,z)=E[X|Y=y,V=z]-E[X|Y=y],\qquad
D(y,z)=U(y,z)\,1_{\{i(y,z)\ge mJ+t\}}.
$$
Here $U(Y,V)$ is a centered proper Gaussian word of component variance $g=v(1-e^{-R'})$ by linear regression and the difference of risks. With $D_* = E\|D(Y,V)\|^2$, one has $D_*\ge mg p/4$: the probability of $\|U\|^2<mg/2$ is at most $(e^{1/2}/2)^m$ by Markov on the exponential of minus the standardized energy. Choose $C_0$ so this is at most $p/2$. No independence from the information density is used.

To see that the local reader actually benefits from the rare event, take the list statistic
$$
H(Y,T)=\sum_{j=1}^{N_0}D(Y,T_j)-
(N_0-1)\int D(Y,z)\,dP_V(z).
$$
Conditionally on the planted pair and position the centered filling terms have mean zero and are independent. Hence $E\operatorname{Re}\langle U(Y,V),H(Y,T)\rangle=D_*$. Their total squared norm in expectation is at most
$$
(N_0-1) E_{P_Y P_V}\|D(Y,V)\|^2
\le (N_0-1)e^{-mJ-t} D_*\le D_*
$$
by the density-ratio threshold. Therefore $E\|H\|^2\le 2D_*$. The improvement over $E[X|Y]$ from adding $H/2$ to this estimator is at least $D_*/(2m)$ per coordinate, since its cross term with $X-E[X|Y]$ equals the one with $U$. The conditional mean given the list is at least as good. There is no requirement that the reader correctly identify the planted position on all other events.

Take $p=16\eta/[v(1-e^{-R/2})]$ for small enough $\eta$ that $p\le1/4$. Then the ideal local gain is at least $2\eta$. Since $B$ and $L_\eta$ are comparable, choosing $m$ the ceiling of a large constant times $L_\eta+\eta^2/(\varepsilon^2 L_\eta)$ both meets $m\ge C_0 B$ and makes the extra rate less than $c\varepsilon/2$. The strict margins absorb finite partitions and coding errors. For larger $\eta$ up to $\eta_0$, use W4 with a fixed positive local excess bounded below by $v-b-\eta_0$. Finally if $\eta/\varepsilon\le c' L_\eta$, one read suffices by W7 for small enough $c'$: either $\eta\le\varepsilon$ or $L_\eta\le\log(e/\varepsilon)$. Otherwise $L_\eta\le (c')^{-2}\eta^2/(\varepsilon^2 L_\eta)$, so the first term of the list depth can be absorbed. This proves (12p). $\square$
