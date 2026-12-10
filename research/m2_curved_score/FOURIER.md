# Curved projection bound for the noisy proof oracle

Let $t$ have the uniform law independently of original source and seeds. Freeze seeds and use the per-message schedule $a_m=b_m+k_m t$. For this estimate retain only messages $|k_m|\ge k_*>0$, possibly $k_*$ depending on $r$. Partition the source $s$ range into $O(1/h)$ intervals of length at most $h\le1$; write $i$ for the interval, $s_i$ its left endpoint, $d_i=d(s_i)$ and $g=d_i/k_m$. Let $X=V-a_m(t)S$, $Y=X+\sigma G$. In the proof only define $Q=T_t-gX+\ell E$ for an independent standard Gaussian $E$. Neither the original estimator $f=f_{m,t}(Y)$ nor its risk budget is replaced; $Q,i$ are additional conditioning coordinates **only for an inequality about that original estimator**. Let $w_{mi}(q,y;t)$ denote the (unnormalized) joint density, including original source mass in that cell. Its score is $L_{mi}=\mathbb E[G\mid Q,Y,m,i,t,\mathrm{seeds}]$; differentiation of the Gaussian likelihood gives $wL=-\sigma\partial_y w$ for the joint, not marginal, density.

With measure $dt\,dq\,dy$ on $[0,1]\times\mathbb R^2$, one has
$$\sum_{m,i:\ |k_m|\ge k_*}\|\partial_y w_{mi}\|_2^2\ \le C\big[(k_*\sigma)^{-1}+k_*^{-2}h^2\ell^{-3/2}\big]. \tag{F}$$
The constant requires only bounded source density/support and fixed derivative bounds $d'>0$ and $|d'|\le2$. It does not count labels or bins. The number of bins matters in the later **tube volume** and must not be dropped there.

**Proof.** Put $f_{mi}(s,v,z)=\rho(s,v,z)\mathbf1_{m,i}$. Cells are disjoint at frozen seeds so $\sum\|f_{mi}\|_2^2\le\|\rho\|_2^2$. For Fourier variables $(\eta,\xi)$ dual to $(q,y)$, the joint transform is $e^{-(\ell^2\eta^2+\sigma^2\xi^2)/2}\int_I e^{it\phi(s)}u(s)ds$, where
$$\phi(s)= k_m\xi s+\eta(F(s)-d_i s),\qquad
u(s)=e^{i b_m(\xi-g\eta)s}\,\widehat f_{mi,v,z}(s,\xi-g\eta,\eta).$$
The frequency shear $(\xi,\eta)\mapsto(\xi-g\eta,\eta)$ has determinant one independently of $m,i,k_m$.

If $|k_m\xi|>4h|\eta|$, then $|\phi'|\ge |k_m\xi|/2$ with constant sign. Fourier Plancherel in $t$ over the *whole line* after changing variables $s\mapsto\phi(s)$ gives $\int_0^1 |\int_I e^{it\phi}u|^2dt\le C |k_m\xi|^{-1}\|u\|_2^2$. The derivative factor $\xi^2$ and the Gaussian in $\xi$ give $C/(k_*\sigma)$.

Otherwise $|\xi|\le 4h|\eta|/k_*$. In this cone the map in $s$ can have a stationary point; the preceding change of variables would be invalid. The operator $A:L^2(I)\to L^2[0,1]$ with kernel $e^{it\phi(s)}$ has $AA^*$ kernel $K(t,t')=\int_I e^{i(t-t')\phi(s)}ds$. By the second derivative bound $|\phi''|=|\eta|e^s\ge|\eta|$, $|K|\le C(|\eta|\,|t-t'|)^{-1/2}$ for $\eta(t-t')\ne0$. To prove it, split off the interval $|(t-t')\phi'|\le\sqrt{|\eta(t-t')|}$ of length at most $2/\sqrt{|\eta(t-t')|}$; the two outside intervals have monotone derivative, and integration by parts costs $O(1/\sqrt{|\eta(t-t')|})$. The kernel bound is integrable on the unit square with both row and column integrals $O(|\eta|^{-1/2})$. Schur's estimate gives $\|A\|^2=\|AA^*\|\le C|\eta|^{-1/2}$, uniformly even for highly oscillating $u$. Hence $\xi^2 e^{-\ell^2\eta^2}|\eta|^{-1/2}\le C k_*^{-2} h^2\ell^{-3/2}$, using $\sup_x |x|^{3/2}e^{-x^2}<\infty$. The zero frequency is immaterial. Integrate both bounds by Plancherel in $(v,z)$ and sum over disjoint cells. No smoothness of an indicator or decoder was used.

### From density to noise-score energy

On the retained high-slope cells let $S_*=\|\mathbf1_{\rm high} L\|_2$. Take $h,\ell$ with $h^2\ell^{-3/2}\le C/r$. Suppose a tube center, measurable as a function of $(Y,m,i,t,\mathrm{seeds})$, estimates $Q$ with *unnormalized* squared error over the retained cells at most $r^2 P^2$. Its radius $A rP$, with $A\ge1$, fails on retained probability at most $A^{-2}$. Intersect with $|Y|\le3$, which costs $O(e^{-c/r^2})$ since sensor means lie in a compact subset of $[-1,1]$. The tube then has $(m,i,t,q,y)$-volume at most $C(N/h)ArP$. Cauchy–Schwarz and (F) give
$$\mathbb E[\,|L|;\mathrm{high,tube},|Y|\le3\,]\le C\sqrt{A X},\qquad X=N r^2 k_*^{-2}P/h.$$
This is a weighted integral of the **signed** score's absolute value after conditioning, not a pointwise derivative estimate. Average over seeds after using the same bound at every frozen seed; the error/tube complement estimate holds globally, not necessarily for each seed separately.

For the squared score, $\mathbb E\exp(L^2/4)\le\mathbb E\exp(G^2/4)=\sqrt{2}$ by conditional Jensen, so $\mathbb E[L^2; |L|>K]\le C e^{-K^2/8}$. On the good tube $L^2\mathbf1_{|L|\le K}\le K|L|$, on its complement use $K^2$. Take $A=X^{-1/5}$ if $X\le1$, $K^2=C_0(1+\log(1/r))$ with $C_0$ large. In the applications below $X$ is bounded below by a fixed power of $r$ (choose $P$ as in RISK.md), so tails are absorbed. This yields
$$S_*\le C\sqrt{1+\log(1/r)}\, X^{1/5}. \tag{S}$$
For $X>1$ use $S_*\le1$. The bound makes no claim of score concentration on a thin tube in an *individual* cache cell.
