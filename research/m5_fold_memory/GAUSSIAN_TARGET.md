# Gaussian noise at a continuous scalar crease

Take two equally likely sheets with independent unit-uniform coordinates. In the packed coordinate \(X\sim{\rm Unif}[0,2]\), their common endpoint is \(1\). Observe \(Y=X+\sigma Z\), with \(Z\sim N(0,1)\) independent of \(X\). The scalar to estimate is \(a(X-1)\) on the left and \(b(X-1)\) on the right. Adding a common intercept leaves all squared errors invariant. Write \(R_{\rm adj}\) for the minimum expected squared error from \(Y\), and \(R_{\rm known}\) for the minimum when the decoder also receives the sheet label. Both optima range over all measurable real-valued estimates and are attained by conditional expectations.

For fixed slopes and \(\sigma\downarrow0\),
\[
R_{\rm known}=\frac{a^2+b^2}{2}\sigma^2+o(\sigma^2),\qquad
R_{\rm adj}-R_{\rm known}=\sigma^3 C(a,b)+o(\sigma^3).
\]
With \(\phi,\Phi\) denoting the standard normal density and distribution function, the exact coefficient is
\[
 C(a,b)=\frac12\int_{\mathbb R}\Phi(-z)\Phi(z)
 \left[(a-b)z-\phi(z)\left(\frac{a}{\Phi(-z)}+\frac{b}{\Phi(z)}\right)\right]^2\,dz.
\]
It is strictly positive for every \((a,b)\ne(0,0)\), including equal nonzero slopes. There is no difference at order \(\sigma^2\). A positive physical guard of fixed width gives the same cubic gain over touching sheets, up to an exponentially small error.

## Finite-interval identity

Set \(z=(y-1)/\sigma,\ u=(x-1)/\sigma,\ L=1/\sigma\), and use \(I_-=[-L,0]\), \(I_+=[0,L]\). Define
\[
 H_\pm(z,L)=\int_{I_\pm}\phi(z-u)\,du,\qquad
 m_\pm(z,L)=\frac{\int_{I_\pm}u\phi(z-u)\,du}{H_\pm(z,L)}.
\]
The posterior label probabilities are \(H_\pm/(H_-+H_+)\), the conditional target means are \(a\sigma m_-\) and \(b\sigma m_+\), and the density of \(Y\) at \(1+\sigma z\) is \((H_-+H_+)/2\). The conditional variance decomposition for squared error gives the exact equality
\[
 \frac{R_{\rm adj}-R_{\rm known}}{\sigma^3}=
 \frac12\int_{\mathbb R}\frac{H_-H_+}{H_-+H_+}
            (a m_- - b m_+)^2\,dz .
\]
The factor \(1/2\) comes from the uniform density in the packed coordinate. Two powers of \(\sigma\) come from the target means, and one comes from \(dy=\sigma\,dz\).

## Passing to the limit

As \(L\to\infty\), dominated convergence in each numerator and denominator gives \(H_-\to\Phi(-z)\), \(H_+\to\Phi(z)\). Integration of \(u\phi(z-u)\) on each half-line, using \(\phi'(w)=-w\phi(w)\), gives
\[
 m_-\longrightarrow z-\phi(z)/\Phi(-z),\qquad
 m_+\longrightarrow z+\phi(z)/\Phi(z).
\]
For domination in the outer integral, consider \(z\ge0\) and \(c=\sqrt{2/\pi}\). Conditioning on the finite upper endpoint \(L\) reduces the positive-half-line mean, so \(0\le m_+\le z+\phi(z)/\Phi(z)\le z+c\). The distribution of \(-u\) on the negative half-line has density proportional to \(e^{-zt}e^{-t^2/2}\) for \(t\ge0\), further restricted to \(t\le L\). Both restrictions reduce the half-normal mean \(c\). Indeed the weight \(w(t)=e^{-zt}\mathbf1_{t\le L}\) is decreasing, and for independent half-normal \(T,T'\),
\[
 2\,{\rm Cov}(T,w(T))=\mathbb E[(T-T')(w(T)-w(T'))]\le0.
\]
This gives \(|m_-|\le c\). Reflection exchanges the two bounds for \(z<0\). Also
\[
 \frac{H_-H_+}{H_-+H_+}\le\min(H_-,H_+)\le\Phi(-|z|).
\]
Consequently the integrand, including its factor \(1/2\), is bounded for all \(L>0\) by
\[
 \tfrac12(|a|+|b|)^2(|z|+c)^2\Phi(-|z|).
\]
This is integrable, for instance by the normal exponential-moment bound \(\Phi(-r)\le e^{-r^2/2}\) for \(r\ge0\). Dominated convergence now gives the stated coefficient. When \(a+b\ne0\), the limiting difference of means at \(z=0\) is \(-c(a+b)\), which stays nonzero on an interval by continuity. When \(b=-a\ne0\), \(m_++m_-\ge z-c\) in the half-line limit for \(z\ge0\), so the limiting squared difference is positive on \(z>c\). These cases establish strict positivity.

## Mean slope and kink contributions

The coefficient can also be written with a single universal constant. Set \(m=(a+b)/2,\ d=(a-b)/2,\ w=\Phi(z)\Phi(-z)\), and
\[
 K=\frac12\int_{\mathbb R}\frac{\phi(z)^2}{w(z)}\,dz .
\]
Then
\[
 C(a,b)=K\,m^2+\left(K-\frac{4}{3\sqrt{\pi}}\right)d^2 .
\]
Indeed \(m_--m_+=-\phi/w\) is even and \(m_-+m_+=2z+w'/w\) is odd in the half-line limit, so their cross term integrates to zero. Since \(w'^2=\phi^2(1-4w)\), the coefficient of \(d^2\) minus the coefficient of \(m^2\) is
\[
 2\int z^2 w\,dz +2\int z w'\,dz-2\int\phi^2\,dz
 =2\int z^2w\,dz-2\int w\,dz-2\int\phi^2\,dz .
\]
For independent standard normals \(A,B\), \(w(z)=P(A\le z<B)\). The midpoint \(M=(A+B)/2\) and difference \(D=B-A\) are independent normals with variances \(1/2\) and \(2\). Integrating over \([A,B]\) when \(D>0\) yields \(\int w=\mathbb E D_+=1/\sqrt{\pi}\) and
\(\int z^2w=\mathbb E[M^2D_++D_+^3/12]=5/(6\sqrt{\pi})\). Here \(\mathbb E D_+^3=4/\sqrt{\pi}\), by direct integration of its normal density. Finally \(\int\phi^2=1/(2\sqrt{\pi})\), giving the displayed difference. Thus, at a fixed mean slope, the kink contribution is exactly \((K-4/(3\sqrt{\pi}))(a-b)^2/4\). Its coefficient is positive by the strict-positivity proof above with \(a=-b\ne0\).

## Leading known-sheet coefficient and a physical guard

For one known unit sheet, let \(T\sim{\rm Unif}[0,1]\) and let \(R_1\) be its optimal coordinate MSE. The estimator \(Y=T+\sigma Z\) gives \(R_1\le\sigma^2\). Conditional on \(Y=y\), the residual \((y-T)/\sigma\) has the standard normal law truncated to \([(y-1)/\sigma,y/\sigma]\). Thus \(R_1/\sigma^2\) is its expected posterior variance. Couple the experiments with fixed \(T,Z\). Almost surely \(0<T<1\), and the two ends of the truncation interval for \(y=T+\sigma Z\) tend to \(-\infty,+\infty\). The truncated variance tends to one by convergence of its first two moments. Fatou's lemma gives \(\liminf R_1/\sigma^2\ge1\). Averaging the two slope-squared multiples of \(R_1\) gives the claimed known-sheet coefficient.

If a fixed guard of width \(\Delta>0\) separates the two observation intervals, first choose the sheet at their gap midpoint and then apply its known-sheet posterior mean. Each sheet is misclassified with probability at most \(\Phi(-\Delta/(2\sigma))\). Both the true target and either conditional mean have absolute value at most \(M=\max(|a|,|b|)\). The excess over \(R_{\rm known}\) is therefore between zero and \(4M^2\Phi(-\Delta/(2\sigma))\), which is \(o(\sigma^3)\).

The coefficient of the individual risks at order three follows from a scale identity. When \(a=b=1\), the packed source is uniform on a single interval of length two. Rescaling to a unit interval gives \(R_{\rm adj}(\sigma)=4R_1(\sigma/2)\), while \(R_{\rm known}=R_1(\sigma)\). Hence for \(D(\sigma)=\sigma^2-R_1(\sigma)\),
\[
 D(\sigma)-4D(\sigma/2)=\sigma^3[K+\epsilon(\sigma)],\qquad \epsilon(\sigma)\longrightarrow0 .
\]
Iteration leaves remainder \(4^nD(\sigma/2^n)\), which tends to zero because \(D(t)=o(t^2)\). The coefficient sum is \(\sum_{j\ge0}2^{-j}[K+\epsilon(\sigma/2^j)]\). Its difference from \(2K\) is bounded by \(2\sup_{0<t\le\sigma}|\epsilon(t)|\), which tends to zero. Therefore \(R_1(\sigma)=\sigma^2-2K\sigma^3+o(\sigma^3)\). Writing \(A=(a^2+b^2)/2\), the individual expansions become
\[
 R_{\rm known}=A\sigma^2-2KA\sigma^3+o(\sigma^3),\qquad
 R_{\rm adj}=A\sigma^2-\left(KA+\frac{(a-b)^2}{3\sqrt{\pi}}\right)\sigma^3+o(\sigma^3).
\]
The same expansion as \(R_{\rm known}\) holds with any fixed positive physical guard.

The Gaussian definitions, finite-window posterior decomposition and source-coordinate risk are in [GaussianKink.lean](GaussianKink.lean). The integrable domination, positive limiting coefficient and cubic comparison are in [GaussianKinkLimit.lean](GaussianKinkLimit.lean). The single-constant reduction using independent normal midpoints, the dyadic expansion of the individual risks and the positive-guard argument above are analytic derivations. The exact polynomial for equiprobable two-point noise is in [ContinuousTarget.lean](ContinuousTarget.lean), and the all-parameter mesh result is in [AdjacentGrid.lean](AdjacentGrid.lean).
