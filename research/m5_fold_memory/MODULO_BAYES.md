# The one-bit constant for the two wrapped reads

The pinned experiment has \(X\) uniform on \([0,1]\), \(r_a(x)=\{x+a\}\), \(c=s^3\), and observations \(r_a(X)+sG_0,r_b(X)+sG_1\). The two orders are \((a,b)=(c,1/2),(1/2,c)\). The \(G_i\) are independent standard normals, independent of \(X\). Only a measurable binary function of the first observation reaches the decoder. The partition may depend on \(s\). [Original experiment, §3](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/papers/decision_relevant_memory/paper.tex)

For both orders the optimal uniform-prior MSE is \(Cs^2+o(s^2)\). The series below specifies \(C\) exactly using integrals of the standard Gaussian density \(\phi\) and its distribution function \(\Phi\). It gives a sequence of asymptotically optimal binary partitions. It does not identify a single optimal period or give an elementary closed form. For comparison, the worst-state minimax MSE on the closed interval is exactly \(1/4\) for every \(s\). At the two endpoints the full joint observation laws agree. For any common output \(d\), \(d^2+(d-1)^2\ge1/2\). The constant decoder \(1/2\) attains the bound on the whole interval.

## An exact series and bounds

Enumerate all binary masks on a period of positive integer length \(L\), divided into cells of width \(2^{-h}\), \(h=0,1,\ldots\). For definiteness use increasing \(L+h\), then increasing \(L\), then binary integer order for masks. Repeat the chosen cells periodically to form \(A\subset\mathbb R\). For each such mask put

\[
p(y)=\Pr(y+\sqrt2 G\in A),\qquad
J(A)=\frac1L\int_0^L \frac{p'(y)^2}{p(y)(1-p(y))}\,dy.
\]

The two constant masks have gain zero. For every other mask the denominator is strictly positive on the compact period. If the selected cells in one period are \([a_j,b_j)\), then \(p(y)\) is the sum over \(j,k\in\mathbb Z\) (with \(j\) restricted to those cells) of
\(\Phi((b_j+kL-y)/\sqrt2)-\Phi((a_j+kL-y)/\sqrt2)\).
Termwise differentiation gives \(p'\) by replacing this difference by
\((\phi((a_j+kL-y)/\sqrt2)-\phi((b_j+kL-y)/\sqrt2))/\sqrt2\). The series and their derivatives converge uniformly over one period by Gaussian decay.

Let \(H_0=0\) and \(H_n=\max_{1\le j\le n}J(A_j)\). The answer is

\[
\boxed{\displaystyle
C=1-\sum_{n=1}^\infty (H_n-H_{n-1}),\qquad
1-\frac1\pi\ \le C\ \le 1-\frac4{\pi^2 e}.}
\]

Every finite term requires only the explicitly listed masks and integrals. The two numerical bounds are approximately \(0.68169\) and \(0.85090\). They concern the optimal constant. Neither bound is asserted to equal it.

## Gaussian posterior calculation on a periodic experiment

Use unit noise for the moment. The unwrapped first and second observations are \(X+G_0\) and \(Y=X+G_1\). An \(L\)-periodic binary mask goes on the first observation. The decoder uses a correction to \(Y\) depending on the bit and on \(Y\bmod L\). Average its squared error with \(X\) uniform over one period; retain the real target and the real \(Y\). The uniform phase \(Y\bmod L\) is independent of \((G_0,G_1)\), by translation invariance of uniform phase. Thus this calculation uses a probability distribution without imposing an improper uniform prior on the real line.

Conditional on phase \(y\), the first bit is \(B=1_A(y+V)\) with \(V=G_0-G_1\sim N(0,2)\). The desired correction is \(U=-G_1\). We have \(\mathbb E[U\mid V]=V/2\), \(\mathbb E U=0\), \(\mathbb E U^2=1\). Differentiating the Gaussian convolution gives
\(\mathbb E[U1_{\{B=1\}}\mid y]=\mathbb E[(V/2)1_A(y+V)]=p'(y)\).
Hence the optimal corrections are \(d_1=p'/p\) and \(d_0=-p'/(1-p)\). For arbitrary corrections \(d'_1,d'_0\), the excess over \(1-p'^2/[p(1-p)]\) at this phase is
\[
p(d'_1-d_1)^2+(1-p)(d'_0-d_0)^2.
\]
This also establishes optimality against randomized corrections. All the corrections for a fixed nonconstant periodic mask are bounded. The achievable normalized risk over one period is \(1-J(A)\).

To bound the gain, for a set of standard Gaussian measure \(p=\Phi(-z)\) the largest absolute first moment on that set is \(\phi(z)\). The upper tail maximizes the moment since moving mass from below its threshold to above increases the integral; reflection gives the lower bound. More explicitly, integrate \((t-z)(1_{\{t\ge z\}}-1_S(t))\ge0\), and use equality of the two masses. Thus \(|p'|\le\phi(z)/\sqrt2\). Furthermore,
\[
\frac{\Phi(z)\Phi(-z)}{\phi(z)^2}
=\int_0^\infty\!\!\int_0^\infty e^{-(u^2+v^2)/2}\cosh(z(u-v))\,du\,dv
\ge\frac{\pi}{2}.
\]
It follows that each gain integrand is at most \(1/\pi\).

A concrete nonconstant upper bound uses \(A=\{\cos(\lambda y)\ge0\}\) and correction \(-k(2B-1)\sin(\lambda y)\). The squared norm of \((2B-1)\sin(\lambda y)\) is \(1/2\). The inner product of its negative with \(U\) is \(2\lambda e^{-\lambda^2}/\pi\), since the first cosine coefficient of \(\operatorname{sign}(\cos\theta)\) is \(4/\pi\), Gaussian smoothing multiplies it by \(e^{-\lambda^2}\), and differentiation multiplies by \(-\lambda\sin(\lambda y)\). The coefficient can equivalently be obtained by a single period integral of the sign and cosine, followed by Gaussian convolution. Optimizing \(k\) gives gain \(8\lambda^2 e^{-2\lambda^2}/\pi^2\). Set \(\lambda=1/\sqrt2\). The converse below shows that real periods and integer periods have the same supremal gain.

## Converse for every measurable partition

Write \(C_0=1-\sup_A J(A)\) for the moment, with the supremum over all measurable masks of integer period. On a unit-noise unwrapped interval \([0,N]\), for integer \(N\), start with an arbitrary encoder \(e\) and decoder \(d(b,y)\). Project the correction \(d(b,y)-y\) into \([-D,D]\). If the target's correction \(-G_1\) is inside that interval the projection only improves loss. Outside it, the projected squared error is at most the maximum of the old squared error and \((|G_1|-D)_+^2\). Consequently the increase at each state is at most \(\delta_D=\mathbb E[(|G_1|-D)_+^2]\).

Take the restrictions of \(e\) and of this clipped correction to \([0,N)\) and repeat both periodically. Denote the clipped-rule loss bound by \(Z_D=(|G_1|+D)^2\). If the two observations fall in this first period the original clipped rule and the periodic rule agree. For \(0<W<N/2\), the normalized risk increase from periodizing is at most
\[
\frac{2W}{N}\mathbb E Z_D+
\mathbb E\!\left[Z_D\,1_{\{\max(|G_0|,|G_1|)>W\}}\right].
\]
Indeed the end strips have total length \(2W\), and away from them an escape requires one of the two large noises. The average risk of the periodic rule is at least \(C_0\) by the exact periodic calculation. Taking \(N\to\infty\), then \(W\to\infty\), then \(D\to\infty\) gives a lower limit \(C_0\) for all unwrapped interval codes. This estimate is uniform in the encoder and decoder. A real interval length can be reduced to its integer part by dropping a terminal piece of length less than one. Translation changes only the origins of the encoder, decoder, and estimate. Conversely any fixed real-period rule with bounded corrections has average interval risk tending to its period average, since only the final incomplete period contributes an \(O(1/N)\) remainder. In particular a real period cannot give gain above the integer-period supremum.

For a fixed integer \(L\), arbitrary measurable subsets of a period can be approximated in Lebesgue measure by dyadic masks. The wrapped \(N(0,2)\) density and its derivative are bounded on that period; convolution therefore gives uniform convergence of both \(p\) and \(p'\). For a nontrivial limiting set, compactness and strict positivity of the Gaussian density bound both \(p\) and \(1-p\) away from zero. The gains converge. Null or full limiting sets already have gain zero. This proves \(C_0=1-\sup_n H_n\), the series displayed above.

For the original wrapped experiment split the state interval at \(1/2\) and at \(1-c\). Conditional on either of the first two pieces, the state is uniform there and both read means have the form \(x+\text{constant}\). Give the piece index to both devices. Subtract the known offsets, translate the piece origin, and divide the two reads, target and estimate by \(s\). These are exactly the unwrapped unit-noise experiments above, of lengths \((1/2)/s\) and \((1/2-c)/s\). Their total prior mass is \(1-c\). Discard the last piece in the lower bound. Both lengths diverge, proving \(\liminf R^*(s)/s^2\ge C_0\) in both orders. Allowing independent encoder randomization cannot improve this Bayes lower bound, since conditioning on its seed expresses the risk as a mixture of deterministic rules.

## Achieving the constant in both orders

Fix a mask of period \(L\) with optimal periodic corrections \(d_b\) bounded by \(D\). For a residual real reading \(z=x+sG_1\) and a periodic bit with phase measured in noise units, the output is \(z+s\,d_b(z/s)\). Project every final answer to \([0,1]\). Put \(h=\sqrt s\), and assume \(s\) sufficiently small that \(10h<1\). The event \(\max_i |sG_i|>h/8\) has probability at most \(4e^{-1/(128s)}=o(s^2)\). Discard it and the states \(x\ge1-c\) at cost at most their probabilities by projection.

* **Small shift last.** From the half-shift first read \(w\) send the mask of \((w-1/2+1_{\{w<1/2\}})/s\). Use \(z=Y_1-c\). On the retained event \(z=x+sG_1\). For \(h<x<1-h\) the inverse of the first shift is accurate in the sense that its residual is exactly \(x+sG_0\). Near \(x=1/2\) the two images are near 0 and 1, both well separated from the decision threshold \(1/2\). The discarded endpoint strips where the bit may be wrong have normalized squared loss bounded by \(Z_D\).
* **Half shift last.** Write \(w=Y_0-c\). Send zero if \(w\le4h\), one if \(w\ge1-4h\), and the mask of \(w/s\) otherwise. Put \(v=Y_1-1/2\). For \(|v|\le h\), output \(v+B\). On the retained event, states with such a \(v\) have \(x\le9h/8\) or \(1-x\le9h/8\), and the hard first bit gives the correct inverse branch. For \(|v|>h\), use \(z=v+1_{\{v<0\}}\) and the periodic correction. Here the second-noise displacement is at most \(h/8\), so the sign of \(v\) selects the correct branch and \(z=x+sG_1\). When \(5h<x<1-5h\), the hard-bit override never occurs. Everywhere else on the retained event the normalized squared loss is bounded by \(Z_D\), including the case with no periodic correction.

For either order, the normalized risk is at most the full unwrapped periodic average on \([0,1/s]\) plus \(O(h\,\mathbb E Z_D)+s+4s^{-2}e^{-1/(128s)}\). Completing the terminal fraction of a period costs at most \(O(Ls\,\mathbb E Z_D)\). For each fixed mask the upper limit is \(1-J(A)\). Taking the supremum of the gains gives the matching converse constant.

There is also a single noise-dependent sequence of encoders. For mask \(j\) write \(L_j,D_j\) for its period and maximum absolute Bayes correction (zero for either constant mask). For each \(s\) take the largest \(n\le s^{-1/8}\) satisfying \(\max_{j\le n}(1+D_j)^2(1+L_j)\le s^{-1/4}\); use mask 1 if the initial list is empty. Among the first \(n\) masks use the earliest attaining \(H_n\) with the endpoint rules above. Every fixed \(n\) is eventually admitted. The two strip and terminal-period penalties tend uniformly to zero along this schedule. The achievable ratio tends to \(C\). The exact posterior mean of \(X\) for the chosen first-bit partition and second read can only improve its risk, so it has the same limiting ratio.

## Nonlinear initial reads

At a known radius \(u\), let the signs have equal probabilities and the first-read means be \(f(c+u),f(c-u)\). Write \(g\) for their absolute difference. The two Gaussian laws coincide exactly when \(g=0\), in which case compressing the read preserves the equality of laws. For ordered means, the midpoint achieves exact sign-error probability \(\Phi(-g/(2\sigma))\), and every measurable bit decision has at least this error. Thus \(g/\sigma\to0\) gives limiting error \(1/2\), \(g/\sigma\to t\in(0,\infty)\) gives \(\Phi(-t/2)\), and \(g/\sigma\to\infty\) gives zero. If \(f(c+u)=u^2+a u^3\), the ratio is \(2|a|u^3/\sigma\). A positive observation-law difference at one radius does not supply a cache policy resolving an unknown radius or center.

At radius one the fold \(f(x)=x^2+(x^5-x^3)/4\) has equal values, and slopes \(5/2,-3/2\). Conversely \(x^2+(5x^3-3x^5)/20\) has derivatives \(2,-2\) and distinct values. Thus pointwise Jacobian magnitude alone cannot classify sign leakage. Both polynomials have a strict quadratic minimum at the origin.

When the radius is hidden, the two signs can mix different radii. Let \(\nu_\pm\) be the distributions of the *noiseless* first-read means conditional on sign. For equal sign priors the exact best error from that noisy read is
\[
\tfrac12\bigl(1-\|(\nu_+-\nu_-)*\phi_\sigma\|_{\rm TV}\bigr),
\]
where \(\|\nu_+-\nu_-\|_{\rm TV}=\sup_E|\nu_+(E)-\nu_-(E)|\). The likelihood-comparison bit attains this error. For any fixed positive \(\sigma\), the first read contains no sign information exactly when \(\nu_+=\nu_-\). Indeed equality after convolution gives equality of the characteristic functions after multiplication by the everywhere positive Gaussian factor; uniqueness of probability characteristic functions then gives equality before convolution. If each arm is a regular invertible branch, its noiseless output density at \(y\) is the radius density at the inverse radius divided by the magnitude of the corresponding derivative. Compare the two densities at the **same output** and their respective inverse radii. Multiple preimages contribute a sum. Any atoms must also be included.

For fixed \(\nu_\pm\), as \(\sigma\downarrow0\) the displayed TV tends to \(\|\nu_+-\nu_-\|_{\rm TV}\). Convolution contracts TV, giving the upper bound. For the lower bound, approximate the sign of the difference of the two measures in \(L^1(|\nu_+-\nu_-|)\) by bounded continuous test functions, using regularity of finite Borel measures on \(\mathbb R\). Their Gaussian convolutions converge pointwise to the test functions and are uniformly bounded. Dominated convergence and the dual TV formula give the lower limit. For scale-dependent models the exact survival criterion is the TV of the smoothed laws. A coupling with the same random radius gives the sufficient collapse bound
\[
\|(\nu_+-\nu_-)*\phi_\sigma\|_{\rm TV}
\le \mathbb E\!\left[2\Phi\!\left(\frac{|f(c+U)-f(c-U)|}{2\sigma}\right)-1\right],
\]
whenever the two signs have the same radius prior. This bound follows by integrating the conditional Gaussian two-mean TV; cancellation across radii can make it strict.

### The finite-block variational form

Let \(A_n\) be the infimum of the **unnormalized** squared error when the true location runs over \([0,n]\) with Lebesgue weight one and the two reads have unit Gaussian noise. The first read passes through an arbitrary measurable one-bit encoder. A code for \([0,m+n]\) restricts to codes for the left interval and, after translating both observations and the estimate, the right interval. Thus \(A_{m+n}\ge A_m+A_n\). Ignoring the bit gives \(0\le A_n\le n\). Fekete's lemma gives \(\lim_n A_n/n=\sup_{n\ge1}A_n/n\). The periodization proof above bounds this limit below by \(1-\sup J\). Applying any fixed periodic code on successively longer intervals bounds the same limit above by \(1-J\). Consequently the two exact representations coincide.

The Lean statements model the original Gaussian experiment and identify its two normalized Bayesian limits with \(\sup_{n\ge1} A_n/n\). The full-risk lower comparison integrates over both common affine pieces and lets their covered prior mass approach one. The upper comparison uses concrete measurable encoders, clips the corrections of an arbitrary finite-interval code, integrates the four transfer penalties, and takes the cache-policy infimum. Gaussian integration proves that the short wrap, rare-noise, shrinking-guard and clipping penalties can all be made arbitrarily small. The finite-block argument also supplies independent lower bounds by using any chosen block length. [Finite-block model and Fekete limit](ModuloExact.lean) · [Original-risk lower bound](WrapUniform.lean) · [Constructive encoders](WrapCodes.lean) · [Gaussian tail limits](WrapTails.lean) · [Matching original-risk limit](WrapTransfer.lean)

The Lean sign results include the known-radius MAP threshold and its error, Gaussian convolution's injectivity on unknown-radius mixing laws, and the two polynomial Jacobian counterexamples. The periodic posterior square completion is also formalized. The Gaussian convolution differentiation for periodic masks, dyadic density argument, explicit series equality and numerical bracket have written proofs in this document.
