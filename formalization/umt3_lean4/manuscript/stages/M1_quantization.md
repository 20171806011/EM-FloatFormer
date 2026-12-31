### Q1. Finite alphabets without paying for the raw alphabet twice

Use a square step $\Delta$ in each real component **in the chart**, with central cells of side $\Delta$ and overflow cells beyond the last mesh boundary at or beyond
$\sqrt{100(1+s)\log(1/\Delta)}$ in each direction ($0<\Delta<1/2$). One may take boundaries at integer multiples of $\Delta$, symmetrically. The target is **not** quantized. Denote by $A_0=Q_\Delta X$ the source cell label and by $B_0=Q_\Delta C$ the vector of raw side labels. For W take fixed finite $P$ and one fixed unit $u$ for all groups. Analog is $\Delta=0$. The encoder sees only $A_0^n$, each side probe one chip's label. Postprocessing an analog experiment simulates this one. An ADC placed before an unknown analog gain is not this experiment.

**Theorem Q.** With $\mathcal D_\Delta(R)$ the minimum asymptotic full-read risk in W,
$$
\mathcal D_\Delta(R)
=b+C_Q\Delta^2+o(\Delta^2),\qquad
C_Q=\frac{1-e^{-R}+e^{-R}/(1+s)^2}{6}. \tag{9}
$$
The two contributions are respectively source and survivor quantization; the leading term is unchanged by fixed unit-energy spreading. In particular for any fixed $0<\eta<1$:

* if $C_Q\Delta^2\le(1-\eta)h_*$ and $h_*$ is sufficiently small, the read law of W still holds for flat chips (constants may depend on $\eta,P$);
* if $C_Q\Delta^2\ge(1+\eta)h_*$ as $\Delta,h_*\downarrow0$, the joint target is infeasible even at full read.

Thus $\Delta$ scales as $\sqrt{h_*}$, with the displayed first-order constant; $o(\sqrt{h_*})$ removes the leading ADC tax. This expansion alone does not give uniform read costs in the boundary layer near equality. The finite variational criterion (12) and Q4 below give the centered read order there for fixed design.

**Elementary cell estimates.** Put $d_\Delta=\Delta^2/6$. For a fixed finite centered proper Gaussian vector $V$ with nonsingular covariance and component variances $\le1+s$ (or a correspondingly increased cutoff constant), write $\hat V=E[V|Q_\Delta V]$, $E_V=V-\hat V$. Then
$$
E E_V E_V^*=d_\Delta I+o(\Delta^2).
$$
The same expansion for the full jointly nonsingular vector shows that residuals from two disjoint subvectors quantized separately have cross moments $o(\Delta^2)$. Here are details. On a compact box, conditioning on a full cell and rescaling by its side gives a unit cube with density tending uniformly to one by positivity and continuity. The centroids of marginal cells differ from their geometric centers by $O(\Delta^2)$ uniformly on compacts by first-order Taylor expansion. Unit-cube second moments about the center are $1/12$ per real direction, with zero cross moments. Outside a fixed compact but not in overflow, residuals are bounded by the cell diameter. The overflow contribution divided by $\Delta^2$ tends to zero: Gaussian real tails obey $P(|V_j|>L)\le2e^{-L^2/\operatorname{Var}_{\mathbb C} V_j}$ for a centered proper complex coordinate's real component (apply the Gaussian exponential moment to both signs); use the union bound, Jensen on the overflow labels and Cauchy–Schwarz with fourth moments. Here all physical coordinate variances are at most $1+s$; for a general fixed Gaussian increase the cutoff constant accordingly. Let the compact grow. This also proves the cross-moment assertion by the same cube argument on both subvectors.

A second cell fact: if smooth positive densities $p,q$ have bounded first and second **log** derivatives on an enlarged compact, then on a real cube of side $\Delta$ about $z$ their conditional KL is
$$
\frac{\Delta^2}{24}\|\nabla\log p(z)-\nabla\log q(z)\|^2+O(\Delta^3). \tag{10}
$$
Indeed in centered unit-cube coordinates the normalized densities are $1+\Delta a\cdot t+O(\Delta^2)$ and $1+\Delta b'\cdot t+O(\Delta^2)$ for the two gradients. In $p\log(p/q)$ subtract the zero-integral linear difference $p-q$; the remaining Taylor term is $\tfrac12(p-q)^2+O(\Delta^3)$. Integrate. For complex Gaussians the real gradient is twice the vector of real and imaginary parts of the complex score $-\Sigma^{-1}(z-m)$, so the multiplier of squared complex score difference is $d_\Delta$. One may replace the cell center by a point in the cell at $o(\Delta^2)$ cost on compact sets.

**Converse for (9).** Since $Y=u^*C$ is sufficient,
$$
h(X|B_0)-\log(\pi e v)= I(X;C|B_0)
=E\,{\mathrm{KL}}(P_{C|X,B_0}\|P_{C|B_0}).
$$
Use (10) on compacts, discard other nonnegative terms and let compacts increase. With $\Sigma=sI+uu^*$ the liminf of this quantity divided by $d_\Delta$ is at least
$$
E\|-(C-uX)/s+\Sigma^{-1}C\|^2
=\operatorname{tr}(s^{-1} I-\Sigma^{-1})=\frac{1}{s(1+s)}.
$$
The equality follows by expanding the square using $E[(C-uX)C^*]=sI$.

Let $m_i=E[X_i|W,B_0^n]$ and let $D$ be its mean risk. The cross-entropy calculation of (1) now gives
$$
\frac{D-b}{b}+o_n(1)\ \ge\
I(X;C|B_0)+\frac1n E\,{\mathrm{KL}}
\left(P_{X^n|W,B_0^n}\,\|\,\mathcal{CN}(m,bI)\right). \tag{11}
$$
Split the last KL on all $A_0$ labels. Given these and $B_0^n,W$, the true within-cell laws factor and each is just $P_{X_i|A_{0i},B_{0i}}$, because the encoder cannot see inside the cells. The reference within-cell laws also factor. At a uniform coordinate, suppress subscripts and use (10) with $p=P_{X|B_0}$ and the variance-$b$ Gaussian about $m_J$. On compact $X,C,m_J$ the first score approaches $-(X-Y/(1+s))/v$ uniformly: differentiate the joint Gaussian density under the integral over the side cell, divide by that integral, and use that every point in the cell is $O(\Delta)$ from $C$. Second log derivatives stay bounded there by the same quotient calculation. The second score is $-(X-m_J)/b$.

We only need sequences with $D\to b$, since (11) excludes smaller limits and the upper bound below approaches $b$. The average squared difference of these limiting score formulas tends to $1/b-1/v$. In fact $E|X-Y/(1+s)|^2=v$, $E|X-m_J|^2=D$, and
$$
E\operatorname{Re}\big[(X-Y/(1+s))\overline{(X-m_J)}\big]=D+O(\Delta)
$$
by replacing $Y$ with $E[Y|B_0]$ and using orthogonality. Jensen bounds $E|m_J|^4$ by $E|X|^4$ uniformly, so truncating the squared scores to compacts and then expanding the compacts loses arbitrarily little by Cauchy–Schwarz. Thus the last term of (11), divided by $d_\Delta$, has liminf at least $1/b-1/v$. For a sequence of endpoint codes take lengths with rate and risk remainders $o(\Delta^2)$ by the definition of closure. Multiplying both lower contributions by $b$ proves the coefficient in (9).

**Matching upper bound.** Use W4 with $A=\hat X$ and $B=u^*\hat C$ from the cell estimates. Gaussian regression gives $E[C|X]=uX$, $E[X|C]=u^* C/(1+s)$. Orthogonality of centroid errors and the cell estimates give, writing $D_q=d_\Delta$ and $d_0=1+s$,
$$
x=1,\quad e=a=1-D_q+o(D_q),\quad d=d_0-D_q+o(D_q),\quad
f=1-D_q/d_0+o(D_q),\quad c=1-D_q-D_q/d_0+o(D_q).
$$
For example the two subtractions in $c$ are the regressions against the two residuals, whose mutual inner product is $o(D_q)$. Put $V=x-f^2/d=v+D_q/d_0^2+o(D_q)$. Then
$$
e-fc/d= V-(1-1/d_0)D_q+o(D_q),\qquad
a-c^2/d=V-(1-2/d_0)D_q+o(D_q).
$$
The quotient in (6) is $V-D_q+o(D_q)$, so (6) yields (9) from above as $R'\uparrow R$. Uniform exponential moments follow from Jensen for conditional centroids and the Gaussian moment integral (combine the three factors by Hölder). In the fixed-margin regime use $z$ a sufficiently small fixed multiple of $\eta h_*$ and $m$ as in W4 with enlarged constant. Formula (6) changes by $O(z)$ under that rate change. This proves the read upper bound; W3 applies by analog simulation. $\square$

**Exact finite-alphabet full endpoint.** With these cell labels, define $p(a,b_0)=P(A_0=a,B_0=b_0)$ and the cost $\ell(a,b_0,y)=E[|X-y|^2|a,b_0]$. Then
$$
\mathcal D_\Delta(R)=
\min_{\substack{T-A_0-B_0,\ I(A_0;T|B_0)\le R\\ |\mathcal T|\le|\mathcal A_0|+2}}
E\,\ell(A_0,B_0,E[X|T,B_0]). \tag{12}
$$
Here $T$ is generated solely from $A_0$ by the chosen kernel, independently of $X,B_0$ given $A_0$. For the converse set $T_i=(W,B_{0,-i})$. Expanding $I(A_0^n;W|B_0^n)$ and using conditional subadditivity lower bounds it by $\sum_i I(A_{0i};T_i|B_{0i})$; the upper bound is $nR+o(n)$. Include the independent uniform coordinate in $T$. For each posterior vector of $A_0|T$, record all but one component, the induced conditional entropy of $A_0$ given $B_0$, and its conditional minimum risk. These are continuous on the compact simplex: each risk is an infimum over decisions in the compact convex hull of finitely many conditional means, with a uniform modulus from bounded affine costs. Any finite convex combination in dimension $d'$ can be reduced to $d'+1$ points by subtracting a multiple of a nontrivial affine dependence until one positive weight vanishes. Approximating an integral by finite combinations and taking a compact subsequence proves the same for arbitrary tapes; $d'=|\mathcal A_0|+1$. Bayes' rule converts the reduced combination back to a kernel.

For attainability fix a finite kernel. Draw $\lceil e^{n(I(A_0;T)+\xi)}\rceil$ iid words with law $P_T^n$; select the first jointly typical one with $A_0^n$ (empirical proportions close on the support, forbidden pairs absent). To verify covering, for each typical $a^n$ round the counts within each $a$ according to the kernel, preserving that count and its support. The product of multinomial counts times the word probabilities, using the factorial bounds in J, is at least $e^{-n(I(A_0;T)+\xi/2)}$ for sufficiently small tolerances and large $n$. Thus the miss probability vanishes. Given the observed $a^n$ and selection, the side symbols are independent with their prescribed conditional laws; variances of triple proportions are $\le1/n$, so the triple is typical with high probability using a slightly wider tolerance. Independently label each word uniformly in $\lceil e^{n(I(A_0;T|B_0)+3\xi)}\rceil$ bins. The expected number of other words typical with the side and sharing the selected label is at most the codebook size times $e^{-n(I(B_0;T)-\xi/2)}$ divided by the bin count: drop the condition of losing selection after taking label probability, use independence of every original word and the side, and sum the factorial bound over at most $(n+1)^{|\mathcal T||\mathcal B_0|}$ empirical tables. The exponent is negative by the Markov identity $I(A_0;T)-I(B_0;T)=I(A_0;T|B_0)$. Decode the unique match, with a bounded default. Expected loss tends to the desired one by the finite conditional cost table, then shrink tolerances and $\xi$ diagonally. This proves (12) without invoking an external coding theorem. Equation (11) gives $\mathcal D_\Delta>b$ at **every** fixed nontrivial finite ADC: $I(X;C|B_0)>0$ since $E[X|C]$ varies on a positive-volume cell. $\square$

### Q2. Six iterated limits and the feasibility wall

For $P=1$ (or any fixed $P$, taking $k\ge P$ eventually), extend $F$ by $+\infty$ for infeasibility. The order in this table is **first operation on the left**.

| First | Second | Last | Limit of $F_{k,\Delta}(\varepsilon)$ |
|---|---|---|---:|
| $\Delta\downarrow0$ | $\varepsilon\downarrow0$ | $k\uparrow\infty$ | $v$ |
| $\Delta\downarrow0$ | $k\uparrow\infty$ | $\varepsilon\downarrow0$ | $b$ |
| $k\uparrow\infty$ | $\Delta\downarrow0$ | $\varepsilon\downarrow0$ | $b$ |
| $k\uparrow\infty$ | $\varepsilon\downarrow0$ | $\Delta\downarrow0$ | $+\infty$ |
| $\varepsilon\downarrow0$ | $\Delta\downarrow0$ | $k\uparrow\infty$ | $+\infty$ |
| $\varepsilon\downarrow0$ | $k\uparrow\infty$ | $\Delta\downarrow0$ | $+\infty$ |

**Proof.** For fixed $\varepsilon>0,k$, $\lim_{\Delta\to0} F_{k,\Delta}=F_{k,0}$. One inequality is simulation. For the other, take a near-optimal analog code sequence, mixing a small fraction of independent blocks of a better full-risk code to give strict full slack and using bounded zero decisions on those local questions if necessary. A tiny further fraction with zero rate gives strict rate slack, since $R>0$. Concatenation gives the weighted risks and the same worst depth. Fix one sufficiently long such block and repeat it. For this finite block clip decisions to a large ball, losing arbitrarily little by square integrability. Public tapes may first be reduced to a finite mixture by approximating the two expected risks with empirical averages (bounded decisions and fixed source second moments suffice). For each message and each finite tree path, approximate each measurable next-address rule and bounded terminal decision in probability by finite rectangular step functions of the visited sample vector. The same holds for the encoder and the full decision. To justify this: the sets approximable in symmetric-difference probability by finite unions of rectangles form a sigma algebra (truncate a countable union by continuity of probability and approximate a finite union). It contains the generating rectangles; approximate bounded values by simple functions. Each nonrepeating path has a fixed list of coordinates whose unconditional law has a density; the probability of an error on that path is bounded by the unconditional approximation error. There are finitely many paths. Mesh representatives converge to the inputs, so rectangular boundaries are crossed with probability tending to zero. Bounded actions and finite fourth moments transfer MSE by Cauchy–Schwarz. The new tree has the original depth. For fixed chart directions this proves convergence, without assuming an arbitrary optimal decision is continuous.

For fixed $\Delta$ and strict full feasibility, repeat a finite near-endpoint block from (12) with arbitrarily small slack (mix in silence for rate if needed). Reading that entire block costs a finite number independent of the number of repetitions. Thus the infinite-depth limit is $\mathcal D_\Delta(R)$ in this case. At fixed $\Delta>0$ sufficiently small slack is **infeasible**, not a divergent physical distortion. Combine these facts with (9) and W. $\square$

The on-path analog and ADC statements are stronger than a list of iterated limits: for fixed $P,u$ with a strict relative ADC margin and fixed gap, $k=o(P/\varepsilon^2)$ cannot buy the gap for flat chips, while $k\varepsilon^2/P\to\infty$ suffices to approach $b$ (apply W to each fixed $\tau>0$). Exact endpoint equality at a finite ADC is decided for the full risk by (12); no uniform local leading constant at its boundary is claimed. Q4 proves that if the benchmark is re-centered at the finite-ADC frontier, those infinite cells disappear while the locality gap survives. Merely counting all ADC labels costs about $2\log(1/\Delta)$ nats per raw complex sample up to cutoff terms, but that is **not** the rate of the index in W4.

### Q3. Why discretizing J does not create a genuine depth gap

For J quantize both words as above, with unit coordinate variances. Write $d_q=\Delta^2/6$. The minimum simultaneous slack, even if one requires the *one-read* risk in place of the full risk, is
$$
T_J d_q+o(d_q),\qquad
T_J=\begin{cases}
1-2ab/(a+b),& b<a<1,\\
1-b,&a=1.
\end{cases} \tag{12a}
$$
The endpoint $a=1$ is not a uniform continuation of the interior formula.

**Lower bound.** In the entropy argument of J use Gaussian comparisons with **fixed** variances $a,b$ and posterior means. Averaging the two chain expansions, the sum of the averaged marginal and conditional reference KLs per letter is at most $(D_0-a)/a+(D_{\mathrm{all}}-b)/b+o_n(1)$. If both caps tend to their endpoints then $D_0\to a,D_{\mathrm{all}}\to b$ by the product lower bound. For the conditional term give the entire analog survivor (the unused within-cell information is independent of the missing word given the survivor labels and message). Within a missing sample cell the conditional law is its original truncated standard Gaussian. Apply (10) as in (11), now with the prior score $-X$ and the full-read reference score $-(X-m_J)/b$. The limiting mean squared score difference is $1/b-1$ by orthogonality, with the same fourth-moment truncation. Averaging over erasure direction makes this calculation valid without assuming equal directional risks. Similarly the marginal contribution is at least $(1/a-1-o(1))d_q$. Thus in the interior the weighted sum is at least $(1/a+1/b-2-o(1))d_q$. At $a=1$ use in addition $D_0\le1$, so only the full-risk excess can pay for the conditional KL. These give (12a) from below.

**Upper bound.** Use J's matched law with parameters $a',b'$ differing by $O(d_q)$ from $a,b$, $c'^2=a'(a'-b')$. Keep centers continuous for this calculation. Quantizing the two matched samples to cells reduces the covering divergence from $-\log(a'b')$ by **at least**
$$
[2(1/b-1)-o(1)]d_q.
$$
Indeed split the divergence from the independent reference on centers and two cell labels. Within those cells the auxiliary density is the matched Gaussian conditional on centers, whereas the independent reference has the two truncated standard marginals. The score difference before truncation is $-\Sigma'^{-1}(E,F)^\top+(X',Y')^\top$ with residual covariance $\Sigma'$ from J. Its expected squared norm is $\operatorname{tr}\Sigma'^{-1}+2-4=2/b'-2$. Apply (10) on compact boxes, discard other nonnegative terms and grow the boxes as in Q1. Parameters stay in a compact positive-definite neighborhood for the residual; the centers may collapse to zero, which causes no difficulty since they are conditioned upon and have uniformly bounded fourth moments.

Put $\hat X=E[X'|QX']$ and similarly $\hat Y$ under the matched marginals. Use centers $(1-d_q)U,(1-d_q)V$. Under the matched law let $A$ be the variance of $\hat X-(1-d_q)U$ (the same for the other word) and $C$ the covariance between these two centered residuals. Gaussian regression gives $E[\hat X\bar U]=(1-a')(1-d_q)+o(d_q)$. The two marginal centroid errors have cross moment $o(d_q)$ by the cube estimate above, since the joint samples have nonsingular covariance uniformly. Also $X'$ is independent of $V$ and $Y'$ of $U$. Consequently
$$
A=a'+(1-2a)d_q+o(d_q),\qquad C=c'(1-2d_q)+o(d_q).
$$
Predict the missing centroid residual from the surviving one by scalar linear regression, using $C/A$ or its conjugate. After selecting a matching, **under the original independent source law**, the actual within-cell error is centered given all labels and the tape. Its average variance is $d_q+o(d_q)$ since the matching permutes all original coordinates once. This is not a conditional centering assertion given the other matched variable under the auxiliary Gaussian law. Therefore
$$
D_0\le a'+2(1-a)d_q+o(d_q),\qquad
D_1\le A-|C|^2/A+d_q+o(d_q)
=b'+(3-2b-b/a)d_q+o(d_q).
$$
These are achievable bounds: refine and truncate the centers to finite representatives with $o(d_q)$ root-mean-square error, which can only reduce divergence, then use the finite permutation covering argument at each fixed $\Delta$.

For fixed $\xi>0$ and $a<1$, take
$$
a'=a+[T_J-2(1-a)+\xi]d_q,\quad
b'=b+[T_J-(3-2b-b/a)+\xi]d_q.
$$
The sum of the two shifts divided by their respective base variances is $[-2(1/b-1)+\xi(1/a+1/b)]d_q$. Thus expansion of $-\log(a'b')$ and the divergence saving leave strict rate margin at $R$. For $a=1$ instead use $a'=1,\ b'=b+[-2(1-b)+\xi]d_q$, leaving margin $\xi d_q/b+o(d_q)$ and keeping $D_0\le1$. Send $\xi\downarrow0$. This proves (12a) and shows that there is no genuine extra depth penalty at this order. $\square$
