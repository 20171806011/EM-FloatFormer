# Variational tests with one or two flat risk measures

Write \(K=\kappa D_\delta\), \(K_*=\kappa D_*\), and \(H_\eta(z)=H(z+\eta)\). The source, clipping, frozen seed, principal query, grid and normalization are those of [the global proof](PROOF.md). Flatness on a collision scale means its signed-action interval discrepancy (3) is at most \(\xi/\lambda\). We obtain the following sufficient conditions for all sufficiently small \(r\), with constants on each fixed ray.

| \(K\) | Bounds on \(N_*(r)\) |
| --- | --- |
| \(K\ge1.621026597\) | \(c r^{-2}(1+\log(1/r))^{-B}\le N_*(r)\le C r^{-2}\) |
| \(K\ge1.846213033\) | \(c r^{-2}\le N_*(r)\le C r^{-2}\) |

The first line refines the enclosure for the optimal scalar test in the two-flat-risk argument. The second line uses different risk weights at the two states and a common random choice of colors. The numerical thresholds are sufficient values. The exact minimax threshold for the model remains open.

## The scalar optimum with both risks flat

In the ideal constant-density calculation, let \(w\ge0\) weight the risk sum and write \(v=wH_\eta\). In signed scaled-action coordinates \(H_\eta\) is evaluated at the absolute coordinate. If the superlevel set \(\{v>t\}\) has length \(2s_t\), it contains scaled action mass \(2p s_t\). The grid variance inequality gives a cubic lower contribution proportional to \((2p s_t)^3\). Its constant is sharp for a single weighted test in this calculation. Nest the occupied query intervals around the target center in order of decreasing \(v\); every superlevel set then has the minimum second moment for its length. This is a sharpness statement for the relaxed, centered variance estimate. Actual protocol queries can impose additional constraints.

The two weights can also be chosen separately when both risk measures are flat. Fix a query and normalize the two targets to zero and one. For risk weights \(a,b\), the exact binary coefficient \(L(a,b)\) is the infimum over readers of \(aR+bR'\). Each reader gives a linear function of the weights, so the infimum is concave. Reflection about the sensor midpoint and exchanging the two outputs gives \(L(a,b)=L(b,a)\). Concavity at the midpoint now gives \(L(a,b)\le L((a+b)/2,(a+b)/2)=(a+b)H/2\). Both states have the same robust flat-density budget cap \(3p/A-2\); equalizing the weights pointwise preserves its total cost. Thus the following scalar optimum also covers separate nonnegative weights with this shared cap.

The cost at level \(t\) is the integral of \(1/H_\eta\) over that superlevel set. Its minimum over sets of length \(2s_t\) is \(2J_\eta(s_t)\), where \(J_\eta(s)=\int_0^s H_\eta(z)^{-1}\,dz\). Indeed, moving the portion outside \([-s_t,s_t]\) to the missing portion inside can only decrease the integral. Integrating in \(t\) gives a ratio of nonnegative sums. It cannot exceed the supremum of the individual benefit-to-cost ratios. The single level \(v=\mathbf1_{[-d,d]}\) attains the ratio at radius \(d\). Thus the sharp squared threshold of this scalar-weight, constant-density variance calculation is

\[
 C_{\rm ff}(\eta)^2=\min_{d>0}\frac{6J_\eta(d)}{d^3}.
\]

The quotient diverges at both ends, using \(H_\eta(z)\le e^{-(z+\eta)^2/8}/2\) at infinity. Each interior minimizer satisfies \(d/H_\eta(d)=3J_\eta(d)\). Taking the infimum over positive \(\eta\) gives \(C_{\rm ff}(0)\), by monotonicity and continuity on each fixed compact interval. For the finite-discrepancy implementation only the single interval test is needed. Its weighted error is controlled by bounded variation as in [the shell proof](SHELL.md).

For the limiting optimum the radius search can be restricted to \([2,\sqrt{24}]\). For \(d\le2\), the bound \(H\le1/2\) gives \(6J_0(d)/d^3\ge3\), above the squared witness below. Write \(f=1/H_\eta\). Since the expectation of the hyperbolic secant decreases on the positive axis, for \(0\le t\le1\) one has
\[
 f(td)/f(d)\le \exp[-d^2(1-t^2)/8]\le\exp[-d^2(1-t)/8].
\]
Integrating yields \(J_\eta(d)/(d f(d))\le (8/d^2)(1-e^{-d^2/8})<8/d^2\). Thus for \(d\ge\sqrt{24}\) the derivative of \(J_\eta(d)/d^3\) is strictly positive. This is an analytic exclusion of both exterior radius ranges in the limiting variational problem.

## A pair with one flat risk

Let both states pass the tent screen. Suppose the action measure has density approximation \(p\) and just the first risk measure has density approximation \(q\). Both approximations hold throughout the same interval containing the scaled action ball of radius \(d\). With \(T(z)=(d-z)_+\), the screen and flatness give

\[
 q\le 3p/A-2+O(\xi),\qquad
 \lambda\int T\,d\nu_{x'}\le2(3p/A-2)\int_0^d T(z)\,dz+O(\xi).
\]

Here and below \(\int T\,d\nu\) means the pullback \(T(\lambda|a-\alpha|)\). The first inequality follows by integrating the tent against both flat measures. The second uses only flatness of the action measure and the tent screen for \(x'\). Also \(p\ge2A/3-O(\xi)\).

For nonnegative risk weights \(a,b\) and Gaussian densities \(f,g\) at the same query, completion of the square lower-bounds \(aR+bR'\) by the squared target difference times \(\int abfg/(af+bg)\). Reflection about the midpoint exchanges \(f,g\). Averaging the two integrands and using \(1/U+1/V\ge4/(U+V)\) gives

\[
 \int\frac{abfg}{af+bg}
 \ \ge\ \frac{2ab}{a+b}\int\frac{fg}{f+g}
 \ \ge\ \frac{2ab}{a+b}H_\eta(z).
\]

For a zero weight the bound is zero. Take the weights \(a(z)\) at the flat state and \(T(z)\) at the other. Let \(v(z)\) be a nonnegative decreasing step function supported on \([0,d]\), with

\[
 v(z)\le H_\eta(z)\frac{2a(z)T(z)}{a(z)+T(z)}.
\]

Define \(I=\int_0^d z^2v(z)\,dz\) and \(C=\int_0^d(a(z)+T(z))\,dz\). Each superlevel set of \(v\) is a centered interval of radius \(s_t\), apart from a possible choice of endpoints. Applying the finite-grid variance bound to each and integrating gives a lower bound \(2K_*^2 p^3 I-O(\xi+r^2)\) on the scaled two-risk cost. Indeed, the normalized grid term is \((K_*^2/12)\int[(2ps_t)^3+O(\xi+r^2)]\,dt\), and \(\int s_t^3\,dt=3I\). The discrepancy holds uniformly including both endpoint conventions. The finite set of step jumps has bounded total variation, so the upper bound is \(2(3p/A-2)C+O(\xi)\). This yields

\[
 K_*^2 p^3 I\le (3p/A-2)C+O(\xi+r^2).
\]

Since \(3p/A-2\le(p/A)^3\), a strict margin \(A^3K_*^2I>C\) rules out this collision. The order of choices of the source partition, \(A,\ell,\xi,r\) is the one in the global proof. The finite test and its variation are fixed first.

## Exact variational formula for a fixed tent

Within the preceding harmonic lower bound, the least flat-state weight paying for a prescribed effective level \(v<2TH_\eta\) is

\[
 a_z(v)=\frac{T(z)v}{2T(z)H_\eta(z)-v}.
\]

The zero level costs zero, including where \(T=0\). The marginal cost at level \(t\) is

\[
 c_z(t)=a_z'(t)=\frac{2T(z)^2H_\eta(z)}{(2T(z)H_\eta(z)-t)^2}.
\]

Set \(c_z(t)=+\infty\) when \(t\ge2T(z)H_\eta(z)\) and \(t>0\). For fixed \(t\) the marginal cost increases with radius. This follows from \(c_z(t)=(2H_\eta(z))^{-1}(1-t/(2T(z)H_\eta(z)))^{-2}\). Thus centered intervals minimize the cost of each superlevel length, exactly as in the scalar case.

For a trial squared threshold \(k\), the sharp excess \(kI-C\), optimized over all such weights at the fixed tent, is

\[
 -\int_0^d T(z)\,dz+
 \int_0^{2T(0)H_\eta(0)}
 \max_{0\le s\le d}\left\{\frac{k s^3}{3}-\int_0^s c_z(t)\,dz\right\}dt .
\]

To see equality, express \(a_z(v)\) as \(\int_0^v c_z(t)\,dt\). The displayed maximum upper-bounds every level's contribution. Choose the largest maximizing radius at each level; zero is allowed. As \(t\) increases the integrand for any added interval of radii decreases, so the largest maximizing radius is nonincreasing. More explicitly, if a larger radius maximized at a higher level, its increment over the smaller radius would be nonnegative, hence also nonnegative at the lower level, contradicting maximality there. A maximum exists since the finite objective is continuous up to any interior radius in its domain and tends to minus infinity at a positive-level singular boundary (the smooth function \(2TH_\eta\) is Lipschitz on the compact interval). These nested intervals define a measurable decreasing \(v\) by layer cake. Truncating the level integration and approximating radii by inner step functions gives the same supremum with finite step tests. This formula characterizes the optimum of the fixed-tent harmonic bound. The following finite witness suffices for the stated ray, without a claim that its chosen profile minimizes over all tents or that the harmonic bound saturates the unequal-weight Gaussian integral.

There is also an exact replacement for the harmonic relaxation when optimizing **decreasing radial effective weights**. For \(T=T(z)>0\), put

\[
 L_z(a)=\int \frac{aT fg}{af+Tg},\qquad
 L_z'(a)=\int\frac{T^2fg^2}{(af+Tg)^2},
\]

where \(f,g\) have separation \(z+\eta\). The derivative formula follows by domination by \(f\). It is positive and decreases with \(a\); \(L_z(0)=0\) and \(L_z(a)\uparrow T\) by monotone convergence. This is the exact Bayes risk for squared separation one and the two unnormalized prior weights. A smaller Gaussian separation has at least this Bayes risk, since scaling the larger-separation observation and adding independent Gaussian noise simulates the smaller-separation experiment. Thus the least admissible weight for level \(t<T\) is \(L_z^{-1}(t)\). In the variational formula replace \(c_z(t)\) by \(1/L_z'(L_z^{-1}(t))\), set it to infinity for \(t\ge T(z)\), and integrate levels up to \(T(0)\). The proof by nested maximizing radii still applies: convexity of \(L_z^{-1}\) ensures its marginal cost increases with the level. Equivalently, one can first restrict levels and radii to finite grids, maximize over nested prefixes by the same increasing-cost argument, and take the supremum over inner step approximations. This gives the sharp fixed-tent variational value for the exact asymmetric kernel within that radial class. The numerical comparison below uses the cheaper certified harmonic formula.

## Finite witnesses and exact arithmetic

Both tests use \(\eta=10^{-7}\) and integer height units \(U=10^{12}\). For the flat/flat test take \(d=171/50\) and \(n=1024\) equal cells. The integer lower height at each node comes from the inherited Gaussian enclosure with downward conversion to units \(U^{-1}\). Subtract \(\lceil U(d/n)^2/4\rceil\) from each node. Since \(|H''|<2\) here, the corrected chord lies below \(H_\eta\). The upper chord of the rounded-up reciprocal endpoints majorizes \(1/H_\eta\) on each cell by convexity. The integer trapezoid test compares the sum with \((1.621026597)^2d^3/6\).

For the one-flat test set \(d=5.24\), \(b=4.59\), \(s=1.70\) and \(\gamma=23/20\). Use \(n=1024\) equal cells on \([0,b]\). Put \(x_j=jb/n\) and let \(h_j\) be the integer lower height at the right endpoint \(x_j\), \(1\le j\le n\). Choose the integer effective levels by

\[
 L_0=\lfloor\gamma T(s)h(s)\rfloor,\qquad
 L_j=\min\{L_{j-1},\lfloor\gamma T(x_j)h_j\rfloor\}.
\]

Here \(h(s)\) is also an integer lower height. The actual effective weight is \(L_j/U\). With \(D_n=100n\) and \(t_j=524n-459j\), the right-endpoint tent is \(t_j/D_n>0\). The cell's flat-state weight is \(a_j/U\), where \(a_j\) is the smallest nonnegative integer satisfying

\[
 L_j(a_jD_n+t_jU)\le2a_jt_jh_j .
\]

Both \(H_\eta\) and \(T\) dominate their right-endpoint lower bounds across the cell. Monotonicity of the harmonic mean in either weight guarantees the pointwise inequality throughout. Take effective and flat-state weights zero past \(b\); the other endpoint pays the whole tent. The final integer comparison is exactly

\[
 \frac{d^2}{2}+\frac{b}{nU}\sum_{j=1}^n a_j
 < (1.846213033)^2\,\frac{b^3}{3n^3U}\sum_{j=1}^n (j^3-(j-1)^3)L_j .
\]

The integer enclosure and the two Lean certificate predicates are in [variation_certificate.py](variation_certificate.py) and [Variation.lean](Variation.lean). The \(\texttt{--emit-lean PATH}\) option emits a module with all finite height and weight data. Its two theorems recompute both sums and all cell conditions in the kernel. The provenance of the integer lower heights and the scope of the continuous formalization are recorded in [COVERAGE.md](COVERAGE.md).

## Removing the subset-index cost for the one-flat test

Retain the positive mass selected in the global proof, with at most \(B\) bad levels per state. Mark the union of its action-bad and risk-bad levels across all three grids. For a far pair in the same message and principal-mean bin, its level **must belong to both states' lists**. In fact, if either list omits it, the common action measure and that endpoint's risk measure are flat on the common covering interval. The other endpoint still passes the tent screen. The preceding one-flat test excludes the pair. The quantifiers here allow different risk measures and different lists within the same message.

Choose independent uniform values \(U_j\in\{0,1,2\}\) for all levels. Retain a state when its color at each level in its list agrees with the corresponding \(U_j\). Conditional on the state this has probability \(3^{-\#\mathrm{list}}\ge3^{-B}\). Averaging over the finite color vector therefore gives one fixed assignment retaining at least this fraction of the previously retained mass. For a surviving far pair its level belongs to both lists, so their colors there must agree. The separation interval \((b_j,2b_j]\) forces their mod-three colors to differ. This excludes all far pairs in the same message and principal-mean bin. The box and bounded-density argument gives \(N_*(r)\ge c r^{-2}\). The two-flat test only forces a far level to belong to at least one list and uses the earlier subset count.

The weaker incidence property alone permits a logarithmic loss. Take positions
\(s_i=4^i h\) for \(1\le i\le\lfloor\log_4(L/h)\rfloor\) in a fixed interval
\([0,L]\). Give point \(i\) just band \((4^ih/2,4^ih]\). For every \(k<i\),
the distance is at least \(3\,4^ih/4\) and strictly less than \(4^ih\), so the
higher endpoint's sole band covers the pair. For any fixed \(C\), after
discarding a fixed number of initial indices, all remaining spacings exceed
\(Ch\). A cover by sets of diameter \(Ch\) requires order \(\log(1/h)\) sets.
This realizes the obstruction for the one-endpoint bad-band counting lemma.
Whether such a configuration can support enough mass at admissible risk in
the complete Gaussian protocol model remains open.
