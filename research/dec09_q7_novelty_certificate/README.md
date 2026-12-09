# Q7: a matched change witness can certify a noise-innovation test

**Result.** One old estimate and one current number cannot uniformly
distinguish repeated error from a genuine innovation if true state
change is unrestricted. One separately derived measurement of the
physical change can make the distinction testable. However, a witness
with the right units, correct change and **the same calibrated marginal
variance** can still destroy the test if its error follows the original
innovation. The exact covariance boundary is half the original
difference-error variance. With a reliable matched witness, the best
test after selecting a particular cached value is also strictly weaker
than the best unconditional acquisition-level test.

## Contract: three different mechanisms, two acquisition resources

In matched physical units (e.g. Hz), retain only the old numeric estimate
$X=\theta+E_0$. One later matched receiver reading is
$Y=\theta+\Delta+E_1$. The underlying old value $\theta$ and actual change
$\Delta$ are fixed but unknown and unrestricted. The errors are centered
joint Gaussian; $\operatorname{Var}E_0=\operatorname{Var}E_1=\sigma^2>0$.
The regimes compared are:

- **Carried error** $H_0$: $E_1=E_0$. This could be an actual later state
  readout still using the old standard/reference error. It need not have
  the old true value or the same reported bytes.
- **Innovation** $H_1$: $D=E_1-E_0$ has specified variance $q>0$.
  Equal Gaussian marginal variances require $q\le4\sigma^2$.
  The actual independent-error alternative is $q=2\sigma^2$.
  Other $q$ values define contrast-variance alternatives, not independence
  certificates.
- A **literal old replay** $Y=X$ is a third mechanism, not the carried-error
  model when $\Delta\ne0$. An exact comparison with a known original can
  flag byte reuse in some interfaces; it does not test correlated errors
  on a current physical readout. For example the state-corrected residual
  below equals $-\Delta-\zeta$ on an unchanged raw replay, not the
  carried-error residual $-\zeta$. Do not use this Gaussian test to
  authenticate arbitrary copies, renders, timestamps, or sample IDs.

The separately charged witness is a valid estimate
$C=\Delta+\zeta$ from an independently defined physical differential
reference with known noise variance $v=\tau^2>0$. It can require a separate
old anchor and later matched measurement; their eligibility, retained
old reference basis, response gain and time correspondence are necessary
receipts, not obtained for free from $X$. The witness **targets the state
change**, not a second presentation of $Y-X$. Our main independent
witness has $\zeta$ independent of both receiver errors; the theorem
then relaxes that premise to a known cross-covariance cap. Independent
physical truth and statistical error independence are separate claims.
All jointly Gaussian laws meeting the stipulated bounds are admitted.
No RF timing, new sampling, zero-drift assumption or field qualification
is inferred from a source name.

Fix $0<\alpha<1$ for worst-case false declaration of **innovation** under
$H_0$. Score the worst-case probability of declaring it under $H_1$;
tests may randomize independently. In the main result these
probabilities include randomness of both acquisitions, with worst
case over the fixed physical states and permitted noise law, not
a conditional guarantee after choosing records by cached value.

## 1. Sharp limits with and without the matched witness

**No witness.** Write $(X,Y-X)$ with nuisance mean $(\theta,\Delta)$.
At either fixed regime, use independent *proper* $N(0,L^2)$ priors for
these unknown means solely for a minimax lower bound. Dividing both
coordinates by $L$ makes their two mixed laws converge in total variation
to the same standard bivariate Gaussian. A uniform level-$\alpha$ test
has mixed size at most $\alpha$; its worst-regime power cannot exceed
its mixed power, which is at most $\alpha+o(1)$. Letting $L$ grow gives
the sharp maximum $\alpha$ (the independent $\alpha$ coin attains it).
Changing actual state can hide ordinary differences; it is not merely
a common-noise model with state fixed. This result allows no observation
beyond the old and one new numeric value and does not claim impossibility
when $\Delta$ is independently known or bounded in a smaller class.

**With a matched witness.** Let $R=Y-X-C =D-\zeta$. It is invariant to
both physical values, with variance **$v$** under $H_0$; under $H_1$,
$$\operatorname{Var} R=v+q-2c,\qquad c=\operatorname{Cov}(D,\zeta).$$
Given an authenticated bound $|c|\le \bar c$, put
$b=\min(\bar c,\tau\sqrt q)$; if no useful cap is known, set
$b=\tau\sqrt q$ by Cauchy–Schwarz. The resulting sharp size/power curve is
$$
\boxed{
\sup_{\text{uniform size}\le\alpha}\inf_{H_1,\theta,\Delta}\operatorname{power}
=
\begin{cases}
2\bar\Phi\big(z_\alpha\sqrt{v/(v+q-2b)}\big),&b<q/2,\\
\alpha,&b\ge q/2,
\end{cases}
\quad z_\alpha=\Phi^{-1}(1-\alpha/2).}
$$

When $b<q/2$ the optimal decision calls innovation iff
$|R|>\sqrt v\,z_\alpha$. Tail power is increasing in the alternative
variance; $c=b$ is least favorable. When $b\ge q/2$, take $c=q/2$
to give both regimes the **same** $R$ law. Either coupling is feasible:
make $D\sim N(0,q)$ independent of $S\sim N(0,\sigma^2-q/4)$,
take $E_0=S-D/2$, $E_1=S+D/2$, and
$\zeta=(c/q)D+U$ for independent $U\sim N(0,v-c^2/q)$.
Zero latent variance is allowed if needed; the matched least favorable
residuals have positive variance $v$ or larger. In particular for
$q=2\sigma^2,v\ge\sigma^2/2$, $c=q/2$ leaves $E_0,E_1$
**actually independent** and $C$ with its advertised marginal variance,
yet the old-error regime and innovation have identical residuals.
This is a falsifier for a witness qualified only by marginal RMSE.
Without an authenticated covariance cap, $\tau<\sqrt q/2$ is exactly
the strict precision requirement for a guaranteed advantage, and
equality already permits masking.

**Why no other function of the three numeric fields beats this rule.**
Fix the stated least-favorable Gaussian law at each endpoint. In
coordinates $((X,C)/L,R)$, use the same proper independent $N(0,L^2)$
priors on $\theta,\Delta$. The first two-coordinate covariance tends
to $I$ and their cross-covariances with $R$ tend to zero (the factors
are $L^{-2}$ or $L^{-1}$ in the added noise terms). The Gaussian joint
densities converge in total variation to independent standard noise
in the first two directions and the stated one-dimensional residual.
For clarity, covariance convergence here is to a positive-definite
matrix, so the Gaussian densities converge pointwise; unit integral
then gives total variation convergence. The average size inequality
is uniform before the limit; the limit comparing two variances is
the ordinary [Neyman–Pearson](https://doi.org/10.1098/rsta.1933.0009)
bound, continuous in size at $0<\alpha<1$. When the alternative
variance is larger the likelihood ratio increases in $R^2$.
When the two variances equal, the product laws coincide and the
limit bound is $\alpha$. This proves sharp worst-case assertions
without an improper prior or a claim of equal **full** finite-scale
data laws at each fixed $(\theta,\Delta)$.

An independently known exact change is effectively the noiseless
$C=\Delta$ baseline: $R=0$ in carried-error and nonzero almost surely
under the continuous innovation law. An exact same-state assumption
would give that control at zero extra read cost, but needs independent
truth and is not implied by short time gaps. A witness of a different
physical direction or an unmapped bandwidth provides no justified
subtraction. A known nonzero gain on $\Delta$ can be converted to
common units before using the variance/error contract. An unknown
gain, unmetered bias, non-Gaussian contamination, or quantized
zero-support test is a different model.

## 2. After picking one cached value, the power certificate changes

For the **independent** witness and exact shared-versus-independent
receiver errors only, condition the experiment at a specified old value
$X=x$ (using its Gaussian conditional law). The unknown $\theta$ leaves
the old error fixed at $x-\theta$. Under $H_0$ the residual is still
$-\zeta$; under $H_1$ it now has mean $\theta-x$ and variance
$\sigma^2+v$ rather than $2\sigma^2+v$. The two-sided rule's lowest
power is at mean zero, since the probability of a centered finite
interval is maximal when the Gaussian is centered there. For the
matching upper bound, take $\theta=x$ under $H_1$ and wash out
the independent unknown $\Delta$ in $C$ by its own proper broad
prior. Thus the exact conditional power is
$2\bar\Phi(z_\alpha\sqrt{v/(v+\sigma^2)})$.
Without $C$, at fixed $x$ the null $Y-x=\Delta$ is a point mass at every
possible difference as $\Delta$ varies; uniform size requires a test
probability at most $\alpha$ there, so no advantage. Do not apply the
unconditional stronger rate as a uniform guarantee after selecting
on the old output. This conditional result does not cover the partially
correlated witness, or additional selection on the later report.

For desired miss rate $\beta$ with $1-\beta>\alpha$, the necessary
and sufficient separated-model condition is
$$
\frac{v+q-2b}{v}\ \,\ge
\left(\frac{\Phi^{-1}(1-\alpha/2)}{\Phi^{-1}((1+\beta)/2)}\right)^2 ;
$$
use $q=\sigma^2,b=0$ in the specified conditional model, not in
general. For $\alpha=.05,\beta=.20$, the required variance ratio is
about $59.85$. With a truly independent witness its SD needs to be
at most $0.18435\sigma$ unconditional, or $0.13036\sigma$ conditional.
At witness SD $0.5\sigma$, corresponding powers are only $0.51355$
and $0.38075$; the unconditional arbitrary-coupling power at that
precision is about $0.28375$. These are analytic risk values at a
**one-current-read, one matched witness** budget, not field rates.

## 3. Statistical novelty is not a safe-fusion license

The target of fusion is the **current** physical value $t=\theta+\Delta$,
with loss squared error in squared physical units. Here assume an
independent witness and a separately validated continuous envelope
$\rho=\operatorname{Corr}(E_0,E_1)\le\rho_\ast\le1$, with the endpoint
admitted. The minimax estimator is $Y-aR=(1-a)Y+a(X+C)$, where
$$g=\sigma^2(1-\rho_\ast),\quad
a=g/(v+2g),\quad
\sup \mathrm{MSE}=\sigma^2-g^2/(v+2g).$$
Its risk is the displayed endpoint's quadratic minimum and is
nondecreasing in $\rho$ for this $a\in[0,1/2]$. To see the bound against
arbitrary estimators, fix the endpoint and give $t$ and $\Delta$
independent broad proper Gaussian priors. Conditional on $R$, the
two measurements $(Y,C)$ are Gaussian location observations of
$(t,\Delta)$ with known means adjusted by conditional regression and
error covariance $\Sigma$ independent of $R$. In the diffuse-prior
limit the first-coordinate posterior variance converges to
$\Sigma_{11}=\operatorname{Var}(E_1\mid R)
=\sigma^2-g^2/(v+2g)$ (for example by the covariance update
$\Sigma-\Sigma(L^2I+\Sigma)^{-1}\Sigma$).
Bayes risk under these proper priors lower-bounds worst-case risk.
If the old error could be carried intact, $\rho_\ast=1$ gives **no
guaranteed MSE reduction**, even though the matched witness may
sometimes support a statistical novelty call. A threshold crossing
on the same pooled record is not a separately validated conditional
correlation envelope. No fusion guarantee is claimed under the
correlated-witness alternative.

## Relevance and reproduction

Measure or certify the **physical change** on an independent matched
reference, its calibration precision and permissible covariance with
the original difference. Independently register the error budget and
whether the claim is conditional on old-cache selection. Without these,
return **novelty not certified** rather than turning a change in
numbers into a statement about independent noise or proving the old
physical state still valid. Actual acquisition provenance is separate
from every probability above.

This differs from [Q7 reuse and file identity](https://github.com/20171806011/EM-FloatFormer/commit/91769b208d3d0fba92f522429f42026084eb221e),
[M8 exact stale-state detection with private error](https://github.com/20171806011/EM-FloatFormer/commit/249a929fab1d94d383e7375335c57481d22fc294),
[Q13 deterministic joint-error routing](https://github.com/20171806011/EM-FloatFormer/commit/6b454457a51f926f6dadd7e67787d034964c2837)
and [common-noise parity](https://github.com/20171806011/EM-FloatFormer/commit/8c664c8e722dbf61bfaf5ffb9220c0f2245fb0f5):
the null/alternative here concern **the error law**, not a physical
step with a fixed known error law. There is no new archive hunt,
receiver, instrument, hardware power, or empirical rate.

```sh
python3 -B verify.py | cmp - exact-check.txt
lean --version
lean --trust=0 -DwarningAsError=true NoveltyWitness.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The checker exhausts rational covariance masks and exact fusion
inequalities, validates finite broad-prior covariance matrices,
and evaluates the analytic Gaussian powers numerically without
random samples. Lean 4.19 verifies ten scaled algebraic claims
including reuse versus literal replay, covariance masking and
strict separation, the sharp precision/covariance implication,
the fresh-but-masked Gram construction, fixed-cache centering
and the fusion square. Gaussian TV convergence, optimal testing,
and normal location minimax lower bounds are written proofs, not
end-to-end formalized. No `sorryAx`, collection, host/model run or spend.
