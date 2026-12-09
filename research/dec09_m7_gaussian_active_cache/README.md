# M7: Gaussian active readout simulated by two fixed probes; risk slack priced in bits

The bounded-error simulation [8150932](https://github.com/20171806011/EM-FloatFormer/commit/8150932d30d6dbc5293981b1c44b513d038826b0) does not simulate independent noise: if its deterministically interpolated reports are mistaken for Gaussian samples, correlations and tails are wrong. Under fresh independent Gaussian projections, two maximally independent fixed probes and an extra old-label field still simulate an arbitrary two-step active **history in total variation**. Unbiased randomized old rounding halves the leading overhead in risk-slack precision relative to the deterministic-grid construction. At a fixed strict target probability $p<1/2$, the complete coherent annulus still has the same leading old-bit rate whether the two probes are active or fixed. Exact history simulation can nevertheless be impossible with any finite deterministic old cache.

## Model

The old encoder knows the static two-dimensional coherent quantity $C$ exactly, and freezes a finite label before the late task or either read. Any other old source fields may affect the task, as long as the only observable evolving during the experiment is the measurement transcript of this same fixed $C$. A finite calibrated menu $\mathcal U$ of unit directions is public. Each choice $w$ reports $\mu_w=\langle w,C\rangle$ plus a **fresh independent** $N(0,\sigma^2)$ error, $\sigma>0$. All permitted pairs below can be acquired at the same phase-bound epoch; a repeated axis is a genuinely new scalar with new independent noise. Actions may depend on the old label, late task, private independent policy coins and earlier reports. We require a uniform per-state, per-task error probability, not average over an unobserved population. The simulator obtains exactly two real samples, then may generate as many private random bits as needed; numerical and energy budgets of decoding are not being priced. No virtual report is represented as a new physical measurement. This model excludes detector recalibration or drift that changes $C$, uncertain observation geometry, hidden common noise, and posterior-dependent noise laws.

## 1. Fixed-pair history comparator

Pick $(u,v)$ maximizing $|\det(u,v)|$. For a noncollinear menu every permitted $w=a_wu+b_wv$ satisfies $|a_w|,|b_w|\le1$ by the determinant ratios. If the menu is a single projective axis, two genuine readings of that axis with possible signed orientation changes implement the entire two-read history exactly; no extra cache is needed.

Write $\theta=(P,Q)=(\langle u,C\rangle,\langle v,C\rangle)$ and let the two fixed readings be $\widehat P,\widehat Q$. Let $\Phi$ be the standard normal CDF. With any $t>0$, the exact probability that **either** fixed scalar misses its $t\sigma$ range is
$$\rho(t)=1-(2\Phi(t)-1)^2.$$
Given a grid step $h>0$, round $P,Q$ each to one of its neighboring multiples of $h$. Append the resulting two integer index residues modulo $M$ to the original active encoding, with
$$M=\lfloor 2t\sigma/h+2\rfloor+1.$$
This appends at most $\lceil 2\log_2 M\rceil$ bits. On the good fixed-read box, each true rounded grid point is within $t\sigma+h$ of the observed scalar, so that interval contains exactly one point of its stored residue (the period $Mh$ is strictly larger than the entire interval). Thus the decoder recovers the particular old rounding realization $(P',Q')=\theta+D$; it need not know $D$. If recovery fails, use any fixed defined virtual protocol. The probability bound does not assume repeated virtual draws have the same errors as those two real reports.

**Generate a Gaussian history, with correct conditional variances.** Replay the given active policy with its original label and task. When it asks for $w$, return $a_w P'+b_w Q'$ plus an independent private $N(0,\sigma^2)$ draw, then use the policy’s resulting next decision. The policy does not see the auxiliary residues or the two real reports. The full virtual history includes its choices, the actual virtual scalars and its result; the target experiment is the full corresponding active history, not the fixed samples themselves. Coupling to an ideal simulator that gets the rounded coordinates without ambiguity can fail only on the fixed-read bad event, of probability at most $\rho(t)$.

### Gaussian comparison for arbitrary measurable feedback

Condition on the original label, task and the original policy's independent coins. For two mean parameters, suppose every access in the menu differs in mean by at most $d$. Compare their two adaptive histories with a pair of independent scalar Gaussians of means $-d/2$ versus $+d/2$ and the same variance $\sigma^2$. For each requested axis in the history simulation, map its next comparison scalar to
$$
\frac{\mu_w+\mu'_w}{2}
  +\frac{\mu'_w-\mu_w}{d}\,X
  +\sigma\sqrt{1-\bigl((\mu'_w-\mu_w)/d\bigr)^2}\,Z,
$$
where $Z$ is new standard normal. This comparison kernel uses the **two parameters being compared**, only for proving the distance bound; it is not given to the actual decoder. It implements each axis's mean and variance in both cases and may follow the induced preceding reports. The TV of full histories therefore is at most
$$2\Phi\!\left(\frac{d}{\sqrt{2}\sigma}\right)-1\ \le\ \frac{d}{\sigma}.$$
(The case $d=0$ is identical; rotate the two independent comparison scalars into their sum and its orthogonal complement to get the exact comparison-TV expression.) This bound does not replace adaptive histories by marginally correct independent reports.

For deterministic nearest rounding $|D_P|+|D_Q|\le h$, so uniformly all states, tasks and policy coins, the decoded virtual history has TV from the original at most $\rho(t)+2\Phi(h/(\sqrt{2}\sigma))-1$. In particular if tolerance risk was at most $p$, one can use **only decoder randomness** and get risk at most $p+\nu$ for any $0<\nu<1/2$: take
$$
t=t_\nu:=\Phi^{-1}\bigl((1+\sqrt{1-\nu/2})/2\bigr),\qquad h=\sigma\nu/2 .
$$
This costs at most $2\log_2(1/\nu)+O(\log\log(1/\nu))$ extra old bits. The value beyond truncating the Gaussian is that the full state-dependent active history is simulated with known leakage dependence on the rounding scale and fresh private Gaussians.

### Sharper overhead: unbiased old rounding cancels the first-order history shift

If the encoder can randomize, round each old scalar to its two neighboring grid points with weights making the rounded value **unbiased**, independently of the original code/coins and independently across the two scalars. This is permitted *before* the late task. The error obeys $E[D]=0$ and $E[D_j^2]\le h^2/4$, hence $E\|D\|_1^2\le h^2$. The decoder only recovers the two realized grid points. We compare the unconditional/specified history law, averaged over the auxiliary randomized encoding, **not** a guarantee conditional on every auxiliary label. The original encoding and its coins can still be conditioned on, because our rounding randomness is independent given the true state.

For a fixed deterministic perturbation $d\in\mathbb R^2$ and path parameter $\theta+s d$, the density $f_s(y)$ of two read values $y=(y_1,y_2)$ is the product of conditional Gaussian densities at the actions selected along that particular prefix. At any fixed transcript, even discontinuous routing chooses fixed coefficients independent of $s$. If $\Delta_i$ is the mean perturbation for the axis at step $i$, then
$$
L_s'=\sum_{i=1}^2 \Delta_i(y_{<i})[y_i-\mu_i(\theta+s d)]/\sigma^2,\qquad
L_s''=-\sum_{i=1}^2\Delta_i(y_{<i})^2/\sigma^2,\qquad L_s=\log f_s .
$$
Under the path law at parameter $s$, the score increments have conditional mean zero and conditional variance $\Delta_i^2/\sigma^2$. Consequently $E_s(L_s')^2=E_s\sum_i\Delta_i^2/\sigma^2$, and
$$
\|f_s''\|_1=E_s|(L_s')^2+L_s''|
 \le 4\|d\|_1^2/\sigma^2 .
$$
Taylor's integral remainder holds for each transcript; the uniform integrable $L^1$ bound justifies integrating. Averaging over rounding cancels the entire first derivative at the true parameter. Including the factor $1/2$ converting $L^1$ to TV and the factor $1/2$ from the integral remainder gives distance at most $E\|D\|_1^2/\sigma^2\le h^2/\sigma^2$. Adding the possible modulo mismatch yields the uniform **whole-history** bound $\rho(t)+h^2/\sigma^2$, not merely a bound on an average or individual score. Actions/answers and private policy randomness may be included by applying the same conditional comparison and data processing.

Take $t=t_\nu$ as above and $h=\sigma\sqrt{\nu/2}$. Then the original risk $p$ becomes at most $p+\nu$ using two fixed genuine scalars, and the extra old width is at most
$$\left\lceil 2\log_2\bigl(\lfloor 2t_\nu\sqrt{2/\nu}+2\rfloor+1\bigr)\right\rceil
=\log_2(1/\nu)+O(\log\log(1/\nu)).$$
This is an upper bound, not a minimum required number of slack bits. For fixed slack it is constant in source size, target tolerance, $\sigma$, and how close the measurement axes are. The $\sqrt{\log(1/\nu)}$ scale of $t_\nu$ follows, for example, from the Gaussian exponential tail bound; the exact two-read formula above avoids substituting a one-tail or independent-virtual-noise cutoff incorrectly.

## 2. Strict same-risk result on the complete coherent annulus

The approximation theorem above does not by itself imply risk at most **the same** $p$; a test already at its allowed budget may reject any positive slack. For the complete annulus of [Q6 coherent cache](https://github.com/20171806011/EM-FloatFormer/commit/4b63f565205e1045e2bd9226e963bea1ab3d4832), we can instead prove directly that fixed and active use the same leading rate at any fixed $0<p<1/2$, even when old encoders and policies can randomize.

Use $R-H\le |C|\le R$, late coherent powers in two independent orthogonal directions with common mix $\lambda>0$, and cross tolerance $\delta=\varepsilon/\lambda$. Let $\Delta$ be the maximum projective separation in the physical menu. Define
$$
F(\eta)=\left(1+\frac{\min(H,\eta)}{\delta}\right)
\left(1+\frac{\min\{R,\sqrt{R(H+\eta)},\ \eta/\sin(\Delta/2)\}}{\delta}\right),
$$
omitting the last term inside the minimum for one projective direction. If $t_p=\Phi^{-1}((1+\sqrt{1-p})/2)$, the fixed (largest-angle) box-code of 4b63f56 with radius $t_p\sigma$ succeeds on an exact-probability $1-p$ event. Its upper bound is $\log_2 F(t_p\sigma)+O(1)$ bits and uses no risk slack.

For the lower bound choose $c_p=(1-2p)/4$. The all-menu tangent packing of [8150932](https://github.com/20171806011/EM-FloatFormer/commit/8150932d30d6dbc5293981b1c44b513d038826b0) at radius $c_p\sigma$ has $K\gtrsim F(c_p\sigma)$ source states (an absolute constant factor), pairwise separated by more than $2\sqrt2\,\delta$, with every permitted measurement mean differing by at most $c_p\sigma$ from the same center state's mean for that axis. The center can be used to define a mathematical reference Gaussian oracle with honest fresh noises; we do not truncate the active reads or condition on favorable errors. For any old label, task and original policy coins, the true active experiment versus this common oracle has TV at most $c_p$, by the adaptive comparison in Section 1.

In a proof-only experiment, use the same old label and the common oracle to run both individual coordinate queries, with independent fresh policy/noise draws as needed under their allowed joint public context. For every source state each coordinate succeeds with probability at least $1-p-c_p$ (average over its original old encoding as well); by a union bound both succeed with probability at least $1-2p-2c_p=(1-2p)/2$. The proof-only second query does **not** grant extra physical reads to the tested protocol. In this experiment the joint answers depend on the state only through the old label (and shared independent randomness). The two-coordinate success rectangles of the $K$ source points are pairwise disjoint. At most one point's rectangle can contain any given joint answer. For any label, even with stochastic encoding, the sum of its conditional probabilities of those disjoint outputs is at most 1; multiplying each by its own encoder probability (at most 1) cannot increase the sum. Thus $N_{\rm old}\ge K(1-2p)/2$, also after conditioning and averaging any independent shared seed.

It follows that for either active or fixed,
$$b(p)=\log_2 F(\sigma)+O_p(1).$$
The strict-$p$ fixed-minus-active overhead is at most an absolute constant plus $2\log_2\max(1,t_p/c_p)+\log_2(2/(1-2p))$: increasing the scale of $\eta$ increases either effective width by at most that same scale. The constants are uniform over physical geometry and precision for a fixed $p$, not a claim uniform as risk simultaneously tends to 0 or $1/2$. This result covers the two late coherent power queries (and larger port menus containing them, since the fixed estimate works for all coherent phases), not arbitrary source supports at strict risk.

## 3. Why no zero-slack *history* theorem follows

Here is a strict obstruction even beyond the choice of maximizing fixed pair. The menu has the two orthogonal axes $x,y$, with repetition allowed. The active policy reads $x$ first, then reads $x$ again if that report is negative, else $y$. Consider any source containing a two-dimensional rectangle (realizable inside a coherent Gram disk) and any finite **deterministic** cache and fixed schedule, which may vary with the cache label but not the first report. Private randomized postprocessing is unrestricted.

- If the label uses fixed $xx$, it cannot contain two points with the same $x$ but different $y$ and exactly simulate the active histories: its distributions are identical for the two points, while the active $y$ branch occurs with positive probability and its read differs in distribution.
- If the label uses $yy$, two points sharing $y$ and differing in $x$ already differ in the active first report and cannot be simulated.
- If the label uses $xy$ or $yx$, take two points with the same $y$ but different $x$. The fixed pair has the TV of **one** informative $x$ read. The active full history has strictly larger TV. On any negative first report, both first-report densities are positive, and the two possible second Gaussian means on the repeated $x$ branch differ. Their likelihood ratio ranges over $(0,\infty)$; the signed weighted density difference takes both signs. Integrating its absolute value over the second report is strictly greater than taking the absolute difference of the first-report densities. The positive-report branch cannot reduce TV. This violates data processing for exact emulation.

Thus label cells each have at most one point per horizontal or per vertical line, according to schedule type. On an arbitrarily large $K\times K$ Cartesian grid in the rectangle, every label has at most $K$ points. No fixed finite deterministic label collection covers all such grids. This is **not** a strict-$p$ cache separation (Section 2 establishes agreement of rates on the annulus); nor a lower bound for exact emulation with randomized encoders or randomized fixed schedules. It shows why simply setting the TV slack to zero in a uniform simulator assertion is not sound.

## Prior work and checks

[Gaussian noisy-index A2](https://github.com/20171806011/EM-FloatFormer/commit/351a81fa0d52368e49cdbe429cf47b0cb2b4d0f4) concerns a different scalar conditional geometry. [M7 sector](https://github.com/20171806011/EM-FloatFormer/commit/18a00acd7bafb72b668c56e0c47eed7a0c24405f) treats a zero-cache minimax estimate with bounded projection errors. [Bounded-error fixed simulation](https://github.com/20171806011/EM-FloatFormer/commit/8150932d30d6dbc5293981b1c44b513d038826b0) is a legal-box transcript argument, not a distributional one. The distinct steps here are second-order **adaptive Gaussian path** smoothing under stochastic old rounding, the strict-risk annulus proof, and the zero-TV obstruction.

Run `python3 -B verify.py | cmp - exact-check.txt` and `lean --trust=0 -DwarningAsError=true GaussianActiveCache.lean | cmp - lean-axioms.txt` under pipefail, then `sha256sum -c SHA256SUMS`. Exact rational replay uses Machin's identity and signed Taylor remainders to enclose actual standard Gaussian paired tails and the strict nonrepeat/repeat TV numerical control; it also checks unbiased rounding variance, grid residues including report endpoints, and finite predictable moment algebra. Lean 4.19.0 checks 11 scaled statements for those algebraic cores and the risk-slack/counting arithmetic. Gaussian integrals, density smoothing in total variation, annulus packing, and physical eligibility are written proofs/assumptions, not end-to-end Lean. No sorryAx, model, receiver, data run or performance/power measurement.
