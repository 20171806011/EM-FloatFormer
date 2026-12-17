# When the audit reference is itself fallible

A nominal ground-truth instrument may reject, certify the wrong value, or share the primary reader's latent failure. This note replaces the ideal truth step of [paid blind auditing](./PRICED_AUDIT.md) with a calibrated finite channel. It identifies what a calibrated channel can certify, how uncertain calibration propagates into a risk bound, and when unlimited repetitions are observationally useless. No physical reference or learned model was tested.

## 1. Contract and accounting

A target \(X\) has a finite alphabet \(\mathcal X\). Think of a binary switch position in an optical inspection fixture. The primary reader locks its output, apparent validity, and answer it would use if its regular repeat erased. In a stratum \(v\), these public fields specify a table \(\ell_v(x)\). Examples are the primary wrong-acceptance indicator given the true position, or the signed shortage \(b(x)(q-I^{\rm good}(x))\) of [ROBUST_HANDOFF.md](./ROBUST_HANDOFF.md). The retained calibration tag, selected operating action and observable environmental class can also be part of \(v\). Lock them before seeing any reference result.

A funded audit at known blind probability \(\pi_t\) chooses a reference procedure and sees \(Z\) in a finite alphabet \(\mathcal Z_v\). \(Z\) may be a tuple including rejects, wrong valid-looking values, and multiple correlated reference readings. It is not declared true. The relevant column-stochastic channel is
\[
Q_v(z\mid x)=\Pr(Z=z\mid X=x,\ v,\ \text{paid reference procedure and pre-reference history}).
\]
A known stable kernel, or a guaranteed convex uncertainty set for each of its columns, is the statistical premise. Conditional on these pre-audit variables, the blind lottery must not use the latent truth or the future result. Reference errors may be correlated with the primary output **through the conditioned stratum**; they need not be independent among repeated readings. A passed calibration outside that stratum is not the same premise. A reference that changes the target after the primary response was locked is a different protocol.

Reserve a hard upper bound on the entire selected reference procedure **before** doing it, and charge each actual reading, including rejects. For a bounded adaptive tree reserve the maximum remaining physical cost, releasing only unused reservations after the path is complete. Pay calibration controls and their reads too. A guard that cannot fund an audit records \(\pi_t=0\), never “try, then pay only if the result was useful.” Separate primary and audit balances preserve the joint prefix cap. No probability bound in this note authorizes physical spending, and no improvement of statistical identification adds credits.

## 2. Exact identification and the price of a weak reference

Regard \(Q_v\) as a matrix with rows \(z\) and columns \(x\). Suppress \(v\). For an arbitrary mixture \(p\) of true targets, the reference law is \(Qp\), and the target loss is \(\ell^\top p\).

**Identification criterion.** The loss is determined by the reference law for *every* target mixture if and only if
\[
\boxed{\ell\in \operatorname{range}(Q^\top).}
\]
If \(Q^\top g=\ell\), the observed score \(g(Z)\) is unbiased conditional on \(X\) and has mean \(\ell^\top p\). A negative score or a score above one is allowed for this estimator, not a physically negative loss. Conversely if \(\ell\) is not in that range, some \(h\in\ker Q\) has \(\ell^\top h\ne0\). The columns sum to one, so \(1^\top h=0\). Small perturbations \(p_0\pm\epsilon h\) of a positive distribution are both valid, give the same \(Qp\), and have different losses. No number of independent cases with that observable law resolves the distinction.

This theorem applies to the **whole reference transcript**. For a randomized mixture of known reference actions with settings recorded, stack the action-weighted kernels; only actions of positive probability supply rows. It can matter whether readings concern the same event. For two-bit \(X\), asking a single perfect sensor for either coordinate at random gives just the separate marginals. The worlds \(X_1=X_2\) and \(X_1=1-X_2\), with a fair first bit, have identical such marginals and opposite parity. Reading both coordinates on the same event identifies the parity, at the cost of both reads. Mixing up these two data layouts overstates the rank of the experiment.

### 2.1 A sharp binary conditioning number, including reject states

For \(X\in\{0,1\}\) put \(\Delta=\mathrm{TV}(Q_0,Q_1)\), with \(Q_x\) the law of \(Z\) at truth \(x\). If \(\Delta=0\), only a constant target score can be identified. Otherwise the **smallest possible range** of an unbiased reference score is
\[
\min_{Q^\top g=\ell}\big(\max_zg(z)-\min_zg(z)\big)=\frac{|\ell(1)-\ell(0)|}{\Delta}.
\]
Indeed \(|\mathbb E_{Q_1}g-\mathbb E_{Q_0}g|\le\operatorname{range}(g)\Delta\). Let \(E\) attain \(Q_1(E)-Q_0(E)=\Delta\) (the positive side of the signed difference). For truth indicator \(\ell(x)=x\), take \(g(z)=(1[z\in E]-Q_0(E))/\Delta\); rescale and translate for any binary score. The lower bound is attained. This quantifies the variance and calibration leverage of near-indistinguishable truth rows.

A reject may be useful **as a channel symbol**, never as a valid physical answer. For \(Q_0=(15,1,4)/20\), \(Q_1=(2,12,6)/20\) on \((0,1,\bot)\), the best separating event is \(E=\{1,\bot\}\). Its separation is \(13/20\), whereas using only event “valid 1” has separation \(11/20\). The best score for truth is \((-5,15,15)/13\). In general if reject probabilities depend on the target, deleting the rejects changes the population; calibration of a conditional-on-not-rejected read is not a certificate for all selected audits.

### 2.2 Conditional controls, bias, and time-uniform transfer

Use known randomized physical standards in each relevant \((v,x,\text{procedure})\) class to estimate \(\widehat Q_v\). Calibration must address the conditional relationship between the reference and the locked primary context. A controlled label alone, outside that context, does not establish this relationship. Pilot and production need matched acquisition and selection physics, or a justified transport margin; agreeing marginal class counts or repeating a stale calibration is not a justification. If the standards are themselves sometimes not the commanded value, a known contamination rate can widen the band provided the correctly commanded subpopulation has justified transport as well. Otherwise there is no independent anchor.

For the simple bound assume simultaneous calibration coverage
\[
\mathrm{TV}(Q_{v,t}(\cdot\mid x),\widehat Q_v(\cdot\mid x))\le\eta_v
\]
for all represented columns on deployment. Here \(\eta_v\) includes sampling uncertainty and any separately warranted shift. A finite pilot can use simultaneous binomial/Hoeffding bands on symbol or event probabilities, **conditional on the declared controlled labels and context**. Choosing separating events after calibration requires simultaneous coverage across the inspected choices, or a separate pilot. A pilot does not prove the future transport margin.

Choose \(g_v\) from the pilot only with \(\widehat Q_v^\top g_v=\ell_v\) and range \(\rho_v\). Its conditional mean \(\mu_t\) under the actual reference satisfies
\[
|\mu_t-\ell_v(X_t)|\le\rho_v\eta_v .
\]
For blind funded audit coin \(A_t\) use the centered estimate
\[
H_t=m_v+\frac{A_t}{\pi_t}\big(g_v(Z_t)-m_v\big),\qquad
m_v=\tfrac12(\max g_v+\min g_v).
\]
The reference transcript is drawn only if the audit is selected; its stipulated conditional law supplies the counterfactual. The enlarged pre-audit history includes \(X_t,v_t\) analytically. Then \(\mathbb E[H_t]=\mu_t\) conditionally, and
\[
\mathrm{Var}(H_t)\le\frac{\rho_v^2}{4\pi_t},\qquad
|H_t-\mu_t|\le\frac{\rho_v}{2}(1+1/\pi_t).
\]
These include **both** metrology and selection noise. The perfect-truth variance term from the prior audit cannot simply be reused; even \(\pi_t=1\) can leave reference randomness. To derive the variance bound, subtract \(m_v\), note that its conditional second moment is \(\pi_t^{-1}\mathbb E[(g_v(Z)-m_v)^2]\), and drop the square of the mean. This argument does not demand independent operating records; it demands the calibrated conditional reference channel and the specified blind randomization.

Let \(V_t\) sum these variance proxies over funded opportunities and use a funded jump bound in the [prior stitched confidence sequence](./PRICED_AUDIT.md), denoted \(B_\delta(V_t)\). Then with its simultaneous confidence and the pilot calibration allowance, for all prefixes at once,
\[
\boxed{\sum_{h\le t}\ell_{v_h}(X_h) \le
\sum_{\substack{h\le t\\\pi_h>0}} H_h
+\sum_{\substack{h\le t\\\pi_h>0}}\rho_{v_h}\eta_{v_h}
+\sum_{\substack{h\le t\\\pi_h=0}}\max_x\ell_{v_h}(x)
+B_\delta(V_t).}
\]
For the lower endpoint subtract bias and radius and use the minimum for unsupported rows. Clamp to the absolute loss range. A pending or unresolved audit can contribute a bounded proxy interval as in the earlier audit protocol. Calibration failure probability is budgeted *statistically* separately from the spent physical debit. Confidence applies to the realized prefix; it is not a new guarantee on every untested future history or evidence that the \(q\) premise holds.

One cannot usually erase the \(\rho\eta\) term by more production samples. If \(\Delta\) is small it is possible to spend heavily auditing an effectively uninformative reference. Under a fixed small reference budget per event, with per-audit cost \(c\) and nominal propensity proportional to \(1/c\), the variance proxy scales as \(c/\Delta^2\) for a binary unknown label, in addition to any calibration uncertainty. A cleaner single check can be more useful than expensive consensus on one event. This is a planning proxy, not a replacement for the physical ledger.

### 2.3 A sharp population alternative to point deconvolution

Sometimes no suitable calibrated point kernel is known. Form confidence bands for the mean reference histogram using blind inverse-probability indicator scores, within each *predeclared* funded stratum. The martingale targets are conditional reference-law expectations for actual funded cases, not just apparent successes. Let \(n_x\) be unknown latent counts and \(w_{zx}\) the sum of reference probabilities for truth \(x\). For a known convex row set \(\mathcal C_x=\{r:A_xr\le d_x,\ r\ge0,\ 1^\top r=1\}\), the feasible set obeys
\[
\sum_x n_x=n,\quad
A_xw_{\cdot x}\le d_x n_x,\quad w_{\cdot x}\ge0,\quad
\sum_z w_{zx}=n_x,\quad
L_z\le\sum_x w_{zx}\le U_z .
\]
These constraints follow by summing conditional rows; no assumption of a fixed population prevalence at each tick is needed. Maximize/minimize \(\sum_x\ell(x)n_x\) over this linear program. It is conservative for realized finite counts (relaxing their integrality) and **sharp for the supplied population histogram and uncertainty sets**: for any feasible normalized solution with \(n_x>0\), choose row \(w_{\cdot x}/n_x\) and mass \(n_x/n\), producing exactly that law and score. Add worst ranges on unsupported rows. If the LP is empty, some assay/model/coverage premise conflicts with the observations; do not clip an impossible point estimate into a false pass. A nonempty wide interval is inconclusive. Do not optimize an unbiased score on the same production outcomes and reuse a confidence bound derived for a fixed score; this simultaneous histogram approach or a fresh split avoids that error.

For a binary truth and one predeclared transcript event \(E\), let the row-event bands be \([a_0,b_0]\), \([a_1,b_1]\), and the production event-mean band \([L,U]\). The feasible truth-1 share \(\theta\) exactly satisfies
\[
(1-\theta)a_0+\theta a_1\le U,\qquad (1-\theta)b_0+\theta b_1\ge L,\quad 0\le\theta\le1.
\]
This is the binary LP used by the synthetic verification. It remains valid when the audit reference rejects, and reports unknown rather than unreliable point deconvolution when the intervals fail to distinguish the two rows. If only an external upper bound on *total* wrong reference values is transportable, without conditional row calibration, use the triangle bound instead: primary errors are at most primary/reference disagreements on valid references plus all reference rejects plus actual wrong valid references. That needs no independence but can be wide. The last term must not be “measured” just by agreement of readers sharing the same fault.

## 3. A strict common-mode counterexample

Let \(V\) be a fair binary reference view. Independently choose \(D\sim\mathrm{Bernoulli}(1/10)\), and lock primary output \(Y=V\oplus D\). The true target is \(X=V\oplus C\), where the common flip \(C\) differs by world:

- **World A:** \(C=D\), so \(X=Y\); primary error is **0**.
- **World B:** \(C=0\) on \(D=1\), and on \(D=0\) set \(C=1\) with independent probability \(1/9\). Primary error is then **\(1/5\)**.

Both worlds have the same joint \((Y,V)\) and the same exact marginal true-label channel \(V\mid X=\mathrm{BSC}(1/10)\): \(C\) is independent of fair \(V\), hence also independent of \(X=V\oplus C\), with the same marginal \(1/10\). A test which calibrates only the reference against truth without retaining the correlated primary context sees the same channel. Any production repeats, however many, may draw from **any identical kernel of \(V\)** independent of the truth once \(V\) is fixed. Even revealing \(V\) outright does not distinguish worlds from the primary log. Rejections, more independent perturbations around \(V\), and adaptive stopping of repeat checks based on past visible observations do not help. The hidden coupling of errors to \(Y\) is different.

With the exact marginal wrong-reference rate \(1/10\) and the exact primary/reference disagreement \(1/10\), the elementary triangle interval \([0,1/5]\) is attained by these two worlds. Substituting the measured marginal BSC as if it held **conditional on the locked \(Y\)** would infer \((1/10-1/10)/(1-2/10)=0\) in both, disastrously certifying world B. This is a conditional-calibration failure even with an unlimited budget, not a wide-confidence-interval problem. Distinguishing the worlds requires conditional standards, cross-failure references, or an additional assumption the original logs do not imply.

### When repetition is warranted

Under conditionally independent BSC\((p)\) references with known \(p<1/2\), odd \(k\) majority has error \(e_k=\Pr(\mathrm{Binomial}(k,p)>k/2)\); the paired conditional kernel has total variation \(1-2e_k\). The sign of the likelihood ratio is the majority, so using the full tuple cannot do better in this symmetric case. In a different calibrated model, all repetitions first share a BSC\((\rho)\) flip of the truth, and only then have independent BSC\((p)\) noise around that view. Majority error becomes \(\rho+(1-2\rho)e_k\) for \(0<\rho<1/2\), and total variation becomes \((1-2\rho)(1-2e_k)\), capped by \(1-2\rho\). Yet two repetitions **disagree with probability \(2p(1-p)\) regardless of \(\rho\)**. For \(p=\rho=1/10,\ k=15\), the independent comparison has error about \(0.000034\), while shared-flip error remains about \(0.100027\). A shrinking disagreement estimate cannot justify switching models. Either calibrate the full repeated procedure in deployment context, or explicitly justify conditional independence and any bound on the common flip. The payment reserve is the same for a rejected or agreeing repeat.

## 4. Prelocked synthetic evidence

The [predeclared gate](REFERENCE_PLAN.md) preceded simulation. [reference_exact.py](reference_exact.py) checks 2,184 full observable repeat transcripts including rejects, exact identity of the two marginal calibration laws, parity nonidentification under separate coordinates, and majority formulas across five odd repetition counts. [Exact output](reference_exact.json). The counterexample covers any number of repetitions analytically; the finite test does not stand in for that proof.

[reference_replay.py](reference_replay.py) pays for 524,288 synthetic known-standard reference outcomes in four setups and executes 262,144 post-calibration ticks. Each production score is estimated through the blind funded procedure using two locked-primary strata, honest reject counts, pilot uncertainty and the binary LP. All spending and supported interval checks passed at every tested prefix. The healthy terminal upper endpoint was **0.11591**, below the predeclared **0.15** limit; the bad case's lower endpoint was **0.19008**, above it. For a known \(1/20\) transport deviation the conservative interval \([0.00629,0.29357]\) is inconclusive. A clipping stress had 61,372 unfunded audit opportunities and still never exceeded its physical budget; its interval was not falsely narrowed. [Raw replay output](reference_replay.json). Execute the two standard-library Python scripts with \(\texttt{python3 -B}\).

Noise-corrected loss and latent-class diagnostics are established methods (e.g. [Natarajan et al., 2013](https://papers.neurips.cc/paper_files/paper/2013/hash/3871bd64012152bfb53fdf04b401193f-Abstract.html), [Hui and Walter, 1980](https://pubmed.ncbi.nlm.nih.gov/7370371/)). The scoped deliverable here is an auditable reference-transcript criterion, sharp conditioning cost, conservative charged handoff and an explicit indistinguishability test that defeats success-only repetition. It does not establish any optical or RF reference assumptions in a real system; those are the next facts a physical experiment would have to justify.
