# How much truth must the handoff audit buy?

The [robust handoff theorem](./ROBUST_HANDOFF.md) separates hard spending from a statistical correction for incorrect observations. Its correction includes the error of the answer that **would** have been used if a paid reference failed. Monitoring only reported successes cannot recover that correction. This note gives a prefix-safe way to buy a random sample of truth, time-uniform confidence bounds for the realized error terms, and a failure criterion that does not require estimating an entire sensor model. It does not assume an independent reference is free or available in a real installation.

## 1. Freeze the event, then randomize the audit

At each candidate event, before auditing, lock the actual operating context, query, attempted or refused action, returned value and validity flag, and counterfactual fallback answer. In an audit the independent reference reveals the true target without modifying the committed event. Retain the needed fallback/target link for the sampled events and pay for that retention if material; no need to preserve all raw records indefinitely. A false certificate from the primary channel isn't an independent truth reference. Multi-stage and noise conditions from the preceding theorem still apply.

Use one audit when possible to evaluate all eligible metrics on that event, for example:
\[
\begin{array}{ll}
Y_t^S=1[\text{paid repeat}]\,b_t(q-I_t^{\rm good}),&
      \text{weighted repair shortfall},\\
Y_t^2=1[\text{paid repeat with a wrong valid-looking reply}],&
      \text{wrong reference acceptance},\\
Y_t^1=1[\text{accepted first reply is wrong}],&
      \text{silent first-answer error}.
\end{array}
\]
Here \(b_t\in[0,1]\) is the hypothetical fallback loss under independent truth, and \(I_t^{\rm good}\) means genuinely correct **and** usable. An explicit first erasure is not an opportunity for silent first acceptance. An erased repeat is not a candidate for false valid reference acceptance, but may still have positive shortage if the fallback is wrong. Denominators are, respectively, **all paid retries**, apparently valid paid receipts, and accepted first replies. They are known without a truth check. If a denominator is zero, it gives no estimate of the corresponding conditional rate. A reference answering only what the correct bit is does not certify mode telemetry errors \(D,E^+,E^-\); their audit needs independent mode/match truth or must be declared unverified.

Let \(Y_t\) be any such score, its group-stratified version, or a predeclared bounded combination of the scores. From public fields just before the audit set an envelope \(Y_t\in[l_t,u_t]\), e.g. \([q-1,q]\) for a paid-repeat shortage and \([0,1]\) for an eligible wrong-acceptance indicator. An ineligible event has envelope \([0,0]\). Denote midpoint \(m_t=(l_t+u_t)/2\) and radius \(r_t=(u_t-l_t)/2\).

**Audit contract.** The realized audit probability \(\pi_t\) is recorded before the draw, after resource authorization and after the primary output/fallback is locked. The selection coin \(B_t\) has conditional mean \(\pi_t\), even conditional on the **latent** frozen score, current primary draw, and all earlier events and audits. In ordinary terms, it is a fresh blind coin flip with announced probability conditional on its inputs. It is not necessary to audit randomly across contexts: \(\pi_t\) may depend on the known receipt type, retained tag, prior audits or affordability. It must not depend on an unseen truth value or on its verification success. The next event may adapt to earlier audit results. Once selected, an audit's cost is incurred even if verification fails. Targets not verifiably returned by the reference are left as intervals, not removed from the sample. Keeping this order of decisions is what makes a selected-attempt audit estimate the selected-attempt outcome, not an unselected background channel.

## 2. Budget before sampling

Split the physical rate into a primary allowance and an audit allowance \(\alpha r_A\) per calendar tick, where \(r_A\) safely bounds the cost per audit and \(\alpha>0\) is an audit-credit rate. The initial calibration and all primary purchases come from the primary account; run its planner at the **reduced** rate. The audit account adds \(\alpha\) credits per tick and reserves one before each selected audit. A known lower-cost audit can be charged at its measured expense without weakening the conservative cap. Neither success, an error caught, nor the audit's expected price earns a purchase permission. Retaining extra data or lengthening a sensing cycle is a separate cost if it occurs.

For each eligible event choose a desired probability \(\pi_t^\star\); if the audit account has one credit, set \(\pi_t=\pi_t^\star\), otherwise set \(\pi_t=0\). Draw only under this authorized probability. Log this closure, retain the score's allowed range, and include the missed coverage below. Both accounts remain solvent at every prefix, pathwise. In particular, no statistical statement is used to certify energy or read counts.

**Why unconditional insistence on positive propensity is unsafe.** Suppose a legal prefix has \(n\) eligible audit opportunities but can fund at most \(k<n\) on its all-selected history, and every next outcome is still required to have positive audit probability conditional on its entire past. The history selecting every opportunity has positive probability, by multiplying the finite sequence of positive conditionals. Hard safety fails. This obstruction needs a possible stream sustaining those opportunities (e.g. a fixed unaffected stream); it is not a claim about a device forced to become ineligible after auditing. Either allow zero probability on some histories or change the sampling/conditioning scheme. Tiny nonzero probabilities are not a workaround.

**An escrow reserve makes closure rare, not illegal.** If \(N\) initial quiet ticks build \(\alpha N\) audit credits and \(\pi_t^\star\le\alpha/2\) per calendar tick, let \(X_t\) be the desired shadow selection even when the audit is unfunded (zero on ineligible ticks). The implementation need not record such a shadow coin. The nonnegative process
\[
2^{\sum_{h=N+1}^{t}(X_h-\alpha)}
\]
is a supermartingale: \(1+\pi_t^\star\le e^{\alpha/2}\le 2^\alpha\). Actual spending never exceeds the shadow count. A budget closure would require some shadow prefix surplus over accrual above \(\alpha N-1\) (and cumulative actual selections no larger than shadow). Thus the probability that the guard **ever** closes on an eligible event is at most \(\min(1,2^{1-\alpha N})\). Hard safety holds even on that event. One can design \(\alpha N\ge1+\log_2(1/\delta_{\rm funding})\) for this coverage target without declaring any physical failure probability. Desired rates above this sufficient threshold can still work; the hard guard and missing-score terms must remain.

**When audits can be delayed.** A different legitimate option is to pre-reserve \(k\) checks for a block of \(n\) calendar slots, uniformly select \(k\) slots, and conceal audit selection and feedback from any process affecting the rest of that block (and ensure verification doesn't physically change it). At completion each event has inclusion \(k/n>0\) conditional on the fixed block values, and the block estimate is \(n/k\) times the sum of sampled scores. This is **not** a positive conditional probability after revealing preceding audit selections. Pre-escrow forbids overspending. Conditional on the past and a fixed block, the range-width \(w\) sampling-without-replacement comparison of [Hoeffding, 1963](https://doi.org/10.1080/01621459.1963.10500830) bounds \(\log\mathbb E e^{\lambda(\text{true block sum}-\text{estimated sum})}\le\lambda^2 n^2 w^2/(8k)\). Concatenating block e-processes thus permits the same variance stitching below with \(V=\sum n^2w^2/(4k)\) and zero jump term. For a partial block use its deterministic remaining interval until close. Do not use this estimator if there is within-block audit feedback or measurement interference. For the usual immediate-receipt case we use the conditional coin, not this change in filtration.

## 3. Time-uniform certificate for observed prefixes

On funded rows use the centered inverse-probability estimate
\[
\widehat{Y}_t=m_t+\frac{B_t}{\pi_t}(Y_t-m_t)\quad(\pi_t>0).
\]
This is the Horvitz–Thompson estimator with a known-offset term. The score is read only on a paid verification. Separate zero-support rows and define
\[
\widehat Z_t=\sum_{h\le t:\,\pi_h>0}\widehat Y_h,\qquad
V_t=\sum_{h\le t:\,\pi_h>0}(1/\pi_h-1)r_h^2,\qquad
Z_t=\sum_{h\le t}Y_h .
\]
If funded probabilities are bounded below by a known \(\pi_{\min}>0\), take \(b\) bounding \(r_h\max(1,1/\pi_h-1)\) on funded rows (for \(\pi=1\) use zero). If there is no such floor, one can also stitch across dyadic bounds on the maximum jump, stopping each candidate process before an overlarge potential jump. Small propensities necessarily widen the bound.

Choose \(v_0>0\), let \(v_j=2^jv_0\), and at variance \(V>0\) pick the least \(j\ge0\) with \(V\le v_j\). For one-tail allowance \(\delta_{\rm side}\), use
\[
B_\delta(V)=\sqrt{2v_j x_j}+ b x_j/3,\qquad
x_j=\log[(j+1)(j+2)/\delta_{\rm side}],
\quad B_\delta(0)=0 .
\]
With probability at least \(1-2\delta_{\rm side}\), **for all times at once**,
\[
\boxed{\displaystyle
\widehat Z_t+\sum_{\pi_h=0,\ h\le t}l_h-B_\delta(V_t)
\ \le\ Z_t\ \le\
\widehat Z_t+\sum_{\pi_h=0,\ h\le t}u_h+B_\delta(V_t). }
\]
Intersect with the obvious totals \([\sum l_h,\sum u_h]\). The bound is for the realized prefix, possibly chosen by an observer using previous audit outcomes. It is not conditional-on-an-unlikely-prefix credibility and it is not a prediction of future field error. Divide by a known nonzero domain denominator for a rate. Allocate error probability across both tails, declared metrics, predeclared context strata and alternative bounds as appropriate. Selecting the quiet or favorable subgroup **after** testing without allocation does not give a simultaneous claim.

**Proof.** Before each audit, include the frozen \(Y_h\) in the analysis filtration, even though the experimenter has not observed it. It is legitimate to use two substeps (first lock the event, then draw). The audit error in estimating a funded row is \(D_h=(1-B_h/\pi_h)(Y_h-m_h)\). It has conditional mean zero, conditional variance at most \((1/\pi_h-1)r_h^2\), and \(|D_h|\le b\). Exponentiating its centered sum with compensator \(\lambda^2 V_t/(2(1-\lambda b/3))\), \(0\le\lambda<3/b\), gives a nonnegative supermartingale for either sign (Taylor bound \(k!\ge2\cdot3^{k-2}\) for \(k\ge2\)). On \(V_t\le v_j\), choose a fixed \(\lambda=\sqrt{2x_j/v_j}/(1+(b/3)\sqrt{2x_j/v_j})\) to bound a crossing at \(\sqrt{2v_jx_j}+b x_j/3\) by \(e^{-x_j}\) via Ville. Union over \(j\) sums to \(\delta_{\rm side}\). Rows with \(\pi=0\) are never put into the martingale; their deterministic interval is added back. If \(V=0\) so far, all funded increments are zero. This is standard confidence-sequence reasoning applied to an auditable accounting interface, not a new concentration theorem.

A paid audit whose truth is pending can instead contribute the interval obtained by inserting the truth envelope in its weighted term. Use its actual funded propensity and variance; uncertainty is not zero. This conservative substitution is valid on the same CS event because \(B_t/\pi_t\ge0\). A deterministic enclosure from independent verification can likewise replace exact truth. A wrong or uncalibrated verification source invalidates the truth premise; blindly propagating its output as fact does not repair it.

### 3.1 Rare undetected errors and actual rejection

**Certified upper limit when no defect has yet been detected.** With binary \(Y_h\), on each row with \(0\le\pi_h<1\) multiply a test wealth by \((1-\pi_h)^{-Y_h}\) if there is no audited defect, and kill it otherwise. Its conditional expected multiplier is exactly one; a row with \(\pi=1\) cannot hide a defect. With probability at least \(1-\delta_r\), on all zero-detection prefixes the invisible defect-weighted exposure obeys
\[
\sum_{h\le t:\,\pi_h<1}-Y_h\log(1-\pi_h)\ \le\log(1/\delta_r).
\]
Thus there are at most \(\log(1/\delta_r)/[-\log(1-\pi_{\min})]\) defects on the funded rows, plus every unsupported eligible row in the worst case. This can be much tighter than a symmetric confidence width for rare errors. For a finite parameter \(\lambda>0\), the multiplier
\(\exp(-\lambda B_hY_h)/(1-\pi_h+\pi_h e^{-\lambda})^{Y_h}\)
instead allows some detections: the log bound then includes \(\lambda\sum B_hY_h\) on the right and uses \(-\log(1-\pi_h+\pi_h e^{-\lambda})\) as exposure. It is a separate confidence allocation, not a correction after looking until the preferred bound passes. With delayed/failed verification, do not assert zero detections by counting unfinished selected tests as negative.

**Reject a conditional repair model, not just a mean.** The substantive premise \(H_q\) of the robust handoff is that every paid attempt, conditional on its actual target, fallback and past, is truly usable with probability at least \(q\). Under \(H_q\), \(S_t(q)\) is a supermartingale with each paid increment of range length \(b_t\le1\). The attempt is budgeted before the result. Hoeffding's conditional MGF bounds its log-compensator at \(\lambda^2 A_t/8\), where \(A_t\) counts **all paid reference attempts**, not receipts. Apply the same time-uniform boundary with variance \(A_t/4\) and no linear jump term at level \(\delta_0\). If the audit CS **lower** endpoint for \(S_t(q)\) exceeds this null boundary at any time, reject \(H_q\) with false-rejection probability at most \(\delta_{\rm audit}+\delta_0\). This works even when the fraction of truthful paid receipts appears to be \(q\). Failure to reject does not establish the premise across finer conditionals or on future streams.

**Three-way operational gate.** For each predeclared observed-prefix tolerance, pass only if its upper bound is at or below the tolerance; reject that error cap if the lower bound exceeds it; otherwise mark inconclusive. Passing a budget meter is entirely separate. Unmeasured mode/mismatch rates must still be filled in before certifying the broader [robust risk expression](./ROBUST_HANDOFF.md). The audit upper endpoints may be inserted for the corresponding realized path terms, but by themselves do not bound the previous theorem's expectations for a different future operating distribution. This distinction also prevents treating an accepted retrospective window as a verified conditional sensor law.

**Planning under a limited audit budget.** If anticipated stratum opportunities \(n_g\), score radii \(r_g\) and per-check costs \(c_g\) are available, a useful planning proxy minimizes \(\sum_g n_g r_g^2/\pi_g\) at \(\sum_g n_g c_g\pi_g\le B_{\rm plan}\). The Lagrange optimum is proportional to \(r_g/\sqrt{c_g}\), clipped to the chosen propensity bounds, with a multiplier chosen to meet the planning total. This variance allocation is optional; it does not authorize planned expected cost as an actual hard cap, and a needed stratum cannot silently be set to zero. Use the escrow guard, and preferably split some positive coverage across all diagnostic strata.

## 4. What selection destroys, even in the smallest example

Consider two paid attempts with fallback answer 0 on both. The first shows a purported certificate giving 0, and if audited its truth is 0. The second explicitly erases. In world A the second true target is 0; in world B it is 1. Auditing only apparent successes yields **identical observable logs** and identical prices, but \(S(q)\) is 0 versus \(q\) because the unverified erased attempt's fallback would have failed in B. Similarly a single unverified accepted-first reply of 0 can have zero or one silent error with the same transcript. Sampling every other subgroup more intensively cannot identify that outcome.

If a whole subgroup is unsupported, duplicating this construction lets its hidden losses vary throughout the corresponding interval. Any claimed \(1-\delta\) interval valid in both identical-looking worlds must include both values on probability at least \(1-2\delta\) of the common audited log. If positive-probability sampling can simply miss a decisive subgroup, the analogous obstruction holds on its common no-audit event. These are observational indistinguishability statements, not an assumption of independent Bernoulli errors. They explain why excluding a subgroup is allowed as transparent uncertainty, but not as evidence that its loss is small.

## 5. Executed tests and limits

[Fixed protocol](AUDIT_PLAN.md), [independent exact enumeration](audit_exact.py) and [exact outputs](audit_exact.json). The exact check enumerates 1,024 adaptive audit histories, 2,046 conditional first/second-moment identities, and the 10 two-of-five subsets on 243 score vectors. It verifies that the centered audit error has expectation zero, the no-detection wealth expectation is one, and the negative worlds have identical visible logs with different hidden shortage. These finite calculations are not the proof of time-uniform coverage.

[Replay](audit_replay.py) and [outputs](audit_replay.json) execute 819,200 post-setup ticks across seven fixed synthetic cases. Every data and audit budget prefix passed. The healthy root first passed its three tolerance gates at tick 97,106. The deliberately selected-success case had **exactly one-half** truly usable receipts yet rejected the conditional \(q=1/2\) premise at tick 6,885, and exceeded its shortage tolerance at 11,265. The false-acceptance and silent-error gates separately rejected their controls at 20,385 and 6,926. Half-support and budget-clipping cases did not claim a pass; in the latter, 26,978 eligible events had zero funded propensity, all retained as uncertainty. These are replay-specific stopping ticks and illustrative thresholds, not estimates of universal sample requirements.

Methods used here are established: [Horvitz and Thompson's inclusion weighting](https://doi.org/10.1080/01621459.1952.10483446), [Freedman's martingale bound](https://doi.org/10.1214/aop/1176996452), and [time-uniform confidence sequences](https://doi.org/10.1214/20-AOS1991). The contribution in this setting is the charged and blinded sampling contract, its explicit missing-support consequence at the stage boundary, and a falsifiable calibration/repair gate. No literature priority or physical validation is claimed.
