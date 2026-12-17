# Memory versus the next window: a fallible judge can reverse the resource decision

When only one resource arm can run per parent, randomized assignment can estimate which policy agrees more often with a reference. That is not yet a hardware decision: a better-than-random reference can weight strata quite differently from deployment. We give a sharp identified interval for the actual gain, a full-support sign reversal with identical complete observed logs, and the minimum calibration coverage rule for decisions with a declared margin. A second synchronized, genuinely independent but itself noisy reference can fix the scale without running the other business arm. No existing RF data or host was run.

## 1. Equal-budget contract and auditable assumptions

Fix an old representation and two **frozen** patterns: M spends one extra retained one-bit slot, encoded **before** the late question; R instead spends the available slot on a later selected window reduced to one bit under its locked policy. Both deliver one additional bit through the governing read slot to the decoder, at most one new business acquisition per trial, with the same base input and late questions. The old signal is not secretly read under R and the unselected new window is not seen under M. They need not spend the same joules: actually consuming zero rather than one new business acquisition is part of the alternative's mechanism. If a laboratory enforces the same physical acquisition schedule, any spare slot on M must carry only a matched uninformative sham, not an extra observation fed to the decoder. Gate hardware energy still needs its own measurement.

Let \(h\) be an observed acquisition group or question stratum, \(Y\in\{-1,1\}\) the typed hidden truth, and \(D_M,D_R\in\{-1,1\}\) the potential answers. Direct accuracy advantage is the difference in correctness rates; it is not about improving calibration, mutual information or arbitrary retrained policies. Randomize the executed business arm \(A\in\{M,R\}\) at positive probabilities, independently of \(Y,D_M,D_R\) and audit/reference noise conditional on the declared stratum. If a stratum includes a late task, randomize commitment before that task is known to the retention encoder; use a schedule that is independent of the realized late task, not hindsight recoding. Log one business output \(D_A\), and external synchronized reference \(J_1\) for the same parent and truth.

The **symmetric flip** reference model is
\[
 \Pr(J_i=Y\mid h,Y,D_M,D_R,A)= \tfrac12(1+\rho_{ih}),\qquad 0<\rho_{ih}\le1.
\]
The rate within each group is the same for \(Y=+1\) and \(Y=-1\), and independent of business-output errors and chosen arm conditional on \(h,Y\). The two references, when both used, have independent flips conditional on \(h,Y,D_M,D_R,A\). Their rates need not be equal or shared across groups. In a prospective experiment these are design assumptions to justify by independent calibration and acquisition paths, arm blinding, same-epoch truth binding, and balanced known-truth controls for both signs when available. The one-reference unlabeled trial cannot verify them by itself. An external, synchronized instrument reference is a **separate audit cost**, not a free second business window; its output is never fed to the deployed policy. Scope is population identification from exact laws, or an exact finite *population table*. A realized finite sample has uncertainty, not known moments.

## 2. Exact interval from one-reference logs

Work within a stratum and omit h. For each business arm observe \(m_a=\mathbb E D_a\), the common \(n=\mathbb E J_1\) and \(s_a=\mathbb E[D_aJ_1]\) via randomization. For a candidate reference scale \(\rho=\rho_1>0\), the full latent two-bit table must be
\[
 \Pr(D_a=b,Y=y) = \frac14\{1+b m_a + y(n+b s_a)/\rho\},\qquad b,y\in\{\pm1\}.
\]
Indeed \(\mathbb E Y=n/\rho\) and \(\mathbb E D_a Y=s_a/\rho\). Thus the necessary and sufficient range of \(\rho\) is its prior allowed interval intersected with
\[
 0<\rho\le1,\qquad
 \rho\ \ge\ \max_{a,b:\ 1+b m_a>0}\frac{|n+b s_a|}{1+b m_a}.
\]
A zero denominator requires a zero numerator. Necessity is row nonnegativity. For sufficiency both constructed arm tables agree on the same distribution of \(Y\); couple the potential answers given \(Y\) and generate a symmetric independent referee. This recovers the *entire* observed arm/reference joint table, not just accuracy marginals. Different observed \(J_1\) marginals between truly randomized arms in the population contradict the model. Bounds from finite samples need an uncertainty region rather than imposing unadjusted empirical equalities.

Set \(d_h=(s_{Rh}-s_{Mh})/2\). The exact true per-group gain is \(d_h/\rho_{1h}\). Its sign is identified even if its magnitude is not. An adaptive policy allowed to choose its arm conditional on that available group can make the within-group decision; that does not identify which single receiver architecture to buy or commit to globally. For a declared deployment mix \(\pi_h\) and no constraints linking admissible scales across groups, the possible global advantage is an interval \(\sum_h[\ell_h,u_h]\), with endpoints obtained by choosing the two extreme scales for \(\pi_h d_h/\rho_{1h}\) (reverse them when its sign is negative). All intermediate values are achievable by independently varying feasible scales. If there is an independently known cross-group constraint, use the corresponding joint feasible set instead of summing marginal intervals. This is conditional transfer to the stated mix with unchanged arm and reference laws; not a shift guarantee.

**Exact reversal.** Take equal deployment weights on two groups and balanced truth. In group 0 set \((s_M,s_R)=(0,1/4)\); group 1 swaps these. All three singles are fair and the complete observed \((h,A,D_A,J_1)\) law is identical in the following worlds. Judge scales \((1/2,3/4)\) give true fresh-minus-memory accuracy gain \(+1/24\); swapped scales give \(-1/24\). Fully supported physical sign-channel fixtures realize both: the informative arm has truth correlation \(1/2\) or \(1/3\), and the other arm has correlation zero. These use symmetric independent flips conditional on truth; even neither judge is perfect or below chance. The complete one-reference log supports both hardware decisions despite positive arm-assignment overlap.

## 3. The minimal kind of new control

On a positive-probability random set within an unresolved group, independently of outcomes, add a genuinely new external \(J_2\) with the stated conditional independence. It suffices to apply this extra control in **one** predeclared arm \(a\) for which \(\mathbb E[D_aJ_1]\ne0\). Use the same realized \(Y\), not the nominally same signal after unknown evolution. With \(\mu_a=\mathbb E[D_aY]\), put
\[
 u_{ai}=\mathbb E[D_aJ_i]=\mu_a\rho_i,\qquad
 v=\mathbb E[J_1J_2]=\rho_1\rho_2 .
\]
At population level the random audit set supplies the selected moments; \(J_1\) on both main arms supplies the nominal contrast. Then
\[
 \rho_1=\sqrt{v\,u_{a1}/u_{a2}},\qquad
 \rho_2=\sqrt{v\,u_{a2}/u_{a1}}.
\]
Positivity identifies the root even if the informative business arm is anticorrelated with truth. If the two arms both have \(u_{a1}=0\), the gain is already zero. If the two \(u_{a1}\) are equal, the gain is zero regardless of scale and no control is needed to decide. An informative arm can be chosen using separate pilot data, or use predeclared positive second-audit probabilities for both arms until such a selection is locked. The moment identities do not require symmetric errors in the business arm, only in the referees and the stated conditioning.

The efficient single extra reference placement measures it alongside the selected arm and first judge. It is not necessary to save an entire triplet outcome table if the three requisite pairwise moments can be obtained from other lawful, randomly co-indexed subsets of the same stable population. But **only** adding \(D_A,J_2\) marginals leaves an unknown common scale, and **only** adding \(J_1,J_2\) agreement leaves an unknown symmetry ratio when the two scales may differ. The reversal fixture extends to either incomplete observation with exact equality. For example choosing \(\rho_{2h}=\rho_{1h}/2\) matches both sets of arm-reference pair margins; choosing \(\rho_{2h}=(3/8)/\rho_{1h}\) instead matches the two-referee margins. The fixture can be resolved from the one selected arm without ever observing \(D_M,D_R\) on the same parent.

**Two failure safeguards.** A noisy copy \(J_2=J_1 N\), with independent sign \(N\) of mean \(1/2\), can have positive skill and even different bits on many trials while leaving the full observed triplets identical in the two original worlds. It falsely gives the formula \(\rho_1=1\). Retesting a shared reference lineage is not independent by appearing as a new field or by returning a different number. And conditional independence plus “above chance” is insufficient without **symmetric** flips: take \(\Pr(Y=+)=1/3\), R constantly \(+\), M constantly \(-\), and a judge whose sensitivity is \(9/10\) and specificity \(3/5\). Both class accuracies exceed chance; independent draws of this judge given Y still favor R (agreement \(17/30\)), even though R's true accuracy is \(1/3\) and M's is \(2/3\). The simple moment formulas are not asserted for asymmetric observers; no alternative latent-class modelling is assumed here.

## 4. Which strata actually require that control?

Suppose one needs just the resource winner, with a promised absolute deployment gain at least \(\gamma>0\), and the original compatible worlds include gains both \(\le-\gamma\) and \(\ge\gamma\). Lock a **fixed subset** S of groups for sufficient extra calibration to reveal each of its exact gain contributions. Let \(U\) be the others, with widths \(u_h-\ell_h\) from Section 2. Then a decision correct in every compatible margin world is possible **iff**
\[
             \sum_{h\in U}(u_h-\ell_h) < 2\gamma.
\]
These are contributions already weighted by deployment prevalence. Sufficiency holds because the remaining interval is too short to contain both promised signs. For necessity denote audited and unaudited aggregate ranges by \([L_S,U_S]\) and \([L_U,U_U]\). If the unaudited width is at least \(2\gamma\), the interval \([\gamma-U_U,-\gamma-L_U]\) is nonempty and intersects \([L_S,U_S]\), since the original range contains both endpoints \(\pm\gamma\). Take an attainable audited value \(q\) in this intersection and keep that **same audited vector**. Compatible unaudited worlds then attain gains straddling both margins, yet have identical visible single-reference logs and the same exact extra controls in the audited groups. Equality at width \(2\gamma\) does not suffice for a promise \(|\Delta|\ge\gamma\). For equal group calibration costs, remove the biggest widths first to minimize the fixed number of calibrated groups; with unequal costs use a minimum-cost subset whose remaining width is strictly below threshold. Adaptive requests may stop earlier for a particular observed margin; this is a worst-case fixed-design criterion, not a sequential sample guarantee.

In finite trials, randomize the audit independently of the arm outcomes conditional on selected arm/group, account for repeated parent/session clustering, and propagate simultaneous uncertainty in \(s,u,v\) and calibration constraints. A valid confidence region for the moments can be projected through these formulas; only decide when all remaining margin-compatible laws give the same sign. Ratios are ill-conditioned if the informative \(u_{ai}\) or the reference scale is small, so positive inclusion probabilities alone do not give usable sample size. No finite dataset can guarantee the exact sign arbitrarily close to zero without structural assumptions. Independent clean labels, when available, are a direct alternate control; nothing here treats instrument dependence as calibrated merely because a model agrees.

## 5. Prior work and reproducibility

[One spare true read](https://github.com/20171806011/EM-FloatFormer/commit/ac4ad0781a74969e9e66f233bfe5ecd2c41ae0fb) addresses coding optimality with exact truth, not a resource trial's fallible external score. [M7 single-window randomization](https://github.com/20171806011/EM-FloatFormer/commit/ab7da780e10fab97f15d0c0a8b38781ff4e8a41b) compares frozen routing under a one-read budget with a scored truth, not a reference whose uncalibrated reliability reweights the groups. [Crossed truth](https://github.com/20171806011/EM-FloatFormer/commit/c91257a852b3825899b2d8fd0f13a9697401ce66) audits unknown truth counts using calibration margins and a crossed truth cell; the present repair uses a second potentially wrong reference and a much stronger conditional-independence/symmetry design. [Task-wise resource certificate](https://github.com/20171806011/EM-FloatFormer/commit/59aed813784beb13b9216dd387342944006fa0da) studies sufficient task effect summaries and joint retuning regions; here even the effects of the frozen arms may be unidentified by the logs.

```sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true ResourceReferee.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 verifies 11 core statements including the cross-multiplied scale identity, latent row feasibility algebra, the exact augmented-width ambiguity criterion over integer endpoints, observed-table equivalence and winner reversal for the finite worlds. The conditional probability proof, real interval argument and proposed experimental design are written proofs; the exact Fraction replay exercises 5,120 candidate-scale checks and 14,364 width comparisons, plus all finite counterexamples. No host, real data capture or new observations were performed.
