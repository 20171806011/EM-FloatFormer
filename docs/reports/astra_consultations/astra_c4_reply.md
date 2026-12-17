**Keep the RMSNorm lemma, the unequal-norm window theorem, and the regularized desynchronization band. Correct the knife-edge theorem by adding four intercept inequalities. Drop the claim that seed 1 identifies an L30 direct-logit mechanism or an AdamW-induced field flip.**

I checked the saved predictions, challenge rows, bridge code, loss code, scorer, and all four checkpoints. I also kernel-checked **30 declarations** under `Stage12Math.C4` using Lean 4.36.0, mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and `-DwarningAsError=true`. Each successful `#print axioms` reported exactly `propext`, `Classical.choice`, and `Quot.sound`. These were read-only, standard-input checks. The checkout contains the CI auditor but lacks its expected `research/stage12_math/formal/C4_WriteCollisionWindow.lean`, so there is no integrated C4 module or whole-project CI result from this audit. [Repository axiom auditor](../../../scripts/ci/stage12_math_lean_audit.py#L14)

## 1. What the A100 intervention establishes

The following are counts out of the **same 256 B+ challenge rows per primitive**, paired by example ID. `ANS` here denotes the raw emitted field, including cases where the other field makes the string illegal. [Erased outputs](../../../research/stage12_pilot/results_seed1/worker_out_B+_cs_erased.jsonl) · [Flags restored](../../../research/stage12_pilot/results_seed1/worker_out_B+_cs_keep_flags.jsonl) · [Normal outputs](../../../research/stage12_pilot/results_seed1/worker_out_B+_cs_normal.jsonl)

| B+ emitted outcome | Erased | Erased, flags restored | Normal |
|---|---:|---:|---:|
| P1 `S1:NO ANS:NO` | 5 | 92 | 33 |
| P1 `ANS:NO` | 116 | **231 (90.23%)** | 215 |
| P2 `S1:A ANS:A` | 120 | 4 | 5 |
| P2 `S1:A ANS:B` | 107 | 120 | 123 |
| P2 `ANS:B` | 134 | **235 (91.80%)** | 236 |

**The flag intervention has an identified, large total effect at erased energy.** For P1 `NO/NO`, 87 rows acquired the output and zero lost it. For P2 `ANS:B`, 113 acquired it and 12 lost it. On **83 P2 rows**, the answer switched from A to B with identical generated token prefixes through the step preceding the answer value. Thus even a change in the emitted `S1` cannot explain all of the P2 effect. Both erased modes use the same standardized zero-energy state \(z(0)\), which can be nonzero. Their code-level difference is the flag input to the three \(R_F\) writes. [Mode selection and standardization](../../../research/stage12_pilot/bridge_v12.py#L1103) · [Write masks](../../../research/stage12_pilot/bridge_v12.py#L1360)

The stronger attribution fails three checks.

- **Layer and pathway.** The intervention changes L14, L22, and L30 together, at the RF slots and subsequent positions. It identifies their combined effect through the frozen network. It cannot assign the effect to L30, its identity branch, or the decode-position writes alone.
- **Amplification.** Restoring normal energy reduces P1 `NO/NO` from **92 to 33**. P2 `ANS:B` changes from **235 to 236**. Neither contrast supports a general claim that \(R_E\) amplified both outcomes. Every checkpoint in this comparison used the original loss weighting, so there is no measured effect of changing the 71× ratio.
- **Meaning of the P2 failure.** `A/B` was already present on **107** erased rows. The clearest flag effect is on the **answer-B preference**, not the creation of all `A/B` mismatches. P2 truth is exactly 128 A and 128 B. Of the 123 normal B+ `A/B` outputs, **60** have `A/A` truth and **63** have `B/B` truth. On those latter 63, `ANS` is correct and `S1` is wrong. An emitted `A/B` alone cannot establish “S1 flipped to correct while ANS stayed wrong.” [Locked rows and targets](../../../research/stage12_pilot/results_seed1/locked_challenge_set/challenge_set.jsonl) · [Normal B+ predictions](../../../research/stage12_pilot/results_seed1/predictions/B+_challenge_set.jsonl)

Two corrections matter for Stage 13 evaluation. Across normal A/O/B0/B+, the P2 `ANS:B` counts are **244/208/209/236**, a range of **81.25%–95.31%**. The corresponding `A/A` counts are **6/17/6/5**. Also, the Stage 12 parser **accepts P2 `A/B` as legal** because it checks each field’s vocabulary separately. P1 `S1:NO` is an out-of-field token, while `NO` is legal in P1’s own `ANS` field. The correct mathematical vocabulary is indexed by **primitive, field, and token prefix**. [Stage 12 parser](../../../research/stage12_pilot/eval_v12.py#L69)

The Arm O P3 result also changes with the scoring rule. [Arm O predictions](../../../research/stage12_pilot/results_seed1/predictions/O_challenge_set.jsonl) · [Official `ans_ok` definition](../../../research/stage12_pilot/eval_v12.py#L119)

| Arm O P3 score | Same-window answer | Opposite-window answer | Opposite minus same |
|---|---:|---:|---:|
| Raw `ANS` matches truth | 82/124 = 66.13% | 70/132 = 53.03% | −13.10 pp |
| Official `ans_ok`, requiring a legal string | 56/124 = 45.16% | 54/132 = 40.91% | **−4.25 pp** |

The quoted 13.1-point difference is real for the first metric. “Collinearity caused a collapse to chance” is unsupported. These are repeated challenge groups, and the strata differ substantially in composition. For example, `OLD` is the target window on **96/124** same-answer rows and **32/132** opposite-answer rows.

## 2. Clause 1 — exact affine grammar preservation

Fix a prompt and a decoding prefix. Write the numerator score as
\[
L_t(z)=a_t+d_tz.
\]
For a task-independent write, \(d_t\) is shared across prompts. The intercept \(a_t\) can depend on the prompt and prefix. Define **strict grammar preservation** by
\[
\max_{i\in V_{\rm legal}}L_i(z)>L_j(z)
\quad\text{for every foreign }j.
\]
This allows ties between legal tokens and excludes any foreign maximizer. Weak inequalities instead characterize existence of a legal maximizer in a finite vocabulary. A deterministic tie-breaker is a separate specification.

### RMSNorm preserves the ordering exactly under the stated assumptions

**`rmsAffine`, `rmsOrder`.** Let \(D>0\), \(\epsilon>0\), \(\Gamma\) be the fixed diagonal gain, and \(W\) a bias-free linear head. If the **final pre-RMSNorm hidden vector** is \(h+zr\), then
\[
s(z)=\left(\epsilon+\frac{\|h+zr\|^2}{D}\right)^{-1/2}>0,\qquad
W\,\mathrm{RMSNorm}(h+zr)=s(z)\bigl(W\Gamma h+zW\Gamma r\bigr).
\]
Consequently every strict comparison, equality, and argmax set agrees exactly with that of the affine numerator. The proof is linearity followed by multiplication by a positive real. The gain need not be scalar or positive. With \(\epsilon=0\), exclude \(h+zr=0\). A token-dependent bias added **after** normalization can invalidate the result. [RMSNorm paper](https://arxiv.org/abs/1910.07467) · [Pinned Qwen configuration](https://huggingface.co/Qwen/Qwen3.5-4B/blob/851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a/config.json)

There is an important distinction between **order** and **margin magnitude**. For head rows \(W_i,W_j\),
\[
|\ell_i(z)-\ell_j(z)|\le \sqrt D\,\|\Gamma^\top(W_i-W_j)^\top\|_2.
\]
A fixed normalized head can preserve the winning token while its actual logit margin saturates. Softmax probabilities and CE also depend on \(s(z)\). The ordering theorem is exact over \(\mathbb R\). It does not give a bitwise guarantee for BF16 near ties.

**Architectural scope.** The Stage 12 hooks are post-block. The L30 write goes through full-attention block 31 and its MLP before final RMSNorm. The identity branch carries a write at the **same sequence position**. On a decode position this gives \(R_{30,F}\) an identity contribution to the pre-normalization numerator, alongside the change in block 31’s nonlinear output. An L30 \(R_E\) write at a distinct RF position has **no cross-position identity branch** to the decode position. Its influence must be transported, for example by attention whose weights can themselves change. The last RF carrier is the same-position exception for the very first next-token prediction. The affine theorem applies to an isolated numerator contribution or an actual final additive write. Stage 12’s total logits need not be affine in either flag or energy. [Post-block hook](../../../research/stage12_pilot/bridge_v12.py#L1320) · [Remaining blocks and final norm](../../../research/stage12_pilot/bridge_v12.py#L1479)

### The exact takeover thresholds

**`takeoverPos`, `takeoverNeg`.** Let the two legal lines have intercepts \(a_i\) and slopes \(d_-<d_+\). Let a foreign token have intercept \(b\) and slope \(e\).

| Hypothesis | Foreign token strictly beats **both** legal tokens iff |
|---|---|
| \(e>d_+\) | \(\displaystyle z>\max_{i\in\{-,+\}}\frac{a_i-b}{e-d_i}\) |
| \(e<d_-\) | \(\displaystyle z<-\max_{i\in\{-,+\}}\frac{a_i-b}{d_i-e}\) |

Both thresholds are tight. Equality ties at least one legal line. The displayed critical values can be negative. The proof solves the two strict linear inequalities and intersects the solutions. To certify that a **particular** foreign token wins the whole vocabulary, compare it against every competitor. Beating all legal tokens already certifies grammar failure.

For an arbitrary foreign slope, the complete finite-\(z\) answer is the intersection of \(z>(a_i-b)/(e-d_i)\) for \(e>d_i\), \(z<(a_i-b)/(e-d_i)\) for \(e<d_i\), and \(b>a_i\) for equal slopes. This handles bounded takeover intervals and empty intervals. Single-primitive training supplies none of these inequalities by itself. The proposed bound \(|d_{\rm foreign}|<\max(d_{3+},-d_{3-})\) can certify the tail corresponding to the larger extreme. It does not generally certify both tails. Actual flags are two-dimensional and have bounded, discrete support. Along a specified flag ray the scalar theorem applies to an affine model. On the observed support the exact comparisons are half-space inequalities evaluated at the actual flag pairs.

### The corrected two-sided knife edge

**`vertexIff`, `vertexAtIff`.** Let
\[
k=\frac{a_- -a_+}{d_+-d_-},\qquad H=a_-+d_-k=a_++d_+k.
\]
For one foreign line,
\[
\boxed{\quad
\forall z,\ b+ez<\max(a_-+d_-z,a_++d_+z)
\iff d_-\le e\le d_+\ \land\ b+ek<H .
\quad}
\]
Necessity follows from the two tails and evaluation at \(k\). For sufficiency, the negative-slope-order legal line wins to the left of \(k\), and the positive-slope-order line wins to the right. Starting from its strict deficit at \(k\), the foreign line cannot catch the corresponding legal line on either side. Apply this once per foreign token for a larger vocabulary.

**`matchedInterceptIff`, `simultaneousGrammarIff`.** Assume exactly four tokens, two per primitive, strict slope ordering within each pair, and fixed prompt-specific baselines \(a_{p,t}\). Strict grammar preservation on **both** prompts for **all** \(z\in\mathbb R\) holds iff
\[
\begin{aligned}
d_{1+}&=d_{2+}, & d_{1-}&=d_{2-},\\
a_{1,1+}&>a_{1,2+}, & a_{1,1-}&>a_{1,2-},\\
a_{2,2+}&>a_{2,1+}, & a_{2,2-}&>a_{2,1-}.
\end{aligned}
\]
Each prompt’s legal slope interval must contain the other’s, hence the endpoints agree. Once they agree, the two tails force the paired intercept advantages. Those advantages suffice everywhere by comparing equal-slope lines. The same criterion therefore characterizes strict preservation on both sufficiently distant tails in this four-token model.

The two endpoint equalities are codimension two **in the free four-dimensional slope space**. They are equivalent to equal means and equal within-pair slope gaps. They characterize which slopes *admit* suitable baselines. For fixed baselines, the four strict inequalities are indispensable. A frozen head can also restrict the attainable slopes, changing the codimension in parameter space.

A counterexample even starts grammatically correct at \(z=0\). Take legal scores \(2+z,-2-z\) and foreign scores \(z,1-z\). Both pairs have slopes \(+1,-1\). The legal maximum wins at zero. For sufficiently negative \(z\), the foreign line \(1-z\) beats both legal lines.

**`routedMargin`.** A constructive prompt-specific witness takes own scores \(K_pz,-K_pz\), \(K_p>0\), and every foreign score \(-C\), \(C>0\). The legal maximum is \(K_p|z|\), its gap over foreign tokens is \(C+K_p|z|\), and the absolute binary decision gap is \(2K_p|z|\). Grammar is strict for every \(z\). Any desired decision margin is achievable uniformly on \(|z|\ge s>0\) in this logit model. The decision ties at zero. Choosing \(K_1\ne K_2\) gives a genuine separation from the shared-slope four-token model, whose all-\(z\) grammar condition requires equal within-pair slope gaps. Realizing this construction through a frozen \(W\), or learning it through attention, requires an additional realizability argument.

## 3. Clause 2 — exact geometry, with unequal norms

Use a real inner-product space, \(a=\|r_1\|>0\), \(b=\|r_2\|>0\), and \(\langle r_1,r_2\rangle=\rho ab\). Cauchy–Schwarz gives \(|\rho|\le1\). In Lean, an abstract `InnerProductSpace ℝ E` suffices. For concrete Euclidean vectors use `EuclideanSpace ℝ (Fin d)` or define the dot product explicitly. The default pointwise function-space norm on `Fin d → ℝ` is a poor choice for this theorem.

| Theorem | Exact statement and proof |
|---|---|
| `windowSchur` | \(\|ur_1+vr_2\|^2=a^2(1-\rho^2)u^2+(\rho au+bv)^2\). Expand the norm square, substitute the inner product, and use `ring`. |
| `windowSelective` | If \(\langle w,r_2\rangle=0\), then \(\lvert\langle w,r_1\rangle\rvert^2\le\|w\|^2a^2(1-\rho^2)\). Put \(p=r_1-\langle r_1,r_2\rangle r_2/b^2\). Then \(\langle w,r_1\rangle=\langle w,p\rangle\) and \(\|p\|^2=a^2(1-\rho^2)\). Apply Cauchy–Schwarz. For \(\rho^2<1\), \(w=p\) attains equality and \(p/\|p\|\) attains the unit-readout optimum. |
| `windowCommonDifferential` | If \(a=b=\beta\), the energy is \(\beta^2[(1+\rho)(u+v)^2+(1-\rho)(u-v)^2]/2\). Substitute \(a=b\) in `windowSchur` and expand. |
| `windowKernelIff`, `windowNonidentifiableIff` | \(ur_1+vr_2=0\) iff \((1-\rho^2)u^2=0\) and \(\rho au+bv=0\). The map has a nonzero kernel iff \(\rho^2=1\), with witness \((u,v)=(b,-\rho a)\). Both terms of the Schur identity are nonnegative. |
| `gramTraceGap`, `gramConditionOptimal` | For \(G=\begin{pmatrix}a^2&\rho ab\\\rho ab&b^2\end{pmatrix}\), \(\det G=a^2b^2(1-\rho^2)\). If \(\rho^2<1\), then \((\operatorname{tr}G)^2/\det G\ge4\), with equality iff \(a=b\) and \(\rho=0\). The polynomial certificate is \((a^2+b^2)^2-4\det G=(a^2-b^2)^2+(2ab\rho)^2\). |

For positive-definite \(G\), equal eigenvalues are equivalent to the vanishing of that polynomial certificate. Thus \(\kappa_2(G)=1\) iff the columns are orthogonal **and** balanced. At fixed unequal norms, orthogonality still minimizes the condition number, with optimum \(\max(a^2,b^2)/\min(a^2,b^2)>1\). The condition number of the write matrix is the square root of the Gram condition number. State the determinant-division theorem only in the nonsingular case.

The identifiability result is exact for observations of \(h+ur_1+vr_2\) with fixed \(h\). At \(|\rho|=1\), every downstream function of that observation agrees on states differing by \(t(b,-\rho a)\). For a restricted data domain, both states must belong to the domain. For multiple observed writes, an invisible direction must survive **all** the observed channels. Collinearity at a single layer does not establish whole-network unidentifiability.

**The empirical energy penalty has three distinct values.** At Arm A L14 the saved columns give \(a=3.03118\), \(b=2.45449\), \(\rho=0.850824\). Arm A checkpoint (`research/stage12_pilot/results_seed1/bridge_A.pt`)

| Quantity | Arm A L14 |
|---|---:|
| Differential/common energy for equal nonzero input amplitudes, using actual columns, \((a^2+b^2-2ab\rho)/(a^2+b^2+2ab\rho)\) | **0.09157**, about 1/10.92 |
| Same comparison after normalizing the columns to equal length, \((1-\rho)/(1+\rho)\) | **0.08060**, about 1/12.4 |
| Fraction of first-column squared readout strength retained under exact distractor rejection, \(1-\rho^2\) | **0.27610** |

The actual Gram condition number is **13.0659**. The differential/common ratio requires a nonzero common-mode denominator. Calling any of these quantities an “SNR loss” requires a specified noise model and readout. Across the twelve actual pairs the cosine range is **0.3610–0.8508**. All twelve writes have full column rank. I also verified the reported \(R_F\) norms/cosines and that its tensors are identical across the four checkpoints.

**Positive input correlation does not imply learned column alignment.** For a single write \(h=Rz\) with upstream gradient \(g=\nabla_h L\), the sample column gradients are \(z_1g,z_2g\). Their sample inner product is \(z_1z_2\|g\|^2\). The inner product of the *mean* gradients is instead \(\langle\mathbb E[z_1g],\mathbb E[z_2g]\rangle\). Neither follows from a Pearson correlation alone. For a counterexample, take centered correlated \(z\) with positive-definite covariance and train \(R\) by squared error against target \(z_1e_1+z_2e_2\). The unique population optimum has **orthogonal columns**. The archived correlations \(0.6627,0.5350,0.5403\) pool the eight raw energy bins over challenge rows. They are not training-gradient measurements, and in O/B0/B+ the write receives query-weighted, standardized energies. Keep correlated gradients as a hypothesis to measure. [Energy decoding](../../../research/stage12_pilot/bridge_v12.py#L140) · [Arm-specific write inputs](../../../research/stage12_pilot/bridge_v12.py#L1150)

## 4. Clause 3 — what survives AdamW and what the logistic theorem proves

### Exact coefficients and coordinate signs

**`decision_weight_ratio`.** For distinct decision-token indices, \(T\ge2\), and \(\lambda>0\), collecting coefficients in the per-example loss gives
\[
w_S=1+\lambda/T,\qquad w_A=\lambda/T,\qquad
w_S/w_A=1+T/\lambda.
\]
At \(\lambda=0.1\), the ratios are 71 for \(T=7\) and 81 for \(T=8\). The canonical P2 and P1 target strings appear in the saved continuations with lengths 7 and 8 respectively, including newline. Under equal decision supervision both coefficients are \(1/2+\lambda/T\). These are **loss coefficients**, before accounting for gradient sizes, cancellation, or other examples. The current locator explicitly computes `idx_ans` only for P3. [Decision-token locator](../../../research/stage12_pilot/train_v12.py#L174) · [Token loss](../../../research/stage12_pilot/train_v12.py#L491)

**`gradient_sign_dominance`.** If \(g_j=x+y\) and \(|y|<|x|\), then \(g_j\) has the strict sign of \(x\). Take \(x=w_Sg_{S,j}\). In a two-term objective \(y=w_Ag_{A,j}\), so the proposed \(1/71\) criterion is correct. In the actual update \(y\) must include **all remaining contributions to that coordinate**, including other tokens and examples. When the two terms oppose, strict dominance is also necessary for the first term to win. In general the exact test is \(x(x+y)>0\) for \(x\ne0\).

Positive global gradient clipping preserves the current coordinate sign. With zero weight decay and a positive denominator, AdamW’s update direction is governed by
\[
m_{t,j}=\beta_1m_{t-1,j}+(1-\beta_1)g^{\rm clipped}_{t,j}.
\]
For example \(\beta_1=0.9,m_{t-1,j}=-1,g^{\rm clipped}_{t,j}=1\) gives \(m_{t,j}=-0.8\). Instantaneous sign dominance applies directly to SignSGD and a first Adam step from zero moments. At later steps it needs a momentum condition. Even on a matching coordinate, the sign establishes a first-order directional contribution, not exclusive reduction of one field’s finite-step loss. [Stage 3 AdamW](../../../research/stage12_pilot/train_v12.py#L868) · [Clipping and step](../../../research/stage12_pilot/train_v12.py#L927) · [PyTorch AdamW update](https://docs.pytorch.org/docs/2.15/generated/torch.optim.AdamW.html)

For decoupled coordinates, multiplying an entire gradient history by a constant \(c>0\) scales the first moment by \(c\) and the second by \(c^2\). Exact cancellation in the adaptive step requires \(\epsilon=0\), a defined denominator, and correspondingly scaled histories. Positive \(\epsilon\), variable \(T\), and changing global clipping factors can break exact cancellation. More importantly, reweighting two **summands** of a shared gradient can reverse its sign before Adam sees it. This explains how weighting **can matter** under AdamW. It does not diagnose which Stage 12 steps caused `A/B`.

### Opposing shared leverage

**Proposed `opposedMarginIff`.** Let \(w_i,c_i>0\), \(q(x)=1/(1+e^x)\), and \(\phi(x)=\log(1+e^{-x})\). For the proposed one-dimensional objective set
\[
H(u)=w_2c_2q(b_2-c_2u)-w_1c_1q(b_1+c_1u),\qquad
U=\max(-b_1/c_1,\ b_2/c_2).
\]
\(H\) is continuous, strictly increasing, and has limits \(-w_1c_1\) and \(+w_2c_2\). Its unique root \(u^*\) is the unique minimizer. The exact classification is
\[
\boxed{\quad
b_1+c_1u^*>0\ \land\ b_2-c_2u^*<0
\iff H(U)<0
\iff
\frac{w_1c_1}{w_2c_2}>
\frac{1+\exp(b_1+c_1U)}{1+\exp(b_2-c_2U)} .
\quad}
\]
The first equivalence is \(u^*>U\). The second clears positive denominators. At \(H(U)=0\), at least one margin ties. For the special case \(b_1=b_2=0,c_1=c_2=c\), \(u^*=\log(w_1/w_2)/c\). The supporting inequality below proves global optimality without differentiating in Lean. To describe an actual **flip from strictly wrong**, also require a strictly negative initial S1 margin.

### Orthogonal directions with an L2 penalty

**`minimizer_band_iff`.** For \(w_1,w_2,\mu>0\) and arbitrary real \(b_1,b_2\), the stated two-coordinate objective has a unique global minimizer. At that minimizer,
\[
\mu\theta_i^*=w_iq(b_i+\theta_i^*),\qquad
0<\theta_i^*<w_i/\mu,
\]
and, including the tie case,
\[
\boxed{\qquad
\operatorname{sign}(b_i+\theta_i^*)
=\operatorname{sign}\!\left(b_i+\frac{w_i}{2\mu}\right).
\qquad}
\]
Consequently the strict \((+,-)\) rectangle is **exactly**
\[
b_1>-\frac{w_1}{2\mu},\qquad b_2<-\frac{w_2}{2\mu}.
\]
Your one-line sign argument is correct. \(G(t)=\mu t-wq(b+t)\) is strictly increasing and \(G(-b)=-\mu b-w/2\). Comparing its unique zero to \(-b\) gives all three signs.

**`equal_prior_band`, `band_nonempty_iff`.** For \(b_1=b_2=b\), the ordered band is
\[
-\frac{w_1}{2\mu}<b<-\frac{w_2}{2\mu}.
\]
It is nonempty iff \(w_1>w_2\). Thus “empty iff equal weights” requires the additional hypothesis \(w_1\ge w_2\). If \(w_1<w_2\), this ordered band is empty and the reversed desynchronization is possible. The number **71** is the ratio of endpoint **magnitudes**. The additive width is \((w_1-w_2)/(2\mu)\). Equal weights remove this band under a common prior and equal leverage. Unequal priors can still yield opposite signs.

The following proof bridges the gap between “assume KKT” and “prove a theorem about the actual global minimizer.” It was kernel-checked.

1. **`q_range`, `q_strictAnti`, `kkt_residual_strictMono`, `kkt_exists_unique`.** \(0<q<1\), and \(q\) is strictly decreasing. \(G\) is continuous, \(G(0)<0\), and \(G(w/\mu)>0\). IVT and strict monotonicity give a unique root. **`kkt_margin_sign`** evaluates \(G(-b)\).
2. **`softplus_support`.** For \(q=q(x)\) and any increment \(s\),
   \[
   \exp\bigl(\phi(x+s)-\phi(x)+qs\bigr)
      =(1-q)e^{qs}+q e^{-(1-q)s}\ge1.
   \]
   Apply \(e^t\ge1+t\) to each term. The linear terms cancel. Hence \(\phi(x+s)-\phi(x)\ge-qs\), strictly for \(s\ne0\). This step uses a genuine supporting inequality beyond monotonicity of `exp`.
3. **`reg_min_gap`, `reg_min_iff_kkt`, `twofield_min_iff`.** At a scalar root \(t\), add the quadratic difference to get
   \[
   J_i(t+s)-J_i(t)\ge \frac{\mu}{2}s^2.
   \]
   Thus the root is the unique global minimizer. Existence of that root proves the converse for any global minimizer. Sum the scalar bounds, or vary one coordinate at a time, to obtain the two-field iff. No derivative API is needed.

**Proposed `ballMinFromMultiplier`.** For the ball use the constraint \((\|\theta\|^2-R^2)/2\le0\). Its Lagrangian is \(J_\mu(\theta)-\mu R^2/2\). For any \(\mu>0\), taking \(R=\|\theta_\mu\|\) makes the penalized minimizer the unique ball minimizer. Conversely, for each finite \(R>0\) there is a unique \(\mu(R)>0\) with this norm. Each positive scalar root decreases continuously from infinity to zero as \(\mu\) increases from zero to infinity, by strict root comparison and continuity; apply IVT to the norm. At \(R=0\) the feasible set is the singleton zero. The band uses the **actual multiplier** \(\mu(R)\). Changing the weights at fixed radius generally changes that multiplier.

The regularized theorem is a verified mechanism with explicit hypotheses. Stage 12 used **zero weight decay**, gradient clipping, 128 finite updates, autoregressive prefixes, and multiclass CE. Clipping bounds a gradient norm per step. It does not impose the parameter ball in this theorem. A preference for token B also has opposite implications for the correct-token margin on true-A and true-B examples. There is no single measured Stage 12 \(b_2<0\) or \(\mu\) to insert into the band.

**Formal verification boundary.** The 30 checked declarations are the nine named affine/routing declarations in §2, the seven named window/Gram declarations in §3, and the fourteen named weight, gradient, and regularized-logistic declarations in §4. `opposedMarginIff` and `ballMinFromMultiplier` are additional specifications with proof sketches. The Gram eigenvalue interpretation, RMSNorm margin bound, and architectural and empirical statements are mathematical corollaries or audit findings outside those 30 kernel checks.

## 5. Stage 13 design and discriminating tests

| Change | Concrete implementation and acceptance test |
|---|---|
| **Separate flag location from flag training** | First evaluate the existing checkpoint with separate masks for RF-slot and decode-position \(R_F\), at L14, L22, and L30. Cross flag on/off with zero/normal energy, including the missing **normal-energy, flags-off** cell. Use matched prompts and fixed teacher-forced prefixes to record `:A` versus `:B` margins, legal-versus-foreign margins, and free-generation outputs. This directly tests the proposed L30 attribution. |
| **Make the first retrained arm slot-only** | Start \(R_E\) and \(R_F\) on RF slots at L14/L22, ahead of full-attention blocks 15/23, with later routing still available. Drop L30 physical writes in this arm and retain the format adapter as a controlled factor. Compare an L30 **slot-only** add-back separately. RF-only still allows flags to affect answers through attention, intentionally. If the objective includes eliminating the identity contribution even to the first generated token, place an unwritten separator after the carriers. |
| **Train the flag path for its deployment scope** | If flags should affect only P3, use a prompt-conditioned gate and measure leakage on P1/P2. If the flag path remains active for all primitives, train on all three. On P1/P2 pairs whose truth is invariant to the flag intervention, anchor the output distribution at matched prefixes. Preserve P3 SAFE/OLD leverage as a separate gate. A learned gate must earn its routing claim on held-out prompts. |
| **Control window geometry without losing evidence** | Compare unconstrained \(R_E\) with \(R_E=\beta Q\), \(Q^\top Q=I_2,\ \beta>0\), using a thin QR parameterization with a consistent sign convention or another verified orthonormal parameterization. Record both singular values. A separate slot experiment can put old and safe values at distinct positions. Current O/B0/B+ slots `0..3` and `4..7` distinguish **query heads**. Preserve every head × window combination when reassigning slots. For Arm A, preserve all eight bins of each window. Disjoint slots make the immediate sequence writes orthogonal in position space; downstream attention can still mix them. [Existing head-to-slot layout](../../../research/stage12_pilot/bridge_v12.py#L1164) |
| **Equalize decision supervision and score binding** | For **every** primitive use \(\tfrac12(\mathrm{CE}_{S1}+\mathrm{CE}_{ANS})+\lambda\,\mathrm{meanCE}\). Extend and test `idx_ans` for P1/P2, including the actual colon-fused answer tokens. Add a grammar CE or legal-mass anchor at valid prefixes. Gate separately on **unconstrained free-generation `legal_rate ≥ 99%`**, P1/P2 pair consistency, per-field accuracy, and exact pair accuracy. A grammar anchor supplies training pressure. Only evaluation establishes the 99% empirical target. |

I would run the first training comparison on **Arm O** with frozen oracle queries, crossing original/equal field weights with original/slot-only flags under matched training budgets. Score both the raw and official P3 window splits, grouped by source record, alongside truth-stratified P2 field margins. That experiment can distinguish three explanations that seed 1 currently leaves entangled: where flags enter, how strongly each field is supervised, and whether the model can read the selected window once the query is correct.