**Conjecture 2 is false as an implication from curvature to comparison failure.** Its reconstruction theorems survive, with sharp constants. Its readout theorems survive under explicit restrictions on the decoder. Whether either obstruction explains Arm O is an open empirical question.

One counterexample breaks the main implication even when the native representation contains an exact Fourier block and the readout is frozen. Take
\[
e(x)=(1,x,R\cos\omega x,R\sin\omega x),\qquad
L(x)=(1,x,0,0),\qquad
w_\tau=(-\tau,1,0,0).
\]
Then \(\|e(x)-L(x)\|=R\) everywhere, yet the **same zero-bias frozen weight** gives
\[
\langle w_\tau,e(x)\rangle=\langle w_\tau,L(x)\rangle=x-\tau
\]
for every \(x,\tau\). Appending more Fourier blocks makes the centered representation rank arbitrarily high without changing a single comparison. The missing hypothesis in the draft is that **the frozen decision actually depends on the coordinates the write fails to reproduce**.

There is also a positive result beyond the draft. For the fixed zero-bias semicircle readout in 3c, **every three distinct exact continuous thresholds are simultaneously realizable, and no four are**.

## 1. What Stage 12 actually measured

I checked the saved A100 report, raw diagnostic, prompt formatter, pair scorer, and bridge hooks. Four details change the interpretation.

| Measurement | Verified result | What was scored |
|---|---:|---|
| Native decimal text, legal candidates, dev | **179/256 ANS**, **149/256 exact** | Select the legal full string with highest summed token log probability, then score its fields |
| Native decimal text, free generation, same dev rows | **7/256 exact**, **14/256 legal** | Unconstrained generated string |
| Arm O, free generation | **39.8% dev exact**, **28.0% challenge exact** | Individual rows |
| Arm O, paired challenge | **1/64 threshold**, **0/32 direction** | Exact `S1` and `ANS` on **both** the original and changed row |
| Arm A, paired challenge | **0/64 threshold**, **0/32 direction** | Same paired criterion |

The native `P1=64.0%` and `P2=74.1%` fields are per-primitive **exact** scores. `P3_S1=64.7%` and `P3_ANS=71.8%` score individual fields. Threshold pairs pool P1/P3. Direction pairs are P2 stronger/weaker comparisons between candidates. The published 69.9% supplies no native-text baseline for either paired metric. On the comparable **individual dev free-generation exact** metric, Arm O actually exceeds native text, 39.8% versus 2.7%, with substantial format failure in both. [Raw native diagnostic](../../../research/stage12_pilot/results_seed1/stage12_report.json#L28992) · [A100 comparison table](../../../research/stage12_pilot/results_seed1/STAGE12_A100_ANALYSIS.md#L30) · [Candidate scoring](../../../research/stage12_pilot/eval_v12.py#L1019) · [Pair scoring](../../../research/stage12_pilot/run_stage12_pilot.py#L197)

**The two interfaces also expose different numerical coordinates.** For P1/P3, native text explicitly supplies old and safe **amplitudes** \(\sqrt E\), expressed in the same units as the threshold. P3 additionally names the public flags. For P2 it supplies both candidates’ powers in both windows. Arm O writes standardized **energies**. A spline in \(E\) could improve P1/P3 simply by approximating \(\sqrt E\). That explanation deserves its own control before attributing a gain to a numeral manifold. [Native prompt construction](../../../research/stage12_pilot/data_loader.py#L704) · [Arm O energy construction](../../../research/stage12_pilot/bridge_v12.py#L1163)

**The rank-one statement applies to an increment on a controlled scalar slice.** Head 0’s old/safe pair is repeated over slots 0–3, head 1’s over slots 4–7. The bridge adds the energy write **after** blocks 14, 22, and 30. Blocks 22 and 30 can already have nonlinear value dependence from earlier writes. Flags have a separate path, and the block-30 format adapter acts on the native block output. Across threshold prompts, even the block-14 carrier baseline can change. Consequently, the actual eight-slot, three-write trajectory and full-string score have no established rank-one or affine-in-\(x\) restriction. The pinned configuration confirms \(D=2560\), 32 blocks, and the three-linear/one-full pattern. [Post-block implementation](../../../research/stage12_pilot/bridge_v12.py#L1322) · [Pinned Qwen configuration](https://huggingface.co/Qwen/Qwen3.5-4B/blob/851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a/config.json)

The single-seed result establishes that supplying the oracle query did not rescue this trained interface on those paired tests. It identifies a failure worth investigating. It does not identify its geometry.

## 2. Q1 and Theorem 3d — the exact threshold boundary

Use the convention that a nonnegative score predicts 1. On a domain containing points arbitrarily close to an interior threshold from both sides, an affine score realizes \(1[x\ge\tau]\) exactly iff it has positive slope and vanishes at \(\tau\). For \(1[x\le\tau]\), the slope must be negative. The tie at \(\tau\) is positive under both conventions. Neither task has a uniform positive score margin over the entire continuous domain.

**Check A is correct.** For \(r\ne0\), your choice gives \(g_\tau(x)=\|r\|^2(x-\tau)\). Negating both \(w\) and \(b\) gives the reversed comparison. One common \(w\) suffices for all forward thresholds if each can have its own bias.

**Check B is correct, with \(r\ne0\) explicit.** Set
\[
q=h_0-\frac{\langle h_0,r\rangle}{\|r\|^2}r,\qquad
w_0=\frac q{\|q\|^2},\qquad
w_r=\frac r{\|r\|^2}-\frac{\langle h_0,r\rangle}{\|r\|^2}w_0 .
\]
Independence gives \(q\ne0\). Direct substitution gives exactly the four pairings in the question. Thus \(w_r-\tau w_0\) gives \(x-\tau\) with zero bias. If \(h_0=cr\), every nonconstant zero-bias score is a multiple of \(x+c\), so its only possible crossing is \(-c\). If \(r=0\), every score is constant. The condition \(h_0\notin\operatorname{span}\{r\}\) alone would miss that last case.

**For fixed affine readouts there is an exact feasibility test.** Let \(s_i=+1\) denote a forward comparison and \(s_i=-1\) a reversed one. For fixed \(w_i,b_i\), a common write realizes all specified interior thresholds exactly iff there exist \(h,r\) such that, for every \(i\),
\[
s_i\langle w_i,r\rangle>0,\qquad
\langle w_i,h\rangle+b_i=-\tau_i\langle w_i,r\rangle. \tag{1}
\]
This covers fixed biases, zero biases, and free biases by changing which variables are quantified. On a finite test grid, replace the equality by the score inequalities at the actual samples. Passing one negative and one positive sample need not put the zero exactly at \(\tau_i\).

**For the frozen LLM, equation (1) applies only if the relevant score really is affine in the patched state with those weights.** A frozen network can compute a nonlinear, prompt-dependent function of multiple tokens. Even a score as simple as \(1-x^2\) on an undistorted scalar line can implement a band. No boundary based on write rank alone separates success from failure for that model class.

**RMSNorm has a separate, conditional mechanism.** For unit gain, \(N(h)=h/\sqrt{\|h\|^2/D+\epsilon}\). With \(\epsilon=0\), positive rescaling along a ray leaves \(N(h)\) unchanged. With \(\epsilon>0\), the radial derivative is \(\epsilon/(\|h\|^2/D+\epsilon)^{3/2}\), which can be small. An offset line \(h_0+xr\) generally changes direction. Moreover, the positive denominator preserves the sign of a zero-bias linear score after folding any fixed gain into its weight. With a bias the behavior can change again: on \(h=(1,x)\), the first normalized coordinate is proportional to \(1/\sqrt{1+x^2+2\epsilon}\); thresholding it can select a central band. C1-style radial saturation, lost numerical precision, and actual changes to Qwen’s decision margins require different measurements.

## 3. Q2 — exact obstruction and interpolation theorems

### Theorem 1. Three knots, affine parameterization

The constant is exactly **\(\kappa/2\)**. The result holds in any real normed vector space.

Write \(e_i=e(x_i)\), \(d_i=e_i-L(x_i)\). Affineness gives \(L(x_1)=(1-\lambda)L(x_0)+\lambda L(x_2)\), hence
\[
\delta=d_1-(1-\lambda)d_0-\lambda d_2.
\]
For \(M=\max_i\|d_i\|\),
\[
\kappa\le\|d_1\|+(1-\lambda)\|d_0\|+\lambda\|d_2\|\le 2M.
\]
Your shifted chord has residuals \((-\delta/2,\delta/2,-\delta/2)\), so it attains equality. This proves the minimax identity, including its optimizer.

Three qualifications matter.

- Call the model class **affine maps of rank at most one**. If exactly rank one is required and \(e_0=e_2\), the proposed optimizer is constant. In Euclidean space the infimum can then fail to be attained among nonzero slopes. Genuine noncollinearity excludes this degeneracy.
- A nonzero chord defect detects failure of **affineness in the specified parameter**. Even scalar \(e(x)=x^2\) has a nonzero defect on three distinct knots. This theorem alone cannot establish geometric curvature or affine-hull dimension at least two.
- The minimax identity optimizes both intercept and slope. A fixed native carrier baseline still obeys the lower bound, but generally cannot attain the optimizer.

For the circular block, the three projected values are \((R,0),(0,R),(-R,0)\). The projected defect is \((0,R)\), and orthogonal projection has operator norm one. Therefore \(\kappa\ge R\) and \(M\ge R/2\), for arbitrary pitch and arbitrary additional orthogonal coordinates. If a measured projection only matches these three ideal points to error \(\eta\) each, the justified lower bound becomes \(R/2-\eta\).

### Theorem 2. Arbitrary scalar warp on a line

**Your projection argument is valid, including for nonzero helical pitch.** After projection and removal of the common center, choose a planar unit normal \(n=(a,b)\) perpendicular to the projected line. If the line projects to a point, any unit normal works. All projected approximants have the same normal coordinate \(d\), regardless of the assignments \(t_k\). The four target normal coordinates are \(Ra,Rb,-Ra,-Rb\). Thus
\[
\begin{aligned}
\max_k\|p_k-(h+t_kr)\|
&\ge \max\{|Ra-d|,|-Ra-d|,|Rb-d|,|-Rb-d|\}\\
&=|d|+R\max(|a|,|b|)\ \ge\ R/\sqrt2 .
\end{aligned}
\]
The last inequality uses \(a^2+b^2=1\). No choice of pitch, line tilt, or nonlinear \(\phi\) evades it. Approximate projected quarter-turns with pointwise error at most \(\eta\) give \(R/\sqrt2-\eta\).

**Sharpness has two meanings here.** For the planar quartet, take the centered diagonal \(u+v\) and the four perpendicular feet. Every error equals \(R/\sqrt2\). This proves sharpness of the universal constant over all permitted extra coordinates. For the particular four helical points with \(c\ne0\), the optimum is **strictly larger**. Equality would force a centered planar diagonal and exact planar nearest feet. Two distinct targets then share a planar foot while having different heights. A line with nonzero planar direction has only one lift at that foot. A best line exists for the finite quartet by compactness of unit directions and boundedness of the offsets of candidate minimizers.

A useful stronger formulation for measured states needs no Fourier hypothesis. For **any three noncollinear points**, the optimal worst distance to an arbitrary affine line equals
\[
\frac{\text{triangle area}}{\text{longest side length}}.
\]
Project into their plane. A line fitting within error \(\varepsilon\) encloses the triangle in a strip of width \(2\varepsilon\). Taking the two vertices of extreme coordinate along the strip direction as a base in the determinant formula gives twice the area at most \(2\varepsilon\) times their horizontal span, which is at most the longest side. The line halfway between the longest side and its opposite vertex attains the bound. This separates precisely what Theorems 1 and 2 test: three collinear states with badly spaced parameter values can defeat an affine-in-\(x\) fit while fitting a warped line exactly.

### Theorems 3a and 3b. Band queries and frozen normals

**3a holds for a single affine score on an affine-in-\(x\) write.** For \(x_1<x_2<x_3\), let \(t=(x_2-x_1)/(x_3-x_1)\). Then
\[
g(x_2)=(1-t)g(x_1)+t g(x_3).
\]
Two nonpositive endpoints force a nonpositive middle. For the “nonnegative means positive” convention, two strictly negative endpoints force a strictly negative middle. The band impossibility needs a domain containing an outside–inside–outside triple. It does not extend to arbitrary scalar warps: \(\phi(x)=-(x-m)^2\) and a bias already realize a band centered at \(m\).

**3b holds, and has an iff strengthening.** For a finite nonempty family with freely selectable biases, simultaneous strict oriented crossings are possible iff
\[
0\notin\operatorname{conv}\{s_i w_i\}_i. \tag{2}
\]
Indeed, if zero belongs to that hull, some \(a_i\ge0\), \(\sum_i a_i=1\), give \(\sum_i a_i s_iw_i=0\). Taking an inner product with \(r\) rules out strictly positive oriented slopes for every \(i\). Conversely, if zero lies outside, let \(q\) be the closest hull point to zero. Minimality on the segment from \(q\) to each \(s_iw_i\) gives \(\langle q,s_iw_i\rangle\ge\|q\|^2>0\). Choose \(r=q\), then set each bias by (1).

Your all-positive dependence is sufficient; a nonnegative dependence supported on a subset suffices. “Positive dependence” is the accurate name. The normals need not positively span the ambient space. The three equally spaced tangent normals sum to zero, so your example works. There is also a caveat about interpreting it as a native numeral circuit: a tangent readout on a circle gives \(\sin(x-\tau)\), which itself changes sign again as the phase wraps. An additional feature or a restricted domain is needed to establish native global ordering.

### Theorem 3c. Zero-bias semicircle — three succeed, four fail

Let \(t_i\in(0,\pi)\), \(q_i=(\cos t_i,\sin t_i)\), \(w_i=(-\sin t_i,\cos t_i)\), and require exact forward comparison at each interior \(t_i\). It suffices to work in the plane since the normals ignore all other coordinates. Write \(y_i=h+t_i r\) and \([u,v]=\det(u,v)\). Then \(w_i\cdot y=[q_i,y]\).

For each threshold, (1) forces \(y_i=s_iq_i\) and \([q_i,r]>0\). Two distinct thresholds force \(D_0=[h,r]\ne0\): if \(h,r\) are dependent, all nonconstant scores share the same zero. Thus each \(s_i\ne0\) and
\[
(t_j-t_i)D_0=[y_i,y_j]=s_i s_j\sin(t_j-t_i). \tag{3}
\]

**Four are impossible.** Let \(a,b,c\) be the three positive successive gaps. In (3), take the product for pairs \(13,24\) divided by the product for \(12,34\). The nonzero radial factors cancel, giving
\[
\frac{(a+b)(b+c)}{ac}
=\frac{\sin(a+b)\sin(b+c)}{\sin a\,\sin c}.
\]
The right side is strictly smaller because \(\sin t/t\) strictly decreases on \((0,\pi)\), applied to \(a<a+b\) and \(c<b+c\). For completeness, the derivative has numerator \(t\cos t-\sin t\), which starts at zero and has derivative \(-t\sin t<0\).

**Any three are attainable.** Let \(\lambda=(t_2-t_1)/(t_3-t_1)\), set \(s_2=1\), and choose
\[
s_1=\frac{\sin(t_3-t_2)}{(1-\lambda)\sin(t_3-t_1)},\qquad
s_3=\frac{\sin(t_2-t_1)}{\lambda\sin(t_3-t_1)}.
\]
All are positive. Resolving \(q_2\) in the basis \(q_1,q_3\) gives
\[
(1-\lambda)s_1q_1+\lambda s_3q_3=q_2.
\]
Interpolate \(y_1=s_1q_1\) and \(y_3=s_3q_3\) affinely in \(t\). It hits \(y_2=q_2\). Its slope satisfies
\[
[q_i,r]=\frac{[y_1,y_3]}{(t_3-t_1)s_i}>0 ,
\]
so all three crossings have the correct orientation.

This result is worth keeping. It isolates **exact zero-bias calibration** even where all slopes can have the correct sign. In fact \(r=(-1,0)\) gives slope \(\sin t>0\) throughout \((0,\pi)\); free biases restore all thresholds. Four successful finite flip pairs would not contradict 3c, because those observations do not pin four exact zeros.

### Theorem 4. What barycentric interpolation guarantees

**4a.** On adjacent knots \(a=c_m<b=c_{m+1}\), use
\[
\alpha=\frac{b-x}{b-a},\qquad \beta=\frac{x-a}{b-a}.
\]
These weights are nonnegative on \([a,b]\), sum to one, and all others are zero. At a shared knot the adjacent cell definitions both give the same one-hot vector. This proves two-adjacent support and exact knot interpolation, including the endpoints.

**4b.** Assume the stated remainder condition with \(L_2\ge0\). Apply it at base point **\(x\)**, once with \(y=a\) and once with \(y=b\). Set \(r_y=e(y)-e(x)-(y-x)v(x)\). The derivative terms cancel since \(\alpha(a-x)+\beta(b-x)=0\). Therefore
\[
\begin{aligned}
\|\hat e(x)-e(x)\|
&=\|\alpha r_a+\beta r_b\|\\
&\le \tfrac{L_2}{2}\{\alpha(x-a)^2+\beta(b-x)^2\}\\
&=\tfrac{L_2}{2}(x-a)(b-x)
 \le \tfrac{L_2}{8}(b-a)^2.
\end{aligned}
\]
For \(e(x)=L_2x^2u/2\), \(\|u\|=1\), the first bound is attained **at every \(x\)** and the uniform bound at the midpoint. With common \(L_2\) on a fixed interval, the global bound uses the square of the largest cell width. On the uniform grid this is \(((b-a)/(K-1))^2\). Any fixed triple in that interval with \(\kappa>0\) simultaneously gives the grid-independent \(\kappa/2\) lower bound for every single affine-in-\(x\) write.

A rounded decimal-to-token map supplies finite observations. Composing it with real-valued rounding generally creates jumps. The smooth remainder hypothesis and the \(K\to\infty\) conclusion therefore require independent justification before application to Qwen.

**4c.** Write the anchor evaluation map as \(T(w)_j=\langle w,E_j\rangle\). It realizes **all** real knot score vectors with zero bias iff the \(E_j\) are linearly independent. Under the stated dual hypothesis,
\[
w_y=\sum_j y_j u_j,\qquad
\langle w_y,\hat e(x)\rangle=\alpha y_m+\beta y_{m+1}.
\]
This proves the exact knot lookup, convex range on each cell, and, for \(y_j=c_j-\tau\), exact recovery of \(x-\tau\) throughout the interval. Arbitrary score lookup with a free bias instead requires affine independence. For one particular target \(y\), the necessary and sufficient condition is simply \(y\in\operatorname{im}T\). \(K\le D\) makes independence possible; it supplies no evidence that native anchors have it or are well conditioned.

**The claimed negative exterior scores for \(0/1\) bands are false.** Outside the band and its transition cells the score is zero. With signed \(-1,+1\) labels it is negative outside and the crossings occur halfway between adjacent opposite-label knots. Thresholding \(0/1\) scores at \(1/2\) gives the same transitions. Neither choice automatically locates continuous band boundaries at the labeled endpoint knots. And the constructed \(w_y\) is an existence result for a freely chosen readout; Qwen need not implement it.

**A theorem that actually links interpolation to decisions** uses a margin. In the same full recipient context, let \(F\) be the frozen signed decision score and suppose it is \(C\)-Lipschitz between the native state and its replacement. If the native signed margin is \(m>0\), then \(C\|\hat e-e\|<m\) suffices to preserve the decision. For multiple patched slots use the joint state norm. A reconstruction **lower** bound has no corresponding implication that the decision must change. The opening counterexample attains arbitrarily large error entirely in the readout’s nullspace.

### Lean 4.36.0 verification status

I ran proof lemmas through the installed Lean 4.36.0 compiler via standard input, using the project-pinned mathlib revision. Successful checks covered the affine residual identity and lower bound, all three shifted-chord residuals, weighted Taylor cancellation and the \(1/8\) bound, the squared planar strip inequality behind \(R/\sqrt2\), the band sign lemma, the biased threshold identity, the nonnegative-dependence obstruction, the dual-grid lookup, and the determinant and strict sine inequalities yielding the four-threshold contradiction.

These are **kernel-checked proof components**. The complete finite-grid wrappers, projection and sharpness constructions, convex-hull converse, and full threshold-semantics-to-3c assembly were proved above on paper. I did not produce a compiled end-to-end `C2_NumeralManifold.lean` file. The repository verifier names that target, but its `research/stage12_math` directory is absent from this checkout. For the full formalization, use `EuclideanSpace ℝ (Fin D)` for the Euclidean claims, a real normed space for Theorems 1 and 4b, `Fin (n+1)` anchors with \(n\ge1\), and separate the finite evaluation lemma from the choice of a containing cell. In particular, the ordinary function-space norm on `Fin D → ℝ` is the wrong norm for Euclidean sharpness. [Repository toolchain and audit target](../../../scripts/ci/stage12_math_lean_audit.py#L14)

## 4. Q3 — a falsifiable Stage 13 protocol

I would state the empirical conjecture narrowly:

> At a specified block boundary and token role, a reproducible component of native decimal-value dependence departs from the best affine-in-value fit. Transferring that component into matched oracle carrier states improves held-out frozen comparison scores beyond unit conversion, a warped line, and equally expressive unaligned spline controls.

This formulation can fail separately on representation, causal transfer, or engineering performance. Intrinsic dimension, centered affine rank, PCA effective rank, frequency content, and causal use are distinct quantities. A one-parameter helix can have intrinsic dimension one and centered rank three. A digit-factored discrete code can have high PCA rank without being a sampled smooth curve.

### A. Establish matched behavioral baselines

1. Use the pinned Stage 12 model, tokenizer, dtype, wrapper, and actual carrier IDs. The bridge truncates or pads tokenizer output to eight IDs; record the IDs and decoded spans rather than assuming eight named words correspond one-for-one to slots. [Carrier construction](../../../research/stage12_pilot/bridge_v12.py#L220)
2. On the **same rows**, evaluate native decimals, native decimals plus the eight carriers, original Arm O, and a no-energy recipient. Run both free generation and the identical full-string legal-candidate scorer on every arm. Report ANS, exact, legality, correct-string margin, threshold-both, and direction-both with raw counts. Preserve the P1/P3 versus P2 distinction.
3. Cross representation with units. Include affine writes in \(E\) and in \(\sqrt E\), and matched text conditions with explicitly stated units. In a controlled P1 task compare \(E\) with \(\tau^2\) or \(\sqrt E\) with \(\tau\), checking decimal rounding and ties. Keep flags, window information, head identities, training budget, and templates fixed within each comparison.
4. Use the already reported challenge set for replication. For confirmation, freeze a fresh source-group-disjoint set before tuning. Keep originals, flips, paraphrases, and linked donors together when splitting or resampling. Otherwise the precision of a claimed improvement will be overstated.

### B. Measure a value representation at an identified site

Use a controlled scalar grid \(x_j=j/100,\ 0\le j\le256\), rendered first with four decimal places. A reproducible primary knot grid is \(j=0,16,\ldots,256\). Reserve intermediate values for interpolation checks, and hold out whole template and rendering variants for transfer. This scalar suite supplements the actual Stage 12 tasks.

Use these literal controlled bodies, with placeholders substituted before tokenization:

```text
Value = {x:.4f}
Record end.
```

```text
Value = {x:.4f}
Record end.
Threshold = {tau:.4f}
Is the value at least the threshold? Reply YES or NO.
```

```text
Value = {x:.4f}
Record end.
Threshold = {tau:.4f}
Is the value at most the threshold? Reply YES or NO.
```

```text
Threshold = {tau:.4f}
Value = {x:.4f}
Record end.
Is the value at least the threshold? Reply YES or NO.
```

Use the same pinned chat delimiters across these controls, with the requested `YES`/`NO` answer format. Retain the repository’s unmodified `format_text_numerical_prompt` and original answer format for benchmark replication. Cross \(x,\tau\), direction, and field order. Include equality, near-threshold neighbors, decimal carries, and alternate renderings of the same value such as `1.20` and `1.2000`. Balance truth and direction within the causal-test strata. The first `Record end.` in the value-first template is particularly valuable: its causal prefix contains the value and no threshold or answer.

Extract the **embedding output**, input and raw output of each zero-based block \(0,\ldots,31\), and final normalized state separately. Record the complete numeric token span, last numeral token, fixed sentinel, every RF slot in carrier variants, and answer-prefix position. Save token IDs, positions, masks, and whether the state is pre- or post-write. At embedding depth, a fixed sentinel token has identical token embeddings across values; apparent value dependence there is an indexing or extraction problem. A single last decimal token can also be constant across an entire formatting stratum.

For each layer and token role:

- Center using training data. Report the singular spectrum, \(d_{95}\), and participation ratio \((\sum_j\sigma_j^2)^2/\sum_j\sigma_j^4\), with the zero-variance case labeled undefined. Estimate within-value variation across templates separately from between-value variation.
- Compare \(h+rx\), a **best affine line with free scalar coordinates** obtained from training PCA, the prespecified piecewise-linear model, a digit/place-value model, and a Fourier model with frequencies selected on training data. PCA projection of a held-out state measures distance to a line; it has access to that state and must not be scored as a scalar-to-state predictor.
- For scalar-to-state prediction use held-out \(R^2=1-\sum\|h-\hat h\|^2/\sum\|h-\bar h_{\rm train}\|^2\), alongside absolute error, three-knot defects, and formatting-stratified results. Fit projections, frequencies, and any regularization without test data. A spline’s zero training error on its own knots is algebra and should receive no evidentiary weight.
- Claim a Fourier block only if an **orthonormal** projection and frequency fitted on training data predict held-out phase, radius, and errors across contexts. A two-PC plot, high effective rank, or a large chord defect alone cannot distinguish a helix from decimal digit changes.

### C. Patch for causal use and test the before-14 hypothesis

**First validate the intervention in text.** Construct same-template pairs whose value changes the correct answer at fixed threshold, plus pairs where the same value change preserves the answer. Patch a donor value span or common sentinel into the corresponding recipient site. Check self-patch identity, both directions of the swap, same-value/different-rendering donors, and wrong-value donors. Score the change in the donor-favored versus recipient-favored candidate log probability. Report the unpatched donor–recipient contrast as well as the patch effect.

**Then transfer into Arm O.** Use a value-only donor prefix with the same carrier IDs following the decimal fields. At matched depth and role, compare an absolute-state patch with the contrast patch
\[
h^{\rm rec}_{\ell,s}+
\big(h^{\rm donor}_{\ell,s}(x')-h^{\rm donor}_{\ell,s}(x)\big).
\]
Run the recipient at a specified original value \(x\), and score the counterfactual truth for \(x'\). Keep its threshold, flags, other window, and query unchanged. Test one slot, four slots for one head, and all eight. Include zero, shuffled-value, and norm-matched unrelated-direction patches. Match token positions where possible and report offsets otherwise. Start with a single hook; recompute downstream activations from the recipient with cache disabled, including recurrent mixing. Transplanting donor KV or GDN state would answer a different causal question.

**Test early comparison after both operands are available.** Sweep single pre/post boundaries from embedding through block 31. Pair value-only transfers with interventions at a sentinel after **both** operands, crossing value, threshold, and direction. Test whether disrupting an early block’s contribution selectively damages the comparison contrast, and whether restoring its matched state rescues it, while preserving matched lexical and format controls. Correct for the layer sweep on validation and confirm the chosen boundary on fresh groups.

An early value patch that changes the final answer establishes an early **information route**; later blocks could still perform the entire comparison. An early comparison-specific disruption and rescue is stronger evidence for computation before block 14. A failed late transfer can also reflect token-role mismatch or lack of a remaining mixing block. In particular, a post-block-31 patch at an earlier token cannot affect logits at a distinct later token through another decoder block. Include a same-position output control.

### D. Fit an Arm O adapter that can distinguish geometry from capacity

Use oracle \(p^*\), the original head-to-slot routing, sites \(\{14,22,30\}\), and the existing flag and format paths. Denote the number of knots by \(M\) so it cannot be confused with the two query heads. A concrete first adapter is
\[
\Delta h_{\ell,s}
=R_{\ell,E}z_k+
\sum_{b\in\{\mathrm{old},\mathrm{safe}\}}\gamma_{\ell b}
\sum_{m=0}^{M-1}
\big[w_{bm}(E_{kb})-w_{bm}(0)\big]\,B_{\ell b m},
\quad k=\lfloor s/4\rfloor .
\]

- Use \(M=17\) fixed knots per window from zero to the training energy maximum, with linear hats. Clamp the spline correction at the endpoints and report out-of-range cases separately. Retain the original affine path there.
- Estimate \(B_{\ell b m}\) offline from **value-only native donor carrier contrasts** at the same block boundary, varying one window while holding the other fixed. Average over training contexts and corresponding carrier roles using a prespecified rule. The live adapter consumes energies only. No threshold, direction, answer, primitive selector, or text parser enters it.
- Initialize \(\gamma=0\) from the same Arm O starting state in every comparison. This exactly reproduces Arm O initially. Centering the correction at physical \(E=0\) preserves its zero-energy write throughout training, including the fact that standardized \(z_b(0)\) is generally nonzero. Test held-out factorial old/safe combinations to detect failure of the additive assumption.
- Compare original Arm O, affine-in-\(\sqrt E\), a **one-direction scalar spline** \(h+r\phi(E)\), native vector anchors, a common orthogonal rotation of those anchors, shuffled knot assignments, and freely learned vector anchors. The rotated control preserves every within-table distance and spline shape while changing orientation relative to Qwen. Match trainable parameters within each alignment comparison, and report the parameter count separately for the unrestricted capacity control.
- Freeze splits, knot count, optimizer, update budget, format loss, seeds, and selection rule before confirmation. For example, use three prespecified training seeds and report every seed. Score paired differences by source group with confidence intervals. Apply the existing Arm O G3 thresholds explicitly, including **0.75 for each paired flip metric** and **0.80 for the specified per-primitive metrics**. If adopting the report’s proposed 99% legality target, record it as a separate Stage 13 criterion. [Implemented G3 checks](../../../research/stage12_pilot/eval_v12.py#L1429)

The decisive comparisons are straightforward. If \(\sqrt E\) or the warped-line control accounts for the gain, a curved write was unnecessary. If rotated or freely learned anchors match native anchors, nonlinear encoding may help, but native orientation has not earned credit. If a spline reconstructs native states well and its value-only patches leave frozen margins unchanged, the measured geometry has not explained the readout failure. **Evidence for the proposed mechanism requires held-out geometric fit, value-specific causal transfer, and an orientation-specific Arm O gain on matched behavioral metrics.**

The Stage 13 protocol and its numerical design choices are proposals. No Qwen inference, activation patching, or adapter training was run in this audit. The remaining unknowns include the numerical representation’s rank and structure, whether comparison-specific computation occurs before block 14, and whether native-aligned interpolation improves Arm O enough to justify moving on to \(P_k\).

