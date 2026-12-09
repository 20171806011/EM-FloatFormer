# Q14/Q18: predictive success preserves only the physical quantities the view can separate

**Boundary.** With the held view's measurement kernel known, full conditional-law prediction forces a particular future physical prediction exactly when the kernel has the requisite row direction, in a distribution-uniform finite model. Near-perfect prediction can still be a bad certificate when that direction is poorly calibrated. A coherent two-mode experiment gives (i) literal zero training error while a one-bit code necessarily deletes relative phase, (ii) a single synchronized phase-sensitive control that forces the phase into the code, and (iii) an exact knob for how a hidden receiver reference defeats the repair.

## 1. An exact predictive sufficiency test

Let \(Z\) be a finite physical state, \(X\) the old record and \(C=f(X)\) its frozen code before later tasks. Choose a held view from a fixed measurement menu, independently of the old record/state with predeclared weights \(w_j>0\). Each finite held label \(Y_j\) has calibrated kernel \(K_j(y,z)=\Pr(Y_j=y\mid Z=z)\) and satisfies \(\Pr(Y_j\mid Z,X)=\Pr(Y_j\mid Z)\). A stored receipt or same-session shortcut cannot participate in the target conditionally on Z unless it has been modeled; correct provenance is not implied by high prediction scores.

Use the **vector Brier** loss \(\|\hat p-e_Y\|_2^2\), with an unrestricted prediction head. Put \(p_X=\Pr(Z\mid X)\), \(p_C=\Pr(Z\mid C)\), and let \(K\) stack the matrices \(\sqrt{w_j}K_j\). Then the population best prediction loss **excess over full X** is
\[
       D_{\rm SSL}=E\|K(p_X-p_C)\|_2^2 .
\]
Indeed the conditional-law head is the conditional mean of the label indicator vector; elementary squared-error orthogonality between the fine and coarse conditional forecasts gives this difference. It does **not** say the absolute Brier loss is zero; an unpredictable held view can give positive, identical losses with and without the entire old record. An ordinary squared-error waveform head observes only the conditional waveform **means**: it has the analogous row test with \(K_j\) replaced by the conditional-mean rows, not all class-probability rows.

For a late scalar quantity \(g(Z)\), with a fresh optimal squared-error readout, the information loss of replacing X by C is
\[
       D_g=E\big[(g^T(p_X-p_C))^2\big].
\]
For any \(K^T v+c\mathbf1=g\), Cauchy–Schwarz gives \(D_g\le\|v\|_2^2 D_{\rm SSL}\). The sharp distribution-uniform constant is
\[
    \Gamma(g)^2=\min\{\|v\|_2^2:K^Tv+c\mathbf1=g\}.
\]
To verify sharpness, on the zero-mass-difference subspace \(U=\{d:\mathbf1^Td=0\}\) the functional \(Kd\mapsto g^Td\) is well-defined exactly when \(g\) is in the stated affine row span, equivalently when it annihilates \(\ker K\cap U\). The representing vector on \(K(U)\) has the displayed minimum norm. Choose a direction reaching its norm and two feasible posterior vectors \(p_\pm=p_0\pm t d\) around an interior distribution, equally likely as the two old records, and take C constant. The two losses then have exactly the maximizing squared ratio. If \(g\) is outside the span, choose \(d\in\ker K\cap U\) with \(g^Td\ne0\), and the same witness has **zero excess** on every supplied view and positive loss on g. Thus the criterion is necessary for a certificate uniform over posterior families, not whenever a particular physical prior rules out such directions.

What is preserved here is the conditional expectation of \(g\) **given X**, not automatic pointwise recovery of a noisy old physical state. If \(g(Z)\) is already determined by X, zero excess for a spanning set implies that actual deterministic quantity is retained. For a full late conditional law apply the test to all its classes' indicator functions. For a fixed fully observed source \(X=Z\), a weaker exact condition is available: zero prediction excess forces retention of g iff g is constant on each fiber of the concatenated kernel signatures of **individual states**. Marginal laws can jointly label every pure state while still not separating mixtures of states.

## 2. Literal zero training error that erases relative phase

Use two real signed components \(A=G U,\ B=G U T\), where \(G\in\{1,2\}\), and \(U,T\in\{\pm1\}\) are independent and balanced. The old coherent record resolves the components, hence the physically interesting relative sign \(T=\operatorname{sgn}(A B)\). Fix the same front-end measurement family and assume each arm's gain/phase relation is independently calibrated before scoring.

An entirely legitimate set of nonconstant held-receiver labels consists of \(|A|^2\), \(|2B|^2\), and \(|A+iB|^2\), corresponding to two gains and a 90-degree quadrature combination. These equal \(G^2,4G^2,2G^2\). The code \(C=G\) has **literal zero error** on all three; no file ID, epoch shortcut or source placement is involved. With exactly one bit, every deterministic zero-loss code must separate \(G=1,2\) and cannot subdivide either, so leaves T a fair sign even conditional on C. A later head retrained with more feedback but without new observations of the already discarded record cannot recover each old T. This statement does not claim that all memory budgets erase T.

A different legitimate coherent receiver produces \(|A+B|^2=2G^2(1+T)\). Together with the known power scale this separates T. The **normalized** aligned view label T by itself uses one bit at zero loss; retaining both G (power views) and T (computed phase query) needs two bits for literal zero error at all four \((G,T)\) combinations. Two antennas preserving amplitude do not suffice just by being different antennas. The physical requirement is a justified cross term in the scored observation, not another raw-data bulk upload.

## 3. Marginal full laws, synchronized joint laws, and fake pairs

In this separate test old X resolves T from a calibrated relative-phase feature but not the fair sign U. With two signs measured in the **same** epoch, the coherent views \((U,T U)\) have joint table \(\tfrac12[(+,+),(-,-)]\) if \(T=+1\), and \(\tfrac12[(+,-),(-,+)]\) if \(T=-1\). Each separate receiver's entire predictive marginal is uniform in both worlds. Thus separate full-law SSL can be optimal even if the code drops T, though these true paired joint laws are **different**. Predicting the joint conditional law of a genuinely co-observed pair would retain T.

If instead one uses two independently initialized acquisitions (common sign restarts \(U_1,U_2\) independent and fair) and matches records only by nominal task T, the observed re-pairing \((U_1,TU_2)\) has the **same full four-cell joint table**, each cell \(1/4\), for either T. Simply concatenating archived receiver tokens has not restored coherent pairing. These two measurement designs are checked by exact enumeration. One extra **aligned** energy measurement also detects the missing correlation under true pairing: knowing the separate sign marginals and \(\Pr(U=TU)\) fixes all four posterior masses, because the latter adds the independent checkerboard coordinate. In contrast, if the old record already resolves both signs and the future raw signs are deterministic calibrated functions, separately predicting those signs exactly does retain their relation; do not apply the latent-nuisance counterexample to that different regime.

## 4. Weak coherence: exact loss scale and what to measure

At fixed known amplitude (or after a verified gain normalization), use a held mixed view chosen with **predeclared** probability \(p>0\), independent of the old source/code. An unknown effective reference sign \(W\in\{\pm1\}\) in that view changes the aligned power to \(|A+WB|^2=2G^2(1+WT)\), so its contrast label is \(Y=WT\). Assume W is truly unlogged to both the representation and its forecast head and independent of the source **and old record** in the stated stratum, with \(\gamma=EW\). For the view scoring this binary contrast, \(K\)'s two rows are \((1\pm\gamma T)/2\). Thus the weighted Brier excess **contribution** for this view satisfies
\[
       D_{\rm mix}=\frac{p\gamma^2}{2}\,D_T
\]
for the stipulated vector Brier normalization. Here \(D_T\) is the future squared-prediction excess for the sign value \(T\in\{\pm1\}\). Near-perfect scores need not be a good guarantee if \(|\gamma|\) is small or p is tiny; the corresponding transfer factor is exactly \(2/(p\gamma^2)\) when this probe is the only phase-separating row. A fair hidden W is genuinely blind, even for full conditional laws, not just first moments. Deterministic phase reversal (\(\gamma=-1\)) is not blindness, since it can be calibrated. Logging W with an independently bound same-epoch reference and using corrected label \(WY\) makes the corresponding contrast coherent; a stale sign or inferred status from the same corrupted target is not such a receipt.

**Small falsifier before launching training.** In independently linked reference epochs, hold the two mode amplitudes fixed and flip one controlled transmitter sign. At the held receiver predeclare quadrature vs aligned combiner (and independent reference-switch controls), record raw reply and the separately verified signed reference. Check whether the conditional contrast changes with the true relative sign in the stated observable support, and estimate its lower \(|\gamma|\) bound or model the whole K. Include true co-observed pairs versus known reinitialization as distinct arms, not as identical “positives”. If a claimed aligned view has identical conditional laws, or if epoch binding/independent reference fails, do not use its high SSL score to predict held-task success. For transfer to a different receiver, reverify the corresponding physical target and kernel conditions; a retained statistic is not a claim that a given frozen host can compute with it or that a weight update transfers.

## 5. Relation to existing studies and reproduction

[Q14 one-bit waveform objectives](https://github.com/20171806011/EM-FloatFormer/commit/28ff6e5f7dd446b9dfba4460d8b5eebc801a502d) studied a nonzero population MSE optimum in competition for a bit, while the deterministic quadrature fixture here has exact zero loss and arbitrary additional capacity is not *forced* to preserve phase. [Deconfounded SSL and safe transfer](https://github.com/20171806011/EM-FloatFormer/commit/67d3ff766277cc1e664b1a362955fb010e974b7b) controls recording proxies and linear action/state conditions; this independent loss-vs-target certificate concerns what a calibrated predictive measurement operator identifies after those controls. [Held-view gauge scope](https://github.com/20171806011/EM-FloatFormer/commit/22265b33b3cfc2cdcc58bdf05f67adb69ab5b67c) separates an invariant receiver task from knowing its value; the present counterexample separates a matched observable training view from a retained future quantity. It makes no new claims about those archives.

```sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true PredictiveViews.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks 10 core statements including coherent products/powers, forced erasure for an exact two-code encoder, posterior checkerboard blind direction and reconstruction, fair unlogged sign alias, calibrated sign recovery and the Brier factor arithmetic. The full weighted kernel theorem uses the written finite probability and linear algebra arguments, not an end-to-end Lean probabilistic development. Independent Fraction replay checks all 256 binary encodings, 455 joint posterior tables and 3,840 Brier control cases. No host, true receiver data, collection or push was used.
