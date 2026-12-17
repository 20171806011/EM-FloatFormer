# Prospective certificate for a sensing-resource gap

## 1. Claim and what changed

A regression table can verify that one prescribed controller does well on tested groups. It does **not** by itself certify that no lower-budget controller could do as well. We construct a finite nuisance class in which those are two distinct obligations, derive a single prospective decision rule for both, and match its independent-group sample complexity with an information-theoretic lower bound. In particular, sampling the wrong observable can leave the resource lower bound false with **exactly the same** reported performance distribution, regardless of sample size.

The motivating prior parity-block example assumes the only useful relationship is the full-window parity. Here that assumption is removed: the raw physical law may contain an *unknown* lower-order shortcut at any address in a declared finite dictionary, with unknown sign and strength. The calibration protocol must check that such a shortcut cannot meet the decision target on its own. The result concerns a defined synthetic law and explicit resets; it does not identify or restrict the mechanism of a real instrument.

## 2. One operational episode and one independent calibration group

Fix \(L\ge2\), and let \(\mathcal S\) be a known nonempty dictionary of \(M\) distinct nonempty proper subsets of \([L]\). Take \(C\in\{\pm1\}\) fair, and write \(\chi_J(x)=\prod_{j\in J}x_j\). A latent old window \(X\in\{\pm1\}^L\) has distribution
\[
 P(X=x\mid C=c)=2^{-L}\{1+c(\theta\chi_{[L]}(x)+\lambda\chi_J(x))\},
 \qquad J\in\mathcal S,\qquad |\theta|+|\lambda|<1.
\]
The world chooses one parameter tuple \((\theta,\lambda,J,q)\) from a specified finite class; the tuple is fixed across honest calibration resets and prospective deployment. Its numerical identity is not supplied. The proof of the upper rule in fact holds for the entire displayed parameter domain. A “drift” here means an unknown fixed value or failure mechanism across modalities; it does not mean unmonitored variation between rounds. A persistent hidden bad parameter can be adversarially selected once, not redrawn for each group. Within a group, the same \(C\) relates the old window to the later task.

Each coordinate has one available paid noisy read \(Y_j=X_jN_j\), where \(N_j\) are independent sign flips with probability \(p\in(0,1/2)\). One can choose and order distinct coordinates adaptively, stop early, and use arbitrary memory and exact timing for the lower bound. Rereads, measurement of functions of several coordinates in one probe, and earlier access to target/truth are not in this interface. Equivalently, one may let the fully recorded calibration group pre-generate all \(Y_j\), and a policy sees only coordinates it requests. The one final paid task receipt is
\[
 Z=CTE,
\]
where \(T\) is a new fair target, and \(E\) is an independent flip with rate \(q\in(0,1/2)\). It is generated after the old-read choices. Predict \(T\) from \(Z\) and the retained old state. Define \(V=TZ=CE\), not observed in production before answering. Calibrators **are** allowed to reveal the task truth \(T\) afterwards and to pair it with \(Z\) and the physically same reset's old reads \(Y\). There is no oracle for \(C\) itself. Independent groups reset \(C,X,T,E,N\), not the unknown global parameters. All lower and upper risk statements average over the explicitly fair hidden draws, not a per-history worst error.

Put \(\kappa=1-2p\), \(\nu=1-2q\), \(\rho=\nu\kappa^L\theta\), and \(\ell=\nu\kappa^{|J|}\lambda\). As a finite likelihood statement, the complete labeled group \((V,Y)\) has mass
\[
  P_{\rho,\ell,J}(v,y)=2^{-(L+1)}
    \{1+\rho\,W(v,y)+\ell\,B_J(v,y)\},\qquad
  W=v\chi_{[L]}(y),\quad B_K=v\chi_K(y).
\]
Indeed the independent flip channel maps a Walsh character \(\chi_K\) to \(\kappa^{|K|}\chi_K\); multiplying by the fair orientation and then the independent final flip scales by \(\nu\). The binary \(T\) or \(Z\) alone is a fresh fair extra coordinate independent of \((V,Y)\). Thus keeping all permitted raw truth and receipt fields gives exactly the same likelihood ratios. There is no identifiability claim for \((\theta,\lambda,q)\) separately; their effective paired contrasts are the device-relevant quantities.

All \(\chi_K\) are nonconstant and distinct, so under the uniform baseline \(U\) on \((V,Y)\) the functions \(W,B_K\) are orthogonal with squared mean one, and each mean zero. Consequently \(\mathbb E W=\rho\) and \(\mathbb E B_K=\ell\,\mathbf1_{K=J}\). An ordinary model-specific half-width or marginal metadata count is not one of these record-paired quantities.

## 3. The operational gap and its all-policy lower bound

The specified **same** production controller reads all \(L\) old signs once, retains parity \(S=\chi_{[L]}(Y)\), and answers \(\widehat T=S Z\). It does not learn or receive the nuisance parameter at execution. It counts its own coordinate index and parity if a clock is unavailable; no stored training metadata is required. Including the final read, it costs \(L+1\) paid probes. Its error is exactly \((1-\rho)/2\). This is a constructive upper bound for one controller, not a claim of optimal task performance at this high budget.

Any alternate controller with fewer than \(L\) distinct old reads cannot see the full-window Walsh term. For each fixed transcript of its actions, replies, and internal random states, integrate unobserved coordinates. The path weight of controller choices is the same for either \(V\); averaging a missing coordinate cancels any character involving it. Thus posterior orientation given that path has mean
\[
 E[V\mid\tau]=\ell\,\chi_J(Y)\,\mathbf1\{J\subseteq\mathrm{read}(\tau)\}.
\]
This is a forced-word substitution into an *actual* path probability, not a claim of independent action choices given the observed history. The one late \(Z\) is fair and independent of \((V,\tau)\) because \(T\) is fair and fresh. Therefore every predictor under the low probe budget has risk
\[
  \tfrac12 \{1-E|E[V\mid\tau]|\}\ \ge\ (1-|\ell|)/2.
\]
For any allowed budget \(|J|\le b<L\) old reads equality is attainable even by a simple oracle (give it the true \(J,\mathrm{sign}(\ell)\), read \(J\) and invert the terminal receipt if needed). For \(b<|J|\) the exact lower risk is \(1/2\). Thus the minimum across all controllers with at most \(L\) **total** reads is exactly \((1-|\ell|)/2\), even with unlimited memory, model knowledge, and adaptive choices. If the world has no shortcut, \(\ell=0\) and the low end does not improve over chance.

Set a prospective target error \((1-r)/2\); \(r>0\) is a predeclared contrast target. A good world at margin \(\gamma>0\) has
\[
  \rho\ge r+\gamma,\qquad\max_{K\in\mathcal S}|\mathbb E B_K|=|\ell|\le r-\gamma .
\]
The \(L+1\)-probe production controller then succeeds while all \(\le L\)-probe controllers fail, with margin \(\gamma/2\) on each side. A bad world for testing has \(\rho\le r-\gamma\) **or** \(|\ell|\ge r+\gamma\): the former fails the specified controller test, the latter invalidates the claimed lower budget floor. The two gates test logically different claims. Worlds between the separated hypotheses need not be classified as good or bad.

## 4. An advance-specified certificate with a positive reported margin

Before observing results, lock the dictionary, group definition, 1-probe-per-coordinate rule, unparameterized terminal receipt, truth pairing, scoring signs, target \(r\), margin \(\gamma\), error rate \(\alpha\), sample count \(n\), and new-group deployment/reset rule. The unit of analysis is the **independent reset**, not the read count or multiple questions from the same reset. One complete labeled group produces \(W\) and all \(B_K\) from the identical old support; the \(M+1\) scores within it may be dependent.

Set \(e=\gamma/4\). Compute sample means \(\widehat\rho\) and \(\widehat b_K\). Issue the certificate only if
\[
 \widehat\rho\ge r+3e,\qquad
       \max_{K\in\mathcal S}|\widehat b_K|\le r-3e.
\]
Simultaneously estimate all \(M+1\) means within \(e\). Since scores are independent across reset groups and each is in \([-1,1]\), the failure probability is at most
\[
        2(M+1)\exp(-n e^2/2).
\]
Therefore
\[
 n\ \ge\ \left\lceil32\gamma^{-2}\log\frac{2(M+1)}{\alpha}\right\rceil
\]
suffices. On this event, any issued certificate implies \(\rho\ge r+2e\) and \(|\ell|\le r-2e\) **even outside the good/bad promise**, so it reports a positive gap: high risk \(\le (1-r-2e)/2\) and cheap risk \(\ge(1-r+2e)/2\). It accepts every good world on the same event. Ties at empirical thresholds are included; no post-results choice of margin or subset is used.

The upper proof uses elementary concentration, but simultaneous multiplicity is not just an artifact of that proof. The next section establishes matching dependence on both independent-group precision and the number of possible shortcuts for a worst-case subfamily. Computing the means by explicitly scoring all \(M\) characters can cost \(M\) per reset; this is not a runtime-optimality claim for an exponential dictionary.

## 5. Lower bound on group count (all tests, including adaptive acquisitions)

For the matching obstruction take \(r=2\gamma\), \(0<\alpha\le 1/4\), and \(\gamma\le1/8\) small enough that all following parameter choices obey strict positivity in §2. For example, require
\[
  3\gamma\left(\kappa^{-L}+\max_{K\in\mathcal S}\kappa^{-|K|}\right)/\nu<1.
\]
We use a **finite** family: good \(P_0\) with \(\rho=3\gamma,\ell=0\); bad \(P_-\) with \(\rho=\gamma,\ell=0\); and bad \(P_J\) for each \(J\) with \(\rho=3\gamma,\ell=3\gamma\). The nuisance is fixed per stream and resets are exactly those allowed above. For fixed \(p\) the feasible \(\gamma\) may shrink exponentially with \(L\) through the attenuation; the result does not remove physical attenuation. Taking \(p\propto1/L\) is an allowed strictly noisy example with bounded attenuation.

Consider **any** test with failure probability \(\le\alpha\) on all these worlds, using at most \(n\) independent resets. This includes adaptive choices of probes or early stopping within/across those resets. Full raw pairs for \(n\) independent resets are at least as informative: pre-generate them all, then replay the test's requested distinct coordinates and final truth according to its original visibility rules. Any omitted reset or read is a garbling of the full experiment; a separate truth oracle or additional same-group reads are not assumed. It is therefore enough to prove the lower bound against the full i.i.d. experiment.

**Shortcut address term.** Under the good null \(P_0\), put \(\rho_0=3\gamma\), \(a=3\gamma\) and \(g_J=B_J/(1+\rho_0 W)\). The alt density relative to the null is \(1+a g_J\) with zero-mean score. A direct calculation gives
\[
  E_0[g_Jg_K] = E_U\left[\frac{\chi_{J\triangle K}(Y)}{1+\rho_0 V\chi_{[L]}(Y)}\right]
         = \frac{\mathbf1_{J=K}}{1-\rho_0^2}.
\]
The second equality averages out \(V\) **inside** the expectation:
\(\frac12[(1+\rho_0 s)^{-1}+(1-\rho_0 s)^{-1}]=1/(1-\rho_0^2)\) for \(s=\pm1\). Distinct proper Walsh characters then cancel on the uniform cube. Importantly, the high-success null is not uniform; the orthogonality survives precisely because of the signed truth link.

For the mixture \(\overline P_n=M^{-1}\sum_{J\in\mathcal S}P_J^{\otimes n}\), the **same** bad address persists across all groups in each mixture component. Its exact squared likelihood divergence is
\[
   \chi^2(\overline P_n\|P_0^{\otimes n}) =
       \frac{\left(1+\dfrac{9\gamma^2}{1-9\gamma^2}\right)^n-1}{M}.
\]
Indeed off-diagonal likelihood inner products are one, diagonals \(1+9\gamma^2/(1-9\gamma^2)\), and independence raises all entries to the \(n\)-th power. An independent shortcut address for each group would be a different mixture and is not used. If the test works, its acceptance event has probability at least \(1-\alpha\) under \(P_0^{\otimes n}\) and at most \(\alpha\) under the mixture. Total variation is consequently at least \(1-2\alpha\) and at most half the square root of this divergence. Necessarily
\[
 n\ge
 \frac{\log(1+4M(1-2\alpha)^2)}
      {\log\left(1+\dfrac{9\gamma^2}{1-9\gamma^2}\right)}.
\]

**Confidence term.** \(P_-\) changes only the high parity mean by \(2\gamma\). The exact single-group chi-square divergence \(\chi^2(P_0\|P_-)\) is \(4\gamma^2/(1-\gamma^2)\). This upper bounds \(D(P_0\|P_-)\) by \(\log x\le x-1\). Relative entropy adds across resets; pushing to the acceptance bit lowers it, and the Bernoulli divergence at errors no greater than \(\alpha\) is at least \((1-2\alpha)\log((1-\alpha)/\alpha)\). Hence
\[
 n\ge
 \frac{1-\gamma^2}{4\gamma^2}\,(1-2\alpha)\log\frac{1-\alpha}{\alpha}.
\]
This uses the high-mean bad alternative rather than conflating certainty about the low-budget floor with certainty about the nominated controller.

Under the stated domain, the two necessary bounds and the certificate show
\[
    n_{\mathrm{minimax}}
     =\Theta\left(\gamma^{-2}
      \{\log(M+1)+\log(1/\alpha)\}\right).
\]
The constants are not claimed exact. This matching lower is for a sufficiently rich finite subclass at \(r=2\gamma\); the upper works at any chosen target. If only singleton shortcuts are allowed, \(M=L\). If \(\mathcal S\) contains all nonempty proper subsets and only one may be active, \(M=2^L-2\): the price of searching for unknown lower-order failure is then proportional to \(L/\gamma^2\) before confidence, even with complete labeled measurements. The small-\(\gamma\) feasibility requirement remains explicit.

## 6. Which observations must survive across the experimental interface?

For any finite coarsening \(O\) of one full permitted reset, possibly including policy randomization, use the uniform reference \(U\) passed through the same coarsening kernel. Exactly
\[
 P_{\rho,\ell,J}(O=o)
  =P_U(O=o)\{1+\rho\,E_U[W\mid O=o]+\ell\,E_U[B_J\mid O=o]\}.
\]
Thus a mode annihilated by this conditional expectation cannot be recovered by *any* repeated group count. More generally, for any two candidate parameter points, equality of the projected signed contrast on every positive-mass \(o\) is equivalent to equality of all their resulting laws. Independence then extends this equality to arbitrarily many such resets; adaptive repetition of a family of procedures that all erase the same contrast cannot create it. This is a necessary rank condition on what the experiment preserves, not an assurance of power when the projections are small.

Three concrete falsifiers help separate the measurements:

1. **Full labeled parity only:** recording \(W\) gives the same Bernoulli law at \(P_0\) and every shortcut alternative. It measures the higher-budget controller exactly, but erases every \(B_J\) (all are orthogonal to \(1,W\), which span functions of binary \(W\)). No number of test successes alone certifies the lower-budget bound.
2. **Fewer than \(L\) old reads on each labeled reset:** the full parity contrast always cancels before the terminal truth is revealed, even for chosen adaptive coordinate subsets. These observations cannot distinguish \(P_0\) from \(P_-\). Even using many groups with different missing coordinates does not reconstruct the missing within-reset joint event.
3. **Unpaired reference:** the old window \(Y\) alone, even together with \(T\) alone or \(Z\) alone, is uniform over its visible domain; \(V\) alone is fair. Separate disjoint sets of reset groups for old-waveform and terminal truth calibration are likewise uninformative. This does **not** assert that arbitrary shuffling of two correlated complete tables from the *same* finite sample destroys all possible aggregate information; the exact obstruction is the absence of any joint observations from the same reset, or a specific erasing channel as above.

It is not logically necessary to report raw \(V,Y\) to the analyst: their score vector \((W,(B_K)_{K\in\mathcal S})\) is already sufficient for the modeled likelihood. What is necessary is retention of the contrasts, not a particular raw-file format. Conversely, letting even one unmodeled degree-two mode into a singleton-only certificate can break it. For \(L\ge3\), take signal \(\rho W\) plus \(\ell B_{\{1,2\}}\). The marginal distribution of each singleton score and the full parity score is unchanged from the good null, although two reads now beat the alleged low-budget floor if \(|\ell|\) exceeds threshold. The requested frozen mean gate would accept this unmodeled world with probability tending to one. Calling it a physical universal certificate without fixing the failure dictionary (and the one-active-mode assumption) would therefore be unjustified. If multiple shortcut coefficients may be nonzero simultaneously, a bound only on their maximum is not generally sufficient and this paper makes no such claim.

## 7. Exact finite example, audit, and transfer limit

For a singleton dictionary at \(L=M=4\), \(p=1/32\), \(q=1/8\), \(r=1/10\), \(\gamma=1/20\), and \(\alpha=1/20\), the exact CPU verifier also gives a sharper **explicit** feasible sample plan from rational binomial tails, not asymptotic notation. Collect 50,000 independent labeled resets. Require at least 28,438 positive \(W\) and each \(B_K\) positive count in \([23,438,26,562]\). Certify high risk at most \(7/16\) and cheap risk at least \(37/80\) when the gate passes. For any invalid positive-margin assertion, acceptance implies one marginal tail in its monotone worst direction; exact rational upper bound is \(<0.00253743\). For good worlds, the joint rejection upper bound (conservative sum of two-sided marginal binomial tails, without assuming within-reset independence) is \(<0.02285653\). Both are below the predeclared 0.05; no such samples were collected. Exact finite mathematical evaluation is not physical validation.

Lean checks the signed arithmetic of operational and sample margins, the affine pushforward/cancellation spine, posterior two-polarity minima and shortcut saturation, and the diagonal-mixture powering and finite index count. The controlled path-law factorization, normalized probability interpretation, Walsh attenuation, likelihood/rank proof, chi-square/TV/KL facts, statistical concentration, and scientific scope are written mathematical bridges. Exact CPU enumerations independently check the finite likelihoods, all-controller cheap decisions in small settings, erasing views, the mixture formula, and the sample-plan rational tails. See CHECKS.md for run counts, the actual trust=0 and fresh checker status, and the replay command.

**Takeaway for LV5 transfer:** good performance of a fixed finite controller and its lower-resource impossibility certificate need *different directions in the same controlled probability law*. A pair-preserving experiment can verify both prospectively over a defined drift class, but equal reported metrics from an erasing view cannot. The transferable ingredient is the span/projection of control-relevant likelihood contrasts and its information cost, not the particular parity coordinates. No real measurement, conforming engineering channel, validation beyond the frozen drift class, or global novelty is asserted.
