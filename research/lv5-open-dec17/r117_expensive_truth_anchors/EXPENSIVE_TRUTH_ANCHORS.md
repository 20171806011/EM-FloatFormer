# R117 — Weak labels can amplify scarce truth, but only if their polarity and dependence are controlled

## Finite rooted model and information target

One root has genuine endpoint truth T∈{−1,+1}, fair; frozen route output P=T X; cheap auxiliary label W=T Z. The noise pair (X,Z) is independent of T but may be correlated. Across **fresh held-out roots** the pairs are iid with one fixed mechanism. The route orientation g and cheap-label orientation h are unknown signs; their magnitudes θ and β are known positive, at most 1/4 (or use fixed positive lower bounds for the constructive tests with appropriate dependence envelope). The family is all joint laws with
```
 E X=gθ,  E Z=hβ,  q=E[XZ],  |q−ghθβ|≤ε .
```
We must decide g with both worst-case errors ≤α≤1/4, not predict consensus. Each of n roots supplies paid cheap P,W; at most k of the same roots can also be anchored by a paid trusted T (all caps hard). A scheduler may buy truth after seeing this root's P,W and all earlier outcomes, without access to hidden future scores. Root IDs prohibit pairing one root's hidden truth to another root's P,W. θ can model a frozen pipeline's endpoint advantage after correcting earlier orientation, e.g. the attenuated true parity signal in R115/R116; ε bounds residual error coupling, not merely the marginal cheap accuracy. An external benchmark cannot assume this bound from pooled agreement alone. Classical annotator-disagreement background: [Dawid and Skene (1979)](https://doi.org/10.2307/2346806); no claim of general self-calibration from this finite model.

## Exact identifiability

Let S=P W=XZ. Marginally P is fair independent of S. Consequently all cheap information is summarized by q, and neither route nor weak-label sign individually can be identified from cheap roots when both are unknown: simultaneous sign reversal of X and Z keeps the entire cheap law. With h known, cheap data determine the sign g precisely in the separated family ε<θβ. If ε≥θβ, one can take q=0 with either route sign even with h known; the cheap law is then exactly identical. A weak responder may be individually positively calibrated and still fail to orient the route if its conditional dependence with route error can be that large. If trusted roots are available, X=P T and Z=W T give both marginal signs; never treat the consensus of P,W as the true endpoint.

## Sharp root-and-anchor frontier (up to constants)

Put γ=(θβ−ε)_+. Under the stated hard n,k caps, constant upper/lower feasibility thresholds for worst-case sign error ≤α are
```
          k θ² + min{ (n−k) γ², k β² }  ≳  log(1/α).
```
More precisely feasibility implies this quantity ≥c log(1/α) and is guaranteed at ≥C log(1/α), with absolute c,C. One can equivalently use n in place of n−k up to absolute factors, since γ≤θβ. Direct anchoring can sometimes be optimal even if weak labels are cheap. When β≫θ and γ is a fixed fraction of θβ, roughly β^−2 log(1/α) trusted anchors can orient a weak assessor, and Θ(γ^−2 log(1/α)) independently scored cheap roots can supply the much weaker route signal. Direct-only needs Θ(θ^−2 log(1/α)) costly trusted checks. If β≲θ, direct verification avoids pointless weak calibration. If γ=0 no number of cheap roots can buy any worst-case reduction in trusted labels at the specified confidence.

**Achieve.** Use a fixed schedule of k paid truth anchors, no adaptive selection needed for order. Hoeffding on X at anchors estimates g when kθ²≥C₀ log(1/α). Otherwise, if both remaining terms are large, estimate h from Z at anchors and gh from the mean of S on independent cheap roots, multiply the two signs. By the correlation envelope the latter mean has correct sign and magnitude ≥γ when γ>0. Two tests plus union bound suffice; X,Z need not be independent *within* a root. This proves the sum-min condition by taking large enough universal constants. Select which branch of the algorithm using stated parameters and budgets, not a best-of inspection of the scored truth.

**Lower, including selectively bought truth.** Use the legitimate four-hypothesis subfamily with joint table
```
 P(X=x,Z=z) = [1 + x gθ + z hβ + x z ghγ]/4.
```
All cells are bounded away from zero; it obeys the correlation envelope. Compare (+,+) with (−,+), then (+,+) with (−,−). The first comparison flips q and costs O(γ²) KL per cheap root; the second leaves cheap law the same. For each already observed s=XZ, the conditional mean of X is (gθ+s hβ)/(1+s q). Buying T is equivalent to observing X given P,W. This Bernoulli parameter is bounded away from 0 and 1 uniformly, and the difference in means for the first comparison is O(θ) for every s (use γ≤θβ); for the second it is O(θ+β). Thus even adaptively selected truth buys have KL cost respectively O(θ²) and O(θ²+β²), uniformly in which observed root was chosen. The likelihood of the decision to buy cancels when conditioned on the same current history and P,W; if a root is not anchored it gives no such contribution. Chain-rule KL gives O(nγ²+kθ²) and O(k(θ²+β²)) respectively. An estimator with both errors ≤α must create ≥c log(1/α) divergence in each comparison by binary data processing. The minimum of these two budgets is kθ²+min(nγ²,kβ²), giving the stated form. This lower bound is immune to postselection on agreement/disagreement of suspect sources. It does not assert identical finite risks for selected and precommitted anchors.

**Sporadic truth.** If instead each chosen truth attempt (≤K≤n) independently returns a trusted T with probability r, otherwise a visible missing flag, with that outcome not known before spending the attempt, replace k by rK up to the same constant-factor confidence frontier, retaining n cheap roots. In the lower each conditional truth contribution is multiplied by r. In the upper attempt on predetermined roots; Chernoff gives enough realized anchors at the required margin and tolerable false-withhold probability. The full procedure may output “insufficient anchors,” counted as non-certification, not an adverse sign finding. If eligibility is observed before spending or depends on latent quality this accounting does not apply; condition the claim on the admitted population or pay extra validation. No arbitrary replay is treated as sporadic independent truth.

## Exact finite benchmark under independent errors

For ε=0 and a fixed allocation, anchor signs X,Z are independent observations with the two stated means, and each nonanchored S has mean ghθβ. Do not also count the derived S on an anchor as a third independent score. Write A=atanh(θ) Σ X(anchor), D=atanh(β) Σ Z(anchor), C=atanh(θβ) Σ S(cheap only). Under the uniform prior on (g,h) the exact log-odds for g are
```
      2 A + log cosh(D+C) − log cosh(D−C).
```
It is the minimax rule with random ties for a fixed schedule, by symmetry of independent sign reversal (and Bayes lower bound). A finite dynamic program over four hypothesis weights using pre-label choice to anchor/not anchor after seeing S yields the adaptive Bayes optimum (uniform symmetry then gives minimax for the chosen four-sign subfamily). This is not a robust finite likelihood model when ε>0; the margin tests above are.

## What this does not certify

A prospectively valid benchmark would freeze the route model before collecting independent truth, choose anchor budgets and eligibility in advance or log exact selection, count all roots and missed labels, and use independently trusted endpoint checks to bound both signs and the allowed residual covariance on the population eventually deployed. Weak labels may be correlated through shared latch, nuisance conditions or reused sources; under a different root distribution valid calibration need not transport. Verify outputs on held-out roots, not on the truth set used to orient or tune the route. No guessed or consensus label should substitute for a repair certificate. This theorem prices a declared error envelope and experiment, not empirical validation of real signals or a native model. No physical, external, or training action occurred.
