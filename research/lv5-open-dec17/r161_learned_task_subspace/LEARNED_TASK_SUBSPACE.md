# Learning a future task subspace, without seeing the future request (R161)

A small number of trusted historical labels can justify a much smaller low-read archive, but under a strong conditional service requirement even the last missing rank direction can block that switch. The key is not identifying every conceivable deployment law: it is identifying which law is actually stable between qualification and deployment.

## Contract

The static law is a fixed unknown r-dimensional subspace S of the d-dimensional binary direction space, 1≤r<d. Qualification independently samples N trusted directions uniformly from S; duplicates and zero are possible and paid. The record (X,U) is independent fair bits; the future named direction a is conditionally independent of qualification, uniform from the same S. The late decoder receives a exactly, and wants X XOR a·U using ≤q addressed one-bit archive reads; the early raw encoder receives no future direction. The qualification state is a separate, authorized installed basis, shared by the early and late codec, with at most dr basis bits plus rank/format bookkeeping; storing, transmitting and protecting it are not free. There are no extra unlogged payload bits, resets, or raw rewind. Qualification labels cost d bits entering the controller per attempt; incremental elimination can use one extra d-bit input vector and straightforward O(Ndr) bit operations. Under the adaptive read contract, controller computation has no access to synthetic raw beyond authorized archive bits.

## Rank acquisition

Let H be the span of the labelled directions, k its rank. Under the invariant prior (uniform S among r-spaces), every compatible S containing H has the same likelihood, since every ordered label list in S has mass 2^(-rN). The number of compatible completions is the number of (r−k)-spaces in the quotient of dimension d−k. This number is the binary Gaussian binomial, by counting ordered independent bases of the quotient and dividing by the number of bases per subspace. The conditional best exact guess succeeds with probability its reciprocal. Under the prior a deterministic maximum-posterior guess suffices; uniformly randomizing over completions gives the same minimax unconditional success for fixed S by invariance of the uniform sampling and all-space symmetry. A guessed completion is not a certainty certificate. Only full observed rank certifies membership of the whole S without further assumptions. For k<r<d at least two completions remain.

The probability of exact **certified** readiness is zero when N<r, and otherwise the product over i=0,…,r−1 of (1−2^(i−N)): write independent samples as N columns in any coordinates of S. The r rows are independent fair N-bit strings, so as each row is revealed its span test succeeds with the displayed factor. The failure probability is between 2^(r−1−N) and (2^r−1)·2^(−N) by hazard and union bounds. Thus r+log₂(1/δ), to within an additive absolute constant and rounding, trusted labels suffice and are needed to have a logically certified rank-r installation with probability 1−δ in this model (constant small δ; no claim this samples a rare direction drawn from a nonuniform support).

## Exact posterior and archive threshold

For a fixed transcript with rank k, the posterior future distribution is uniform on H with total mass p=2^(k−r), and uniform on its complement with mass 1−p. Indeed each compatible S gives H exactly that mass; the group of ambient linear bijections fixing H pointwise acts transitively outside H. This also supplies a minimax upper for every fixed compatible S: each has the same p, and the fallback below is pointwise exact or guesses without bias outside H.

Write D(B,q)=sum_{j≤min(B,q)} binom(B,j). Apply R160's depth-degree and Bessel argument to each stratum and Cauchy to the average correlation in that stratum. For a given installed archive/controller, including randomized ones independent of raw, the conditional prior-average bias cannot exceed
\[
p\min(1,\sqrt{D/2^k})+
(1-p)\min(1,\sqrt{D/(2^d-2^k)}).
\]
This is also a lower bound on resources for guaranteeing bias at least rho=1−2ε for **every fixed S compatible with the observed transcript**, since the adversarial minimum cannot exceed that posterior mean. The formula is a necessary condition, not a claim of exact intermediate finite optimum. The encoder may be redesigned on the entire qualified transcript; the proof fixes the transcript, and that information is independent of the raw score words.

- **Known-span service:** If p≥rho, compile the H coordinates as in R160, answer exactly on H, guess with a fair independent bit outside. All compatible S then have the same correctness (1+p)/2. Any scheme requires D≥rho²·2^k because the outside denominator is also ≥2^k. With the explicit q-dependent R160 bounds, this gives exact order Θ_epsilon(q_H·2^(k/q_H)) at q_H=min(q,k+1). At full rank p=1 this applies to every supported direction, without a fallback guess.
- **Strict conditional service:** If rho>p, at least D≥(2^d−2^k)((rho−p)/(1−p))². For any fixed ε<1/4 every unresolved k<r has p≤1/2 and hence a margin bounded below independently of d,r. The required width for every unresolved transcript has exact *ambient order* Θ_epsilon(q_D·2^(d/q_D)), q_D=min(q,d+1), attainable by the ambient split table. Optional safe abstention instead of an incorrect answer is a different product contract: an unresolved certificate can return NO COVERAGE without pretending to serve the strict risk. Costs of the fallback and the shared installed labels/basis should be reported separately. If the application permits averaging risk over qualification rather than conditioning on each released profile, this unresolved-branch memory result need not apply.

For example d=8,r=3,k=2 at ε=1/8,q=2, the off-span term alone requires D≥63, hence B≥11, versus an ambient split upper 32. At full rank a balanced split upper uses six payload bits. The basis itself can cost 24 separate bits; the exponential payoff concerns applying the basis to many independently encoded payloads, not a claim that a single record always pays back its installation cost.

## Identical qualification, invalid transport

In the negative control keep the exact same qualified S and label log. At first deployment switch to a freshly drawn independent invariant r-space for each root, then draw a uniform direction in it. Every one-label marginal averaged over invariant S is exactly identical under the stable and resetting laws. Every qualification-log event (not just one-label marginals) is matched, so no amount of historical qualification alone detects this post-qualification change. On each independently held-out root after reset, zero direction has probability 2^(-r), while nonzero directions are uniform in the ambient nonzero set. The probability it belongs to a fixed compiled H is
\[
 \eta=2^{-r}+(1-2^{-r})(2^k-1)/(2^d-1).
\]
When k=r the stable law always gives membership. Thus rejecting a relying-on-H certificate after any trusted off-span observation has no false invalidation under the stable contract and false certification exactly eta^J against this declared alternative after J separate independent held-out roots, if all passed is declared certification. Under the reset control an H-only code with fair fallback gives error (1−eta)/2. At d=8,r=k=3, eta=38/255, code error 217/510, and two passed held-out labels under reset have probability (38/255)^2. A control label is an independently paired direction, not an estimated true score, a reused noisy label, or a report of actual hardware. This test rejects the declared reset mechanism but cannot certify arbitrary nonstationary alternatives, especially a change occurring after audit. No signal, physical capture or host run was performed.

## Replay

Run python3 audit.py | cmp - audit.json with Python 3 standard library. Exhaustive finite enumeration checks quotient sizes, posterior histograms and historical readiness. R160 supplies the local-degree bound and explicit split table, while the rank and stability proof here controls **acquisition** of a useful task prior, not a paid reveal of the actual future direction.
