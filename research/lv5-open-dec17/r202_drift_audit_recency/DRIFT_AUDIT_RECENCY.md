# When audit recency defeats front-loading

**结论。** 在 R201 的静态共享规律中，只要付费标签具有相同的独立信息，越早购买越好。真正漂移时，这个排序失效。同样的一次延后真值标注，低置信状态宜立即买，高置信状态可能宜晚一拍。下面给出明确的解析分界，不是从枚举反推的经验规则。

## Contract
Follow R201, *Frozen pilot routing and paid learning from production* (NOISY_ROUTE_FEEDBACK.md), except that the orientation θ_i is a symmetric binary Markov chain: independently at each transition it flips with known probability d∈(0,1/2); put ρ=1−2d. Choose any initial law before the private randomness. Score worst initial orientation, averaged over this stipulated drift, independent roots and random decisions; not worst adversarial drift sequence. Under the symmetric prior, Bayesian policies invariant under simultaneous sign reversal give equal scores in both initial orientations, hence sharp minimax.

On each scored root the source X_i is an independent fair bit, not retained at all. One paid route choice u_i returns Y_i=X_i XOR u_i XOR θ_i XOR W_i, W_i iid BSC(p) noise, 0<p<1/2, with s=1−2p. Ordinary receipts are fair conditionally on all states, noise and previous transcripts since X_i is fresh; a receipt can serve as a private coin, not orientation evidence. The controller must commit its prediction before requesting a separate adjudication revealing X_i from the genuine same root. Such a purchase learns the noisy orientation sample S_i=X_i XOR u_i XOR Y_i (after score). No free feedback, requery, raw read, rollback, outcome-derived repeat clock, or advance notice of a state change. We allow purchasing after seeing the receipt or its committed answer, which supplies no extra orientation evidence. A wrong-root adjudication independently samples a fair payload and is uninformative even given the current ordinary receipt.

Both schedules pay the same experiment counts in the strict witness: two paid independently noisy pilot votes about the *same initial orientation* (before drift clock starts), three ordinary receipts with one-bit route identifiers, and exactly one charged matched truth ticket after scoring; authenticated joins and physical identification of that source are separate prerequisites. Pilot and production noise are independent and transportably calibrated; a common-flip repeated pilot would not give the two-vote posterior used here. A predetermined placement cannot depend on pilot outcomes; a flexible placement can. Clock ordinal and audit budget flag are not free data state. At the three-root horizon one can install the distinct posterior states and lookups, with the two pilot arrivals needing one temporary vote bit and the two-bit capped count, time ordinal and one-use audit flag explicitly distinct. No controller-memory minimum is claimed.

## Exact finite policy and analytic threshold
Let z=E[(-1)^θ_i | history] and x=|z|. Before a purchase, minimum error on the current score is (1−s x)/2. Without a matched label the next posterior mean is ρz. Seeing a matched orientation sign y∈{−1,1} with probability (1+szy)/2 changes the mean to (z+sy)/(1+szy), which is then multiplied by ρ. Thus the expected absolute confidence after seeing a label **before drift** is max(x,s): sum the absolute numerators and divide by two. A matched sample may sometimes lower confidence in a particular history but not in the preceding posterior expectation.

For a finite horizon t and h remaining purchases, let V_t(z,h) be optimal expected total absolute confidence on the scored roots. V_0=0. Add |z| to the greater of the no-purchase continuation V_(t−1)(ρz,h) and, if h>0, the average of V_(t−1)(ρ(z+sy)/(1+szy),h−1) weighted by (1+szy)/2. Reporting time is already after score, so the current |z| is outside the maximization; a purchase after the last score cannot help. This posterior recursion accounts for arbitrary history-based purchasing under the same hard cap and known kernel, since transition and report probabilities depend on the past only through z and remaining budget.

There is a closed, informative decision boundary for t=3,h=1. Ignore the common current x. Audit this root or wait one:
  early future confidence = (ρ+ρ²)max(x,s),
  late future confidence  = ρx + ρ max(ρx,s).
Subtract late from early and divide by ρ>0. The result is ρs−x for x≤s, ρx−s for s≤x≤s/ρ, and 0 for x≥s/ρ (restrict to x≤1). Therefore early wins strictly when x<ρs. Waiting wins strictly when ρs<x<s/ρ. The other cases tie, including x=ρs. Under no drift, ρ=1 recovers the R201 frontload ordering. This is a decision threshold about the recency of information, not about a change in the quality or number of labels.

With two independent pilot votes of strength s about the initial orientation, disagreement gives x=0; agreement gives x_hi=2s/(1+s²) with probability q=(1+s²)/2. Since x_hi>s, waiting then wins strictly just when ρ<q. The disagreement branch strictly prefers immediate purchase. Therefore the optimal flexible placement strictly beats both fixed placements **exactly** for 0<ρ<(1+s²)/2, 0<s<1, in this pilot design; at and above threshold the fixed immediate placement ties flexible. Any randomized selection of a placement independent of pilot outcomes is a convex combination of fixed scores. A choice to wait until the last postscore window has no benefit.

## Exact replay
At p=d=1/4 (s=ρ=1/2) on three roots:

| Placement at the same one-label cap | First-root error | Pooled / worst-initial-law error |
|---|---:|---:|
| Flexible: disagreement buy after 1; agreement after 2 | 3/8 | 317/768 |
| Fixed frontload, after 1 | 3/8 | 319/768 |
| Fixed later, after 2 | 3/8 | 5/12 |
| Last tick only, no purchase, or matched-marginal wrong-root truth | 3/8 | 41/96 |

In the agreement branch alone, waiting improves over front-loading; the ordering reverses in the disagreement branch even though the hardware-like interface and total approved labels are unchanged. A policy which is allowed to observe or derive X_i *before* committing the current prediction would have a different reward and could not be compared using these rows.

Run `python3 audit.py | cmp - audit.json`. A direct hidden-state tape replay independently scores both initial orientations and the three purchase timings plus flexible control; a posterior Bellman computation tests the strict analytic boundary across 20 exact rational pairs. Current-word risk averages only the declared fresh observation coin, not the hidden transfer effects. No real signal, device, native model or public experiment performed. This is a scoped switching counterexample to uncritical label frontloading, not a theorem about arbitrary nonstationarity, experimental action menus or unknown drift estimation.
