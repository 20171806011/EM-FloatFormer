# R39: Exact price of early calendar knowledge

## Model and result

One actual release A lies in {L,…,2L−1}. Before it one new payload X_i in F_Q commits per tick. At release recover the last L records exactly with trusted values for all but at most r erased entries (1≤r≤L, Q≥L; r=1 parity works over any field). Older inputs cannot be reread or hidden in a cache; scored timing and date metadata do not carry payload. R38's support-tree and same-tick commit-before-release semantics apply.

A noiseless hint about A supplied before the first payload is available to both recorder and decoder as independently charged control metadata. With at most 2^b hint messages, the exact worst peak payload state in field symbols is

    W*(b) = min(L, r−1 + ceil(L/2^b)).

If the hint instead arrives **after d commits**, exact peak is max(min(d,L), W*(b)). At d=L use commit, disclose, then possible release, so the entire uninformed peak has already been paid. For d>L the disclosure pertains to routes still live; some routes will have released earlier. If disclosed before rather than after the d-th commit, the prior uninformed count is d−1. If the hint itself has to be stored rather than supplied by an external interface at relevant stages, account for that additional space. Field-symbol cost is not bits: fixed binary capacity for W symbols is ceil(W log₂Q). Clock, seed and installed controller description are also separate from payload-state bounds.

Example L=64 and r=4: no hint needs 64 symbols; three early bits reduce peak to 11, but the same bits after 16 commits give peak 16. A full date label after commit 64 still cannot undo the earlier 64-symbol peak. Fully known timing before payload gives r.

## Fixed posterior support and optimal hint geometry

For cell D={a₁<…<aₖ}, define g_j=a_(j+1)−a_j for j<k and g_k=L−(a_k−a₁). The positive circular gaps sum to L. Conditional peak payload state is exactly

    W(D) = Σ_j min(r,g_j).

At the earliest eligible release a₁, before actual release/refusal disclosure, map the latest L arrived positions i to expiry i+L−1. The mapped interval [a₁,a₁+L−1] partitions by last possible deadline into group sizes g_j. Thus R38's exact state requirement gives a lower bound. Before a₁ the arrived expiry interval is a prefix of this one. At subsequent eligible boundaries moving ahead by Δ drops the earliest group of size Δ and grows the final group by Δ; the width loss is min(r,Δ) and tail gain no greater than min(r,Δ). Width at intermediate ticks is bounded by the next eligible boundary because the live expiry interval there is just a shorter prefix. Hence the lower is the peak and the R38 merge-only recorder attains it without retrieving old raw inputs.

With k positive gaps summing to L, transferring one unit from a smaller gap greater than one to a larger gap cannot increase the sum of capped gap sizes (nonincreasing increments of min(r,g)). Put all slack into one gap to show W(D)≥(k−1)+min(r,L−k+1)=min(L,k+r−1). Consecutive dates attain equality. At most 2^b messages implies a cell of at least ceil(L/2^b) dates; balance contiguous cells to attain that largest cardinality, and each cell has optimal geometry. The alphabet-size converse even covers randomized hints: their output supports cover all dates, so some support has at least that many dates, and deterministic balanced cells suffice.

For delayed d≤L, before disclosure there is a node where all d arrived positions have distinct possible last dates i+L−1 and full support, so width ≥d. Each possible hint cell can still reach its own earliest boundary a₁≥L and its required peak W(D). At disclosure merge/drop under R38 without copying all inputs, so the max of these two bounds suffices. For d>L, the unintervened node at tick L already required L and a full ring suffices. This is timing information about an exogenous window, not a description of X.

## Noisy prepaid hint attempts

For observed discrete transcript h, let D_h be its positive-probability date support, including observed flags, publicly known questions and any independent public control coins. Its exact conditional zero-error peak is W(D_h). Hard worst installed capacity is the maximum of this over supported transcripts, not its expectation.

**Binary flips, zero-error negative result.** Each paid pre-payload binary query can be any true yes/no predicate of A, selected adaptively from past answers. If its response is independently flipped with probability 0<p<1 (including the informative regime p<1/2), all finite prescribed response paths have positive probability for every date. Adaptive query and stopping rules do not change this: conditional on a realized history the next selected question is the same, and both answers still have positive probability. Thus no finite adaptive transcript lowers exact zero-error state width below L, despite potentially useful probability concentration. This is not a limitation on allowing recovery error or infinite sequences.

**Known hint erasures, exact expected zero-error resource.** Take r=1, L=2^m equiprobable dates, and b fixed paid attempts before all payload, each with an independent known erasure flag of probability p. Delivered bits are true; questions may adapt to prior answers and flags. If p>0 the all-erased transcript exists, so hard capacity remains L. But the optimal *expected per-transcript zero-error peak payload resource* is exactly

    L E[2^(-min(N,m))], N ~ Binomial(b,1−p).

After fixing a flag pattern with N successes and any known query coins, adaptive answers partition the L dates into ≤2^N nonempty transcript cells. Under the uniform date law, expected cell size is sum |D_j|²/L, at least L/min(L,2^N) by Cauchy. For r=1 the cell's required peak equals this size. Achieve equal splits by querying the chronological binary date digits in order, retrying the same digit after erasure until it arrives, and spend any unused attempts as dummy queries after knowing the full date. Every fixed flag pattern attains the lower, so the expectation is exact; for b≤m it simplifies to L((1+p)/2)^b. This measures variable payload space used on observed routes, not physical hard provisioning and not expected recovery quality: every actual supported recovered window has zero error. Attempts cost even when erased; unbounded free retry is not permitted. Hint-channel erasures before the stream are separate from the r payload erasures at release.

## Replay
Run python3 audit.py and compare to audit.json. A finite exhaustive check uses deadline groups directly for all cells with L≤8, enumerates all partitions for L≤6 for the cardinality optimum and delayed peak, and checks exact rational noisy hint fixtures. This is synthetic combinatorics only, not real measurement or model training.
