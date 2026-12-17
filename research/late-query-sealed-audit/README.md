# Sample budget for a sealed late-query audit

A system first records each fresh signal into the same fixed cache interface. A sealed evaluator then assigns one query per independent record and observes one binary error indicator. The question here is not mean accuracy: how many independent records are needed to rule out one weak query among K? In this controlled family the answer is of order K log(K)/δ², not just K/δ². This is a sampling result, not a memory lower bound or evidence of an RF model's performance.

## Sealed sampling model

Take K≥2, N independent records, and one query J per record, randomized independently of its signal/cache/seed with fixed known propensities p_j. No seed or cache is disclosed to the component assigning J. Under P₀, all conditional errors are Bernoulli(1/2). Under P_j only query j's error changes to Bernoulli(1/2+δ), 0<δ≤1/2. The score input for this test is just the N pairs (J, error), not raw recordings, predictions for every question, common session-level outcomes, or a log of cache-dependent query choices. Those are different observation models.

## Exact lower certificate

For mixture Q over any nonempty subset S of M alternatives with uniform hidden j, one has

    chi²(Q || P₀^N) = sum_{j in S} [(1+4δ² p_j)^N−1]/M².

Indeed, the single-observation likelihood factor for alternative j, when its question is used, is 1+2δ for an error and 1−2δ otherwise. It is 1 on other questions. Its product moment with another alternative is 1 for distinct labels (at most one factor differs from 1 and its signed change has mean zero). The equal-label moment is 1+4δ²p_j. Independence raises each product moment to power N. Expanding the square of the mixture gives the identity. This argument includes randomized tests.

If false-positive probability is ≤α and every j has false-negative probability ≤β, write g=1−α−β>0. The difference in rejection rates between Q and P₀^N is at least g, so total variation is at least g. Cauchy–Schwarz bounds it above by one half of the square root of chi². With uniform questions, necessarily

    N ≥ log(1+4 K g²) / log(1+4δ²/K).

For nonuniform questions use the M least likely labels; if p_(M)>0 is the largest of their propensities, necessarily N≥log(1+4Mg²)/log(1+4δ²p_(M)), for every M. If p_j=0, that alternative is identical to the null in the observation model. Uniform assignment maximizes coverage, and concentrating a random policy on easier or more common questions need not support a uniform reliability claim.

## Matching order with one randomized question per record

For each label j with nonzero count m, compare its error mean to 1/2+δ/2; reject if any reaches the threshold. An empty label never triggers. Conditional on the assigned labels, Hoeffding gives ≤exp(−mδ²/2) per tested label under the null or for missing the one bad label. The same bound is valid (though vacuous) if m=0. Integrating a binomial count gives (1−p_j+p_j exp(−δ²/2))^N for each probability. With uniform assignment the false-positive bound is K times that factor, and the worst false-negative bound is the factor. Thus for constant α and β the upper and lower orders match. A clean alternative design, if assignments may be stratified after cache creation, is m independent records per query: the elementary sufficient budget is then K ceil(2 log(max(K/α,1/β))/δ²). Do not infer that this lower certificate covers arbitrary active or stratified assignments; the exact chi² formula above is for fixed i.i.d. propensities.

For example, K=20, δ=0.10 and α=β=0.10 require at least 1,980 independent records under the lower bound (see replay for the exact calculated budget). The number is a necessary budget in this artificial family, not a proposed universal target. The unit is the independent record or session specified by the protocol. Multiple windows from a common unmodeled session cannot simply be counted as independent.

## Reproduce and apply

Use the test as a negative control: fix error threshold, detectable gap, and query weights in advance; assign after encoding independently of cache, seeds and metadata; keep whole acquisition sessions disjoint; publish per-label counts and worst-query metric separately from the adaptively selected score. A bad score detects a weak query in this model, not the cause (encoder, decoder, side observation, or reference may be at fault).

Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: run `bash reproduce.sh` (optional LEAN_BIN and LEAN_PATH). Five kernel declarations cover the signed moments, mixture arithmetic and testing inequality reduction. The probability bridge and independent-sample concentration are written, not end-to-end Lean. Python enumerates entire transcript spaces with exact rational laws for small unequal and uniform designs. See [Hoeffding's original bounded-sum inequality](https://doi.org/10.1080/01621459.1963.10500830). No priority claim about the standard testing method.
