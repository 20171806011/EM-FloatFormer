# Adapting future blind query assignments removes a logarithmic sample penalty

Use the same controlled setting as the [sealed fixed-i.i.d.-query audit](https://github.com/20171806011/EM-FloatFormer/commit/762a7eb605ee6b4eec481058c64869bb20522d5d): one query and one binary error per independent new record, all queries have error probability 1/2 under the null, and exactly one unknown query has error probability 1/2+δ under the alternative. Change the assignment rule only: the next label may depend on previous error observations, but **not** on the current record, cache or seed. The cache and decoder are frozen. Under independent draws with these conditional laws, the sample order for constant type-I/type-II limits α and β with α+β<1 improves from K log(K)/δ² to **K/δ²**, for 0<δ≤1/4. This is an audit allocation result, not evidence of a model's active sensing ability.

## A bounded-budget construction

Start with K possible labels. Round r starts at 1. If M≥2 labels remain, allocate each

    m_r = ceil((2/δ²) log(3*2^(r+1)/β))

fresh records, rank by empirical error and retain the highest ceil(M/2), with a fixed tie rule. Then use only a separate fresh block on the remaining label; reject if its mean reaches 1/2+δ/2. Take m_confirm = ceil((2/δ²) log(max(1/α,2/β))) fresh records for confirmation. This final block cannot also be used to pick the label.

Conditional on past rounds and continued survival of the bad label, Hoeffding bounds the probability that its empirical error falls below the midpoint by e_r=exp(−m_rδ²/2). Each other label reaches the midpoint with probability at most e_r. The bad label cannot be eliminated if it reaches the midpoint and fewer than ceil(M/2) other labels reach it, regardless of ties. Markov bounds the chance of that many other labels by at most 2e_r, so the conditional elimination chance is ≤3e_r≤β/2^(r+1). Sum over rounds to get at most β/2; confirmation adds at most β/2. Under the null the selected label has an independent fair confirmation block, so the false-positive chance is ≤α without a K multiplier.

The number of retained labels is ceil(K/2^(r−1)), before round r. For nonfinal rounds it is ≤2K/2^(r−1). The m_r grow only linearly with r, so summing the deterministic budget gives O((K(1+log(1/β))+log(1/α))/δ²). This argument is a fixed cap, not just an expectation or an empirical faster stopping claim. Constants are conservative; the asymptotic separation does not automatically make this design smaller at K=20.

## Lower bound against any adaptive policy with the same observations

For H₀ versus alternative j, let T_j be the count assigned to j. The transcript KL (null relative to j) equals E₀[T_j] times kl(Ber(1/2)||Ber(1/2+δ)). Chain rule proves this: the same assignment rule at the same history contributes zero divergence, and only label j differs. Padding early stopping with a null symbol preserves this identity under any finite hard cap; independent policy randomness can be included in the transcript.

If a test has both stated error limits, TV between these worlds is at least g=1−α−β. Pinsker in natural units gives KL≥2g². For δ≤1/4 the binary KL is −log(1−4δ²)/2≤2δ²/(1−4δ²)≤(8/3)δ². Summing E₀[T_j] over j bounds the cap below by (3/4) K g²/δ². Thus adaptivity removes the log K factor in this family but not the linear coverage term.

## Audit implementation notes

The history-based selector must not access current-record fields, model states, references, or future outcomes. Results from earlier independent records are allowed. Freeze the candidate set, thresholds, tie rule, and fresh confirmation rule in advance, and log labels eliminated. Adaptive discovery supports a binary “there exists a weak query” claim in the one-weak-query model; it does not estimate every query's performance or establish across-session generalization. Preserve a separate uniform holdout if those are also objectives. No RF samples were scored.

[Even-Dar et al.](https://jmlr.csail.mit.edu/papers/v7/evendar06a.html) use elimination in best-arm identification, and [Kaufmann et al.](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf) give bandit change-of-measure methods. The argument here applies these standard ideas to the project's sealed one-error interface and explicitly contrasts it with the fixed-i.i.d. audit; no priority claim. Run `bash reproduce.sh` with Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lean checks arithmetic components given their hypotheses, not the probability chain rule, Pinsker, or Hoeffding. The CPU checks the budget and exact rational small-policy fixtures only.
