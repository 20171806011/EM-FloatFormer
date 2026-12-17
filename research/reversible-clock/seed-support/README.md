# An exact resource cost for a seed-blind late-query test

The [finite late-query game](https://github.com/20171806011/EM-FloatFormer/tree/59876fc894ae40dddf4909a5ff59cd19a5e89f7f/research/reversible-clock/selector-order) showed that at most q shared seed outcomes suffice for q fixed questions. Here that bound is tight for every q, even with one cached bit. This supplies a control for a benchmark with a late choice of readout: the shared seed is an actual additional resource, even though it is independent of the signal.

## Theorem

Let X be uniformly random on the n-bit cube, n≥2. The query asks for coordinate j. An encoder writes one bit C before j is chosen. An independent shared seed S is visible to encoder and decoder, not to the chooser, who must choose j without observing the source, cache, or seed. A private stochastic channel conditional on S is allowed. The decoder also learns j, and its optimal expected logarithmic loss in bits is H(X_j|C,S). Then:

1. The minimum worst-query log loss is 1−1/n.
2. Every optimal protocol uses at least n distinct seed outcomes. In fact, for almost every seed the encoder sends a coordinate or its complement with probability one, and the selected coordinate is exactly uniform across seed outcomes. A uniform seed on n coordinates attains the minimum.
3. Without a shared seed, even the best private randomization has strictly higher worst-query log loss, though no uniform size of that gap is claimed here.

Thus a fixed-width stored seed, if supplied that way, needs at least ceil(log₂ n) extra bits; its Shannon entropy is at least log₂ n. This does not claim those bits have to be stored independently at both ends: synchronized external randomness is a different resource contract. No wall-plug energy is inferred.

## Proof

For each seed value s, conditional subadditivity gives

    sum_j I(X_j;C | S=s) ≤ I(X;C | S=s) ≤ H(C | S=s) ≤ 1,

because independence of X and S leaves the coordinates independent and unbiased. After averaging over S, some coordinate has information at most 1/n. Pick a coordinate uniformly using the seed and cache it: each query is exact with probability 1/n and has one bit of uncertainty otherwise.

For equality, all averaged coordinate informations must be 1/n. Hence all inequalities in the displayed chain are equalities for almost every seed (each slack is nonnegative, and its expectation vanishes). The binary cache is therefore unbiased and deterministic given X, and conditional subadditivity has equality, i.e. the coordinates are independent in each cache cell. Since X is uniform and the cache is deterministic, each cell is a uniformly weighted subset of the cube. Independent coordinates imply that its support is a product of coordinate supports; each coordinate is fixed or free. Each cell has half the cube's size, so it fixes precisely one coordinate. Two half-cubes on different coordinates intersect, contradicting disjointness. The cache map is thus a coordinate or its complement. Conditional on such a seed, the information for j is one precisely when it selects j and zero otherwise. All n weights must be 1/n, which proves the seed entropy and support assertions. A single private channel cannot attain equality for n≥2. Its feasible cube of row probabilities is compact and the loss is continuous there, so its achieved minimum is strictly larger.

## Frozen synthetic benchmark and verification

Generate independent balanced Boolean targets before query selection. Commit to the complete query family, input distribution, one-bit cache cap, and who can see S before scoring. Compare a uniform coordinate seed with a zero-shared-seed run using the same target law and budget for C. Score worst-query expected log loss, not aggregate accuracy or only the questions chosen by a seed-aware router. This is a synthetic resource audit, not an RF measurement or a model-performance claim. A realistic signal version would first have to validate independence/balance or model its deviations; otherwise the exact benchmark floor does not transfer.

The CPU replay enumerates every deterministic encoder for n=1…4. It uses integer balance and integer product-of-marginals identities in both cells to check all equality cases, rather than comparing floating entropies. Lean checks five geometric, numerical and cardinality lemmas; the entropy equality and finite probability argument remain written proofs. Run `bash reproduce.sh` inside a mathlib environment; optional LEAN_BIN and LEAN_PATH support a configured toolchain. Used Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The information bound uses the same standard entropy toolkit as [Nayak’s random-access-code lower bound](https://arxiv.org/abs/quant-ph/9904093); here the objective is classical worst-query log loss and the new question is the equality and seed resource audit, not a quantum coding bound or a priority claim.
