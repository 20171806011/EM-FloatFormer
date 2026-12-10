# When sparse events make a joint cache beat random coordinate storage

The [balanced-bit benchmark](https://github.com/20171806011/EM-FloatFormer/tree/4424258a73bb6164735d790bf1d7bdeed8323d55/research/reversible-clock/seed-support) says the exact optimum with one cache bit requires a shared seed selecting a uniform coordinate. Under biased but still independent coordinates this can fail dramatically. Here one deterministic bit answering “did any event happen?” beats every randomized coordinate-selection policy, even when the latter has a free shared seed.

## Sparse independent case

Let X consist of n≥2 independent Bernoulli(p) bits, 0<p<1. Write one cache bit C before a blind chooser decides which coordinate to ask. Score the worst query's expected logarithmic loss in bits; optimal decoding uses the posterior. Shared seeds, if any, are independent of X, visible to encoder and decoder, and hidden from the chooser.

A coordinate policy selects an index with probabilities w_j independent of X and stores that bit (or its complement). Query j's loss is (1−w_j)h₂(p), since a different coordinate is independent. The best coordinate policy uses uniform w_j and has worst loss (1−1/n)h₂(p). Allowing private corruption when reading that selected coordinate cannot improve it, by data processing.

Now store the OR of all inputs. Write q=1−(1−p)^n. When C=0 each target is known to be zero. When C=1 its posterior chance of 1 is p/q. Every query therefore incurs q h₂(p/q)≤q≤np, the last step by the union bound. Since h₂(p)≥p log₂(1/p), for fixed n the joint loss is O(p) while even the optimal coordinate policy costs order p log(1/p). In particular a sufficient strict win is p<2^(−n²/(n−1)); it is not a sharp threshold.

## Exact two-event optimum at p=1/16

The four atom weights are (225,15,15,1) over 256. Enumerate all 16 deterministic maps. In cell c for query j, let a,b be the integer weights of its negative and positive targets. Its contribution to conditional entropy is log₂((a+b)^(a+b)/(a^a b^b))/256, using 0^0=1 for empty factors. For each map multiply these factors over both queries and both cells. Comparing the products exactly ranks the sum of query entropies, without numerical logarithms.

The minimum summed loss is achieved by OR and its complement. OR is symmetric, so its maximum loss equals half the minimum sum. Any channel, including a private stochastic channel conditional on a seed, has sum at least this minimum: decompose it into deterministic maps and use concavity of conditional entropy, then average over the shared seed. Hence no randomized encoder can beat OR on worst query at this point.

* Optimal OR, no seed: (31/256)h₂(16/31) ≈ **0.121003 bits**.
* Optimal coordinate selector, with shared seed: h₂(1/16)/2 ≈ **0.168645 bits**.

## Experimental implication and verification

If some physical events are rare, a one-bit “some event” summary can serve multiple later questions better than storing one randomly selected target. This is a synthetic baseline and a warning against transferring the balanced-source result to rare-event records. It does not establish accuracy gains, independent real-world events, or energy savings.

Run `bash reproduce.sh` in the pinned mathlib environment (Lean 4.36.0, mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; optional LEAN_BIN and LEAN_PATH). Lean checks all deterministic sum comparisons, strict coordinate separation, symmetry, and an algebraic sufficient-win reduction. Shannon-entropy identities and the concavity/random-channel reduction are written proofs, not checked end-to-end. Python independently verifies the exact products including the two minimizing maps; decimals are presentation only. For standard log-loss context see [Courtade and Weissman](https://arxiv.org/abs/1110.3069).
