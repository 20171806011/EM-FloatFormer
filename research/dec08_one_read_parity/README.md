# One saved observation can replace log-many cache bits, but only if the question picks it

**Exact benchmark.** An encoder sees an arbitrary n-bit state, writes b fixed-length bits, then loses direct access to the state. Later a query is revealed. The decoder may read at most one named raw coordinate of the same state, for free in the cache accounting. Both the cache value and late query may select that coordinate; zero error, worst case, deterministic, arbitrary computation. To answer **every pair XOR**, or **every subset XOR**, the optimal cache is the same:

```text
b = n − floor(log₂(n+1)).
```

If the one coordinate must be picked before seeing the question, even if it depends on the cache message, both families instead cost n−1 bits for n≥2. For seven old bits the comparison is four cached bits versus six. This is not a stockpile of extra physical evidence: it is exactly one raw read in both cases. The addressing dependence on the late question is the difference. The raw source must remain externally accessible; counting all stored bits including that source, execution cost, noisy measurements, or randomized error would be a different problem.

## Lower bound: why even just pairs already force all parities

Work inside any nonempty cache fiber S and choose x₀ in S. For each coordinate i form a Boolean function u_i(x)=x_i XOR (x₀)_i over x in S. These functions ignore the choice of constant offset. A Boolean decoder that sees just coordinate k is constant, identity, or complement; after normalizing at x₀ its restriction is therefore 0 or u_k. The same statement holds when no coordinate is read.

The normalized pair query i,j is u_i+u_j, with pointwise addition over F₂. Thus U={0,u₁,…,u_n} is closed under addition: pairs are exactly the only nontrivial closure check, repeated i gives zero, and zero changes nothing. Every normalized parity is consequently one available read or zero. This is not limited to linear encoders or linear fibers. Lean checks the closure, the resulting implication, and how to recover the original answer by a fixed flip.

For the cache size, U is a vector space, so its size is 2^d≤n+1. Choose a basis u′₁,…,u′_d. The evaluations x↦(u′₁(x),…,u′_d(x)) are injective on S: matching these evaluations matches every u_i and hence every x_i. Thus each message covers at most 2^d≤2^floor(log₂(n+1)) states, and covering all 2^n states requires at least n−floor(log₂(n+1)) cache bits.

## Matching construction: turn the parity-check matrix around

Set d=floor(log₂(n+1)). Assign to the first 2^d−1 coordinates the distinct nonzero F₂^d column labels 1,…,2^d−1 in binary; assign remaining coordinates label zero. Let H map a query mask to the XOR sum of its selected labels. The basis-vector labels ensure that H is onto. Cache dot products of the state with a fixed basis of ker H; its dimension is n−d. This uses the classical [Hamming parity-check construction](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x), but the syndrome here is taken on the late **query mask**, not on a noisy stored word.

For any query q, if Hq=0 use no raw read. Otherwise select the coordinate i with label Hq, so q+e_i lies in ker H. Combine the appropriate cached dot products to answer q+e_i, then XOR the bit read from i. The syndrome has picked the only raw coordinate needed for this construction. There is no novelty claim about the classical code.

## Why the read cannot be picked early at the same cache cost

Fix a cache fiber and a coordinate chosen without the question. Two states with the same read value must agree on every required answer. For all parities these states are equal, so the fiber contains at most two states. For just the pair family their XOR difference must be constant across coordinates, so unequal states with the same read value would have to be complements, which is impossible on the selected coordinate. Thus there are at most two states. If a fiber instead uses no read, the same pair argument allows at most one complement pair, also at most two states. Storing n−1 raw bits and always selecting the omitted coordinate attains the bound.

## Verification and limits

- Lean 4.19.0, `lean --trust=0 -DwarningAsError=true OneRead.lean`: thirteen declarations audited; only `propext` and `Quot.sound` in the axiom output. Generic pair-to-all and Boolean decoder recovery, the finite n=3 cell-size bound, and n=7 mask coverage/kernel size are kernel checked. The generic basis/cardinality arguments, arbitrary-n syndrome construction, and early-read lower bound above are written proofs, not formalized here.
- `python audit.py > rerun.json && cmp audit.json rerun.json`: 65,809 nonempty fibers exhaustively checked for n≤4; all 65,535 query masks across n=0,…,15 checked for the construction; another 54,613 state/query pairs checked in the executable decoder. Two byte-identical runs. No RF, latency, or energy claim.
