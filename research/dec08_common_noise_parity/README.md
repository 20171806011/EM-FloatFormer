# Same marginal noise, opposite cache requirement

**Six old bits, at most two noisy reads, any late XOR query.** With independent 10% flips, guaranteeing less than 10% error for every state and query requires retaining all **six** bits. With a flip shared by the two readings, each individual reading still has 10% error, but **two** cached bits suffice for zero error and are optimal for that zero-error requirement. The useful resource is a pairwise contrast that is invariant to the shared flip, not cleaner marginal observations.

Model: the encoder sees the exact n-bit state and writes a deterministic, fixed-length cache before receiving the query. A read selects one coordinate of a retained external copy, then returns the bit XOR a noise bit. The decoder may use private coins and select the second coordinate from the previous response; the cache excludes the external copy and all costs of amplifying/repeating the read. Noise laws are assumed known and independent of the state. The criterion is worst-case error over state and late query, averaging the channel and decoder randomness. This is a new noise assumption on the [noiseless late-parity benchmark](https://github.com/20171806011/EM-FloatFormer/blob/97bcd6dfe0c239fcc3e66b6762957433afa8cba3/research/dec08_parity_read_volume/README.md), not a continuous A2 theorem.

## Independent noise: no compression below the single-read error

Let the two read errors be IID Bernoulli(p), 0<p≤1/2, even if the same coordinate is reread. A noninjective cache has two states x⁰,x¹ with the same message and a query that separates them. Use the equal prior on these states. The transcript of any allowed policy can be simulated from two direct IID noisy readings of the binary hypothesis B selecting xᴮ:

- At a coordinate where the two states differ, take the noisy hypothesis bit for that step and flip it by the known x⁰ value.
- At an equal coordinate, discard the corresponding noisy hypothesis bit and instead synthesize the fixed coordinate with fresh independent error.

Select the coordinates using the simulated observations, just as the original policy would. This is direct statistical simulation in the sense of [Blackwell's comparison of experiments](https://doi.org/10.1214/aoms/1177729032). Under equal priors, even two direct IID BSC readings have optimal error p: matching observations yield the majority; ties are uninformative. Explicitly, the average error is p²+p(1−p)=p. A worst-case error below p is therefore impossible for any noninjective deterministic cache, even with randomized and adaptive decoding. Storing the entire state attains zero. At the threshold p, storing n−1 raw bits and reading the one missing coordinate gives an immediate saving. With any finite number of IID reads and p>0, true zero error still forces injectivity, because every finite observation path has positive probability under both states.

## Shared noise: two readings become a relative measurement

Both observations are x_i XOR E with the very same hidden E, with 0<P(E=1)<1. Their XOR cancels E exactly. For n=6, assign the coordinate labels 0, 1, 2, 4, 8, 15 in F₂⁴. Each of the 15 unordered pairs sums to a different nonzero syndrome: the 5 pairs with zero give weights 1 or 4, 6 pairs of basis vectors give weight 2, and 4 pairs of basis vectors with 15 give weight 3. Cache the first coordinate (label zero) and the parity of the other five; these are a basis for the two-dimensional mask kernel.

For a requested mask, XOR its coordinate labels. If the syndrome is zero, use the cached parity basis. Otherwise read the pair with that syndrome and cancel the shared error. The query mask XOR the pair mask has syndrome zero, so combining its cached answer with the read contrast gives the target. Pair selection needs no adaptation to the noisy first value.

**Optimality among arbitrary deterministic caches.** For zero error we can fix the decoder coins: finitely many state/query/positive-probability noise cases allow a seed that works for all of them. On a cache fiber and query the first address i is fixed. Every state admits the shared noise choice E=x_i, forcing the observed first bit to 0. The second address on that branch is fixed, and its output under that noise choice is exactly x_j XOR x_i. Therefore a zero-error, two-read policy can only express a constant or one such contrast, possibly complemented, *inside that fiber*. A zero/one-read branch only permits a constant under the same argument.

Pick a reference state in the fiber. Normalize each parity's restriction by removing its value at the reference. These normalized functions form an F₂ vector space and separate the states, because the family includes single-coordinate queries. There are at most 1+binom(n,2) of them: zero or one normalized unordered contrast. If the space has dimension d, basis evaluations inject the fiber into 2^d possible tuples, with 2^d≤1+binom(n,2). Thus the cache requires at least n−floor(log₂(1+binom(n,2))) bits; for n=6 that is two. The general lower bound does not assert an attaining label set at other lengths.

## Imperfect common noise

The same two-bit construction has worst-case error P(E₁≠E₂) when the joint law is address-independent; zero-syndrome queries still have zero error. With marginal p=10%, an illustrative 80% shared/20% IID mixture yields only **3.6%** contrast error. In that mixture all noise pairs have positive probability, so this construction is not exact, and full support again rules out noninjective exact caches. Measuring marginal error alone cannot tell these cases apart; measuring paired disagreement can. These are analytical examples, not RF measurements or a general assertion that correlated noise helps.

## Verification

- `lean --trust=0 -DwarningAsError=true CommonNoise.lean`, Lean 4.19.0: ten declarations with only standard `propext` / `Quot.sound` in the printed axioms. Kernel checked the shared flip cancellation and forced route, fixed-output path for arbitrary independent flips, the integer likelihood calculation, and all six-coordinate syndrome corrections and kernel cardinality. The probability simulation, cardinality argument, upper construction interpretation and mixture analysis are written proofs, not end-to-end formal Lean theorems.
- `python audit.py > rerun.json && cmp audit.json rerun.json` (Python 3.12, standard library). All 8,192 six-bit state/query/shared-flip combinations, 1,240 exact adaptive binary-testing DP cases across widths up to four, and three rational noise laws. Repeated runs were byte identical.
