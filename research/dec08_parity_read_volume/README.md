# How many cache bits can k late reads replace?

A deterministic encoder sees an arbitrary n-bit state, stores b bits, and then receives an arbitrary parity-query mask. An old copy of the state remains externally available for at most k named raw-coordinate reads. Each read can depend on the query, cache and earlier answers. Worst-case exact answers; the raw source, program, and computation are not included in the b-bit cache.

Write V(n,k)=Σ(j=0…k) binom(n,j), for 0≤k≤n. Then **even adaptive reads with an arbitrary nonlinear encoder cannot save more than floor(log₂ V(n,k)) cache bits.** A simple nonadaptive, query-dependent algorithm comes within O(k) bits. For fixed k the saving is k log₂ n + O_k(1), so adapting the second and later reads to the data cannot improve its leading coefficient in this model. This extends the [one-read calculation](https://github.com/20171806011/EM-FloatFormer/blob/8725b7d50b084e950d91bafeb8538b26a3595959/research/dec08_one_read_parity/README.md) for **all** parities; we do not extend its pair-only equivalence to k>1.

## Why the radius-k volume bounds arbitrary cache fibers

Fix one cache message and let S be its nonempty set of possible states. For each query, its decoder inside this fiber is a depth-k binary tree. For a leaf, multiply the literals on its path: each literal is an x_i or 1−x_i. The indicator of an output of 1 is the sum of the accepting leaf products, since exactly one path is followed. This gives a multilinear polynomial on the Boolean cube of degree at most k after expanding and replacing repeated x_i^a by x_i. This is the standard decision-tree degree argument; see [Nisan and Szegedy (1994)](https://web.vu.lt/mif/s.jukna/boolean/Nisan-Szegedy.pdf). It applies even to trees arbitrarily completed outside S. Lean checks the accepting-path decomposition and length bound.

For parity q, its sign function (-1)^(q·x) is one minus twice the Boolean parity value. Therefore **all** parity signs restricted to S lie in the real span of the V(n,k) low-degree monomials restricted to S. But they also span every real function on S: for any y in S, the sum 2^(−n) Σ_q (-1)^(q·y)(-1)^(q·x) is 1 at y and 0 at any other x, by pairing terms along any coordinate where x and y differ. Thus |S|≤V(n,k). Counting fibers gives 2^n≤2^b V(n,k), equivalent to b≥n−floor(log₂ V(n,k)).

This proof uses a span of restrictions in each cache fiber, not the existence of a linear code or coherent choices of read addresses between different queries. By contrast, if the *entire read policy* must be independent of the query (but may depend on the cache and earlier reads), all parity answers identify x. Each fiber can then have at most one state per tree leaf, at most 2^k states. Storing n−k raw bits and reading the remaining k matches that bound.

## Nonadaptive upper bound and exact points

Split the n coordinates into k balanced blocks of lengths m_i, for k≥1. In each block use the one-read construction with all nonzero column labels in dimension d_i=floor(log₂(m_i+1)), additional columns zero, and cache dot products against a basis of the check matrix kernel. Given q, compute the syndromes on its blocks, select all the coordinates to be read before looking at any returned bit, and XOR the block answers. Cache n−Σ_i d_i and use at most k reads.

For 1≤k≤n, each d_i≥log₂(n/k)−1. Evaluating the binomial expansion at t=k/n gives V(n,k)t^k≤(1+t)^n≤e^k. Thus the gap between this upper construction and the lower bound is at most k(1+log₂ e) bits. For k=0, storing all n bits is exact.

- For two reads and n=2^m−1 (m≥2), split into lengths 2^(m−1)−1 and 2^(m−1). They save 2m−2 bits, precisely floor(log₂ V(n,2)) because V(n,2)=(n²+n+2)/2 lies in [2^(2m−2),2^(2m−1)). At n=7, 15, 31, the optimal caches are 3, 9, 23 bits, versus 5, 13, 29 if the read policy cannot see the question.
- For odd n=2k+1≥3, V(n,k)=2^(n−1). Store the all-coordinate parity. Either the requested mask or its complement has size at most k; read that side and XOR the cache bit if necessary. The optimum is exactly one bit.

## Where the volume bound stops answering the question: n=8, k=2

The general lower bound is 3 cache bits (V=37), and balanced blocks achieve 4. **Four is optimal for linear caches, even with adaptive reads.** The general nonlinear optimum here is left in {3,4}.

For a linear cache let C be the row space of cached parity masks. Follow any reachable leaf within a fixed cache fiber on query q. For any difference vector that preserves both the cache and all coordinates read along that path, the answer cannot change. Consequently q lies in C plus the span of at most two coordinate masks from that path. Conversely this condition suffices nonadaptively, by combining cached parities and the corresponding coordinates. In the quotient F₂^8/C a rank-three cache would require eight column labels to cover F₂^5 by sums of zero, one or two labels.

Any covering labels span, so relabel a basis as 1,2,4,8,16. Zero or repeated extra labels can be replaced with unused nonzero labels while retaining every previously available sum. This leaves 2,600 triples of distinct additional labels, up to permutation, with no need for a symmetry heuristic. The Lean kernel check rules out complete coverage for all; the independent Python enumeration finds at most 29 of 32. More efficient readers or another initialization do not repair this rank-three linear obstruction. It is not a proof that nonlinear caches are impossible.

## Reproduce and interpret

- `lean --trust=0 -DwarningAsError=true MultiRead.lean` with Lean 4.19.0. The kernel checks general decision-tree path decomposition, path length, finite two-read volume examples, and the finite normalized linear no-cover test plus a witness covering 29 syndromes. Axioms in the output are only `propext` and `Quot.sound`. The vector-space spanning and dimension argument, the quotient reduction, and the arbitrary-n constructions/inequalities are written proofs outside the Lean file.
- `python audit.py > rerun.json && cmp audit.json rerun.json` uses Python 3.12 with no dependencies. The replay examines all 65,808 nonempty cells across n=1…4 over allowed depths via exact decision-tree recursion; checks 2,600 length-eight label triples separately and 207,664 query-mask cases for the two constructions. Two runs had identical output.
- This is an exact binary abstraction, not a continuous A2 bound, a noisy sensing model, a hardware result, or a claim that adaptivity never helps for other query families.
