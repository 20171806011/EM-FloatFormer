# Late parity: how much memory can k coordinate reads replace?

For a source x∈F₂ⁿ, cache b bits first. Then receive any parity query q∈F₂ⁿ, and read up to k original coordinates. The decoder can choose coordinates adaptively after seeing q, and must be correct for every (x,q). Let b*(n,k) be the minimum fixed-length cache, and V(n,k)=Σⱼ₌₀ᵏ binom(n,j). For 1≤k≤n,

> n − floor(log₂ V(n,k)) ≤ b*(n,k) ≤ n − k floor(log₂(floor(n/k)+1)).

The lower bound includes arbitrary nonlinear caches and adaptive readers; the upper uses a linear cache and addresses fixed after the query, before any read result. Consequently, the number of cache bits saved is **k log₂(n/k) + O(k)**, with absolute gap ≤ (1+log₂e)k between the corresponding real savings bounds. In particular the coefficient is one in the sparse-read regime k=o(n), if k≥1. For n=1,023 and k=16, the rigorous interval is 908–927 bits; if the reads must finish before the query, the optimum is 1,007 bits. This quantifies the value of knowing *which* question the observations will answer. It does not prove that full adaptivity never helps at finer orders.

## Lower: span of Boolean polynomials on a message fiber

Fix a cache cell S. For each q its answer on S is computed by a Boolean decision tree of depth ≤k on coordinates. Extend this tree arbitrarily outside S (fill any impossible branch). The recursion for a split on bit xᵢ is p₀+xᵢ(p₁−p₀). Thus each output, turned into a sign by 1−2p, restricts to S from a degree ≤k real polynomial. Boolean idempotence reduces to square-free monomials. All such evaluations span dimension at most V(n,k).

But **all** parity signs restricted to S span dimension |S|. Indeed if a real vector (cₓ: x∈S) annihilated all of them, then multiply its resulting equation at q by (−1)^(q·z) for a fixed z∈S and sum over q. Every x≠z cancels by pairing queries differing at a coordinate where x and z differ, and x=z leaves 2ⁿc_z=0. Repeat for each z. Therefore |S|≤V(n,k); 2ᵇ cells must cover 2ⁿ states. This gives the bound. Exact worst-case zero-error randomized protocols cannot beat it either: for finite inputs and queries, the intersection of their probability-one correctness events has probability one, so fix a single full randomness tape.

## Upper: independent simplex blocks

Split the n coordinates into k nearly equal blocks. A block of s coordinates has a simplex-image subspace of dimension d=floor(log₂(s+1)), using every nonzero d-vector among its rows. Cache its coset and answer the restriction of the requested parity with at most one coordinate, as in the [single-read construction](https://github.com/20171806011/EM-FloatFormer/blob/7333bab32bfa52564f32ad68f77cd810bd959254/research/dec07_one_read_parity/README.md). XOR the k answers. The decoder subtracts known coset offsets, so each address is already determined by the query. The shorter blocks give the stated bound; using the exact lengths can improve it. With s=floor(n/k), floor(log₂(s+1))≥log₂(n/k)−1. Meanwhile, for p=k/n∈(0,1], pᵏV(n,k)≤Σⱼ₌₀ⁿ binom(n,j)pʲ=(1+p)ⁿ≤eᵏ. Combining gives the claimed error scale.

## Sharp endpoints and a protocol contrast

- **k=1** gives equality with the previously proved b=n−floor(log₂(n+1)).
- **Zero cache** requires k≥n: on any reached path for full parity, flipping an unread coordinate preserves the path and reverses the answer.
- **One cached bit** suffices iff k≥floor(n/2), for 2≤n (and is optimal while k<n). Sufficiency: cache the full parity and use whichever is shorter, the mask or its complement. Necessity: below floor(n/2), binomial symmetry gives V(n,k)<2ⁿ⁻¹. For n=1 a single cached bit suffices with no reads, matching the threshold.
- **All reads before q**, even if later read addresses depend on earlier readings: the final transcript must distinguish all states inside its message cell since some parity separates any two. A binary tree with depth k has at most 2ᵏ leaves, giving b≥n−k, attained by caching n−k original bits. At fixed small k, knowing q before reading therefore changes the scaling of bits deferred.

## Verification and precedent

Lean 4 checks the actual polynomial recursion's integer semantics on the cube, the syntactic monomial degree bound, path length and same-path consistency, plus the semantics and depth budget for XOR composition. The Fourier rank/counting, real binomial estimate, and global coset allocation are a **written proof**, not end-to-end formalized here. Independent exact Python checks all nonlinear cache cell partitions by dynamic programming for n≤4 and block encoders on all source/query pairs up to n=8. The polynomial representation is classical: [Buhrman and de Wolf, *Complexity measures and decision tree complexity*](https://homepages.cwi.nl/~rdewolf/publ/other/tcs.pdf). Our scope is the reuse of that degree budget across all query restrictions in one message cell. This is a toy exact-read model, not an RF or energy claim or a literature-priority claim.

```bash
# Lean 4.19.0 and Python 3.12
lean --trust=0 -DwarningAsError=true Depth.lean > /tmp/many-read-lean.log
cmp lean.log /tmp/many-read-lean.log
python check.py > /tmp/many-read-checks.json
cmp checks.json /tmp/many-read-checks.json
```
