# Exact and near-optimal erasure have sharply different nonlinear gate costs

Use R256–257's one-cycle product graph, retained U only, fixed-schedule affine/Toffoli library and unconditional one-bit resets, with declared fresh baths and no visible discard tape. Condition on U. Write N=2^k, k≥3; the fair k-bit innovation word is uniform. If g<k−1 Toffolis, excess marginal reset entropy ε above the endpoint k satisfies
  (k−2)/N ≤ ε ≤ (k+log₂ e)/N
where the upper is an achievable bound on the optimum even at g=0 (not a bound for every implementation).

As in R257, reset transcript D plus final state F is injective on all raw (A,Z) initial vectors, by reversing gates while reinserting reset values. For the true input graph F is fixed, so D is uniform over N distinct tapes. If all reset bits were fair or fixed, output tables would have even weight on the graph. On plane Z=0 they have degree ≤g+1<k and also even weight. These two supports differ at one point; parity would force identical D,F there, contradicting injectivity. At least one marginal is nonconstant biased. There must be m≥k+1 nonconstant marginals, since k with N distinct tapes would span the full k-cube and all be fair.

For a nonconstant bit b with minority probability p∈[1/N,1/2], the fiber holding other tape bits fixed has at most two equiprobable words; every ambiguous fiber uses one minority word. Hence H(b|rest)≤2p and total correlation ε=Σ H(D_i)−H(D)≥h2(p)−2p. If some p≤1/4, the concave bound has its minimum at 1/N or 1/4, and both respective values are ≥(k−2)/N. Otherwise concavity on [1/4,1/2] gives h2(p)−2p≥(1/2−p), so every marginal has p≥1/2−ε. If ε<(k−2)/N≤1/8, Taylor on [3/8,5/8] gives 1−h2(1/2−u)≤4u² and k+ε≥(k+1)(1−4ε²). Thus 1≤ε+4(k+1)ε², impossible since substituting (k−2)/2^k yields <1 (direct for k3–5, each term decreases thereafter). This proves the lower. The zero-Toffoli affine cleanup of R256 pays h2(1/N)+k h2(1/2−1/N); excess ≤h2(1/N)≤(k+log₂ e)/N. Exact-floor lower gate count and an exponentially close affine alternative coexist for the same memory and boundary contract.

With T clean cycles and total gate cap G, at least max(0,T−floor(G/(k−1))) cycles fall below threshold and incur this additional lower bound. These are normalized entropy units under the declared local reset model, not actual hardware heat, timing or model results. No claim of exact optimal cost for intermediate gate budgets.

Run python3 audit.py | cmp - audit.json.
