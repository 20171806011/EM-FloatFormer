# Appendix: asymmetric sensor permissions

This extension concerns only the late-calibrated stochastic coding theorem. The adjacency permissions now form any fixed directed graph: an arc i→j means that, when asked for i, the experimenter may read j. A live self read is always legal. All other conventions of the main note remain in force; in particular there is a single failed slot K, known when reading, and the post-seal noise is a fresh BSC(p).

## Result

Use singleton records as in the main note. In place of a matching, allow any **vertex-disjoint directed cycles** of length at least two in each group. On a k-cycle choose a distribution P on the even-parity binary vectors of length k. It costs

    k − 1 − H(P)

bits per group copy, and at a vertex i with outage probability a_i the risk is

    p + a_i (1−2p) t_i,     t_i = P{E_i=1}.

One can restrict to t_i≤1/2. As before, normalize total rate by d and take the convex hull of rate and risk vectors with all slots not on a cycle treated as singletons. The increasing closure gives the complete limiting late region. In particular no optimization over label-specific branching programs is needed.

## Converse

Use the posterior graph construction from Section 3 of the main note, always choosing the better orientation so that t_i≤1/2. First treat each cycle as a whole, then the in-trees from roots outward. For a fixed memory value the directed predictions around the cycle use fixed binary flips s_i. The error vector E_i=X_i XOR X_next XOR s_i has parity b=XOR_i s_i. One bit and E reconstruct every bit on the cycle; hence H(X_cycle | given label)≤1+H(E). This gives the stated lower cost with the actual parity b. Cross-vertices outside cycles are replaced with singletons exactly as in the main note. All these reductions can depend on the label, giving convexification in the converse, not a claim that the controller can pick a new codebook for free.

To remove odd-parity error distributions, let Φ_b(t) be the largest entropy of a law of parity b with each coordinate's one-probability ≤t_i. For any feasible t the finite-alphabet maximum-entropy dual is

    Φ_b(t) = inf_{λ_i≥0} [ λ·t + log2 Z_b(λ) ],
    Z_b = [ ∏(1+2^{−λ_i}) + (−1)^b ∏(1−2^{−λ_i}) ] / 2.

For completeness, the upper bound follows from relative entropy to weights proportional to 2^{−λ·E}. For equality first enlarge all moment caps by δ>0 so a feasible distribution, mixed with sufficiently little uniform mass, has strictly slack constraints and full support. Separating the convex hypograph of achievable entropy vs relaxed caps at its optimum gives nonnegative multipliers for the upper caps and a positive multiplier for entropy (strict feasibility excludes a vertical supporting constraint). After normalization the unconstrained entropy maximum at those multipliers is the Gibbs expression. As δ decreases to zero the primal values converge by finite-dimensional compactness, and the dual expression at the original caps is no larger than at the relaxed caps, proving the boundary case. Since Z_0≥Z_1 for nonnegative multipliers and the even law is always feasible via zero error, replacing an odd law by an even one never raises the cost or any coordinate risk.

## Realization

For each copy form the vector D of consecutive differences X_i XOR X_next around a directed cycle. Its alphabet is the even subspace A with 2^{k−1} elements. Across N copies, choose a type P_N on A converging to P. For any fixed source word in A^N, a uniform reproduction word has probability |type(P_N)|/|A|^N of inducing exactly this error type. The usual union bound therefore supplies a fixed covering code of rate per copy

    log2|A| − H(P_N) + O(log N/N)

for fixed k. The encoder records that codeword's index. When i is dead, read the next live slot and XOR with the recorded reproduction bit for its outgoing edge. When live, read itself. Group permutation and finite-mask derandomization, charged as in the main note, turn each type-average error into the required worst-input per-position guarantee. If some target tolerance is positive but attained only at the boundary, add a vanishing fraction of raw singleton copies first. Thus the rate is attainable in closure; no exhaustive decoder search is hidden in the statement.

With reversible permissions, a two-cycle has error law on 00 and 11, giving rate 1−H₂(t) for both positions. The matching reduction in the main note shows why longer cycles cannot then enlarge the region. With one-way permissions a longer cycle can save memory even when not one reversible pair exists: on a directed k-cycle, zero noise and zero error with each slot potentially dead, k−1 XOR differences suffice and are necessary. This last perfect case is a familiar cycle-coding construction, not a novelty claim.
