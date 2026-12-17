# Independent coordinates, arbitrary joint labels

This is the product extension of the [scalar result](README.md). At stage t coordinate i follows its own clipped affine rule with public gain a_{it} ∈ [0,1] and report-error radius η_{it}. The initial domain, innovation set [−1,1]^d and adversarial uncertainty sets are Cartesian products. That is a support assumption, not a probabilistic independence claim. Every combination is possible. There is one shared label and the entire report vector is visible during the update. Writes are unrestricted in this section.

## 1. A continuous allocation relaxation that costs at most d bits

Suppose a deterministic causal policy uses at most M_t labels with worst coordinate errors at most E_{it}/2. There necessarily exist real allocations q_{it} ≥ 1 and widths w_{it} ≤ E_{it} such that

    ∏_i q_{it} ≤ M_t,
    w_{i0} = 1/q_{i0},
    L_{it} = min(1, a_{it} w_{it} + 2η_{it}),
    w_{i,t+1} = L_{it} + (1−L_{it})/q_{i,t+1}.                    (P1)

Conversely such a sequence yields a deterministic implementation with at most ∏_i ceil(q_{it}) ≤ 2^d M_t labels at every stage. Thus the discrepancy is at most d additional fixed-width bits, independent of the number of updates. No cause-and-effect relation from actual future inputs to the allocations is permitted: the sequence is a design for the specified public parameters. This theorem does not assert optimality of integer product policies for arbitrary joint encoders.

**Converse.** For each reachable label take its coordinatewise projection hulls. They need not form a feasible product of states. At time zero the enclosing boxes cover the cube, so some box has product of widths at least 1/M₀; select its widths and take their reciprocals.

Given a selected parent label, let L_i denote its spread in (P1). All start vectors s with 0 ≤ s_i ≤ 1−L_i are realizable in the following sense: one report vector forces any common successor label to have projection hulls containing [s_i,s_i+L_i] in each coordinate. Use the scalar report construction independently in each coordinate. To approach the low endpoint in coordinate i, choose old states in the parent fiber approaching the infimum of that projection, and compatible innovations in the other coordinates. Their endpoints need not be attained at the same state. The same applies at the high end. The report and therefore the successor label are unchanged.

Coordinates with L_i = 1 already force width one and can be dropped from the volume argument, with q_i = 1. For all remaining coordinates the closed start boxes admitted by the possible children cover a rectangle of volume ∏_i (1−L_i). A child of projection widths w'_i can cover volume at most ∏_i max(0,w'_i−L_i). Only children satisfying the dropped coordinates need be considered. At least one child has volume at least the required volume divided by M_{t+1}. Choose it and set

    q_{i,t+1} = (1−L_i)/(w'_i−L_i).

Every retained denominator is positive; q_i ≥ 1 since w'_i ≤ 1. If no coordinate remains, take any realizing child and all q_i = 1. Iterate the argument. The extracted sequence is a path of *labels and their full reachable supports*, not a claim that one actual physical trajectory simultaneously attains all these diameters. Ordinary box volumes suffice; arbitrary encoder cells themselves need not be measurable.

**Construction.** Round allocations up, use the scalar update in each coordinate and retain the tuple as a shared label. Scalar monotonicity and the fact that increasing q only improves the bound show inductively that none of the required widths increase.

## 2. Stationary converse without assuming a product encoder

Let 0 < E_i < 1, g_i = E_i(1−a_i)−2η_i and A_i = 1+(1−E_i)/g_i. If any g_i ≤ 0 no finite uniform capacity works by the scalar lower bound with all other inputs fixed. Otherwise a uniform capacity M for all dates satisfies

    ∏_i A_i ≤ M_min ≤ ∏_i ceil(A_i).                              (P2)

In particular the count is exact when each A_i is an integer. For the lower bound use (P1), writing v_i for the selected current widths, u_i for the next, and p_i = a_i v_i+2η_i. Since p_i ≤ E_i−g_i,

    ∏_i ((u_i−p_i)/g_i) = ∏_i [(1−p_i)/(g_i q'_i)]
                         ≥ (∏_i A_i)/M.

Also v_i−p_i ≤ g_i. If M < ∏ A_i, arithmetic–geometric mean gives

    Σ_i (u_i−v_i)/g_i ≥ d [((∏ A_i)/M)^(1/d) − 1] > 0.

This uniform positive drift at every step contradicts boundedness of Σ_i v_i/g_i. It also explains why simply multiplying d scalar lower bounds, without a joint converse, would be unjustified. The upper bound uses the scalar stationary construction.

## 3. Six shared labels, not nine

Take two coordinates, a = 19/20, η = 0, and E = 790/839 on both axes. The real threshold per coordinate is A = 177/79 and 5 < A² < 6. Thus any shared encoder needs at least six labels. Let e = 780/839. Direct arithmetic gives

    T₂(a e) = E,        T₃(a E) = e.

Start with 2 by 3 bins of widths 1/2 and 1/3, bounded by E and e respectively. At the next update use 3 by 2 bins, giving bounds e and E, then alternate. Six labels suffice forever. The stage parity is public. With permanently assigned, independent scalar label alphabets, each axis needs three labels, hence nine. The distinction is three versus four stored bits under fixed-width packing. This does not rule out other six-label joint policies, with or without a public clock, nor does it charge the implementation of the alternation itself.
