# A memory price at square-root deadlines: the capped linear-to-mesoscopic frontier

**Model.** The normalized serial clean zero-erasure line in [v2, critical theorem](https://github.com/20171806011/EM-FloatFormer/blob/9b0bc481d3d9b73d4a7c383e9f91f73ee70c652f/research/reversible-clock/frontier-v2/asymptotic/CRITICAL.md): node 0 is free; nonzero site i may be toggled only in the presence of its predecessor; initial empty, final {N}. Maximum live footprint is M (a ceiling, not provisioned idle power). A move of duration τ>0 costs 1/τ+mτ with m the mean occupancy before/after that move; total time ≤D, stop billing on delivery. No parallelism, erasure, discretized clocks, hardware measurements or reliability claim. Let E* be the global optimum, not a price relaxation.

## The finite uniform law

Set c=D/√N and u=min(M/N,1). For s>0 and 0≤p≤1 write

    g(p,s) = (8/3)[(s+p)^(3/2)−s^(3/2)] + 8(1−p)√s
    t(p,s) = 4(√(s+p)−√s) + 4(1−p)/√s.
    p = min(3s,u),   t(p,s)=c,   F(c,u)=g(p,s)−sc.

The scalar equation has exactly one positive solution. For **any compact positive interval** of c, there is C, depending only on that interval, such that for b=ceil(√N) and M≥2b+2,

    F(c,u) − 2√(s+1/(2N))/N  ≤ E*/N^(3/2) ≤ F(c,u)+ C/√N.

Consequently this one surface determines the exact leading energy for all linear capacities with u→u₀>0, not just at full capacity, and uniformly into the range M≥2ceil(√N)+2. The latter lower cutoff is only sufficient for this simple construction; it is **not** asserted to be the sharp square-root threshold. If u=0 in F, take p=0 algebraically; a literal zero-slot machine cannot compute. The finite theorem is stated only for feasible caps above the displayed cutoff.

For exact optimal schedules let K be peak occupancy and L the move count. Uniformly over the same domain,

    |K/N−p| = O(N^(−1/4)),
    |L/N−(4−2p)| = O(N^(−1/4)).

These are absolute fractions; at sublinear M they do not identify the leading size of K itself. Below we also show that r, the number of extra placement pairs beyond the cut floor N−K, is O(√N). If an additive gap δN^(3/2) is allowed, replace the peak fractional error by O(√(N^(−1/2)+δ)) and r/N by O(N^(−1/2)+δ).

## What increasing M buys

At fixed u>0 the boundary is c_crit(u)=4(3−2u)/√(3u). For c<c_crit(u) the cap binds (p=u); above it p=3s<u; equality is the common boundary, including u=1. The unconstrained optimum needs no further capacity beyond its chosen peak. For fixed c and interior 0<u<1 the exact derivative of the **limiting energy coefficient** is

    ∂F/∂u = 4(√(s+u)−2√s)  on the binding branch,
            0               on the slack branch.

It is continuous across the boundary: no artificial jump at the point where another slot loses its first-order value. On the open binding branch this derivative is negative and strictly increasing, so at macroscopic scale the marginal saving strictly diminishes until reaching a plateau (if a plateau is reached before u=1). This is not a discrete convexity theorem about finite integer M. For example c=4,u=1/2 has s=1/2, p=1/2, F=(2+4√2)/3 ≈2.552285, slope 4(1−√2). Given u≥3/4 the coefficient is 7/3 and stops improving. The cost difference of increasing 0.50N to 0.75N is therefore asymptotic to ((4√2−5)/3)N^(3/2), about 0.219N^(3/2), before any conversion to physical units.

At the zero-fraction edge, F(c,0)=16/c and its right u-derivative is −16/c. In particular **if √N≪M≪N, and c=D/√N stays in a compact positive interval**, then

    E* = (16/c) N^(3/2) − (16/c) M√N + O(M²/√N + N).

This first correction is smaller than the leading energy but larger than the uniform construction error in this regime. It describes the benefit of changing the capacity on a growing scale, not a proven finite difference for adding a single slot. It is not uniform below square-root memory; the limits N→∞ at fixed fraction followed by u↓0 need not apply to a sequence M=κ√N with small κ.

## Proof and error control

**Scalar optimum.** For a fixed s, g_p=4√(s+p)−8√s and g_pp=2/√(s+p)>0, hence min on [0,u] is at p=min(3s,u). Moreover g_s=t strictly decreases in s at fixed p: t is the sum of two positive integrals of inverse square roots with nonpositive derivative, with at least one strict term. In another form t=2∫₀ᵖ(s+y)^(−1/2)dy+4(1−p)/√s; t_p=2/√(s+p)−4/√s<0. So t(min(3s,u),s) is continuous strictly decreasing from infinity to zero. If c∈[a,d]⊂(0,∞), then s∈[min(1/6,1/d²),(4/a)²]. Indeed t≤4/√s; when s<1/6 the complementary fraction is at least 1/2, yielding t≥2/√s. These bounds are independent of M. Inserting s=u/3 yields the stated crossover. For fixed c the derivative formulas follow by implicit differentiation on the binding branch (g_s=c), or independence of u on the slack branch. On the binding branch F_uu=g_pp−g_ps²/g_ss>0 because g_ss<0. At u↓0 the implicit equation has a regular solution s=(4/c)², g_ss=−2/s^(3/2)≠0, uniformly on compact c intervals. Taylor expansion there gives F(c,u)=16/c−16u/c+O(u²), establishing the first correction using the uniform finite bound.

**All-path lower bound.** Price time by x=sN only for a *lower certificate*. For any legal path with L=2N−1+2q moves and peak K let r=q−(N−K). At the first completed placement of node N, if a node j<N is absent it has already been placed earlier (required along the dependency chain) and must appear again: to erase the smallest then-present node >j, its predecessor must be available, which requires j if no site intervenes. Thus q≥N−(cut occupancy)≥N−K and r≥0. The walk in occupancy necessarily traverses the levels up to K and back (except the last fall to 0). At midpoint cost m the priced energy of a move is ≥2√(sN+m). Therefore at k=K/N, using the v2 histogram lower bound and concavity (midpoint quadrature of sqrt majorizes its integral),

    E/N^(3/2) ≥ g(k,s)−sc +4√s r/N−2√(s+1/(2N))/N.

Explicitly, the mandatory price sum is 4Σ_{j=0}^{K−1}√(sN+j+1/2)−2√(sN+1/2); the remaining 2(q+N−K) moves cost ≥2√(sN). Minimizing over feasible k yields the claimed lower bound. No minimization is exchanged with the time-price supremum.

**Matching feasible upper bound with errors.** Put ℓ=max(1,floor(pN)−b) and divide the first N−ℓ sites into h consecutive blocks of length at most b=ceil√N. Then h≤b, |ℓ/N−p|≤(b+1)/N. Compute a clean direct bridge on each block while retaining its endpoint; compute a clean direct bridge on the last ℓ sites holding all h prefix endpoints; uncompute the prefix bridges in reverse order holding N. The preceding endpoint is always available, including on reversal, so every toggle is legal and only N remains. Prefix and reverse prefix peaks ≤h+b+1≤2b+1; tail peak ℓ+h≤M (if ℓ=1 use 1+h≤M, otherwise floor(pN)≤M). There really are 2ℓ−1 tail moves including creation of N, and 4(N−ℓ)−2h prefix moves, so not an idealized fractional path.

For this path write G=2Σ√(sN+m)/N^(3/2) and T=Σ1/√(sN+m)/√N. Treat these as sums with summands O(1/N) times f(m/N), f(y)=√(s+y) or f(y)=1/√(s+y). The functions and their Lipschitz constants are uniformly bounded on 0≤y≤1 for all allowed s. On all prefix moves replace m/N by 0 (error O(b/N) per normalized average), and replace their number divided by N by 4(1−p) (error O(b/N)). On the tail replace (h+j+1/2)/N by (j+1/2)/N (error O(b/N)), apply the midpoint Riemann rule for a Lipschitz function on [0,ℓ/N] (error O(1/N)), and extend its limit to p (O(b/N)); the single unmatched endpoint costs O(1/N). Thus G=g(p,s)+O(b/N), T=c+O(b/N), with constants independent of u and N. Start with the ideal priced durations and multiply each by c/T to meet the actual D exactly. The normalized energy of these scaled clocks is G(T/c+c/T)/2−sc, i.e. G−sc+G(T−c)²/(2Tc). Here T is bounded away from zero uniformly (at least (2N−1)/(N√(s+1))), and all denominators are safe. This certifies the finite upper bound.

**Stability.** For k,p∈[0,u], the first-order term g_p(p,s)(k−p)≥0 at the constrained optimum. Since g_pp≥2/√(s+1), the remaining price gap is at least (k−p)²/√(s+1). Equivalently its exact Bregman remainder is (4/3)(x−y)²(2x+y) for x=√(s+k), y=√(s+p), as checked in Lean. Comparing the finite upper and lower estimates forces both this quadratic penalty and 4√s r/N to be O(N^(−1/2))+δ. The cut occupancy at the first +N lies between K−r and K by the missing-node argument; the move count follows from L=4N−2K+2r−1. In particular cap utilization, cut occupancy and movement are all determined in the leading linear limit, with the stated absolute error.

## Reproduction and exact coverage

Python 3 (standard library), Lean 4.36.0, matching compiled mathlib (revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842) on LEAN_PATH, and leanchecker on PATH. Run `bash reproduce.sh`. check.py validates literal clean legal paths vs independent occupancy histograms, including odd/unequal blocks; exercises the exact integer capacity guard and the normalized timing/energy grid; separately runs Dijkstra for the *fixed-price* all-path lower envelope for small lines; finally produces rigorous rational enclosures at u=1/2,c=4 for five sizes. Other floating-point grids are smoke tests, not exact certificates. No huge all-path search or measured energies.

Fifteen kernel-checked declarations: the real-variable Bregman factorization and quadratic-growth inequality, KKT branch signs/time and boundary algebra, normalized edge values, integer guard/rounding, route-length identity, and exact scaled-clock residual. The global all-path bound, legal construction for every length, uniform error constants and derivative/Taylor implications are written proofs supported by the listed kernel lemmas; no claim that those entire analyses are end-to-end Lean theorems.
