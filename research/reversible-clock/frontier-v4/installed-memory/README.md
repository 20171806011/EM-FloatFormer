# Paying for installed memory can make a larger machine optimal

**Question.** An operational peak cap only limits paths. What if the installed but unused cells also consume power, and all machines are metered over the same delivery horizon? For a clean reversible line, a higher idle-power ratio can make the energy-minimizing device buy **more** memory, not less. We give a finite exact counterexample, a global optimality threshold when all installed cells draw equal power, and a complete leading-order installed-memory phase diagram at square-root deadlines. Nothing here is a measurement of chip energy.

## Model and exact reduction applicable to any path graph

The underlying dynamics are the [serial zero-erasure model](https://github.com/20171806011/EM-FloatFormer/blob/9219b5ded631422ce9c07ac594e93e7b1fc8da53/research/reversible-clock/frontier-v3/last-slot/README.md): free permanent input 0, toggle site i only if i−1 is present, start empty and end at {N}, one positive-duration move at a time. Its heat/dissipation term is 1/t and m is mean counted endpoint occupancy. Peak feasibility caps the **maximum** occupancy. A device has M installed cells. Live power per cell is 1, idle power per cell is ρ∈[0,1]; when the answer is delivered to an external sink at time T≤D, all local cells go idle, not off, until the common horizon D. No additional energy to transfer/store this output is counted, and no power gating, switching fees, reliability charges, parallelism or erasure is added. An optional purchase/activation energy χ≥0 is charged once per installed cell per job; it is zero below except where explicitly stated.

During a move the retention power is ρM+(1−ρ)m. After delivery the power is ρM. Therefore for every feasible timed path (on any graph under these homogeneous assumptions),

    meter energy = (ρD+χ) M + Σ [1/t + (1−ρ)m t].

For ρ<1 put r=√(1−ρ), and set t'=rt. This is a bijection on feasible clocks at the same path and occupancy cap, taking D to rD, with each variable term equal to r(1/t'+mt'). If E_M(D) is the stop-on-delivery optimum with zero idle power, the installed optimum at fixed M is exactly

    J_M(ρ,D) = (ρD+χ)M + r E_M(rD).                    (1)

At ρ=1 it is instead J_M(1,D)=(D+χ)M+L_M²/D, where L_M is the minimum legal number of moves. Cauchy–Schwarz gives the lower bound L²/D for any path, and uniform durations D/L attain it. This is a change of variables, without a path/time duality assumption. In particular increasing ρ at fixed physical D makes the **effective deadline smaller** as well as charging for more slots. Holding rD fixed would be a different comparison. Earlier [same-device scope analysis](https://github.com/20171806011/EM-FloatFormer/blob/50bd07e0ae20d440105159c19a12d8cd616725db/research/reversible_clock_retention_scope/README.md) does not compare installed capacities. Its post-delivery standby cancellation is the compatible special case with M fixed.

## Finite exact threshold at ρ=1 and a reversal in ρ

Assume N≥4 and optimize over all feasible 1≤M≤N (larger devices cannot help under a positive installed price). Every clean path at cap M has at least 2N−1+2(N−M) moves. For example, split a minimum-length path at its only +N; delete any earlier +N/−N pair if necessary since lower moves are independent of N. Every missing ancestor at this cut must have appeared before and reappear afterwards (reverse the suffix and use the predecessor chain), and at least N−M ancestors are missing. The direct path A has exactly 2N−1 moves. The two-extra-move path B from the [last-slot result](https://github.com/20171806011/EM-FloatFormer/blob/9219b5ded631422ce9c07ac594e93e7b1fc8da53/research/reversible-clock/frontier-v3/last-slot/README.md) achieves the lower bound at M=N−1 for N≥4: do +1,+2,−1,+3,…,+(N−1),+N and reverse the lower leg while N is held. For N=3 the cleanup of this B reaches 3 cells, not 2. In fact 2 slots cannot reach the clean target at N=3: after +3 the configuration has both 2 and 3, and removing 2 without 1 is illegal. Likewise lower capacity is infeasible for N=1 or N=2.

At ρ=1 write h=N−M≥1. Comparing any smaller machine with A gives the exact lower certificate

    J_M−J_N ≥ h[4(2N−1+h)−D(D+χ)]/D.

The certificate is attained for h=1 by B. **Full provision N is optimal iff D(D+χ)≤8N.** With strict inequality N is the unique optimal installed capacity. At equality exactly N and N−1 are optimal capacities, because the bound for h≥2 is strictly positive. Above the threshold N−1 beats N, but some yet smaller device may be better still. This compares global hard-cap optima, not selected schedules or a convexification.

For χ=0, let D*(N) be the unique operational A→B transition before other paths can win, established in the last-slot result for N≥9. For any D*(N)<D<√(8N), there is a range of positive ρ with rD>D*(N), so the operational *last slot* has zero value by that theorem. By (1), J_N is then strictly worse than J_{N−1} by ρD. But as ρ→1, full capacity is strictly optimal by the exact bound above. This persists in a whole neighborhood of 1: each capacity has finitely many simple paths after deleting strictly costly cycles; each path's optimized energy is continuous up to ρ=1, since on the common bound T≤D the residual perturbation is uniformly ≤(1−ρ)ND; and the strict finite gap remains positive. The interval of D exists for all sufficiently large N: D*(N)/√N→4/√3<√8. This establishes that the optimal installed capacity need **not** be nonincreasing in idle draw. It does not assert that the entire finite capacity path is monotone increasing.

**Concrete all-capacity witness.** N=21, D=25/2, χ=0.

* At ρ=1/20 the effective deadline rD>121/10. Directed integer/rational bounds show E_A−E_B>0.164892291669 at d=121/10, so D*<121/10. Full provision cannot win; M=20 already beats it by 5/8, irrespective of whether M=20 is the best smaller capacity.
* At ρ=999/1000 full provision is the unique optimal capacity. Indeed give A a uniform clock across D for an upper bound, use L_M²/D≥(2N−1+2h)²/D and nonnegative residual retention for a smaller machine. Since mean A occupancy is 881/82, the difference is at least h[168/D−ρD]−(1−ρ)(881/82)D≥26837/32800>0.8 for **all** h≥1 with feasible cap.

## Critical-scale hardware provisioning phase diagram

Fix χ=0, 0<ρ<1, c>0 and write D=c√N. Let u=M/N. The [uniform operational critical surface](https://github.com/20171806011/EM-FloatFormer/blob/9219b5ded631422ce9c07ac594e93e7b1fc8da53/research/reversible-clock/frontier-v3/linear-cap/README.md) is F(c,u): for s>0, p=min(3s,u), solve c=4(√(s+p)−√s)+4(1−p)/√s, and

    F(c,u) = (8/3)[(s+p)^(3/2)−s^(3/2)] + 8(1−p)√s − cs.

Use the cited *all-capacity lower bound*, not just its asymptotic equality in fixed positive fractions. Its matching construction needs M≥2ceil√N+2, including a feasible sequence of budgets with limit u=0. Thus by (1) the optimum installed energy divided by N^(3/2) tends to

    r min_{0≤u≤1} [ F(c₀,u)+λu ],  c₀=cr, λ=ρc/r.

For clarity, lower-bound any optimizing integer sequence with the uniform all-capacity lower bound; extract a subsequence with u convergent and use continuity of F. For an upper bound select any desired positive u and round the budget, or select M=2ceil√N+2 for u=0 and use the cited uniform construction. The uniqueness below then implies convergence M_*/N→u_* for **every** globally optimal device sequence. It does not specify the exact lower-order slot count when u_*=0.

The minimized expression has a **unique** optimizing fraction and the following exact leading-order thresholds:

| Condition | Optimal installed fraction |
|:--|:--|
| c²≤16/(3−ρ) | u_*=1 |
| ρc²≥16 | u_*=0 |
| Between these inequalities | 0<u_*<1, given by the quadratic below |

Proof. The operational marginal derivative F_u is 4√(s+u)−8√s wherever the cap binds, continuous and strictly increasing there; beyond the binding branch it is zero. (At u=0 the limit is −16/c₀.) With λ>0 a capacity on any slack plateau cannot minimize, and strict increase on the binding branch gives a single root or a boundary minimum, including when the endpoint derivative is zero. The lower-capacity endpoint is selected iff λ≥16/c₀, equivalently ρc²≥16. For the upper endpoint, if c₀≥4/√3 its operational derivative is zero. Otherwise its binding time equation c₀=4(√(s+1)−√s) gives √s=2/c₀−c₀/8 and F_u=−8/c₀+3c₀/2. Adding λ gives the upper endpoint when c²(3−ρ)≤16. This inequality automatically satisfies c₀<4/√3 for ρ>0, so no extraneous branch was introduced. The endpoint thresholds cannot overlap.

In the interior put q=c₀/4, b=λ/4, t=√s and d=√(s+u)−√s. The derivative condition says b=t−d, the binding time relation says q=d+(1−u)/t, and u=d(2t+d). Thus

    2t²+(q−3b)t+b²=1,  t>b,     u_*=(t−b)(3t−b).

At the interior condition bq<1, the polynomial at t=b takes value bq<1; its derivative is strictly positive on t≥b since 4t+q−3b≥b+q>0. This fixes the root unambiguously. E.g. c=2.5, ρ=.05 yields u_*≈.96979 while ρ=.999 yields u_*=1. For fixed c² in (16/3,8), the saturation threshold occurs at ρ=3−16/c², another whole family where increasing idle draw enlarges optimal provision to full.

For the degenerate case ρ=1, the global shortest-length lower bound and the cited block-prefix/direct-tail construction (now counting moves only) give L_M/N→4−2u at fixed positive u, and attain limiting 4 along a feasible u→0 sequence. The normalized installed energy is minimized over u∈[0,1] by

    argmin [(4−2u)²/c+cu] = clip(2−c²/8,0,1).

The same lower/subsequence and attainable-upper argument applies, so convergence holds including thresholds. This agrees with the finite exact full-cap condition.

**Optimal-path consequence.** When u_*>0, at ρ<1 every such optimizing device operates on the strictly binding portion of the operational cap surface (since the installed price is positive). The cited path-stability theorem therefore gives actual peak K/N→u_* and move count L/N→4−2u_*. At ρ=1 the objective at fixed M forces a shortest path; its L/N and then K/N squeeze between the construction and all-path bound L≥4N−2K−1, K≤M. For u_*=0 and either regime, the global installed optimum energy is (16/c+o(1))N^(3/2). The all-path length lower bound forces liminf L/N≥4 since M=o(N), while E≥L²/D for every clock and any ρ gives limsup L/N≤4. This argument applies to **optimizers**, not arbitrary sublinear budgets; a heavily constrained budget may force more steps.

## Reproduce and check proof coverage

Run `bash reproduce.sh` with Python 3, Lean 4.36.0 and compiled mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` accessible via LEAN_PATH; place `leanchecker` on PATH. The CPU verifier uses exact directed integer bounds for the finite route sign, rational lower bounds uniform over smaller devices, and exact BFS move-count boundaries on N=4,…,10. Its separate high-precision scalar minimization is a decimal regression for the asymptotic closed form, not the proof of that form. The written global proof reduces to two cited theorems, with the capacity subsequence and endpoint cases shown above. Lean checks metering and clock algebra, exact full-installed threshold inequalities, a rational low/high-ratio fixture, interior polynomial and monotonicity, both endpoint signs, and the ρ=1 continuous quadratic identity. It does not formalize the full path graph, convex/maximization regularity of the cited function or a physical device end-to-end. Reports assume constant per-cell powers and fixed post-delivery status; output retention on-chip, power gating, idle/live law uncertainty, physical clock-grid constraints or differing cooling change the model.
