# Exact maximum of the single-price dual at D = 10

Run `python3 -B cert/dual.py` from the project root. The model and the two paths are defined in [the nine-node certificate](README.md). Set G_P(x) = Σᵢ 2√(mᵢ+x) and T_P(x) = G′_P(x) for x ≥ 0. The common-price dual is d(x) = min_P G_P(x) − 10x.

The edge histograms give G_B(x) − G_A(x) = 4[√(x+3/2)+√(x+5/2)−√(x+17/2)]. At a zero, squaring once yields 2√((x+3/2)(x+5/2)) = 9/2−x. Squaring again gives 12x²+100x−21 = 0. The positive root x* = (−25+√688)/6 lies in (0.204959016, 0.204959017). Both sides of the first squared equation are positive there, so it also solves the original equality.

**Graph certificate.** For prices in [l,h] enclosing x*, an edge with smaller endpoint cardinality k has penalized weight √(4k+2+4x). At scale s=10¹², floor(s√(4k+2+4l)) is an integer lower bound on its scaled weight for the entire interval. Compute an upper cutoff U for sG_A(h) using outward rounding. The CPU verifier generates integer distances f from the start and b from the goal on the undirected graph, checks their Bellman inequalities for both orientations, and checks the two origin values. An oriented edge v→u is excluded whenever f(v)+w(v,u)+b(u)>U. Every complete path using such an edge costs more than the feasible witness at every price in the box. Enumerating the remaining walks with prefix cost plus b bounded by U leaves exactly A and B. Positive integer weights guarantee termination. In particular d(x*)=G_A(x*)−10x*=G_B(x*)−10x*.

| Price | Directed edges retained (out of 2,560) | Complete walks retained | Minimum excluded bound above cutoff, unscaled |
|---|---:|---:|---|
| 0, using B for the upper cutoff | 19 | 1 | [0.438368983, 0.438368984] |
| interval enclosing x*, using A for the upper cutoff | 32 | 2 | [1.120604194, 1.120604195] |

The last column encloses the margin for the integer edge filter. It proves exclusion and need not equal the gap to the next-best full path.

**Global maximality.** The program certifies T_A(x*) ∈ [8.907972793, 8.907972794] and T_B(x*) ∈ [10.977845039, 10.977845040]. Each T is strictly decreasing. Consequently G_B(x)−10x is strictly increasing from x=0 through x*, while G_A(x)−10x strictly decreases from x* onwards. The first function bounds d from above on the left and the second bounds d from above on the right. Both bounds are attained at x*, establishing it as the unique maximizing price.

The exact maximum G_A(x*)−10x* lies in **[70.623375480, 70.623375482]**. Subtracting it from the separately certified primal G_A(0) yields a gap in **[0.178194521, 0.178194522]**. The rational arithmetic retains more precision internally than the displayed endpoints. These results apply to deterministic paths; allowing mixtures would define a different primal optimization problem.

The root, slope signs, edge exclusions, complete surviving walks and numerical intervals are verified using exact Python integers and rational arithmetic. The algebraic and calculus steps relating these finite statements to the continuous supremum are proved above.
