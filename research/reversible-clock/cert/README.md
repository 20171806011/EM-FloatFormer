# A finite deadline certificate on the nine-node line

From the project root run `python3 cert/verify.py` (Python 3.10+ standard library, no inputs, no writes). Any failed check raises an exception even if Python assertions are disabled. The program regenerates every edge and certifies the following results using integer arithmetic and fractions.

## Model and two actual paths

A state is the subset of nodes 1 through 9 represented by a 9-bit mask. Node 1 may be toggled in either direction for free of prerequisites. Node j > 1 may be toggled iff j−1 is present. Each toggle has positive energy. Initial state is empty, final state is the singleton {9}. The source supporting node 1 and any external recipient are outside the memory count. The peak bound counts the larger endpoint cardinality and is 9. The retention charge during an edge equals the mean endpoint cardinality m = k + 1/2, where k is the smaller. Positive normalized step durations have energy 1/t + mt. Stopping before the deadline incurs no post-completion charge. The full undirected graph has 512 states and 2,560 directed edges.

The 17-toggle path A fills 1 through 9 in ascending order, then removes 8 through 1. Path B toggles 1, 2, 1, runs up from 3 to 9, runs down from 8 to 3, then toggles 1, 2, 1. Direction of each toggle is determined by the current state.

| Path | Peak | Edge counts by k = 0 through 8 | Optimal energy with slack | Time at this energy |
|---|---:|---|---|---|
| A | 9 | 1, 2, 2, 2, 2, 2, 2, 2, 2 | [70.801570, 70.801571] | [9.377530, 9.377531] |
| B | 8 | 1, 4, 4, 2, 2, 2, 2, 2, 0 | [70.363201, 70.363202] | [11.589440, 11.589441] |

For the unconstrained clock on each edge t = 1/√m, the energy is 2√m. The verifier sums rational square-root enclosures. For x ≥ 0 and s = 10¹² it computes q = floor(√floor(s²x)) by integer square root. It checks q² ≤ s²x ≤ (q+1)², using equal endpoints for exact roots. Reported decimal endpoints round outward again.

## Completeness of the candidate search

1. Breadth-first search by hop count, adding the count of incoming shortest prefixes per layer, finds a single minimum-hop path of length 17. A replays legally with that length.
2. For a class k edge put w(k) = floor(s√(4k+2)). For every t > 0, w(k)/s ≤ 2√m ≤ 1/t + mt. This lower bound applies under every deadline.
3. Obtain an integer potential h from the goal by Dijkstra's algorithm. Verify h(goal) = 0 and h(x) ≤ w(x,y)+h(y) on every directed edge. Telescoping proves h is an admissible lower bound even if the potential generator is replaced. For any prefix with accumulated integer cost c, discard it only if c + h(x) > 70.802s. Each w(k) is strictly positive, so this search terminates even with cycles.
4. Enumerate every surviving walk prefix, allowing repeated vertices. Stop expanding a walk at its first visit to the goal. Any walk going beyond that visit strictly increases energy at its chosen durations and can be shortened while meeting the same upper deadline. The verifier finds 35 surviving prefixes and exactly two completions, which it checks against the literal toggle lists A and B. This excludes every other possible minimizer whenever some feasible solution achieves at most 70.802.
5. At D = 12 both paths attain their respective unconstrained energies below the cutoff. Their disjoint intervals prove B uniquely minimizes energy over all walks, hence beats every shortest path. B remains globally optimal if the instance cap is reduced from 9 to 8, since it already satisfies that cap and the feasible set shrinks. The shortest-path statement above is for cap 9.

## Active deadlines and a switch in the optimum

For path P write G_P(l) = Σ 2√(m+l), T_P(l) = Σ 1/√(m+l) and H_P(l) = G_P(l) − lT_P(l), for l ≥ 0. G is the minimum of E+lT when the edge times are unrestricted, and H is the energy attained using those minimizing times. For D ≥ T_A(0), A supplies a feasible energy less than the search cutoff, so only A and B can win. A then has energy G_A(0). While D < T_B(0), B has energy H_B(l) with T_B(l)=D. T_B strictly decreases; H_B'(l) = −lT_B'(l) > 0 for l > 0.

The script checks opposite strict signs for H_B(l) − G_A(0) at the rational prices 0.63955863 and 0.63955865. The resulting certified crossover deadline D* is in [10.050767, 10.050768]. A uniquely minimizes for T_A(0) ≤ D < D*. Both paths minimize at D*. B uniquely minimizes for all D > D*, and its deadline is binding until it reaches T_B(0). The level-crossing argument in [the dominance proof](../paths/dominance.md) extends A's unique optimality at T_A(0) to all shorter positive deadlines. Consequently N = 9 has exactly one switch over all D > 0.

## A strict duality gap at D = 10

At D = 10 path A attains its unconstrained energy. B has energy at least G_B(1/2) − 5 ≥ 70.809059. This follows by applying 1/t + (m+1/2)t ≥ 2√(m+1/2) and T ≤ 10. The complete path search and E_A < 70.801571 therefore prove A is the unique globally minimizing path.

Consider the one-price dual d(l) = min_P G_P(l) − 10l. For any l it is bounded above by each path's affine function E_P(0) + l(T_P(0)−10), obtained by evaluating its original unconstrained minimizing times. For 0 ≤ l ≤ 1/8, use the B bound and its positive slope. For l ≥ 1/8, use the A bound and its negative slope. Thus the larger of the two affine values at 1/8 bounds the entire dual, including its supremum. The script encloses this upper certificate in [70.723761, 70.723762], below the primal lower bound 70.801570. Optimizing the price first can therefore miss the deadline optimum even on this nine-node line. The positive-price lower bound for B above is a fixed-path calculation.

## Trust boundary

The directed-edge generator, exhaustive finite search, arithmetic enclosures, and comparisons in this directory are checked on a CPU with Python. The proofs of why these calculations exclude all remaining walks and establish an interval of deadlines are given above. The project Lean coverage statement identifies the portions separately kernel-checked. The numerical certificate assumes the model in this file; it does not measure hardware parameters.

## Exact sweep, 3 through 13 nodes

Run `python3 -B cert/sweep.py` from the project root. The sweep uses the same rules with cap M = N and a clean singleton {N}. A_N is the full up/down path; B_N temporarily removes and restores node 1 as in the nine-node table. For each N a legal proposed path supplies a rational energy upper bound, and the bounded walk search proves that this is the only surviving path at zero time price. It certifies A_N for N = 3,…,8 and B_N for N = 9,…,13. Breadth-first search separately certifies A_N is the only minimum-hop path at each N. Executable output includes the cost saving and the duration at the free clock.

For N ≤ 9 the free optimum is feasible at D = 12. For N = 10,…,13 its free duration exceeds 12. The second half of the sweep independently prices those four instances. For any tested path choose a dyadic l with a verified upper time bound T_P(l) ≤ D. Then G_P(l) − lD ≤ V_P(D) ≤ G_P(l) − lT_P(l). The upper endpoint is achieved as a bound by a feasible schedule, and the lower follows from the fixed-path Lagrangian inequality. A rational enclosure for this pair gives a certified feasible cutoff for the enumeration. At N = 13 the enumeration leaves two additional walkers with strictly worse fixed-path lower bounds; the smaller binding instances leave one candidate each. The finite-deadline optimum is B_N throughout these four rows.

| N | Free-clock optimal duration | Unique winner steps at D = 12 | Global energy at D = 12 | Energy saved vs. the shortest path at D = 12 |
|---:|---|---:|---|---|
| 10 | [12.275434, 12.275435] | 21 | [82.036445, 82.036446] | [1.093952, 1.093953] |
| 11 | [12.924320, 12.924321] | 23 | [94.493463, 94.493464] | [1.598416, 1.598417] |
| 12 | [13.541533, 13.541534] | 25 | [107.736030, 107.736031] | [1.920509, 1.920510] |
| 13 | [14.131301, 14.131302] | 27 | [121.745930, 121.745931] | [2.052744, 2.052745] |

The finite range and fixed model delimit the global search claim. The exact sign of the family difference can apply beyond the range independently of global optimality.
