# Where the one-checkpoint path first loses after N = 13

Run `python3 -B search/frontier.py` in this phase's project root. Requirements are Python 3.10+ and a C++20 compiler (`c++`, or set `CXX` to the compiler executable). The driver compiles `walks.cpp` with `-std=c++20 -O2` into a temporary directory, runs all instances and removes the build. It requires no external packages. Tested with Debian GCC 14.2.0.

## Instance and paths

Each vertex is a subset of nodes 1 through N, represented by a bit mask. Start empty and finish with exactly node N. Node 1 always toggles legally. Other nodes toggle only when their predecessor is present. Cap M=N. If the smaller endpoint occupancy is k, the retention rate is k+1/2. With switching coefficient 1, energy per edge is 1/t+(k+1/2)t. The clock stops on completion and there is no charge for unused time. All prices and energies below refer to these normalized units.

A ascends from 1 to N and descends from N−1 to 1. B starts 1,2,1, ascends 3 through N, descends to 3, then toggles 1,2,1. C starts 1,2,3,2,1, ascends 4 through N, descends to 4, then toggles 1,2,3,2,1. The second C-histogram witness starts 1,2,1,3,4,3, ascends 5 through N, descends to 5, and ends 3,4,3,1,2,1. The verifier replays the toggles, validates each prerequisite, and checks the clean goal.

**Free clock, first post-13 failure.** At N=14 and D=25, C and its alternative are the only globally minimizing paths. Both take 31 steps, have peak 12, and attain the free-clock energy in [134.687944,134.687945] in time [16.465257,16.465258]. B also meets D=25 with its free clock, but uses [0.334265,0.334266] more energy. The earlier exact sweep establishes that B is optimal for N=9,…,13, and that A wins for N=3,…,8. Here “first” is counted from the range in which B already won.

**Fixed D=12, first post-13 failure.** The free clock is infeasible on the winning paths in all rows below. The search separately certifies each finite-deadline winner.

| N | Unique optimal path | Moves | Energy interval | Distinct surviving walks |
|---:|---|---:|---|---:|
| 14 | B | 29 | [136.507621, 136.507622] | 1 |
| 15 | B | 31 | [152.007995, 152.007996] | 1 |
| 16 | B | 33 | [168.236077, 168.236078] | 1 |
| 17 | B | 35 | [185.182706, 185.182707] | 1 |
| 18 | B | 37 | [202.840240, 202.840241] | 1 |
| 19 | B | 39 | [221.202303, 221.202304] | 1 |
| 20 | B | 41 | [240.263562, 240.263563] | 1 |
| 21 | A | 41 | [259.979622, 259.979623] | 2 |

At N=21, A saves [0.039926,0.039927] over B. Combined with the earlier N≤13 sweep, B uniquely wins at fixed D=12 throughout N=9,…,20. These finite enumerations make no classification at N>21.

## Completeness and numeric verification

1. For a path histogram h and a rational price x≥0 compute intervals for G(x)=Σhₖ 2√(k+1/2+x) and T(x)=Σhₖ/√(k+1/2+x). Scaled integer square root at 10¹⁰ and explicit rational square inequalities enclose every term. For a binding deadline select a dyadic x with certified T(x)≤D. Then G(x)−xD ≤ optimal energy ≤ G(x)−xT(x). The right-hand side comes from a feasible set of edge times. The free schedule uses x=0.
2. Use the smallest certified upper bound U of A, B and C as an incumbent. Independently pick a nonnegative pruning price p (zero for free clocks, otherwise the mean of the A and B test prices). For **every** schedule of energy ≤U satisfying the deadline, Σ2√(m+p) ≤ E+pT ≤ U+pD. This inequality does not require that a single price has zero global duality gap.
3. Give each edge the integer weight floor(10¹⁰·2√(m+p)), and use inclusive integer cutoff ceil(10¹⁰(U+pD)). Run Dijkstra from the goal, with all potentials capped at cutoff+1. Recheck h(goal)=0 and h(s)≤w(s,u)+h(u) for every directed edge. Thus a prefix with accumulated cost v plus its current potential exceeding the cutoff cannot lead to a competitive complete walk. The 21-node run checks 23,068,672 directed edges over 2,097,152 masks.
4. Enumerate every prefix satisfying this lower bound, including walks revisiting states; each positive weight bounds the depth. Stop at the first goal visit, since continuing beyond it strictly increases energy. Group complete walks by edge-class histogram. For every histogram validate a concrete witness and rigorously bound its optimized energy by step 1. Distinct histograms have disjoint winner-versus-competitor intervals on these instances. Walks with the same histogram share the same value. The count in each winning histogram yields the multiplicity.

The interval endpoints, clipped potential checks and walk counts are CPU certificates. The bridge from these finite quantities to optimization over real edge durations uses the inequalities above. No C++ kernel or bulk state enumeration is claimed as Lean-verified.
