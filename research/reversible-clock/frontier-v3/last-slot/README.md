# Exact value of the last memory slot, at every deadline

For the homogeneous, serial, zero-erasure reversible line, two explicit routes determine **exactly what the last memory slot is worth**, even though a global hard-deadline optimum need not be recovered by minimizing at any common time price.

Let E_M(N,D) be the minimum normalized energy at positive deadline D when at most M nodes are present. For every N≥4,

    E_{N−1}(N,D) − E_N(N,D) = max(0, E_B(D) − E_A(D)).

Here A is the shortest route through the full configuration. Route B builds 1,2, removes 1, and builds 3,…,N−1; it then builds N, and reverses its initial lower-node leg with N held. Its peak is N−1 when N≥4. For N=3 the same sequence is +1,+2,−1,+3,+1,−2,−1 and has peak 3, not 2: a clean three-node output is impossible at cap 2. The A-vs-B comparison and full-capacity claims still apply at N=3; the finite last-slot formula does not. A and B cost only scalar root solves, not a 2^N graph search. **A is globally optimal iff E_A≤E_B.** For N≤8 (in this theorem N≥3), A alone wins at every deadline; for each N≥9 there is one transition D*(N): A alone wins below it, exactly A and B tie at it, and A never wins above it. Just above the switch B alone wins; farther above, neither route need win. Memory M>N is redundant. This is not a formula for every lower capacity, heterogeneous clocks, failed computations, or irreversible erasures.

The model and related exact D=10/12 finite examples are those in the [predecessor](https://github.com/20171806011/EM-FloatFormer/blob/9b0bc481d3d9b73d4a7c383e9f91f73ee70c652f/research/reversible-clock/frontier-v2/README.md). Vertex 0 is permanent/free. Toggle i iff i−1 is present. Start with no counted nodes, end with only N. A move of duration t>0 costs 1/t + m t, m the mean of endpoint occupancies; peak capacity uses the maximum. Total time ≤D; no post-completion charge. If all operations share α>0,γ>0, replace D by D√(γ/α), multiply all reported energies by √(αγ); do not do this with independent per-move coefficients.

## 1. Path clocks and the split at the output

Put w_j(x)=2√(x+j+1/2), x≥0. G_P(x) sums these weights along P, with j the lower endpoint occupancy of each move. T_P(x)=G'_P(x). For each fixed path P its unique optimal times are (x+m_i)^−1/2, where x_P=0 if T_P(0)≤D, and otherwise T_P(x_P)=D. This follows by strict convexity or completing the square separately for each move. In particular E_P=G_P(x_P)−x_PD and E_P≥G_P(x)−xD for all x≥0. A finite graph permits a minimum: discard any repeated configuration and all positive-cost moves between its two appearances, retain the remaining times, then consider only finitely many simple paths.

At a minimum, N is toggled only once. Any early +N,−N pair can be deleted, leaving N absent between those toggles. All intervening lower moves remain legal, their retention cost can only fall, and the deleted moves strictly reduce energy. Splitting a simple such route at +N gives two simple lower-node legs: the prefix from empty to a set S, and the **reversed** suffix from empty to that same S, with N permanently retained on the latter. Let k=|S|=N−1−h. Since N−1∈S and both legs start empty, each leg has placed **every** ancestor 1,…,N−1: by first placement of N−1 its predecessors must already have appeared. Thus each contains at least k+2h moves (ups≥N−1, ups−downs=k).

Each leg must cross every occupancy level from 0 to k at least once upwards. Reserve one such crossing per level. Since the empty lower set occurs only at the start of either simple leg, every surplus crossing has lower occupancy ≥1, i.e. midpoint ≥1.5 forward and ≥2.5 on the reversed suffix carrying N. For

    F(k,x)=w_0(x)+2 sum_{j=1}^k w_j(x),     s(x)=w_1(x)+w_2(x),

the price of the reserved crossings on both legs together with +N is exactly F(k,x). We conclude

    G_P(x) ≥ F(N−1−h,x)+2h s(x).                       (1)

G_A=F(N−1,x), G_B=F(N−2,x)+2s(x); both bounds are attained, respectively at h=0 and h=1. There is no claim of attainability for arbitrary h. At h=0 any path beyond the required histogram is strictly dearer than A at A's own multiplier. With no extras the forced order on both legs gives A. At h=1 equality in (1) for a simple path forces precisely two surplus moves at the first admissible surplus level on each leg. Each leg then has exactly N−1 ups and one down. No node is placed twice. Its sole down must move from two lower nodes to one at midpoint 1.5 before accounting for N; the first placements are 1 then 2. Node 2 cannot be removed: it is either the cut predecessor for N=3 or is still needed to place 3. The leg therefore starts +1,+2,−1 and continues in ascending order, forcing B. Conversely with a positive surplus or a heavier level the inequality is strict.

## 2. Why a two-route test controls the full graph

If E_A≤E_B then at **B's** optimal multiplier x_B the fixed-route inequality gives G_A(x_B)≤G_B(x_B), equivalently w_{N−1}(x_B)≤s(x_B). For any h≥1, subtract F(N−2,x_B) from the right side of (1): relative to B the missing h−1 higher levels on each pass cost at most 2(h−1)s(x_B), and the surplus pays at least that much. Explicitly

    G_P(x_B)−G_B(x_B) ≥ 2 sum_{j=N−h}^{N−2} [s(x_B)−w_j(x_B)] ≥ 0.

When h>1 the sum is strict since w_j<w_{N−1}. Thus E_P≥E_B (strict at h>1); the h=0 exception was already compared at **A's** multiplier. If instead E_A>E_B, the feasible B disproves global optimality of A. The proof uses no min/max swap across paths, and does not assume B minimizes all competitors at all deadlines.

For the memory statement (N≥4, so B is feasible at N−1), every path that reaches full occupancy N anywhere must traverse all N upward levels and all except the first downward levels to finish at occupancy one. Its price contains A's histogram. Extra moves lose strictly at x_A; the unique minimal-length path is A. Hence E_N=min(E_A,E_{N−1}). If E_A≤E_B, paths with peak ≤N−1 must have h≥1, and the certificate at x_B proves E_{N−1}=E_B. Otherwise E_{N−1}≤E_B<E_A. This proves the claimed positive-part marginal. It does not assume a marginal of this shape applies to every additional slot.

## 3. Unique boundary, computable bracket, and finite-size scaling

Let v_j(x)=(x+j+1/2)^−1/2. For x≥0,

    T_B(x)−T_A(x)=2(v_1+v_2−v_{N−1})>0.

Binding prices therefore satisfy x_B>x_A whenever D<T_B(0), including when A is already at zero price. Since E'_P(D)=−x_P(D) (differentiate the attained expression, with derivative 0 on the slack tail), Δ(D)=E_B−E_A is strictly decreasing to T_B(0) and constant thereafter. For D↓0 each E_P=L_P²/D+O(D) by Cauchy–Schwarz and a common feasible clock, so Δ→+∞. Its slack value is 4[√(3/2)+√(5/2)−√(N−1/2)]. This is negative exactly at integer N≥9. This proves the switch claims including A/B uniqueness at equality. For D just above D*, continuity keeps s(x_B)>w_{N−2}(x_B), so the same strict telescoping comparison makes B unique among h≥1; h=0 paths are already no cheaper than A.

For N≥9, G_A and G_B meet at a single positive x_e (the derivative of their difference for B minus A is positive). Let b=N−5/2. Solving √(x+3/2)+√(x+5/2)=√(x+N−1/2) gives

    x_e=[√(4b²+3)−b]/3−2,    T_A(x_e)<D*<T_B(x_e).

Squaring uses positive signs (put z=x+2, b−z>0). At the left endpoint the dual bound is attained exactly by A and not by B; at the right endpoint the converse holds, proving both strict inequalities. In particular x_B(D*)>x_e; and the existence of the one-sided B interval does not require any global common-price exactness.

A sharper large-N consequence is

    D*(N) = 4√(N/3) + (10√3/3)/√N + O(N^−3/2).

Here are details since the O(1/√N) interval alone does *not* give the second coefficient. x_e=N/3−17/6+O(1/N). For x=x_e+O(1), the midpoint quadrature error for ∑(x+j+1/2)^−1/2 versus its integral from j=0 to N is O(N^−3/2) (N times the uniform O(N^−5/2) second-derivative bound). Thus T_A(x_e)=4√(N/3)+(11√3/6)/√N+O(N^−3/2); and T_B(x_e)−T_A(x_e)=3√3/√N+O(N^−3/2). Uniformly for x=x_e+O(1), T'_i(x)=−√3/√N+O(N^−3/2) for i=A,B, by integrating −(x+j)^−3/2, adjusting endpoint weights and the finite B perturbation. Throughout the bracket, the two binding prices are x_e+O(1): by the preceding slope estimate a sufficiently large fixed shift each side covers the O(N^−1/2) bracket. Relative to the common tangent G_i(x_e)−x_e D, the value E_i(D) has excess
    (√N/(2√3))(D−T_i(x_e))²[1+O(1/N)]
by integrating −(x_i(D)−x_e) using that uniform slope. At equality D* the positive distances to the two bracket endpoints therefore have ratio 1+O(1/N); they sum to O(N^−1/2). The switch differs from the arithmetic midpoint by O(N^−3/2), giving the displayed coefficient. This is an asymptotic statement, not a monotonicity claim: certified D*(9)>D*(10).

## 4. Fixed D=12: closed gap, no recurrence of the 19-step mechanism

Finite integer certificates in CPU.txt compare A/B at 3≤N≤32. A is unique for N=3,…,8 and 21,…,32. For N=9,…,20 A loses (the predecessor certifies B itself is unique). All N≥28 follow also from the [published sufficient bound](https://github.com/20171806011/EM-FloatFormer/blob/9b0bc481d3d9b73d4a7c383e9f91f73ee70c652f/research/reversible-clock/frontier-v2/asymptotic/README.md). For completeness: at x_0=(N−5/2)/3 one has 2√(x_0+1/2)=√(x_0+N−1/2)<√(x_0+3/2)+√(x_0+5/2). The convex trapezoid bound gives T_A(x_0)≥4√a+1/(2√a)>12 for a=(N−1)/3≥9: write T_A as twice the trapezoidal sum on j=0,…,N−1 of (a+j)^−1/2 plus the last endpoint. Consequently x_A>x_0, and G_B(x_A)>G_A(x_A), whence E_B>E_A. Together, at D=12 A is the unique full-capacity optimum for **every N≥21**. At N=21 the Nth slot already saves energy: its amount is between 0.03992646 and 0.03992647.

## Reproduction and scope

Run `bash reproduce.sh` with Python 3, Lean 4.36.0, `leanchecker` and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on LEAN_PATH. The stand-alone CPU replay enumerates every simple clean path through 5 nodes, verifies normalized leg histograms/equality and top-pair deletion, checks the B-route peak for N=3 through 256 and the entire reachable cap-two three-node graph, gives 30 finite A/B signs and 16 strict switch brackets, plus the signed gap intervals. Floating point only proposes multipliers and brackets: accepted scalar-energy bounds use integer square roots for directed dual lower bounds, rational shortened feasible times for primal upper bounds, and explicit checks of the time budget. It does not enumerate all graphs at larger N. This is mathematical analysis of a normalized device model, not energy measurements.

Lean verifies the surplus count, spine tail transport (including strict multi-missing exclusion), transfer of a hard-budget lower bound at the rival's own price, the exact positive-part marginal and direct-optimum equivalence from the proved scalar hypotheses, slack sign around the integer cutoff, and elementary switch facts. The leg-to-histogram/equality proof, continuous fixed-route optimizer and envelope calculus, interval-specific CPU calculations and asymptotic expansion are written or executable, not all formalized end-to-end. Reproduction recompiles `Direct.lean` with `--trust=0`, compares all printed axiom dependencies, and runs an independent `leanchecker` pass.
