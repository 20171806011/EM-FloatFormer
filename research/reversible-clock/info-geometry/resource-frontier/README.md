# Which geometry retains the deadline?

[Frontier v4](https://github.com/20171806011/EM-FloatFormer/tree/0b12a86b7867ed6351863ecad3fa86b0c4929a23/research/reversible-clock/frontier-v4) treats occupancy, capacity, and installed hardware as different objects. This supplement asks an inverse question: if every supporting-price distance of a clocked computation is known, does that determine its true hard-constraint frontier? **No, even when each exact peak cap can be queried, erase price is varied, and the scalarizations are solved exactly.** There is instead an exact resource-valued path geometry, a precise operational meaning for the information that scalar prices do retain, and an exact nonlinear scalar alternative.

## 1. Exact resource-labelled path geometry

Use a directed graph of *complete* states: legal future moves, duration choices, and costs depend on the state, not on unrecorded path history. A serial edge with a selected clock carries a resource vector `(T,K,R,E)`: elapsed time, peak simultaneously occupied capacity, additive count of elective reset operations, and base energy before a chosen per-reset surcharge. Include the complete occupancy across an edge, not just a convenient subset. Label sets can be continuous. Concatenation at a matching state uses

    (T,K,R,E) ⊙ (T',K',R',E') = (T+T', max(K,K'), R+R', E+E').

Thus the path region is a resource-labelled reachability relation. Extend coordinatewise domination upward to describe *budgets*: a region A means that every coordinatewise larger budget is also feasible. For alternative routes use union; for concatenation take the upward closure of all pairwise ⊙ products. Multiplication distributes over union, is associative, and has the upward closure of the zero tuple as identity; the empty set is the zero. Exactness follows because concatenation works on matching complete states and these labels are exactly the four rules for physical composition. At a nonempty vertex an actual zero-move route still occupies that vertex: label it (0, occ(v), 0, 0), which acts as identity on incident physical routes since their peaks already include occ(v); the abstract zero tuple is the algebraic identity. Pareto-dominated partial labels can be removed without changing the enclosing region or future feasible optimal costs; multiplication is coordinatewise monotone. For a hard peak cap M, filtering is local and exact because max(K,K')≤M iff both K,K'≤M. To recover hard value, take the lower endpoint in the energy coordinate subject to T≤D, K≤M, R≤r, or minimize E+κR there if pricing resets as well. Use infimum when necessary.

The formula is **not** a runtime guarantee or a finite representation on all graphs; even finite-state continuous-clock regions need not be finite. Interleaving is already part of the graph if legal, not an independently justified composition principle for arbitrary modules. Clock-switch costs require extending the state (e.g. previous clock setting), hidden error history likewise, and rate-sensitive budgets require adding the right physical variables. A fixed common price after filtering on K does send this algebra to min-plus: inf of E+λT+κR over alternatives is the minimum and over concatenation is the sum. It is a correct geodesic for that priced objective, not a faithful representation of resource-labelled reachability.

## 2. What all supporting prices recover, and when that is enough

Fix a hard M and let A_M be the set of attained triples (T,R,E). For λ,κ≥0, record g_M(λ,κ)=inf_{A_M}(E+λT+κR). These observations recover precisely the closed upper convex envelope

    H_M = closure(conv(A_M + R_+^3))
        = intersection over λ,κ≥0 of { E+λT+κR ≥ g_M(λ,κ) }.

Forward inclusion is immediate. Conversely separate any point outside the closed convex upper set by a strict lower support inequality; the normal must be nonnegative coordinatewise because the set is closed under upward shifts of each coordinate. If the energy component of the separating normal is zero, add ε>0 to that component; the infimum on A_M cannot decrease because actual E≥0, and the separated point still strictly violates for sufficiently small ε. Normalize that energy coefficient to 1. The infeasible case A_M empty is read as +∞. This proof includes support planes that are not exposed facets and requires no exchange of a discrete path minimum and a single multiplier maximum. It proves unique recovery of H_M, not of A_M. The original *budget* region is recoverable by this particular formula whenever its upward hull is closed and convex; otherwise the formula supplies a relaxation, even though some specific budgets may still be exact.

There is an operational setting where convexification is correct. Declare independent repetitions of the *same* interface with output collected externally or otherwise cleared in the declared per-copy resource schedule. Each copy is feasible on the same fixed cap M, copies run serially, and time, reset, and energy budgets apply to the **mean per copy**, not each copy individually. Budget points obtained by averaging across finitely many copies, followed by limits, are exactly H_M. Indeed such averages are convex combinations with rational copy fractions; conversely rational approximations to any finite real combination give such repetition averages, and up-closure accounts for unused budget. This statement is about closed asymptotic budget sets, not an assertion that an irrational proportion is attainable by one finite batch. If the physical interface adds an overhead per copy, include it; it is not an end effect. Peak memory remains the **maximum** across copies, so a high-cap copy cannot be averaged into physical feasibility on a smaller machine. This is a general interface theorem, not the particular priced-block proof for line graphs in [frontier v3](https://github.com/20171806011/EM-FloatFormer/tree/9219b5ded631422ce9c07ac594e93e7b1fc8da53/research/reversible-clock/frontier-v3).

## 3. Identical prices, different true frontier: constructive obstruction

Two small serial configuration graphs share a directed prefix from source (occupancy 0) through a state with occupancy 13 to a junction with occupancy 1. Their two prefix coefficients α are 15/2 and 8. An edge between occupancies k,k' with coefficient α takes any clock t>0 and costs α/t+(k+k')t/2. All paths end at the same destination occupancy 1. Graph X then permits route A or C; graph Y additionally permits B. Each uses only two equal-coefficient edges with a private intermediate state, of occupancy 13 for A, 5 for B, and 1 for C; the total price-optimizing clock and hard deadline curves of these two edges equal those of a single aggregate step with the following coefficients (equal halves of the aggregate time achieve the two-edge minimum):

| route | aggregate α | retention β | minimum priced square divided by 4 |
|---|---:|---:|---|
| A | 2 | 7 | 2(7+λ) |
| C | 8 | 1 | 8(1+λ) |
| B | 49/12 | 3 | (49/12)(3+λ) |

This is an abstract weighted serial configuration graph, with macro moves permitted to allocate a block of storage, **not** a claimed embedding into the elementary-toggle positive-predecessor pebble model. There are no elective resets in this witness (all reset prices are observationally identical); the theorem in §2 covers optional resets.

Every route has peak 13 because of the common prefix. Let a,b,c denote the fourth-column entries. The exact identity `b=(2a+c)/3+(λ+3)/12>min(a,c)` holds for every λ≥0, so B is strictly invisible to *all* supporting-price observations. The two graphs therefore have identical g_M for every cap M, time λ and reset κ, including identical infeasibility below cap 13. Even adding any common peak surcharge cannot distinguish them here.

At deadline D=3 they differ. At λ=1 prefix preferred times are 1,1, priced costs 15,16. A and C each have priced cost 8 after the prefix, and aggregate preferred times 1/2 and 2 respectively. Their ordinary work-plus-retention energies at these clocks are 73/2 and 35, at total times 5/2 and 4. The scalar lower certificate 39−D=36 is exact after convexification: take **two A copies and one C** at those clocks for mean time 3, mean energy 36, and the same cap 13 in the declared independent-copy model. Hence no higher common-price bound is possible.

For a *single* run of X, each two-edge branch can be assumed split equally (or only costs more). Write T≤3 for the resulting three-stage clock sum, and T* for 5/2 or 4 according to route. At λ=1 complete each stage's square. If its preferred clock is a and w=β+1, its priced excess is w(t−a)^2/t. All w≥2, so weighted Cauchy bounds the cumulative excess below by 2(T−T*)²/T ≥ (2/3)(T−T*)². Consequently

    E − 36 ≥ (3−T) + (2/3)(T−T*)²
           ≥ 1/6 for A, or 2/3 for C.

The latter inequalities follow by completing a square in 3−T≥0. For Y, choose both prefix times one and both B edge times one-half; this delivers at time 3 and costs 433/12=36+1/12. The preferred priced B energy after the prefix is 2√(49/3)>8, so B's hard value is strictly greater than 36 nonetheless. Thus the Y optimum is an unsupported B schedule and

    36 < hard_Y(3) ≤ 433/12 < 217/6 ≤ hard_X(3).

This is not just one graph's Lagrangian gap: even observing every scalar price cannot distinguish **two distinct hard frontiers**, and the omitted route never wins at any supporting price. The scalar result 36 is correct for the genuinely different many-copy mixed problem.

## 4. An exact nonlinear scalar alternative without convexity

Assume a fixed timed-path model with freely compressible positive durations, E=X+Y+F, X=Σα_i/t_i≥0, Y=Σβ_i t_i≥0, F≥0 unchanged by time rescaling (e.g. fixed reset charges). Keep peak and other non-time conditions hard for now. Let D>0 and let U be any known upper bound from a feasible schedule. Then minimizing the **lateness-hinge** objective

    E + p max(T−D,0)     with p≥U/D

has exactly the same optimal value as the hard deadline. Indeed candidates with objective>U are irrelevant. If another candidate is late, E≤U and compress its clocks by q=D/T. Its feasible energy is X/q+qY+F ≤(T/D)E≤E+p(T−D). Thus no penalized late candidate can undercut the hard optimum (the conclusion also holds for infima). Any p>U/D rules out lateness at an attained minimum. For integer peak and erase caps add separate hinge penalties on their excesses; a fee >U for one unit is sufficient to rule out any violation, because base/time penalty terms are nonnegative. A hinge on *total* time is a terminal cost, not a constant local toll: exact scalar search again requires adding elapsed time to the state or retaining resource regions. The guarantee can fail with irreducible primitive durations or unmodelled rescaling effects. The proof neither measures physical energy nor recommends dynamic clock regimes on real hardware without calibration.

## Reproduction and formal scope

`bash reproduce.sh` runs Python 3 exact rational graph/clock checks, Lean 4.36 `--trust=0`, and independent `leanchecker` with the matching mathlib build available on LEAN_PATH. Fourteen named Lean declarations cover resource composition, monotonicity/cap, strict price invisibility, exact completing-square and weighted-Cauchy steps, certified hard gap arithmetic, and the two inequalities in the finite lateness theorem. The interval-domain semiring lift, finite-dimensional separation, interface mixing and schedule-level constructions are written proofs, not all formalized end-to-end. CPU checks are rational structural checks and small tests, not substitutes for general proofs or hardware measurements.
