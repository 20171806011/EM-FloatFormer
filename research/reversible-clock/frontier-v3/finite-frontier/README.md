# Occupancy profiles give an exact finite memory–deadline–energy frontier

**A complete slice.** In the normalized 12-node clean reversible line, a capacity of 4 cannot finish. At capacities 5–11, each capacity has one globally optimal *occupancy histogram for all positive deadlines*. At capacity 12 the globally optimal histogram switches exactly once, at **10.198594 < D* < 10.198595**. A single switch is not a general pairwise law: two simple legal routes on a 24-node line reverse order at least twice. These statements are about model energy, not physical joules.

The [model and fixed-route clock theorem](https://github.com/20171806011/EM-FloatFormer/tree/ac5089a7454dcaae6f1193e8de29909a3387aa9d/research/reversible-clock) and [v2's state recurrence and asymptotic law](https://github.com/20171806011/EM-FloatFormer/tree/9b0bc481d3d9b73d4a7c383e9f91f73ee70c652f/research/reversible-clock/frontier-v2) are unchanged. This adds a route-level dominance equivalence, finite switch bound and executable all-deadline capacity certificate, not a new chips claim or efficient polynomial-time pebbling solver.

## 1. One exact relation (no shared-price assumption)

The source cell is permanent and free. Starting from no live computed nodes, toggle one line node whose predecessor is present; end with node N alone. An edge between k and k+1 live nodes has retention m=k+1/2, uses peak k+1, and at duration t>0 costs 1/t+mt. Total duration is **at most** D>0; idle time after finishing is not priced. A histogram h counts how many times each level m is traversed. Given capacity M, let H_M be any finite set of feasible, terminal histograms covering all paths by dominance: each omitted one is no better at any deadline than a retained one. Then precisely

    E*(N,M,D) = min_{h in H_M} max_{l>=0} [ F_h(l) - l D ],
    F_h(l) = 2 sum_j h_j sqrt(l+m_j).

The value is +infinity when unreachable. Simple paths suffice: removing a repeated-state loop preserves legality, decreases time and strictly saves energy. For a single nonempty path, the optimal clocks at l are t_j=1/sqrt(l+m_j), with total T_h(l)=sum h_j/sqrt(l+m_j). If T_h(0)<=D use l=0, otherwise the unique T_h(l)=D. Completion at T_h(l) also gives F_h(l)=min_{d>0}(V_h(d)+l d), where V_h is the fixed-route energy. Thus the max is individually attained. The order of min and max above is essential: v1 already gives a strict gap after exchanging them.

**Exact all-deadline pruning.** V_a(D)<=V_b(D) for every D>0 iff F_a(l)<=F_b(l) for every l>=0. One direction takes the minimum over d of each V(d)+l d; the other compares the individual maxima. For the two profiles only, this bidirectional statement is exact. On appending the same feasible continuation, price curves add, preserving the order. Uniformly adding r>=0 resident cells on every old step shifts l to l+r and preserves it. Capacity still must be respected: compare feasible labels at a common state and capacity, or require that the replacing prefix peak be no larger when retaining labels across capacities. Repeated states after replacement are harmless since cycles can be deleted. Do not transfer this criterion to a different elapsed-time energy cost, stateful switching cost or deadline equality with forced waits.

The formula extends to a finite serial graph of operations with time-independent powers p_e>0 and finite-time coefficients a_e>0, energy a_e/t+p_e t, by putting a weight sum(sqrt(a_e)) at every distinct p_e. A capacity bound is checked on the *actual* graph states/edges, not inferred from a weight. Each fixed path still has independently tunable times. All algebraic-decision statements below assume algebraic input coefficients, as the normalized line has. For common a,gamma>0 and retention gamma*m, the line formula scales to sqrt(a*gamma) times the normalized E* at deadline D*sqrt(gamma/a).

## 2. How many comparisons and switches can be necessary?

Coalesce equal levels and delete zero differences. For s>=1 distinct m_j>0, nonzero real c_j, and exponent p not a nonnegative integer, sum_j c_j(x+m_j)^p has **at most s−1 distinct zeros** on x>=0. Divide by (x+b)^p, b one chosen level. The derivative of the normalized sum is

    p / ((x+b)^p (x+b)) * sum_{m_j != b} c_j (b-m_j) (x+m_j)^(p-1).

The prefactor never vanishes, remaining coefficients are nonzero, and the base case has no root. Rolle's theorem between consecutive distinct zeros completes the induction. The full finite-list distinct-root statement is kernel-checked for positive shifts, including p=+1/2 and −1/2. Equal histograms have identical curves and should not be counted twice.

* **Finite exact dominance test:** for price dominance take p=1/2 and normalize the signed difference by the positive pivot factor. Compare its sign at x=0, its limit sum c_j as x tends to infinity, and all strictly positive zeros of the compressed derivative numerator. For s>=2 there are at most s−2 interior candidates; s=1 has constant normalized sign. If all signs are nonpositive the comparison holds everywhere, otherwise it does not. This counts candidate comparisons, **not** arithmetic complexity. The candidates and their signs can be found by real algebraic elimination: introduce y_j>0 with y_j²=x+m_j; for the derivative (p−1=−1/2) clear the positive product of the y_j. Isolate all real roots of this semialgebraic one-variable set, retaining the positive-root side conditions; squaring alone can create spurious roots. The general algebraic isolator is not implemented by this package.
* **Finite switch theorem for hard deadlines:** before both routes have reached their free clocks, equal derivatives of V_a and V_b require both multipliers equal and strictly positive. Indeed V'_h(D)=−l_h(D) on both sides of its free deadline (continuity at the join follows from l→0). Hence any such equality yields T_a(l)=T_b(l), a zero of the signed power sum of exponent −1/2. Distinct shared multipliers give distinct common deadlines since each active T_h is strictly decreasing. There are at most s−1 derivative equalities in 0<D<max(T_a(0),T_b(0)). Rolle now gives at most s distinct equal-energy deadlines on 0<D<=that cutoff. Thereafter both are constant: ties may persist on an interval and are not repeated switches. In particular there are at most s strict order reversals. This is an upper bound, not claimed sharp for every s. Finite feasible profile sets thus yield finitely many phases (including ties on free-clock tails); this does not say any arbitrary two routes cross just once.
* **Reusable one-crossing sufficient condition:** if all cumulative low-to-high counts of b−a are nonnegative and some is positive, T_b(l)>T_a(l) at every l, by summation by parts with strictly decreasing positive weights 1/sqrt(l+m_j). Then V_b−V_a strictly decreases until both idle and is constant thereafter. Also (F_b−F_a)'=T_b−T_a; if F_b(0)>F_a(0), then b is strictly worse everywhere. This inexpensive conditional certificate is used below.

## 3. Constructing all-deadline labels without root isolation

On the sorted positive occupancy grid m_1<...<m_K, store a profile signature (sum h_j, sum h_j min(m_j,m_1), ..., sum h_j min(m_j,m_K)). If every entry of a is <= the corresponding entry of b, a dominates. For any l>=0 linearly interpolate f(u)=sqrt(l+u) between 0 and successive m_j. Its successive positive slopes s_i strictly decrease by strict concavity. At all grid arguments the exact interpolant is

    f(0) + s_K min(u,m_K) + sum_{i<K}(s_i−s_{i+1}) min(u,m_i).

Multiplication by h and summation gives price dominance. Distinct histograms with signature order give **strict** price and thus strict deadline dominance: cap coordinates determine the histogram (successive differences give upper tails, and the first cap equals m_1 times total count). At least one strict cap has positive coefficient, even at l=0. Conversely the signature test need not remove every dominated route. The cheap Abel/free-energy check can remove additional profiles.

The queue starts with zero at the empty state. Extend each retained label across every capacity-legal edge, add the corresponding unit histogram, reject if dominated at that state, otherwise insert and remove newly dominated labels. Identical labels share a future; this is not path enumeration. Additivity makes each rejection safe for all continuations. Termination follows because any offered path that repeats a state has a larger signature than its prefix at that state; if the prefix has since been removed, a transitive dominating label remains there. Only finitely many simple walks can be inserted. No assumption is needed about the capacity-deadline order of operations. The replay independently verifies that every retained nonterminal label's every possible extension is covered at its successor (a Bellman inclusion check), and that terminal labels form an antichain. A separate unpruned DFS verifies coverage for all 7,014 complete simple routes over the 1–5 node/capacity test range. Larger graphs can still have many labels; the finite formula is not a general polynomial-time algorithm.

## 4. Complete twelve-node diagram, for all real D>0

Run the closure separately at each capacity. Apply Abel plus an outward lower bound on F_b(0)−F_a(0) to compare remaining labels. Unique here means *histogram*, not route; for any winning histogram the formula in §1 gives the exact energy and per-level clocks.

| Capacity M | Labels after cap-signature pruning | Globally optimal histogram (low to high) |
|---|---:|---|
| 1–4 | 0 | No feasible clean schedule. |
| 5 | 2 | (1,4,10,14,10), 39 moves. |
| 6 | 1 | (1,4,8,12,8,2), 35. |
| 7 | 1 | (1,4,8,10,6,2,2), 33. |
| 8 | 1 | (1,4,8,8,4,2,2,2), 31. |
| 9 | 2 | (1,4,8,6,2,2,2,2,2), 29. |
| 10 | 3 | (1,4,6,4,2,2,2,2,2,2), 27. |
| 11 | 4 | (1,4,4,2,2,2,2,2,2,2,2), 25. |
| 12 or more | 5 | Before D*: (1,2,2,2,2,2,2,2,2,2,2,2), 23. After D*: the M=11 histogram (last bin zero), 25. At D* exactly both. |

At full capacity the three additional survivors are strictly dominated by the 25-move profile B. B−A has nonnegative cumulative counts with positive total; B is more expensive at tight deadlines but has lower free energy. Hence the monotonic derivative comparison in §2 guarantees a unique switch. Independent rational certificates at D=10.198594 and D=10.198595 have strict opposite signs. In particular the twelfth available slot strictly reduces minimum energy below the switch and does nothing **at or above** it. It is capacity, not a promise to keep an unused slot powered. The v1/v2 cap-12 winners at D=12 agree; the whole M-by-continuous-D table is the additional result.

## 5. Why the previous switch theorem is not a universal pairwise law

The code supplies two complete simple clean 24-node routes, both feasible at the **same** capacity M=19. Route A has 149 moves (peak 19); B has 151 (peak 9). No repeated configurations or irreversible clears occur. The exact rational enclosures below compare separately optimized route energies.

| D | V_A(D)−V_B(D) interval | Strictly cheaper |
|---:|---:|---|
| 32 | [−6.1183, −6.1182] | A |
| 50 | [+1.0060, +1.0061] | B |
| 80 | [−1.0011, −1.0010] | A |

By continuity there are at least two switches. The example **does not** establish these routes' global optimality, count all their crossings, contradict v1's theorem relative to the direct A of *that* paper, or establish that the optimal peak is nonmonotone. The names A/B in this section refer only to these two witness routes. No original hardware measurements are used.

## Reproduction and formalization boundary

Run `bash reproduce.sh` with Python 3.10+, Lean 4.36.0/leanchecker plus a built mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; set PATH and LEAN_PATH to that environment. No network required. `python3 -B verify.py` alone executes the byte-reproducible integer/rational graph and arithmetic checks. For a selected price l=k/Q, floors of Q/sqrt(m+l) give feasible primal times after integer bisection; rounding 2 sqrt(m+l) down per step gives a dual lower bound. The free-energy sign certificate rounds each positive/negative radical in the conservative direction. No floating point or root estimate is accepted as a proof. CPU.txt prints displayed intervals as integer multiples of 10^−4; last switch bracket is separately in millionths of a time unit.

Profiles.lean has 19 named statements: it proves the two-sided exact-order transfer under touch/minorant hypotheses, extension and finite cap comparisons, single-step price minorant, derivative of the normalized power sum, full Rolle induction and signed-power distinct-root bound with both exponents, and evaluates legality and simplicity of both 24-node routes. The fixed-route convex dual identity used in §1 is derived as in the linked predecessor. Endpoint extrema/phase interpretation, global envelope/queue correctness and Abel arguments are written proofs; the graph enumerations and rational numerical enclosures are independently executable Python, **not** formalized end to end in Lean. The mathematical conclusion is conditional on this serial retention model, not a global novelty or wall-plug saving claim.
