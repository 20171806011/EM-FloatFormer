# When separate reversible modules really compose

This is a frontier theorem for a useful product class of the [v2 heterogeneous Boolean DAG model](https://github.com/20171806011/EM-FloatFormer/blob/9b0bc481d3d9b73d4a7c383e9f91f73ee70c652f/research/reversible-clock/frontier-v2/dag/README.md). It also gives a clean, six-site reversible DAG where independence alone does **not** justify solving modules one at a time: interleaving is strictly cheaper for every positive deadline, and a weight change makes interleaving feasible with one less slot of capacity. No chip claims.

## Model

A serial machine works on k disjoint reversible modules. They can share a permanently available read-only anchor (or a fixed set of such inputs), but each move changes exactly one module, and its legality, allowed durations, and reciprocal-time work coefficient α_i>0 depend only on that module's local transition. Each module goes from empty to a fixed output state; an arbitrary set of local temporary sites may come and go. The live size is nonnegative and additive across modules; zero denotes empty and the final live size is w_j. For one move of duration τ>0 the energy is α_i/τ+γmτ with γ≥0 and m the average total live size of its endpoints. Capacity M bounds both endpoint live sizes; deadline D bounds the sum of all durations. Billing stops at delivery. If the shared anchors themselves have fixed nonzero size/power, charge them once as a common baseline throughout.

The following result covers weighted heterogeneous DAGs, including arbitrary branching inside a module, with exactly one unit-weight output, or one output of weight no more than the smallest legal nonempty local live size. It does not assume that graph articulation vertices force clean module order.

## Exact composition theorem

Assume in every module **every nonempty local state has live size at least w_j**, its parked final size. Define F_j(C,t;b) as the infimum energy of completing module j from empty, with local capacity C and time ≤t, when the other modules occupy a fixed baseline b; each local energy is α_i/τ+γ(b+m_local)τ. Infeasible subproblems cost +∞. With b_q = Σ_{r<q}w_{π(r)}, then

    E*(M,D) =
      min over orders π  inf over t_q>0, Σt_q≤D
      Σ_q F_{π(q)}(M−b_q,t_q;b_q).

In other words, solve modules in series with the same physical deadline divided among them, taking both the capacity **and** energy costs of parked outputs into account. This is timed infimal convolution, not the sum of separately D-feasible values. The statement remains valid for a prescribed common discrete menu of allowed positive durations by restricting feasible local durations inside F; this does not add switching costs. The joint optimization over order and budgets need not be efficient.

**Proof.** Project any feasible schedule to each module. In a projected module discard the entire local prefix up to the last return to empty, so its first surviving start is its last departure from empty. (If its goal is empty, just delete that module's moves.) In the original global schedule do not discard anyone else's move during this interval: keep the projected module empty there. The surviving moves still start with exactly the right local state, and their legality is independent of other modules. Time cannot increase; retained move energies and total size cannot increase, since only nonnegative size was removed. This shows one may assume every active module stays nonempty after starting.

Sort modules by first surviving start and run their projected moves consecutively in that order, using the original duration of each retained move. On each move of module j every preceding module had already started and stayed nonempty at both endpoints, hence had size at least its final w_r. In the new order those modules occupy exactly their final weights and nothing else; later modules are empty. The same move therefore uses no larger endpoint capacity or midpoint energy, and the total time is unchanged after the initial trimming. This produces a legal serial schedule no worse than any feasible interleaving. Conversely every schedule in the displayed expression concatenates legally with its parked baselines and time budgets and is admitted in the full problem. Take infima. The argument needs only the lower bound on live size after last departure from empty in relevant paths, but positive weighted-site models give the stated simple sufficient condition.

**A closed order rule in a subcase.** If each module is precisely one output-producing primitive of the same size w, and τ is freely chosen, use nonincreasing α_i. For two adjacent modules i,j with existing parked size b, compare their priced values at any common nonnegative time price x. Each primitive contributes 2√α√(x+γm). The i-then-j minus j-then-i difference is

    2(√α_i−√α_j)
     [√(x+γ(b+w/2))−√(x+γ(b+3w/2))].

It is nonpositive when α_i≥α_j; the rest of the route is unchanged. Fixed-route energy is the supremum over x≥0 of its priced value minus xD (choose the duration √(α/(x+γm)) and take x=0 when the deadline is slack; x>0 otherwise). Thus each adjacent swap improves or preserves hard-deadline energy, even though the minimizing route is not in general found by swapping a global min and max. All orders share peak kw. This special rule does not assert separability for unequal widths or multi-step modules.

## Sharp six-site witness when the hypothesis fails

There are two modules A,B; each has a chain x→a→b with x requiring the fixed anchor. The required terminal outputs are **both a and b** per module. Thus x is temporary and each local move is a legitimate reversible pebble toggle with its predecessor present. First take all weights and work coefficients equal to one. Any admissible global schedule has a move at each vertex as follows: per module, the first +x, the last +a, the last +b, and the last −x. The last −x is after last +a, because x is required at that addition and absent at the end. Each of the three noninitial selected moves has local midpoint ≥1.5; +x has midpoint ≥0.5. For a strictly serial order the second module sees the first's parked size 2, and all eight selected midpoints dominate the sorted multiset

    [0.5,1.5,1.5,1.5,2.5,3.5,3.5,3.5].

This bound is attained by local +x,+a,−x,+b in each module. Dominance here means that for any candidate schedule its eight selected durations can be transferred by sorted-midpoint matching to this route, discarding other moves. Equal work coefficients make duration permutation legitimate, time cannot increase, and each new move has no greater energy. Thus even a serial route with extra recomputation cannot improve this optimum.

Now interleave by executing +x,+a,−x of A, then +x,+a,−x of B, then +b of A, then +b of B. This legal schedule has peak 4 and sorted midpoints

    [0.5,1.5,1.5,1.5,2.5,2.5,2.5,3.5].

This is the **global** optimum over every timed route, not just one alternative. Delete excursions returning to local empty as in the theorem (nonnegative initial size alone is enough for that deletion). Name the first surviving module A. The three noninitial selected moves of B each have midpoint ≥2.5, because A stays nonempty. The first move of B, plus the three noninitial selected moves of A, have midpoint ≥1.5. There is one further selected move of midpoint ≥2.5: if one of the three noninitial selected moves of A occurs after the start of B, that move qualifies; otherwise A is already parked with size 2 before B starts and the first move of B qualifies. The last global move is a selected move (last +a, last +b, or last −x), finishing at size 4, so its midpoint is ≥3.5. The eight selected midpoints dominate the second sorted vector. Matching those clocks proves global optimality for every D>0 at all M≥4. At γ>0, matching the optimized strictly serial durations to the interleaving strictly lowers two positive-duration retention terms, so the strict loss from serialized scheduling holds for every D>0. Fixed-route clock minima are attained: positive reciprocal work diverges as any duration approaches zero, and the finite deadline bounds durations above. No feasibility below M=4 because the final outputs alone weigh 4.

**Capacity failure with the same DAG.** Give each temporary x weight 2 but keep each output weight 1. At last +a of any module, that module reaches a local size at least 3. For a strictly serial schedule completing the other module first, the total therefore needs at least 3+2=5. This is attained by the preceding serial route. In the interleaving, stage A needs 3, stage B needs 3+1, and delivering both b outputs needs at most 2+2; the capacity is **exactly 4**, matching the final footprint. At cap 4 no serialized solution exists, while the mixed route is feasible at any D>0 with unconstrained positive clocks. This shows why two independent module success conditions cannot always be compressed into completed-output frontiers. A useful refinement in this example is to expose the light retained checkpoint {a} as another interface state.

## Replay and coverage

Run `bash reproduce.sh` with Python 3 standard library, Lean 4.36.0, the matching built mathlib on LEAN_PATH (revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842), and leanchecker on PATH. Python verifies explicit legal DAG toggles, both witness histograms and capacity transitions; graph shortest-path oracles use integer square-root rounding of priced edge costs, so those grid checks are independent combinatorial regressions, not continuous-clock proofs. 336 singleton-output composition cases include uneven live weights, direction-specific work, and infeasible caps; 24 settings check the complete six-site state graph and proposed best witness. The proofs above give the time-uniform comparison; the program does not approximate any global hard-deadline conclusion from sampled price comparisons.

Ten declarations are checked by the Lean kernel and leanchecker: weighted summation/parked comparison, capacity preservation, clock and finite-energy monotonicity, exact histogram comparison, its sorted-threshold certificate, the one-primitive adjacent-order inequality, and exact weighted peak arithmetic. Projection/trimming, scheduling correspondence and the witness's graph-level selection proof are written, not asserted as end-to-end formalized theorems.
