# Extra memory has no universal diminishing-returns law

For clean, serial reversible evaluation of an indegree-two DAG, an extra available memory slot can save **over six times more energy** than the immediately previous slot. The comparisons below use the same finite deadline and the same physical cost *model* at each capacity; these are not electrical measurements. There is a positive general restriction too: under sufficiently tight deadlines no feasible adjacent capacities can tie.

This is a capacity follow-up to [the reversible-clock model](https://github.com/20171806011/EM-FloatFormer/tree/ac5089a7454dcaae6f1193e8de29909a3387aa9d/research/reversible-clock) and [the finite line/DAG frontier](https://github.com/20171806011/EM-FloatFormer/tree/9b0bc481d3d9b73d4a7c383e9f91f73ee70c652f/research/reversible-clock/frontier-v2). The capacity constraint is a limit on **live** nodes, not a claim about installed bank standby.

## Model

The DAG has N computed vertices of unit memory size; the designated output is its unique sink and every computed vertex is an ancestor of, or equals, that output. External source inputs are permanently available and free. Start with none of the computed vertices live and finish with just the output live. A single vertex can be put down or reversed (removed) when all its declared parents are live. No erasure, copying, in-place operation, parallel execution, or extra register beyond the graph states. For each step taking time t>0, its energy is alpha/t + gamma*m*t for common alpha,gamma>0, where m is the average of the two endpoint live counts. The hard deadline bounds the total elapsed time; unused time after completion costs nothing. Write E_M(D) for the minimum under maximum live count M. The fixtures below set alpha=gamma=1.

## All-DAG one-slot theorem

If M<N and a clean path is feasible at M, the minimum *number of moves* drops by at least two at M+1. Also, for every D>0,

    E_M(D) - E_(M+1)(D) > 2*sqrt(10*alpha*gamma) - gamma*D.

In particular, for D≤2*sqrt(10*alpha/gamma) every adjacent pair of feasible capacities up to N has strictly positive marginal gain. This is a sufficient short-deadline range, not asserted sharp.

**Finding the pair.** A positive-cost clock-optimal path is simple: deleting a repeated-state excursion preserves the rest of the path and strictly lowers energy/time. Existence follows by optimizing each of the finitely many simple paths (energy diverges as any step time tends to zero) and selecting a minimum. For any path, no computed vertex can be skipped altogether because the sink is produced from its graph ancestors. If every vertex were placed just once, each internal vertex would have one live interval. Whenever an internal child is live at first output placement, its parents are required at both its placement before that moment and its eventual cleanup afterwards, so each such parent is also live at output placement. For the output itself, the placement rule directly supplies live parents. Induction backwards from the sink gives all N vertices live just after the first output placement. Thus any M<N path must re-place some vertex. Take two successive toggles on that vertex consisting of its removal and then its next placement.

**Editing the route.** Delete the two moves and keep the vertex live between them. All remaining toggles in the affected interval are on other vertices. Adding one live vertex cannot make their positive prerequisites false. This is a legal path using at most M+1 live slots, with the same start and finish. This argument already proves the move-count claim for a shortest path. It can create repeated states, which pose no problem for feasibility; discarding any loops would only improve the bound.

**Accounting.** Let x,y>0 be the deleted clocks and Delta=x+y. In a simple original path, neither removed move touches the empty state, since empty occurred only at the start and the selected moves have earlier placement of their vertex. Each removed move had m≥3/2. Keep all other durations unchanged. If the intervening duration is R, then R+Delta<D: at least the vertex's earlier positive placement duration lies outside this interval and the whole path obeys D. Exactly one extra cell is held throughout those intervening moves, at additional energy gamma*R. By 1/x+1/y≥4/Delta (equivalently (x-y)^2≥0), energy saved is at least 4*alpha/Delta+(3/2)*gamma*Delta−gamma*R, strictly above 4*alpha/Delta+(5/2)*gamma*Delta−gamma*D, which is at least 2*sqrt(10*alpha*gamma)−gamma*D. Apply the construction to a clock-optimal M path. This is a fixed hard-deadline comparison, not minimization of a shared time price.

The theorem does not say gains shrink, does not rule out plateaus outside this sufficient range, and relies on positive prerequisites, reversible removal with the same prerequisites, common alpha, uniform unit weights and the midpoint cost. A changed fault model, erasures, memory controls, a capacity-dependent standby penalty, or occupancy-dependent switching alpha may invalidate the accounting.

## Counterexamples at fixed finite D=100

A parent mask has bit i set precisely for each zero-based parent i; the last vertex is the output.

| DAG | Parent masks | M | Global minimum energy (rounded presentation) |
|---|---|---|---|
| Six vertices | [0,1,3,4,8,24] | 4 | 45.1524680416 |
| same | same | 5 | 42.4142146099 |
| same | same | 6 | 37.9871760357 |
| Ten vertices | [0,1,3,3,12,16,48,64,160,256] | 6 | 96.8532899772 |
| same | same | 7 | 95.8277941985 |
| same | same | 8 | 88.9161324547 |

The six-node marginal gains are ≈2.7382534317 then ≈4.4270385742 (second more than 8/5 of first). Its second minus first is in [1.688785142546, 1.688785142598]. The ten-node gains are ≈1.0254957787 then ≈6.9116617438 (second more than six times first). Both compare three **feasible** capacities; no infinite-energy case is used. Do not infer arbitrarily large ratios or an exact skipped-capacity example from these finite fixtures. Within the specified ancestor-closed indegree-at-most-two class, six vertices are minimal for a triple counterexample: independent CPU enumeration of all 101 topologically ordered DAGs on 1–5 vertices has **no three consecutive feasible capacities**. Every unlabeled acyclic instance has a topological order with its unique sink last. Feasibility in this clock model is independent of positive D (arbitrarily short clocks are legal, albeit costly).

**Global certificates.** Every path pays at least the sum of per-edge free minima 2*sqrt(m), even with a deadline. For each cap the verifier brackets these weights by adjacent integers divided by 10^12, checks the square bounds, and obtains a lower bound from integer node potentials rechecked against *every reachable legal edge*. An independently replayed upper-rounded path gives an upper bound: set each clock to 1/sqrt(m) and note its time is bounded by length*sqrt(2)<100 on every printed witness. Thus the tight intervals do not rely on approximate clock optimization, assumed global route identities, or a deadline interchange. `CPU.txt` records endpoints, graph sizes and the six-node witness paths; the Python script regenerates the ten-node witnesses and checks them internally.

## Reproduction and Lean boundary

Run `bash reproduce.sh` with Python 3.10+, Lean 4.36.0, `leanchecker`, and built mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, setting PATH and LEAN_PATH appropriately. It validates the manifest, reruns the exact CPU certificates and all 11 named Lean declarations, compares the exact axiom transcript, and uses `leanchecker`. `python3 -B verify.py` alone replays the full integer graph calculation (no network or external dependency).

Kernel coverage: positive-precondition monotonicity, commute-with-kept-bit identity, the local lifetime interval implication, exact inverse-pair and scalar-saving inequalities/strict deadline implication, valid six-node upper paths, the conditional arithmetic separating the certified bounds, and the abstract edge-potential-to-walk lower-bound lemma. Whole-DAG path editing/ancestry, reachability enumeration, numeric potential generation, and transfer to the continuous graph optimum use the written proof and exact CPU certificates, **not** fully formalized Lean semantics. No hardware, literature priority, or all-DAG diminishing-returns converse is claimed.
