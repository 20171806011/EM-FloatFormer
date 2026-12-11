# Exact error radius for an unwrapped relative-phase query

The [binary island result](https://github.com/20171806011/EM-FloatFormer/commit/b45666481aa83b7c4363db5f7e9909d4a90d1737) counts coherent links. For real-valued differences, topology alone cannot determine accuracy. This theorem applies only after the phase branch is independently resolved. It does not unwrap phase, assume a small true range, or claim a bound for circular loss.

Let every vertex have a real value x_v. An oriented edge e=(u,v) reports a reading y_e of x_v−x_u. On ordinary nonerased edges the absolute error is at most a known nonnegative w_e; at most t nonerased reports may be arbitrary. At most s edge reports are erased and recognized as such. The graph is an undirected multigraph with known read orientations, and there are no other priors or cross-edge restrictions. A late query asks x_q−x_p. Loss is the worst-case absolute error of a point estimate.

**Exact minimax radius** (distance is infinite when disconnected):

    R(p,q) = max over D with |D| ≤ 2t+s of dist_{G−D,w}(p,q).

An estimator may depend on the observed erased set E; conditional on that pattern replace the graph by G−E and the extra deletion budget by 2t. The theorem states a worst case over eligible transcripts, not that the radius for every transcript equals this number.

## Upper and lower bounds

For the upper bound, take any two states consistent with the same report and erase pattern. Delete the erased edges and the union of the two states' candidate corrupted sets. There are at most 2t+s deletions. Every remaining edge constrains the difference between the two states' edge values to at most 2w_e. Sum along the weighted shortest surviving p–q path. The set of possible answers therefore has diameter at most 2R, and the midpoint of its extreme values has error at most R. The estimator can compute extremes by enumerating corrupted sets and checking each remaining directed constraint graph for negative cycles and reading the two directed shortest-path bounds. This is not a polynomial-time claim for variable t. At t=0 no corruption-set enumeration is needed; use the ordinary directed difference-constraint graph. See [Dechter, Meiri and Pearl](https://www.sciencedirect.com/science/article/pii/0004370291900066) for the underlying continuous difference-constraint method.

For the lower bound, fix a worst deletion set D and write d for its surviving distance. Split D into up to s erased edges and two disjoint groups of up to t each. For finite d define h(v)=min(d,dist_{G−D,w}(p,v)), using d for unreachable vertices. This is w_e-Lipschitz on every surviving edge and h(q)−h(p)=d. Use the two worlds x=+h and x=−h. Read zero on all surviving edges. On a dropped but unerased edge, report the exact reading of the minus world if it is charged to the plus world's bad group, and analogously for the other group. The two worlds permit identical reports yet have answers ±d. If p,q disconnect, use any positive d in the clipped construction, giving unbounded worst-case radius. For fixed E use the construction in G−E with no additional erasures.

For example, three parallel independent read channels connect p and q and t=1, s=0. Weights (1,1,1) give radius 1 but (1,1,100) give radius 100, even though both graphs tolerate one arbitrary flipped sign in the previous calibrated binary model. With no faults the best ordinary channel has radius 1 in both. The factor of two on unmarked corruption comes from comparing two compatible worlds; removing only one candidate bad set would give an invalid uncertainty guarantee. Parallel mathematical observations are not made physically independent by duplicating the same cached value.

## Verification

Run `bash reproduce.sh` using Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Five Lean kernel lemmas check the shared-read interval, distance summation step, clipped-distance edge arithmetic, and two-world radius. The graph minimax and shortest-path argument remain written proofs. CPU checks integer two-world witnesses across every simple graph on four vertices for two weight rules and small fault budgets, including disconnected cases and the two multigraph examples. This is synthetic mathematics, not a wrapped-angle result or measured RF accuracy.
