# Weighted retention-exchange theorem

This generalizes the unit-slot edit in [the DAG marginal theorem](../dag-marginals/README.md). It does not assume a line, a common node width, identical work for creation and reversal, or a common clock. It still assumes a serial schedule of individually reversible operations with **positive prerequisites**: keeping one extra unchanged value live cannot invalidate an already legal step that acts elsewhere. Nothing herein converts work values to device joules.

Each live value v has weight w_v>0, each operation moving v in direction ± has switching cost a_v^±/t with a_v^±>0, and the energy for a move additionally includes γm t for γ>0, where m is the arithmetic mean of its endpoint total live weights. Holding a value does not alter the coefficient for operations on other values. Peak capacity measures the maximum live weight, not installed slots. Billing ends at delivery; D>0 is an upper deadline. The global result below concerns a finite DAG of necessary ancestors of the sole output, all of which are initially absent and finally removed except the output. Permanent external inputs are free and excluded from these weights.

## A keep-versus-recompute certificate

In a feasible timed schedule, choose a matched pair consisting of the reverse deletion of v and its next placement. Denote their times x,y>0 and the total intervening time R. Keep v instead, remove those two moves, and preserve every other clock. The edited schedule is legal with at most w=w_v extra capacity and completes earlier. If the two deleted steps had average live weights m_- and m_+, the exact old-minus-new energy is

```
a_v^-/x + a_v^+/y + γ(m_- x + m_+ y) − γ w R.
```

This is an exact **local** decision rule when comparing those two schedules, not in general a formula for the difference of the global optima. The removed operations are both paid at their original times; newly charged retention occurs only on the intervening operations. This same argument works on a finite state machine wherever the preservation/invariance assumptions actually hold. A loop test that requires absence, a register allocator that aliases the retained value, or switching costs that depend on the full state would require new conditions.

## Global weighted DAG bound

Set b=min_v w_v, W=sum_v w_v, w_max=max_v w_v. Assume cap M is feasible and M<W. In any legal route using M, some ancestor must be deleted and recreated: otherwise the same one-live-interval argument as the [unit-slot theorem](../dag-marginals/README.md) forces all ancestors live just after creating the output. An optimum exists, and may be taken simple (removing a repeated-state cycle saves positive cost). Hence the smaller load at either removed step is at least b; if it were zero, the path would have returned to its initially empty state. Put A_v=√a_v^-+√a_v^+. The edited route is legal at M+w_v and gives the bound
```
E*(M,D) − E*(M+w_v,D)
    > 2 A_v √[γ(b+3 w_v/2)] − γ w_v D
```
for **some** reinserted v in an optimum at M. This identifies an available saving, not a guarantee for every vertex. Proof: with Δ=x+y, Cauchy's inequality gives a_v^-/x+a_v^+/y≥A_v²/Δ. Both removed midpoint weights are at least b+w_v/2. Since a prior positive-duration insertion lies outside the removed interval, R+Δ<D. Substituting the strict bound for R and minimizing A_v²/Δ+γ(b+3w_v/2)Δ over positive Δ gives the result. This proof preserves the hard deadline, does not choose a shared dual price, and uses no distribution over computations.

In particular, let a_min be the smallest creation/reversal coefficient. If
```
D ≤ [4√(a_min/γ)/w_max] √(b+3w_max/2),
```
then a budget increment of at most w_max **strictly** lowers the minimum energy. For every candidate v, A_v≥2√a_min and √(b+3w/2)/w decreases with w>0 (square it to see b/w²+3/(2w)). The unit case recovers D≤2√(10 a_min/γ). This is a uniform sufficient range, not a sharp criterion for every DAG; nor does it imply diminishing returns. Missing from the model are data movement and output transfer, destructive updates, idle memory power, irreversible operations, parallelism, minimum timing limits, and errors.

## Positioning and checks

[Knill](https://arxiv.org/abs/math/9508218) and [Blocki, Holman & Lee](https://eprint.iacr.org/2024/334) treat time/space or cumulative occupancy rather than the two-term clock-energy exchange. [Demaine et al.](https://arxiv.org/abs/1605.08448) already give broadly applicable algorithmic energy models where energy measures information loss; this is not the first general model of computational energy. [Thumann & Soloveichik](https://arxiv.org/html/2610.24435v1) give exact line-graph priced scheduling and Appendix C treats a uniform-clock hard deadline; the exchange bound here is graph-independent within the stated serial model and uses every original step time. These comparisons delimit rather than prove novelty.

Lean checks the two-variable switching bound and strict weighted deadline inequality. The reversible route edit, ancestry argument and uniform threshold substitution are written; the CPU check below exhausts small reachable weighted fixtures and replays the exact edit, not the continuous optimizer. No complete Lean hardware semantics or priority claim is made. Use Lean 4.36.0/mathlib as at the parent and run `bash reproduce.sh`.
