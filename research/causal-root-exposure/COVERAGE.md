# Scope, comparisons and verification

## Change of permissions

Only the **starting permission** is removed relative to [the earlier economic signature](https://github.com/20171806011/EM-FloatFormer/blob/16b834a3872460aaa79d312795cd6aac3b287744/research/causal-economic-signature/SIGNATURE.md). That signature remains sufficient with a full proof table. What changes here is necessity. In the general tree one must use a path-weighted, cutoff-dependent profile; in a calibrated fixed-bit tree the original economic label remains necessary while the witness table can shrink. This is an exact decision interface, not a claim that a physical experiment ordinarily permits independent repricing.

- [Conditional freshness](https://github.com/20171806011/EM-FloatFormer/blob/5b39dfc9f7dd18b6eacc229d279fc1a75d8067c2/research/causal-freshness-depth/README.md) tests normalized answers after specified common words. Here a normalized answer may be hidden at an intermediate stop, while the likelihood of its receipt matters through exposure to future prices.
- [Active shareability](https://github.com/20171806011/EM-FloatFormer/blob/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification/README.md) stresses one executable policy across hidden members. Here each positive-probability suffix of a chosen action must be optimal; unused branches carry no witness requirement.
- [Finite sequential composition](https://github.com/20171806011/EM-FloatFormer/blob/baa0a50c9f85a32f969edce2000cbd4f22b71e6b/research/causal-module-composition/README.md) considers richer tests including tagged exits and pathwise costs. The present cutoff is an algebraic threshold in an expected loss comparison, not a pathwise budget. A profile computed for one such entrance need not remain adequate after the entrance changes. No approximate, hard-budget or arbitrary-context substitution result is intended.

Strict positivity, tree-shaped perfect recall after the cut, public independent nonnegative tariffs and free choice of any minimizing action at a tie are material. We do not assert necessity for restricted prices, support-changing receipts, a shared later memory register, observations of hidden weights, coupled terminal proof constraints or a requirement to preserve every optimal policy. This is a scoped exact characterization, not a universal causal sufficiency theorem.

## Lean map

Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Namespace `Recovery`. Every internal node uses common finite action and receipt types; leaves only stop. The group is the history type `H` itself, made nonempty by an arbitrary anchor `s : H`. The formal theorems do not need a finite enumeration of `H`. A policy uses only public traces; it can be chosen for the price schedule but not for the hidden member. Its witness field during a purchase is ignored. Prices are functions on traces with negative entries clipped at zero, covering all nonnegative schedules.

| Files | Named theorems | Kernel-checked content |
|---|---:|---|
| Peak, Market, Bounds, Policy, Actions, Threshold, Perturb, Profile, Pricing, Sharing | 61 reused | Byte-identical earlier definitions and proofs: Brier scoring, conditional optimum, realizable policies, price isolation, strict threshold tests and all-node labels. |
| Clipped, Purchase | 16 | Auxiliary clipped contract, strict stop and slope, probability weights, bill splitting, headroom and recursive test. |
| Selection, Focus | 13 | Isolated actions and one-child price probes, exact clipping identity, strict forcing, tie stop. |
| Descent | 5 | Positive-probability optimal suffixes, shared headroom, propagation of the full child contract, necessity. |
| Transport, Assembly | 10 | Transfer of strictly competitive bills, equal clipped responses, joint policy construction, `exact_frame` iff. |
| Root | 5 | Common optimal policy forces root gain agreement; `root_iff` and anchor independence. |
| Posterior, Dormant | 12 | Martingale variance decomposition, child bound and tight case, economic labels on zero-saving subtrees, inherited cutoffs. |
| Transfer, Immutable | 7 | Inherited means and active probabilities; equality of full economic labels from the root test. |
| Duty, Duties | 7 | Localized stop certificates, propagation of economic agreement, `fixed_root_iff` including the exact witness recursion. |
| **Total** | **136** | **75 new** and **61 reused**, counting named theorems with axiom reports. |

The [general iff](Root.lean) is a relation `test` comparing each member to an anchor with explicit weights; it does not assume a free shared path probability. The [fixed-bit iff](Duties.lean) is stated using the original all-node label and the new `required` predicate. Both quantify over actual schedules and policies, not only Bellman arrays.

**Written parts.** Flattening the recursive relation to individually computed profiles, interpreting it as a coarsest partition or a minimum cover, the explicit clipped evaluator formula, the strict path description, restriction to the unit tariff box, fixed-bit probability-space realization, and the finite-history randomization argument are written deductions. The small examples and the independent affine-arrangement computation are not separately formalized in Lean.

[verify.sh](verify.sh) rebuilds all local modules from source in a temporary directory using `--trust=0 -DwarningAsError=true`. It checks every named theorem's axiom report against `propext`, `Classical.choice`, `Quot.sound` and runs `leanchecker -v` per module. [LEAN.txt](LEAN.txt) records that ordinary pass. `--fresh` also runs `leanchecker --fresh -v Replay` over transitive imports. The ordinary records and [EXACT.json](EXACT.json) are byte-compared during normal verification.

## Independent CPU certificate

[oracle.py](oracle.py) uses only exact fractions and integers. It computes the recursive test and independently enumerates complete deterministic stop/buy plan **shapes**. One shape specifies an action or a stop at each node actually visited under some receipt. There are no Bellman calls in the plan comparison. For each history $h$ and shape $j$ the optimal-report cost $f_{h,j}(c)$ is affine in the public fee vector: terminal Bayes risks weighted by reach probabilities plus the charged fees weighted by purchase probabilities. Strict Brier scoring and positive support imply that a common optimizer can only use a shape with identical forecast at each reached stop and nonempty joint witness intersections there. Call these shapes $J$. Different receipts may use different witnesses.

If $J$ is empty the test fails. Otherwise for every schedule compare

$$
\min_{j\in J}\sum_h f_{h,j}(c)
\quad\text{against}\quad
\sum_h\min_j f_{h,j}(c).
$$

The first is never smaller; equality is equivalent to the existence of one optimal eligible shape for all members. This is an equality test, not an optimizer for approximate compromises. A positive `gap_exact_reports` in the record is the gap between these two expressions at one failing price vector. It is **not** a minimax regret or the optimum over policies willing to depart from conditional means.

The fee box is $[0,1]^d$ by strict stop dominance at higher local prices. The program adds its facets and all relevant pairwise bill-equality planes **both** within each individual plan list **and** within the list of eligible summed bills. Including the latter ensures that both minima are affine on every closed arrangement cell. Each cell is a bounded polytope, so equality on its vertices implies equality everywhere, including ties. All vertices are intersections of $d$ independent hyperplanes. Homogeneous integer cofactors enumerate these intersections, rejecting singular systems and points outside the box, with exact evaluation at the resulting rational points. With no fees the box is a singleton. Prices in example conflicts follow the depth-first `menu` order, local action then its receipt subtrees.

The audit includes all 330 pairs in five families of twelve two-read models with graded changing-bit means and varying weights, all 105 pairs in a family of fifteen fixed-bit witness models, and 38 boundary, multi-action, triple and depth-three checks. Across **473** cases (147 martingale cases), there are **2,083** plan shapes counted per case, **1,216** jointly eligible shapes and **46,238** case-vertex checks. Root-only succeeds in 45 cases. Of these, 28 fail the earlier forced-start comparison. Every direct decision agrees with the recursive criterion. The martingale cases also check full-label equality against economic profile equality and, when they agree, the reduced witness test.

These counts describe a deterministic finite audit, not frequencies in a sampled population. The model instances are rational and small; the Lean and written theorems are not confined to that list.
