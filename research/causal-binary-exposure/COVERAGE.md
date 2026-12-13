# Verification boundary

## Lean

Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` with [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). All **74 named theorem reports** are under namespace `Gate`. The machine record is [LEAN.txt](LEAN.txt). Counts describe checked declarations, not independent claims of novelty.

The verifier recompiles the listed sources in a new temporary directory with `--trust=0 -DwarningAsError=true`, matches every named theorem to its `#print axioms`, allows only `propext`, `Classical.choice` and `Quot.sound`, and runs `leanchecker -v` on every compiled module. The `--fresh` option additionally runs `leanchecker --fresh -v Replay`, including transitive imports. The unchanged Lean sources passed ordinary and fresh replay at preparation. The fixed record contains the ordinary output; the optional whole-import check is validated by exit status.

| Module | Reports | Formal statement covered |
|---|---:|---|
| [Market](Market.lean) | 14 | Brier savings, arbitrary two-sign real forecasts, stopping on both levels, finite action menu, nonnegative entrance and separate branch/action quotes, bound on every informed plan. |
| [Strategy](Strategy.lean) | 9 | Actual contingent purchase plan, expected read count, reward on a potentially different true history, `transfer` and informed optimum attainment `informed_equal`. |
| [Water](Water.lean) | 6 | Existence of the common allocation threshold by continuity and the intermediate value theorem, zero exposure, residual mass, tangent and weighted cubic inequalities. |
| [Allocation](Allocation.lean) | 6 | Constructs the common lottery on `Option I` explicitly and proves its uniform regret cap at every quote. |
| [Certificate](Certificate.lean) | 9 | Isolating quote, branch, plan and lottery sum bounds, exact all-price `mixed_threshold` for at least two members and the singleton pure policy. |
| [Deterministic](Deterministic.lean) | 8 | `every_pair` constructs a common deterministic plan for any selected two members at arbitrary prices with the strict uniform cap $15U/16$; `pure_threshold` is the exact criterion for groups of three or more. |
| [Switch](Switch.lean) | 6 | Explicit switched menu on a subgroup of the unchanged ambient population, balanced fixed-action inputs, positivity factors, inclusive all-price `subgame` for every nonempty subgroup, `all_proper` and `deterministic_block`. |
| [Bellman](Bellman.lean) | 7 | Arbitrary-depth normalized binary prefix tree, informed and shared recursions, spread `variation` and shared stopping guarantee `protected_regret` under explicit probability, fee and local excess bounds. |
| [Geometry](Geometry.lean) | 9 | Prefix normalization and comparison; calibration, last-tag quadratic form, parameter range, conditional error and floor; offset-matrix null test and strict split projection. |
| [Replay](Replay.lean) | 0 | Aggregate import of both proof paths. |

**Interpretation of the main theorem.** For the switched case the code models `net` directly from the centered Brier expectation. The formal proposition `mixed` is
$$
\forall\ c,\quad\exists\ L,\quad\forall\ i,\quad W_i(c)-\operatorname{expected}_i(L,c)\le\epsilon.
$$
The lottery has one finite seed distribution and one plan per seed; neither is indexed by the true member. This is a proof of both directions at the strategy level, not merely a check on proposed scalar bounds. The conversion of the stated physical conditional law to these expectations is written in [SWITCH.md](SWITCH.md). The Lean plan space permits arbitrary real centered reports. Lower bounds therefore apply even on that larger space, and all constructed reports lie in $[-1/2,1/2]$ (or clip without increasing loss). For the extension to an arbitrary independent tape, the pointwise lower bound on the sum of savings integrates directly. Equivalently, after clipping reports, group the tape by its finitely many deterministic purchase patterns and average reports within each pattern; this can only improve every member. Conversion between block capacity and old-name counts is written.

**Partial formalization of the other results.** The general dimension and tariff-family arguments in [TREES.md](TREES.md) are written proofs. The [fixed chain](CHAIN.md) uses the formal binary recursion and scalar geometry; the physical construction for every depth, collection and rank of the gradient rows, existence of simultaneous strict perturbations, and assembly into the all-depth witness theorem are written. No claim is made that the complete fixed-chain theorem is one Lean proposition.

## Independent exact CPU checks

[oracle.py](oracle.py) uses integer arithmetic, rational fractions, and integer-square-root enclosures only. It imports no theorem code. The byte-for-byte reference is [EXACT.json](EXACT.json).

- **Dual grid, not assumed to be exhaustive in continuous prices.** For $n=2,3$, form the literal joint bit-tag masses at $u=1/4$, average under each prior of denominator six, refit each conditional forecast, then optimize the branch and root decisions by backward induction. The prior-weighted informed saving minus the best common prior-average saving is a lower bound on worst regret. Across 26,244 and 16,384 fee schedules respectively and 642,460 schedule/prior combinations combined, the largest certificates are $3/4$ and $8/9$ in units of $U$. The finite grid provides lower checks; the uniform theorem does not rely on a grid or a duality equality.
- **Policies and subgroups.** The pure two-member grid covers 393,216 schedules using a restricted trial forecaster; the largest trial upper bound is $7/8$ on that grid, **not** a proposed exact all-price value. The isolating quote is checked on 498 subgroups with 1,788 individual equalizations and 20,868 missed-member tests for two deterministic branch labels. Separately, 45 hand-specified rational allocation cases include partial purchasing, unequal weights and 18 slack entrances; direct Brier recomputation checks 270 member regrets.
- **Binary chains.** At depths 2 through 5, the corresponding sets have 5, 9, 17 and 33 histories. The checker verifies stationary balance by grouping equal radicals symbolically, bounds every square root by a rational interval of width $2^{-48}$, and uses an inverse of the rounded augmented matrix only to **propose** rational deletion directions. Bounds on their true slopes include the full interval error. The quadratic remainder is bounded by the squared direction one-norm times the squared step; each conditional excess loses at most twice the step times that norm since both half-gradient components per branch are bounded by one. All 64 deletion certificates strictly improve the table while keeping the protection floor and legal reports. Exact binary transition spreads are checked at every prefix, and a direct recursion tests 80 fee lists. The all-price conclusion comes from the induction, not those samples.
- **Separate tariff comparison.** 289 stage-price equalizing tables and 155 midpoint pair re-pricings are checked on branch counts 2, 4, 8 and 16, enumerating all groups through 8 and using one group per size at 16.

## Reproduce

Run in this directory with Python 3.10+ and assertions enabled. `bash verify.sh --cpu` needs only the standard library and verifies the hashes and exact record. `bash verify.sh` adds Lean and ordinary kernel checks. `bash verify.sh --fresh` adds the aggregate import replay. Use `M2_TOOLS` pointing to a directory containing `lean-4.36.0-linux` and a prebuilt `mathlib4`, or set `PATH` and absolute `LEAN_PATH` entries explicitly. The scripts neither download dependencies nor change the provided source tree.
