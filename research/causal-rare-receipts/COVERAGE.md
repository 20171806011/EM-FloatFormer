# Verification and exact scope

The [support-hole theorem](https://github.com/20171806011/EM-FloatFormer/blob/3c89d26456cd572e875d736bf4646801f9b45e73/research/causal-support-holes/README.md) is about **exact** simultaneous optimality for every independent price schedule. The main question here is how far pairwise approximate feasibility controls one common group's informed regret. The construction has one optional purchase and strictly positive receipt-bit probabilities for $0<\rho<1$. It is not a comparison of two individual informed returns, nor simply a perturbation of a list of fixed observation-word distributions; compare the earlier [active-evidence model](https://github.com/20171806011/EM-FloatFormer/blob/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification/MODEL.md). The separate horizon refinement from a zero baseline uses the support-hole compiler explicitly.

## Kernel record

Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Namespace `Rare`. The 74 named reports count checked theorem statements, not independent novel findings.

| File | Reports | Formal scope |
|---|---:|---|
| [Economics](Economics.lean) | 21 | Centered Brier loss, informed optimum and attainment. Deterministic and finite-lottery feasibility uniformly over all nonnegative prices iff one report table satisfies all quadratic constraints (`pure_iff`, `random_iff`). Explicit Jensen proof at zero price, interval assembly and the sharp-size upper bound (`row_sum`, `glued`), and the matching stationary equalizer criterion. |
| [Pairs](Pairs.lean) | 20 | Oriented distinct-pair tags, sign identities, global and group moment calculations, calibrated row normalization, centered means, equal free saving. |
| [Exact](Exact.lean) | 15 | Constructed decoder, vanishing normal equations, equal individual excess, exact threshold for both priced policy classes (`exact_cell`). Resampling weights, joint atom identity (`joint_resampling`) and strict joint support (`full_support`). |
| [Width](Width.lean) | 12 | Strict cost monotonicity, arbitrary deterministic name assignment and capacities, both directions of `sharp_width` under inclusive threshold and next-threshold conditions. Exact ratio, linear lower bound, clean equality, positive pair threshold, `all_pairs`, `all_names` and `obstruction`. |
| [Horizon](Horizon.lean) | 6 | **Scalar lemmas only** for the separate wait/exit example: earliest-stop savings implication, exponential comparison, branch tradeoff, survival bound and two final inequalities. |
| [Replay](Replay.lean) | 0 | Transitive import root. |

In Lean, a `Read` contains finite receipt masses, centered means and the equal-saving identity. A `Plan` is stop with a centered real forecast or buy with a table of such forecasts. Allowing real rather than clipped reports changes no optima by projection. `pure` and `random` quantify **for all prices, there exists a plan/lottery, for all group members**. The width theorem quantifies over assignment functions, not a supplied partition and not a randomized old encoder. The exact formula in the kernel uses $2ws^2(m-1)[w+(n-1)v]/[w+(m-1)v]$, equivalent to the expression in the [README](README.md).

Written arguments supply compactness, reduction of arbitrary lotteries to finite mixtures, the explicit fixed-price minimum envelope, rescaling and limiting supremum over families of experiments, and the substitutions into the simplified formula. [General graphs](COLORING.md) and [the horizon analysis](HORIZON.md), except the six scalar lemmas just identified, are written proofs, **not** end-to-end Lean statements. There is no formalization of a stochastic process implementation, asymptotic probability space, hardware, or online realization of several memory cuts.

## Independent exact arithmetic

[oracle.py](oracle.py) uses Python's standard-library rational arithmetic. It constructs the joint channel by iterating over physical bit values and available slots, not by substituting the posterior formula. On each group it pools joint masses and optimizes the equal-weight Bayes table directly. Average excess lower-bounds the minimax excess, and the worst individual excess of that same table upper-bounds it. Equality checks are exact. A subset dynamic program enumerates admissible partitions independently of the proposed width formula.

- Complete graphs $n=2,\ldots,8$, $\rho\in\{0,1/20,1/3,3/4\}$: 28 models, 2,004 nonempty groups, 252 threshold and between-threshold partition tests. The price-envelope spot checks include zero, switch points and a high quote; the continuous-price quantifier comes from the proof.
- All labelled simple graphs on 2–4 vertices plus two on 5 vertices: 76 models at $\rho=1/(4d)$, 1,084 groups including 801 regular equalizers. 228 partition tests at zero and inside the guaranteed window, and 175 capacity tests against direct coloring enumeration. No general minimax formula for arbitrary nonregular groups is assumed.
- The separate horizon oracle computes an **equal-prior lower certificate at the specified quote**, not the full minimax value over all schedules. It compares a direct pooled Bellman program with separate informed programs, using unnormalized reach masses. At $N=16,20,24$ and $\delta=1/(4N2^N)$ the old certificate is $1/8$. For the new certificate $B$, the integer floors of $10^6(B-1/8)/(N^2\delta)$ are 27,343, 28,124 and 28,645, respectively, each above the proved lower coefficient $10^6/128$.

[EXACT.json](EXACT.json) records these outputs. These are deterministic finite verification counts, not population estimates.

## Reproduction

Use the [README commands](README.md#replay) with the stated prepared dependencies. Run without Python optimization flags so assertions are enabled. The verifier checks [SHA256SUMS](SHA256SUMS) and byte-compares regenerated exact output. The ordinary Lean pass rebuilds the modules in a temporary directory, compiles with `--trust=0 -DwarningAsError=true`, checks one `#print axioms` per named theorem (allowed: `propext`, `Classical.choice`, `Quot.sound`), runs `leanchecker -v` for each module, and compares the result to [LEAN.txt](LEAN.txt). The `--fresh` option also runs `leanchecker --fresh -v Replay` to recheck all imports. The fresh pass is checked by exit status rather than included in the ordinary record.
