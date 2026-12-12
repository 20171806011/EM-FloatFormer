# Scope, provenance and replay

## Which claim is new relative to these baselines?

* [Clocked evidence with erasures, 943d939](https://github.com/20171806011/EM-FloatFormer/tree/943d939861575313627f421b95977f3c1257c755/research/causal-evidence-clock-energy) replays a unique unresolved word; its peak-only result uses that structure. Here no sign resolves the bit. The new compiler instead compares blocks of productive reads uniformly over posteriors and applies the comparisons at every residual budget. Its counterexample uses two genuinely noisy confidence levels, no erasure symbols and no mandatory reads.
* [Graded evidence with optimal stopping, 5b78fb3](https://github.com/20171806011/EM-FloatFormer/tree/5b78fb3e37ec5ab71ef520df7840e3e5d57576eb/research/causal-graded-evidence-clock) separates expected charges under a deadline. Here the feasibility test is on the sum along **every path**. We recover its symmetric three-grade channel exactly for the compiler test and extend its calibration to arbitrary finite repetitions. The negative result for that exact channel is not extrapolated to its asymmetric binary channel. The strict hard-budget result uses another explicitly specified two-grade law.
* [Resource-labelled paths, 793bd20](https://github.com/20171806011/EM-FloatFormer/blob/793bd20eb3702989bd7a93e3646a65399da549f9/research/reversible-clock/info-geometry/resource-frontier/README.md) tracks composable resource tuples and the difference between scalar prices and hard limits. We keep separate budgets; the problem here is whether posterior-dependent **choices of future experiments**, sharing the same causal prefix, can be replaced by one affordable word. No conclusion about computing an arbitrary route frontier from scalar prices is used.
* [Adaptive pilot energy, c1b25b2](https://github.com/20171806011/EM-FloatFormer/commit/c1b25b2c809143ffa9a73f6d135fb35db8428e5d) studies hard amplitude budgets and adversarial bounded errors over registered channels. This is not a version of exact adversarial decoding: risk is an expectation and all reports are noisy. [General causal evidence, b58ea39](https://github.com/20171806011/EM-FloatFormer/tree/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification) supplies broader policy and kernel context. The use of backward induction, affine Bayes risks, and finite convex-order comparisons is not claimed as a general discovery.

No hardware or dataset was measured, no timing constant was inferred from data, and no continuous interpolation between clocks was assumed. The statements concern terminal decision value, not exact simulation of the timing history or a physically free decoder. No result concerns unequal or unknown retention power, correlated future noise, hidden posteriors behind a bottleneck, or a constrained seed register.

## Run

Python 3.12.16, standard library only:

```sh
bash verify.sh --cpu
```

For the formal check use Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` with [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Set `M2_TOOLS` to the absolute parent of the prepared `lean-4.36.0-linux` and `mathlib4` directories, or set absolute `PATH` and `LEAN_PATH` yourself. No downloads.

```sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh --fresh
```

Both check `SHA256SUMS` and byte-identical regeneration of `EXACT.json`, copy the listed project Lean sources into a fresh temporary directory, compile using `--trust=0 -DwarningAsError=true`, and check the printed dependencies of every named theorem against `propext`, `Classical.choice` and `Quot.sound`. They replay every local module with `leanchecker -v` and compare the resulting `LEAN.txt`. The second command additionally runs `leanchecker --fresh -v Replay` for transitive imports. The record-generation option `--emit-lean` skips manifest and saved-record comparisons; do not use it in place of replay.

## Formal coverage

| File | Theorems | Checked content |
|---|---:|---|
| `Lab.lean` | 8 | Scaled charges, canonical count, monotone common prefixing, fixed-length upgrades, block exchanges and domination of legal words. |
| `Compiler.lean` | 6 | Bellman recursion with optional stopping; both inequalities; necessity and sufficiency for the canonical word. |
| `Minimum.lean` | 3 | One slot has a common optimal word; existence of an optimal fixed word for two slots with no block assumption. |
| `Hinge.lean` | 5 | Finite hinge interpolation at support knots, expectation inequality for equal mass and decreasing slopes, reverse abstention test. |
| `Support.lean` | 3 | Affine support implies the required slope inequalities for a symmetric envelope and hence the finite risk order. |
| `Knots.lean` | 3 | All 11, 24 and 45 confidence knots and integer call comparisons for the earlier graded likelihood tables. |
| `Receipts.lean` | 14 | Loss formulas on sign patterns, exact short rows, posterior bounds and strict advantage of two shorts after a long when both suffixes fit. |
| `Phase.lean` | 10 | Reduced root risks, parametric crossing, both competitors, exact gap iff and rational values at $q=3/32$. |
| `Direct.lean` | 4 | Full integral likelihood table, fixed words with stopping versus causal Bellman minimum, explicit attaining policy, energy floors and strict-gap predicate over all 130 saturated budget pairs at $q=3/32$. |

Total **56**. `Replay.lean` imports all branches. The finite computations in `Knots.lean` and `Direct.lean` use kernel reduction (`decide +kernel`), not native evaluation. In `Direct.lean` the first report's two raw columns sum to 64 on strong and 32 on weak, so the test in `actual` uses just the observed grade. The integer loss denominator at the root is $6\cdot96^3$ (fair prior, abstention denominator and three likelihood denominators). Stopping with $n$ unused reads multiplies the terminal numerator by $96^n$.

**Proof boundaries.** `Hard.longest_iff` is an abstract theorem for monotone updates with the stated fixed-word recurrences and one-read nesting. Its block predicate includes the ignorable first short ($j=0$). The identification of these updates with conditionally independent product laws, construction of the finite decision envelope, normalization and folding of the reference posterior, and bridge from the integer knot tests to the hypotheses of the real-valued support theorem are written in [COMPILER.md](COMPILER.md). They are not one end-to-end Lean instantiation. Likewise the parametric reductions in [PHASE.md](PHASE.md) from product-channel decisions and resource cases to the two reduced roots, arbitrary independent lotteries, sign-symmetric minimax extension and physical register accounting are written arguments. The direct integer check is an additional finite computation at the named parameter, not a grid-based proof of the real threshold.

## Independent CPU oracle

`oracle.py` reads neither theorem sources nor saved results. It builds the two calibrations from crossover probabilities, verifies the degradation to short reads, convolves rational likelihoods, and checks both the **signed** posterior and folded confidence spreads. For the earlier graded law it also compares every affordable word (with stopping), the canonical word and a causal recursion at 221 budget pairs with a four-read cap. The all-horizon statement is by the theorem, not this grid.

For the two-grade family it checks all 130 relevant budget pairs at eight rational noise settings, including both endpoints, the threshold itself and one rational step on either side (1,040 cells). It enumerates all words through length three, evaluates stopping at every prefix, and separately solves the feedback tree with exact time and energy debits. The four reported policies are also replayed leaf by leaf to split wrong answers from abstentions, compare both hidden truths, and record maximum and average charges. The conditional row table lists both suffixes as experiments, even when one would not fit the chosen budget. See [EXACT.json](EXACT.json).
