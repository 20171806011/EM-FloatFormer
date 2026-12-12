# What was verified

## Lean coverage

There are **21 local modules and 163 named theorem declarations**, including auxiliary lemmas and finite certificates. The count is not a count of independent research claims.

| Scope | Lean modules |
|---|---|
| Event, value, legal deterministic strategies; bound and attainment at arbitrary finite depth | [Tree](Tree.lean), [Legal](Legal.lean) |
| Single-attempt interpolation and saturation for any nonnegative integer budgets in the probabilistic model | [Single](Single.lean), [Freedom](Freedom.lean) |
| Tables through depth three, frontier at depth four, realizing events, impossibility of joint optimization, lottery timing | [Bounds](Bounds.lean), [Witness](Witness.lean), [Regret](Regret.lean) |
| Degree-two and degree-three certificates and legal lower routes for size-nine events | [Ledger](Ledger.lean), [Bernstein](Bernstein.lean), [Routes](Routes.lean), [PostTwo](PostTwo.lean) |
| Matching evaluations, mixed optimum, transition at one quarter, shallow positive results | [Examples](Examples.lean), [Cobalt](Cobalt.lean), [Transition](Transition.lean), [Shallow](Shallow.lean) |
| Saturated optimum at depth four equals depth three | [Layers](Layers.lean), [Plateau](Plateau.lean) |
| Two-pre minimum, stronger conditional lower bound, identical pre summaries with different post values, task reversal and marginal crossing | [TwoLayers](TwoLayers.lean), [TwoTrees](TwoTrees.lean), [Twin](Twin.lean) |
| Aggregate imports, mathematical outcomes of the five predictions and the half-strength comparison | [Replay](Replay.lean) |

The integer tables are checked as **inequalities with explicit witnesses**, not accepted on trust from Python. The real-parameter comparisons are not extrapolations from samples. Theorems are about normalized probabilities `prob` or totals `value`, not all on the same scale. In particular the four-position proof at half strength certifies the equal separate minima and strict orderings; the exact nonminimal number $65/108$ for two pre on R is a rational CPU evaluation.

Not claimed in Lean: the chronology of the forecast, prior-art assessment, the identification of abstract labelled words with the inductive tree presentation, randomized-controller reduction by conditioning, counts of labelled optimizers/orbits, the weighted-preference switch as a function of lottery weights, all depth-four grid entries, or the depth-five calculation. The package does not give an all-depth ternary extremal theorem.

## Independent exact calculations

[oracle.py](oracle.py) is standard-library Python, uses no solver or Lean output, and checks the original [forecast](FORECAST.md) digest `f96b483b7978ebd28e22fdce012db65ad9aa177a9432ff3bf689c83d042eb429`. The [full record](EXACT.json) keeps F4 as false. The digest alone does not prove when a file was made.

1. Build all trees modulo permutations independently at each prefix. At depth zero there are two leaf types. At the next level take multisets of three previous types. A triple with multiplicities $c_i$ represents $3!/\prod c_i!$ times the product of its members' labelled multiplicities. The orbit counts through depth three are $2,4,20,1540$. At every mass the total weight is checked against $\binom{3^n}{m}$. At depth three mass nine, **84 orbits represent 4,686,825 events**.
2. Separately compute integer pre and post counts and retain *all* attainable price pairs in each mass class. At depth four consider all sorted child-size triples summing to 27 and all choices from those pair sets. The 88 distinct root pairs yield the documented frontier. In a different calculation, use separate child lower bounds; they certify the same frontier.
3. For rational strength $a/b$, calculate the entire budget grid with integer numerators of denominator $3^n b^{r+s}$. At depth three keep all rows until common feasibility has been checked. For the depth-four search discard rows weakly dominated by another distinct row at the **same child size**. The Bellman maps use nonnegative coefficients, maxima and sums. Substitution can only decrease every value. Thus if a common optimum for any subset of cells was attainable before substitution, it still is, since no cell can fall below its own minimum. This does not preserve counts of minimizers; none are inferred for depth four.
4. At half strength, 42 distinct undominated depth-three rows across all masses give 297 child combinations at the held-out size. At full strength the numbers are 31 and 118. Repeated-size child slots may produce duplicate root rows; these combination counts are **not** labelled event counts. The componentwise minimum need not be an attainable row.
5. A second evaluator uses `Fraction`, normalized probabilities, and explicit loops over every target for every proposal. Compare on all 512 labelled depth-two masks, the named depth-three and depth-four examples at eight rational strengths, and all depth-three orbits at half strength. This gives **62,760 equality checks**, some intentionally overlapping. Strengths include $0,1/10,1/4,49/100,1/2,51/100,3/4,1$. The extra grid points and the saturated scalar search through five positions are post-forecast checks.

No numerical tolerance, Monte Carlo sampling or floating-point extrapolation enters these records.

## Reproduction

Use Python 3.10+ and Bash. Full checking needs an already built Lean 4.36.0 / mathlib toolchain. The recorded Linux x86-64 release commit is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The mathlib source archive root identifies commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; the archive SHA-256 is `0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f` and its `lake-manifest.json` SHA-256 is `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5`. Set `M2_TOOLS` to the parent directory of `lean-4.36.0-linux` and `mathlib4`, or supply absolute `PATH` and `LEAN_PATH` entries to the executables and prebuilt libraries. `MATHLIB_ROOT` can override the mathlib location. No network or installation is performed.

```sh
bash verify.sh --cpu    # payload hashes, regenerate exact records in memory
bash verify.sh          # also build and replay every local module
bash verify.sh --fresh  # also recheck the transitive closure of Replay
```

The modules are built in an isolated temporary directory with `--trust=0 -DwarningAsError=true`. Named theorem axiom reports allow only `propext`, `Classical.choice` and `Quot.sound`. Each local module, including the aggregate, has a `leanchecker -v` replay. The final `leanchecker --fresh -v Replay` starts from an empty Lean kernel environment, not a separately implemented kernel. The banner is compared byte-for-byte; another platform build may differ.

[LEAN.txt](LEAN.txt) contains axiom and local replay results. [FRESH.txt](FRESH.txt) records the Lean-only regeneration with fresh transitive replay. The maintainer flag `--emit-lean` skips checksums and CPU regeneration and is not full verification. [SHA256SUMS](SHA256SUMS) is an integrity manifest, not an authenticity signature.
