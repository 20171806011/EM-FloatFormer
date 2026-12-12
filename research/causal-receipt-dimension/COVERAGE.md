# Scope of verification

The [prior experiment](https://github.com/20171806011/EM-FloatFormer/blob/d7e9b2fd7b9ec3b8ae7a617d338d44b04df7fc94/research/causal-rare-receipts/README.md) bounded approximate compatibility by history count and attained a linear pair gap using oriented tags on every pair of histories. The present question instead **fixes the number of receipt labels**. The [support-hole result](https://github.com/20171806011/EM-FloatFormer/blob/3c89d26456cd572e875d736bf4646801f9b45e73/research/causal-support-holes/README.md) addressed exact compatibility for a more general adaptive tree. Neither that tree theorem nor its broader permissions are assumed here.

## Lean 4

Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Namespace `Rare`. There are **114 named theorem reports**, including 21 retained unchanged in `Economics` and 93 in the other files. This counts checked declarations, not claims of novelty.

| Module | Reports | What was checked |
|---|---:|---|
| [Economics](Economics.lean) | 21 | Unchanged [one-read foundation](https://github.com/20171806011/EM-FloatFormer/blob/d7e9b2fd7b9ec3b8ae7a617d338d44b04df7fc94/research/causal-rare-receipts/Economics.lean): centered squared loss, informed value/attainment, all-price feasibility for pure plans and finite lotteries, interval gluing by history and quadratic equalizer certificates. |
| [Fibre](Fibre.lean) | 4 | Coordinatewise assembly and `price_dimension` from all randomized pair thresholds to a deterministic whole-group threshold with the smaller of the label and row-count factors. |
| [Witness](Witness.lean) | 7 | Finite linear dependence, positive/negative barycenters, direct Jensen calculation and deletion induction, proving `witness_iff` and `price_witness` at every threshold. |
| [Symmetric](Symmetric.lean) | 21 | Normalized full-support channel including `symParam`, exact group threshold `symmetric_cell`, saturation, ratio and strict pair positivity. |
| [Directions](Directions.lean), [Contact](Contact.lean) | 12 + 8 | Perturbed sign rows, no strict common improvement, explicit improving direction for each deletion, exact threshold and separation for an abstract calibrated frame. |
| [Correction](Correction.lean), [Calibration](Calibration.lean) | 5 + 16 | Two-equation solve, explicit correction bounds and parameter choice, calibration, strict positivity and equal second moment; `exact_witness_size` gives a priced positive joint-atom counterexample for every $k\ge3$ against testing only $k$ histories. |
| [Menu](Menu.lean) | 11 | A dependent alphabet per action, informed benchmark, projection at an isolating quote, finite lotteries and exact `menu_iff`, `menu_dimension`, `menu_witness`. Only one purchase is allowed. |
| [Contrast](Contrast.lean), [Weighted](Weighted.lean) | 5 + 4 | Scalar and averaged column inequalities. `weighted_bound` proves the bound with the squared-weight correction for any supplied balanced prior. `effective_bound` proves the corresponding factor for a supplied finite active family with a cardinality bound. |
| [Replay](Replay.lean) | 0 | Transitive import root. |

**Written bridges.** Reports are real and centered; projection onto the legal range, compactness, and reduction of arbitrary controller lotteries to finite mixtures are explained in [RADIUS.md](RADIUS.md). Lean uses threshold predicates rather than extrema over all policy spaces. In particular `pure` and `random` mean **for every price, there exists one common plan/lottery for all members**. The $k+1$ threshold criterion and the all-$k$ strict counterexample each run through to those policy predicates. The canonical correction uses real arithmetic with explicit data and a solution supplied by existence; rationality also follows from the displayed Cramer system.

The active-prior existence and dimension-reduction argument, the sharper identical-mass and saturation upper bounds using that argument, the binary endpoint argument, capacity counting, regular-simplex perturbation and limiting ratio statements are **written proofs**, not separate end-to-end Lean results. The contrast algebra is formal **given** its finite balanced active inputs; no computational solver supplies an axiom. The open unrestricted finite-$k$ gap is recorded in [FACTOR.md](FACTOR.md).

## Exact independent CPU checks

[oracle.py](oracle.py) uses the Python standard library's exact fractions. It constructs joint tag-bit masses and evaluates literal squared loss minus informed conditional risk. For lower bounds it optimizes the report under an analysis prior, providing a valid lower bound on worst-member cost; if the individual excesses coincide this is an exact minimax certificate. No numerical optimizer or floating-point threshold is used.

- **Strict witnesses:** 36 frames ($k=3,\ldots,20$ and two rational perturbations). Rather than substituting the two-variable formula, solve the three raw moment equations for the first three tag probabilities by rational elimination, then independently solve for a strictly positive balancing prior. Check the full equalizer, 450 strict deletions and 6,144 remaining-row forecast bounds.
- **Symmetric family:** $k=2,\ldots,8$, contrasts $1,2,7,100,100000$; 35 models and 2,505 exact nonempty subgroup equalizers.
- **Regular perturbations:** $k=3,7,15$ use sign vectors obtained by deleting the constant column of a power-of-two orthogonal sign table. They are regular simplices. The oracle constructs the full balanced certificate, then brackets each pair with the optimal equal-weight average and an explicit midpoint table. At $k=3$ the contrast is at most 1.000223 and the ratio is in $[1.499916,1.499969]$, strictly above $4/3$. The output reports conservative integer bounds in millionths, **not** exact optimized pair costs.
- **Additional checks:** one aligned five-row binary family and 25 opposite-orientation binary pairs; 8,829 weighted single-column comparisons; five groups under 180 group/quote combinations in a two-sensor menu. In the menu example a shared uniform analysis prior certifies each per-action equalizer. The continuum of prices comes from the proof, not those samples.

[EXACT.json](EXACT.json) contains the deterministic output. Counts refer to finite tests, not samples from a real population.

## Replay

See [commands](README.md#reproduce). The verifier checks [SHA256SUMS](SHA256SUMS) and byte-compares the regenerated CPU record. The ordinary Lean pass compiles in a temporary directory with `--trust=0 -DwarningAsError=true`, checks one `#print axioms` per named theorem (allowing only `propext`, `Classical.choice` and `Quot.sound`), replays every module with `leanchecker -v` and compares the generated output to [LEAN.txt](LEAN.txt). The extra `--fresh` pass rechecks all transitive imports with `leanchecker --fresh -v Replay`; it is tested by exit status and is not included in the ordinary log.
