# Replaying and auditing the bounds

All computation here is local and CPU-only. No network, account, model,
dataset, private state or signed-in browser is needed by the checker.

## Layout

Use this package alongside the following exact published siblings from
the EM-FloatFormer repository. Verify the full manifest for each;
similarly named branches are not substitutes.

| Directory / variable | Commit | SHA-256 of its SHA256SUMS |
|---|---|---|
| causal-rolling-width / ROLLING_DIR | [d0c2c5ef](https://github.com/20171806011/EM-FloatFormer/tree/d0c2c5ef3bb106b44e70f1cdbd6bdbb8c011680c/research/causal-rolling-width) | 7dab8538bd779f898a82daab0f6d996059f5410bff6391343286d8767d9d217c |
| causal-fixed-scalar / SCALAR_DIR | [9a63e866](https://github.com/20171806011/EM-FloatFormer/tree/9a63e8661f0f39d092bd1ffdef18d979f48bc4fe/research/causal-fixed-scalar) | 9395cd23d7997369cd6936f439191cd3852abafdd85be61afef715550883631f |
| causal-alphabet-compiler / ALPHABET_DIR | [1867f363](https://github.com/20171806011/EM-FloatFormer/tree/1867f363ccab2d807cb2addc784cf82fc581f0b0/research/causal-alphabet-compiler) | f035924be61325f84ef552e7a00e48f27452c45ee67d07239b085eb512e02dfb |

From this directory on Linux with bash, coreutils, awk, taskset,
prlimit, Python 3.10+ and already-installed official Lean 4.36.0
(including leanchecker; commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9):

    sha256sum -c SHA256SUMS
    python3 -I -B exact.py | cmp - exact.json
    bash verify.sh --fresh

If the source directories are not siblings, set ROLLING_DIR,
SCALAR_DIR and ALPHABET_DIR to their absolute paths. Set LEAN_BIN_DIR
if necessary to the installed toolchain bin directory. The script
checks pinned sibling manifests, checks the local manifest, and
recomputes exact.json bytewise. It copies only verified Lean source
files into a new temporary directory and rebuilds them with

    lean -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o MODULE.olean MODULE.lean
    leanchecker -v MODULE
    leanchecker --fresh -v PairedRates

No input object files or inherited build scripts are used. The shell
wrapper limits the Lean process to one CPU, low scheduling priority and
an address-space ceiling of 2,999,984,128 bytes. This is not a peak RSS,
machine-memory or Windows commitment claim. The Python subprocess has
a 128 MiB address-space limit. The --quick option omits only the last
fresh transitive leanchecker invocation. The 45 inherited modules have
324 named theorem reports (116 + 105 + 103). The 23 new modules have
93 reports, hence 68 modules and 417 reports in total. Full output
for each module is in its AXIOMS_*.txt alongside its source. Reports
are restricted to no axioms or subsets of propext, Classical.choice and
Quot.sound. Counts do not measure research novelty.

## Mapping statements to checks

Lean words use the newest letter first. For example, take n of a
whole path returns its final n arrivals in reverse order. Python uses
oldest first. At a cut after k arrivals, the suffix forecast indexed
j=0 sees no suffix letter; the last forecast j=3k−1 sees all but the
last. All costs refer to a scalar event, not a joint categorical score.

* ArithmeticLaws → TensorMean → IntegralJensen → RateCut: finite-sum
  Cauchy, the algebraic 160th-power argument and the strict integer
  exponent comparison.
* WeightedFibres → ObservationPack: joint cell injection to a
  Hamming-weighted packing inequality. TiltLaw gives normalization,
  positivity and the old-plus-future joint second moment.
* WindowWords → SuffixWord → FrameBits → ConditionalLower: fixed past,
  synchronized online evolution, actual future prefix times, recovery
  via the rotating XOR, triple injection, and the unnormalized integral
  mistake lower bound. At most one bit of change applies to the true
  online encoder; state aliases are not excluded.
* CostModels → ScoredWindow → AverageRate: both scalar losses, Brier
  identity, all 4k terms including the k arrival terms, positivity,
  scaling and paired exact implementations. Window.comparison gives
  both strict bounds. weightedLoss divides by neither 96^(4k) nor 4k;
  both factors are explicitly on the other side of the comparison.
* LegacyLaw → AtDisagreement → LightHistory: original 48-unit kernel,
  common-prefix submass and the scaled pair loss. ExactBall, TailMass,
  HeavyMass: prove the one-write ball count, evaluate the 4,096-word
  clipped sum by kernel reduction, and force the heavy initial mass.
  The clip identity is sufficient; the proof need not trust a sort.
* HeavyTime → LegacyWindow → PairedRates: pass to nonnegative
  whole-window payments, compare against both thresholds and pair with
  exact implementations. Window.original_comparison uses bill, the
  scaled numerator over denominator 16·48^15. Precisely, divide
  bill(penaltyA) by 16·4·48^15 for MAE and bill(penaltyB) by
  16·32·48^15 for excess Brier. The exponent is 15 because the last
  report depends only on the preceding 15 letters. The 16th actual
  arrival has been marginalized. Window.bill_floor supplies the
  stronger common scaled bound.

## Scope outside the kernel

The formal model is a finite weighted sum, not an imported stochastic
process or an integral on infinite trajectories. Interpreting the
normalized sums as conditional expectations and the binary Brier identity
as a scoring-rule statement uses finite conditioning. Reports in Lean
are unrestricted rationals. The same inequalities for real reports
follow on paper from the same pointwise estimates and finite sums, or
from continuity: for a fixed finite history and window only finitely
many report values matter, and one can use the explicit non-strict
pair bound or the finite set of thresholded decision maps with a
strict positive minimum slack. No assertion about randomness, extra
hidden state, nonfree timekeeping, or charged compute is required.

The pinned siblings cover the shift identities, exact continuation
reconstruction, one-flip frame and related worst-history results.
Rescaling the two forecast bins, the unrestricted logical-state
interpretation, and the comparison between the two laws are also
explained in the written proof. The kernel does not prove a large-k
theorem for the original law or determine a sharp threshold in either
case.

The independent Python checks include all 4,096 old strings at k=4,
the full physical 12-bit radius-four count, the weighted sorted tail,
clipped sum and exact score fractions. They check the four local
probability rows for each law, integer exponent signs and frame examples.
Three fixed-suffix diagnostic sweeps (all k=4 arrival strings in each)
test the cut-tag/error-mask injection and weight bound for a sample
clocked writer. Those sweeps are not risk estimates. Neither exhaustive
enumeration of the 8^16 full paths nor empirical sampling is used to
infer the average theorem.
