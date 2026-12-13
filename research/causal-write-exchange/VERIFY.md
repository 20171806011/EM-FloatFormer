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
| causal-average-width / AVERAGE_DIR | [92abc2b7](https://github.com/20171806011/EM-FloatFormer/tree/92abc2b714e659315d6494633a39f2f49f61297a/research/causal-average-width) | 515fbf3ec98712baf22c828196ef571c24c7b4ca72178d0f1af5f5846f476d07 |

From this directory on Linux with bash, coreutils, awk, taskset,
prlimit, Python 3.10+ and already-installed official Lean 4.36.0
(including leanchecker; commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9):

    sha256sum -c SHA256SUMS
    python3 -I -B exact.py | cmp - exact.json
    bash verify.sh --fresh

If the source directories are not siblings, set ROLLING_DIR,
SCALAR_DIR, ALPHABET_DIR and AVERAGE_DIR to their absolute paths. Set LEAN_BIN_DIR
if necessary to the installed toolchain bin directory. The script
checks pinned sibling manifests, checks the local manifest, and
recomputes exact.json bytewise. It copies only verified Lean source
files into a new temporary directory and rebuilds them with

    lean -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o MODULE.olean MODULE.lean
    leanchecker -v MODULE
    leanchecker --fresh -v BurstResults

No input object files or inherited build scripts are used. The shell
wrapper limits the Lean process to one CPU, low scheduling priority and
an address-space ceiling of 2,999,984,128 bytes. This is not a peak RSS,
machine-memory or Windows commitment claim. The Python subprocess has
a 128 MiB address-space limit. The --quick option omits only the last
fresh transitive leanchecker invocation. The 68 inherited modules have
417 named theorem reports (116 + 105 + 103 + 93). The 24 new modules have
106 reports, hence 92 modules and 523 reports in total. Full output
for each module is in its AXIOMS_*.txt alongside its source. Reports
are restricted to no axioms or subsets of propext, Classical.choice and
Quot.sound. Counts do not measure research novelty.

## What the 24 new Lean modules establish

Read BurstResults.lean for the final quantified statements. The Lean
namespace is Switching. The controller's Writer maps time, the physical
register and one letter to the new register. The inherited register
type and word representation are used throughout: positions of the
register are indexed 0 to b−1 (single-flip move numbers are 1 to b;
move 0 is a stay), and lists store newest arrivals first.
All current-package proofs use the finite law itself, not a simulated
training run.

* Decay and WeightedMean prove the supporting inequality for a
  geometric sequence and an integer power-mean estimate.
* TwoWeights, Distances and WritePack prove the weighted counting
  bound for an error mask and physical endpoint jointly, including
  Hamming triangle estimates. SlopeFacts and WriteRate prove the
  strict inequalities comparing integer powers and the converse
  for the combined error and endpoint cost.
* OnlineWrite, PaidCut, BurstLoss and MeanExchange formalize the
  writer, true path sums, endpoint injectivity with a suffix and
  mistake mask, and threshold pricing for both losses. In
  expected_frontier the term (b-3*k) uses truncated natural subtraction.
  The quantity cash is the numerator of expected paid changes, over
  96^(4k). The two fullLoss numerators are over 4k times that denominator.
  Adequate is a disjunction, not a joint requirement.
* BurstInject proves the exact-case injection and hard-radius
  necessity. AdaptiveOctet, TripleCell, PrefixReplay and CapWriter
  verify the local code and inverse, disjoint three-bit cells,
  prefix reconstruction, hard write budget and behavior on uncut
  paths. PostBurst handles the change to an ordinary binary state
  after the first uncharged arrival, including the prediction at
  the cut before that arrival.
* PrefixMass, FeeMoments and TailCut prove conditional marginalization,
  the uncut expected fee, the exponential-moment bound and its
  fixed cutoff at 1800. Outcome and HardBudget control all reports
  even if some of the cells have been skipped.
* BudgetSides transfers a one-flip controller to a writer for
  task Y (easy_budget), and proves a hard-budget consequence for X.
  In BurstResults, Switching.calibration_cost gives the iff for a pointwise exact
  rational X forecast at width 3k. Switching.unequal_budgets combines
  this with the expected-cost construction. Switching.width_trade
  combines the average converse with the positive-error construction.

The new Lean theorems apply for positive k, and the package reports
the common k=5m+4 subsequence used for the comparison with the
earlier results. Small k not in that subsequence need not preserve
all distinguishability properties of task Y. The theorem statements
use natural-number path weights, rational predictions and rational
losses. The squared error is the binary Brier regret under the
conditional law, using the inherited algebraic identity in
Window.brier_regret. The interpretation as a random scored tick,
the zero-mean to pointwise-exact inference from strict positivity,
the real-valued extension via the same threshold decisions and
finite weighted inequalities, the double-flip-count corollary and
the discussion of unpriced computation are written reasoning.
No claim about randomized controllers or a universal optimal
positive-error slope is made.

## Exact CPU check

The separate Python implementation uses chronological tuples,
integer bit masks, literal code rows, real conditional weights and
Fraction scores. It checks the exponent signs and finite-code
arithmetic. At k=4 it tries all 13 hard caps on all 4,096 old
words; on each it checks the XOR discrepancy through all eight
first uncharged letters. The count of later mistakes is obtained
by rotation for every common continuation, not by treating prefix
and suffix as independent. It retains every failing cap in exact.json.
That table is specific to the exhibited writer. It is not a search
of all possible controllers or an enumeration at k=1804.

