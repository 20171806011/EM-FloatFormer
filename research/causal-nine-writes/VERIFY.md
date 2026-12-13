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
| causal-write-exchange / EXCHANGE_DIR | [5ef324ee](https://github.com/20171806011/EM-FloatFormer/tree/5ef324eef460b07076960c156e5012f434a48cda/research/causal-write-exchange) | c68472248e39bc69ebfa7caca260c6afab306ce49c4c10d5ccac4c1faa4b57cb |

From this directory on Linux with bash, coreutils, awk, taskset,
prlimit, Python 3.10+ and already-installed official Lean 4.36.0
(including leanchecker; commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9):

    sha256sum -c SHA256SUMS
    python3 -I -B exact.py | cmp - exact.json
    bash verify.sh --fresh

If the source directories are not siblings, set ROLLING_DIR,
SCALAR_DIR, ALPHABET_DIR, AVERAGE_DIR and EXCHANGE_DIR to their absolute paths. Set LEAN_BIN_DIR
if necessary to the installed toolchain bin directory. The script
checks pinned sibling manifests, checks the local manifest, and
recomputes exact.json bytewise. It copies only verified Lean source
files into a new temporary directory and rebuilds them with

    lean -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o MODULE.olean MODULE.lean
    leanchecker -v MODULE
    leanchecker --fresh -v NineResults

No input object files or inherited build scripts are used. The shell
wrapper limits the Lean process to one CPU, low scheduling priority and
an address-space ceiling of 2,999,984,128 bytes. This is not a peak RSS,
machine-memory or Windows commitment claim. The Python subprocess has
a 128 MiB address-space limit. The --quick option omits only the last
fresh transitive leanchecker invocation. The 92 inherited modules have
523 named theorem reports (116 + 105 + 103 + 93 + 106). The 19 new
modules have 73 reports, hence 111 modules and 596 reports in total. Full output
for each module is in its AXIOMS_*.txt alongside its source. Reports
are restricted to no axioms or subsets of propext, Classical.choice and
Quot.sound. Counts do not measure research novelty.

## Verification coverage

The new files use namespace Nine and import the exact same
Switching.Writer, Switching.Limit, Switching.fullLoss and other
definitions as causal-write-exchange. Register positions are indexed
from zero; Lean stores letter lists newest first. Reports are rational;
the predictor is deterministic. After writing a fresh cell, that cell
and the old register are the only information carried to the next tick.

* LocalOverlap, BridgeWords, ElevenSteps prove the pathwise bridge
  bounds and the conditional agreement mass for up to 11 shared steps.
* TestPair, ChargedWords and ClipAtEight prove the two separating
  score inequalities, at most one inexpensive history per endpoint,
  the radius and the clipped sum over the true 4,096 old histories.
* RatSums, SplitExpectation and SuffixCosts prove the conditional
  expectation identities for the full finite law, including the
  conditional cost at a single time. ExpensiveBill and EightFails
  yield the separate MAE and excess Brier obstructions; neither
  assumes an independent continuation or a fixed expensive time.
* LastCell, NineWriter, StoredProxy and MistakeUnits implement and
  verify the admissible codebook, all paid changes, readout rules
  and rotation of the discrepancy. No oracle low bits, extra
  persistent flag or free copy of the old letters are supplied.
* EveryReport, ExactBills and WitnessRisk verify all sixteen reports
  on each path, sum conditional masses and prove both reduced fractions
  and strict inequalities. The Lean absolute numerator uses scale
  64 (twice the CPU scale); the quadratic numerator uses 1024.
* NineResults proves Nine.nine_is_optimal, the three budget iffs, and
  Nine.exact_or_both comparing the positive-error and exact thresholds.
  The imported Window.brier_regret identifies binary expected Brier
  regret with squared probability error.

Written interpretation: physical cost means distance between stored
words, not gate activity; free computation/clock and unpriced suffix
updates matter. The same converse for arbitrary real reports follows
by the same elementary score inequalities and finite sums; the Lean
statements quantify rational reports. The displayed normalized lower
fractions are arithmetic restatements of the kernel-checked cost floor.
The expected fee, endpoint histogram and grouping table for the upper
writer are CPU checks, not extra universal Lean statements.

## Independent CPU check

The Python verifier uses chronological tuples and a literal first-cell
code table. It enumerates all 4,096 old strings with their actual
conditional weights. It checks all 32,768 first uncharged transitions,
then follows one varying suffix per transition to check indexing.
These paths are not a Monte Carlo estimate. The exact reported losses
use rotation of the cut-state XOR for every continuation, proven in Lean.
It also independently checks the conditional bridge estimates, the
radius-eight count and the sorted/clipped probability calculation.

