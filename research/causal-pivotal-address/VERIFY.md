# Reproduction and proof boundaries

## Run

No network, model, external project sources, GPU, account or private
records are needed. Use Linux with Bash, GNU coreutils, awk, grep,
util-linux (taskset and prlimit), Python 3.10+ and official Lean
4.36.0 with leanchecker, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Put that Lean bin
directory on PATH or set LEAN_BIN_DIR to its absolute path. From here:

```bash
sha256sum -c SHA256SUMS
bash verify.sh --fresh
```

The verifier compares fresh isolated Python output to exact.json,
rebuilds all modules from sources in a new private scratch directory
in import order, checks every named theorem against its recorded
`#print axioms`, and runs leanchecker on every module. The final
`leanchecker --fresh -v PivotControl` replays the entire dependency
chain from a fresh environment. Use `--quick` only to omit that last
step. All project imports form one chain rooted at Init. Compilations
use `-j1 -t0 -s4096 -M1100 -DwarningAsError=true`; allowed axioms
are subsets of propext, Classical.choice and Quot.sound. No external
olean files from the project are read. The script applies a single CPU
affinity and per-process address-space limits of 134217728 bytes for
exact.py and 2999984128 bytes for the Lean tools. These are not RSS or
system-wide budgets. The manifest is for byte integrity, not a
signature. PREREG.sha256 records the frozen hypothesis note, not an
independent timestamp. The parity control is a separate follow-up
within this packet.

## What the 91 named Lean theorems prove

All names below are in namespace Pivotal.

* **PivotSums, PivotLists, PivotHigh, PivotLow**: finite sums, list
  counting, moment bound for all base-d words and arbitrary guesses,
  low binary parity distance, and short-list bounds. The low mask index
  used in code is i+1 for question number i starting at zero.
* **PivotGame, PivotCount, PivotLower**: the finite uniform interface,
  two-draw credit in units of 1/32, rational squared forecast gap,
  arbitrary labels including wrong-row and selector proposals, and
  the necessary label bound and unrestricted bit inequalities.
  In the code G.H is the number B of nuisance values, not a channel.
  G.word is the packed answer vector (only its first m bits matter).
  The selector trigger may be an arbitrary function under G.bad;
  out-of-range physical proposals can be given no trigger. This
  relaxation only helps lower bounds. The witnessing producers use
  genuine addressed payloads on the represented inputs.
* **PivotUpper, PivotThreshold**: explicit packed writers, exact forecasts,
  prefix citations and the two necessary-and-sufficient grid thresholds.
  `both_grids` assumes only the stated product-interface shapes, widths,
  row formulas, positive nuisance sizes and numerical exception bounds
  for each game. It does not require the two games to have related
  answer tables. The integer m+1=8a condition encodes r≥3 together with
  m+1=2^r. The mean Brier threshold is imposed directly on squared
  probability errors. Necessity uses only audit credit; real-valued
  forecasts cannot evade that count.
* **PivotExactCode, PivotExact**: `exact_price` proves the minimum
  label threshold for full calibration and pivotality when each
  answer-index combination has a clean representative and addresses
  separate indices. The two separation criteria are also proved.
* **PivotMajority, PivotParity, PivotConjugacy**: the central product
  estimate and its implication given the union-count bound; linear
  binary mask algebra, explicit existence of an involution for any
  two distinct questions at every w, and the payload permutation
  identities. These are ingredients, not a formalization of the full
  raw-cube probability space.
* **PivotTangent, PivotMoment, PivotControl**: an integer tangent
  bound for all m,h, a cube moment, its use under a per-label sum
  reindexing, transfer to arbitrary selected labels, and
  `q0_impossible` given the fixed-label moment, hard-guess, credit and
  exceptional mass premises. Also the two-point squared-error bound
  and hard conversion for integer-scaled totals, numeric smallness
  of all-label payload hits, and the three-direction truth table.

## What remains written

The archive product decomposition, ranks via pivot columns, the
interpretation of the coordinate involutions and passive coupling,
the counting of majority margins and the probabilistic union bound,
and construction of clean representatives are in PROOF.md. So are
the conditional Brier identity, exact passive-only price, legality
and timing of the physical actions, and deduction of the growing
unrestricted-bit ratio. For the parity control the reindexing by
actual and alternative payloads, applying the integer hard conversion
on forecast cells (or the real-valued variance proof), aggregating the
exception bound and implementing the three-direction code on the raw
record are written. There is no assertion of end-to-end kernel proof
of the raw problem.

## Independent finite checks in exact.py

All tests are deterministic, using integers and rational fractions.
The actual parameter rows r=3,4,5 and s=4m use symbolic counts: the
program computes the row masks, their ranks, all two-row column
permutations, the inequality one grid step below each optimum, and
the explicit upper credits. It neither allocates the enormous physical
records nor brute-forces all controllers.

Smaller checks deliberately outside the theorem parameters include:

* all 262144 majority-sign/payload combinations for r=2,s=1,J=1,
  not the full 42-bit cube; 294912 single sign flips across pairs;
  an actual raw example with valid bits 12, 13 and 36 (zero-based),
  including both selector and payload witnesses;
* 28216 individual toggles within groups up through 11 raw bits,
  and 37 exact central binomial checks;
* all binary guesses against the low code at r=3 and 4, and the
  zero guess for the high code; all independent fair-quarter draws
  and proper-loss checks on a finite forecast grid;
* the parity control on the three distinct alternatives, a fixed
  four-row conditional table (65536 program/vector cases), and
  16641 tangent tests on h≤2m for m≤128.

These are checks of different ingredients. They are not waveforms,
causal identification from measured data, statistical confidence
intervals, or a finite substitute for the general proof.
