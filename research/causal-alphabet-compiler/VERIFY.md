# Offline reproduction and proof boundary

Use the unmodified source directories from these two commits in
20171806011/EM-FloatFormer. SHA-256 values below are for the respective
SHA256SUMS files:

* [research/causal-rolling-width at d0c2c5ef3bb106b44e70f1cdbd6bdbb8c011680c](https://github.com/20171806011/EM-FloatFormer/tree/d0c2c5ef3bb106b44e70f1cdbd6bdbb8c011680c/research/causal-rolling-width)
  `7dab8538bd779f898a82daab0f6d996059f5410bff6391343286d8767d9d217c`
* [research/causal-fixed-scalar at 9a63e8661f0f39d092bd1ffdef18d979f48bc4fe](https://github.com/20171806011/EM-FloatFormer/tree/9a63e8661f0f39d092bd1ffdef18d979f48bc4fe/research/causal-fixed-scalar)
  `9395cd23d7997369cd6936f439191cd3852abafdd85be61afef715550883631f`

Use Linux Bash, GNU coreutils, util-linux, Python 3.10+ and Lean
4.36.0 commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 with leanchecker.
From this directory, with both old directories alongside it:

    sha256sum -c SHA256SUMS
    bash verify.sh --fresh

For non-sibling installations:

    ROLLING_DIR=/absolute/path/to/causal-rolling-width \
    SCALAR_DIR=/absolute/path/to/causal-fixed-scalar \
    LEAN_BIN_DIR=/absolute/path/to/lean-4.36.0-linux/bin \
    bash verify.sh --fresh

The verifier authenticates old manifests against the above pins,
checks all three file lists and the local PREREG.sha256, reproduces
exact.json byte-for-byte, and rebuilds the 45 modules from source in
an empty temporary directory, not from repository object files.
Scripts or Python files in the pinned directories are not executed.
Each module must match its entire axiom report and pass

    lean -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o <temp>/<module>.olean <module>.lean
    leanchecker -v <module>

The final `leanchecker --fresh -v Eight` replays the transitive
closure. `--quick` skips only that last replay. Lean/checker processes
have a 2,999,984,128-byte address-space limit each; Python has 128 MiB.
One allowed CPU, low priority, no GPU, network, models or private data.

## What is proved where

New: **17 modules, 103 named theorems**. Four prints use no axioms;
3 use propext alone, 49 propext and Quot.sound, 47 those two plus
Classical.choice. The old 14+14 modules contribute 116+105 named
theorems **not counted as new**. Classical choice can pick one of
several witnesses, e.g. a preimage wire. Fixed finite addresses have
explicit formulas in the proof. There are no computational-efficiency
guarantees on fixed logic. The original local lock [PREREG.md](PREREG.md)
is not an independent timestamp.

| New module | Count | Coverage |
|---|---:|---|
| Pack | 6 | Bit packing, recovery and physical-word round trip |
| Slots | 5 | Paired storage, one-toggle overwrite, noninterference |
| Block | 6 | Clock alignment, replay, previous snapshot stability |
| Swap | 3 | Empty history, partial prefix and exact block-boundary induction |
| Compiler | 5 | Arbitrary bounded time-varying machine, zero-bit case, replay count arithmetic |
| Sandwich | 7 | Predicate transfer, converse, minimization bound and ratio |
| Orbit | 9 | Shared rotated shift, cyclic scan, absolute-gap matching and identity labels |
| Digits | 8 | Sparse-column injection through k steps and full simultaneous reach |
| Three | 9 | X columns, reach at k and n, zero padding |
| Frame | 4 | Generic one-flip writer from a static orbit cover |
| Rows | 3 | 7k-column cover via cyclic row permutations |
| Pentagon | 9 | Five-shift map, telescope, kernel, bijection |
| PentOrbit | 7 | Explicit Y table, n-wire realization cover and reach via a binary subalphabet |
| Parity | 7 | Low bits, instantaneous partitions, mass ≥2 in 48 and event probabilities |
| Separate | 6 | Distinct nonzero Y orbit, injective X and Y letter tables |
| Weighted | 4 | Minimum decode width and strict integer slope |
| Eight | 5 | Benchmark correspondence, equal unrestricted costs, fixed-eight family |

Formal statements use natural numbers and Boolean words, rational
probabilities and errors. Histories are lists with most recent letter
first. The finite kernel law is formalized, not the construction of
a probability measure on infinite paths. The generic cost theorem
takes integer capacities L,s with D≤2^s and minimum witnesses; writing
the powers as ceiling logarithms, finite-history support by product,
real-valued interval extension, and interpreting recursion lengths as
naive step calls are written. The generic compiler targets a predicate
on every word, not a distributional loss criterion. [SERIAL.md](SERIAL.md)
and the sharper finite ball counts are written plus exact CPU only.

## CPU cross-checks and failed control

[exact.py](exact.py) uses integers and exact fractions. Independently:

    python3 -I -B exact.py > replay.json
    cmp replay.json exact.json

* 39 machines, 73,891 chronological arrivals (repeated prefixes
  counted), including all two-state binary time-homogeneous updates
  with both starts on all length-seven words; time-varying examples,
  non-powers of two, nonidentity zero, one name, bank wraparound and
  exact no-op accounting. The instrumentation counting step calls
  does not feed the controller.
* r=5 and 7 packetized examples, 460 and 2,660 bit arrivals per
  implementation, respectively. Verify the formula for the literal
  law, all prefix discriminator vectors, held reports, unrestricted Y,
  and both physical bit writers. These are not all stream histories.
* k=4 checks every one of 65,536 logical state-letter edges across
  the two tables; enumerates endpoint sets at tick 4 and Y from two
  letters at tick 12. Each k in {4,9,14,49} checks all time phases
  and eight wire choices plus a deterministic stream of 12n arrivals
  per writer and independent integer thresholds. The latter are
  necessary bounds, not exhaustive physical controller searches.
* Failed negative control retained: trying old words (1,0) versus
  (0,0) at k=4 produced two zero gaps, not a separation: bit 1 of v
  is zero. The corrected pair (3,0) versus (0,0) gives gaps 0 and
  1/4. This tests absence of *raw-history* equality only. It changes
  neither the source nor any theorem.
