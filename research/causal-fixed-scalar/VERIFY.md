# Verification contract

## Offline replay

Supply the sibling directory
[research/causal-rolling-width at d0c2c5ef3bb106b44e70f1cdbd6bdbb8c011680c](https://github.com/20171806011/EM-FloatFormer/tree/d0c2c5ef3bb106b44e70f1cdbd6bdbb8c011680c/research/causal-rolling-width).
The exact SHA-256 of its SHA256SUMS must be

    7dab8538bd779f898a82daab0f6d996059f5410bff6391343286d8767d9d217c

The new directory and the pinned sibling are sufficient; no Git
history, connection to a service or account is needed for replay.
Install Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
including leanchecker, Linux Bash, GNU coreutils, util-linux and
Python 3.10+. From this directory:

    sha256sum -c SHA256SUMS
    bash verify.sh --fresh

For a non-sibling checkout use an absolute path:

    ROLLING_DIR=/absolute/path/to/causal-rolling-width bash verify.sh --fresh

Set LEAN_BIN_DIR to the installed bin directory if it is not on PATH.
The script verifies both manifests, compares fresh Python output with
[exact.json](exact.json), then builds all 14 old and 14 new source
modules from Init in an empty temporary directory. It does not
execute the old verification script or load any old build products.
Each source module is individually checked with

    lean -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o <temporary>/<module>.olean <module>.lean
    leanchecker -v <module>

All axiom reports must match the corresponding AXIOMS_<module>.txt
byte for byte. The final check is

    leanchecker --fresh -v FiniteCase

The --quick option skips only that final transitive check. Processes
are limited to one allowed CPU at low priority, 2,999,984,128 bytes
of virtual address space per Lean/checker process, 134,217,728 for
Python. Each replay starts from source. No model, RF data, training,
network calls or GPU are used.

## What the kernel checks

105 new named theorems in 14 modules. Of the 105 reports, 5 use no
axioms, 8 use propext alone, 41 use propext and Quot.sound, and 51
use propext, Classical.choice and Quot.sound. The pinned dependency
contributes another 116 reports, not counted as new results.
Classical.choice allows e.g. a decoder to select a witness for a
reachable codeword. Concrete finite algorithms are given in the proof
and exercised independently. No complexity bound on their free logic
is part of the theorem.

| Module | Count | Main coverage |
|---|---:|---|
| Ribbon | 12 | Bit rotation, XOR linearity, periodicity |
| Columns | 12 | Injective labeling, parity, basis, rotation and preimages |
| BeaconLaw | 13 | Positive normalized kernel, rational singleton probabilities, updates and letter partitions |
| Tape | 13 | Agreement along even one common suffix of L reports forces equality of the full logical state |
| Recover | 8 | Deterministic online interface, decoding from fixed-error predictions, names and midpoint |
| Relabel | 6 | History relabeling, encoder simulation in both directions, X feasibility and reachability |
| Rotating | 7 | Y reachability, static physical syndrome with clocked index selection, exact width |
| Cofinal | 3 | Factorization and explicit arbitrarily large parameters, no primality requirement |
| Transit | 11 | Shared-letter cancellation and periodic observation differences |
| Isometry | 8 | Bijection of labels, exact absolute gaps for every common input, matching across tasks |
| Horizon | 2 | Sharp L−1 delay examples and equal-time reachability |
| Fixed | 4 | Twins, exact unrestricted label cost, general bounds and fixed-error family |
| Boundary | 3 | Raw-history mismatch and the one-bit leaky-writer counter-control |
| FiniteCase | 3 | r=17 parameters, t=1024 integer threshold, >1,417 ratio, exact Y and constructive X upper bound |

Lean e is an absolute rational **probability** error for the new
task. The old scaled-error convention is not used for the new source.
The auxiliary call to an old zero-error predicate in a converse
simply turns an already exact logical decoder into the weak tag
condition. The step is made only after proving causal recovery.
Lists store words newest-first; the written examples are chronological.

The finite kernel law and update dynamics are formalized, not a
measure on infinite sequences. Written steps include positivity of
finite products and process interpretation, translating nonzero
fixed initial words, extending interval disjointness to arbitrary
real reports, the bit-count and order notation, the count of length-h
report classes, the different-branch endpoint count, and the
first-branch volume refinement from the earlier paper. The >1,420
ratio uses that refinement; the >1,417 result is independently
kernel-checked. The tiny local lock [PREREG.md](PREREG.md) is not a
third-party timestamp or a claim of priority.

## Exact numerical checks

[exact.py](exact.py) uses Python integers and fractions only.
The generated [exact.json](exact.json) contains the test counts and
finite bounds. It can also be reproduced directly:

    python3 -I -B exact.py > replay.json
    cmp replay.json exact.json

For r=5, both logical transition tables (2,097,152 state-letter
edges in total) are checked. For every old state and every letter,
the code checks linear rotation of the L-bit label plus a
letter-dependent offset. This is an edge certificate for the
common-input identity, not a quadratic enumeration of pairs. All
32,768 states per task have their entire zero and patterned
continuation reports compared; the different-branch reachable sets
are enumerated to k=3. Both one-flip implementations replay all
equal-length reachability witnesses, 983,040 updates total, then
an additional 3,840 updates per task on a mixed stream. These are
not all possible physical registers. An incorrect instantaneous-bit
reduction and an incorrect raw-history isometry have explicit negative
controls. For larger rows, only necessary integer tests and sampled
rotated moves are performed; complete column enumeration ends at r=11.
