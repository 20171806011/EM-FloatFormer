# Scope and independent replay

## Reproduce

Linux, Bash, GNU coreutils, Python 3.10+, util-linux and an installed
Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) with
leanchecker suffice. No project dependencies beyond Init. If needed,
set LEAN_BIN_DIR to the installed bin directory. From this directory:

    sha256sum -c SHA256SUMS
    bash verify.sh --fresh

The script checks the local content lock, re-runs the exact Python
cross-check, compiles into an empty private scratch directory,
compares all axiom outputs byte-for-byte, replays each module with
leanchecker, and requests leanchecker --fresh -v Result. The --quick
option skips only the final transitive fresh check. Each local module is
compiled with

    lean -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o <temp>/<module>.olean <module>.lean

Single allowed CPU, low priority, address space cap 2,999,984,128
bytes per Lean/checker process and 134,217,728 bytes for Python.
No network fetch, model training or hardware experiment is used.

## Formal statements and boundaries

14 modules, 116 named theorem reports. Axiom output files are
AXIOMS_<module>.txt: four reports use none, eight propext only, one
Classical.choice only, 44 propext and Quot.sound, and 59 propext,
Classical.choice and Quot.sound. Counts are not a novelty measure.
Pigeon, Register and parts of Arithmetic, Counting, Model and Star
adapt earlier one-flip utilities and proofs. The local pre-run lock
[PREREG.md](PREREG.md) is not an external timestamp. The specific
permanence argument, its block refinement and the short-horizon optimum
were obtained after the initial formulation.

| Module | Reports | What is covered |
|---|---:|---|
| Pigeon | 3 | Bounded distinct markers |
| Register | 9 | Binary Hamming cap, XOR readout |
| Arithmetic | 11 | Finite sums and indicators |
| Source | 15 | Parameters, normalized positive mass, update ranges, letter equivalences |
| Reach | 5 | Basis generation and simultaneous coverage for both tasks, X also at k |
| Model | 6 | Rational error separation and Q-label iff for each task |
| Star | 6 | First-symbol fan-out and sharp Y width |
| Cube | 6 | Weighted whole-cube upper bound for distinct endpoints, per-flip lower bound |
| Lower | 10 | Integer envelopes for all t≥2, strict factor three, unbounded witnesses |
| Bank | 15 | Cyclic XOR banks, wraparound, noninterference and k(d−1) construction |
| Counting | 11 | Indicator sums, reversible translation and cube edge counting |
| Edges | 10 | Fixed representative choice, consistency, unique immediate return and reverse conflicts |
| Persistence | 6 | Finite mass, compulsory growth below 2(d−1), contradiction |
| Result | 3 | Exact two-slot widths, general bounds, explicit unbounded ratio family |

The Lean error e is rational, measured in whole **mass** units. A
report within e<1/2 corresponds to probability error below 1/(4dQ).
The combined theorems use clocked, deterministic, arbitrary rational
reports; the constructive decoders give valid normalized probabilities.
The lower bounds use an even more permissive history-to-tag assignment.
See the definitions in Model.lean and the consistency proof in Edges.lean.

Written steps: division by the normalizing denominator and conversion to
absolute probability error; triangle inequality for arbitrary real
reports; finite-product positivity and the induced infinite source;
the bit interpretation of Q; the elementary exponential limit; the
first-branch union and reverse-block refinement for h>1; and the
two-tick construction and its finite optimum. The formal two-slot
**perpetual** optimum does not rely on the written two-tick calculation.
The geometric refinements are used for the stronger numerical finite
bounds in the table; they do not enter the formal unbounded ratio.

## Independent integer checks

[exact.py](exact.py) uses Python integers and assertions, without loading
or generating Lean declarations. Its output [exact.json](exact.json)
contains counts, not raw signal data. In a working copy:

    python3 -I -B exact.py > replay.json
    cmp exact.json replay.json

* Only d=8,k=2 uses full register enumeration. All 262,144 X
  phase/register/input edges and all 1,024 Y register/input edges pass.
  The selected transition system in this case has exactly one
  immediate return per old X word versus all eight for Y. This is a
  negative control for applying the reverse-edge claim to Y.
* **Retained failed check.** An initial eight-tick exploration did not
  fill the X cube: it reached 9,801 of 16,384 words. The code now
  explicitly checks non-saturation at eight ticks and records every
  layer through tick fourteen, when all 16,384 words are reached.
  This is physical occupancy, not the 64 logical X forecasts already
  available at tick two. There is no full-cube assumption in the proof.
* The first-branch union formula is tested on 8,148 combinations of
  cube dimension, nonempty center subset and radius. The separate
  finite two-tick compiler checks initial, intermediate and terminal
  decodability for d=8,16,32,64,128,256. Block-return suffix counts
  are enumerated in six small cases; the general argument is written.
* For r,k = (3,2), (4,2), (4,3), both implementations are replayed on
  witnesses for every index at the common length L. For larger rows
  through r=10,k=100, each direction set and nine witness indices per
  task are checked; when L>64 the final readout is checked rather
  than every intermediate readout, while the write cap is always
  checked. Complete paired mass rows are used up to Q=256, selected
  test pairs beyond that. The last r=k=17 row is counting only.
* Full cardinalities are never inferred from the sample witnesses.
  Integer binomial sums and binary search supply the first feasible
  widths for the stated **necessary inequalities**, not a search
  over unrestricted controllers. The weighted product test is also
  evaluated when the resulting lower bound is at most 10,000 bits.
