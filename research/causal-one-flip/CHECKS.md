# Reproduction and proof scope

## Offline commands

Use Linux with Bash, Python 3, GNU coreutils, util-linux (taskset and
prlimit), and Lean 4.36.0 including leanchecker. No Mathlib, project
checkout, network fetch, solver, model weights or GPU is needed. If this
Lean version is not on the path, set LEAN_BIN_DIR to its bin directory.

    sha256sum -c SHA256SUMS
    bash verify.sh --fresh

The verifier compares exact.json byte-for-byte, builds in a private new
temporary directory, checks all axiom outputs, calls leanchecker on each
module, and requests leanchecker --fresh -v Result for the transitive
closure. The --quick option skips only the last full replay. The
Lean command for each module is:

    lean -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o <temp>/<module>.olean <module>.lean

The wrapper uses a single allowed CPU, nice 19, 2,999,984,128 bytes of
Linux virtual-address space per Lean/checker process and 134,217,728 bytes
for the Python process. These are **not** hardware energy or peak
working-memory measurements. The verification is fail-closed on a
different Lean commit, modified content, proof shortcut in the scanned
sources, anomalous axiom reports, or nonzero exit.

The local content lock is [PREREG.md](PREREG.md); its digest is recorded
separately. This is a local pre-run record, not a timestamp service or
external registration. The compulsory-alias result was added afterwards.

## What was checked in Lean

12 project modules with 106 named theorem reports, from Init only.
The individual outputs are AXIOMS_<module>.txt. Two reports use no
axioms, nine use propext, 46 use propext and Quot.sound, and 49 use
propext, Classical.choice and Quot.sound. These are counts of named
declarations, not claims of 106 independent discoveries. In particular,
the first two pigeonhole helpers reuse material from the earlier
passive q-grid argument.

| Module | Reports | Scope |
|---|---:|---|
| Pigeon | 5 | Distinct bounded marks, pigeonhole and missed choices |
| Register | 9 | Binary register, at-most-one Hamming equivalence, commuting toggles and syndrome |
| Fork | 9 | Four-row obstruction against arbitrary second moves |
| Process | 12 | Positive normalized masses, power-of-two closure and target statistics |
| Necessary | 8 | Causal relaxation, rational error separation, both converses |
| Banks | 7 | Explicit causal update rules, exact widths even under relaxed necessity |
| Reach | 13 | Simultaneous-time coverage for each task and exact abstract label thresholds |
| Aliases | 7 | Two-ball intersection at most two, per-row-pair forced aliases |
| Arithmetic | 15 | Finite sums, elementary Cauchy and incidence multiplicity |
| Occupancy | 6 | Any nonrepeating covering list for one slice obeys d³≤n(3d−2); different slices are disjoint |
| TwoTick | 9 | Exact initial two-step target sets and bijective indexing of Y |
| Result | 6 | One-step input equivalences and both iff thresholds for rational reports |

The final theorem measures predictions in units of mass: e is rational,
0≤e<1/2; a valid rational report is within e of the integer 8d+F.
One unit is 1/(8d²) probability. The model does not require outputs to
be clamped. Exact achievable reports are valid probabilities after
normalization, so also insisting on valid probabilities leaves the answer
unchanged. Compiling with trust level 0 still uses the listed standard
Lean axioms and Lean's kernel.

**Written steps, not separately formalized.** Normalizing reports to
probabilities, the same triangle inequality for arbitrary real reports,
the induced probability measure on infinite sequences and positivity of
finite products, the fixed-length bit conversion, the general c-child
union formula (the needed four-row converse *is* formalized), translation
of the Y set from a different starting index, and forming the union of
four finite enumerations and rounding the occupancy lower bound are
written deductions. No mean-risk, randomized protocol, hardware-energy,
or exact minimum occupancy result follows.

## Separate exact CPU cross-check

    python3 -I -B exact.py > replay.json
    cmp replay.json exact.json

The second command is meant for a working copy. The script uses only
integers for d=8,16,32,64,128,256:

* It checks 1,397,760 possible integer source-mass rows (including
  potentially unreachable pairs), coverage witnesses per target and
  all one-step partitions by target count. It enumerates the two-step
  sets from zero and compares them to their exact descriptions.
* All 65,536 marked 4×4 incidence patterns are tested. 3,645 satisfy
  the pair and loop restrictions. None has at least two marks per row.
  It checks 3,575 one-step center subsets over b=1,…,12: all nonempty
  subsets for b≤9, then all size-four subsets. The union-capacity test
  rejects widths left possible by the fan-out plus radius-two test.
* For d=8, the only tested case with b≤12, all 16,384 X and 2,048 Y
  clock-phase/input/register edges are checked, including a fixed
  bit-isometric relabeling. Breadth-first traversal from zero actually
  reaches all 2,048 and 256 phase-register pairs respectively, across
  all times, not necessarily all at a single instant.
* Fourth-tick alias counts use the two-bank support formula and explicit
  row intersections, with direct replay of the selected four-letter
  histories through d=32. The reported occupancy lower bound is four
  times the rounded-up per-slice lower bound. A negative control shows
  why granting a current-letter copy to a decoder defeats the single
  fork test; it does not purport to implement the whole task for free.

Exact CPU examples are not a substitute for the all-d proof. No
unrestricted algorithm search or floating-point approximation is used.
