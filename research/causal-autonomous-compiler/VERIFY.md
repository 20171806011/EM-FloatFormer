# Offline replay and scope

Use these two unchanged source directories from 20171806011/EM-FloatFormer.
The SHA-256 pins are for their respective SHA256SUMS.

* [research/causal-rolling-width at d0c2c5ef3bb106b44e70f1cdbd6bdbb8c011680c](https://github.com/20171806011/EM-FloatFormer/tree/d0c2c5ef3bb106b44e70f1cdbd6bdbb8c011680c/research/causal-rolling-width)
  `7dab8538bd779f898a82daab0f6d996059f5410bff6391343286d8767d9d217c`
* [research/causal-alphabet-compiler at 1867f363ccab2d807cb2addc784cf82fc581f0b0](https://github.com/20171806011/EM-FloatFormer/tree/1867f363ccab2d807cb2addc784cf82fc581f0b0/research/causal-alphabet-compiler)
  `f035924be61325f84ef552e7a00e48f27452c45ee67d07239b085eb512e02dfb`

With the two siblings, Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
including leanchecker, Python 3.10+, Linux Bash, GNU coreutils and util-linux:

    sha256sum -c SHA256SUMS
    bash verify.sh --fresh

For non-sibling installations:

    ROLLING_DIR=/absolute/path/to/causal-rolling-width \
    ALPHABET_DIR=/absolute/path/to/causal-alphabet-compiler \
    LEAN_BIN_DIR=/absolute/path/to/lean-4.36.0-linux/bin \
    bash verify.sh --fresh

The script checks the three manifests and local precommit,
recomputes exact.json byte for byte, and builds the required 31
modules from source in a new empty directory. Old scripts and old
object files are not used. All axiom reports must match the saved
AXIOMS_<module>.txt files. Each module passes

    lean -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o <temporary>/<module>.olean <module>.lean
    leanchecker -v <module>

The final command is `leanchecker --fresh -v ClockBoundary`.
Option `--quick` omits only that final transitive replay. The script
uses one allowed CPU at low priority, 2,999,984,128 bytes maximum
virtual address space per Lean/checker process and 128 MiB for the
Python process. No training, network connection or GPU is needed.

## Kernel coverage

**11 new source modules with 67 named theorem reports.** Two require
no axioms, one Quot.sound only, five propext only, 26 propext and
Quot.sound, 33 those two plus Classical.choice. Twenty inherited
modules contribute a further 148 reports (14 modules and 116 reports
from rolling-width; 6 modules and 32 reports from the generic prefix
of the alphabet compiler). No fixed-scalar sibling is needed. The
old public-time result is not used as a substitute for clockless
simulation. Its types appear as a comparison in ClockBoundary.

| Module | Count | Result |
|---|---:|---|
| Toggle | 8 | Data and parity effects of one positive address, including zero data column |
| RotorPhase | 8 | Physical parity count, row index, initial phase, wraparound |
| Automaton | 7 | Total bounded device, word replay, full-machine predecessor, prelude decoding |
| PreludeKey | 5 | Existence and initialization of both encoding modes |
| RowWrite | 7 | Within-bank write, other-bank preservation, old origin unchanged |
| Invariant | 5 | Base case, exact prefix replay and recovered origin at swap |
| Advance | 4 | Non-boundary and both boundary transitions, exceptional-mode exclusion |
| Autonomous | 5 | Clockless types and application to every finite history including zero bits |
| NoClock | 8 | Arbitrary report predicate, reverse simulation, minimum width and ratio |
| PhaseCell | 5 | Local lower bound and exact power-of-two cell capacity, one actual flip |
| ClockBoundary | 5 | Unary public-time vs clockless test and old-transition count arithmetic |

The comparison uses integer caps D≤2^s and complete machines on
[0,2^L). The clock-free writer takes only word and letter; readout
takes only word. History lists are newest-first in Lean. The fixed
prelude mode exists by cases on a predicate over the whole device.
Finite search, its design-time cost, padding unused states, ceiling
logarithms, translating an initial word, interpreting step counts as
an evaluation strategy, and the optional simpler sentinel design are
written arguments, not extra kernel theorems. [PREREG.md](PREREG.md)
is a local lock, not a third-party timestamp or a priority claim.

## Independent CPU checks

Run `python3 -I -B exact.py` and compare its standard output with
[exact.json](exact.json). All computations are integer or Boolean.
The test harness keeps an oracle logical state and phase for checking,
but neither is an input to the compiled functions. They receive
only the physical word and, for writing, the next letter. Static
constants are derived once from the complete transition table.
The trace fields returned to the harness do not feed back into it.

* All 16 binary updates on two states, both starts. All 256 unary
  updates on four states, all four starts. Seven additional specified
  cases (including a one-label device, non-power-of-two alphabet,
  and two predecessor edge cases; these are runs, not claimed unique
  machines). For each, breadth-first search closes the reachable
  product, checking each physical word has a unique oracle state and
  phase, and checks **all** outgoing letters. Total for 1,063 runs:
  62,037 visited words and 128,972 edges, 37,050 zero-column flips.
* Eight larger sampled streams, each 2,048 ticks, with L=3,5,6,9
  and both startup modes. These are traces, not exhaustive graphs.
* All physical old words and commands for M=2,4,8: 2,120 checks.
  These tests do not establish a global optimum.
* Counter-controls: skipping a zero-column toggle makes a last-letter
  machine report 0 instead of 1 on 101. Always treating a second row
  with a seed snapshot as virgin would report 0 instead of 2 on 0011.
  A literal two-letter zero prelude from state zero in a four-cycle
  reaches 2, not the required seed 1. One table has a prelude only
  from an unreachable state; another has a one-step incoming edge but
  no length-two predecessor. The exceptional-mode distinction is
  therefore tested separately from the data-encoding invariant.
