# Reproducibility

## Offline inputs

Use the exact unchanged siblings from 20171806011/EM-FloatFormer below.
The SHA-256 pins apply to their respective SHA256SUMS files.

* [research/causal-rolling-width at d0c2c5ef3bb106b44e70f1cdbd6bdbb8c011680c](https://github.com/20171806011/EM-FloatFormer/tree/d0c2c5ef3bb106b44e70f1cdbd6bdbb8c011680c/research/causal-rolling-width)
  `7dab8538bd779f898a82daab0f6d996059f5410bff6391343286d8767d9d217c`
* [research/causal-alphabet-compiler at 1867f363ccab2d807cb2addc784cf82fc581f0b0](https://github.com/20171806011/EM-FloatFormer/tree/1867f363ccab2d807cb2addc784cf82fc581f0b0/research/causal-alphabet-compiler)
  `f035924be61325f84ef552e7a00e48f27452c45ee67d07239b085eb512e02dfb`
* [research/causal-autonomous-compiler at 3fdbd8bea6e5417b74a5d9e048e9a87ece40850d](https://github.com/20171806011/EM-FloatFormer/tree/3fdbd8bea6e5417b74a5d9e048e9a87ece40850d/research/causal-autonomous-compiler)
  `e50cab35876d7edd0afe7340a201702e63cb4d75218ef758bbfe07b696226483`

Use Linux with Bash, GNU coreutils, util-linux, Python 3.10+ and Lean
4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) including
leanchecker. Run from this package with the three siblings:

    sha256sum -c SHA256SUMS
    bash verify.sh --fresh

For a different layout:

    ROLLING_DIR=/absolute/path/to/causal-rolling-width \
    ALPHABET_DIR=/absolute/path/to/causal-alphabet-compiler \
    AUTONOMOUS_DIR=/absolute/path/to/causal-autonomous-compiler \
    LEAN_BIN_DIR=/absolute/path/to/lean-4.36.0-linux/bin \
    bash verify.sh --fresh

The verifier hashes all four source manifests and the local freeze,
recomputes exact.json byte for byte, and builds only source files in an
empty temporary directory. No inherited script or object file is run.
For each of 41 modules it executes the equivalent of

    lean -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o <temporary>/<module>.olean <module>.lean
    leanchecker -v <module>

The run ends with `leanchecker --fresh -v BinaryWitness`. The --quick
option omits only the last transitive check. The verifier sets low priority
and one permitted CPU, with maximum virtual address space 2,999,984,128
bytes per Lean or checker process and 128 MiB for Python. No GPU, training,
external experiment, service call or weight file is used.

## Formal coverage

There are 72 new named theorem reports in 10 modules. Nine need no
axioms, one Quot.sound only, three propext only, 26 propext with
Quot.sound, and 33 those two with Classical.choice. All 72 complete
reports are saved. The 31 inherited modules contribute 215 more named
reports (rolling 14/116; alphabet prefix 6/32; autonomous 11/67).
The replay checks all 287; they are not 287 new claims.

| Module | New reports | Kernel scope |
|---|---:|---|
| Eventual | 8 | Least transient and period, pull-back to the earliest suffix, period divisibility |
| FirstReturn | 7 | Unary tick and deterministic suffix propagation, ordinary lower bound and finite necessity |
| OddPeriod | 6 | No stutter, XOR alternation, constraints on every return, physical lower bound |
| Relabel | 12 | Swapping one pair of coordinates, XOR translation, preserving one-bit moves |
| Tour | 7 | Arbitrary adjacent endpoints, reversal and joining opposite cube faces |
| ClosePrefix | 5 | Gray path with a prescribed closing prefix for every dimension and admissible length |
| Lasso | 5 | Finite orbit preserves entire future, arbitrary tail attachment and initial zero |
| Realize | 7 | Ordinary and physical constructions with no time input at any tick |
| UnaryCost | 10 | Both equivalences, finite iff eventually periodic, rounded bit optima, surcharge criterion |
| BinaryWitness | 5 | Every positive period and nonnegative transient realized by a binary demand; 001 example |

Classical choice supplies finite static inverses and selectors in the Lean
existence proof, not an oracle receiving past information. The geometry
and end-to-end infinite-word optimum use the actual inherited no-clock
definitions. A cardinality interpretation of a full injective cube order,
ordinary graph terminology, literature comparison, English and Chinese
exposition, explicit word lists and Python enumeration are not separately
checked by Lean. There is no assertion that Python and Lean have been
proved extensionally equivalent.

## Independent CPU check

    python3 -I -B exact.py > /tmp/unary-output.json
    cmp /tmp/unary-output.json exact.json

At b=0 through 3, enumeration visits all 65,622 deterministic one-write
transition tables. From zero it reduces these to 36 (b,tail,cycle)
triples, then checks every binary labeling of every such chronological
orbit once (2,304 assignments; unused words are irrelevant). To recover
minimal output t,p it checks equality over a finite transient and a
complete physical turn. If an earlier start has any period, its least
period divides the physical one by the pull-back argument in PROOF.md;
the finite scan is sufficient. Exactly 966 assignments have a shorter
output transient and 484 have a shorter period than the physical orbit.
The sets of binary output words agree in both directions with the capacity
test at each b: 2, 6, 36, and 1,056 distinct words, respectively. Their
sum is not a count of globally distinct sequences across dimensions.

At b=0 through 9, the second check builds all 521 requested (b,r) orders
and all 88,404 permitted tail placements. It builds the transition table
and follows it until first repetition, testing 25,784,331 visited vertex
occurrences in total. These are finite validation counts, not the general
proof or a claim of optimal running time. The freeze is a local checksum,
not an independently timestamped registration.
