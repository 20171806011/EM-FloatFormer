# Provenance, replay and proof boundary

## Nearby work

* [Evidence-clock energy, 943d939](https://github.com/20171806011/EM-FloatFormer/tree/943d939861575313627f421b95977f3c1257c755/research/causal-evidence-clock-energy) treats one unresolved erasure history and decisive hits. When both policies can stop on such a hit, its controller can prebook the all-miss schedule. Even its independent-noise stress test retains a distinct erasure and gives a fixed-read separation, not the optional-stopping result here. Our reports always carry uncertain evidence and the two clocks have overlapping but different quality laws. Both policies may decline or stop after any prefix.
* [Paid evidence order, e5d6d8a](https://github.com/20171806011/EM-FloatFormer/tree/e5d6d8a6ad508229652fff37712fa2cccedec0b1/research/causal-costed-evidence-order) treats a retained answer, disputed correlation and paid attempts. Here there is one specified conditional joint law, no earlier answer and no per-attempt surcharge. The sign-symmetric optima even have identical stop branches.
* [Causal active evidence, b58ea39](https://github.com/20171806011/EM-FloatFormer/tree/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification) gives general controlled-kernel, Bellman and policy-sharing criteria. Our finite test specializes that logic: clipping for optional stopping, the two opposing continuation preferences, the competing first action and a separate post-stop compression cut. We do not claim the general principle of backward induction as a discovery.
* [Adaptive pilot energy, c1b25b2](https://github.com/20171806011/EM-FloatFormer/commit/c1b25b2c809143ffa9a73f6d135fb35db8428e5d) prices calibrated amplitudes under bounded errors and shared offsets. [Compensated probing, 26e44f1](https://github.com/20171806011/EM-FloatFormer/commit/26e44f13ca87ac8cfdbec59a9ef4a9db81c693a6) distinguishes shared and separate noise. [Crossed update, 47f7204](https://github.com/20171806011/EM-FloatFormer/commit/47f72047acafadd3d9331ca376a5377fd9a543ce) adapts the use of a single paid report. [Prospective request memory, 9b8eacc](https://github.com/20171806011/EM-FloatFormer/commit/9b8eaccc342f148ecd54a2fa1ed81b4aa285b011) concerns identifying requested coordinates, not preserving noisy confidence for a second clock.

The study is restricted to these finite decision experiments, normalized holding and switching charges, and the stated information cut. There is no real capture, timing calibration, new dataset verdict, plug-power measurement, or claim that arbitrary intermediate durations would behave like a mixture of the given clocks.

## Reproduce

Python 3.12 (tested 3.12.16), standard library only:

```sh
bash verify.sh --cpu
```

For Lean use version 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with the prepared [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Set `M2_TOOLS` to the absolute parent of `lean-4.36.0-linux` and `mathlib4` with compiled dependencies, or supply absolute binary and library search paths in `PATH` and `LEAN_PATH`. No dependencies are downloaded.

```sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh --fresh
```

The normal run checks `SHA256SUMS` and byte-identical regeneration of `EXACT.json`, copies only project Lean sources to a fresh temporary directory, compiles with `--trust=0 -DwarningAsError=true`, checks each named theorem's printed dependencies against `propext`, `Classical.choice` and `Quot.sound`, replays each module using `leanchecker -v`, and compares `LEAN.txt`. The `--fresh` option also replays the transitive import closure of `Replay`. The `--emit-lean` mode generates the record without validating it; it is not the audit entry point.

## Kernel coverage

| Source | Named theorems | Checked content |
|---|---:|---|
| `Kernel.lean` | 7 | Legal durations, costs, unnormalized leaf optimum and its realization, start-score decomposition. |
| `Dual.lean` | 9 | Optional stopping for either class, unrestricted-message root lower bounds and attainment, averaging over finite lotteries. |
| `Premium.lean` | 13 | Clipped-row identity, root premium and strict criterion, symmetric binary no-gain at every price. |
| `Binary.lean` | 10 | Channel normalization and garbling, posteriors, terminal decisions, continuation choices, legal policies, exact common-cap mixture and both dual bounds. |
| `Reports.lean` | 7 | Graded likelihood normalization, integer risk scale, uncompressed branch-risk and cost tables. |
| `Graded.lean` | 6 | Legal graded witness trees, their common risk and costs, priced root and finite-lottery bounds. |
| `Cells.lean` | 4 | Integer stopping credits and 384 continuation-cell tests, including necessary tight-cell shape checks by kernel reduction. |
| `Allocation.lean` | 6 | Summing credits for any label map, both risk floors, four-label necessity and explicit integer-cost witnesses for 2–6 labels. |

Total: **62**. `Replay.lean` imports the branches. `decide +kernel` is kernel reduction, not a native evaluation certificate. The interpretation of the pooled-cell counts as a terminal Bayes experiment follows by adding likelihood columns; the Lean memory calculations operate directly on those counts. The classification of equality into an energy optimum at every label count is a written counting argument in [MEMORY.md](MEMORY.md), separately checked by exact enumeration. The finite-hull argument for arbitrary independent seed laws, information-cut semantics, elapsed-time accounting, graded garbling, and minimality statements beyond the root criterion are written or CPU checks, not separate Lean theorems.

## Independent CPU oracle

`oracle.py` does not parse Lean tables, prover results or stored outputs. It constructs the channels from their conditional errors. It expands both truths, pays every selected slot, checks path time, and minimizes over both answers and abstention at each terminal history. Exact fractions only. It compares the resulting whole convex chains with an independent message-partition enumeration at full capacity and separately computes the clipped-row score. Every recorded edge is checked by its supporting price against all candidate points.

* Direct raw timing/stopping trees, including immediate stop: binary 12 preallocated versus 14 feedback; graded 192 versus 794. These are timing/stop trees after optimizing terminal actions, not the number of all possible decoder programs.
* With six first reports there are 877 canonical stop/message partitions, ordered by first appearance of positive labels. Zero means stop and leaves the report available for an immediate decision. The other cells pool likelihoods before decoding. Including every legal next-duration assignment and the no-read option yields 2,631 preallocated and 7,985 feedback candidates at full capacity. These are candidates, not distinct losses or independent observations.
* The `chain` field under the corresponding `unrestricted.pre` or `unrestricted.flex` object is a list of (expected loss, expected energy) vertices. `compressed.rows` stores a separate chain for each message cap. For precision, the full paths are `binary.unrestricted.pre.chain`, `graded.unrestricted.flex.chain`, and so on. Interpolation represents randomizing policies, never using a new clock. The displayed price examples are certified at the named risk caps; scores should not be mistaken for energy alone.
* A raw script writes its first duration then the decision after each first symbol: `-` stops, `S` or `L` reads again. In a compressed script, the digits after the first duration are the state assignments (zero stops); the characters after the colon give the booked durations by positive label. The graded symbol order is $H_0,H_1,M_0,M_1,W_0,W_1$. In the cell certificate the same order runs from least to most significant bit. `actions` strings contain terminal answers in lexicographic visited-history order, with `-` for abstention.

The modeled storage is reserved at the same power on both sides. The count of retained symbols after deciding to continue is not the peak number of physical registers. A lower bound given free independent randomness does not mean a seed, timer or branch controller is free to implement on hardware.
