# EM-FloatFormer · Seven revised preprints

22 December 2026 · LV5 01–05 and R304 I–II · 180 pages

| No. | Preprint PDF | Source | Pages | Zenodo DOI |
|---|---|---|---:|---|
| 01 | [Calibration Timing, Private Timing Randomization, and Online Credit Accounting Under Irreversible Memory Bottlenecks](01-calibration-timing-and-credit-accounting.pdf) | [TeX](01-calibration-timing-and-credit-accounting.tex) | 30 | [10.5281/zenodo.25519844](https://doi.org/10.5281/zenodo.25519844) |
| 02 | [Pointwise-Optimal Causal Erasure Recorders on Public Control Trees and the Complexity of Support Discovery](02-causal-erasure-recorders-and-support-complexity.pdf) | [TeX](02-causal-erasure-recorders-and-support-complexity.tex) | 24 | [10.5281/zenodo.25520026](https://doi.org/10.5281/zenodo.25520026) |
| 03 | [Minimax Coherent-Aperture Delay Limits and Non-Divisible Multi-Block Harmonic Archives](03-coherent-aperture-and-harmonic-archives.pdf) | [TeX](03-coherent-aperture-and-harmonic-archives.tex) | 25 | [10.5281/zenodo.25520077](https://doi.org/10.5281/zenodo.25520077) |
| 04 | [Operational Archive Certificates, Paid Continuation Covers, Coupled Destructive Frontiers, and Irreversible Rollback](04-archive-certificates-coupled-destructive-frontiers.pdf) | [TeX](04-archive-certificates-coupled-destructive-frontiers.tex) | 27 | [10.5281/zenodo.25520112](https://doi.org/10.5281/zenodo.25520112) |
| 05 | [Amortized Noisy Linear Law Acquisition Under Hard Persistent Memory and Autonomous Clocks](05-amortized-noisy-law-acquisition.pdf) | [TeX](05-amortized-noisy-law-acquisition.tex) | 33 | [10.5281/zenodo.25520136](https://doi.org/10.5281/zenodo.25520136) |
| 06 | [Two Adaptive Reads Suffice at the Exact Pairing Frontier: Global Partition Closure, Unilateral Counterexamples, and Fixed-Budget Separations in Post-Sealing Dual-Bank Coding](06-r304-cap-core.pdf) | [TeX](06-r304-cap-core.tex) | 29 | [10.5281/zenodo.25520013](https://doi.org/10.5281/zenodo.25520013) |
| 07 | [Quantitative Stability, Second-Order Asymptotics, and Reuse Phase Transitions for Two-Bank Adaptive Double-Read Archival Coding](07-r304-analytical.pdf) | [TeX](07-r304-analytical.tex) | 12 | [10.5281/zenodo.25519897](https://doi.org/10.5281/zenodo.25519897) |

## What was checked

The [LV5 research snapshot](https://github.com/20171806011/EM-FloatFormer/tree/644b626ff2583da0231892fa003b79da544747f3/research/lv5-open-dec17) and the [R304 snapshot](https://github.com/20171806011/EM-FloatFormer/tree/9bf89ceb4636e52c18f2faaf67d57c811fcd3bba/research/lv5-r304-adaptive-double-read) contain the original research files. This directory contains the revised preprints. Each paper combines analytical arguments with the checks described below. No paper is advertised as fully formalized.

- **01.** Lean 4.19.0 checks selected discrete lemmas across 15 files, including two mirrored modules. Some matrix-chain checks use compiler-backed Boolean reduction. The revised text states this scope and qualifies the fixed-seed example.
- **02.** Eight Python audits reproduce finite examples. Only R230 in that set runs in the original suite workflow. The additional Lean file proves the residual scan recurrence for the interval program. The general causal construction and the complexity results are analytical.
- **03.** The signed projection has conditional mean zero. The absolute value supplies a bound. The added Lean checks cover root cancellation and the absolute-value counterexample. The probabilistic and asymptotic arguments remain analytical.
- **04.** Lean 4.37.0 checks 25 files for R279–R303. The R301 fixed-schedule formula is the optimum over schedules. The revision corrects the overlap minimum and accounts for unused budget. The general error exponent argument is analytical.
- **05.** The R201 core has 162 theorems checked under Lean 4.36.0 and a separate exact rational replay. The strict one-bit gap at a single paid query requires at least two deadlines. With one deadline the requested direction can be queried directly.
- **06.** Six R304 files were checked with Lean 4.36.0 and mathlib v4.36.0. The partition argument depends on `CrossingEnclosure`, `StructuralCert`, and `CertificateBridge`. In particular, mapping arbitrary candidate components to admissible local words remains an external proof obligation. Both banks must obey the depth-two query rule. The unilateral full-bank relaxation has different behavior.
- **07.** The analytical companion takes the partition theorem as an input. The hard alphabet cap implies the entropy bound, with no converse. The remainder bounds constrain the lower and upper limits. The added Lean check verifies the entropy counterexample.

The [39 LV5 audit outputs](checks/replay.log) matched the archived references byte for byte. For R304, two arithmetic implementations checked 17,782 distinct keys over eight shards. The [combined check](checks/aggregate.log) matches the individual shard hashes to the signed upper-bound table. Each arithmetic implementation shares the underlying structural reduction. Numerical agreement does not prove that reduction.

## Reproducing selected checks

From this directory, check the file digests and run the independent spot checks with Python 3.11 or later and mpmath 1.3.0.

```sh
sha256sum -c SHA256SUMS.txt
python3 checks/independent.py
R=../../research/lv5-r304-adaptive-double-read
python3 checks/table_check.py "$R" checks/replay-0-3.log checks/replay-4-7.log
```

The table check verifies the combined transcripts. The first log stops after shard 3 and the second contains only shards 4–7. To recompute the cases themselves, run the [R304 reproduction instructions](../../research/lv5-r304-adaptive-double-read/REPRODUCE.md). The [independent numerical calculation](checks/independent.txt) is a high-precision cross-check of the crossing parameters.

The eleven [additional Lean lemmas](checks/PublicationChecks.lean) use Lean 4.36.0 with mathlib v4.36.0. The [axiom output](checks/newchecks.log) covers those eleven lemmas. With that toolchain and the dependencies of the [R304 Lean package](../../research/lv5-r304-adaptive-double-read/lean4/README.md) available, the following command checks them from this directory.

```sh
P="$PWD/checks/PublicationChecks.lean"
(cd ../../research/lv5-r304-adaptive-double-read/lean4 && lake env lean "$P")
```
