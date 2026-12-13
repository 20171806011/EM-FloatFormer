# Replay and scope

No network, external service, paid tool, empirical data, or package installation is used by the scripts. From this directory:

```sh
bash verify.sh --cpu       # check hashes and reproduce the exact Python record
bash verify.sh             # also recompile and replay each local Lean module
bash verify.sh --fresh     # also recheck the aggregate and all transitive imports
```

Use Python 3.11+ and, for the last two commands, Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` with built [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and its dependencies. Supply `M2_TOOLS` as the absolute parent of `lean-4.36.0-linux` and `mathlib4`, or set absolute `PATH` and `LEAN_PATH` entries. The replay copies sources into a clean temporary directory, using `--trust=0 -DwarningAsError=true` plus `leanchecker`. Each named theorem has an explicit axiom report, checked against the allow-list `propext`, `Classical.choice`, `Quot.sound`. [LEAN.txt](LEAN.txt) and [EXACT.json](EXACT.json) are compared byte for byte. [SHA256SUMS](SHA256SUMS) pins the package.

## Lean boundary

**193 named theorems**, of which **57 are new**. There are no unverified imported project modules. [Replay.lean](Replay.lean) imports the full local dependency graph. The inherited 136 named theorems, [MODEL.md](MODEL.md) and [PROOF.md](PROOF.md) come from the [pinned reference quotient](https://github.com/20171806011/EM-FloatFormer/tree/b39d472f057f7bbb8a72460891849c147b26bb90/research/causal-reference-quotient) so this package replays without a second checkout. The inherited physical model, loss identity, passive price, canonical constructor, packing and approximation lemmas are reused, not counted as new discoveries.

| New Lean files | Checked content |
|---|---|
| [Transfer](Transfer.lean) | Score perturbation, two hinge losses including ties, `regret_transfer`, `transfer` of the unchanged causal machine, `surrogate` with actual-law comparison. |
| [Rotation](Rotation.lean), [Dips](Dips.lean) | Finite-scale spacing, lower bound for arbitrary machines, `law_iff` and `dips_iff` over all calibrated accuracies including endpoints. |
| [Records](Records.lean), [Peaks](Peaks.lean) | Binning argument, finite irrational lower gaps, first-return denominators and the integer determinant, `peak_at`, `peaks_iff`. |
| [Sparseness](Sparseness.lean), [Liouville](Liouville.lean) | Recursive denominators and truncations, real supremum and uniform tail bounds, arbitrarily good positive approximation, irrationality and `alpha_oscillates`. |
| [Recurrent](Recurrent.lean), [FarScales](FarScales.lean) | Strict recurrent cuts, legal surrogate within the calibrated interval, eventual spacing, `wide_price`, both recurrent-cut implications. |
| [Asymptotic](Asymptotic.lean) | Lower bounded, nonempty cut sets, the real-infimum comparison `liminf_comparison`, joint `classification`. |

`Fits w ε n` means some deterministic causal machine with at most $n$ names before the read and three available after the read meets the specified excess on every word. `Price` quantifies over every such feasible width. `Law` is the positive uniform **lower** price statement; the upper comes from inherited `approx_count`. `Dips` and `Peaks` use arbitrarily small positive tolerances. `Bad` uses all integer numerators and positive natural denominators. The lower lemmas `scale_price` and `wide_price` accept arbitrary post-read types.

`storageLimit` and `rotationLimit` are real infima of strict recurring cuts over feasible widths and integer numerators, not calls to a library sequence-limit API. The equivalence to the familiar lower limits, conversion to order notation for the minimum width, and the finite ratio calculation are written in [ARITHMETIC.md](ARITHMETIC.md) and [EXAMPLE.md](EXAMPLE.md). The written proof of the precise reduced denominators in that finite calculation uses parity. The formal irrationality and oscillation proofs do not need that parity claim. The computation below is not a Lean evaluation.

## Exact independent oracle

[oracle.py](oracle.py) uses Python integers and exact rational arithmetic. It reads no generated files and never samples the physical noise. Its checks are independent of Lean:

* **Transfer, including ties.** Propagate the joint masses of hidden mode and truth while summing the unlabelled port. On the 85 words through length three, compare 16 tables across every ordered pair of six distinct calibrated weights, for 40,800 comparisons. The checks include 16 tied receipt-question cells. Each expectation uses its own full-history optimum.
* **Real executable surrogate.** For $v=a/d$ store four floors of $3dL_{r,b}$ from [PROOF.md](PROOF.md). To update floor $(r,b)$, take the old $(r,1-b)$ floor, add $3a_r A+3(d-a_r)B_b$, and integer-divide by two, where $a_0=a$, $a_1=d-a$, $B_0=B$, $B_1=1-B$. This is exact since the offset is integral. Verify each successor against a dyadic representative while closing all reachable states by breadth-first search. A selected unreflected floor divided by $d$ gives the bucket. Refine the partition by (present class, classes of the four successors) until stable. At $33/64$ this gives 76,356 floor states and 34,025 canonical classes. A concrete crossing is then located and the quotient executed using only its input letters. Endpoint risks under the original irrational enclosure are checked by the raw latent summation.
* **Arithmetic.** Bound the actual irrational by a common integer denominator, certify all record comparisons through 300,000, and verify the integer sufficient conditions and exact fractions in the three-scale certificate. The universal implication from each certified gap to a width is proved, not inferred by simulation.

## Limits of the claim

This solves a rate classification and compares two lower envelopes for the stated two-mode, one-reference threshold filter. It does not give a matching pointwise-in-$\varepsilon$ expression for every irrational, and does not assert that every non-bad irrational is Liouville. This is not a randomized-writer result, an estimator for an unknown precision, a numerical-robustness assertion about real hardware, or a new general result on Diophantine approximation. The analytic updates coexist with a **discontinuous optimal binary decision**. A different receipt menu, duty cycle, history-dependent measurement noise, prior or loss can change the argument.
