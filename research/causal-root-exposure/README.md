# Which forecasts and proofs can an optimal controller actually need?

An old history is compressed to a name. Later the agent sees a price list, then chooses whether to stop or buy a labelled experiment, possibly several times. At a stop it must forecast a bit and supply a valid witness. Can one policy for that name be optimal for every history it represents?

[Earlier work](https://github.com/20171806011/EM-FloatFormer/blob/16b834a3872460aaa79d312795cd6aac3b287744/research/causal-economic-signature/README.md) allowed the evaluator to start the agent at **any** public node. Here it can start only at the **root**. It still quotes nonnegative prices independently for every node and purchase after the write. Prices are public, not history-dependent. The objective is expected Brier loss plus fees, not a hard path budget.

## Result

**A reachable node need not require its own stop forecast or witness.** The optimal controller may always be able to avoid stopping there, even when a free experiment forces it to visit the node.

The root-only test carries two quantities down the finite tree: the probability of the particular public path under each hidden history, and a common cutoff on how much additional cost the earlier decisions can tolerate. At a node:

- An experiment with strictly positive room below the cutoff exposes all its positive-probability receipts. An experiment with zero room can be skipped, even at equality.
- A forecast and one jointly valid witness are required only when **stopping** fits strictly below the incoming cutoff. A positive price slope identifies the path probability; a flat response does not.
- Equality of the resulting pruned economic signatures, plus the witness intersections at these stops, is **necessary and sufficient** for a common optimizer under every price list.

**For a fixed, calibrated bit there is a stronger conclusion.** The economic partition is exactly the earlier all-node partition. Only the witness obligations can shrink. A child of a live purchase must supply a stop witness just when the parent's free saving from that purchase strictly exceeds the child's probability-weighted free saving. Equality can save a memory bit; an arbitrarily small informative perturbation can cost that bit again.

[The model and two iff proofs](SIGNATURE.md) · [Sharp examples](EXAMPLES.md) · [Verification and scope](COVERAGE.md)

## Replay

- Python 3.10+, standard library. An independent exact oracle compares complete plans over the continuous tariff box in **473** small cases, using **46,238** arrangement vertices in total. This is not a price grid.
- Lean 4.36.0 plus prepared mathlib: **75 new** named theorems and **61 reused** from the earlier work. Both iff statements include actual contingent policies, hard verification and all nonnegative real tariffs.

```sh
bash verify.sh --cpu
bash verify.sh
bash verify.sh --fresh
```

Set `M2_TOOLS` to the directory containing `lean-4.36.0-linux` and `mathlib4`, or supply `PATH` and absolute `LEAN_PATH` entries. No dependency installation or network activity. Records: [EXACT.json](EXACT.json), [LEAN.txt](LEAN.txt), [SHA256SUMS](SHA256SUMS).

These are synthetic models with exact calibration and independent pricing permissions, not claims about physical meters, actual spend or arbitrary agent interfaces.
