# Exactly which receipt probabilities must survive a memory cut?

A finite decision interface can need **more than the correct conditional forecasts, but less than the complete observation law**. The distinction is which future decisions can still change value.

A controller remembers a name for an old history. After that it can stop and forecast a bit, or pay for an experiment and choose again after a labelled receipt. When it stops it must also supply a witness accepted by an independent verifier. The benchmark knows the old history. We ask for a common strategy with zero excess expected Brier loss plus purchase costs, under **every** allowed test.

Two testing permissions are essential: an evaluator can start at any specified public subgame, and can quote nonnegative prices separately for every public node and action. These are intervention and evaluation permissions, not ordinary capabilities assumed for a sensor. The prices are public, do not depend on the hidden history and arrive **after** the write.

## Main result

At each node record:

1. Its conditional forecast $p$.
2. For every purchase, its nonnegative break-even price $B_a$ if all subsequent purchases are free.
3. Of that purchase's labelled probabilities, only $q_{ao}$ with $B_a>0$ and **strictly positive** further saving available after receipt $o$.

Repeat at every public node, including subgames an optimal root controller might never enter. Call this the economic signature.

**An old name works iff its histories have one economic signature and at every node there is a witness legal for the whole group.** With no witness restriction the signature is the coarsest lossless partition for these tests. With verification, the exact width is a cover by signature-and-witness tables, not generally a partition into pairwise-compatible classes. The continuum of prices can be replaced by a finite, model-dependent set of threshold and single-child price tests.

This signature can be passed back into a fixed earlier decision tree. It does **not** support arbitrary extensions at the far end. Add a priced perfect reference at every leaf, preserving the old stop options. If all old forecasts are strictly between 0 and 1, all old labelled probabilities become necessary. With a fixed truth the reference can reveal that very bit.

## Two sharp examples

- A packet has two three-valued fields $U,V$. Two plants agree on $(U,Y)$, $(V,Y)$, every labelled forecast $\Pr(Y=1\mid U,V)$ and the value of the first read. Each of the nine forecasts is distinct. With the later reference, one shared name can incur unavoidable worst **regret** $1/90$ deterministically or $1/180$ with private randomization. Three values per field are minimal for this failure with distinct forecasts.
- Combine $g$ such economic types with independently verified, revocable original records. Two populations have the **same marginal law of the entire economic experiment** and the **same marginal law of the entire witness menu**. Before appending the reference they each need $g$ names. Afterwards their exact requirements are $g$ and $g^2$. The missing information is the pairing between the experiment and the witness obligations.

[Model, criterion and finite proof](SIGNATURE.md) · [Extension and 3×3 packet](REFERENCE.md) · [Joint witness width](WITNESSES.md) · [Related work, scope and formal coverage](COVERAGE.md)

## Replay

Python 3.10+ with the standard library suffices for the independent exact arithmetic.

```sh
bash verify.sh --cpu
```

For Lean 4.36.0 and a prepared mathlib installation set `M2_TOOLS` to the parent directory of `lean-4.36.0-linux` and `mathlib4`, or provide `PATH` and absolute `LEAN_PATH` entries. No dependencies are installed.

```sh
bash verify.sh          # hashes, exact CPU, trust=0 builds and per-module kernel checks
bash verify.sh --fresh  # also recheck all imports through the aggregate module
```

Records: [EXACT.json](EXACT.json), [LEAN.txt](LEAN.txt), [SHA256SUMS](SHA256SUMS). All examples are synthetic; no measured energy, hardware or empirical identification claim is made.
