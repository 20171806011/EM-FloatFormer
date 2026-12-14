# A one-bit terminal cut and the streaming width of delayed noisy thresholds

**Scope.** An analytic, finite, synthetic model with exact CPU replication and selected Lean 4 proofs. No measurement, trained system, physical calibration, general POMDP theorem, or claim of priority. The resource is **peak inter-packet state width**, not RAM used to evaluate one transition or the description length of its table. All logarithms for bits are base two.

A sensor reports `m` independent uniform levels on `q = 2^b` symbols. Independent random thresholds come later, then a small summary is sealed. Only then is one coordinate queried. Truth is threshold crossing after an unobserved one-step jitter. The goal is the worst **fixed** coordinate's error, averaged over data, noise and policy randomness. There is no future-query preview. For formal definitions, assumptions, constructions, constants and proofs see [PROOF.md](PROOF.md).

## Results

For every integer `m >= 3`, dyadic `q >= 8m`, let

    R* = 1/(4q) + [3 + (1-2/q)^m]/(8m).

* With **m−1 sealed bits**, this is the minimum achievable risk. To meet it, the minimum peak is **mb−1 bits**, including against randomized encoders. The exact bit statement persists for sufficiently small positive excess tolerance `δ < c_m/q²`. This is not a claim of an exact number of labels.
* For fixed m and **all** `0 <= δ <= 1`, the least peak number of states at risk at most `R* + δ` is **Θ_m((q⁻² + δ)^(−m/2))**. This excludes the interpretation that arbitrarily fine precision is required at fixed positive slack. No encoder or decoder is fixed in the converse.
* At the same risk target, **one more sealed bit** makes peak width bounded in q. With three coordinates, the peak goes from exactly `3b−1` bits to exactly **3 bits** at zero or small slack. For example, `q=32` gives **14 vs 3** bits. The three-bit rule attains a strictly *better* risk than required, not Bayes risk for the unrestricted data.
* An interleaved packet order instead of a delayed block reduces the tight-tolerance width from Θ_m(q^m) to **Θ_m(q)** with the same sealed alphabet and same optimal risk. The controller has a public, fixed slot index and cannot store data in its timing. No seed is needed across any boundary by the constructions.
* All comparisons extend exactly to an additional independent, strictly positive constant bit-flip noise floor after the threshold, with the risk and slack transformed as specified in the proof.

The key is that an even-parity terminal code can absorb one uncertain coordinate at **no additional cost above its own lossy optimum**. On the one hand, two uncertain coordinates occur at second order for coarse bins. On the other, two-coordinate conflicts in every suitable section of a putative response book force a packing bound. A codebook that avoids these conflicts in some directions pays for retained edges in other directions. A single device implements the optimum; there is no oracle that chooses an encoder after the query.

## Reproduction

No network, nonstandard Python packages, GPU, model weights, or files elsewhere in this project are used. From this directory, with Python 3.10+ (no `-O`) and the **actual binary directory**, not an elan wrapper, of the stock Lean 4.36.0 Linux x86-64 release first on PATH:

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
python3 -B exact.py > "$out/exact.json" && cmp exact.json "$out/exact.json"
python3 -B verify.py > "$out/lean.log" && cmp lean.log "$out/lean.log"
```

`verify.py` copies only the source modules into a new temporary directory. The two executable digests and source digests, version string, trust settings, named statements' axiom dependencies and normal checker exit statuses on every module and normal/fresh statuses on the combined body are in [lean.log](lean.log). The verifier checks named declaration counts, rejects specified non-kernel shortcuts, escalates warnings to errors, and allows only the standard `propext`, `Quot.sound`, `Classical.choice` in these dependencies. For the combined check it concatenates all seven source bodies in dependency order after removing only their first import lines, adds a single Std import, and runs the fresh kernel over that unit (not seven separate fresh standard-library traversals). This is an audited subset, **not** a formalization of the full probabilistic theorem or of Python.

| Module | Kernel-checked statement families |
|:---|:---|
| CoreCube | Three-coordinate cost decomposition; missed retained words, hard/soft conflicts, omitted edges; half-book classification by kernel reduction. |
| Witness | Explicit injective threshold witness families for single-gap, two-coordinate, edge and diagonal conflicts in canonical axis order. |
| Width | Cyclic transport for parity, counting charges, injection of good points using a parity salt, generic cut for arbitrary deterministic prefix/suffix maps and covering lists. |
| Spectrum | Three-coordinate integer loss bound `exact_cut`, width-to-bit conversion, capacity, mixing algebra, small-slack constants. |
| Policy | Three-coordinate paired merge has pointwise zero regret; coarse policy has zero regret off the multiple-active event. |
| Packing | Diameter-product inequality, three-coordinate volume arithmetic, diagonal encoding and conditional scaled-cut arithmetic. |
| Sections | Arbitrary finite half-set involution lemmas; all-m Bernoulli, interior mass, mixture admissibility and charging arithmetic. |

**Written steps:** the random experiment, expectation and symmetry calculations, randomized-to-deterministic conditioning, construction of complete timed tables, all-m assembly of cost and geometry, covering counts and inversion, order comparison, and affine noise extension. In particular `scaled_cut` takes a packing/charging premise; the full scaled packing argument is not claimed as a kernel theorem. In `exact_cut`, the threshold and interior lists have explicit coverage hypotheses; the result applies to the full product lists of the proof.

[exact.json](exact.json) is a deterministic integer/rational cross-check, not a Monte Carlo estimate. For `m=3, q=32` it verifies all 162 nonempty books with at most four words for the unrestricted **mean** floor, finding just the two parity books optimal. It checks the concrete minimax controller from raw level-threshold pairs by grouping equal visible rows and equal hidden costs, and checks that retained input distinctions suffice without access to the hidden fields. The 976,191,488 raw level/threshold histories in that example are accounted for by multiplicities, not individually executed. Two unbalanced tie rules attain the optimal mean but fail the worst-coordinate target. Other checks cover all 70 and 12,870 half-books in three and four dimensions, 141,120 pair/book cases at q=6 (a combinatorial stress test outside the theorem range), four coarse policies, and 508 further integer parameter pairs. None of these checks is a brute-force search over arbitrary streaming programs.

## What transfers, and what does not

**Assumption removed.** The converse fixes neither the encoder, the response book, a scalar quantizer nor a target action rule. The suffix may compute any function of the cut state and remaining packets. One actual finite streaming controller meets the optimal bit bound for the specified world, query set and tolerance. We still prescribe packet order, law, terminal alphabet bound and the loss; the choice to acquire a packet is not optimized.

**Transferable principle.** For any finite independent prefix/suffix law and any response book, subtract a valid per-row loss floor. For any two prefixes merged at a cut, the sum of their expected regrets dominates the suffix-average minimum combined regret over a *common* answer. Thus low-regret prefixes inside a state must have small pairwise incompatibility. A packing bound on such sets, uniform over all near-optimal response books, lower-bounds the live state count even for nonlinear randomized machines. This is a necessary principle, not a general achievability result.

**Obstruction to generalization.** Pairwise compatibility need not give a single response for an entire cell: feasible sets {a,b}, {b,c}, {a,c} intersect in pairs but have no common element. And separately valid partitions at different cuts may have no common online update. A genuine extension would need a quantitative joint-intersection bound together with partitions whose successor cells depend only on the current cell and next packet, or a lower bound proving why that fails. The parity repair and two-coordinate packing exploit this model's specific loss geometry.

## Context

The two cuts here are different from an asymptotic block rate with decoder side information as in [Wyner and Ziv (1976)](https://web.mit.edu/6.962/www/www_fall_2001/kusuma/wynerziv.pdf). Unlike independent scalar quantizers for computing a function in [Misra, Goyal and Varshney](https://arxiv.org/abs/0811.3617), the converse allows arbitrary joint nonlinear prefix partitions, and there is another seal before the coordinate query. [Binary hypothesis testing with deterministic finite-memory decision rules](https://arxiv.org/abs/2005.07445) studies a different finite-memory setting; here slots are labeled and transitions need not be time invariant. These are comparisons of models, not claims of novelty.
