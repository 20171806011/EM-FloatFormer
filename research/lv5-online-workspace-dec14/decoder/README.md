# Same one-cut experiments, different online workspace

A decoder-side research note, with exact arithmetic and partial Lean formalization. It stands on its own and does not revise the frozen parent `4c2d3e7aa939e0813481870568b1563accb966f9`. No graph-replacement, erasure, encoder, training or hardware claim is involved.

**Question.** If all posterior decisions and even every individual past-to-future compression problem are unchanged, must a restricted online decoder need the same workspace?

**No.** Rotate the incoming noisy evidence relative to a read-only old mask. Keep exactly the same physical ticks, symbol counts, mask law, two post-revealed parity queries and old array. Ordinary one-cut experiments agree up to separate prefix/suffix permutations at every cut. Even the minimum workspace for *exact* Bayes decisions agrees. At a nonzero error tolerance, reusing the same live positions for most of the record can be cheaper than continuously replacing them.

| 65,536 old bits, at most 64 simultaneously open | Pinned 63 + 1 moving | All 64 moving |
|---|---:|---:|
| Full-record Bayes error | 10% | 10% |
| Bits for exact Bayes decisions | 66 | 66 |
| Bits sufficient at each isolated cut for 14% | 30 | 30 |
| Proven bounds on online bits for 14% | 21–30 | 41–50 |

The 30-bit controller incurs about 13.8995% error. For the other layout **every** 40-bit controller incurs at least 13/90 (about 14.4444%). The ranges are enclosures, not estimates or exact finite minima. Numeric parameters have positive ordinary and anchor noise; the nonvanishing-advantage scaling is explicit.

See [the proof](PROOF.md) for the full model, conditioning, lower and upper bounds, and two written second-order laws. With a bounded relative horizon, the workspace correction is governed by a quantile of the largest moving-window load plus the pinned load. With diverging renewals, the moving cost is determined by a relative-entropy threshold; the pinned component carries the Gaussian quantile correction. The constructions work for both late queries without changing controller. They charge all data carried between ticks, not circuit size or interpreter memory.

## What changes in the resource principle

* **Removed assumption:** independently efficient static encodings can be stitched into one causal implementation at the same error. They cannot, even when every isolated cut and its full risk-width curve is isomorphic. We did not assume a specific decoder policy to derive the converse.
* **Transferable principle:** one label has just one bounded continuation function. Project it onto joint persistent/transient response directions and charge its squared correlation budget. Count which persistent directions can remain supported across many renewals. A first-crossing certificate controls moderate horizons without treating overlapping windows as independent. These are constraints on *compatibility across cuts*, not on the cardinality of the old summary.
* **Generalization test:** for non-Walsh continuation families, an upper frame bound can replace Parseval in the energy charge. A complete extension would additionally need conditional transfer through the same suffix, enough independent or uniformly controlled renewals, and an online construction matching the induced cost. Correlated/adaptively chosen future observations may break the common continuation law; there is no general claim for those systems. This is a mathematical model result, not a general realization theorem, physical test or priority claim.

## Reproduction

Standard-library Python 3.10+ without optimization; x86-64 Linux Lean 4.36.0 release binaries first on PATH. The verifier checks executable hashes, not every shared library. No dependency download or network use. From this directory:

```sh
set -eu
sha256sum -c SHA256SUMS
out=$(mktemp -d)
for t in census decoder spectral; do
  python3 -B "$t.py" > "$out/$t.json"
  cmp "$t.json" "$out/$t.json"
done
python3 -B verify.py > "$out/lean.log"
cmp lean.log "$out/lean.log"
```

The CPU results were regenerated and compared byte for byte. The Lean log records one clean temporary-directory build, 27 successful commands including version, warnings-as-errors trust-zero builds, all named-theorem axiom reports, and kernel replays. `leanchecker --fresh -v Crossing` replays the full transitive import closure into an empty environment; the script checks the import chain and ordinary replay of **each** module. See the [Lean 4.36 checker source](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/LeanChecker.lean). This uses Lean's kernel, not an independent verifier.

## Evidence and boundaries

* [census.py](census.py) → [census.json](census.json): exact rational mass, partial-shell dual and finite bounds for nine rotations. The lower certificates are the best among a **limited** grid of whole shells and thresholds, plus a scalar partial-shell bisection. The displayed decimal fields truncate; all decisions use integers or fractions. The upper labels in this file come from separate whole-shell codebooks.
* [decoder.py](decoder.py) → [decoder.json](decoder.json): explicit single-label combinatorial-rank controller. Exhaustive 196 small settings through length 5, 123,352 records and 493,408 answers including dump branches. Six length-65,536 constructed traces cover success and failure. Separately, 2,310 cut comparisons across 165 small calendars compare the exact raw signature law including the closed weight; 37,440 latent signed summands check the noisy tilt. These are not exhaustive large-instance experiments.
* [spectral.py](spectral.py) → [spectral.json](spectral.json): deterministic synthetic tables with a different mask prior. 234 block controllers, 72 direct path checks, 4,782 joint Parseval comparisons, 54,432 conditional tail checks and 2,352 nonvacuous mixed gates. Deliberately bypassing the midpoint via six hidden bits gives gain 1 above a legal bound of 3799/4374. This is a resource-accounting negative control.
* [verify.py](verify.py) → [lean.log](lean.log): 164 named statements, no extra axioms beyond a subset of `propext`, `Quot.sound`, `Classical.choice` per audited theorem. Counts include lemmas; they do not count independent contributions.

### Formalization map

| Modules | Kernel-checked part |
|---|---|
| Walsh, Chain | Signed-character orthogonality, pair bound, arbitrary carry states and iterated scalar contraction |
| Mass, Pin | Pascal shell arithmetic, 40-bit mass cap, pinned prefix implementation, parity, anchor and 30-bit injection |
| Fifo | Deterministic binary clock to lists of full conditioned spans, 512-span floor and rational risk comparison |
| Spectrum, Tail, Mixed | Product Parseval, joint label charges, continuation projection, repeated support and finite mixed inequality |
| Order, Noise | Rotation, legal releases, block timing, signature injection and exact-width lower bound given residual coding; independent bit-flip tilt and calibration |
| Peak, Crossing | One-cut bound; weighted stopping inequality given a disjoint-cell mass and signed-gain certificate |

**Written, not end-to-end formalized:** conditioning and averaging the product law, generalizing from rationals and deterministic tables, mapping a whole calendar with possible partial end blocks into spans, prefix/suffix isomorphism, constructing all reachable signatures and implementing the exact and general joint/rotating registers, assembling the stopping certificate, and all asymptotics including the probability limit theorems. The Lean witness statements apply to specified conditioned interfaces; the links to the original noisy decision problem are in the proof. The CPU checks exercise finite instances, not the analytic limits.

## Context, not a novelty claim

Ordered branching programs and order-dependent approximation of inner products are longstanding subjects; see [Krause, Savický and Wegener, CI-58/99](https://eldorado.tu-dortmund.de/server/api/core/bitstreams/4b4e037d-5242-44d2-aaf9-d4d4c8401baa/content). Streaming XOR amplification has related precedents such as [Assadi and Vishvajeet N](https://arxiv.org/abs/2104.04908v2). [Zhou, Tan and Motani](https://arxiv.org/abs/1604.07151) study another streaming source-coding regime. No result from these papers is needed to reproduce the finite arguments here. The comparison of interest is the matched-cut, matched-exact-width setting and the cumulative cost of renewing partial information.

