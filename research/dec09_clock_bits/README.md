# A sharp tradeoff between cached phase and a new clock reference

The [exact relock model](https://github.com/20171806011/EM-FloatFormer/blob/b792703b08cc6857c4da7ab702fdd3c220f45882/research/dec09_reference_evidence_council/PHASE_PATCH.md) shows that storing old samples cannot reveal an independent future clock offset. What changes when the answer need only have bounded error? This note gives the exact bit tradeoff, for a single cross-clock query.

**Contract.** Old anchor phase x and future bridge offset y range freely and independently in the cyclic group Z/M. A fixed encoder with C possible old messages sees only x; an independent bridge encoder with D possible messages sees only y. The decoder gets both messages and must return x+y modulo M to within r integer ticks in circular distance for every input. Subtraction is equivalent by relabeling y. These are deterministic fixed-length, separate messages with no interaction, no direct measurement of the target and no noise. “Independent” here means all combinations are admissible and neither encoder has the other's input, not a statistical estimation assumption.

**Theorem.** For 2r+1<M, the goal is possible if and only if
`ceil(M/C) + ceil(M/D) ≤ 2r+2`.
For a bit budget b use C=2^b (unused messages allowed). If 2r+1≥M, the tolerance covers the circle and no messages are needed. This holds for composite as well as prime M; no assumption is made that an optimal encoder uses contiguous bins.

## Proof

For a fixed pair of messages, let A and B be the two nonempty cells. The target values A+B must fit in one tolerance arc I of length L=2r+1. Its complement J is a cyclic interval of length M−L≥1. Therefore B avoids J−A, the set of residues that would place the answer outside I.

Translating J does not change |J−A|, so grow an interval of length s from {0}. At s=1 the set has |A| points. The next union is U∪(U+1). If U is nonempty and proper, U+1 cannot be contained in U: both sets have the same cardinality, and an invariant nonempty set under the one-tick cyclic shift contains every point. Thus every step adds at least one point until saturated, giving |J−A|≥min(M,|A|+M−L−1). Since B is nonempty and disjoint, saturation is impossible, and |A|+|B|−1≤L. Apply this to a largest old cell and largest bridge cell. They can always occur together, and each is at least the ceiling of domain size divided by its number of messages. This gives necessity.

For sufficiency, partition each circle into contiguous intervals with maximum lengths ceil(M/C) and ceil(M/D). Within a pair, all sums lie in a consecutive arc of length at most the sum of the two lengths minus one, including any wrap; choose the midpoint of an enclosing length-L arc. This is an explicit optimal construction.

## Example and implications

For 256 ticks and tolerance ±4 ticks (±5.625°), the minimum total is **12 bits**. Every minimum allocation is (old, bridge) ∈ {(5,7),(6,6),(7,5)}. At zero error, both channels separately need 8 bits. At ±4, a total of 12 alone is not enough: the allocation (8,4) fails, as the larger bridge cell still spans 16 admissible offsets. If r is below half a circle, even storing x exactly cannot substitute for having **no** bridge message. A useful design distinction is the resolution of the new reference versus retaining an old reference; both errors have to fit in the same answer tolerance.

This bit budget prices only the two scalars needed for **one** target. It does not include storing all other old relative phases, satisfying old queries at fixed exactness, measuring the noisy offset itself, or learning a readout. A joint or direct cross-clock sensor, correlated input pairs, probabilistic error, or a noisy bridge is another model. No experiment is needed for the bounded theorem; experiments are still needed to measure how accurately a real bridge reveals its offset.

## Reproduce

```bash
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true ClockBits.lean | cmp - lean-axioms.txt
```

Checked 86,367 nonempty subset pairs (31,324 with a proper enclosing sum arc) for M=2…8, the contiguous-bin construction across small alphabets and tolerances, and the 256-tick split. Lean 4.19 checks ten statements, including successor closure/boundary in the cyclic group, abstract growth, a second short-arc lifting argument, construction inequality and the concrete bit example. The finite-set cardinality and encoder-to-cell assembly are written proofs, not an end-to-end Lean theorem. No lab data or GPU inference was used.
