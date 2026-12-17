# Q10: verified primitives can lose a needed half-step across their interface

If a receiver normalizes a complex sample against a reference, rounds the normalized component to the stored type, and later applies an exactly implemented gain, the components can pass their **individual** contracts while failing the physical composition. The lost data are not necessarily recoverable by choosing a better decoder. In a finite eight-gain example below, the exact minimum is **33 auxiliary labels (6 bits)** for one real component. Ignoring ties predicts 31 labels and 5 bits, which is wrong. The example also exposes a limitation of ordinary fixed-point guard bits.

This is a finite mathematical wire model, not a claim of failure in the existing benchmark or a run on hardware. It adopts the [Stage 10 componentwise nearest-even rounding rule](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/common/contracts.py#L279-L299) as an exact mathematical requirement, before floating-point evaluation artifacts; Stage 10's live NumPy path need not realize exact rational division for every constructed input. The existing Stage 10 scoring [explicitly filters quantization collisions and small margins](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/qwen/blind_inputs/PROTOCOL_SPEC.md#L53-L57) in its own task. We intentionally include thresholds to test a different operator contract.

## 1. Composition and finite source contract

A nonzero reference a is available with a physical component h to the left of the typed boundary. Normalize to z=h/a. Let x=32 Re(z), i.e. real component in int8-LSB units at the Stage 10 scale 32. Use only the central coarse code: x is in the open interval (-1/2,1/2), so the encoder's correct stored value RNE(x) is zero on the entire source. RNE rounds to nearest integer, breaking exact ties toward the even integer. After encoding, a gain m in {1,…,M} is revealed. Physically applying this real complex-multiplication coefficient to z, retaining the same original reference, and quantizing **once at the final output** requires

    Y_m(x) = RNE(m x).

There is no second reanchoring; m multiplies the probe coordinate in the represented units. For M=8 there is no saturation. The typed multiplication on the already decoded zero is itself correct and returns zero, but it solves a different task than Y_m. For example x=1/4 gives the correct coarse zero, then the true gain-six output is RNE(6/4)=2, not zero. Even a redesigned arbitrary readout given only the coarse zero and m cannot repair this for all x, since x=0 needs output zero at the same m.

We consider the finite source

    L = 4 lcm(1,…,M),   x = j/L with integer |j| < L/2.

Such values can be realized using h/a=x/32 for the selected component with an ordinary nonzero anchor. Any auxiliary label is computed from that precise source *before* m is known, not after the coarse rounding has already erased it. The decoder may be arbitrary and must be exact for all source inputs and all gains in the menu.

## 2. Exact field size

The optimal number of auxiliary labels is the number of distinct signatures (Y_1(x),…,Y_M(x)). Any two sources with different signatures must get different labels, since some subsequent query distinguishes them on an otherwise identical coarse field. A signature index with a table lookup achieves this bound. For the source above, the number is exactly

    N(M) = 1 + sum_{d=2}^M φ(2d) + sum_{d=2}^{floor(M/3)} φ(2d),

where φ is Euler's totient. Empty sums are zero. The minimum fixed binary width is ceil(log2 N(M)); it is not a claim about a variable-length expected width.

**Open intervals.** The distinct reorderings can occur at half-LSB thresholds x=(2k+1)/(2m). In lowest terms each interior threshold is u/(2d), with u odd, |u|<d, gcd(u,2d)=1 and 2≤d≤M. Conversely gain d attains each such threshold. The number of such signed u per d is φ(2d), since the reduced positive residues below d are half of those mod 2d, reflected to the negative side. Between thresholds the signature is constant. Each output coordinate is monotone in x, and at least one increases across each threshold. Hence all consecutive open-interval signatures differ and no later one can coincide with an earlier one.

**Exactly at the threshold.** Gain m meets the same reduced u/(2d) exactly at a half-integer iff m=dℓ for odd positive ℓ. The lower integer is (ℓu−1)/2. When ℓ changes from 1 to 3 its parity flips, since u is odd. Thus if M<3d the single threshold-active gain directs the tie into one adjacent signature. If M≥3d, the coordinate outputs of gains d and 3d select opposite sides, so the tie signature is neither adjacent signature. Monotonicity makes that singleton different from every other signature too: it exceeds the entire left side in one coordinate and is below the entire right side in another. There is precisely one extra class per such threshold, giving the second sum. This proof works symmetrically for negative half-steps.

The grid step 1/L captures every exact threshold and every open interval, since 2 lcm(1,…,M) is divisible by every threshold denominator and doubling it captures their midpoints. The conclusion therefore holds on the stated finite grid, not just for real intervals.

### Concrete 8-gain certificate

Here L=3360 and there are 3,359 source points. There are 30 interior thresholds, 31 open signatures, and two additional tie signatures at x=±1/4, so 33 classes. Around the positive one:

| x | Gain 2 | Gain 6 |
|---|---:|---:|
| 839/3360 | 0 | 1 |
| 840/3360 = 1/4 | 0 | 2 |
| 841/3360 | 1 | 2 |

The middle output is not a left or right endpoint convention. With ties kept, 32 labels cannot work even with unlimited downstream computation. On the finite source deleting all exact ties reduces the exact budget to 31 labels. The supplied decision table implements the minimum-width construction (only values 0…32 out of six bits are used).

For two independently varying real and imaginary normalized components both in this central bin, and the **same** positive real gain m, each output is now the pair of rounded components. Its signature has 33²=1,089 possibilities: distinct component signature pairs differ at some common query index in at least one component. The minimum joint auxiliary field is **11 bits** (rank the pair as 33i+j), rather than the cost of two independently allocated six-bit fields. If ties are removed in both coordinates it drops to 31²=961 values or 10 bits. This product conclusion is for real gains, not arbitrary complex gain/phase rotations, general normalization anchors, or clipping.

## 3. Why “just widen the numeric type” is not the same fix

On the M=8 finite grid, suppose the auxiliary representation is constrained to the ordinary fixed-scale refinement

    fine_p(x) = RNE(2^p x),

and the downstream decoder may still be arbitrary. Every p from 0 through 11 has two explicit grid numerators that collide in fine_p yet have different correct signatures. At p=12 the refinement distinguishes each grid point, since its bins have width 1/4096 < 1/3360. So 12 fractional-bit refinements are necessary and sufficient within that restricted interface on this source, versus a task-specific six-bit label. Here the populated p=12 code has 3,359 distinct values and can itself be encoded in 12 bits. The general number of occupied codes need not equal the fractional precision parameter p in other ranges.

For continuous x (or arbitrarily dense rational inputs) any finite binary refinement has only dyadic bin boundaries: the m=3 threshold 1/6 is not dyadic, so inputs arbitrarily close on either side collide and require different final outputs. Moreover at a mixed tie such as 1/4, any ordinary nearest uniform quantizer whose in-range classes are intervals attached to one neighboring side cannot represent a unique singleton signature, even if its grid aligns to the tie. A coded threshold class or an explicit boundary witness can. This is not a rejection of more precision for approximate physical tasks; it is a precise distinction between numerical resolution and exact preservation of a late decision partition.

## 4. Benchmark implication and comparisons

Before validating each primitive's type in isolation, declare whether the target is “evaluate on the decoded intermediate” or “compose the physical operators and round only the final response.” Those are different. A useful Q10 blind test should include same-intermediate / different-final pairs and both directions across the critical threshold, plus an exact tie shared by two late operators. Keep the gain itself hidden until the auxiliary field is emitted. Check the codec and the typed composition against an independent exact oracle before blaming a downstream model on end-to-end errors. This payload is only reusable for its declared menu; extending the set of downstream operations can split its classes.

The [joint cache/degree frontier](https://github.com/20171806011/EM-FloatFormer/blob/802b9ea3e34f0f433cbeb0c99989f2fe8b7cd996/research/joint_cache_degree/README.md) treats polynomial readers with continuous Gaussian noise and MSE, not an exact deterministic rounding type. The [coarse phase-direction](https://github.com/20171806011/EM-FloatFormer/blob/174c9eaf9c44b84699a01ad654fc01d8bacd30d1/research/dec06_quantized_phase_cache/README.md) and [shared perturbation](https://github.com/20171806011/EM-FloatFormer/blob/ba48a358971e8e2ab65b2b6d99f4fc920ee3cee9/research/dec06_shared_quantized_certificate/README.md) certificates safely preserve selected replay ranking signs within bounds; they do not require exact equality for an unknown gain menu including ties. The [typed BRAMS readout](https://github.com/20171806011/EM-FloatFormer/blob/34cfb6f11b08920fceaf97eaf9bddfbc72f393dd/research/dec09_brams_typed_revision/README.md) separates a target-specific addressed-record update from downstream model reading. Here the lost distinction is built into a prior arithmetic interface and defeats even a perfect reader.

## 5. Reproduction and proof scope

    python3 -B verify.py | cmp - exact-check.txt
    python3 -B verify.py --table /tmp/q10-rounding-table.json
    cmp decision-table.json /tmp/q10-rounding-table.json
    lean --trust=0 -DwarningAsError=true Composition.lean | cmp - lean-axioms.txt

Only standard-library Python is required for the integer/Fraction check. It independently uses Python's exact Fraction round-to-even as the desired oracle, and Euclidean floor/remainder arithmetic for the separate candidate primitive. The verifier checks all 3,359 × 8 grid cases against the generated decision table, every uniform precision lower-bound witness, and 9,724 boundary/interior cases over M=1,…,32. The general counting and finite pigeonhole argument are written proofs; the accompanying Lean audits the stated integer arithmetic and concrete signature certificates. No host calls, synthetic RF inference, purchased compute or acquired recordings were used.
