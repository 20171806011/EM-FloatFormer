# Certifying more with the same quantized anchor

Keep the exact [published anchor codec](../dec06_quantized_phase_cache/README.md),
the same two full candidates, and no anchor rereads. The old certificate
allowed the two candidate scores to incur their worst errors
independently. They actually use the same unknown anchor error. Accounting
for that in the decoder increases coverage at the same bytes, with more
computation.

On the **same** factory triplets:

| Tagged anchor | Strict different wall, old → shared | Broad different wall, old → shared |
|---|---:|---:|
| 5 KiB (3 bits/component) | 2→4 / 15 | 2→6 / 88 |
| 6 KiB (4 bits/component) | 11→15 / 15 | 55→70 / 88 |
| 8 KiB (6 bits/component) | 15→15 / 15 | 86→87 / 88 |

The strict group reached the 8 KiB arm's full certification coverage at
6 KiB on this replay; this does **not** hold for the broad group. Full
decisions and their physical labels are unchanged. The factory data are
[public ARENA2036 adxx CSI](https://doi.org/10.18419/darus-4062); these
are not new acquisitions. JSON reports all six cohorts.

## Bound and why it is not a local Taylor approximation

At a single array-tone, let u be the decoded anchor and let v be an
equivalent original anchor after a common phase rotation, with
||v−u||≤η. Such a rotation is invisible to the magnitude score. Write
α=u* a, β=u* b, A=|α|, B=|β|, with star denoting conjugate transpose.
For A,B>0 define

`C = ||(conj(α)/A)a − (conj(β)/B)b||,`
`R_a = η²||a||²/(2A),  R_b = η²||b||²/(2B).`

With M(x)=|x* a|−|x* b|, the margin perturbation lies in
`[−ηC−R_b, ηC+R_a]`. Intersect with the old
`[−η(||a||+||b||), +η(||a||+||b||)]` on every tone, then sum over the
tones and average over arrays. If a center projection is zero (or below
a conservative division threshold in the implementation), use the old
interval there. A strictly positive or negative entire interval has the
same sign as the full margin.

For one score set δ=(v−u)*a. Pointwise projection onto α/A gives
`0 ≤ |α+δ|−A−Re(conj(α)δ)/A`.
The nonnegative square `(|α+δ|−A)²` and expansion of |α+δ|² give the
upper bound `|δ|²/(2A)` for that same remainder. Thus the two remainders
are independently nonnegative, while their first-order terms are one
inner product of the shared anchor error with the difference vector
of norm C. The triangle/Cauchy–Schwarz bounds give the asserted
asymmetric interval. There is no small-δ condition.

For example, with real vectors u=(1,0.1), a=(1,0), b=(1,0.01), η=0.01,
the decoded margin is −0.001 and the independent interval includes
zero. The shared upper error is 0.00015, so its upper endpoint is
−0.00085 and the ordering is certified. No fresh information was added.

## Numerical checks and cost

In addition to the ordinary replay, the audit treated the supplied
working floats as exact dyadic rationals. It verified all **85,248**
serialized error tags by the exact identity
`min_|p|=1 ||p x−u||² = ||x||²+||u||²−2|u* x|`.
To check the right side against η², move terms and square only when the
remaining term is positive. All resulting comparisons use Python integers.
The signs of all 208 full reference margins were separately enclosed
using integer square-root bounds; they agreed with the replay. This
audits the stored radii and original score signs, **not** every operation
of the new floating-point certificate, and does not certify exact
arithmetic from the analogue receiver. The new interval computations use
double precision and a numerical guard. The analytic inequality is a
real-arithmetic statement.

On one cloud AMD EPYC process with one BLAS thread, 31 interleaved
measurements of the decoded four-bit broad group (88 queries held in
memory) put the median score-plus-certificate calculation at **6.00 ms
old vs 9.71 ms shared** per batch. Median absolute runtime is not portable;
quartiles are in timing.json. This excludes encoding, decoding the packed
wire, I/O, the exact audit, and all sensor work; no energy inference.

`LEAN=/path/to/lean ./verify.sh /path/to/factory-inputs` reproduces the
deterministic report, including exact tag/full-sign audit. Run
`python3 pair_joint.py /path/to/factory-inputs timing.json` to collect a
separate local timing summary. Lean 4.19.0 checked five declarations on
the scalar squared gap, expansion consequence, sign example, asymmetric
sum and interval intersection; complex geometry is a written proof.
Python also checks 65,536 synthetic feasible perturbations. No further
data split, new radio read, or hardware validation was performed.
