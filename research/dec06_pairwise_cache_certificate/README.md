# What can a norm-only cache certify about a late factory query?

The [factory replay](../dec06_factory_phase_proximity/README.md) kept
full normalized complex anchor vectors at all 64 sampled tones. Here the
encoder has to discard some of those vectors **before** learning which
two candidate records will be compared. It retains each omitted
vector's length, but none of its complex direction. Both later candidates
are available at full resolution.

**Result:** the exact shared-anchor certificate helps, but it does not
make aggressive compression reliable on this replay. With 32/64
directions kept, no original decision was certified in any cohort.
At 48/64, the new certificate raised coverage on the broad changed-wall
cohort from 11/88 to **20/88**. At 56/64 it certified **69/88**, versus
60/88 for the separate-score baseline. None of these guarantees implies
that the reference score is always right on physical truth.

## Exact margin interval

For one array and one omitted tone, let x be the hidden anchor vector
with retained norm r. Let a,b be the two known candidate vectors, all
using the original whole-array normalization. The same x enters both
scores. Put D(u,v) = dist(u, {zv : z complex and |z|≤1}). In complex
dimension at least two the range of the local margin is exactly

`[−r D(b,a), r D(a,b)]` for `|x* a| − |x* b|`.

Here x* is the conjugate transpose. For v≠0, the minimizing disk point
is zv, where z clips (v* u)/||v||² to the unit disk. If v=0, D=||u||.
If r=0 the whole interval is zero. In complex dimension one, the
margin is already fixed at r(||a||−||b||); the disk formula is not
needed there.

To prove the upper bound, for every |z|≤1 the triangle inequality gives
|x* u|−|x* v| ≤ |x*(u−zv)| ≤ r||u−zv||. Let p be the closest point
in that disk and w=u−p. The nearest-point inequality makes p maximize
Re(w* y) over the disk (differentiate distance squared along segments).
That maximum is |w* v|. If w≠0, choose x=r w/||w||. Then
Re(w* u)=||w||²+|w* v| and the upper bound is attained. If w=0,
a direction orthogonal to v attains zero. Swap the candidates for the
lower endpoint. The sphere at fixed norm is connected over the
complex numbers, so the whole interval between endpoints is feasible.
The projection argument is the standard supporting-hyperplane
construction; see [Boyd and Vandenberghe, Convex Optimization §2.5](https://www.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=62).

In this relaxation, different omitted tones have independent unknown
directions once their norms are fixed. The exact total interval is
therefore the sum of local intervals and the visible margin, with
the original array weights. For comparison, the separate-score
interval permits a different hidden direction for each candidate
and assigns [−r||b||, r||a||] to a missing tone. For two equal-norm
candidates differing only by common phase, the new uncertainty is
exactly zero, even if r is large. The old interval need not be small.

A nonzero interval sign certifies the ranking of the **original per-tone
score**, not the physical distance label. Retrieving a single original
tone across all arrays removes an exactly known interval width: the
sum across those arrays of r[D(a,b)+D(b,a)] with their weights. Choosing
the widest tone minimizes the width left after one read. That objective
does not maximize the chance of resolving the verdict.

## Replay and resource accounting

Use the [same seven public factory files](https://doi.org/10.18419/darus-4062)
and the exact triplet choices from the prior report. No new RF data was
used, and the broad and strict rows overlap. Protocol.md fixes the
shared mask sequence, degrees of retention, and one-tone read policies
before scoring. There were no sign disagreements between the certified
and full decisions. At full retention two of the 44 broad no-wall
reference rankings were physically wrong, a direct example of the
distinction between score and truth.

| Broad different-wall group | Kept anchor bytes | Separate scores | Shared anchor |
|---|---:|---:|---:|
| 32 tones | 33,792 | 0/88 | 0/88 |
| 48 tones | 49,664 | 11/88 | 20/88 |
| 56 tones | 57,600 | 60/88 | 69/88 |
| 64 tones | 65,536 | 88/88 | 88/88 |

This broad group has 57 distinct anchors from 11 file pairs. In the
stricter different-wall group (14 anchors, seven file pairs), 48 tones
certified 6/15 instead of 3/15; 56 tones certified 15/15 instead of
14/15. With one extra same-record read at 48 tones, the broad
different-wall group certified 35/88 using width, 33/88 using energy
or the fixed first omitted tone, and 27/88 for the single seeded
random policy. In the strict group width, energy and the fixed policy
all certified 8/15. At 32 tones no one-read policy certified any case.
These are descriptive counts at the fixed masks, not proof of a
routing advantage across acquisitions.

Bytes above are for this implementation's complex128 vector values and
float64 omitted norms, not a minimum-information limit. Every fixed mask
is shared, so no per-anchor indices are included. Both candidates are
fully available: **two additional 65,536-byte representations per query**
if not already resident. One same-record read adds 1,024 bytes of
anchor values plus addressing. The replay already has the original
record; it is neither remeasurement of a changed state nor an energy
measurement. Norm-only worst-case completions also ignore cross-tone
structure and any side information not stated in the model.

## Verify

`LEAN=/path/to/lean ./verify.sh /path/to/factory-inputs` rechecks the
previous commit's input hashes, Lean 4.19.0 and the replay. The six Lean
declarations cover the scalar consequence of triangle/contraction
premises, additive enclosure, sign guarantees, read-width arithmetic,
and a squared-modulus quarter-turn identity. The complex projection and
its equality case are written mathematics, not verified end to end.
Python checks 4,096 projection witnesses and 65,536 sampled directions.
The numerical replay compares every interval to the full score using
a 10⁻¹⁰ guard; it is not directed-rounding interval arithmetic or a
validation of quantized storage.
