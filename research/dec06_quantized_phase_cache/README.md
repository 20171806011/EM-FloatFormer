# Coarse directions beat deleting whole phase directions in this cache replay

The [previous factory replay](../dec06_pairwise_cache_certificate/README.md)
found that keeping full vectors on half the tones and storing only the
lengths on the rest certified no rankings. Instead, **keep a coarse
direction on every tone**. On the fixed broad different-wall cohort,
an 8 KiB anchor preserved the full-score ordering in all 88 comparisons
and the residual-tag certificate established 86 of those signs with no
old-anchor reread. The full normalized complex128 anchor in this program
is 64 KiB; the corresponding complex64 array would be 32 KiB. This is
an anchor-only compression result in the same replay, not a claimed
8× system-memory or energy reduction.

## What is stored before the late question?

For each array-tone, let x be the 16-component spatial vector in its
published whole-array normalization. Rotate it so the largest-magnitude
antenna (first on a tie) is real and nonnegative. The score
|x* a| is invariant to this common phase for any candidate a. The
decoder can simply use the rotated vector and does not need to know
the pivot index or original phase. This use of complex directions modulo
phase is related to [Grassmannian beamforming](https://www.math.ucdavis.edu/~strohmer/papers/2003/grassbeam.html);
the codec here is a simple fixed block-scaled grid, not a trained
codebook or a beamformer.

Let s be a scale at least as large as all 32 rotated real/imaginary
coordinates in absolute value. The encoder stores s as an outward-rounded
little-endian float32 and quantizes each coordinate to levels
qs/L, q in −L,…,L, with L=2^(b−1)−1 and b bits per component. The
wire data contain packed coordinates and one scale per array-tone,
and optionally an outward reconstruction-error tag per array-tone.
The tag records an upper bound on the vector error, computed while
the original anchor is still available and **without either candidate**.
Both formats are actually packed into bytes and decoded in the test.
No per-anchor header or variable codebook is needed; b is a fixed
configuration parameter.

## Proof of the error certificate

If each coordinate is rounded to its nearest level in exact arithmetic,
its absolute error is at most s/(2L). The Euclidean error per vector is
at most √32·s/(2L) without a tag. The tagged arm instead uses any supplied
upper bound η on the norm of the reconstruction error after rotation.
Let v denote that rotated original vector and u the actual decoder
output. For candidate a, reverse triangle inequality and Cauchy–Schwarz
give | |v* a|−|u* a| |≤η||a||. Therefore the difference between the full
and reconstructed two-candidate margins is at most
Σ_array,tone η(||a||+||b||)/4, with the original array averaging.
A reconstructed margin whose absolute value exceeds this radius
has the same sign as the full score. No assumption on the candidate
distribution is required for the algebraic statement.

## Frozen factory replay

Use the [public ARENA2036 adxx recordings](https://doi.org/10.18419/darus-4062)
and the fixed triplets of the parent factory report. The two candidates
remain full resolution, each 64 KiB in the working representation, and
must be accounted for separately. The geometric bands and wall cohorts
are unchanged. The following rows are broad different-wall comparisons
(88 triplets, 57 distinct anchor ranges, 11 unordered file pairs).
Each anchor has 4×64 vectors; scales total 1 KiB and tags add 1 KiB.

| Bits per real component | Grid / tagged anchor KiB | Match full score | Sign certified, grid | Sign certified, tagged |
|---|---:|---:|---:|---:|
| 2 | 3 / 4 | 88/88 | 0/88 | 0/88 |
| 3 | 4 / 5 | 88/88 | 0/88 | 2/88 |
| 4 | 5 / 6 | 88/88 | 14/88 | 55/88 |
| 6 | 7 / 8 | 88/88 | 80/88 | 86/88 |
| 8 | 9 / 10 | 88/88 | 87/88 | 88/88 |

A successful empirical guess at two bits is not a guarantee: the
certificate abstains on all those queries. In the smaller strict
different-wall cohort, six tagged bits certified 15/15. Errors in the
physical reference ranking were not erased by compression: for example,
the broad no-wall cohort at six bits agreed with the full ranking in
44/44 cases, but only 42/44 of those put the nearer position first.
No certified sign disagreed with the original score in the replay.
The JSON reports all groups, not an average that pools the overlapping
strict and broad draws. The old mask result and this result are different
formats on the same inputs, not independent validation.

## Reproduce and limits

With the parent factory inputs, run
`LEAN=/path/to/lean ./verify.sh /path/to/factory-inputs`.
Python 3.12.16/NumPy 2.3.5 ran the actual pack/unpack and every
margin comparison. Lean 4.19.0 checked five statements on signed-grid
arithmetic, subtraction of score intervals, sign preservation and byte
accounting. The complex inner-product inequality and exact-arithmetic
quantizer specification are written, not a full Lean model or a formal
analysis of IEEE operations. The residual tag uses an outward float32
conversion and a numerical guard on the *computed* residual. The replay
checks every computed margin against its interval, but does not use
rigorous complex interval arithmetic for floating error. Do not treat
it as a verified production decoder. No new acquisitions, new scene
conditions, inference latency, or measured energy are claimed.
