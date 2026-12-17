# Recognizing a physical revisit without a common phase reference

Can a short summary of measured channel coefficients distinguish a close
physical revisit from a farther observation across traverses? On the 119
eligible triplets here, matching complex structure **within each receiver
array** scored 101/119. Keeping only magnitudes scored 83/119, and
making only one global phase invariant scored 90/119. Preserving relative
phase was useful; requiring the two arrays to agree on a common absolute
phase was not useful in this test.

## Measured result

Each triplet asks which of two observations from another run was closer
to an anchor. The closer and farther references are both in that same
other run. Neither the anchor nor the two references reveals coordinates
or timestamps to the score.

| Score | Original recordings | Shared synthetic rotation | Independent synthetic rotation per array |
|---|---:|---:|---:|
| Signed coherent similarity | 59/119 | 59/119 | 66/119 |
| Invariant to one common rotation | 90/119 | 90/119 | 89/119 |
| Invariant to each array rotation separately | **101/119** | **101/119** | **101/119** |
| Amplitude only | 83/119 | 83/119 | 83/119 |

A tie within 10⁻⁶ counts as half a correct ordering.
The arraywise score matched or exceeded amplitude in all seven
source-run aggregates, improving six; those aggregates have 5 to 30
triplets each. One common rotation leaves the global-phase score
unchanged. An independent rotation perturbs it but not the arraywise
score or amplitude. The replay checks the invariant **scores**, not
just equal aggregate accuracies, to within 10⁻⁶. Score invariance in
these synthetic controls does not diagnose the mechanism behind the
accuracy differences on the original recordings.

## Protocol and input

The protocol was fixed before scoring. Use the
[DICHASUS indoor LoS run archive, DaRUS v1.0](https://doi.org/10.18419/darus-2218),
with [the acquisition and LiDAR-position description](https://dichasus.github.io/datasets/data/dichasus-0d5x/).
Use three 16 MiB byte ranges for each of seven traverses. Parse the first
60 complete CRC-valid records in each range, take 64 evenly spaced
frequency indices and the published two arrays of 16 receivers each.
Normalize each array's complex vector to unit norm. Let c₁,c₂ be its
two complex inner products between anchor and candidate. Scores are
the real part of their mean; magnitude of their mean; mean of their two
magnitudes; or the mean of the amplitude-vector inner products. This
last baseline keeps the same inputs and normalization but discards all
phase. No classifier, learned representation, thresholds fitted to
outcomes, or per-test labels enter the scores.

LiDAR coordinates (m) create the scoring triplets only: near ≤0.25 m
and far 0.75–2.00 m. Every tenth timestamp-ranked row in a range is a
potential anchor. With a frozen seed, sample one eligible reference
from each distance band for each other run, skipping missing bands.
Of 126 possible anchors, 77 had a qualifying triplet, across 25 eligible
ordered run pairs; median near distance was 0.185 m and median far
distance 1.243 m. The largest reported time to the closest known LiDAR
position across the sampled rows was 0.1125 s. This is an interpolation-age
field, not a spatial-error bound. This experiment uses public recorded
CSI, not raw RF capture by the assistant. The parser is adapted from
the repository's [earlier cross-view replay](https://github.com/20171806011/EM-FloatFormer/blob/f267b215d9d3d2f6b3cba090fcb9a06ba5372c56/research/dec06_dichasus_cross_view/cross_view.py).

## Reproduce

With Python 3.12.16 and NumPy 2.3.5:

```bash
./fetch.sh inputs
./verify.sh inputs
```

For previously downloaded ranges, skip the first step. The manifest
pins 21 byte ranges plus the antenna specification. The verification
checks SHA-256 inputs and compares the emitted JSON with results.json.
The recorded replay and its repeat verification used the archived
local ranges; an HTTP outage can block fetching them again. No separate
mathematical theorem or Lean proof is claimed.

**Limits.** The previously sampled ranges were reused for a *new task*,
not presented as untouched data or independent recordings across sites.
The same sample or neighborhood can recur in multiple triplets; 119 is
not an independent sample size. No confidence interval or significance
claim is made. This is close-versus-far pair ordering, not full-location
retrieval. Position, elapsed time, orientation, and propagation can
covary; the tested design does not isolate those causes. No conclusion
here about the industrial archive, different receiver installations,
arbitrary timing ramps, missed subcarriers, or energy.
