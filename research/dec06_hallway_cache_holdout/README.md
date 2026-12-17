# Independent hallway check: preserving a ranking does not make it correct

The factory cache and shared-perturbation certificate were frozen before
testing [DICHASUS dcxx](https://doi.org/10.18419/darus-3831), a different
site and acquisition campaign. In the harder 56 cross-path comparisons,
the 5 KiB anchor matched the full per-tone score's ordering **56/56**,
but that full score picked the physically closer candidate only **37/56**.
At the same bytes and without rereading the anchor, the shared-error
certificate increased full-score sign coverage from **9/56 to 23/56**.
Six of those 23 certified signs still placed the farther position first.

This separates two failure modes. The codec did not cause an ordering
error in these samples. The fixed full-resolution scoring rule was
sometimes wrong about the geometry. Improving the cache or certifying
more of that same score cannot fix those failures, though a different
readout or additional observations might.

| Far band / cohort | Median near vs far | Full phase correct | Full amplitude correct | 5 KiB: agreement / separate→shared certs | 7 KiB: separate→shared certs |
|---|---|---:|---:|---:|---:|
| 2.5–7 m / repeat | 0.315 vs 3.129 m | 13/15 | 10/15 | 15/15; 7→8 | 12→13 |
| 2.5–7 m / cross-path | 0.396 vs 3.537 m | 57/66 | 40/66 | 66/66; 18→28 | 54→60 |
| 0.75–1.5 m / repeat | 0.327 vs 1.118 m | 8/14 | 8/14 | 14/14; 3→4 | 9→14 |
| 0.75–1.5 m / cross-path | 0.391 vs 1.165 m | 37/56 | 30/56 | 56/56; 9→23 | 45→49 |

The two distance bands can reuse anchors, references and file pairs;
do not pool them as independent trials. The hard cross-path row uses
32 anchor ranges. In the hard repeat row, the 7 KiB shared method
certified every full-score sign, including its six physical errors.

## Acquisition and lock

The [publisher's configuration](https://dichasus.github.io/datasets/data/dichasus-dcxx/)
has two 32-antenna arrays. Dc31 and dc32 repeat the same lobby path;
dc33 and dc34 traverse the lobby with different paths. All four have
the same nominal 66 dB gain and northwest blocker placement. This
does not isolate a wall effect, control robot orientation, test a
different hardware manufacturer, or show model training transfer.

Use 48 fixed 2 MiB range slices, with CRC validation and a predefined
tachymeter-age gate. All 48 contributed anchors; 144 frames passed.
Only horizontal tachymeter distances determine eligibility; a near
candidate is within 0.60 m, with the farther reference from the same
target file. No position, time, direction or wall label enters a
score. The hard band and the no-training settings were written before
reading score values. Per-directed-file counts and medians are in the
results, without using them to select the model.

The [factory codec](../dec06_quantized_phase_cache/README.md) and
[shared error bound](../dec06_shared_quantized_certificate/README.md)
are unchanged mathematically. Apply the same packed grid to the
published 2×64×32 array-tone-antenna layout, which has half as many
scale/tag blocks as the factory layout. Four and six bits per real
component give actual 5 and 7 KiB tagged anchors respectively. For
each query both candidates remain full 64 KiB complex128 arrays; these
bytes are not compressed or hidden in the anchor budget. No anchor
reread or additional RF observation was used. The full score is per-tone
array spatial phase, not a learned predictor. Amplitude is a separate
full-resolution comparator.

## Reproduction and limits

```bash
./fetch.sh inputs
./verify.sh inputs
```

Python 3.12.16 and NumPy 2.3.5. The input manifest pins all 48 ranges.
The replay uses the parent CRC parser, pack/unpack consistency checks,
and an exact dyadic audit of all 12,288 magnitude-error tags on the
working vectors (6,144 per bit depth). It also checks computed sign
certificates against the full numerical reference. This is not directed
rounding of the entire interval. The prior proofs and Lean checks are
unchanged; no new formal theorem, new sensor experiment, latency,
or energy measurement is claimed.

The sample is directional and clustered. The observations were not
randomized, the hard band still has a gap between classes, and the
certificate is for an algorithmic ranking, not the ground-truth
distance or any production decision.
