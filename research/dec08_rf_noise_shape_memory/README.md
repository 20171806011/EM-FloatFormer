# Which frequency information is worth keeping for a radio read?

EM-FloatFormer Q6/Q19. The [Aug 13 BRAMS station-choice replay](https://github.com/20171806011/EM-FloatFormer/tree/8c5254a497281b9f18b3d8a17451982b973e37ee/research/dec08_brams_station_choice) used a per-frequency noise profile estimated before a candidate event. Can a receiver discard that profile while retaining the same late comparison between two observations? Here the question is which receiver has the higher **target power contrast relative to local time shams**, *not* which receiver detected a verified meteor. We hold the raw reads, station decisions, time windows and sample set fixed, and change only what is retained from the prior noise profile.

## Result

The full profile stores 124 or 138 float64 bin levels (992 or 1,104 bytes per receiver clip). Across the 85 decisions where the selected receiver and fixed Humain differ, 16 bytes preserving 8 exceptional bin locations and levels reproduce **83/85** full-profile rankings. Spending the same 16 bytes on contiguous frequency blocks gives **77/85**. The 4-bit-per-bin variant reaches the same 83/85 but stores 62–69 bytes; shifting that same code by seven bin positions falls to 77/85.

| Saved profile | Bytes/receiver clip | Same sign as full | Median absolute error in contrast difference | Sign certified with one extra byte/clip |
|---|---:|---:|---:|---:|
| Scalar-free flat profile | 0 | 76/85 | 1.79 dB | 0 |
| 16 contiguous blocks | 16 | 77/85 | 1.41 dB | 0 |
| 8 indexed exceptions | 16 | 83/85 | 0.45 dB | 26 |
| 4-bit/bin | 62–69 | 83/85 | 0.39 dB | 37 |
| 4-bit/bin, severity retained but bins shifted | 62–69 | 77/85 | 2.01 dB | 0 |

The full median difference is +4.25 dB across these 85 comparisons. The sparse-code median is +4.89 dB; the data **do not** establish exact score equality or universal superiority of this code. Both sparse and 4-bit/bin misrank the same two positive cases, whose full margins are +0.41 and +1.61 dB. The 16 same-station rows are exact ties across all variants, giving 99/101 sparse agreement over all paired rows. Most flat and block comparisons still agreed, which is why a binary agreement percentage is reported alongside the continuous error.

## What the memory contains

The model computes the median spectral noise power per included bin from the first 30 s of each clip, before every evaluated window. Decompose its dB profile into a common dB offset and median-centered bin residuals. The analytic common offset cancels from target minus the average of two shams; verification on these recordings changes the derived contrasts by at most 3.2e−14 dB when dropping it. An implementation that clips before forming the contrast cannot assume common-scale equivalence unconditionally. Absolute target powers do need their scale and are outside the compressed comparison claim.

In both 16-byte codecs quantization has 0.5 dB steps: use either a signed byte per band median, or the eight largest absolute bin deviations (uint8 index + signed int8 level); all other deviations decode as zero. No bins were fitted to these answers. The 4-bit code has a 3 dB step; the shifted variant rolls that exact decoded code on the same ordered index grid. Channel bounds and sample rate are fixed waveform metadata, not counted as codec bytes. Bytes refer to per-file persistent payload, not peak RAM, I/O bytes, runtime, radio bandwidth or power. Both compared methods need the same observations, including the two time-sham windows. This is not an economy in live read count.

### When can the small profile certify its own rank?

Let r be the maximum absolute dB reconstruction error in the median-centered profile for a clip. Every normalized power bin lies within multiplicative factors 10^(−r/10) and 10^(r/10) of its full-profile counterpart. The max over size-four bin sums preserves both factors: bound each candidate's sum, then take the maximum. Converting back to dB and taking the time maximum preserves the r bound. Subtracting the mean of two other window scores costs at most 2r. For two clips the contrast-difference error therefore cannot exceed 2r_A+2r_B. If the absolute compressed contrast difference strictly exceeds this error bound, its sign agrees with full-profile processing. This is a worst-case sufficient bound, not an estimate of likely error.

When encoding the old profile one can also store a single uint8 ceiling per clip (0.5 dB per unit, round upward; refuse if it does not fit). This was computed after freezing the codec choices, as a separate certificate test. No fresh reading is needed to compute it. All maxima fit for this archive (largest byte was 67), and all recorded signed margins above their guarded threshold matched full-profile rank. Storing a guard brings the sparse codec to 17 bytes, not 16. Strict inequalities rely on valid arithmetic bounds; this replay checks the measured float margins rather than certifying every floating-point operation.

## Verify

The reference replay was reproduced on all 101 pairs, maximum mismatch from the rounded original scores 4.99e−7 dB. 82 distinct files supply the selected and fixed reads; 3 other files in the source manifest only supply nominal-route controls not needed here. Pin all sample inputs using the original [branch's](https://github.com/20171806011/EM-FloatFormer/tree/8c5254a497281b9f18b3d8a17451982b973e37ee/research/dec08_brams_station_choice) instructions. That directory should contain routes-local.json, scores.csv, trace.json, and wav/. Then:

```sh
set -o pipefail
lean --trust=0 -DwarningAsError=true Cert.lean | cmp - axioms.txt
python shape.py /path/to/previous/replay > check.json
cmp check.json results.json
```

Two replay executions matched. Lean 4.19.0 checks the multiplicative subset-sum transfer and the cleared integer offset, contrast, and sign algebra; logarithm, FFT, floating-point behavior, and application to this empirical suite are not Lean claims. Data credit [BRAMS/BIRA-IASB](https://doi.org/10.18758/x620ti37) and [GMN](https://globalmeteornetwork.org/data/). The waveform files are not republished. The data are one previously used archive block, with repeated files and temporal dependence. This extends it with a new compression intervention and does not count as independent night replication, calibrated detection accuracy, or an end-to-end resource measurement.
