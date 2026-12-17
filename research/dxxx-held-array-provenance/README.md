# A held array is not a second recording: two façade trajectories and two releases

Can the broadband gain at one receiving array predict the gain at another on a trajectory not used to fit that prediction? In this small DICHASUS façade replay, adding array A to a fitted scalar predictor **increased average absolute error on both held trajectories** relative to always giving the training mean for array C. Separately, the 47-channel and 48-channel editions of the campaign must not be counted as independent recordings or joined by row number. Neither result proves that the hidden array is unpredictable.

## Frozen prediction rule and scores

Fit on **d011 and d012** (street traversal in opposite directions), apply once to **d013 and d014** (another forward street traversal; then a route ending in front of array A). Use only the 47-channel *reduced* edition. Choose exactly eight complete TFRecords per file, at stored indices `floor((2j+1)n/16)`, j=0,...,7, independently of signal values. For a single array, take 10 log10 of the mean squared complex CSI magnitude over its 16 physical ports and all 1,024 reported bins, without coherently summing them. These are relative channel-power dB, **not dBm, supplied SNR, or a waveform recording**. Input: one real number for array A. Target: the corresponding scalar at array C in the very same released record. Array B, positions, timestamps, trajectory identity and target values are not predictor inputs. Array C from *training* is available to fit both models; test C only supplies scores. No target calibration on the held trajectories.

| Held trajectory | Rows | Training target mean MAE (dB) | A→C least-squares affine MAE (dB) | Rows favoring affine |
|---|---:|---:|---:|---:|
| d013 | 8 | 4.714662 | 5.551144 | 4 |
| d014 | 8 | 5.346482 | 5.794182 | 4 |
| Combined | 16 | 5.030572 | 5.672663 | 8 |

Both fits use the same 16 development rows. The constant is 9.612662650, and the affine fit is 13.482009713 − 0.400438925 × A. Feature values are rounded to nine decimal places before fitting. The forecast rule and sampling plan were fixed before looking at held coefficients. Training versus held **sampled** timestamps do not overlap: maximum training 15592.968 s, minimum test 15733.704 s, as printed in the released campaign-relative time base. Filename order and stored row offsets are not a claim of chronology. This is a descriptive 4-file, one-site/one-campaign replay, not 16 independent replications, unseen hardware, a confidence interval, or an EM-FloatFormer/LLM score. Aggregate transfer seen in a [previous industrial-site within-file replay](https://github.com/20171806011/EM-FloatFormer/tree/research/dec09-cf12-held-array-power/research/dec09_cf12_held_array_power) was for a different sensor setup, representation, and split. This is not a head-to-head comparison or evidence that one method is universally better.

## What is—and is not—a matched observation?

The authors explicitly say the [47-channel release](https://dichasus.github.io/datasets/data/dichasus-dxxx-reduced/) and [48-channel release](https://dichasus.github.io/datasets/data/dichasus-dxxx-complete/) derive from the same recording. The former drops a synchronization-troubled port in array B. We independently compared the two machine-readable catalogues at [pinned source revision](https://github.com/dichasus/dichasus.github.io/tree/b7f53fd3d66a7b3a102b7c3dc6c89ca15c9c6a29/content/datasets/data). The 48-channel catalogue has 72,709 records across 14 trajectories; the 47-channel version has 113,709 across 26, including 31,850 records in the twelve extra trajectory names alone. In the fourteen shared names, thirteen have more rows after reprocessing, but **d006 has 8,902 versus 8,929**. Even if every reduced d006 row matched a distinct original row, at least 27 original rows would have no one-to-one counterpart there. It does not follow that mismatches are confined to those 27 or that cause or row identities are known from counts. Counts alone do not justify reusing stored indices across editions.

Matching physical port locations in the two published array maps: complete channel 45 is the missing B port; complete 46 and 47 become reduced 45 and 46, both on C. A same-index comparison would silently put a different port alongside the removed one. The held test above uses no cross-edition join. The receipt in catalogue.json lists the SHA-256s of both upstream metadata files.

**Direct row-pair falsifier.** On d006, separately retrieved the first eight records of each edition (6,235,552 bytes combined). After both TFRecord CRCs and shape checks, the 48-channel timestamps spanned 10993.416–11000.280 s and the 47-channel timestamps spanned 10601.208–10604.760 s. All 64 potential pairs across these two prefixes have different timestamps; even the closest differs by **388.65625 s**. A naïve row-for-row A/C counterfactual across editions is invalid here. This does not show that matched rows cannot be found elsewhere in the two full files, or that the sensors themselves were mis-synchronized by this amount. No cross-release phase or waveform comparison was performed on a matched pair.

Being in one published CSI tensor provides record-level pairing, **not** a guarantee of exact absolute phase/time truth across distributed receivers. The authors call the calibration empirical; the 47-channel release has per-file offset estimates, with relative offsets within an array typically better determined than between distant arrays. The power target is unchanged by multiplying any individual coefficient by a unit-modulus phase, including a frequency-dependent phase ramp. A target such as absolute complex C at a carrier frequency is a different task and is not validated by these scores. This experiment does not infer an impossible universal prediction from the lack of a perfect phase reference.

## Reproduce

Standard-library Python 3.10 or newer, no ML framework, no GPU. Run without Python's `-O` flag (integrity checks use asserts).

    python -B replay.py                                  # offline score from the committed derived ledger
    python -B replay.py --fetch /tmp/dxxx-records          # verify all 32 original public ranges against ledger
    python -B catalogue.py > /tmp/dxxx-catalogue.json
    diff -u catalogue.json /tmp/dxxx-catalogue.json
    python -B paired_prefix.py /tmp/dxxx-prefixes > /tmp/dxxx-prefix.json
    diff -u prefix.json /tmp/dxxx-prefix.json

The fetcher requests only 12,339,904 original bytes (32 × 385,622), validates HTTP 206 and Content-Range on fresh reads, checks both TFRecord CRC32Cs, length, tensor type/shape, rebuilds the port statistics, and compares the result including per-record SHA-256 and timestamp against ledger.json. File offsets use the fixed record length inferred from catalogue bytes divided by row count; each requested position must independently pass the framing checks. No whole-file digest verification is claimed. Data attribution: Florian Euchner and Marc Gauger, [DaRUS 3236](https://doi.org/10.18419/darus-3236) / [DaRUS 3153](https://doi.org/10.18419/darus-3153). DaRUS lists reduced data under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The receipt and pilot results are derived, not reported by the data authors. No new theorem/Lean result is claimed.
