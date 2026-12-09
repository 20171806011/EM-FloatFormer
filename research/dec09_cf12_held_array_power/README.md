# Held-array broadband power: context is easier to transfer than momentary variation

**Question.** Can three visible physical receiver arrays predict a fourth's broadband relative channel power in the same observation? On 192 instrument records from one public industrial-site recording, yes at the scale of separated windows; exact time matching within each short window adds little to the aggregate score. No language host, new hardware, cross-day/cross-site test or joint phase claim is involved.

| Evaluation (96 rows, six complete test windows per direction) | Earlier time → later time | Later time → earlier time |
|---|---:|---:|
| Training mean of target D, RMSE (relative dB) | 6.019 | 4.942 |
| Mean A/B/C plus fitted offset | 7.941 | 7.527 |
| Ridge on simultaneous A/B/C, fixed penalty | **4.130** | **3.293** |
| Same ridge, source moved one full test window cyclically | 7.785 | 9.850 |
| Same ridge, source order reversed by time within each test window | 4.141 | 3.269 |

The forward ridge beat the constant in 5/6 windows (in the remaining window, MSE worsened from 1.86 to 8.06 dB²). It beat the constant in only 3/6 windows going backward; much of the pooled benefit was concentrated in high-error windows. Fine-time reversal did not consistently hurt. With the true per-window mean removed solely for a diagnostic, forward mean/ridge/time-reversed ridge MSE was 0.094/0.070/0.163 dB²; backward it was 0.428/0.718/0.564. A large drop under **whole-window** mismatch is not, by itself, evidence that exact-frame matching is necessary. Coarse location/trajectory and slow changes remain plausible explanations; a single cyclic permutation is a control, not a significance test. The two time directions reuse the same 12 windows and are not independent replications.

## What is paired and what was scored?

Public DICHASUS cf12 places four physical arrays A/B/C/D around an L-shaped area; its published map contains respectively 8/5/6/5 functioning channels. These partition the 24 channels exactly. Every scored TFRecord was independently length- and CRC32C-checked including the payload, carried one time stamp and a [24,1024,2] real/imaginary CSI tensor, and yielded a held-out D label from that tensor. This is simultaneous at the released record's granularity; it is not an independent verification of timing skew or the cross-array phase reference. No assumption of an absolute cross-array phase is needed. The target is 10·log10(mean of squared complex channel magnitude across D's antennas and subcarriers), **not** dBm, the supplied SNR field, or the raw receive waveform. D is visible when fitting calibration on training windows, never at prediction on a test record.

The 12 fixed file-bin centers cover 192 unique timestamps (16 consecutive records each). The fit uses 96 rows from one temporal half, and the six windows in the other half are tested whole. A route may pass the same point repeatedly. Do not treat the 96 records as independent runs. Ridge standardizes using training data only; it minimizes training-mean squared error plus the sum of squared slopes, without penalizing the intercept. All parameters including the penalty were fixed before scoring.

**Chronology correction.** First-file-half training and last-file-half testing were locked before examining target results. File windows turned out to be ordered *backward* in time; rows inside them were not strictly sorted, either. The initial split is retrospective. The timestamp audit prompted the complementary forward split and a time-sorted reversal before scoring. Both are reported, not just the stronger direction. See PROTOCOL.md.

**Scope relative to earlier work.** Prior [broadband](https://github.com/20171806011/EM-FloatFormer/commit/f267b215d9d3d2f6b3cba090fcb9a06ba5372c56), [spectrum](https://github.com/20171806011/EM-FloatFormer/commit/6a8d6f73afca78b96e27f0afbebf94e8c99be046), and [phase closure](https://github.com/20171806011/EM-FloatFormer/commit/ed785c927e010b3fb21baae5125ade3591eda62c) replays used the 0d5x wall/window-array setup. This experiment uses a different industrial site and predicts held-array power levels, not their lagged changes. It trains afresh on cf12; it is **not** successful transfer of a predictor from 0d5x to a new site or a site-independent solution to project question 16. New results here are empirical; there is no new proof or Lean claim.

## Reproduce (CPU)

Requires curl, Python 3.10+, NumPy; tested with Python 3.12 and NumPy 2.3.5. Run inside this folder:

    python -B fetch.py
    python -B score.py

The first command reads twelve explicit HTTP 206 ranges (3,152,192 bytes each; 37,826,304 bytes total), validates Content-Range on download, the framing, and each raw range's SHA-256 against ranges.json. It does not fetch the entire recording. The second rechecks each hash, both TFRecord CRCs and the tensor schema, produces windows.csv (per-record derived features locally) and results.json. Full precision per-window MSE, both reversal controls, time intervals and ridge parameters are in results.json. Within the same numerical environment the reproduced JSON should match the checked-in one; allow floating-point rounding for other BLAS versions. Do not publish raw ranges or redirect headers. 

**Data attribution.** Florian Euchner and Marc Gauger (2022), *CSI Dataset dichasus-cf1x-part1: Distributed Antenna Setup in Industrial Environment, Day 2, First Part*, DaRUS version 1.0, [DOI 10.18419/darus-3150](https://doi.org/10.18419/darus-3150), [source and array map](https://dichasus.github.io/datasets/data/dichasus-cf1x-part1/), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Relative array powers, metrics and comparisons here are derived from the original, not supplied by the data authors. Dataverse lists dichasus-cf12.tfrecords as 5,419,800,120 bytes, MD5 044d2ed536b6ad1b95a4bf857b2ab5c6 (publisher metadata, *not* independently rehashed across the whole file).
