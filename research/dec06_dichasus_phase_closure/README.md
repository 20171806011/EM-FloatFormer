# Removing phase calibration offsets did not make phase updates transfer

Can a contemporaneous wall-array reading predict the hidden window-array
phase in a different recording, once reference phase and delay are removed?
For this fixed three-tone representation the answer was not consistent.
Against the two-array past-only model, wall evidence **raised circular
loss by 6.6% in 0d55** and **lowered it by 0.4% in 0d57**. In both runs
the absolute loss was near 10^-7. The two held-out runs are from the same
room and hardware setup, not independent sites.

| Run | Persistence | Two-array past only | + matched wall | + previous wall block |
|---|---:|---:|---:|---:|
| 0d55 | 1.163 | 1.030 | 1.098 | 1.151 |
| 0d57 | 1.132 | 0.977 | 0.973 | 1.079 |

Entries are mean circular loss (1-cos) multiplied by 10^7, across 42
nonoverlapping time blocks per run and four bands. The offset arm has the
same number of wall features and the same fitted model as the matched arm,
but supplies the previous block's update. Matching beat that arm in aggregate
in both runs; this is not the same as beating a predictor without the extra
reading. The secondary complex MSE (phase and resultant magnitude together)
improves by 31.4% in 0d55 and worsens by 8.7% in 0d57 versus past-only.
No claim of significance is made from overlapping physical conditions
or frequency bands.

## Why this is a useful negative control

The [DICHASUS calibration tutorial](https://dichasus.github.io/tutorials/tutorial/calibration/)
describes receiver-specific phase and sample-time offsets. For nonzero
complex CSI on equally spaced frequencies, use the phase of
H[i-d] H[i+d] conjugate(H[i])^2. Multiplying each H[j] by exp(i(a+bj))
leaves it unchanged: both the constant and slope sum to zero.
In the ideal single-path model a common phase plus delay is also just a
phase ramp, so the same representation discards those physical changes as
well as the nuisance. Calibration invariance and transfer usefulness are
two separate requirements, particularly in a largely line-of-sight room.

In this test the observed mean target resultant norms were 0.99903 and
0.99941. A high norm means that the antenna/tone phasors largely agree within
these pooled targets, not that every CSI coordinate is stable. The low
persistence loss establishes that the **aggregate directions** barely moved
at this time spacing. The next physical test should retain spatial or
frequency variation and use a recording with independently characterized
multipath variation; retuning these two held-out runs would not produce
another blind test.

## Data, files and reproduction

See [fixed protocol](PROTOCOL.md), [dataset DOI 10.18419/DARUS-2218](https://doi.org/10.18419/DARUS-2218)
and [prior spectral-power replay](../dec06_dichasus_spectrum/README.md).
Fit on labels 0d51/52/53/54/56, test on fresh 0d55/57. There are three
16 MiB ranges per run, using the first 60 complete CRC-checked records
per range. Timestamps are sorted within ranges; the extra wall measurement
is contemporaneous with the hidden window target, so this is cross-view
imputation, not future-only forecasting. No waveform acquisition, language
host, measured read or energy result.

From this directory, populate three separate scratch directories:
run the sibling cross-view fetch script in the first directory and the
sibling spectrum fetch_new.sh in the second. Run this directory's fetch.sh
in the third. Then run:

    LEAN=/path/to/lean ./verify.sh /path/to/cross /path/to/spectral /path/to/phase

The full replay uses Python 3 with NumPy (tested with 2.3.5). Input SHA-256
digests, range provenance and per-slice results are pinned. No raw binary
data is included. Lean 4.19.0 ran at trust 0 with warnings as errors.
Two declarations verify the affine cancellation at integer indices,
with only propext and Quot.sound. The real/complex extension is the
written polynomial identity and an arbitrary-ramp numerical smoke test;
the signal extraction, statistics and readout are Python, not Lean.
