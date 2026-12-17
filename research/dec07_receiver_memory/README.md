# Receiver memory: preserve which tones, not just the smooth response

Under a fixed nine-byte memory budget, preserving the locations of
low-response tones transfers better than keeping a smooth approximation
of the whole old calibration. This is a controlled wired result from
[Portner et al.](https://arxiv.org/html/2605.26836v1#S6), using their
[v4 aggregate data](https://doi.org/10.4121/48e1331b-91df-4e1a-906b-b0a0e9d16c74.v4).
They document receiver-specific structure. The addition here is a
fixed-byte, held-out-channel forecast with an index-misalignment control.

| Old memory | Bytes per panel | New coordinates used | Slope MAE | True low / false low |
|---|---:|---:|---:|---:|
| Uncompressed old profile | 448 (56 float64 values) | 0 | 0.01726 | 400 / 0 |
| Old one-bit-per-tone mask (0 or 1) | 7 | 0 | 0.05596 | 400 / 0 |
| Old mask shifted by one ordered index | 7 | 0 | 0.22329 | 0 / 390 |
| Old mask plus two class means | 9 | 0 | 0.02433 | 400 / 0 |
| Nine block means | 9 | 0 | 0.10967 | 0 / 0 |
| Nine low-order cosine coefficients | 9 | 0 | 0.10962 | 167 / 149 |
| Interpolate four new values, no old cache | 0 | 4 | 0.11024 | 165 / 225 |
| Old mask plus two means, then scalar gain | 9 | 4 | 0.01294 | 400 / 0 |
| Uncompressed old profile, then scalar gain | 448 | 4 | 0.00758 | 400 / 0 |

All rows are scored on the same 4,420 withheld values, from 85 paired
channel × receiver × antenna panels. There are 400 measured slopes below
0.5 (360 Intel 5300, 40 AX210), not 400 independent devices. A threshold
of 0.5 means low sensitivity in this experiment, not universally blind
reception. The one-index shift preserves the distribution of cached bits,
but loses the locations. On the large 36→157 channel shift, nine bytes
give MAE 0.06692 without new coordinates and 0.02202 with four, versus
0.06343 and 0.01782 with the full atlas. The gain fits are not uniformly
beneficial; for Intel 5300, nine-byte MAE rises from 0.00580 to 0.00826
after fitting gain. For AX210, the one-bit mask alone retains the labels
but its slope MAE is 0.32755: identifying low-response tones is not the
same as retaining physical gain.

## Protocol

- Keep the [previous replay](https://github.com/20171806011/EM-FloatFormer/tree/b49852b0863961a6b69ca90addf3c6650d5d3490/research/dec06_receiver_atlas)
  splits (11→1,6 and 36→40,44,157) and four anchor indices −24, −8, 8, 24.
  Exclude all four anchors from every method's score. Predict on the same
  receiver/antenna, with no claim about an unseen receiver.
- The encoder sees only the old 56-value panel. Pack a bit for each
  ordered tone and two uint8 means over `[0,1.5]`, one for each side of
  0.5; decode by selecting the corresponding mean. The tone ordering
  and quantization grids are fixed public protocol, not carried in the
  payload. Receiver, antenna and channel identifiers are supplied, and
  not counted as bytes for any method. Block and cosine baselines pack
  one quantized scalar per byte. More rates are in the results JSON.
- The fresh-only baseline interpolates the same four new coordinates.
  Gain fitting touches no withheld values. These are published
  sweep-derived slope coordinates, not four individual packets or four
  physical read operations. Raw CSI was not downloaded.
- The comparison is descriptive and motivated by already known receiver
  structure; it is not a preregistered confirmation or an optimum over
  codecs. Panels share hardware and captures, and only two receiver
  names provide positive labels. No energy, over-the-air generalization
  or new Lean theorem is claimed.

## Reproduce

Python 3.12, NumPy 2.3.5, PyArrow 21.0.0. Two runs were byte-identical.

```sh
bash fetch.sh single_scs_results.zip
OPENBLAS_NUM_THREADS=1 python compress.py single_scs_results.zip > rerun.json
cmp results.json rerun.json
```

The loader checks the archive SHA-256; the script checks actual packed
byte lengths and round-trips the symbols before prediction. The results
report low-slope confusion in the order TP, FP, FN, TN.
