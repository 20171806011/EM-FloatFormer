# With six bytes, store absolute signal level or timing?

In 88 recorded wearable-radio trials, absolute signal level was
a better use of six retained bytes than lag structure in the
original acquisition. Timing still contributed: changing just the
row order, with every recorded three-link row preserved, reduced
accuracy for the timing codec. In an exploratory offset sensitivity
test, a relative-level codec was robust to a shared shift but not
separate offsets on the three links.

| Six-byte memory | First 12 s, clean | Last 12 s, clean | First 12 s, shuffled test | Last 12 s, shuffled test |
|---|---:|---:|---:|---:|
| Absolute mean and standard deviation | 69 | 60 | 69 | 60 |
| Order-free amplitude span and standard deviation | 51 | 46 | 51 | 46 |
| Lag-one RMS increment and standard deviation | 53 | 50 | 41.75 | 37.34 |
| Relative means and standard deviation (exploratory) | 59 | 50 | 59 | 50 |

Entries are correct out of 88, averaged over 32 controls when applicable.
Training and testing the lag codec on shuffled windows instead of only
shuffling test windows gives 50.69 and 44.94. Thus the test-only drop
partly measures a train/test mismatch; the smaller comparison with
shuffled training is more informative about added order information.
Neither result makes timing necessary for recognizing these activities.

For a **common** synthetic constant offset within ±8 released RSS units,
the first-window absolute/relative scores become 51.00/59.00, and
the last-window scores become 42.88/50.00. For **independent** shifts at
the same range, absolute/relative becomes 55.94/43.50 and
47.66/39.66. At independent ±8, the lag codec retains 53 and 50:
it beats the absolute codec only on the final window, not the first.
The order and spread codes are byte-identical before and after all
tested offsets; the relative code is identical only for the shared
offset. This is why the assumed calibration error matters more than
a generic instruction to remove amplitude.

## Scope

- [UCI AReM](https://archive.ics.uci.edu/dataset/366/activity%2Brecognition%2Bsystem%2Bbased%2Bon%2Bmultisensor%2Bdata%2Bfusion%2Barem)
  provides real activity-labelled received-signal-strength sessions
  from three links among wearable radios. We use the three released
  250 ms mean columns, not raw complex RF or the variance columns.
  There are 88 files in seven labelled folders. One file has 479
  rather than 480 rows; all first/last 48 samples have the required
  timestamps. The two windows share a recording and are not pooled
  as independent evaluations.
- Hold out each numeric file suffix across labels, so no time window
  from an evaluated recording trains its classifier. The archive does
  not establish that the suffix groups independent subjects, devices or
  days. The classifiers for the first and last windows fit separately.
  See [protocol](protocol.md) for the fixed comparison and later exploratory
  extension; this was not a preregistered scientific study.
- Quantize each pair of scalar features per link to two bytes and
  classify by three-nearest-neighbors after train-only scaling.
  A common row permutation preserves synchronous interlink values
  as well as per-link samples. Synthetic constant offsets are not
  field evidence about gain, and the test gives no guarantee against
  drifting calibration, clipping, or unknown hardware effects.
- The fixed statistic bytes are retained-state size only, not working
  memory, disk footprint, or measured energy. No new mathematical
  theorem or Lean claim. The archive is not redistributed.

## Reproduce

Python 3.12 and NumPy 2.3.5. SHA-256 checked by the loader; two
replays were byte-identical.

```sh
curl -fsSL 'https://archive.ics.uci.edu/static/public/366/activity+recognition+system+based+on+multisensor+data+fusion+arem.zip' -o arem.zip
OPENBLAS_NUM_THREADS=1 python replay.py arem.zip > rerun.json
cmp results.json rerun.json
```
