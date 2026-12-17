# Source counting: an acquisition clock beats RSS on random folds

On a real two-source radio dataset, a nearest-timestamp baseline reached **95.7% balanced accuracy without reading any signal** in random folds. The same baseline dropped to 33.0% when contiguous time blocks were withheld. The strongest tested RSS representation went from 76.5% to 60.1%, missing the pre-specified 70% requirement and beating the metadata count baseline by only 2.9 percentage points. A random split is not persuasive evidence of understanding overlapping transmissions here.

## Experiment

Use the April 25, 2022, 14:00 archive hour from the [POWDER outdoor RSS dataset v2](https://doi.org/10.5281/zenodo.10962857), restricted to the archive's TXA/walking alone (193 rows) vs TXA/walking plus TXB/driving (346 rows), each at nominal 1 W. These are archive acquisition labels, not independent waveform annotations. We did not provide transmitter ID, transport, location or timestamps to the RSS classifiers. Eight fixed receivers have finite RSS in every restricted row. The roster control sees just two counts, not receiver identities. No-RSS means no **values**, not zero prior knowledge: the clock baseline sees training labels and timestamps.

| Input / rule | Random 5-fold balanced acc. | 6-minute holdout + 60 s embargo balanced acc. | Blocked recall: one / two |
|---|---:|---:|---:|
| Timestamp only, nearest training row | 95.7% | 33.0% | 36.3% / 29.8% |
| Total and fixed receiver counts | 57.1% | 57.2% | 67.9% / 46.5% |
| Maximum over eight fixed RSS values | 57.2% | 56.9% | 64.8% / 49.1% |
| Eight values, per-row mean removed | 72.5% | 58.7% | 49.7% / 67.6% |
| Eight absolute RSS values | 76.5% | 60.1% | 52.3% / 67.9% |

Balanced accuracy averages the two class recalls over pooled predictions. Both policies predict each row once; the chronological split has eight nonempty held-out blocks from 14:06 to 14:54, six with both classes. With equal weighting across contiguous same-label runs *within each class*, the absolute RSS blocked recalls are 57.0% and 79.6% (mean 68.3%), so apparent quality depends on counting frames or runs. This descriptive second metric is not an independent validation. The blocked clock's per-block balanced accuracy is 50% in all six mixed blocks: across the whole hour it is systematically wrong about some long runs. It serves as a leakage diagnostic, not as an operational detector or evidence of below-chance physics.

## Scope and next useful benchmark

- All 346 two-transmitter rows in this public release are on the same date and archive hour. A day-held-out classifier for the two-source label is not independently trainable/testable on this release. Metadata counting also differs by acquisition stage and is not a physical detector.
- There are real measurements, but a single 41-minute recording span with scheduled label runs. TXB presence covaries with driving transmitter configuration, time, source positions and signal strength. We did not test arbitrary pairs, simultaneous waveform separation, a third transmitter, live inference, energy, or absolute RSS calibration. No confidence interval treating 539 rows as independent is appropriate. No new mathematical theorem.
- To make a source-count benchmark convincing: independently randomize B on/off on each of several acquisition days while keeping receiver roster, A route and B route schedule fixed; score blinded complete sessions against clock-only, roster-only and fixed physical RSS baselines. If that acquisition is unavailable, report the present result as a same-hour diagnostic, not a generic ability.
- Frozen protocol expected nine common fixed IDs; the finite-data intersection rule actually yields eight. This changes no method or threshold, and no imputation is used.

## Reproduce

Python 3.12, NumPy 2.3.5, CPU only. No raw records included here.

```sh
curl -fL https://zenodo.org/records/10962857/files/separated_data.zip -o data.zip
sha256sum -c prescore.sha256
OPENBLAS_NUM_THREADS=1 python audit.py data.zip > rerun.json
cmp results.json rerun.json
```

The script checks the source archive SHA-256. Two runs gave byte-identical outputs. [Frozen protocol](PROTOCOL.md) · [Per-block and pooled results](results.json).
