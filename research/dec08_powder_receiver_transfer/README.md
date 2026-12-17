# A new receiver reading can lose to a 12-byte cache

**POWDER held-out recording replay.** Predict a hidden receiver's reported strength using its cached early mean, with or without one fresh read from a different receiver. An update learned in April increased mean squared error on **all ten November episodes** (episode-equal MSE +46.4%). Even within November, holding out one whole episode at a time, the matched update and an older, lag-fitted read were practically tied. Matching the record key is not a guarantee that extra evidence is usable across receivers or campaigns.

| Fit → test | Episodes / scored records | No read | Matching record | Previous record, same fit | Previous record, refit | Uniform source, matching record |
|---|---:|---:|---:|---:|---:|---:|
| April → November | 10 / 722 | 26.850 | 39.307 | 38.292 | 35.869 | 34.908 |
| November → April | 3 / 140 | 13.823 | 15.476 | 15.862 | 15.505 | 14.319 |
| November leave one episode out | 10 / 722 | 26.850 | 26.816 | 26.896 | 26.760 | 26.893 |

Each cell averages squared error within each episode and over six target receivers, then weights episodes equally. Units are squared archive RSS units, not calibrated power. Every row compares identical targets. In November within-day testing the matched update improved only 4/10 episodes vs the cache, despite a pooled decrease of about 0.13%. No row met the frozen criterion. The previous-record comparison uses an actual earlier reading, not a fabricated noise sample; the median lag is 4 seconds (the actual spacings vary). It is a replay with access to that archived prior read, not a live intervention.

## What is—and is not—being tested

- Files are the complete named stationary subset from Mitchell et al., [POWDER RSS v2](https://zenodo.org/records/10962857), April 25 and November 23, 2022. We use the six fixed receiver IDs complete across all 13 episodes. The single-transmitter subset has no independent waveform-level synchronization here; “matching” means equal archive record keys. The same named receiver across months need not imply identical hardware or settings. The archive provides no cross-receiver gain calibration; the experiment does not assign a cause to the failure.
- The source and slope per target are selected strictly on the stated training episodes. Per test episode the first eight records seed the 12-byte prefix state; this gives all methods the same, non-zero target-side calibration budget before forecasting. No test target RSS at the prediction time is exposed. The table of fitted coefficients and receiver names is external static model state and not included in the 12-byte prefix. The uniform score averages one-source prediction losses, not simultaneous readings.
- Two collection dates at one campus are not thirteen independent campaigns. There is no claim that contemporaneous reads never help, or that a different estimator cannot improve on the cache. This result tests a transferable scalar residual update, not optimal prediction, new-device zero-shot transfer, emitter location, latency, or hardware energy. Neither the many forecast rows nor the within-November folds support population-level significance.
- The useful next action is to measure a **paired prefix** with both receivers on an unseen day and evaluate a switch calibrated before scoring, against always keep and always update. This benchmark isolates the failure mode any switch would need to beat. There are no new mathematical theorems in this empirical report.

## Reproduce

Python 3.12, NumPy 2.3.5. Download only the authors' archive, not the large terrain files.

```sh
curl -fL https://zenodo.org/records/10962857/files/separated_data.zip -o data.zip
sha256sum -c prescore.sha256
OPENBLAS_NUM_THREADS=1 python replay.py data.zip > rerun.json
cmp results.json rerun.json
```

The replay verifies the source SHA-256. Two replays gave byte-identical output. See the [frozen criteria](PROTOCOL.md) and [per-episode and receiver results](results.json).
