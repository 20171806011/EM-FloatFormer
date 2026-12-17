# What follows the receiver when the Wi‑Fi channel changes?

In Portner et al.'s wired controlled experiment, the old frequency-response shape often predicts the same receiver on a new channel much better than four new calibration coordinates alone. Four updates can correct the old shape at a large frequency shift, but updating is not automatically better. The controlled question here is **predict 52 withheld slopes on the new channel**; it is not inference of the propagation channel or packet-level CSI.

## Results

Each slope describes a receiver's reported response to variations of a programmed magnitude at that tone. All channels in the authors' released [v4 aggregate archive](https://doi.org/10.4121/48e1331b-91df-4e1a-906b-b0a0e9d16c74.v4) are used. The authors already report receiver-dependent and sometimes highly structured sensitivity; see [sections VI-C to VI-E](https://arxiv.org/html/2605.26836v1#S6). This replay adds an explicit held-out-channel prediction task with equal coordinate budgets for updated methods, rather than claiming discovery of the receiver effects.

| Predictor | New-channel slopes used | MAE | RMSE |
|---|---:|---:|---:|
| Ideal constant 1 | 0 | 0.14196 | 0.31947 |
| Four only, interpolate | 4 | 0.11024 | 0.30007 |
| Carry old atlas | 0 | 0.01726 | 0.04274 |
| Old atlas + fitted scalar gain | 4 | 0.00758 | 0.01636 |
| Old atlas + interpolated residual | 4 | 0.00814 | 0.01748 |

85 channel × receiver × antenna panels, each scored on the same 52 unseen signed indices (4,420 predictions per method). On 36→157, MAE falls from 0.06343 with the old atlas to 0.01782 with one fitted gain or 0.01464 with interpolated residual. Omit 157 and carry vs gain is only 0.00572→0.00503. Gain improves 51/85 panels and harms 34/85; on 11→6 the aggregate goes the wrong way (0.00335→0.00500). On Intel 5300, carrying alone beats gain in aggregate (0.00600 vs 0.00815); sparse interpolation by itself misses abrupt near-zero slopes. On X310 the old atlas and gain are nearly tied (0.00045 vs 0.00046). The pooled win is not a warrant to recalibrate every receiver. Thresholds for when to update would need a new held-out channel or capture, not selection from these results.

The archive is the authors' **published fitted-slope summaries**, obtained over sweeps with their own preprocessing ([pinned source](https://github.com/nzqo/sensession/blob/8f7e1fc68a62c606f36a3c48804e78e3a2fb0075/evaluation/single_scs/preprocess.py)). One slope coordinate is not one new reading: it summarizes many commanded packets and their preprocessing can use other tones. No count of actual RF measurements, latency, or energy follows. The pairings are by nominal receiver/antenna/tone, not packet joins. Scores are descriptive; panels share channels and hardware. No claim about new devices, over-the-air transfer, or a physical cause. No new theorem or Lean claim.

## Reproduce

Python 3.12, numpy 2.3.5, pyarrow 21.0.0.

```bash
bash fetch.sh /tmp/atlas-data
python replay.py /tmp/atlas-data/single_scs_results.zip > /tmp/atlas-results.json
cmp results.json /tmp/atlas-results.json
python check_archive.py /tmp/atlas-data/{front,front.headers,back,back.headers} > /tmp/atlas-archive.json
cmp archive_check.json /tmp/atlas-archive.json
```

Separately, verified that the ZIP64 channel-11 raw archive is reachable by HTTP 206 and extracted its CRC-checked 9,920-row metadata using only 340,538 bytes of archive ranges. The raw CSI member itself is a single ~9.989 GB compressed entry; ZIP ranges do not provide arbitrary raw packet access. It was **not downloaded or used**. The separate sensitivity archive is 616,085 bytes and is SHA‑256 pinned in replay.py; publisher MD5 e50bfa733f892e1c055ea3c264007396.
