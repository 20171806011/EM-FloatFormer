# Does it matter which third receiver we read?

**A third view helps much more than choosing it adaptively.** In a new Week 2 block of an ETH robot recording, reading a fixed third AP reduced mean position error from 2.403 to 1.321 m. Choosing that same-budget third AP from the first two APs' strength difference reduced it to 1.296 m, about **2.6 cm** extra. That modest average hides a 20.2 cm gain for initial APs 1+2 and regressions for three of the six initial pairs.

| Replay policy | Views read per query | Mean XY error (m) |
|---|---:|---:|
| First pair only | 2 | 2.403 |
| Uniformly random third AP (exact expected loss) | 3 | 1.587 |
| Fixed third AP, chosen on Week 1 | 3 | 1.321 |
| Adaptive third AP, chosen using the initial pair | 3 | 1.296 |
| Read all views with the same decoder | 4 | 1.057 |
| Hindsight choose better of two third-view outputs | 3 + truth and both counterfactuals | 1.018 |

The hindsight choice is nondeployable and not a lower bound for other decoders. Its advantage over the four-view decoder shows why comparing different policies against one decoder is not an information bound. For APs 1+2, the learned policy changed the action in 26.0% of windows and improved 623 predictions while worsening 179. The mean improved in each of the four contiguous test quarters for that pair. For APs 2+4, error worsened in each quarter. Removing the AP 1+2 pair after the fact actually reverses the pooled advantage: adaptive is about 0.95 cm worse. These observations are descriptive, not independent replications or a site-wide guarantee.

## Audit

2,551 Week 1 training windows [4096,8192), then 3,088 held-out Week 2 windows [8192,12288). The latter interval was not used in either previous waveform evaluation. All four APs must have been recorded to permit counterfactual comparisons; results therefore apply to that availability condition. Each physical window is reused across all six starting pairs. The first available packet at each receiver contributes one strength level; packets need not be the same transmission. The test is one **archive view** revealed after the choice, not an additional on-air observation, elapsed time or energy measurement.

All subset decoders use rounded relative log-RMS and eight nearest Week 1 references with tied distances included. Week 1 contiguous folds estimate candidate losses without a prediction being fitted to the same fold. Both fixed and adaptive choices are calibrated there. Before the action, the adaptive function gets only the two visible log levels. The evaluator computes both counterfactual errors separately, then scores the action; it never sends the hidden AP values or Week 2 positions to the chooser. No test tuning or theorem is claimed.

Source: ETH Zurich IIP Group [CAEZ-WIFI-OFFICE-2WEEKS](https://iip.ethz.ch/datasets/caez.html#caez-wifi-office-2weeks). [Dataset license](https://iip.ethz.ch/datasets/caez/caez-dataset-license.html). Cite Frederik Zumegen and Christoph Studer, *A Software-Defined and Distributed Wi-Fi Channel-State Information Acquisition Testbed*, Asilomar 2024. See also our [four-byte relative-strength experiment](https://github.com/20171806011/EM-FloatFormer/blob/93dc65767f6e434c67e2acdf240952a902fc334f/research/dec07_caez_relative_gain/README.md). Only verified ZIP ranges are read, with matching ETags, pinned waveform-range hashes and ZIP-CRC-checked numeric metadata. No pickle globals are invoked and no individual data slices are published.

```bash
# Python 3.12, NumPy 2.3.5, SciPy 1.17.0
bash fetch.sh /tmp/caez-route-local
OPENBLAS_NUM_THREADS=1 python replay.py /tmp/caez-route-local > /tmp/caez-route-results.json
cmp results.json /tmp/caez-route-results.json
```
