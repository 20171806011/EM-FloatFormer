# Tighter timing did not materially improve the four-byte locator

On a disjoint Week 2 block of the ETH CAEZ Office recording, we asked whether using timestamps to pick four better-aligned packets improves the earlier four-byte location estimate. Hold the training catalog, nearest-reference algorithm, and payload count fixed. **The timing rule takes 86% more logical timestamp entries but changes mean positional error by less than a millimeter.** The latter is a small numerical difference in a dataset summary, not a measurement accurate to fractions of a millimeter.

| Input selection (same 3,045 test bins) | Mean timestamp span (ms) | Mean XY error (m) | Median XY error (m) |
|---|---:|---:|---:|
| First packet from each AP | 21.623 | 0.90243 | 0.61704 |
| Tightest among at most two per AP | 21.299 | 0.90215 | 0.61785 |
| Matched-number-of-swaps sham | 21.640 | 0.90370 | 0.61955 |

The timing rule changed the choice in 131 bins (4.30%). On these bins, span moved from 25.24 to 17.72 ms, but mean position error moved only from 0.937 to 0.931 m; median worsened. The 8-neighbor reference set and byte code themselves changed on just 27/131 of these bins (and 27/3,045 overall). Sixteen position estimates improved, eleven worsened; two of four contiguous test blocks improved in mean error. The sham used exactly the same swap count per row as the timing arm, but chose the eligible APs to swap using fixed seeded priorities; it can coincide with the timing rule if too few alternatives exist. See results.json for the exact overlap. This is not an independent randomization test, nor an estimate of physical power drift, calibrated timing offsets, or all possible selection policies.

## What was fixed

- 2,551 Week 1 training bins, publisher indices [4096,8192), using the first packet from each AP. A single 8-neighbor catalog (ties included) reads the four mean-centered log-RMS bytes at step 0.25.
- 3,045 Week 2 test bins, indices [12288,16384), not scored in earlier payload work. All four APs must be present. The center labels use publisher SLAM coordinates. Choices see at most first-two timestamps per AP, not signals, labels or later bins. Ties retain the lexicographically earliest tuple, starting from the first-only tuple.
- Every arm uses four payloads per bin. Baseline can operate with 12,180 timestamp choices at most (it doesn't actually need timestamps beyond packet order); the timing and sham selection consult 22,662 time entries. Offline replay decodes both candidates to compare the counterfactual arms; this is **not** a measured radio-read, latency or energy budget.

The four sensors' timestamps are not demonstrated packet identity. A short observed time span can still mix emissions, and payload selection cannot recover unrecorded observations. The larger conclusion is narrow: on this block and with this four-byte code, purchasing this timing metadata is not worth prioritizing for position accuracy. It does not rule out targeted timing for finer decisions or independently verified same-packet pairing. The prior [timestamp theory and preflight](https://github.com/20171806011/EM-FloatFormer/blob/ac58d1fa128e52fd17c144fd52f4aff47276868a/research/dec07_timing_margin/README.md) explains why time-span minimization is not a decision-specific stability objective. No new theorem or Lean claim here.

## Reproduction and provenance

[CAEZ-WIFI-OFFICE-2WEEKS](https://iip.ethz.ch/datasets/caez.html#caez-wifi-office-2weeks), ETH Zurich IIP Group; obtain data directly under its [license](https://iip.ethz.ch/datasets/caez/caez-dataset-license.html). Cite Frederik Zumegen and Christoph Studer, *A Software-Defined and Distributed Wi-Fi Channel-State Information Acquisition Testbed*, Asilomar 2024. [Pinned dataset generator](https://github.com/IIP-Group/neural-positioning-transformer/blob/a776a042c531ef004ae7f1d558793948844af7f6/make_wifi_dataset_office2weeks.py). The decoder streams only bounded hash-pinned DEFLATE prefixes plus a full CRC-checked timestamp member and numeric metadata tails. No pickle globals are executed. No individual packet or coordinates redistributed.

```bash
# Python 3.12, NumPy 2.3.5, SciPy 1.17.0. About 1.35 GB of local ranges.
bash fetch.sh /tmp/caez-timing-replay-local
OPENBLAS_NUM_THREADS=1 python replay.py /tmp/caez-timing-replay-local > /tmp/caez-timing-replay.json
cmp results.json /tmp/caez-timing-replay.json
```
