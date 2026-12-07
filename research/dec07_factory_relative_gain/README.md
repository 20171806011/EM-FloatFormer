# Four bytes at a second RF site: useful but not a replacement for spectrum

The same relative-strength feature that worked in the [ETH Wi-Fi office](https://github.com/20171806011/EM-FloatFormer/blob/93dc65767f6e434c67e2acdf240952a902fc334f/research/dec07_caez_relative_gain/README.md) retains useful location evidence in a second dataset family, [DICHASUS ARENA2036](https://doi.org/10.18419/darus-4062). **The strong claim that four bytes replace the spectral shape does not transfer.** In the factory, code beats erased and array order alone in both reflector directions, but within-view spectrum beats it on the overlapping-region subset in one direction.

| Mean XY error (m) | Train without reflector → with reflector (141 test rows) | With reflector → without reflector (192 rows) |
|---|---:|---:|
| Erased / training centroid | 6.967 | 7.600 |
| Independently centered spectral amplitudes | 5.111 | 7.108 |
| Array strength order only | 5.833 | 7.214 |
| Continuous relative log-RMS | 4.660 | 6.531 |
| Four signed 8-bit relative log-RMS values | 4.991 | 6.445 |
| Same four-byte predictions shifted within test file | 7.438 | 8.862 |

In the no-reflector → reflector direction, on the 37 positions at most 0.75 m from some training position, shape wins 3.92 m vs 5.14 m for the four-byte code. The reverse overlap subset (34 positions) favors the four-byte code, 3.63 m vs 4.09 m. Four-byte outperforms the erased baseline in six of seven files, but ad13 worsens from 5.10 m to 5.38 m. The amplitude ordering comparison uses an ordinal coordinate distance; it is not a bound on everything a better rank-only decoder could extract. The four-byte representation is only query storage, not the size of the reference library or the computation.

## Method and limits

Independent RF hardware family and reference instrument versus the ETH office, **not** zero-shot site transfer: a separate readout is fitted in this factory. Same seven archived day-2 files (nominal 67 dB receiver gain) and fixed 112 byte ranges as the [earlier phase proximity test](https://github.com/20171806011/EM-FloatFormer/blob/26367a7b8755433cd5a8dab76cdac1918a7c9c76/research/dec06_factory_phase_proximity/README.md), but with a new target and feature comparison. Both directions use fixed conditions from the [publisher](https://dichasus.github.io/datasets/data/dichasus-adxx/), not a randomized reflector intervention. Positions use the independent tachymeter. Sampling slices are CRC-checked and include 333 eligible frames. Frames and files are correlated and coverage is sparse. Wall condition, trajectory and acquisition time can differ together.

RMS over 16 antennas × 64 decimated tones per array, then log and remove the four-array mean. Round each level to a signed byte at a 0.25 natural-log step. The shape arm separately centers log amplitude within each array. Fit identical 8-neighbor decoders with distance ties included, keeping each entire opposite-condition trajectory out of training. The within-file time shift is an alignment control, not an IID null test. No measurement of power savings, no calibration intervention, and no new theorem or Lean claim.

## Reproduce

The loader and byte manifest reuse the earlier factory test; only raw amplitudes are kept rather than normalizing arrays first. No data slices or per-frame positions are redistributed. Python 3.12, NumPy 2.3.5, SciPy 1.17.0.

```bash
bash fetch.sh /tmp/adxx-amplitude-inputs
(cd /tmp/adxx-amplitude-inputs && sha256sum -c /absolute/path/to/input.sha256)
OPENBLAS_NUM_THREADS=1 python replay.py /tmp/adxx-amplitude-inputs > /tmp/adxx-amplitude-results.json
cmp results.json /tmp/adxx-amplitude-results.json
```
