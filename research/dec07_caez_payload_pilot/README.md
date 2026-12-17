# Cross-week waveform reading: first matched-presence pilot

Adding real CSI did **not** improve the main position metric in this strict prefix test. Matching four-view availability in both arms is practical, but an early prefix is a poor stand-in for a full generalization trial: the second binary cut has no positives in Week 2. This is a CPU pilot of a direct waveform reader, not a new full-scale positioning result or a test of a language model.

| Input (identical Week 2 rows; 1,339 bins) | Mean XY error, m (primary) | Median, m | X balanced acc. |
|---|---:|---:|---:|
| Erased; fixed Week 1 centroid | 2.329 | 2.589 | 50.00% |
| Correct four-view CSI magnitudes; 1-NN | 2.531 | 2.443 | 47.18% |
| Same predictions, half-sequence mismatched alignment | 2.594 | 2.458 | 44.18% |
| Same predictions, quarter-sequence mismatched alignment | 2.582 | 2.394 | 53.37% |

Correct CSI improves the median over erasure, but worsens mean error, and beats the erased mean in just one of four time blocks. Shifts are controls for alignment, not randomized null tests; one even beats the aligned reader on X. On the 689 test bins within 0.75 m of a Week 1 coordinate, the mean remains worse (1.870 vs 1.564 m) and both binary cuts have just one class. Spatial overlap alone is not a remedy for this reader. Neither the negative mean result nor the median gain establishes the value of all CSI. The next credible waveform test needs wider spatial coverage and both labels in a fresh test block.

## Matched input and byte audit

The first 1,792 published valid-position rows of each week are used, keeping rows with all four receivers present, so availability is constant and counts are hidden from the reader. Week 1 has 967 usable windows over 75.75 s; Week 2 has 1,339 over 89.5 s. A bin contains the first available estimated CSI packet at each receiver, **not** a guaranteed common transmission. The normalized log-magnitude structure presents four receivers × four antenna channels × 104 values per packet grid. Nearest-neighbor and centroid estimation use only Week 1 reference positions; test coordinates are for evaluation. Neither phases nor active measurement policies are tested. Distances use the publisher's robot-SLAM coordinates.

The official OFDM-feature archive uses DEFLATE and NumPy object arrays. The decoder consumes a bounded 96 MiB ZIP prefix per week. It SHA-256 pins those bytes, accepts only the expected inert NumPy protocol-3 serialization, never invokes pickle globals, and checks all 7,168 packet-array shapes per week against the numeric samples_per_bin field. The metadata tail uses ZIP CRC-checked numeric members. This is not arbitrary later-packet access or a full-archive CRC check for the partial CSI member. No raw/sliced data or per-row coordinates are published. No new math assertion or Lean claim.

## Reproduce

Source: ETH Zurich IIP Group [CAEZ-WIFI-OFFICE-2WEEKS](https://iip.ethz.ch/datasets/caez.html#caez-wifi-office-2weeks); [CAEZ Dataset License](https://iip.ethz.ch/datasets/caez/caez-dataset-license.html). Obtain data from ETH directly. Cite Frederik Zumegen and Christoph Studer, *A Software-Defined and Distributed Wi-Fi Channel-State Information Acquisition Testbed*, Asilomar 2024. [Pinned dataset generator](https://github.com/IIP-Group/neural-positioning-transformer/blob/a776a042c531ef004ae7f1d558793948844af7f6/make_wifi_dataset_office2weeks.py). Prior controls: [full-week receiver-mask ceiling](https://github.com/20171806011/EM-FloatFormer/blob/8a5c12de2d8f735695d49e98af5e7a6095d40d28/research/dec07_caez_mask_audit/README.md).

```bash
# Python 3.12, NumPy 2.3.5, SciPy 1.17.0
bash fetch.sh /tmp/caez-pilot-local
python replay.py /tmp/caez-pilot-local > /tmp/caez-pilot.json
cmp results.json /tmp/caez-pilot.json
```
