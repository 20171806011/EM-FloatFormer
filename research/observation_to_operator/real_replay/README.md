# Measured Wi-Fi channel estimates across later packets

This check uses the public Intel 5300 CSI Tool example log, which the instrument authors describe as containing 29 received 802.11n packets. It tests whether stored frequency weights derived from the first packet of each transmit mode remain useful on later packets. The original log reports receiver-estimated CSI on 30 subcarrier groups. It contains neither raw pilot I/Q nor the corresponding independently received response to an arbitrary counterfactual transmitted waveform. The test starts at the measured CSI interface. [Instrument authors' description and sample metadata](https://dhalperi.github.io/linux-80211n-csitool/faq.html#question-2) · [Original capture](https://github.com/dhalperi/linux-80211n-csitool-supplementary/blob/08ea7cc082c2eb903c0a6fecb0af92d545734673/matlab/sample_data/log.all_csi.6.7.6) · [Original packed CSI format](https://github.com/dhalperi/linux-80211n-csitool-supplementary/blob/08ea7cc082c2eb903c0a6fecb0af92d545734673/matlab/read_bfee.c)

## Protocol

The log's packet counters run from 72 to 100. Its timestamps are always four and do not measure elapsed time. Within each contiguous group of equal transmit stream count, the first packet supplies the old weights at all frequencies. The measurements for scoring come only from subsequent packets in that group. We use transmit stream index zero and physical receive antenna A throughout, undo the recorded RX permutation, and retain the Intel internal complex units. Transmit stream zero can have mode-dependent spatial mapping. Each mode therefore has its own first-packet weights.

For an individual later packet let $C$ be its complex CSI and let $W$ be the stored initial CSI. The later reference, if permitted, always reveals frequency group 15 (zero based). The scored vector contains all 29 *other* groups. Old prediction is $W$. The one-reference prediction multiplies $W$ by $C_{15}/W_{15}$. Additional controls predict the single revealed value over every frequency, roll the old spectral shape by 15 groups before calibrating, or predict zero. Zero predicts no complex response and has relative error one by construction. The implicit query for each held-out group is a unit coordinate probe at that group, whose observed CSI value is the scoring target. No experimental signal was retransmitted.

Relative complex L2 is the square root of the sum of squared complex errors divided by the sum of target powers, pooled before taking the square root. This gives higher-power cases more influence. The 754 target values come from 26 packets in one recording. They are correlated and do not represent 754 independent radio sessions. The illustrative file supplies no independent propagation truth, elapsed-time labels or verified change annotations.

| Mode (test packets) | Old weights | One new reference + old weights | One new reference + flat shape | New reference + rolled shape | Zero |
|---|---:|---:|---:|---:|---:|
| 1 stream (9) | 1.2962 | 0.4690 | 1.2944 | 0.8283 | 1 |
| 2 streams (8) | 1.5180 | 0.9660 | 1.0821 | 1.2870 | 1 |
| 3 streams (9) | 1.6446 | 1.3807 | 1.1236 | 1.1704 | 1 |
| All (26) | 1.5866 | 1.2321 | 1.1286 | 1.1770 | 1 |

A late complex reference reduced error relative to using unchanged weights in each mode. Using the old spectral shape improved over a flat shape in the single-stream subset, while the pooled result favored the flat baseline and zero. A model of frozen channel shape up to one complex gain does not give consistent cross-packet recovery on this sample. Changes in measured CSI may include hardware reference and measurement noise.

## Run

Run from this directory with Python and NumPy. The default path downloads the pinned 11,455-byte log and checks SHA-256 before decoding. For offline use, pass the original file via `--data`. The JSON includes the squared error and reference energy of every scored packet.

```sh
python -B replay_csi.py --output csi_results.json
```

## The measured trace inside a frozen pretrained GPT

A second test compiles the first packet's measured amplitude shape into the input layer of the published three-block ternary sorting GPT. In each transmit mode the first packet alone determines two thresholds: the 1/3 and 2/3 quantiles of its 29 **nonreference** magnitudes. Magnitudes below the first threshold map to 0, those at or above the second to 2, and the rest to 1. For each frequency address, compilation copies the corresponding native GPT embedding into a temporary input table. Emitting tokens still uses the checkpoint's unchanged native embedding table and output head. The 30-class-ID host lookup can be stored in 60 packed bits or materialized in 5,760 float32 bytes. Recompiling after a later reference additionally uses the old measured complex CSI and thresholds; the host lookup alone cannot generally do that update. [Pinned host and implementation](../pretrained/README.md)

Each later query supplies six different **frequency addresses** at unit amplitude. The GPT generates their six predicted amplitude classes in ascending order. The scorer converts actual held-out magnitudes from the later packet using the same frozen thresholds, then sorts these target classes. Ties may repeat. The host never sees those later magnitudes outside the allowed reference. Each packet uses 29 overlapping panels from all cyclic length-six windows of one fixed pseudorandom permutation of the nonreference bins (seed 62048), yielding six appearances per held-out bin. Across 26 test packets this gives 754 panels and 4,524 rank positions, based on only 754 distinct held-out CSI values. The source has no independent raw I/Q labels.

| Written host table | Predicted bin class, before sorting | GPT rank labels correct | All six correct |
|---|---:|---:|---:|
| Original CSI shape | 55.44% | 71.00% | 174/754 (23.08%) |
| Original shape + one late bin | 62.86% | 67.84% | 142/754 (18.83%) |
| Flat from the late bin | 41.38% | 41.38% | 10/754 (1.33%) |
| Erased | 45.76% | 45.76% | 22/754 (2.92%) |
| Half-band-rotated shape + late bin | 43.77% | 62.91% | 58/754 (7.69%) |

On each of the five arms every generated rank label matched exact sorting of the same *predicted* row classes. The GPT implements the ordering task reliably on this trace. Accuracy against the physical measurements is limited by the supplied spectral weights and the three-level representation. One late scalar improves individual-bin classification while worsening the distribution of ordered classes on these panels. Both scores are included because those outcomes can diverge.

Use the same pinned model file as the synthetic pretrained run. The script accepts the original CSI file through `--data` or downloads it and verifies the hash. The JSON includes all per-mode comparisons against exact sorting, per-rank counts, panel order and thresholds.

```sh
OPENBLAS_NUM_THREADS=1 python -B run_csi_gpt.py --checkpoint /path/to/gpt-nano-sort-model.json --data /path/to/log.all_csi.6.7.6 --output csi_gpt_results.json
```
