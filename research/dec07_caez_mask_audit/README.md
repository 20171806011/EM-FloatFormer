# Does the receiver-presence mask give away the location?

**Not much, for this specific setup and task.** In an independent ETH robot recording one week later, four bits saying which Wi-Fi receivers saw a packet leave broad XY decisions almost exactly at chance. Even optimistically looking at all Week 2 labels to choose the best possible decision for each mask, balanced accuracy cannot reach 50.5% on either cut. Quantized packet counts raise the ceiling only to 50.75%. This rules out **these fields alone** as an explanation of substantial accuracy on these two labels, not side-channel shortcuts in general.

| Week 1 → Week 2 input | Mean XY error (m) | X cut balanced acc. | Y cut balanced acc. | Week 2 lookup ceiling, X / Y |
|---|---:|---:|---:|---:|
| No input; Week 1 centroid | 4.2145 | 50.00% | 50.00% | — |
| Four binary availability bits | 4.2118 | 50.14% | 50.13% | 50.49% / 50.33% |
| Four counts capped at 3 | 4.2006 | 50.16% | 50.16% | 50.75% / 50.52% |
| Binary mask shifted by half the Week 2 row count | 4.2144 | 49.95% | 49.95% | — |

115,716 Week 1 and 98,170 Week 2 50 ms windows, using all provided finite-position rows. Target cuts are the two Week 1 coordinate medians. Both archives list identical AP IDs and coordinates. The largest single occupancy category grows from 60.13% to 75.70%; only 61 Week 2 windows lack packets at every receiver. Mask-only mean error improves in 5/10 time blocks (descriptive, not independent). There is no fit to Week 2 in the deployable comparisons. The ceiling is a separate exact label-peeking diagnostic, not a forecast or a population bound.

The ceiling sums the better weighted contribution of each binary choice per code; the integers in results.json are exact for these rows. Lean checks optimality and attainability of that finite natural-number sum, not how ETH recorded data, the Python parser, the empirical arrays or probability generalization. Real-valued randomized mixing cannot increase the per-code maximum because a convex combination is bounded by its largest term (ordinary argument, not formalized here). If position history, exact timestamps, packet timing, SNR, receiver gains, template hints, richer counts, or prior windows are visible, this ceiling does not apply. This is not a waveform-vs-host experiment; it isolates one specific shortcut before doing that experiment.

## Data and reproduction

Data: ETH Zurich IIP Group, [CAEZ-WIFI-OFFICE-2WEEKS](https://iip.ethz.ch/datasets/caez.html#caez-wifi-office-2weeks). Please obtain it directly from ETH under its [CAEZ license](https://iip.ethz.ch/datasets/caez/caez-dataset-license.html). Provenance: Frederik Zumegen and Christoph Studer, *A Software-Defined and Distributed Wi-Fi Channel-State Information Acquisition Testbed*, Asilomar 2024, and ETH's [pinned office dataset generator](https://github.com/IIP-Group/neural-positioning-transformer/blob/a776a042c531ef004ae7f1d558793948844af7f6/make_wifi_dataset_office2weeks.py). ETH's external reference here is robot SLAM, not optical ground truth. Only numeric tail members are used, ZIP CRC checked, no pickle loading, no downloading the full ~8.5 GiB archives, and **no data excerpt** is redistributed. Two 2 MiB tail ranges include the counts, time metadata, and robot labels. The compressed CSI member is not required or read by the reproducer.

```bash
# Python 3.12, NumPy 2.3.5, Lean 4.19.0
bash fetch.sh /tmp/caez-office-local
python replay.py /tmp/caez-office-local > /tmp/caez-office-results.json
cmp results.json /tmp/caez-office-results.json
lean --trust=0 -DwarningAsError=true Bounds.lean > /tmp/caez-office-lean.log
cmp lean.log /tmp/caez-office-lean.log
```
