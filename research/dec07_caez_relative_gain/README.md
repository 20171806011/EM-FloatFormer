# Four bytes retained the cross-week location evidence

**Normalizing away each receiver's own level threw away a useful signal.** On the ETH CAEZ Office robot recording, an eight-neighbor direct reader using four bytes of **relative strength across receivers** predicted positions much better than the same reader using 1,664 within-receiver spectral-shape coordinates. This is a same-installed-receiver, separate-week result. It does not imply four bytes suffice for unrelated tasks, other rooms, or new receiver installations.

| Query input | Mean Euclidean error (m) | Median error (m) | Balanced X-cut | Balanced Y-cut |
|---|---:|---:|---:|---:|
| Erased (Week 1 centroid) | 4.150 | 4.134 | 50.00% | 50.00% |
| Individually normalized spectral shapes | 4.011 | 3.875 | 53.16% | 53.80% |
| Four continuous mean-centered log-RMS levels | 1.182 | 0.915 | 93.03% | 68.40% |
| Same levels rounded to **four signed bytes** | **1.182** | 1.021 | **93.18%** | **70.65%** |

All arms use the same 3,120 Week 2 test rows. Each has all four receivers active, so neither receiver availability nor count feeds the predictors. Two coarse cuts use full Week 1 coordinate medians. The four-byte arm wins on mean error in all four contiguous test blocks (descriptive, not independent), and on the 2,822 rows within 0.75 m of the training support (1.085 m vs 3.981 m for shape and 4.009 m erased). Mismatching the same byte predictions with target rows raises mean error to 8.142 m (half shift) and 5.591 m (quarter shift); these are controls for alignment, not randomization significance tests. Matching float and integer gain arms argues against extra averaging in code collisions as the sole cause: the byte arm uses 33.86 tied-or-nearer references on average, while the float and shape arms use exactly eight.

## Interpretation and limits

Take one available estimated CSI packet per AP per 50 ms bin (not necessarily the same transmitted packet), compute RMS magnitude separately at each AP, take its log and subtract the four-AP mean. The code stores four int8 levels in steps of 0.25 natural-log units. The shape comparator instead subtracts a separate mean log magnitude **within** each AP. In a common-offset idealization the gain code rejects a common level change and preserves differences across APs, while separate centering removes a constant per-AP shift. The observed advantage is not proof of synchronized absolute gains, a physical causal model, or transfer across devices. Four bytes is the query representation only; the Week 1 reference library and readout cost extra. The two statistics encode different signal properties; this test does not rule out strong spectral approaches, or a combined encoder.

Frozen rows [4096,8192) in both weeks are disjoint from the earlier prefix pilot [0,1792). The chosen window was inspected for label support using metadata and robot positions before accessing its CSI. This is a fixed balanced-coverage follow-up, not a random or whole-campaign sample, and is no longer an untouched test window. 2,551 training rows; identical nominal installed AP IDs and coordinates across dates; all labels from the publisher's SLAM workflow. Code reads 320 and 450 MiB hash-pinned ZIP prefixes, then only numeric metadata tails, validates all needed packet-array shapes against published counts, and never executes pickle globals. Only code and aggregate statistics are shared.

Lean 4 verifies three statements in an exact integer additive log-level model: common offset cancellation, single-view shift retention, and two-tone within-view offset cancellation. It does not verify float rounding, sample equivalence, or the empirical results.

## Reproduce

Source: ETH Zurich IIP Group [CAEZ-WIFI-OFFICE-2WEEKS](https://iip.ethz.ch/datasets/caez.html#caez-wifi-office-2weeks), [dataset license and attribution](https://iip.ethz.ch/datasets/caez/caez-dataset-license.html). Cite Frederik Zumegen and Christoph Studer, *A Software-Defined and Distributed Wi-Fi Channel-State Information Acquisition Testbed*, Asilomar 2024. [Pinned office dataset generator](https://github.com/IIP-Group/neural-positioning-transformer/blob/a776a042c531ef004ae7f1d558793948844af7f6/make_wifi_dataset_office2weeks.py). Compare the [first waveform pilot](https://github.com/20171806011/EM-FloatFormer/blob/3ff6f951a0720193ea1666b1e144acaf26449206/research/dec07_caez_payload_pilot/README.md) and [mask-only audit](https://github.com/20171806011/EM-FloatFormer/blob/8a5c12de2d8f735695d49e98af5e7a6095d40d28/research/dec07_caez_mask_audit/README.md).

```bash
# Python 3.12, NumPy 2.3.5, SciPy 1.17.0, Lean 4.19.0
bash fetch.sh /tmp/caez-gain-local
OPENBLAS_NUM_THREADS=1 python replay.py /tmp/caez-gain-local > /tmp/caez-gain-results.json
cmp results.json /tmp/caez-gain-results.json
lean --trust=0 -DwarningAsError=true Gain.lean > /tmp/caez-gain-lean.log
cmp lean.log /tmp/caez-gain-lean.log
```
