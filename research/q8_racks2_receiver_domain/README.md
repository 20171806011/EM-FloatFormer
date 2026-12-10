# Racks 2: a receiver may produce a number without producing a usable reading

**The frozen receiver interface fails its numerical-domain check on a second, previously unscored held recording.** A published RX-power field contains the finite numeric value `−2147483648.000`. The inherited reader admits it. Two old-input records which contain this value in A produce effectively all of the router's total squared loss even though both current receiver readings on these records do not contain the extreme. An accurate Qualisys target does not protect a decoder from its own old cache. **Neither the enormous mean nor the fact that fixed A loses less than the old router is evidence about useful physical positioning accuracy.** The strict Q9 transport certificate was absent and disabled before scoring. It is not validated here.

## What was committed and scored

Development: the exact public Grid reader/weights at [28e0dc0](https://github.com/20171806011/EM-FloatFormer/commit/28e0dc0086399d33c29626650ca0b36c581dbdbe). No fitting, Random data access or new action rule. A is `0XE36B`; B is `0XE589`. After the frozen Grid→Random NO_GO and the [Q9 gate](https://github.com/20171806011/EM-FloatFormer/commit/67ddc59975f6f5f7331d95475d677ec0471cb5f9), select **one** different-day bag, Racks 2 (Nov 21; Grid July 11, Random Nov 22), by catalogue only. This new source was named before its file contents or scores were opened; no replacement if it failed. The official TDoA family lists Tour on the Grid day; the chosen bag instead postdates development and differs in date from the exposed Random bag. NLOS is the catalogue's trajectory label, not a measured per-row LOS state. One site, not independent deployments.

The unchanged quantity to predict is x/y at the bracketed host-clock midpoint, in the publisher's lab coordinate frame. Primary loss is the sum of squared x/y errors. Replay an already-acquired single receiver packet, conditional on both packets' time eligibility. The newly proposed robust policy fails closed to fixed A because no independent old-side receipt binds new stratum masses, calibration displacement, or worst unsupported gain. This is a **no-switch** decision, not a positive certificate. Evaluate the independently frozen old Grid forecast router and other locked baselines separately, using only older Grid-model inputs to select. No live active reread.

| Full-source receipt | Count |
|---|---:|
| Processed RF rows / unique bag-tag-superframe keys | 56,172 / 11,747 |
| With both target anchors / passing same-frame logtime+channel bounds | 1,672 / 1,671 |
| Valid immediately older pair and action committed before truth | 1,451 |
| Scored with independent optical bracket / missing bracket | 1,449 / 2 |
| Independent held recordings | **1** |

This source actually had 21 receiver IDs and 82,805 distinct optical timestamps. The source card's 15 receivers/7,123 samples are not literal counts for this export. No duplicated same-tag/superframe/anchor allowed. All RF rows export channel 5; older and current pair gates and missingness exclusions exactly follow the pinned reader. Maximum scored inter-receiver host time spread was 17.488 ms; farther optical bracket endpoint max 19.981 ms; max displacement within an optical bracket 0.01351 m. Nominal timing is not calibrated transmit time. 10,075 source sender keys lack this exact pair; no performance is inferred for them. 113 full-source CIR strings fail the inherited length/hex audit; CIR was never decoded or used here. Unit is one trajectory, not 1,449 independent trials.

| Locked reader | Mean squared x/y error (m², literal software output) | Both absolute errors ≤1 m |
|---|---:|---:|
| Old-only | 4.9267×10¹⁴ | 152/1,449 |
| Fixed A (also the no-certificate default) | 3.4607×10¹⁴ | 151/1,449 |
| Fixed B (descriptive) | 5.1221×10¹⁴ | 152/1,449 |
| Frozen Grid forecast route | 5.1221×10¹⁴ | 149/1,449 |
| Choose the stronger old RX power | 6.1782×10¹⁴ | 150/1,449 |

The frozen Grid router chose B on 1,087 scored cases; 583 of those helped versus A and 504 hurt. Forecast ordering was correct on 788/1,449. Differences smaller than float64 accumulation precision at this extreme cannot be resolved by the rounded means; do not infer B and the router are equal per row. No rows were filtered after observing value ranges. Median **per-row** squared error for A/router (32.5585/33.5709 m²) is a **post-score descriptive diagnostic**, not a replacement endpoint, solution, or certification.

## What actually failed (post-score forensic check)

The published `rx_power` lexeme equals exactly the minimum signed 32-bit integer. The linked producer field dictionary lists RX power; it does **not establish here** what this particular token means or when hardware, firmware, exporter or subsequent processing produced it. Do not label it an officially verified missing-value marker. Treating every finite float as a usable calibrated measurement has a concrete counterexample at the downstream interface.

* Across A/B rows there were 18 exact literals in Racks 2 (A: 13, B: 5) and two in Grid (both B). **Grid development did include them.** One B literal appeared as current B in a fit case and as old B in the following fit case; the other did the same in calibration. None was in the purge. The published B pipeline has near-zero measured response to a one-unit change in B RX, whereas the A pipeline has ordinary nonzero slopes. The historical model is not refitted; this observation does not establish why its weights took those values.
* Nine disjoint scored cases contained the literal: two old A, one old B, two current A, four current B. The Grid router chose B in all nine. When only current A had the literal, the frozen router could not see that value at decision time; fixed A's terminal saw it and incurred about 7.65×10¹⁶ m² on each, while the B terminal did not. This is not evidence the action selector detected the current defect.
* On the two old-A cases neither current arm had the literal. The cached value participates in the older forecast **and** both terminal regressions. The Grid forecast assigns about −2.20×10⁸/+1.35×10⁷ m² improvement to A/B before the current read; A's terminal loses ≈1.74×10¹⁷ and B/the selected terminal ≈3.71×10¹⁷ m² **per case**. Combined router loss on those two: 7.4219×10¹⁷ m²; all other 1,447 router losses **summed**: 66,232.49 m². Scored optical x spans −17.084 to −0.145 m and y −1.301 to 2.340 m, so the extreme is not an optical target of that magnitude. The other five B-literal cases do not produce this kind of explosion.
* A future qualification should obtain an independent diagnostic-domain or status-bit contract for **each receiver and field**, apply the same validity decision to both old cache and new input, and define fail-closed output/coverage before a new untouched recording. The present test never retrains, cleans, estimates a replacement metric on a handpicked subset, or declares a new gate passed. It is an instance of the distinction between “a dated record arrived” and “it contains supported physical evidence,” not a host or end-to-end versioning experiment.

## Source and reproducibility

Publisher: [IWiNe dataset card, TDoA family](https://huggingface.co/datasets/iwine-ugent/uwb-positioning-datasets#uwb-cir-dataset-for-tdoa-correction-and-fingerprinting), [official Racks 2 share](https://cloud.ilabt.imec.be/index.php/s/FsRTtbfmwcfYWtA), [Coppens, Shahid & De Poorter, producer paper](https://arxiv.org/abs/2507.03523), [official Grid share](https://cloud.ilabt.imec.be/index.php/s/JbKiBfoLwqyqAxD). The target is the lab's independent Qualisys optical export, not an RF-inferred pseudo-label. No physical actuation, host-model inference, new mathematical theorem or Lean claim.

From separate checkouts, place the pinned predecessor `MODEL.json` and `replay.py` in BASE (at the exact commit above, path `research/q8_uwb_held_single_read`). Download only `processed.csv`, `gt.csv`, and `dataset_information.txt` from Racks 2 and Grid using official row-specific downloads. For each named bag rename the last file `info.txt`. Use layout `RAW/racks2/{processed.csv,gt.csv,info.txt}` and `RAW/grid/{processed.csv,gt.csv,info.txt}`. Racks 2 sizes 142,261,614 / 6,065,719 / 3,377 bytes. No public raw row or GPS/time trajectory is redistributed in this folder. Python 3.11+ / NumPy 2.3.5, single-threaded CPU:

```sh
bash replay.sh "$BASE" "$RAW" "$RAW/grid/processed.csv"
```

The code pins predecessor, all raw files, protocol and selector. `broker` produces old-only projection and a separate outcome vault; the selector's `lock` command accepts only previous readings/weights; `score` opens the Qualisys truth. This is an offline software boundary, not an adversarial cryptographic blind trial. Source bytes were downloaded and hashed but optical coordinates were first opened for scoring **after** the old-only decisions hash `f8f90ef9…` was recorded. `RESULTS.json` is the locked endpoint; `AUDIT.json` and `PATH_AUDIT.json` are retrospective explanations, and never feed the selector. The replay regenerates all three and checks byte equality. This folder references the preceding independent branches and does not require or modify main.
