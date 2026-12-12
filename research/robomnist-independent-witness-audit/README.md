# RoboMNIST: four aligned registers, one unusable chronological split

**结论：这一次不能打分。** 官方示例里，两台 Wi-Fi 接收机和两台机械臂记录的 450 个时间戳逐项相同，但只凭导出表无法确认每份新观测实际何时采到、何时可用。更直接的障碍是动作分布：按预先固定的窗口，前段有 12 动、2 静，后段只有 2 动、12 静。哪怕把中间两个未评分窗口任意标成动或静，只要拟合与验证间至少隔一个完整窗口，就不存在两端都达到“至少 3 动、3 静”的时间切分。**没有拟合、没有无线预测分数，也没有据此否定无线感知能力。**

This is a **one-parent intake failure**, not a negative result about receiver performance. A second physical CSI module and a distinct mechanical record exist. Two different questions remain: can the witness be placed before the target with an acquisition-time guarantee, and does this recording contain the support needed to test the specified change question? The first is unverified. The second fails.

[Pre-read rules](LOCK.md) · [Exact result](RESULT.json) · [Git object IDs, hashes and comparison pins](SOURCES.json) · [CPU replay](audit.py)

## What was actually measured and opened

The [authors' paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC11846998/) describes three Raspberry Pi 4 Model B/Nexmon CSI receivers, an 80 MHz channel with 256 tones at nominal 30 Hz, and two Franka Emika Panda arms. It identifies a separate joint-angle and Cartesian end-effector trajectory record. See Methods, Synchronization and Data Records, Tables 2–3. The [authors' guide](https://github.com/SiamiLab/RoboMNIST/blob/70f5e6393acf6128a7ceb7afacf4463060626ca3/docs/guide.html) also describes recorded trajectories and distinguishes its aligned demonstration from subframe timing precision.

Only the official [one-repetition example](https://github.com/SiamiLab/RoboMNIST/tree/70f5e6393acf6128a7ceb7afacf4463060626ca3/examples/data) was used: Rp01, Ac6, Vhigh, Ar1, UNC187. The CSI and position JSONs together are **10,671,991 bytes**. Both were reconstructed or read directly from the pinned repository and checked against the published Git blob IDs and the recorded SHA-256 digests. The large CSI file was read in line ranges and joined before verification. No raw samples are redistributed. No video, audio, other trial, private source, new transmission, model or full archive was used. Module 3 is packaged in the same file but is not a scored or audited register here.

The target is specifically the displacement rate of the recorded arm-1 end effector between two named later rows. It is **not** inferred from Wi-Fi, the intended digit, or a detector flag. This is separate modality provenance as described by the publisher, not an independent survey of physical position, a certificate of raw servo feedback rather than any reconstruction, or truth for whether a particular radio echo occurred. The candidate witness is a later acquisition window on a different module, not a second calculation on the old module's samples. The two modules still have common experimental causes. Nothing here tests a hidden wiring swap or a fielded sensor.

## Locked test and stop decision

The [local rule](LOCK.md) was hashed before reading the two JSON payloads. It is not a third-party registration. All 450 rows are accounted for by 30 disjoint blocks of 15. Within each block, old module 1 uses rows 0–3, the proposed new module 2 witness uses 4–7, and robot 1 supplies the later target from rows 11 and 14. The matched stale control would use module 2 rows 0–3 with the same sample count and feature definition. Fit blocks 0–13 and evaluation blocks 16–29 lie within the **same parent**, with 14–15 discarded. They are not independent recording units.

A block is moving if the endpoint displacement rate is at least 0.02 m/s. This is a windowed chord rate, not instantaneous joint velocity or total path length. The check compares squared distances from the decimal data as exact rational numbers to the squared threshold times the actual interval squared. The moving/quiet test is for **support** of a potential continuous-target test, not a fitted binary classifier.

| Register | Prefix 14 | Suffix 14 | Decision |
|---|---:|---:|---|
| Robot 1, target | 12 moving / 2 quiet | 2 moving / 12 quiet | Both fail minimum 3 of each |
| Robot 2, matched inactive control | 0 moving / 14 quiet | 0 moving / 14 quiet | Pass |
| Fresh vs stale module 2 | Not fitted | Not scored | Stopped before feature/model comparison |

The maximum control rate was 0.002233 m/s after rounding. The primary roster has **14 moving and 14 quiet overall**. That pooled balance conceals failure on both chronological sides. Arm 1 has equal joint and position vectors on row pairs (196,197) and (260,261), at distinct stamps. Neither pair is a target endpoint. Repetition alone does not identify whether a capture was reused.

**Post-gate explanation, not an alternate experiment.** The prefix moving bits are `00111111111111`; the suffix bits are `11000000000000`. Any prefix with three quiet blocks must include block 14 or later, even if the first discarded block is quiet. With at least one full block gap the suffix then starts no earlier than 16, leaving at most two moving blocks. This holds independent of both discarded labels. The CPU replay also checks all four hypothetical assignments and all 406 pairs of distinct interior boundaries (1,624 combinations), finding zero qualifying splits. No guard label was needed, no alternate scoring window was chosen. This impossibility is for the fixed block grid, target and threshold, not all possible tasks or other repetitions.

## Clock and lineage audit

* M1 and M2 each have 450 distinct finite nonzero complex CSI rows of length 256. Both arm position traces have the required 450 three-vectors.
* All four timestamp vectors match exactly, from 0 to 14,966,546,869 ns, including **447 distinct step lengths in 449 steps**. The step range is 32,835,823–33,991,972 ns. This establishes shared exported coordinates, not four independently measured clock residuals. The stamps are repetition-relative, not an absolute capture-time ledger.
* The old-to-witness gap is 33.208212–33.609725 ms and the witness-to-target gap is 133.099771–133.512782 ms on the **exported** rows. The numerical timing gate passes.
* The [CSI collector](https://github.com/SiamiLab/RoboMNIST/blob/70f5e6393acf6128a7ceb7afacf4463060626ca3/monitor/src/pack_wifi/pack_wifi/csi_node.py#L37-L104) records a monitor time after receipt, retains packets on callbacks and writes a collector file. The [heartbeat publisher](https://github.com/SiamiLab/RoboMNIST/blob/70f5e6393acf6128a7ceb7afacf4463060626ca3/monitor/src/pack_wifi/pack_wifi/heartbeat_node.py#L47-L63) schedules those callbacks. The paper discusses both local capture and coordinated monitor timestamps and checks cross-module signal alignment. Neither correlation nor this example's released JSON fields identify the source packet, its own and the robot's capture-to-export offsets, the export's interpolation dependencies, or a causal availability bound for each row. These code paths do not establish the exact export version used in this trial. Zero exported skew therefore proves neither zero physical skew nor copying.

For example, let the actual first target and last witness capture times be the respective exported times minus offsets $d_Y,d_W$. A sufficient uniform condition to preserve the locked 60 ms gap would be $d_Y-d_W\le73.099771$ ms. This follows by subtraction from the minimum exported gap, **not** from any measured latency. A separate old-to-witness ordering bound and a read-availability record would still be needed. The physical/prospective gate is unverified even if more balanced labels were available.

**What would change the decision:** separate complete repetitions with recurring motion and quiet support on both sides of an independently locked split; per-stream capture identifiers linked to the exported rows and a bounded clock/transport and availability ledger. Another timestamp column derived from the same export would not close either gap.

## Comparison and provenance

The [DCxx crossed-support split](https://github.com/20171806011/EM-FloatFormer/blob/cf6352b20dd85a16937ecffc9d643fd1aba3ea24/research/dec09_q16_dcxx_crossed_split/README.md) and [held excerpts](https://github.com/20171806011/EM-FloatFormer/blob/29e5e77ce5ff500fe58c42d3c88109d29b798480/research/dec09_q16_dcxx_held_excerpts/README.md) test one receiver view against another across scene conditions. The [CF cube](https://github.com/20171806011/EM-FloatFormer/blob/e33e4624b92c21510dd051e07df0d5fce6c5bb49/research/dec10_q16_cf_cube/README.md) hides another receiver quantity, and [CF prescoring](https://github.com/20171806011/EM-FloatFormer/blob/09590e67fae0476d3f1354d01ee69c35ade50397/research/dec10_q8_cf_prescore/README.md) uses an independent transmitter-position referee. None of those particular recordings is reused here.

The [ADxx provenance audit](https://github.com/20171806011/EM-FloatFormer/blob/eee374fc0f82f463b194f2efcf2aed99f447345b/research/dichasus-adxx-calibration-provenance/README.md) separates a supplied correction from a causal estimate; [Q7](https://github.com/20171806011/EM-FloatFormer/blob/91769b208d3d0fba92f522429f42026084eb221e/research/dec09_q7_reference_provenance/README.md) and [M8](https://github.com/20171806011/EM-FloatFormer/blob/3ef5400b12d721094364edd146a003c9f1619509/research/dec09_m8_lifetime_intervention/README.md) separate calculation, lineage and acquisition. [Q15](https://github.com/20171806011/EM-FloatFormer/blob/d2f383e40fcc1486d27f2c4b47b3ab95c5413f59/research/dec09_q15_natural_truth/README.md) warns that independent event times do not label RF echoes. Here the target is deliberately mechanical and separate from RF; it is the support of a prospective transition test that fails. [LuViRA](https://github.com/20171806011/EM-FloatFormer/blob/d21d0cff8771d4a34ba6a1aaa2ed1bc68069397f/research/luvira-crop-clock-audit/README.md) instead tested crop-time leakage. Additional compared records are pinned in `SOURCES.json`. This is a new condition relative to that scoped review, not a literature-priority claim.

## Reproduce

Python 3.12 standard library. Run `python3 verify.py` for file integrity and an independent offline summary/order check. To recompute from source, run either:

```sh
python3 audit.py --fetch --verify
python3 audit.py --input-dir /path/to/example/files --verify
```

The first command requires network access to the authors' two pinned raw GitHub files. It reads these into memory, does not save or upload them, and rejects mismatched bytes. The second accepts publisher basenames or `csi.json` and `pos.json` in a local directory. This study was replayed using the **local** option on the two verified GitHub objects. Omitting `--verify` prints the derived JSON. No predictors are implemented or executed beyond the gate: the frozen source pair fails eligibility. No Lean proof or learned-model result is claimed.
