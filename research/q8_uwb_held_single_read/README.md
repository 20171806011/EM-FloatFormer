# Q8: two real UWB anchors, one held read with an independent judge

**Source qualified for one offline test; the frozen selector did not beat the best fixed arm chosen in development.** The July-to-November held test has two passive receivers observing the same tag transmission, and an independent optical motion-capture target. The action selector sees only the older two-anchor summary. Each tested terminal is given the current diagnostics of one assigned anchor. This is **not** a live active measurement or waking up a dormant receiver. The stored alternative is known to the offline scorer only.

On 2,876 scored superframes in the held Random recording, route squared position error was **2.300435 m²**, against **2.292114 m²** for always A, fixed from Grid. The router was better than preserving the old answer (2.379246 m²) and selecting the higher old RX power (2.337810 m²). It correctly ordered 1,872 of 2,876 contemporaneous action pairs by usefulness; that 65.1% ordering accuracy did not imply improved average decision loss.

| Locked or descriptive comparison | x/y squared error sum (m²), mean | Both coordinates within 1 m |
|---|---:|---:|
| Old-only reader | 2.379246 | 1,605 / 2,876 |
| Always A, fixed using Grid | **2.292114** | **1,632 / 2,876** |
| Stronger old RX power | 2.337810 | 1,626 / 2,876 |
| Old-only forecast route | 2.300435 | 1,621 / 2,876 |
| Always B (descriptive) | 2.386116 | 1,600 / 2,876 |
| Fair coin (analytic expectation) | 2.339115 | 1,616 expected of 2,876 |
| Paired hindsight oracle (not deployable) | 2.223048 | — |

The route used A on 2,411 and B on 465 scored sender keys. On the 465 switches, it improved on fixed A 248 times and worsened it 217 times, but the worse outcomes cost more in aggregate. The predicted mean savings relative to no-read for A/B were +0.216386/+0.050356 m²; the observed savings were +0.087132/−0.006870 m². Predicted nonzero gain signs matched 1,817/2,876 for A and 1,421/2,876 for B. These are point descriptions of one held trajectory, not independent packet-level tests or evidence of cross-site generalization. The hand-audited field match validates the stored views for this guarded cohort; it does not establish that an unused arm would be available under a physically different allocation.

## Sources and data admission

Publisher sources: [Ghent imec-IDLab dataset directory](https://idlab.ugent.be/resources/uwb-positioning-datasets), [IWiNe data card and field dictionary](https://huggingface.co/datasets/iwine-ugent/uwb-positioning-datasets#uwb-cir-dataset-for-tdoa-correction-and-fingerprinting), [producer paper](https://arxiv.org/abs/2507.03523). The paper/card identify a Qualisys motion-capture target separate from RF and describe TDoA synchronized anchors. This replay uses ordinary diagnostic powers, not TDoA or interpreted raw IQ. The original per-row CIR fields were present and the hex shape was verified, not used for prediction. Catalogue's sample and anchor count do not match a literal count of every downloaded row/key for these specific shares; below, all denominators come from pinned files without inferring why the catalogue differs.

| Official share and publisher bag | RF rows | unique (tag,superframe) | anchor IDs | separate Qualisys timestamps |
|---|---:|---:|---:|---:|
| [Grid](https://cloud.ilabt.imec.be/index.php/s/JbKiBfoLwqyqAxD), 2023-07-11, `TDOA-app-1_GRID_LOS_2023_Jul_11_10_24_20_2023-07-11-08-26-09` | 58,974 | 7,697 | 8 | 74,616 |
| [Random](https://cloud.ilabt.imec.be/index.php/s/XAmg5spW2As3toD), 2023-11-22, `OKT23_FL2_E5CE-TDOA-app_ro_2023_Nov_22_11_38_10_2023-11-22-10-38-21` | 22,827 | 3,322 | 16 | 24,723 |

The transmitter key is scoped to bag, not reused across dates. Both exports have one tag code, no duplicate (tag,superframe,anchor), and each RF packet row contains 2,400 hexadecimal CIR characters. All 22,827 Random rows export channel 5; Grid's export does not carry that column. Random's maximum **unfiltered all-anchor** host timestamp spread in a sender key was about 2.944 s, despite the exact same key. Pairing records by host-time nearest neighbor would be unsafe. The guards use the shared transmission key first, then check host-time spread for the two chosen anchors. Neither equality of a bag-relative sender key nor closeness of the host timestamps is interpreted as a calibration of actual receivers' RF clocks.

Grid-only pair IDs: `0XE36B` (A), `0XE589` (B). Grid had 7,449 timing-qualified same-key pairs, then 7,213 complete older/current eligible pairs and 4,327 initial fit rows plus 2,876 later calibration rows (10 purged). Random went from 3,322 keys → 3,213 with both anchors on same key → 3,212 timing-qualified → 3,136 with a qualifying older pair and committed route (75 missing previous pair; 1 failed previous pair time/channel) → 2,876 with valid optical time bracket. No accepted row had missing new features; 260 prior commitments could not be scored against the specified instrument bracket and remain missing. Both the paired cohort and missing time conditions can select on state; gains for discarded frames are **not** counted or asserted.

Pair's Logtime separation median 0.96205 ms, max 19.4268 ms. Qualisys bracket's farther time stamp from the Logtime midpoint median 10.114425 ms, max 19.99875 ms. Maximum displacement between the two measured bracket endpoints 0.005404 m among retained rows; this verifies empirical stability on these recorded instrument brackets, not a bound on true on-air timing error or unobserved motion. [LOCK.md](LOCK.md) states complete eligibility and exact estimand.

## Reproduce without redistributing the recordings

In each public share select the specific files by their row actions; do not download whole directories, NUC.csv, processed_full.csv or other trajectories. Save the following files locally using the indicated names:

```
raw/
  grid/{processed.csv,gt.csv,info.txt}
  random/{processed.csv,gt.csv,info.txt}
```

Here `info.txt` is the publisher's `dataset_information.txt`. Grid's processed/GT files were 153,333,988/5,618,785 bytes. Random's were 57,883,069/1,876,279 bytes. The exact SHA-256 and source bag are embedded in [replay.py](replay.py). The Random anchor-map CSV was separately verified (576 bytes; SHA printed in source) but is unused in the replay. The published repository need not carry data, row-level forecast logs or positions.

Run `./replay.sh /path/to/raw` with Python 3 and NumPy 2.3.5. The development model [MODEL.json](MODEL.json), SHA tests for the old-only projections and forecasts, and [RESULTS.json](RESULTS.json) are checked byte-for-byte. Phase `prepare` is the offline broker: it reads both receivers to construct the sealed paired frame and produces a separate old-only record. Phase `commit` accepts only model + older record and does not open the vault or held optical ground truth. Phase `score` opens the sealed alternative and independent truth after checking those hashes, runs each terminal as a one-arm call, and logs discarded cases. This is a software interface/recorded commitment, not mutually distrustful parties or cryptographic isolation from the operator who holds both files. Before freezing the check, the held session had been inspected briefly for file schema and provenance, not previously benchmarked for this endpoint. No new mathematical claim beyond the data check, no host model, no experimental spend or deployment.

[PROVENANCE.json](PROVENANCE.json) records exact file receipts, both header lists, and all-anchor timestamp spread before gating. In Grid the RF header has `header.seq` and `header.frame_id`, but the latter is empty in this export and neither field is used as a cross-anchor sender identifier. Random's processed export omits both. `Logtime` is parsed as Unix-epoch seconds into integer nanoseconds for checks; the raw RF `ts` counters are not used. In both files optical `x,y,z` are in the publisher's lab coordinate frame, and the experiment compares just x/y in meters as exported; there is no external certification of coordinate re-registration across the dates. Both paths are catalogue-labelled LOS; per-link hard LOS was not independently confirmed. A change in the site or observation physics is not part of this split.
