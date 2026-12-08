# GMN × BRAMS: co-availability is not physical co-observability

EM-FloatFormer, observation routing / independent ground truth (Q4, Q8, Q15). Historical block: 2026-08-12, 01:00–03:00 UTC. Geometry was computed without reading August radio amplitudes.

**Result.** 573 GMN optical trajectories have a Belgian participating camera in this block, including 366 labeled Perseids. For 479 of 573, neither of two metadata conventions predicts an interior specular point on the measured optical segment at any of six available receivers. Of the 94 trajectories with at least one eligible station under either convention, 42 have different eligible station sets and 20 give different outcomes for a shortest-path one-station policy, counting “do not read” as an outcome. Only 80 events have a receiver in the intersection of the two eligibility sets. This is a routing sensitivity to the recorded metadata, not a measurement of detector recall.

| Coordinate input | Any of six receivers | Gent | Hasselt | Humain | Leuven | Liège | Oudsbergen |
|---|---:|---:|---:|---:|---:|---:|---:|
| BRAMS location API | 85 | 27 | 36 | 34 | 31 | 33 | 36 |
| Station-specific 01:00 WAV BRA1 | 89 | 26 | 36 | 34 | 31 | 26 | 36 |

## What caused the discrepancy?

The 01:00 Gent and Liège WAV headers both identify the beacon as BEDOUR, but their coordinates place it **38.85 km** away from the BRAMS BEDOUR location API position. All other TX differences are under 275 m. Replacing only receiver coordinates changes none of the 573 eligibility sets; replacing only transmitter coordinates changes 42. This reproduces all 42 changes under the paired swap. Among the 171 links eligible under both, the median / 95th-percentile / maximum absolute change in predicted specular contact time is 0.84 / 116.11 / 239.46 ms. These are differences between predictions, not observed timing errors. The independently published [BRAMS Dourbes beacon page](https://brams.aeronomie.be/brams-network/dourbes-beacon) lists a position close to the API and Humain header positions. Both stations repeat the same coordinate representations at 01:30 and 02:30 UTC (four additional header prefixes in `header-recheck.json`). This does not establish the source of the discrepancy or its persistence outside this block.

**Implication.** Do not count every simultaneous optical event as a positive label for every RF receiver. Before asking a model to pick one receiver to read, verify the transmitter position and exclude rows that are not adjudicable from the finite optical interval and geometry. Keep an explicit “eligibility uncertain” outcome when metadata conflict. Shortest bistatic range is a control for action selection, not a calibrated received-power model.

## Method and limits

Use the GMN WGS84 locations/heights to form an Earth-centered, Earth-fixed chord between observed begin and end points. Treat BRAMS heights as ellipsoidal in both variants (site datum not independently checked). For each fixed transmitter/receiver pair, evaluate the derivative of the bistatic path length along the chord. A strict negative/positive sign pair at the observed endpoints brackets a minimum; bisection locates it. This uses the published specular-point method, not a new mathematical theorem; no new Lean claim is made. The near-contact time multiplies the fitted fractional chord coordinate by the observed duration, assuming constant speed. There is no extrapolation, propagation-delay correction, atmospheric attenuation, antenna gain, true echo identity, or horizon mask. Absent interior eligibility does not establish absent RF reflection. Finite trail extent, coverage, receiver settings, clock convention and association all limit interpretation.

Independent numerical validation: WGS84 axis checks, 1,024 seeded colocated-transceiver cases against the analytic projection (including reversal), one symmetric two-focus check with swapping the foci; two identical catalog replays. Transmitter/receiver swaps are a controlled sensitivity analysis, not newly fitted metadata.

## Reproduce the geometry

Python 3.12.16 and NumPy 2.3.5 were used. The input summary is regenerated upstream; replay deliberately stops if the bytes differ from the scored snapshot.

```sh
curl -fL 'https://globalmeteornetwork.org/data/traj_summary_data/daily/traj_summary_20260812_solrange_139.0-140.0.txt' -o catalog.txt
python -m unittest -v test_geometry.py
python geometry.py catalog.txt > rerun.json
cmp rerun.json geometry-results.json
```

Pinned catalog SHA-256: `ffe1c0af4241a6cbcfeb424d44a0e6cfb7f82541611596594cd8089c0913429c`. `coordinates.json` contains six station API coordinates and BRA1 coordinate triples from the 01:00 UTC WAVs, with prefix hashes. API location query: `https://brams.aeronomie.be/v1/location.php?location_code=BEHUMA` (substitute code); WAV query shape: `https://brams.aeronomie.be/downloader.php?type=wav&system=BEHUMA_SYS001&year=2026&month=08&day=12&hours=01&minutes=00`. Format layout follows [PyBRAMS](https://pypi.org/project/pybrams/), version 0.1.1.

Data attribution: [Global Meteor Network public data, CC BY 4.0](https://globalmeteornetwork.org/data/), [Vida et al., 2021](https://doi.org/10.1093/mnras/stab2008), and [GMN column definitions](https://globalmeteornetwork.org/data/media/GMN_orbit_data_columns.pdf). Radio metadata and recording credit: [BRAMS / BIRA-IASB, CC BY 4.0](https://doi.org/10.18758/x620ti37). Physical model: [Balis et al., 2023](https://doi.org/10.1029/2023RS007697). No waveforms or full optical catalog redistributed.

## Humain recording replay: time prior helps, fine retiming does not separate here

The strict protocol required stationary location fields. It failed at the header-only stage: the API site is fixed, but 24 of 25 Humain files had receiver coordinates different from the reference 01:00 header (up to 320.26 m discrepancy in the file fields, not surveyed antenna motion). The transmitter tuple was stable at Humain. Before inspecting any amplitude scores we recorded a separate frozen-coordinate replay rule in [protocol.md](protocol.md). On the scored events, substituting the corresponding clip receiver position leaves all 32 geometry eligibilities unchanged and moves the predicted time by at most 0.287 ms, much less than the 125 ms scoring grid.

Of 34 Humain candidates common to both geometry conventions, 32 had full in-file coverage at the target and all four offsets; the other two were too close to a five-minute file edge. Use each of the 32 trajectories as its own control (−12, −8, +8, +12 s). The target exceeded its median control in **26/32**, was the strict winner over all four in **15/32**, and improved the median paired contrast by **5.43 dB**. Against the simpler prior of the optical beginning instead of the specular time, the geometry score won **3/32**, lost **3/32**, tied **26/32**, and the median difference was **0 dB**. The nearby-window advantage alone would overstate what the geometric retiming added.

These are relative narrowband-power comparisons, not event IDs, precision/recall, or a held-out-RF-trigger result. Catalog-selected events may share clips or overlapping score windows, and controls may contain other echoes. Per-tone normalization uses the whole file, so this pilot is also not an online detection evaluation. The surviving experimental question is whether geometry can choose a better *receiver*, not whether applying a geometry correction makes this broad one-station time window sharper. That requires validating the Gent and Liège coordinates and scoring matched receiver alternatives on a new block.

Raw replays are intentionally kept at the data source. The manifest pins the 25 source URLs, of which 18 supply candidate-nearby waveform processing. File hashes for waveform scoring are in `audio-results.json`. Score order in each record is nominal, −8, −12, +8, +12 seconds. Two equivalent runs matched byte-for-byte.

```sh
python geometry.py catalog.txt --events events.json > rerun.json
python acquire.py wav manifest.json
python audio.py events.json wav coordinates.json catalog.txt > audio-rerun.json
cmp audio-rerun.json audio-results.json
```
