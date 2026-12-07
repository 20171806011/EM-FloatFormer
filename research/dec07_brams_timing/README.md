# Radio-only timing check against optical meteors

**Result.** For ten selected CAMS meteors, 39 original BRAMS WAV files yielded ten same-event radio comparisons. A single fixed Humain receiver ranked the camera-aligned window above all six same-file offsets in nine of ten events. Searching the strongest response over all available stations also got nine; requiring a second station got eight. One optical event was ranked behind every offset by all three rules. This validates a reproducible instrument-reference **pilot**, not a blind meteor detector or a trajectory solver.

## Experiment

The case IDs and UTC times are from Table 1 of [Balis et al. (2025)](https://doi.org/10.1029/2025RS008305), which compares radio reconstructions with CAMS-BeNeLux optical data. That paper studied selected trajectories, five inherited from [Balis et al. (2023)](https://doi.org/10.1029/2023RS007697). We use only the optical timestamps for archive selection and scoring, not their velocities or geometries. UTC refers to the first optical detection; a radio specular point can occur at a different time.

The [locked pilot protocol](protocol.md), SHA-256 `265937e834d587b0b1f9649f21432581b5e0bb1d5bf79d746d0b225a6451585a`, was saved before computing the raw scores. We chose six distinct station locations by code, then used the 3–6 available at each timestamp, with no substitutions. The files came from the authors' public [PyBRAMS](https://doi.org/10.5281/zenodo.15174740) metadata endpoint and WAV URLs. Each file's BRAMS PPS chunk maps sample indices to UTC; the first and last PPS markers bracket the analyzed block. We inspect raw PCM, not screen images. The first preflight had inspected one representative PNG and WAV header.

For each station we form a local spectral-excess score on a 0.125 s grid using 0.25 s Hann windows and normalizing each frequency by its median over the 72 s block. The narrow band around the nominal beacon carrier is masked; the score is not physical signal-to-noise or calibrated power. Each station trace gets the same ±0.375 s max-pooling tolerance. The rules are the fixed Humain trace, the highest site score, and the second-highest site score at each grid time. Compare the optical-centered ±2 s window against six equal windows at ±8, ±16 and ±24 s. Increasingly loud bins are evidential features, not assigned echo identities. See the protocol for all parameters.

## Results

Numbers are how many of the six offsets each optical-aligned window strictly outranked. No ties.

| CAMS case | Stations | Humain only | Strongest station | Two-station |
|---:|---:|---:|---:|---:|
| 79 | 3 | 6 | 6 | 6 |
| 105 | 3 | 6 | 6 | 4 |
| 188 | 3 | 6 | 6 | 6 |
| 477 | 3 | 6 | 6 | 6 |
| 532 | 3 | 6 | 6 | 6 |
| 92 | 4 | 6 | 6 | 6 |
| 39 | 4 | 0 | 0 | 0 |
| 49 | 4 | 6 | 6 | 6 |
| 57 | 6 | 6 | 6 | 6 |
| 166 | 6 | 6 | 6 | 6 |

The two multistation rules have the same archive access. Two-station confirmation hurt case 105: the strongest-rule optical window was 13.92 score dB above the best offset, whereas the two-station score was 6.85 below. The strongest rule did increase the optical-vs-offset margin on cases 57 and 166 relative to Humain, without recovering an extra top-ranked case. Case 39 is a recorded failure of this station set/statistic; the original paper used other stations or a more specialized method and reported a reconstruction. This test does not dispute its event identification.

## Limits and next use

- A selected positive-only set and nearby offsets in the same radio recording cannot measure event recall or false alarms per hour. The offsets are not vetted negatives. The same event (or an unrelated return or interference) could contribute energy outside the chosen center. The six offsets share the same block; do not treat 60 rankings as independent.
- Humain was required for the older case selection, and its data happen to be available for all ten. It is not a neutral estimate of how a random receiver performs. The benchmark needs separately held-out times and receiver configurations.
- This verifies clock-aligned archive access and a coarse timing cue, not unique echo association, filter-delay correction, trajectory or velocity recovery. Camera timing is supplied up front for the windowing. To test where a genuinely limited reader should look next, withhold the extra receiver's waveform and archive-derived strength until after the action, and freeze the geometry criterion against a fixed equal-budget arm. The strongest score here is an all-receivers comparator, not a permissible one-read policy.
- No simultaneous hardware replay, energy or latency was measured. No new formal theorem is claimed.

## Reproduce

```sh
python3 fetch.py
OPENBLAS_NUM_THREADS=1 python3 replay.py > /tmp/brams-replay.json
cmp results.json /tmp/brams-replay.json
```

Tested with Python 3.12 and NumPy 2.3.5. Source-file SHA-256 values, the nominal rates and the PPS counts are in `results.json`. No radio recordings are redistributed. Raw data: Hervé Lamy, [Raw WAV data from the BRAMS network (v1)](https://doi.org/10.18758/X620TI37), Royal Belgian Institute for Space Aeronomy. Thanks to BIRA-IASB, the BRAMS operators and the CAMS-BeNeLux network; the [BRAMS data portal](https://distributions.aeronomie.be/f34cc848-646b-494b-b6e9-d8bcd67a3f9e) links its data acknowledgment instructions.
