# Does geometry buy a better one-read station choice?
    
EM-FloatFormer Q4/Q8/Q15, on a holdout night. Compare two budget-matched policies at the **same optical time**: one ~1.25 s RF read (nine 0.25 s FFT frames centered within ±0.5 s) at a geometry-chosen receiver or at fixed Humain. An event trajectory is known first from independent optical cameras; the radio sample itself does not select the receiver. This evaluates observation routing with an optical prior, not discovery of events from radio alone.

## Data and frozen choice

Use 2026-08-13 00:00–02:00 UTC, disjoint from the previous 2026-08-12 radio evaluation. The same published GMN solar-longitude file spans both nights. Include all 998 optical trajectories with a Belgian participating camera during the new two-hour block. Focuses are the Dourbes transmitter and one of six BRAMS stations. Compute the path derivative on the optical segment as in the [prior replay](https://github.com/20171806011/EM-FloatFormer/blob/d16cbd411958989b3b36ff3604a44574bb203e80/research/dec08_gmn_brams_geometry/README.md). This is an empirical application of existing geometry, not a new formal theorem or Lean verification.

Require an interior specular point in both of two fixed coordinate conventions: the location API and the 01:00 UTC August 12 per-station WAV headers. Select among these stations by shortest nominal path in the API coordinates. The two-model intersection handles the particular metadata disagreement without calling either input a calibrated error bar. Shortest path is a heuristic; no antenna pattern, plasma physics, or amplitude model is used. Known source station metadata and a 30 s pre-event baseline are available to both policies. Offline adjudication scored the union of their reads and within-station time shams, not extra reads available to the routing rule.

The API alone identifies at least one candidate at 124 events; the intersection identifies 120, with 878 abstentions. The nominal API-only policy and the intersection policy differ in 12 decisions, including any change to abstain. 101 of the 120 intersection-eligible trajectories had valid metadata coverage for both geometry and fixed reads under the predeclared margins; 85 of those had different station choices. These are optical coverage counts, not estimates of radio recall. All selections precede amplitude access. See [frozen protocol](protocol.md).

## Result

Every one of the 101 paired offers passed the waveform clock-span check. 16 selected Humain itself and necessarily tied. With the same onset and same read footprint, the geometry policy improved the median paired local-time contrast by **2.51 dB** across all 101. Where it actually switched station (85 episodes), it improved this contrast in **58**, worsened it in **27**, and the median paired gain was **4.25 dB**. The local-time contrast subtracts the mean of the same station's target-shaped windows at ±8 s. Target score before the sham correction is reported separately because receivers can have different score backgrounds.

| Scope | Pairs | Contrast gain median (dB) | Wins / ties / losses | Target score gain median (dB) |
|---|---:|---:|---:|---:|
| All paired | 101 | +2.51 | 58 / 16 / 27 | +4.33 |
| Changed station | 85 | +4.25 | 58 / 0 / 27 | +6.08 |
| Changed; both stations eligible in both conventions | 16 | +2.33 | 9 / 0 / 7 | +4.40 |
| Changed; fixed station not certified in both | 69 | +5.17 | 49 / 0 / 20 | +6.50 |

The cleanest practical gain came from leaving a station for which this eligibility test did not support a read. The experiment is small where both candidate stations are viable; it does not establish shortest path as the best way to rank viable stations. Only five fully scored cases differed between the nominal and intersection routes: nominal won three on contrast and lost two. Do not infer a beneficial effect from the added robustness rule specifically.

The separate metadata discrepancy replicated: all 13 acquired Gent headers and all 9 Liège headers assign the same transmitter tuple about 38.85 km from the BRAMS API transmitter point. This is provenance evidence, not confirmed cause (for example, it is not proof of relocation). The four other receivers' recorded transmitters lie within 275 m of the API point in all of the scored files.

Interpretation: geometry-driven routing beat this prespecified fixed receiver on one held-out night, on the paired subset with viable geometry and compatible file windows. The two-hour block contains overlapping RF windows and shared clip normalization. We have not shown repeatability across nights, a better result than the best fixed receiver, uniqueness of echoes, detection precision/recall, or an operational improvement if skipped cases count against the policy. The larger universe and the 878 abstentions remain visible in the denominator; they were not scored as wins. Scores are relative per-receiver spectral contrasts, not physical calibrated signal power.

## Reproduction

Python 3.12.16 and NumPy 2.3.5. The same pinned catalog SHA-256 is enforced by the selector. Radio archive files are public source recordings and vendored only as URL/time metadata and digests, not WAV payloads.

```sh
curl -fL 'https://globalmeteornetwork.org/data/traj_summary_data/daily/traj_summary_20260812_solrange_139.0-140.0.txt' -o catalog.txt
python select_routes.py catalog.txt  # writes routes-local.json and manifest.json
python fetch.py
python score.py > rerun.json
cmp rerun.json results.json
```

`meta-packed.json` pins 150 public archive metadata rows: 25 per station from the BRAMS file API. The unpacked required fields were checked byte-for-field against the original URL/name/time metadata, and the complete pre-amplitude routes were regenerated and matched. Recordings are fetched only for the frozen paired sample. `frozen.txt` preserves the original pre-amplitude hashes of the protocol, route choices, and full API-field selected manifest; the replay emits a reduced-column manifest with identical URLs/time fields. `trace.json` gives full hashes and parsed site coordinates of all scored source files.

Data credit: [GMN, CC BY 4.0](https://globalmeteornetwork.org/data/), [Vida et al. 2021](https://doi.org/10.1093/mnras/stab2008), and [GMN column definitions](https://globalmeteornetwork.org/data/media/GMN_orbit_data_columns.pdf). BRAMS credit: [BIRA-IASB WAV archive, CC BY 4.0](https://doi.org/10.18758/x620ti37). Geometry reference: [Balis et al. 2023](https://doi.org/10.1029/2023RS007697).
