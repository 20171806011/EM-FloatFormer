# Q16: a small crossed receiver-view × obstacle split is already supported by DICHASUS

**Use the hallway dcxx subset, not another comparison of differently numbered ARENA2036 channels.** The [publisher's hallway catalogue](https://dichasus.github.io/datasets/data/dichasus-dcxx/) documents two fixed physical receive arrays in one 3.438 GHz, 50 MHz setup. It publishes both views together in each CSI record, with independently measured transmitter position tags. Four recordings repeat the same nominal T‑Rex route family in the lobby at 66 dB receive gain, twice open and twice with the north-west blocker. This yields a crossed **receiver view × controlled scene intervention** without conflating the intervention with the logged gain setting. It is not a crossed pair of receiver hardware models or unrelated sites.

## Four-file support map and held cell

| Documented scene | Whole fit file | Whole held file | Published points, fit / held |
|---|---|---|---:|
| Open lobby | dc41: North and South | dc42: North visible, South sealed for an open-control score | 3,282 / 3,308 |
| North-west blocker | dc31: North only; **South sealed** | dc32: North visible, South sealed for the unseen-combination score | 3,857 / 4,495 |

The train-visible cells are N×open, S×open, and N×blocker. South×blocker is unseen for all fitting, normalizers, and feature design, including the fitting parent dc31; only the scorer can open S from dc32. No data from either held file enter training or calibration. The independent open-repeat result separates failure on a repeated new file from failure on the crossed combination. Four files are the minimum for this particular plan with a fitting pass and a whole-file repeat in **each** setting. Published point counts and route descriptions establish separately named files and support, not precise coordinate retracing, verified clock/restart independence, or verified single-variable intervention. Use the [DaRUS release](https://doi.org/10.18419/darus-3831) and check actual position coverage, pairing, timing quality, and parent disjointness before scoring. Do not infer those from publication counts alone.

## An executable test that excludes the session-ID-only shortcut

For a first task, predict the ordering of two held South-window relative powers from the paired North-side observations; use the same physical power summary and frequency support in both scenes. Choose same-session pairs on a pre-specified schedule or by matched transmitter position support **without** using the hidden South power. Present both orders, with the same source-session, scene, receiver and question metadata each time, and no input-side rank hint. The sealed South records supply the true ordering. Treat near-ties by a frozen tolerance and report the excluded fraction. First restrict comparisons to adequate matched trajectory support; route names alone do not guarantee matched positions.

For a non-tied pair the two correct labels are A then B, or B then A. A deterministic predictor based only on the unchanged session/device/scene metadata necessarily emits the same choice both times: exactly one response is correct and **zero** pairs have both orders correct. This remains true if it derives the scene from the session code. The metadata script reproduces this negative-control sanity check with a synthetic label pair; the actual waveform score has not been run. Keep a held position-only predictor as a separate baseline: it can capture genuine geometry, and this control does not rule out position, timestamps or other row-dependent shortcuts if those are deliberately exposed. Strip unnecessary file IDs/time indices, and compare a record-shuffle arm with the same metadata. Report both single-order and strict both-order rates, counts per held file, optional numeric South prediction errors, and exclusions. Do not treat two orders or adjacent CSI traces as independent replicates.

The target is one **hidden receiver view** of the measured signal, not true propagation cause or an absolute calibrated phase truth. The publisher warns that inter-array phase/time corrections are less reliable than within-array corrections; use relative magnitude first. Identical advertised gain does not certify identical analogue receiver response. Data from the sealed cell are allowed only to adjudicate the held task, not to select a favorable magnitude representation, threshold, route subregion, or phase convention.

## What still needs acquisition

If “device” means a hardware chain independent of antenna position rather than a fixed North/South view, the catalogue does not document serial-identified receiver swaps. A small bench/field supplement would log two serial-identified chains jointly in each obstacle setting, with one mount assignment and its North/South swap, using the same TX schedule and independent calibration; repeat all four scene × mount combinations as separate held passes (eight passes total for this two-pass-per-cell design). Record mounting, clock/capture IDs, actual pose and repeats, and randomize obstacle/order independently of filenames. A stronger claim about a different building would require a distinct second site, not relabeling the blocker within this hallway.

## Reproduce the metadata-only support check

    python -B support.py --download | cmp - support-map.json
    # or with the audited publisher-page HTML already present:
    python -B support.py | cmp - support-map.json

The script retrieves **HTML documentation only**, no TFRecords or measurement files. It checks the pinned document hash, extracts four cardinalities, gain, route and intervention, verifies public declared record fields, and verifies which receive-view cells and whole files are sealed. The audited page hash is `2e85ce422bdccee2c3ababef53a296253ee33638132c31ed3f5cbf53f49cd9bb`. If the publisher's page changes, review the new metadata before replacing the pin. No RF acquisition, new empirical transfer score, model run, or hardware swap was performed.
