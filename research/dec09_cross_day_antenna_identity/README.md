# Q16: antenna numbers are local labels, not physical receiver identities

**Result from source metadata.** In DICHASUS ARENA2036, the published grids support a physical antenna-slot join across a genuinely separate acquisition day. Joining the tensors by their integer channel number does not implement that join. It can even expose the supposedly held-out view in visible features. This is a deterministic audit of the instrument's published assignment tables, not a measured transfer error.

| Source → target dataset | Common physical slots A/B/C/D | Same slot if the target numerical ID is reused in source | Wrong source array by that naive join |
|---|---:|---:|---:|
| Day 1 cf0x rev2 → Day 2 cf12 (Part 1) | 8/5/6/5 | 0/24 | 17/24 |
| Day 1 cf0x rev2 → Day 2 cf13 (Part 2) | 8/5/5/3 | 0/21 | 16/21 |
| Day 2 cf12 → Day 2 cf13 (same published geometry) | 8/5/5/3 | 2/21 | 15/21 |

Specifically, take cf13's 18 A/B/C channel IDs and naively read the same indices in cf12. Five cf12 D-array antennas are read, including **all three** physical antennas defining the correct common-slot D target (cf12 channels 6, 12, 17). For Day 1 to cf13, that mistake reads five Day 1 D-array antennas, including one of the three common D target slots (Day 1 channel 17). This shows a structural held-view leakage path, not that any previously published fit used it. Numerical equality does not rescue the design even when day and geometry are held fixed.

## What alignment does and doesn't buy

- Use **(published physical array, row, column)**. The two Part 1/2 official pages give identical array centers, directions and 0.118 m pitch. The Day 1 page gives the same values to its printed precision (rounded coordinates/orientations). The pairing is geometric; those published rows alone cannot certify identical analogue chain, absolute gain, cable response, or phase.
- Carrier is listed as 1.272 GHz for both days with 1024 subcarriers, but the published signal bandwidth is 50.056 MHz on Day 1 versus 50.000 MHz on Day 2. Do not assume bins have identical physical frequencies. For a first experiment use the same documented geometric support and explicitly relative broadband CSI power; for a strict frequency-domain experiment, verify per-run physical frequency mapping and common passband. The Day 1 reference offsets are described as time-varying and estimated per file; the Day 2 estimates are only best effort across widely separated arrays. No calibrated dBm or absolute phase conclusion follows.
- A genuinely held-out day is feasible **by documented design**: fit cf02 (Day 1), test cf03 (separate path, same day) and cf13 (different day and path), as locked in PROTOCOL.md. In this check the publisher downloads returned HTTP 503 even for 1 KiB range requests, so **no held-out power scores** were obtained. No cf12 frames were reread. The separate-day error would conflate path and day, and all recordings are at one site.
- The historical 0d5x paired-array, spectral and phase-closure replays used a different geometry. The most recent cf12-only held-array replay can establish chronological holdout within one run, not acquisition-day transfer.

## Reproduce the metadata audit

    python -B antenna_slots.py | cmp - slots.json

The script checks every map is a one-to-one enumeration of that release's recorded channels, forms the retained-slot intersection, and emits the physical mapping and result of the naive join for each slot. The documented 2×4 grids are transcribed row-major; numbering in the official tables is zero-based, while the report's physical slot suffix is 1–8. The acquisition-day test protocol is separate from this completed arithmetic audit.

Sources: Florian Euchner and Marc Gauger (2022), DICHASUS and DaRUS, [Day 1 geometry, mapping, frequency, and offset caveats](https://dichasus.github.io/datasets/data/dichasus-cf0x/) ([DOI](https://doi.org/10.18419/darus-2854)); [Day 2 Part 1](https://dichasus.github.io/datasets/data/dichasus-cf1x-part1/) ([DOI](https://doi.org/10.18419/darus-3150)); [Day 2 Part 2](https://dichasus.github.io/datasets/data/dichasus-cf1x-part2/) ([DOI](https://doi.org/10.18419/darus-3151)).
