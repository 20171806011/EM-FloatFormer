# BRAMS: can the detector find the optical neighborhood without being shown the time?

**Selected-file, timing-blind replay.** In this ten-event sample,
requiring two stations did not beat taking the strongest station.
At a training target of 48 off-reference triggers per hour, the
strongest-station scan found 7/10 optical neighborhoods with 38
off-reference triggers; coincidence found 4/10 with 42. But real
coincidence still beat deliberately time-shifted coincidence
(0/10 with 48). These are different conclusions: aligned stations
can provide shared evidence, without a two-station requirement
being a good hard gate in this archive.

Each cell is **number of matched optical neighborhoods / count of
off-reference triggers** on the held-out files. Training target is
a rate, not a test quota. The common off-reference exposure is
0.71014 hours across the ten disjoint dated archive intervals.

| Target off-reference rate, per hour | Humain only | Strongest station | Two aligned stations | Shifted coincidence |
|---:|---:|---:|---:|---:|
| 12 | 4 / 12 | 5 / 11 | 1 / 11 | 0 / 12 |
| 24 | 5 / 21 | 5 / 21 | 2 / 24 | 0 / 30 |
| 48 | 6 / 39 | 7 / 38 | 4 / 42 | 0 / 48 |
| 96 | 8 / 87 | 7 / 85 | 5 / 80 | 2 / 79 |
| 192 | 8 / 156 | 9 / 150 | 5 / 165 | 2 / 169 |
| 384 | 9 / 284 | 10 / 285 | 7 / 285 | 3 / 292 |

The broad pattern holds across the swept training targets.
At the highest listed target the strongest and coincidence
arms each produce 285 off-reference triggers, with 10 vs 7
neighborhood hits. This is a high review burden, not a deployable
detector. A hit means at least one trigger within ±2 s of the
first reported optical detection, not physical echo identification.

## What was hidden and what was not

- [Balis et al. Table 1](https://doi.org/10.1029/2025RS008305)
  selects ten published events with optical times. Reuse the 39 WAVs
  from the [pinned timing pilot](https://github.com/20171806011/EM-FloatFormer/tree/91925acd42a1de063383e5ae5256073826da9ac1/research/dec07_brams_timing).
  Unlike that pilot, the scan does not see the optical label. It
  runs across the common recording interval with a frozen prefix
  baseline; label times only enter scoring and leave-one-event-out
  threshold selection. All methods score the same intervals.
- The files were chosen because the selected optical meteors are
  nearby. Other meteors, noise and artifacts may all be off-reference
  candidates. The 2–4 s border is counted separately. None of these
  counts is a verified false-alarm rate, global recall or precision.
  Thresholds trained for a rate can give a different rate on the held
  event. Results are descriptive on correlated radio streams, not a
  population uncertainty claim.
- FFTs are 250 ms and centered on a 125 ms grid, and timestamp
  interpolation can consult a later marker. No causal detection latency
  is established. Triggers use a two-second refractory period. A
  prolonged above-threshold stretch can retrigger at the end of that
  period; this is an alert count, not one-to-one physical segmentation.
- Network arms read every available station; they are equal to one
  another in observation budget, not to Humain alone. The secondary
  cyclic-shift control is deliberately noncausal. A geometrically
  matched coincidence rule and a genuinely independent archive with
  event and background labels are separate tests. No new recorded RF,
  energy measurement, mathematical theorem or Lean claim.

## Reproduce

Fetch the WAVs through the pinned parent pilot's public data
script, and pass its directory (including data/, events.csv and
results.json) as the input root. WAV SHA-256 is checked against
that results.json. The source WAVs are not redistributed.

```sh
OPENBLAS_NUM_THREADS=1 python search_replay.py /path/to/dec07_brams_timing > rerun.json
cmp results.json rerun.json
```

Python 3.12 / NumPy 2.3.5. Two runs agreed byte-for-byte.
