# Does normalizing a matched score help find both pieces of evidence?

**Not on the four prespecified held-out nights.** At −18 dB digital injection level, absolute matched power located both windows and answered both questions in 68/96 worlds. Dividing by each candidate bin's median across its half scored 67/96. Dividing by neighboring-bin median power in the same tile sank to 48/96. The 2-byte cache, scoring rules, allowed search regions and physical waveform interventions were identical except for score normalization.

This is a held-out follow-up to [the first two-window pilot](https://github.com/20171806011/EM-FloatFormer/blob/b6a744d472e4cd343041d161a197e03740767034/research/dec08_brams_two_window_injection/README.md). Four different nights (2026 Aug 10, 11, 14, 15), six BRAMS stations each, 24 full archive files. All files and selection parameters are listed with SHA-256 in results.json. The waveform background is real, but the two target events are **digitally injected tones**, not natural meteor echoes. The detector is given two possible FFT-bin frequencies and each chronological half, not the true tile. No host inference or natural-event detection is tested.

## Design and result

The setup was fixed before inspecting these waveform files; see [PROTOCOL.md](PROTOCOL.md). Each encoder sees 64 nonoverlapping 1,024-sample tiles. The two winners (tile ID and candidate-bin bit in each half) use 12 bits stored in two bytes; the decoder sees only those bytes and the query index. Every file and gain has four counterfactual label pairs and eight directed single-window interventions. Off-window samples are exactly unchanged by these interventions. For a sham, the injected phases rotate and an unrelated tone is added in an unoccupied tile. The experiment verifies invariance of the entire selected cache under a common power gain (amplitude ×0.25 and ×3.375) in all 288 worlds and their shams. All three arms are expected to have this invariance; greater gain invariance is not an explanation for any measured differences.

| Injection / background RMS | Selector | Both labels and both evidence tiles / 96 | Strict directed revisions / 192 |
|---|---|---:|---:|
| −21 dB | Absolute | 42 | 70 |
| −21 dB | Cross-tile median | 44 | 70 |
| −21 dB | Sideband median | 37 | 66 |
| −18 dB (primary) | Absolute | 68 | 122 |
| −18 dB (primary) | Cross-tile median | 67 | 118 |
| −18 dB (primary) | Sideband median | 48 | 80 |
| −12 dB | Absolute | 96 | 192 |
| −12 dB | Cross-tile median | 94 | 186 |
| −12 dB | Sideband median | 87 | 166 |

At the primary setting cross-tile normalization won/tied/lost 1/21/2 by file on four-world success; the sideband version 1/14/9, and its totals were lower on each date (13 vs 19, 13 vs 16, 11 vs 16, 11 vs 17). Absolute power gave both labels correctly in **87/96** worlds; in **19** of those cases it pointed to at least one incorrect evidence tile. Giving it the true tiles raised joint label correctness to **88/96**, so the small gap in label accuracy (87 vs 88) hides the much larger difference in grounding. None of these are independent 96-world samples: there are 24 files clustered on four nights, six receivers per night, repeated worlds and gains. A strict edge credits an edit only if both labels and both evidence tiles are correct before and after the edit, so it is not independent of the joint counts.

Use the absolute matched score as the reference for this fixture. We do not claim median normalization never helps: it may help in different interference/noise regimes, with calibrated thresholds, or with genuinely time-varying gain. Our two normalized variants are ranking rules, not constant-false-alarm detectors; they always select a winner, and there is no pure-no-event alarm-rate estimate here. The observed decrease does not locate a causal mechanism in the denominator or the receiver.

## Reproduce

```sh
python -B fetch_sources.py
OPENBLAS_NUM_THREADS=1 python -B audit.py | cmp - results.json
```

Tested with Python 3.12 / NumPy 2.3.5. Use the [BRAMS BIRA-IASB archive](https://doi.org/10.18758/x620ti37), CC BY 4.0, exact downloader parameters in sources.py. No WAVs republished. This is an empirical comparison, no new mathematical or Lean claim.
