# Local evidence audit on real BRAMS backgrounds

**At −18 dB injection-to-background RMS ratio, a fixed 2-byte reader answered both late questions correctly in 37/48 worlds, but also found both pieces of evidence in only 32/48.** In the five missing cases, at least one correct label came from a wrong tile. Given the two true tile locations, the same score answered both correctly in 46/48. At −12 dB and each louder tested point, the blind reader passed all 48 worlds and 96 directed edits.

This is a small empirical control for [Q12/Q13](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/docs/OPEN_QUESTIONS.md) following the [synthetic IQ sanity check](https://github.com/20171806011/EM-FloatFormer/blob/1044287e251ca1135370daacd7026fb40a2db6f1/research/dec08_two_window_counterfactual/README.md). Twelve archive files, six BRAMS stations on each of two nights, provide real receiver backgrounds. Controlled events are **digital audio tone injections** and not recordings of natural events. The reader knows the two candidate frequencies and search regions in advance, not the event locations or the query. No language model was run.

## Frozen design

See [protocol.md](protocol.md). It was written before running the measurement. At 01:05 UTC on each of Aug 12 and Aug 13, 2026, take one file per station. Use the same first eligible 64-tile interval in each calendar file, with no background-quality selection. Each tile has 1,024 samples. Inject one tapered tone in one hidden tile in each chronological half. Its label is bin 193 or 211; frequency in Hz is bin × sample rate / 1,024. Draw the tile and phase from a stable SHA-256 seeded PCG64 generator keyed by day and station. The dB value is 20 log10(injected tone RMS in its tile / raw background RMS over the whole excerpt), not a spectral-bin SNR. Input PCM is mapped to float without requantizing after addition.

Within a file and gain, test all four original label pairs. Compare the same absolute two-frequency DFT score with known tiles and with 32 candidate tiles per half. The blind encoder packs both winning tile indices and two frequency bits into 12 bits stored in two bytes **before** either question. The reader sees only those bytes and a query index. Strict directed edits require both labels and both tile positions to be correct before and after a single supported intervention. The injection intervals are verified by an exact sample-difference mask; changing either label alters no samples outside its tile. A sham rotates both injected tone phases by a quarter cycle and adds a tapered bin-232 distractor to the first unoccupied tile; it preserves the label and location of the two target injections. This is a combined nuisance intervention, not separate attribution of effects to phase versus distractor.

| dB | Blind: both labels / 48 | Blind: both labels and locations / 48 | Given tiles: both labels / 48 | Blind: strict edges / 96 | Blind: correct plus sham-stable / 48 |
|---:|---:|---:|---:|---:|---:|
| −18 | 37 | 32 | 46 | 54 | 25 |
| −12 | 48 | 48 | 48 | 96 | 48 |
| −6 | 48 | 48 | 48 | 96 | 48 |
| 0 | 48 | 48 | 48 | 96 | 48 |
| +6 | 48 | 48 | 48 | 96 | 48 |

At −18 dB blind both labels and locations passed 16/24 on each date; strict edges were 28/48 and 26/48, respectively. The four worlds within a recording, repeat gain settings, and paired edges share data and are not independent. The six stations on one night may share interference or propagation. This is a contrast on the chosen archive backgrounds and tone family, **not** a population accuracy or SNR threshold. The real-audio paired conditions distinguish two practical failure modes: losing a correct label despite being shown the event, and retrieving the wrong event while giving a plausible label. The matched receiver is a control, not evidence of broad RF understanding or support for open-set localization.

## Reproduce

```sh
python -B fetch_sources.py
OPENBLAS_NUM_THREADS=1 python -B audit.py | cmp - results.json
```

Python 3.12 and NumPy 2.3.5 were used. The exact WAV hashes and per-file outcomes are included in results.json. Audio is not republished. Source: [BRAMS BIRA-IASB WAV archive, CC BY 4.0](https://doi.org/10.18758/x620ti37), actual downloader parameters in sources.py. All 12 files passed RIFF and PCM validation. The results are empirical; no new mathematical theorem or Lean verification is claimed.
