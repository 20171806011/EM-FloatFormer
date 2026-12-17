# How long does a radio frequency reference stay useful?

**Finding.** In 471 paired high-prominence windows from the BRAMS archive, a fresh injected tone improves the measured beacon-frequency estimate relative to nominal and stale calibration, **under the locked 5 s local-clock convention**. But the gain is sensitive to how sample UTC markers are converted into hertz. On the nominal sample-rate axis, the 120 s old injected tone and the fresh tone give practically the **same** pooled error. Both statements matter: a benchmark can mistake timing-coordinate jitter for the expiration of physical memory.

## Target, budgets and coverage

We reuse the 39 pinned PCM WAV files from the [BRAMS timing pilot](https://github.com/20171806011/EM-FloatFormer/blob/91925acd42a1de063383e5ae5256073826da9ac1/research/dec07_brams_timing/README.md), but do not use CAMS timestamps or exploit the meteor peaks. The [BIRA-IASB archive description](https://distributions.aeronomie.be/f34cc848-646b-494b-b6e9-d8bcd67a3f9e) gives a continuous 49.970 MHz beacon and locally injected 49.9705 MHz reference before the receiver chain. A shared receiver offset should appear in both. The scorer's target is the strongest high-prominence peak in the designated beacon band, **not** an oscillator or Doppler frequency independently measured with a calibrated counter.

The [locked protocol](protocol.md) (SHA-256 `ec865329b5442a79acf35b8dc8bc6b98f5eca804631b9b2f28986383defaa07f`) fixes 5 s windows and 5/30/60/120 s ages, identical target windows for all. Segment endpoints are interpolated in the BRA2 index/UTC markers; frequency-axis sample rate comes from the resulting sample span. Some captures have subsecond markers, not integer-spaced GPS PPS pairs; the endpoint interpolation handles both. Predict the current beacon from (i) nominal frequency, (ii) one cached old calibrator value, (iii) one cached old beacon value, (iv) fresh calibrator only, or (v) fresh calibrator plus old cached beacon-minus-calibrator difference. At inference, the old and fresh calibration arms never see the current beacon peak. The budget is in retained numbers and spectral reads of this archive, not switched physical sensors or measured energy.

Of 1,131 candidate windows, 471 (41.6%) across 20 of 39 WAVs were eligible with both tones and all required earlier windows. This complete-case analysis is an **oracle coverage check**, not a deployable gate based on an unseen beacon. Humain contributes 290/471 across 10 files. Results are weak evidence for stations with few usable files; some other files have no prominent peak in the designated reference band. That is not proof that the hardware did not inject it.

## Primary results

Mean absolute beacon-frequency error in hertz, paired on the same windows:

| Age | Nominal | Old calibrator | Old beacon | Fresh calibrator | Fresh + old bias |
|---:|---:|---:|---:|---:|---:|
| 5 s | 3.736 | 1.147 | 0.792 | 0.653 | 0.514 |
| 30 s | 3.736 | 1.102 | 1.016 | 0.653 | 0.803 |
| 60 s | 3.736 | 1.118 | 1.276 | 0.653 | 1.058 |
| 120 s | 3.736 | 1.185 | 1.210 | 0.653 | 0.963 |

Under this convention, carrying a 5 s bias with a fresh read reduces the mean error, but carrying a 30 s or older bias increases it relative to the fresh read alone. The 120 s old and fresh calibrator 95th-percentile errors are 5.131 and 2.589 Hz. Humain alone is a caution: 120 s old calibrator 0.324 Hz vs fresh 0.318 Hz, already nearly tied.

## Sample-clock sensitivity

Keep the same windows, but form the spectrum in units of the hardware's nominal sample rate. This changes both the prediction and the measured frequency target; it is a sensitivity check, **not** a validated truth correction. Eligibility was unchanged. The 120 s old and fresh calibrator errors become 0.5266 and 0.5264 Hz pooled; the old bias plus fresh yields 0.7495 Hz. In Leuven's two files, the old/fresh comparison goes from 1.911/0.360 Hz to 0.0193/0.0193 Hz. The 5 s marker-derived rates there vary roughly ±2 parts per thousand at the middle 90% of segments, while each 280 s mean stays within 0.036 parts per thousand of nominal. Both clocks and estimator behaviour matter. This does not establish which timebase is traceably accurate.

**What the result changes:** a claim that calibration expires after a certain number of seconds should distinguish physical receiver drift from timestamp-to-sample conversion and tone confusion. First test with an independent time/frequency standard or a validated clock model; only then measure the benefit of a new probe on the intended physical target. No universal memory lifetime, phase recovery, meteor-trajectory inference, or energy advantage follows.

## Reproduce

Clone/download the pinned [parent pilot](https://github.com/20171806011/EM-FloatFormer/tree/91925acd42a1de063383e5ae5256073826da9ac1/research/dec07_brams_timing), then run its `python3 fetch.py` from that directory. The reference SHA values are read from its original results and asserted in this replay.

```sh
OPENBLAS_NUM_THREADS=1 python3 replay.py /path/to/parent > /tmp/reference.json
cmp results.json /tmp/reference.json
OPENBLAS_NUM_THREADS=1 python3 replay.py /path/to/parent --nominal-axis > /tmp/sensitivity.json
cmp sensitivity.json /tmp/sensitivity.json
python3 audit.py
```

Python 3.12, NumPy 2.3.5. Data attribution: Hervé Lamy, [Raw WAV data from the BRAMS network (v1)](https://doi.org/10.18758/X620TI37), Royal Belgian Institute for Space Aeronomy. No WAV data redistributed. This is an empirical replay with synthetic checks of the frequency estimator, not a new formal result.
