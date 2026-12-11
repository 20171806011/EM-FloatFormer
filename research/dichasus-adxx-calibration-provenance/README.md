# ADxx offset-table transfer check before causal replay

This is the calibration follow-up to the [held-day intake](https://github.com/20171806011/EM-FloatFormer/commit/8dc2070fc57163d31876015773260d4e7716763b). It compares three publisher-supplied **estimates**, not measured drift, clock accuracy, or model performance. No raw CSI, held position values, or held scores were opened.

The [publisher catalogue](https://dichasus.github.io/datasets/data/dichasus-adxx/) describes fluctuating reference-channel offsets and provides a separate estimate for every file. We retrieved just the public [AD09](https://dichasus.github.io/datasets/data/dichasus-adxx/reftx-offsets-dichasus-ad09.json), [AD18](https://dichasus.github.io/datasets/data/dichasus-adxx/reftx-offsets-dichasus-ad18.json), and [AD19](https://dichasus.github.io/datasets/data/dichasus-adxx/reftx-offsets-dichasus-ad19.json) sidecars. Each contains only two length-64 vectors, carrier phase offset and sampling time offset, anchored to antenna 0. There is no fit time, evidence interval, or online-availability receipt in these three JSONs. The [official calibration tutorial](https://dichasus.github.io/tutorials/tutorial/calibration/) attributes its offsets to a line-of-sight estimation method, but does not provide a prefix-evidence receipt for these ADxx files. This does not prove future-data use; it means the causal arm cannot assume these held-file tables existed at the cutoff.

## A development-day table is not interchangeable with the held-day tables

Using the publisher tutorial's phase convention at indices 0, 512 and 1023, compare two correction tables by taking, for each antenna, the principal circular angle of the difference. Absolute values and maxima below are over 64 antennas. Index 1023 is a grid-index check of the correction formula, not a claim that this bin carries a usable pilot or score.

| Pair | Max timing difference (samples) | Median abs. timing difference | Max circular phase difference at 0 / 512 / 1023 (rad) |
|---|---:|---:|---:|
| AD09 → AD18 | 1.253786 | 0.326659 | 0.837826 / 3.030178 / 3.135716 |
| AD09 → AD19 | 1.235507 | 0.314301 | 0.966515 / 2.942956 / 3.125528 |
| AD18 → AD19 | 0.148811 | 0.034288 | 0.173438 / 0.510651 / 0.977241 |

Thus using one frozen AD09 table instead of the held estimates can differ by nearly π on the correction grid. Conversely, applying the distinct held-file tables may introduce evidence whose timing is unknown. Neither is a validated cross-day absolute-phase calibration. Keep **no phase sidecar** as the causal baseline, and add a separately labeled offline-offset ablation only if needed. An independent prefix-only calibration with timed provenance would support a new causal arm. This closes the provenance check for the existing sidecars, not the proposed replay.

A second direct ingest hazard: the publisher example sets default numeric values of zero for missing acquisition time and tachymeter interpolation age. A strict parser must require field presence; a default zero is neither timestamp evidence nor an exact instrument reading. Keep the interpolation age on the scorer side and do not upgrade a missing age to accepted truth.

## Reproduce without RF downloads

Read the three linked JSONs as AD09, AD18, AD19. For a given pair form `c = cpo_A - cpo_B` and `s = sto_A - sto_B` elementwise. Report `max(abs(s))`, `statistics.median(map(abs,s))` and, for the three named k, `max(abs(math.remainder(ci + math.tau*k*si/1024, math.tau)) for ci,si in zip(c,s))`. Compare `CPU.txt`; hashes are SHA-256 of the 128 big-endian binary64 values (cpo then sto), not source HTTP bytes. Independently repeated the calculation with JS circular wrapping and Python's remainder. No new theorem or Lean claim.
