# Paired voltage audit: identical score differences can hide joint drift

**Scope:** synthetic CPU falsification only, no real measurements. No GPU, training, private data, tuning, reserved observations, or Colab units. This package leaves the frozen targets in the [original design](https://github.com/20171806011/EM-FloatFormer/blob/83e20cbf7efd1f1ae64e90532674d671cd24decc/research/lv5-reverse-frontier-dec14/01-continuous-frontier/PREREG.md) and [preflight scoring](https://github.com/20171806011/EM-FloatFormer/blob/6ba57aef63d462482773d26e76fed4d55084ce02/research/lv5-calibration-robustness-dec14/02-voltage-preflight/SCORING.md) unchanged. The subject is the fixed three-read density comparison, not an empirical test of a label transition, a radio receiver or an LLM.

## Finding

Two mechanisms separate three questions: did the second command behave as expected, did one controller outperform another, and did the individual channels remain stable?

* A defect confined to the feedback arm's third-command thresholds and a subinterval of truth left **all four branch counts unchanged** but decreased the paired mean from 0.128379 to 0.043096 bit. The separate calibration point screens still cleared because the defect was injected **only in the held-out synthetic course**. This is a failure of transport, not a statement that a stationary calibration scheme never works.
* In a different challenge, a shared third-read drift left **every paired score unchanged**, not just its mean. Both individual log scores fell by 0.136275 bit. All four branch checks and the computed contrast statistic still cleared. The errors increased by 21.045 percentage points from the first half to the second in both F and W. The drifted rows violate stationarity; their displayed confidence calculations are diagnostics, not coverage claims. Neither a correct contrast nor a calibration certificate for that contrast certifies the two absolute gains.

The fixed label and stream commitments were generated on one machine. These are procedural blind-order tests, not an independent external blind, and not a proposal to change a threshold after seeing data.

## Reproduce

Linux, CPython 3.12.16, standard library plus POSIX shell and coreutils. From this directory, allow approximately 0.5 GiB of temporary file space and a separate few hundred MiB of RAM. The command prints the new private scratch path and retains its synthetic ledgers there. No installation or network needed.

~~~sh
sh replay.sh
~~~

The replay checks the release manifest, regenerates the six journals with one deterministic seed, compares the pre-reveal receipt, reveals labels, independently recounts, runs 38 structural negative cases, and exercises the single-log CLI on a correct and an incorrect seal. Outputs and reproduction pins are in [expected/](expected/). A single generated journal can be evaluated as follows, substituting the printed scratch path for D and choosing a **new** output path:

~~~sh
python3 -B score.py "$D/journal/set02" \
  --seal 22a830acbc732d8e8747a4f58986b7cdbf4bfd1712e1ceb83a0743f6151dddf5 \
  --strata "$D/nominal-new.jsonl"
~~~

Exit 2 rejects a structural/integrity failure and emits **no partial scores**, even if it occurs late. Exit 0 means only that the complete declared journal could be scored, **not** that a model or an experiment passed. See `structural`, `crossover_point_screen`, `standard_screen`, `all_cp_inside`, `H.test`, `Y.test`, `N_exact_zero`, `drift`, and the individual gains. No overall empirical pass is emitted. The scorer accepts only the synthetic schema in [LOCK.md](LOCK.md). Do not feed it real data.

### Before generation and before reveal

[FREEZE.sha256](FREEZE.sha256) pins the schema lock, arithmetic, scorer and challenge generator before generation. Its SHA-256 is `c5e9038042b37bc4f2dea3cdca51a841042e3b73c3325e8e84d259308e83bd14`. The seed is SHA-256 of the concatenated LOCK.md, theory.py and score.py bytes, in this order. Its commitment is `26ea1b8bb5d745913ae7632242116c3cea669896ea1343aa13571c1837d5319c`. No seed search. The generator uses Python Random, fixed scenario definitions and common underlying draws across variants, **not six independent replications**.

1. `challenge.py create` prepares anonymous set01...set06; the label map digest is `b432523fbb85cb784d1766cdcbc0c9501d4b2d3a80cfaa5aadbc84378d9b848a`.
2. `measure` takes only those six file seals; it does not call the shuffle or load the label map. SHA-256 of [scored.json](expected/scored.json) before reveal was `a84e5e45f11083fb2b5ad40b8671eb490dc578d2c3fc3226f7623b1c5f7cb19b`.
3. `reveal` verifies that receipt, all six score receipts, the label and strata commitments, then produces [summary.json](expected/summary.json). The deterministic generator is public; commitments are rerunnable audit markers, not a trusted timestamp, proof of independent custody or a cryptographic hiding mechanism. The auxiliary guard, scalar tests and recount are not part of the decision rule.

## Denominators and outcome ledger

Each of six journals contains exactly 28,672 aligned plan/read/vault rows: 2,048 FWS calibration, 2,048 RX calibration, **16,384** paired FWS primary, **4,096** noisy RX, **4,096** noiseless diagnostic. FWS is feedback / wrong receipt / static; RX is rectangular / XOR. For a fixed configuration, paired arms share each held position. The 49,152 primary arm records are not independent observations. For calibration only, each measured coordinate has 1,024 distinct grid positions per old bin. Calibration dither counts are deliberately balanced to the nearest integer within each prefix and old bin. Thus this exercises the point-screen code, **not** iid calibration or its power; the resulting screen cannot certify ±0.01 with 95% precision. No held trial was conditioned on those counts.

| Synthetic set | Intervention | Calibration point / standard | Primary mean F−W (bits) | Computed EB lower | Rectangular−XOR EB lower | Diagnostic |
|---|---|---|---:|---:|---:|---|
| 02 | nominal | clear / clear | 0.128379 | 0.109847 | 0.767247 | numeric gates clear, no physical verdict |
| 06 | localized third-command error | clear / clear | 0.043096 | 0.020764 | 0.767247 | below 0.08 |
| 04 | time-varying common error | clear / clear | 0.128379 | 0.109847 | 0.767247 | nonstationary F3 and W3; no iid interpretation |
| 01 | reference covers entire known half | clear / clear | [−1.554952, 1.666866] | −1.606024 | 0.767247 | inconclusive, not a negative measured mean |
| 03 | calibration-only corruption | fail / fail | 0.128379 | 0.109847 | 0.767247 | four failed crossover cells, 8/1,024 reference mismatches in one bin |
| 05 | noisy R hardware-fault simulation | clear / clear | 0.128379 | 0.109847 | −0.093309 | control mean 0.003706, below 0.5 |

All six sets have the same diagnostic N: exactly 4,096 zero contrasts. The noisy-control nominal mean was 0.806248 bit. For every synthetic H set the four two-sided 99.5% Clopper–Pearson intervals (shown rounded **outward** to a grid of 10⁻⁶) were:

| Prefix | positives / first-response count | interval | required window |
|---|---:|---:|---:|
| F+ | 4088 / 8246 | [0.480246, 0.511271] | [0.47, 0.53] |
| F− | 4099 / 8138 | [0.488068, 0.519299] | [0.47, 0.53] |
| W+ | 5833 / 8246 | [0.693110, 0.721354] | [0.67, 0.75] |
| W− | 2375 / 8138 | [0.277780, 0.306189] | [0.25, 0.33] |

Individual branch containment and 95% score lower tests are separate. They are not a combined 98% confidence assertion. For the wide-meter scenario the entire compatible old bin is reported, with no narrowing by the scorer. In the calibration-failure scenario scoring all other synthetic records is only an audit demonstration; those numbers cannot rescue a failed calibration or justify starting an acquisition.

## Why the contrast misses shared change

The fixed model identity is D = B + C Z + K with Z = 1{W1 = W2}, B = log₂(158/273), C = log₂(194/79), and K the sum of chronological log-odds times (observed W error minus observed F error). A positive K **raises** D. The third-step weight is N = log₂(5/2). Both nominal adaptive third reads have conditional response probabilities 1/2 and the third command does not depend on its own reply.

In the local fixture the third comparator output is toggled with probability 1/4 only for the four F third-command values and x in [1/5,4/5). The third-command sets of F and W do not intersect. All dither tapes, earlier replies and positions match the nominal journal. Of 2,487 F3 raw toggles, 715 coincide with an existing dither flip. There are 2,487 − 2·715 = 1,057 additional effective F errors. K therefore changes by −1,057 N / 16,384 = −0.085283081 bit. W and static S gains are unchanged.

In the drift fixture a common third raw flip with probability 1/2 affects the two adaptive arms in the second half only, not S. Nominal third error indicators are equal across F,W because of paired dither. Toggling both keeps their difference zero **for every row** and leaves Z and earlier errors fixed, without requiring that the physical noiseless replies match. There were 4,045 toggles per arm, 1,178 coincident with dither, hence 1,689 extra effective errors per arm. Each absolute gain falls by 1,689 N / 16,384 = 0.136275424 bit. F: 0.632132 → 0.495857, W: 0.503753 → 0.367478; S stays 0.493261. Each adaptive third-stage error changes from 2,354/8,192 to 4,078/8,192 (delta 0.210449), including nominal random imbalance. The frozen descriptive threshold is 0.10, not a formal change-point test.

Thus even **the complete vector** of (Z and three signed differences) plus unchanged calibration and the four branches cannot distinguish this pair of paths. One anchored count such as F3 raw mismatch among the second 8,192 rows suffices to separate this specific pair (0 versus 4,045), while no function of the equal summaries does. This is a pair-specific separation, **not** a sufficiency theorem for arbitrary drift. Keep the single-arm error and gain logs, not just the contrast.

## Integrity, arithmetic, and remaining limits

* [score.py](score.py) requires the external expected book digest. Every book binds the complete three ordered streams and a **mandatory** canonical catalog.json; terminal density is a content-addressed reference to a full exact rational table, not a rounded density. Rows bind the plan, executed transcript, immutable arm-specific cache, old bit(s), unique hold/cluster/tape, dither commitment, independent-meter interval and raw response reconciliation. An invalid terminal reference is rejected rather than pretending its density can be scored. Logical ticks and visible-field whitelists catch declared contamination. No auto-join, dropping, clipping, weighting by survival, or retry.
* [theory.py](theory.py) reconstructs posterior medians and exact rational tables. All 768 paired transcript × cell identities are checked. Closed reference extrema are computed on shared truth cells, never two separately chosen truths. Integer binomial tails decide containment; floating-point approximations only seed a subsequently verified 10⁻⁶ display grid. Decimal `ln` at precision 65 has an absolute rounding error below 10⁻⁶⁰ on the restricted positive-integer arguments, so the implementation pads by that amount before rational interval calculations. Variance uses the smaller of two valid upper bounds, including the fixed center B + C/2, width 11.463090748674 bits (display), and a conservative integer-root correction. RX uses the same reasoning with width 3 log₂ 3 and midpoint log₂(16/3)/2. Strict numeric comparisons are made before display rounding.
* [recount.py](recount.py) does not import the scorer, generator or arithmetic module. It reconstructs all 64 tables from their command partitions, reconciles the paired errors and likelihoods per interval, recounts all 46 calibration cells and uses direct log-factorial sums as an independent display check. The nominal/drift hashes of per-ID (Z, three signed differences) are identical; see [recount.json](expected/recount.json). This is an alternate implementation, not an independent physical replication or a formal proof.
* [checks.py](checks.py) covers 4,992 joint endpoint/path combinations, 6,290 direct small integer binomial comparisons, a non-contained CP interval despite an in-window estimate, and a positive mean 0.093096 whose lower statistic 0.074249 does not clear. [guard.py](guard.py) tests [38 malformed inputs](expected/negative.json), including deliberately re-sealed ID and arm swaps, omissions, duplicate keys, stale densities, metering, missing calibration coverage, known leakage and noiseless impossibility. All 38 were rejected without partial scores, including a fault at N:0 after 24,576 valid units.
* A regenerated `setXX.strata.jsonl` has the columns listed in that score's `metrics.strata_columns`: measured old bit, true predicate, outer strip (−1 for RX), order, time block and branch threshold/prefix, with adjacent lower/upper counts for membership, effective errors, analog errors, dither and analog × dither. Non-present combinations are zero, not exclusions. Under uncertain truth a row may appear as possible in multiple cells; upper counts must not be summed as independent observations. Aggregate diagnostics do not rely on adding these upper counts. Full strata and raw rows are intentionally not shipped; regeneration checks strata hashes.
* No row checker proves that an instrument honored a hidden-information barrier, sampled independently, did not misreport a cluster or use a covert identifier, or covered a true value throughout a hold. IDs are unique declarations, not external physical provenance. Synthetic logical ticks are not authenticated wall clocks. The synthetic book is a corruption and contract test, not a hardware attestation. A real study would first need independent chain of custody, unclipped full-hold coverage, verified arm and dither isolation, and prospective stationarity and transport checks. This software expressly does not authorize acquisition or a hardware pass.
