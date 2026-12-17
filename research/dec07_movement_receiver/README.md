# One adaptive follow-up did not transfer across RSS environments

**Finding.** On 279 real radio trajectories from three held-out office settings, a learned one-follow-up receiver selector got 162 right. That was five more than a narrowly defined trained fixed route, but fewer than the predeclared broader fixed route (170), uniform choice among the same candidates (164 expected), and the first receiver alone (163). Small apparent wins over one fixed route were not enough to establish that the first view was selecting more useful evidence.

## What was visible and when

The task is to predict whether a prescribed trajectory leads to a room change. The [MovementAAL archive and data documentation](https://doi.org/10.24432/C5761H) by Bacciu, Barsocchi, Chessa, Gallicchio and Micheli provide aligned normalized RSS from four anchors at 8 Hz, trajectory-level labels and three office settings. The records were collected for [their original study](https://doi.org/10.1007/s00521-013-1364-4). This is a new budget-matched replay of the archive, not a replication of the source paper's classifier or score.

The [protocol](protocol.md) was hashed before opening the outcomes. Keep 279 of 314 traces with at least 24 samples. First see 16 samples from receiver 1, then select just one of receivers 2, 3 and 4 and see that receiver's next eight samples. Only the first block is available when deciding. The same first-block and selected second-block features enter every primary classifier. No full-trace duration or path ID enters the model. For each outer split, two other settings supply candidate-model training and nested out-of-setting routing labels, one set of predictions in each direction. All selectors and classifiers are frozen for the held-out setting. Normalization in the replay is train-fold only, but the **source archive is already normalized per anchor over its traces**, so this is not a claim of clean calibration on raw data or a live device.

Fixed (same first receiver) chooses one of the three candidate second receivers using nested training correctness. The broader fixed comparator can independently pick **both** receivers, including retaining the first receiver, using the same training-only rule and 16+8 budget. First-only uses 16 samples. Uniform random and matched-count permutation are exact expected scores on the fixed counterfactual outcomes, not cherry-picked random seeds. The hindsight oracle sees all three candidate correctness values per trajectory and is not attainable at the stated budget.

## Held-out results

Correct trajectories, except the two expectation columns:

| Setting | Eligible | First only | Fixed (same first) | Adaptive | Uniform | Permuted choices, same counts | Broader fixed | Hindsight oracle |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 69 | 44 | 44 | 44 | 44 | 44.00 | 44 | 46 |
| 2 | 106 | 65 | 57 | 59 | 59 | 58.53 | 62 | 71 |
| 3 | 104 | 54 | 56 | 59 | 61 | 57.86 | 64 | 87 |
| Pooled (descriptive) | 279 | 163 | 157 | 162 | 164 | 160.38 | 170 | 204 |

Against the same-first fixed route, the adaptive rule flips eight errors to correct and three correct decisions to error. But in setting 1 it never changes its receiver; in setting 2 the first block alone wins; and in setting 3 a receiver chosen in hindsight reaches 72 with the **same first receiver**, versus 59 adaptive (the run's training-only fixed rule picked a different receiver). In this test the context-sensitive part is worth only 1.62 correct trajectories relative to permuting the same choices within setting; this comparison does not estimate effects of a real hardware intervention. The ideal per-trajectory selector has 42 more correct answers than the learned rule, so lack of candidate diversity is not the explanation for the entire gap.

**Interpretation.** The finite switch result showed why standalone accuracy cannot rule out a useful context read. This replay tests a distinct question: can that use be learned from two settings and carried to the third? Not with this simple policy and the broader fixed baseline. The practical test is not just adaptive vs the one training winner: it should include a strong equal-budget fixed pair, a first-read-only arm, and a matched-count context shuffle to separate the value of deciding from the value of changing receiver frequencies.

There are only three setting groups, with repeated trajectories and 35 ineligible trajectories all in setting 1; no inference over independent sites or comparison to the full benchmark is claimed. These are author-supplied route labels, not new independently instrumented outcomes. Timestamp order is enforced by index, not independently synchronized raw packets. Offline replay reads the archive for all counterfactual arms; only the policy's available data are masked. No physical receiver switching, inference energy, absolute RSS calibration or measured latency.

## Reproduce

```sh
curl -fL 'https://archive.ics.uci.edu/static/public/348/indoor+user+movement+prediction+from+rss+data.zip' -o movement.zip
sha256sum protocol.md movement.zip
OPENBLAS_NUM_THREADS=1 python3 replay.py movement.zip > /tmp/movement-replay.json
cmp results.json /tmp/movement-replay.json
```

Tested on Python 3.12 with NumPy 2.3.5. Aggregate tables only; obtain the source data directly from UCI (CC BY 4.0). This branch makes empirical claims, not a new mathematical theorem. No Lean result is claimed here; the separate [two-read finite model](https://github.com/20171806011/EM-FloatFormer/blob/61007f1ac76a1ed235d1209112b2e3a2ce0a4358/research/dec07_switch_calibration/README.md) has its own Lean audit.
