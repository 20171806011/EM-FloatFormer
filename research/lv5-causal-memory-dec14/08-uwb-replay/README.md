# Does the correction belong to this reading?

**UWB-CROSS-64 · external radio-data diagnostic · original strict adapter stopped.**
A receiver got the exact same multiset of late clock corrections in both arms.
We changed **which earlier exchange each correction was attached to**, not its
value, distribution, link, setting, question, decoder or true target. Against
an independent survey, the wrong attachment increased mean clipped distance
error by **13.0 mm** at A1 and **108.8 mm** at A5. The nominal two-anchor
decision passes in the component replay. The prespecified ±50 mm reference
sensitivity **does not**. These are paired contrasts on one archived laboratory,
not estimates of generalization, a freshly acquired pilot or host performance.

**Decision for a receiver interface:** retain the binding of each late clock
term to its original exchange. Do not pool or substitute corrections merely
because their marginal distribution and link identity match. This does not
show that an explicit identifier is necessary; transport order or another
binding may suffice. This test does not price that binding or optimize the
encoder. It shows a cost of deliberately breaking it.

## One locked test

[Protocol](PREREG.md) and [protocol hash](PREREG.sha256) precede inspection
of the measurement tables, not the authors’ public description or its broad
findings. The separate [input-check note](STAGING_NOTE.md) and
[executable hashes](ADAPTER.sha256) precede the first scored prediction.
Both are internal commitments, not independently time-stamped registrations.
This is one finite-archive test, not a sweep over alternative settings or lags.

1. Use the latest static tables inside the fixed v1.0 release, never their
   reprocessing backups. Within each session × tag × boot, sort numeric
   cycle sequence and require both A1 and A5 computed. Choose the boot with
   most eligible cycles, lexical tie break. Take the first 128 valid cycles
   per placement, pairing the two halves in order. The lag is 64 **eligible
   cycles**, not a number of seconds. No exclusions by magnitude, sign,
   obstruction or performance.
2. Encode two uncorrected distances once (signed millimetres, two int32s,
   8 bytes). Only then select A1 or A5 and deliver the signed correction
   for that setting (one selector plus one int32, 5 bytes). Record the sum
   as a single int32 before asking either question: distance, or distance
   strictly below six metres. Settings are replays of the same recorded
   prefix, not two simultaneous reads. A1 and A5 are the shortest and
   longest scheduled replies in the source, not the post-hoc best links.
3. For two cycles from the same static link, let x,u be the selected old
   values and c,v the true associated corrections. Evaluate all four cells:

   | earlier record | exact suffix (J,c) | exact suffix (J,v) |
   |---|---:|---:|
   | first | x+c, matched | x+v, crossed |
   | second | u+c, crossed | u+v, matched |

   Each column is literally the same suffix for both old packets. The two
   arms have exactly the same old and late byte multisets **within each
   square**. The common surveyed answer stays fixed. The reader never gets
   the ownership flag. There is no inference of a conditional distribution
   from the crossed pairs: they are deliberate, potentially off-support
   counterfactual inputs.
4. Measure L(z,y) = min(1000, |z−y|) mm. For each anchor, average crossed
   minus matched losses with balanced weight on the two earlier packets,
   64 pairs, three tag placements and 18 sessions. The required witness is
   mean gap >10 mm and strictly positive in ≥12 sessions **for each anchor**.
   A nonpositive mean on either contradicts the proposed joint benefit.
   The near question and full-precision comparator cannot rescue a miss.

## What actually happened

| Distance metric | A1 | A5 |
|---|---:|---:|
| Mean loss, matched (mm) | 266.362 | 508.908 |
| Mean loss, crossed (mm) | 279.347 | 617.694 |
| Exact difference (sum in mm / count) | 89,756 / 6,912 | 751,924 / 6,912 |
| Nominal gap (mm) / positive sessions | +12.986 / 16 | +108.785 / 16 |
| Worst common ±50 mm gap / positive sessions | +9.070 / 14 | +81.329 / 12 |
| Exact-arithmetic comparator gap (mm) | +12.983 | +108.778 |
| Matched better / tied / worse, pair counts | 615 / 2,736 / 105 | 1,576 / 907 / 973 |
| Below-6 m correct, matched → crossed (of 6,912) | 6,650 → 6,624 | 6,343 → 6,274 |
| Old only, matched = crossed mean loss (mm) | 885.373 | 983.081 |
| Correction only, matched = crossed mean loss (mm) | 1,000.000 | 999.744 |

All session-level signed numerators, including negative and zero sessions,
appear in [report.json](evidence/report.json). Many individual swaps have
no effect or help. The large A5 contrast does **not** identify delay as its
cause: delay, anchor, geometry and hardware vary together. The secondary
threshold question is a deterministic coarsening, not an independent task.

For sensitivity, one unknown survey offset is shared by every pair of each
session × tag × anchor. The adversary can choose these offsets independently
over the real interval [−50,+50] mm. Each sum is piecewise linear, with
possible knots z−1000, z, z+1000 in the reference coordinate. Testing all
knots and endpoints gives the exact minimum. The independent code path
checked all 101 integer offsets, sufficient here since knots and endpoints
are integers. This is **not** a measured uncertainty interval. A1 retains
the sign but misses the practical threshold; the joint robustness gate fails.

### Integrity and the failed check

- One successful transfer from the [official archive](https://zenodo.org/records/24408981);
  225,601,455 bytes. MD5 matched the publisher; local SHA-256
  `95dc02e6075eecc766be78fa9af63158b81f6072cbdc007d23127848dc8d84b6`.
  Checked 42 relevant members against the supplied inventory, 35,994
  attempted cycles, 175,023 responses, 175,019 available and four unavailable.
  Verified keys, masks, counts, 40-bit interval differences and static
  geometry. All 18 sessions had original QC warnings, retained in the report.
  Per selected boot, 202–666 cycles qualified before truncation. All
  54 placements contributed. The reference had zero within-link variation.
- [The first adapter stopped](evidence/strict_stop.txt) before predictions.
  It over-applied the paper's 1 nm survey/error check to the sum of serialized
  RF terms versus the published firmware estimate. There are 66,581 values
  outside 1 nm for that extra equality, maximum **4.45 µm**; one sum rounds
  differently to a whole mm. The field dictionary specifically qualifies
  that equality by serialization precision. We do not claim to have identified
  all numerical causes, or that the strict check passed.
- The reported results are the separate **fixed-field diagnostic**, not
  a clean first-run confirmatory success. The adapter reads exactly the two
  input columns specified beforehand. It does not request repaired rows,
  change exclusions or substitute firmware totals. On all available values
  the per-component nearest-mm sum remained within 1 mm of the firmware
  estimate (maximum 0.998582 mm). Recomputed geometric distance and the
  signed error identity both met the original 1 nm direct checks. No
  outcome, setting, pairing, score, gate or comparator was changed.
- [Commitment](evidence/commitment.json): 6,912 old records; 3,456 disjoint
  pairs per anchor; 27,648 total forecast cells, not independent draws.
  The trusted assembler seals old bytes before producing suffixes. The
  [reader](src/reader.py), a fixed arithmetic subprocess with a cleared
  environment, gets only shuffled 13-byte records, then a separate 4-byte
  final-state reader sees no earlier inputs. No path, time, link identifier,
  survey, alternative term or previous decision is a policy input. The
  selector necessarily tells the decoder which slot to use. Arithmetic
  is row local; reversed row and question orders give zero mismatches.
  This is code-level isolation, **not** an adversarial OS sandbox.
  The scorer joins references only after storing forecast hashes. The
  source tables themselves are public and contain labels; this is not
  a claim that the data custodian lacked access.
- The full-precision comparator gets the same two earlier fields and one
  late term, with no extra survey access, using their printed values before
  rounding. It is the matched-information arithmetic reference, not a Bayes
  oracle. [Second implementation](src/crosscheck.py) independently parses,
  intersects anchors, rotates corrections, rounds via Decimal and verifies
  all session numerators, sensitivity, pair signs and both questions.
  Same author, not an external replication. The primary runner repeated
  byte-for-byte on the same local ZIP.

## Why the joint test matters

For any per-cell score of form f(old)+g(later), the crossover sum is zero.
A nonzero sum therefore witnesses a **joint dependency** of the fixed score,
not an improvement attributable to a better marginal input. Neither a
change in the controller nor a change in per-stage budgets is required.
There is an important trap: with squared error the pair-mean gap is exactly
−(x−u)(c−v), independent of the survey. The primary clipped absolute score
can change sign when the common target changes; moving it >1 m beyond every
forecast zeros the contrast in all blocks. A zero contrast is inconclusive:
the four errors could simply be on the same linear segment of the loss.
The [seven Lean statements](src/Calibration.lean) cover this integer algebra
and controls only. Data integrity, sensor interpretation, real-offset
sensitivity and execution are not derived in Lean.

The [finite-read gluing result](https://github.com/20171806011/EM-FloatFormer/tree/7a4d0c2e887582ec761d1db3f169c47ba837d19f/research/causal-finite-read-gluing)
motivates testing different histories against the **same continuation**.
Here that continuation is fixed to the setting and correction in a single
column. The experiment tests whether erasing ownership can change performance
for this decoder. It does not prove optimality or the minimum number of labels
for this archive. In fact, surveyed truth is constant within a square. If
one knew the link's true geometry, both histories could be merged for this
target. We give no such geometry to the receiver.

Two earlier project diagnostics tested something different:

- [Late physical pilot](https://github.com/20171806011/EM-FloatFormer/blob/e30615383ce90bc692af099716d6982b964b34f2/research/stage14_open_signal/v2j_c_late_physical_pilot_blind/README.md):
  changing the late template changed the desired interval on synthetic
  twins. The Linux G2 reader got 60/60 within 64 samples and 0/60 exact
  endpoint pairs.
- [Equal-coherence pilot](https://github.com/20171806011/EM-FloatFormer/blob/ec138e98508d26c5a6af527bda5f928e606af83f/research/stage14_open_signal/v2j_c_same_rho_audit/README.md):
  a different reference bank separated templates sharing the same lag-128
  scalar on another synthetic family. It recovered 60/60 intervals with
  known duration while the archived scalar reader abstained.
- **Here neither the requested target nor the readout changes.** Only
  ownership changes within one physical link. No G2, dense I/Q, host,
  model weights, training, GPU, deployment acceptance or private data.
  The different clocks are those of actual tag/anchor devices. The
  calibration term was captured in the same original response. Its **late
  disclosure and reassignment** are imposed by the experiment. This is not
  a physical later rescan or a test of choosing where to sense next.

## Source and reproduction

Wajdi Touiti, António Valente and Vitor Filipe,
[*An Indoor UWB–IMU Dataset with Static and Robot-Based Dynamic Ranging
Measurements and Reference Positions*, v1.0](https://doi.org/10.5281/zenodo.24408981),
Zenodo, 20 November 2026. The archive's CITATION.cff lists the same three
creators in the order Touiti, Filipe, Valente. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Derived work here: static selection, pairing, reordering, quantization,
counterfactual replay and aggregate scores. No original measurement tables
are bundled. No endorsement implied.

See the authors’ [data descriptor](https://www.preprints.org/manuscript/202611.2440)
§§2.2, 3.1–3.3 and static consistency discussion (preprint), and the archive’s
LICENSE, data-reuse.md, data-dictionary/static-columns.csv, current session
tables, manifest, and file-inventory.csv. The underlying UWB statistic is
half the tag round-trip minus anchor reply delay in metres; the other
term includes both the reply delay and relative clock-offset estimate.
They are not independent sensors. The authors already analyze spread with
versus without correction. Our contrast instead gives **the same values in
both arms**, paired correctly versus reassigned. The survey reference uses
laser-derived antenna geometry, not the radio itself. Room-model and survey
errors remain: 47 of 54 placements were two-wall fits without redundancy;
the current corrected P02 geometry is used. No dynamic trajectory, LOS
class, odometry, or radio-derived label substitutes for the survey.

Use Python 3.11+ (tested CPython 3.12.16, standard library only), a local
copy of the exact ZIP, and optionally Lean 4.36.0 with leanchecker on PATH.
The runner never fetches anything. Execute from this folder:

```sh
sha256sum -c SHA256SUMS
python3 -B src/score.py
# Expected nonzero exit, STRICT_V1_FIRST_STOP at S01 row 6:
python3 -B src/run.py /path/to/dataset-v1.0.zip strict
# Separate, expressly diagnostic replay:
python3 -B src/run.py /path/to/dataset-v1.0.zip new --fixed-fields
cmp new/commitment.json evidence/commitment.json
cmp new/report.json evidence/report.json
python3 -B src/crosscheck.py /path/to/dataset-v1.0.zip new
bash verify_lean.sh
```

**Next acceptance test:** freeze this same square construction on a new,
independently surveyed lab or acquisition campaign before any outcome access.
Require both anchors to pass both original gates including the uncertainty
test, without replacing a failing setting. A truly later observation needs a
new acquisition at a recorded sampling time and a contemporaneous independent
reference; repeating this archive cannot supply it.

