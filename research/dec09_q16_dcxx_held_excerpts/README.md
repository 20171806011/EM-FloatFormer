# Q16: the new crossed South view did not beat knowing the position

**Recorded blind-excerpt result: NO_GO.** The published hallway support
map is now an actual replay, not just metadata. On the unseen
South-view × north-west blocker combination, the fixed North-residual
transfer raised South-power RMSE from **4.378 to 5.328 relative dB**.
It also lost to the matched position-only baseline on the open repeat.
Matched North evidence carried some useful information versus shuffled
North in the blocked run, but not enough to improve this transfer.
No claim about the best possible estimator follows.

## Actual data and firewall

Use the [DICHASUS dcxx publisher catalogue](https://dichasus.github.io/datasets/data/dichasus-dcxx/)
and its [DaRUS release](https://doi.org/10.18419/darus-3831).
The source frame roles follow the earlier
[Q16 crossed support map](https://github.com/20171806011/EM-FloatFormer/tree/cf6352b20dd85a16937ecffc9d643fd1aba3ea24/research/dec09_q16_dcxx_crossed_split).
The test is distinct from same-file cf12 chronological windows and
from the theoretical [Q16 calibrated factorization](https://github.com/20171806011/EM-FloatFormer/tree/7796e0187468ce9897b9f07b9b7c9f52b4a8b8af/research/dec09_q16_calibrated_closure).
The public branch refs checked are in `checked-refs.tsv`.

| Parent | Scene/role | Visible in fit or held inference | Scorer only |
|---|---|---|---|
| dc41 | open fit | publisher pose and North/South powers | — |
| dc31 | blocker fit | pose and North power | South never reduced/exported |
| dc42 | open complete parent held | pose and North power only | matched South power |
| dc32 | blocker complete parent held | pose and North power only | matched South power |

No held parent supplied model-fitting or normalization data.
**An entire parent is held out, but only its locked excerpts are
scored**, not every frame in the 1.7–2.4 GB recordings.
Eight file-ordinal windows of four frames per parent were locked
before scoring (32 frames each, 128 total). The exact public
TFRecord byte ranges, payload SHA-256, documented object sizes, and
persistent file IDs `/12`, `/13`, `/17`, `/18` are in
`byte_manifest.json`. The common stride 525,022 bytes multiplied
by each publisher point count matches its HTTP object total;
each range is checked against its object's returned ETag,
and both TFRecord CRC32C checks pass per frame. ETag is an object
version attribute, **not** a recomputed complete-file checksum.
No guessed range, duplicate frame, or different run substitutes
for a missing read. Transient network failures were retried only
on the same locked ranges; all 32 completed.

The official 64 channel map gives disjoint 32-channel North/South
views. The source parser splits them before the per-view log-power
transform. The fit/prepare process receives only the exported
visible side; held South truth is in a separate referee file.
Coverage, pose matching, and prediction vectors were hashed
before the scorer opened the hidden South powers. Each joined
forecast must have identical source parent, original frame ordinal,
frame digest and publisher timestamp. File ordinal was **not**
assumed chronological: 9/31 and 8/31 successive excerpt steps
were nonincreasing in the blocker and open parents. No timestamp
nearest-neighbor join was used. Relative log power is over the same
full recorded frequency support, without phase stitching or conversion
to calibrated dBm.

## Matched results

All 8 excerpt windows in each held parent meet the grouping gate.
The declared pose-support rule retains **32/32** in dc32 and
**29/32** in dc42; the only exclusions are three open-parent
positions further than the frozen support radius. All policies
use identical held records, identical geometry/source references,
and the same train-visible cells. Position-only does not consume a
held North measurement; the North-based arms get **one** scalar
from that same recorded North view (not another South read).
A predeclared cyclic residual shuffle uses the same budget and
tests whether the exact North/South packet match matters.

| Fixed policy | dc32 blocker RMSE | dc42 open RMSE |
|---|---:|---:|
| **Position-only** (open South neighbor estimate) | **4.378** | **4.412** |
| Shared additive shift from observed North | 5.030 | 5.497 |
| Frozen North residual, environment-centered | 5.328 | 5.386 |
| Same residual, North pairing shuffled | 5.639 | 5.250 |

The North-residual slope was 0.933 from 32 leave-entire-window-out
open-fit residual pairs. Its held RMSE is 21.7% and 22.1% higher
than position-only. Exact North pairing beats its shuffle on
the blocker excerpt but not on the open repeat. No numeric bridge
met the preregistered criterion to beat both the position-only
and shuffled baselines on both held parents.

The separate two-presentation ranking control used only the
predeclared non-tied 0.5 dB comparisons, retaining 5/16 blocker
pairs and 10/14 open pairs. Correct in both presentation orders:
position-only **5/5** blocker, **4/10** open; North residual **3/5**,
**7/10**; constant same-session metadata **0** in both. This small
mixed ranking result does not rescue the numeric transfer and the
two orders are not independent trials. True power margins, rank
pairs and pose validity are not used to retune a predictor after
the score.

**Boundary:** two fixed receive arrays, one building and one known
scene intervention. This does not test hardware serial swaps,
independent new days, calibrated absolute phase, or a physical
identification of the obstacle effect. Position-only is a
legitimate geometry comparator, not a session-ID shortcut.
A negative against position on these locked samples does not
establish impossibility of cross-view transfer, or that the
64 physical channels jointly lack evidence.

## Reproduce without raw publication

```sh
curl -fL https://dichasus.github.io/datasets/data/dichasus-dcxx/ -o official.html
sha256sum -c prescore.sha256
python -B range_fetch.py --plan | cmp - frame-lock.json
python -B range_fetch.py
# For partial transient retrieval, retry only its exact missing locked ranges:
python -B resume_ranges.py
python -B crossed_replay.py separate official.html local-split | cmp - split-readiness.json
mkdir -p local-referee
mv local-split/scorer-only-held-S.json local-referee/
python -B crossed_replay.py prepare local-split/visible-train-and-held-N.json private-predictions.json | cmp - prediction-commitment.json
python -B crossed_replay.py score private-predictions.json local-referee/scorer-only-held-S.json prediction-commitment.json split-readiness.json | cmp - result.json
```

If a file origin or range is unavailable, report that block without
scoring a different sample. The observed first-header readiness
and final exact source-range manifests are preserved; signed redirect
locations and all raw/private sidecar values stay local. Verified
complete split, prediction commit and scorer output byte-for-byte
on a second replay. `lock-at-score.sha256` records the original code freeze;
only transport error logging was sanitized after scoring, without changing the
frame plan, estimator, scorer, inputs, or successful payload checks.
Python/NumPy only; no device capture,
neural model, GPU, new theorem or Lean claim.
