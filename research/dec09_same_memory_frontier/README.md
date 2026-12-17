# Four recorded views can test what to request, but numeric channels are not portable

**Decision, 2026-12-09 UTC.** Do not treat a DICHASUS part-to-part
channel-index join as physical evidence. The publisher's four-array
Part2 layout is eligible **at schema level** for one narrowly scoped,
zero-hardware-cost test of prediction plus choice of missing evidence
on the same frozen memory. It is not a newly scored result or an
independent raw-receiver test.

## Exact channel-join preflight, already run

From Euchner and Gauger's DaRUS V1 releases
[3150, Part1](https://doi.org/10.18419/DARUS-3150) and
[3151, Part2](https://doi.org/10.18419/DARUS-3151), parse the two
publisher pages' actual table cells, preserving blank columns.
The published centers, directions and spacings agree array by array.
Match **(array, row, column)** in the publisher's displayed physical
grid, not the integer index of the CSI tensor. This binds a documented
physical slot, not a verified hardware serial or clock epoch.

| Publisher layout | A | B | C | D | Total |
|---|---:|---:|---:|---:|---:|
| [Part1 / cf12](https://dichasus.github.io/datasets/data/dichasus-cf1x-part1/) | 8 | 5 | 6 | 5 | 24 |
| [Part2 / cf13–16 and cf20](https://dichasus.github.io/datasets/data/dichasus-cf1x-part2/) | 8 | 5 | 5 | 3 | 21 |
| Exact intersection | 8 | 5 | 5 | 3 | 21 |

Part2 drops C11, D14 and D21 (row and column are one-based in the table).
Keeping indices 0–20 and matching by index would give **2/21 exact slots,
4/21 wrong slots within the same array, 15/21 wrong arrays**. For example
index 2 goes from C11 to A22; D12 is legitimately 6→5. These are exact
metadata counts, not waveform correlation estimates. A Part1/Part2 split
also couples the mask with the file family and nominal trajectory
(cf12 loop, subsequent meanders/drawings); the catalogue does not
establish a matched trajectory crossover or a receiver swap. The
198-record cf20 is static in both source and scene, so it is not a
positive change holdout.

## One test worth qualifying, not yet run

Use Part2 only and split by whole published run before selecting frame
pairs, fitting or seeing held values. Each eligible episode has two
source records at audited times t0<t1 of the **same** parent. Freeze
only an A-view relative-power summary from t0. After a late question,
commit to a base forecast of the D relative-power change t0→t1 and to
which one matched B or C scalar at t1 would help more (or say evidence
is insufficient). The scored reader receives only its selected scalar.
A separate offline scorer can compare both predeclared update rules
against the same sealed D delta, since both B/C observations were made
passively in the original archive and the choice does not change D.
This is **archived disclosure**, not new hardware acquisition.

Join the late B, C and D by identical dataset version, physical view
map, file/parent, exact original TFRecord ordinal and payload digest;
verify their one record timestamp, never use nearest-time joins. Check
actual frame validity, distinct increasing t0/t1 under a locked lag,
same-parent/pose support and array/band masks before scoring. Keep
both D times and the unchosen view out of the reader. Compare against
the same-cache no-read predictor and the best fixed one-read view
chosen on fit only, reporting each held parent and ties. A pre-reveal
routing claim is not informative if the locked panel has unresolved
D-change margins or one candidate never offers distinctly better loss;
report that limitation and do not mine the held files for a favorable
subset. No decision-time timestamp/trajectory ID shortcut is needed.
The public schema includes a common timestamp field and position
interpolation diagnostics. It does **not** certify realized parent
pairing, absolute timestamp skew, the change margin, or policy benefit.

[Euchner et al., Sec. V](https://arxiv.org/pdf/2206.15302#page=4)
describe a general pipeline that reconstructs transmitted symbols by
combining all receiver signals before extracting per-antenna CSI, and
may average symbols in a burst. This does not prove every Part2 row
took that exact path or that any particular magnitude leaks another
view. It does mean a schema partition cannot certify an A-only raw
front end, noise independence or a later physical replacement.
Use relative power rather than absolute phase or dBm. A stronger raw
claim needs a source/dataflow receipt (e.g. independent known transmit
pilots and recovery using only the entitled receive channels).

## What the current public project already shows

[cf12 at 2d67f0cb](https://github.com/20171806011/EM-FloatFormer/blob/2d67f0cb31ab6f415ae3b418f6cfc57fe3d9dfa5/research/dec09_cf12_held_array_power/README.md)
uses all A/B/C together to predict D level. Matched versus time-reversed
within-window RMSE is 4.130 vs 4.141 forward, 3.293 vs 3.269 backward;
the directions reuse the same 12 windows. This supports coarse
context better than an exact-frame interpretation, and its released
aggregate report has no pair of locked one-read choices.
[dcxx at 29e5e77c](https://github.com/20171806011/EM-FloatFormer/blob/29e5e77ce5ff500fe58c42d3c88109d29b798480/research/dec09_q16_dcxx_held_excerpts/README.md)
already evaluates the two-array crossed blocker; the matched residual
lost to position-only (5.328 vs 4.378 relative-dB RMSE). Holding out
South leaves just one alternative array, not a two-candidate menu.

At the reviewed public [Stage10/14 ref 5d477c74](https://github.com/20171806011/EM-FloatFormer/commit/5d477c7493c2144f4a630f64a1dfedff100b1af7),
[native Stage 10 remains stopped](https://github.com/20171806011/EM-FloatFormer/blob/5d477c7493c2144f4a630f64a1dfedff100b1af7/research/stage10/verdict/README.md).
The separate [Phase 1.5 host report](https://github.com/20171806011/EM-FloatFormer/blob/5d477c7493c2144f4a630f64a1dfedff100b1af7/research/stage14_open_signal/results_phase1_5/phase1_5_host_spa_report.md)
has an unclean contract; its diagnostic bits are not a resolved causal
finding. The Part2 test does not fill the independent W1-intervention
receipt in the existing [native-readiness handoff](https://github.com/20171806011/EM-FloatFormer/commit/9bccc502a8d52e4a62cb0fc404989326049f6668).
It addresses what to request and forecast only, not explanation or
causal location under physical edits.

## Replay the metadata audit

~~~sh
set -euo pipefail
mkdir -p source
for p in 1 2; do
  curl -fLsS --max-filesize 500000 \
    "https://dichasus.github.io/datasets/data/dichasus-cf1x-part$p/" -o "source/part$p.html"
done
python3 verify.py | cmp - channel-join.json
sha256sum -c SHA256SUMS
~~~

Only 104,641 bytes of primary HTML were fetched. The exact HTML pins
are in the script and JSON. If the publisher HTML changes, review the
tables instead of silently repinning. No TFRecords, holdouts, new
measurements or models were opened; no formal mathematical claim was added.
