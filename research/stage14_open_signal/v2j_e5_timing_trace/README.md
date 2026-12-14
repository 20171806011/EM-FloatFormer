# V2-J E5 · TIMING/full116: what the five public arms identify

**DIAGNOSTIC_HISTORY_ONLY · NO_GO.** CPU, read-only. No historical rows, private
receipts, features, weights, training, host, Fresh, launch or budget changes.
Base [f28fdab1](https://github.com/20171806011/EM-FloatFormer/commit/f28fdab10cb3302443b2ade5ad7f3abe882ba2da).
The [D4](../v2j_d1_d5_public/D4/README.md) audit at
[3966fcc1](https://github.com/20171806011/EM-FloatFormer/commit/3966fcc1128ec717f37fe20eb02fd4378e53d003)
treated one arm. E5 checks the five public P/H summaries, adds score-level
bounds and paired witnesses, and supplies a separate projection reader and
optional observer. Nothing here admits a partial run to the frozen panel.

## Reproduce

Run here in an unmodified LF checkout, CPython 3.12 standard library, no optimization:

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -ISB timing_trace.py public | cmp - public.json
python3 -ISB timing_trace.py demo | cmp - demo.json
python3 -ISB witnesses.py | cmp - witnesses.json
python3 -ISB test_trace.py
```

The 19 CPU tests include running the CLI outside this directory against both
full synthetic panels. Only the test harness writes temporary synthetic
fixtures. The three CLI modes write stdout, not files. A failed read returns
nonzero without a partial score. No dependency install, network or model.

## Historical evidence: public summaries, not row replay

[public.json](public.json) records the five source commits and byte hashes.
The code checks the published **references** to the ordered receipt digests
(including the sentinel README), not the underlying receipts. It cross-checks
repeated counts and within-arm precision tables. Arm 03 supplies arm 01's
precision overlap; arm 02's overlap follows from its W and disagreement count.
A W is out of 512 translated pairs. Within cells FP32 / BF16 denotes input
precision; both use one frozen FP32 reader per seed. Units below are samples.
C is **absolute** center error averaged over 1,024 members. S is mean **signed**
half-width error. D is a derived distance bound, not a measured effect.

| Seed | Split | Published W | C | S | Nominal D |
|---|---|---|---|---|---|
| 2241900 | P | 432/432 | 13.345/13.346 | -61.906/-61.913 | 9.198/9.198 |
| 2241900 | H | 424/424 | 10.951/10.949 | -85.232/-85.235 | 37.753/37.756 |
| 2242900 | P | 483/483 | 14.763/14.760 | -52.805/-52.816 | 4.487/4.494 |
| 2242900 | H | 435/436 | 13.680/13.676 | -80.091/-80.095 | 32.086/32.093 |
| 2243900 | P | 477/477 | 13.609/13.606 | -55.940/-55.946 | 6.796/6.801 |
| 2243900 | H | 410/409 | 12.851/12.849 | -84.983/-84.986 | 35.711/35.714 |
| 2244900 | P | 419/419 | 24.850/24.852 | -43.417/-43.428 | 0.356/0.356 |
| 2244900 | H | 365/365 | 21.368/21.372 | -74.562/-74.565 | 21.239/21.237 |
| 2245900 | P | 511/511 | 23.589/23.590 | -7.590/-7.606 | 5.235/5.230 |
| 2245900 | H | 507/507 | 21.495/21.494 | -42.557/-42.563 | 3.019/3.023 |

Let l,r be endpoint errors, c=(l+r)/2, h=(r-l)/2. A member passes iff
max(|l|,|r|)=|c|+|h| ≤ 128. Joint-only failure means neither magnitude
alone exceeds 128 but their sum does. Negative h means too narrow, not
necessarily failure. With A=mean |h|, D4's common aperture (shared by the
two translations, possibly different between pairs) has A' ≤ K C', K=11/4
on P and 7/4 on H. It also never widens a target. By triangle inequality,
the mean maximum endpoint displacement from any such ideal clipping is at
least D=max(0, A/K−C, (A+S)/2); the last term is mean positive width error.
These are nominal bounds on the displayed moments, rounded here, not
outward-rounded certificates. Even allowing 1e−9 per mean, subtracting
2e−9 before rounding leaves all 20 bounds positive. This excludes **pure**
common clipping, not moving saturation or clipping with companion errors.
The actual [decoder](../phase1_legibility_probe.py#L1665-L1675) scales only.

No per-member outputs or tap records were found in the public A4 releases.
The mean signed center, individual errors, most failure partitions, actual
width secants, ordering diagnostics and first lost contrast cannot be read
back. No imputed rows, independent confirmations, five-seed B/L, host
decision or model selection. Null means unavailable, not zero.

## New count bounds and why the missing information matters

* [Arm 04 H](../v2j_a4_linux_arm04/ARM04_SUMMARY.json) at either precision:
  147 failed pairs, 166 failed members, hence 19 double and 128 single
  failures as already reported. The 17 width-only failures touch 9–17 pairs;
  the other 149 members failed jointly. Thus **130–138 pairs** have only
  joint failures among their failing members. Of 82 pairs lost versus
  arm 01 (not the net difference 59), **65–82** have only joint failures.
  In general with F failed pairs, M failed members and U non-joint failures,
  U touches between max(ceil(U/2), U−(M−F)) and min(F,U) pairs.
* [Arm 05 H](../v2j_a4_linux_arm05/ARM05_SUMMARY.json): 30 positive,
  994 negative, zero ties. At most ten positives fit in the five failed
  pairs, so the 507 successful pairs contain 20–30 positive members across
  10–30 pairs. **477–497 successful pairs have both predictions too narrow.**

[witnesses.py](witnesses.py) attains both endpoints of **all three bounds**
in two explicitly synthetic worlds. Both share integer target twins on the
published support. In each world all 20 P/H input-precision cells have
exactly the displayed W and 60 moments C,A,S, the published within-arm
precision tables, H sign counts, arm 04 H member categories and the
disclosed arm 01 vs 02 and 01 vs 04 pass tables. No match to unreported
intersections, real target order, waveforms, model reachability, BF16 input
coupling or private receipt bytes is assumed.

For arm 01 start from D4 pull / moving-clip arrays. D4 originally assigned
identical precision masks; arm 03 later disclosed two P flips. Transposing
**errors** of two synthetic BF16-tagged P pairs fixes this constraint, not
the model. The other arms allocate integer error totals with four dyadic
residual corrections, all verified as exact binary32 outputs. Reflecting
predicted endpoints around the true center where representable negates c
without changing h or the max error. The resulting two worlds have opposite
mean signed center signs in **every** cell. In particular arm 01 H can have
**176 or zero joint-only failing members** under these same observations.
See [witnesses.json](witnesses.json). These are possible score arrays, never
estimates of the sealed history.

## Optional row scoring

```bash
python3 -ISB timing_trace.py rows "$PROJECTION" --sha256 "$EXTERNAL_SHA256"
```

Only for an independently authorized, prevalidated, ordered projection, not
an arm ledger or a request to access one. Use the digest of the exact JSON
bytes from a separate trusted source. Expected schema (one row shown,
incomplete by design; see the synthetic builder in witnesses.py):

```json
{
  "schema": "v2j_e5_timing_full116_v1",
  "scale": "targets_samples_outputs_page8192",
  "provenance": "synthetic",
  "cells": [{
    "seed": 2241900, "split": "H", "source_receipt_sha256": null,
    "rows": [{"index": 0, "target": [256,2176],
              "fp32": [0.03125,0.265625], "bf16": [0.03125,0.265625]}]
  }]
}
```

Supply 1–10 distinct seed/split cells, each with indices 0..1023 in order.
Index i pairs with i+512, not i+1. Use integer sample targets and **raw**
normalized FP32 reader outputs for both input tags, not decoded samples.
No output clipping, sorting, recasting or second rounding. Frozen primitives
[delta.new_bits](../v2j_a_guarded_archive/stats/v2j_delta.py#L308-L335) and
[panel.timing](../v2j_a4_linux_sentinel/scoring/a4_panel.py#L194-L204)
are byte-pinned and called on the derived score records. The integer
threshold is inclusive with no epsilon; published means use the frozen
1e−9 absolute / 1e−12 relative tolerance. The reader rejects ambiguous
component arithmetic, missing or duplicate indices, duplicate keys,
nonfinite values, invalid twins and target-order drift. It cannot detect a
fabricator who consistently relabels rows.

For approved_projection, source_receipt_sha256 must match the published
arm reference. Comparisons to published data are mandatory for every supplied
cell and available reported overlap. For synthetic use null and optionally
--compare-synthetic to run the same comparisons. Matching aggregates or
a claimed digest never authenticates a projection. Missing cells are listed.
Aggregate-only output also reports D4's reversal count, hypothetical sorting
change (never applied), center order and width secant between [960,1024)
and [1216,1280]; empty bins yield null. Keep projections local.

## Optional Z/R/Y observer

In a separate controlled CPU harness, pass a batch of two distinct matched
inputs with one deliberate width change, not an archived equal-width twin:

```python
from timing_trace import forward_pair
x = [(1024, 3072), (960, 3136)]  # synthetic; same center
def encode(batch):
    return [(l/8192, r/8192) for l, r in batch]
def reader(z):
    return z
def decode(r):
    return [(l*8192, u*8192) for l, u in r]
y, trace = forward_pair(x, encode, reader, decode, capture=True)
```

Z is the actual reader input **after** any one-time input rounding (include
coordinates and masks, or hold them equal), R its raw normalized two outputs
**before** postprocessing, Y the final endpoints in samples. For other CPU
containers supply a pure view(name, value) returning two flat numeric rows;
it must not mutate data, consume randomness or perform extra model calls.
Each stage is called once. The observer stores only within-stage maximum
absolute contrasts. First exact numerical equality at a tap is an observable
merge, not a unique cause; e.g. encoder collapse and input rounding both
appear at Z. A later reappearance suggests missing state or side inputs.
Never compare magnitudes across unlike units. [demo.json](demo.json) checks
on/off equality for the synthetic controls only. No native forward was run.

