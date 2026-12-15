# V42 attribution addendum: postconnector and posterior controls

These are retrospective CPU diagnostics on already sealed inputs, not a
new held cohort, a retuning, an official gate, or a physical-RF claim.
Only the one specifically authorized and byte-verified 75,264-scalar
connector was loaded. No Qwen/tokenizer tensor, raw waveform, new sample,
GPU or fit appeared. Before these steps we independently verified the
scalar files, frozen source, actual matching bank metadata and checkpoint
update receipt. The original auditor's 8-vs-6-letter input issue remains
an explicit original UNRESOLVED with a separately authorized schema
alignment replay; none of this changes the official NO_GO.

## What is preserved and what fails

- Actual preprojection numerical inputs preserve usable evidence. The
  original V39 likelihood reader, reconstructed only from the FP32
  83D blocks and posterior/masks, jointly competed both slots on 36
  old mothers, 144 physical layouts, all 10 references: 288/288 true
  localized, each of IID/edit2/edit5/burst8 288/288 actual rejection.
  All 1,440 output decisions and exact regions match the prior V39
  same-input readout; minimum observed score distance to either boundary
  17.195. This is not a proposed classification threshold; it is the
  old fixed +/-log(3) criterion.
- Actual trained connector: zero FP32 bit/value collisions on the same
  72 positive/two-edit pairs. Zero direct BF16 output rounding and
  zero explicit factor/intermediate BF16 surrogate collisions. None of
  864 full token-row pairs exactly coincide. Relative L2 minimum
  0.0864, median 0.8318, maximum 1.1865; coordinate RMS difference
  median 0.01079. Total direct BF16 rounding error at most 3.876% of
  the original FP32 pair norm. The real input assembles continuous and
  textual tokens by concatenation, not a token-vector offset. CPU tests
  do not measure actual CUDA word embeddings, hidden states or suffix KV.
  Difference alone is not identity geometry: same-code independently
  measured A3 additions were closer than unrelated additions by ordinary
  postconnector L2 in only 33/72 and farther in 39/72.
- Stronger semantic witness on exact single-active cases: 8 old physical
  mothers from flat20 and clock10, 29/144 layouts and 290 logical
  queries qualify. The analytical atanh plus left inverse of the
  896x83 operator, followed by original two-slot V39 decision,
  succeeds on 58/58 true locations and all 58/58 in each of four
  negative families, in both CPU FP32 and direct BF16 output rounding.
  Max coordinate reconstruction error 2.38e-7 FP32 and 0.002124
  BF16 main / 0.002046 BF16 late. No training, no labels in either
  inverse or matcher. W's singular endpoints 0.3802 and 0.6940 do not
  imply nonlinear mixture invertibility. Same actual trained-native
  tape inputs over two phrasings give 10/116 true locations and
  edit2/edit5/burst8 false admits 30/26/29 of 116 each; IID 0/116,
  all 580/580 formatted. A severe readout/use failure persists where
  the measured postconnector signal is independently decodable.
- Remaining 115 layouts, 30 old roots from eight conditions: unchanged
  mixture, posterior-only top one, top one through actual trained
  connector FP32 plus left inverse, and top one with direct BF16
  rounding plus inverse all give 230/230 true locations and each of
  four negative families 230/230 actual rejects. All 1,150 decisions
  and intervals match. Confidence coverage is limited: the minimum of
  the three relevant maxima (two slots plus late) is at least 0.98721
  and median 0.99999988; an exact FP32 first weight of 1 can coexist
  with extremely small nonzero alternates. Raw Bayes scores can still
  shift by ~1,121. Nothing here inverts the original multi-candidate
  mixture or measures Qwen under a changed hard-top policy.

## Actual coverage and the artificial pressure control are distinct

The complete 288 physical roots were scanned before any truth or native
tape open. 244 roots have a positive-weight alternate somewhere, but
ordinary-observation root-minimum of maximum posterior is <=.999 in
only 22/288, <=.99 in 7/288, <=.95 in 3/288 and <=.90 in 0/288.
Minimum 0.9258455, median 1. Only 4/2304 main slots are <=.95; none
of 2880 late reference captures or 1152 append captures is <=.999.
Top period matches the frozen simulator nominal in every slot/reference
(observation count, not iid trials or an external calibration claim).

A separately sealed selector took the two lowest independent roots
per condition using only observation weights: 18 roots; median selected
confidence 0.99682. On these existing observations only, boost a
previously recorded positive-weight runner-up to 0.1, 0.25, 0.5 or
0.75, withholding zero/no candidate. Change main only, late only or both,
and compare the original mixture and observed TOP2 renormalization.
Available pressure affects 114/144 main slots and 20/180 late captures.
Original plus 15 interventions each retain 144/144 true locations
and 144/144 actual rejects per absent family, with all 720 decisions
and intervals unchanged. These are arbitrary weights on previously
observed numerical hypotheses, not new RF captures or newly calibrated
posteriors. Strong low-confidence physical coverage remains absent.

## Exact artifacts

The executables only emit scalar counts/distances. Connectors, banks,
absolute paths, and projected activations must not be shared externally.

| Executable | Scalar aggregate |
|---|---|
| evidence_attribution42.py | V42-EVIDENCE-ATTRIBUTION.json |
| preprojection_v39_witness42.py | V42-PREPROJECTION-WITNESS.json |
| connector_attribution42.py | V42-POSTCONNECTOR-ATTRIBUTION.json |
| connector_inverse_witness42.py | V42-CONNECTOR-INVERSE-WITNESS-complete.json |
| inverse_native_overlap42.py | V42-CONNECTOR-INVERSE-NATIVE-OVERLAP.json |
| mixed_top_control42.py | V42-MIXED-TOP-CONTROL.json |
| posterior_coverage_pressure42.py | V42-POSTERIOR-COVERAGE.json |
| posterior_coverage_pressure42.py | V42-ARTIFICIAL-POSTERIOR-PRESSURE.json |

Use the private sealed bank and scalar directory for the first six;
the measured connector, inverse and hard-top calls add only the one
verified private connector path. Tape join takes the complete inverse
aggregate, with no weights. Last two use the bank only: coverage first,
then stress pinned to exact coverage SHA
49529c8374ba39abbde68a049dc77404ac3e1e4812b3dc649336c665f4d5da34.
The unsuffixed inverse file is an empty artifact of a missing external
timer, not a result. Completed aggregate includes -complete.

## Falsifiable next checks, not run here

For actual frozen private native inference only, keep exact same main
cache/logical slots and compare true/foil/zero/move under same question.
Measure actual connector→consumer format and post-reference activation/KV
digest and quantitative gap, then frozen native full-vocab legal-answer
odds and actual greedy output. Identical expected truth-disjoint input
tensors, mask and positions imply exact alias; merely equal decoded
answers or norms, or a hypothetical pixel/half-ULP bound, do not. If
FP32/BF16 measured states differ but fixed candidate odds remain on the
wrong class and native grammar is already valid, do not call it a
formatting failure. No new fit is needed to localize that boundary.

If a separately authorized architecture comparison is worthwhile, keep
24/12 tokens, hidden width 896 and the same 83→896 parameter budget and
input samples. Replace sum over candidates inside token by rank-ordered
coordinate slots (299/299/298 from the same projection table, posterior
scaling in each disjoint band). Compare ordinary mixture, hard-top, and
disjoint-slot interfaces with matched train/eval budgets. Prelock a
genuinely independent lower-confidence physical condition, and first
require a raw/deterministic evidence control. The existing retro panel
neither proves multi-candidate mixing unnecessary in that domain, nor
supports declaring a new train or record run without permission.

