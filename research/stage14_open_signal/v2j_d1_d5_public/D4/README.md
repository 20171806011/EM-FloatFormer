# V2-J D4 | Width non-identifiability, no fits

**Scope.** Pinned public revision 523eae920b8dc69e90185380dca08dee08d02ca5
of 20171806011/EM-FloatFormer, under research/stage14_open_signal/.
The numbers are one Linux TIMING/full116 arm, seed 2241900, not new
performance. PARTIAL / DIAGNOSTIC_HISTORY_ONLY / NO_GO. No private input,
weights, per-member historical predictions, rerun, fit, calibration,
holdout query, GPU, or launch. Python standard library only:

    python3 -IB d4_static_clip.py
    python3 -IB d4_equivalence.py

Public anchors:
- v2j_a4_linux_sentinel/SENTINEL_SUMMARY.json (SHA-256
  22f065104508f774af83ff5af60421772e35616f4c3c6435a4a053f6b9b3b1bc)
  and scoring/a4_panel.py:194-204 in the same directory.
- v2j_a_guarded_archive/stats/v2j_delta.py:308-330 (pair success).
- phase2_eval.py:554-611 (durations, translated equal-width twins).
- phase2_v2e_interference_cpu_audit.py:170-196,275-326 (ID uses training
  regime; input precision and actual metric path).
- phase2_v2f_4ep_role_audit.py:63,160-163 (only AMP & PHASE use public
  query-role reversal); phase1_legibility_probe.py:1665-1675 (decode is a
  scale, not an endpoint order correction or a clip).

## What the published moments force

Write c=(eL+eR)/2, y=(eR-eL)/2 for center and half-width errors in samples.
A member passes iff |c|+|y| <= 128 inclusively. W counts pairs where both
pass. C=mean |c|, A=mean |y|, S=mean y. Over 1,024 members,
Tplus=sum max(y,0)=512(A+S), Tminus=sum max(-y,0)=512(A-S).
These determine masses, not the number of errors or their causes.

Split   FP32 Tplus / Tminus                BF16-input Tplus / Tminus
P       43.61962890625 / 63435.751861572266 43.47503662109375 / 63442.6457824707
ID      4619.145690917969 / 5357.098846435547 4616.652862548828 / 5356.682525634766
H       0 / 87278.02490234375             0 / 87280.71224975586

The published H means imply no positive mass at the displayed precision;
do not infer individual floating-point identities from summary precision
alone. P has small but strictly positive mass. Every P half-width is at
least 864; every training half-width is at most 800. Thus exact contraction
to any training half-width mean cannot on its own produce the P summary;
neither can any pure inward clipping of ideal endpoints. The population
training-law midpoint 544 is not the mean of a recovered training file.

A within-pair member swap preserves true width and a permutation of all
predicted rows always preserves S. Public TIMING has no AMP/C5 query role.
Swapping the two otherwise correct endpoints of a member costs twice its
true half-width in Tminus, at least 1728 on P or 1920 on H. At most 36/45
such members fit the FP32 P/H budgets (also BF16-input); this cannot
explain 80/88 failed pairs on its own. Even any nonpositive predicted
half-width costs >=864 on P, at most 73 such members. These statements
do not exclude reversals of already imperfect predictions.

## Fixed-aperture exclusion

Projection of the two true endpoints into one common [a,b] that is fixed
within a translated twin is far more restrictive than arbitrary shrinking.
d4_static_clip.py gives a short proof of the generic bound and an
independent rational polyhedral check of the sharp constants. The smallest
supported center gaps use both the explicit gap and onset ranges:
P 1024, H 1600, ID 1280. Max half-widths are 1408,1280,800.
Thus A <= K*C with sharp support bounds 11/4,7/4,7/5, respectively.
Observed A/C is 4.64547/4.64531 on P, 7.78318/7.78452 on H. This rules
out fixed clipping alone, even allowing different apertures by pair.
It does not rule out an aperture moving with each burst. The public
decoder itself performs no literal clamp.

Let R be the member mean of the max absolute endpoint difference between
observed outputs and any ideal common-aperture projection. Then
R=mean(|delta_c|+|delta_y|)>=A/K-C by triangle inequalities and K>=1.
The minimum companion displacement is therefore at least 9.197878/9.198393
samples on P and 37.753403/37.756449 on H (FP32/BF16 input, rounded).
This is a distance to the pure mathematical class, not an estimated effect.

## Exact counterexamples with explicit nuisance errors

d4_equivalence.py constructs synthetic arrays, not traces. All worlds and
both precision tags use the same integer target table per split. Exact
binary32 endpoint representability and all 18 W/C/A/S comparisons are
checked using the published score formula, including pair order. All three
worlds even have the same pair bits. ID is deliberately a common control.
The public summaries do not bind these synthetic rows to any trained
reader, generated waveform, true empirical target histogram or cross-tag
input transformation. Parameters allocate known moment totals; they are
not post-hoc probe corrections.

P/H explanation 1 contracts wider widths toward 544 with a common
cellwise slope and <2 samples rounding. Explanation 2 clips the two
endpoints to a moving aperture with <2 samples radius variation. Both
have ordinary center errors and a shared positive-error P group. In
explanation 3, before swapping predicted endpoints on 19 or 26 members,
the total signed width bias is exactly zero on P/H. Other residuals are
not zero and account for some failures. Thus reversal can explain the
signed bias without being the sole source of pair failures. This is not
the physically inapplicable exchange of AMP/C5 query roles.

## Smallest distinction and its limit

One contrast already distinguishes these three synthetic P/H arrays:
D=mean(predicted half-width | true half-width=1216) minus the same mean
at 960. P FP32: +219.120, -0.705, -134.468; H FP32: +208.569, -0.927,
-234.080. The BF16-input counterparts follow the same pattern. Since all
public summaries coincide, at least one additional statistic is necessary.
These are example values, not historical data or decision thresholds.

If separately authorized to compute aggregate-only diagnostics on existing
sealed history, no new fit or blind input is needed. First report count of
negative predicted widths and total hypothetical signed correction from
sorting (sum of -2*hhat on reversed rows divided by 1024). This isolates
ordering's algebraic contribution, without replacing any official score.
Check center-order concordance within translated twins to diagnose row
exchange. For shrink versus moving cap, predeclare the same supported
width bins [960,1024) and [1216,1280] with counts, mean predicted and
true half-widths per bin; divide the difference of predicted means by
the difference of true means. Empty cells are unavailable. A plateau is
consistent with saturation; positive secants with contraction. Do not
treat these signatures as unique causes. With flexible contraction,
for h>=K>mu the coefficient (h-K)/(h-mu) maps h to exactly the cap K;
even all outputs need not identify the mechanism. To establish causality
would need distinct evidence (e.g. already-recorded pre-clamp outputs or
an authorized matched intervention). No such analysis of sealed records
was performed.
