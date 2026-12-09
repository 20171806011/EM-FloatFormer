# Frozen DICHASUS crossed-view excerpt

Parents before RF scoring: dc41 open fit (N/S), dc31 NW-blocker
fit (N only; its S never reduced or exported), dc42 open repeat
holdout (N inference/S scorer), dc32 NW-blocker repeat holdout
(N inference/S scorer). 8 file-ordinal windows per parent, each 4
contiguous records starting floor((2j+1)*published_count/16),
j=0..7. Select ordinal frames from the repository metadata, not
by waveform, positions or observed score. Entire parent excluded
from fitting, but only these **excerpts** will be scored and need
not represent whole trajectories. No rows from the preceding cf12
analyses. Strict range/total/ETag and both TFRecord CRCs; if any
locked byte range is absent, no partially scored parent.

Public antenna map, raw CSI [64,1024,2], 32 channels per array.
Compute relative log power 10log10(mean(|H|^2)) over the same
full declared bins in the assigned view. No cross-array absolute
phase/timing correction, no dBm claim. Use publisher position and
time from the *same* trace; never nearest-timestamp cross-array
joins. Separately report reverse/duplicate archive times; no
temporal-neighbor effect is inferred from file ordinal. Require
finite coordinates and log power and tachymeter interpolation
age magnitude <=0.25 s. At scoring retain records only if
the nearest eligible fit position in dc41 and in the test scene's
N fit parent is <=2.0 m. Sealed S never affects exclusion or
parameter fit. Require ≥12 eligible traces from ≥4 ordinal
windows in each held parent for a Q16 empirical verdict; otherwise
report readiness/overlap only. Use all eligible in the fixed plan.

Prediction arms, same fit files and held poses. Position-only:
estimate S-open(p) from at most 3 distinct nearest fit windows
within 4 m (one nearest frame per such window, limited to that
radius; inverse max(distance,0.25 m)^2 weights, trace ordinal tie).
The same smoother gives N-open(p) and N-env(p) (N-open in open
and N-blocker in nw_blocker). A shared-additive-shift rule predicts
S-open(p) + N_now - N-open(p). A residual rule predicts
S-open(p) + beta*(N_now-N-env(p)), beta fit by least squares
without intercept on paired **leave-entire-ordinal-window-out**
dc41 residuals, clipped [-1,1]. Require 12 pre-quality eligible
open fit traces for beta; otherwise no residual fit. Do not
fit beta or normalize held S. Negative control: same fixed
residual predictor but rotate N residuals by one eligible row
within each held parent; target pose, target and coverage held.
Report per-parent MAE/RMSE and residual vs position-only and
shuffle. Positive result criterion fixed: lower residual than
both matched baselines on both parents, enough coverage. Failure
doesn't adjudicate a different predictor or full parent.

Additional strict ranking: pair consecutive entries among the
eligible locked rows in file-ordinal order, ignoring final
unpaired one, before S values. With all candidate predictors frozen,
give both presentation orders for each pair; exclude only after
lock if sealed |delta South| <0.5 dB (tie cutoff fixed). No row group,
scene or query-text hint tells which order; a constant same-parent
score chooses first on equality, hence can never get both orders
right. Position-only is a legitimate competing model. Same held
targets and exclusion counts apply across arms. Neither separate
epochs nor repeated i.i.d. captures are created.

Split N and S **before** reducing fit/held values, put separate
scorer file outside the fit process inputs, and seal fixed prediction
vectors and eligibility prior to using held S in accuracy computation.
Report only checksums, aggregate scores and eligibility/ordinal lineage;
do not ship raw frames or scorer measurements. No new captures,
learned host, GPU, expense, or absolute gain/phase claim.
