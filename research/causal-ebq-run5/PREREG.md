# Run 5 precommitment: no payloads inspected

Selection. Among the complete public vacuum-robot runs in DaRUS 2202 v1.0
other than 0158, with no reported loss of a positioning instrument in their
official file descriptions, choose the largest run suffix. The five eligible
suffixes are 0152, 0153, 0154, 0155, 0157. Lock **0157**, a distinct physical
run, not a subsequence of 0158. No second choice. Only public metadata, layout,
calibration and the previous 0158 study have been used at this point.
Uninspected here does not preclude use by the campaign calibration authors or
any earlier third party. This is a cross-run check, not a new site or device.

Sampler. N=14511. Forty zero-based rows floor((2j+1)N/80), j=0..39. No
replacement, case filtering, alternate windowing or extra records. Byte
offsets i*262657, length 262657; aggregate payload 10,506,280 B. Require exact
content range and valid TFRecord CRCs. Pin every local digest before scoring.
Network retries must request the same range. Calibration/spec are identical
to those of study 0158. No 0158 frame or label enters this package.

Time. Use the measured record timestamp, not row number or inferred sampling
rate. Stable ascending sort of **whole row handles** (CSI, both labels, any
availability and question membership by lookup from that handle). All times
finite, strictly distinct, each adjacent gap <=90s, total span >=600s.
First 8 by time reserved only for coordinate registration/support. No part of
their CSI enters the predictor. Latest 32 by time used in full for questions.
No claims about chronology between different sessions. This is not streaming.

Blind protocol. Only the randomly permuted 32 test CSI tensors (complex
32x1024), fixed array geometry, frequency, bandwidth and published offsets
enter the estimation subprocess. No filenames, timestamps, coordinates,
truth, chronological order, SNR/CFO or instrument availability. One calibrated
arm and separate no-offset arm. Apply official subcarrier FFT-shift first in
both, then the frozen 0158 estimator (eight band centers, positive CPO/STO
phase, horizontal 0.30..9.00 m by 0.05 m, -89..89 degrees in 1-degree steps).
One immutable pair (signed local angle in degrees, range in centimeters) per
slot per arm, not the scalar-power control. Known question family; slot
assignment and prompts only after encoding. Re-ask in randomized order.
Do not inspect positions until the answer tables are complete. No learning
or cross-run label fitting.

Independent support, not an independent shutter. Both position vectors
must be finite and nonzero throughout. Each instrument's XY must have at
least 6/8 distinct positions with >=0.5m diameter in registration, and
24/32 with >=1.0m diameter in test. First 6 of each need at least one
triangle with |twice signed area|>=0.01 square meter, to prevent a frozen
or collinear registration. No consecutive identical Leica XY alongside
>0.25m LiDAR motion. No exact-repeat rejection for corroborated stops.
Require record-level XY agreement: if max native distance of first 6 pairs
<=0.25m use native coordinates. Otherwise fit a single 2D orthogonal map
plus translation from LiDAR to Leica using those 6 only, no scale (reject
rank-deficient cross-product). Max residual first 6 <=0.25m, max additional
2 <=0.35m, every one of 32 test residuals <=0.35m. Both direction series
must show at least one displacement >=0.5m in each block, and report
maximum paired displacement-vector discrepancy, order and speeds. Registered
horizontal radii must be positive. Time and geometry checks are joint
conditions. Paired instruments validate **record-level** consistency:
there is no separate MS60 lock bit or sensor timestamp in this schema.
Independent age/clock truth remains NOT_IDENTIFIABLE even with a pass.

Three questions derived from the *same* physical XY, with both independent
of the RF estimator but not assumed independent of each other. Score on
registered LiDAR and directly on Leica separately. No excluding positions
outside the steering grid. Signed bearing atan2(-y,-x), mean absolute
degree error <=15 over 32. In 16 disjoint consecutive pairs report nearer
horizontal range (no credit for equal forecast); all 16 counted and >=6
pairs separated by >=1m required with >=75% accuracy there. In 8 consecutive
quartets target the largest |y|; require >=3/8 exact and >=6/8 with <=0.75m
regret. Predicted first top slot on tie, any true maximizer counts; exact
true pair ties would invalidate the dual criterion, not be silently dropped.
Descriptive joint count: four bearings within 15 degrees, BOTH comparisons
correct without margin filtering, and exact top slot in a quartet.

Outcome. If time or reference conditions fail: NO_GO_REFERENCE, primary
scores null. No alternative registration or alternate set. Where arithmetically
defined show native-only tables explicitly as post-failure diagnostics. If
support passes, both references must pass all three inherited criteria with
the main estimator for GO_RECORD_LEVEL_DUAL_REFERENCE_ONLY; otherwise
NO_GO_PILOT. No gate on nuisance or joint count; no project acceptance.
Always report instrument task disagreement and offset ablation separately.
No gate can be repaired by picking a modality, timing order or arm.

Controls. Same two orientations of time and mean CSI magnitude squared
as ranking baselines; in-sample L1 lower envelopes of monotone predictors
and oracle constant; all 31 cyclic wrong alignments per calibrated table.
No p-values. Remove Leica from the verifier only, reusing identical
predictions; must lose dual eligibility, not forcibly abstain. Separately
hide one balanced external laboratory axis-sign bit with identical local
memory, prompt and mask: signed angle must flip but distance and absolute
lateral rankings are invariant. Designed omission, not natural gauge loss,
not a second acquisition and not an independent complex reference. A known
bit alone cannot fix missing reference truth.

Freeze by sequential hashes before any 0157 payload retrieval, not a
third-party timestamp; no further signal experiments under this lock.

