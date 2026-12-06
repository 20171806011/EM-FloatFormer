# Before magnitude inspection: controlled cross-receiver holdout

Portner et al. archive v4. Work only with the 27.7 MB ax210_averaging
capture from Feb 3 and 7.1 MB methodology capture from Feb 6. Train on
the entire magnitude-block and alternating-magnitude sessions on Feb 3.
Test on the later, different perturbation from Feb 6: one commanded
doubling at tone -16. Do not fit any model parameters to Feb 6.
Use first antenna and stream by array position as defined in the
Parquet lists, and exactly intersect reported tone indices. Compare
Intel 5300 → AX210 and X310 → AX210 as separately stated source arms.
Exclude QCA because its addressed frames are interleaved. On every
pair verify unique common sequence in a common collection and audit
the captured time difference relative to the packet spacing; if the
AX210 and 5300 fail the bound, report paired results as unavailable.
X310 can be a schedule-level descriptive control if its timestamp
audit fails. No raw addresses or capture timestamps in published result.

Define each frame's shape by dividing magnitude by the geometric mean
of the same four far tones (-26,-25,24,25) on that receiver. Divide by
the same receiver's median per-tone normalized warm-up baseline and
subtract one; then report the across-frame median response. For Feb 6,
the target test warm-up and four target reference tones are used to
define the evaluation target only; neither is available to the
predictor. Count the four source reference tones and the source
warm-up in every arm; no target-side Feb 6 calibration is permitted.

Compare direct source copy (zero fitted target parameters), one scalar
amplitude-change coefficient (target-calibrated on Feb 3) and five
nonnegative local coefficients on offsets -2..2 (also calibrated only
on Feb 3). Fit over all common tones with all five physical neighbors
present, treating the two training schedules with equal tone weight.
Primary measurement: RMSE of median predicted AX210 response over
tones -18 through -14 on Feb 6. Report center and shoulders in each
case. Independent physical reference: metadata commands a unit
fractional increase at -16 and zero at its neighbors; this is an
intervention record, not instrument absolute truth. Measure deviations
from observed receiver and from the commanded change separately.
Control the size of the transfer experiment; no independent-date claim
for Feb 3 patterns and no wireless-environment, throughput, or energy
generalization from the splitter data.
