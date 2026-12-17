# Lock: matched versus offset evidence across physical arrays

DaRUS 2218 V1.0, runs 0d51 (fit), 0d52 (same gain, test), 0d53
(lower gain, test). Fix three 16 MiB ranges per file at byte quartiles 1/4,
1/2, 3/4; select first 60 consecutive CRC-checked complete records
from each range. One record includes both physical arrays and time.
Use the physical antenna-to-array assignment from the public spec. No
absolute phase. For each nonoverlapping four-frame block and each array,
compute mean of whole-array log powers in the first two and last two,
then take the difference. During timestamp checks, before scoring, file-order time reversals invalidated
the planned file-order segmentation. Keep the same selected records; sort
within each slice by provided timestamp before making blocks, and record
backsteps. No records are dropped to fix ordering. Nonfinite/nonpositive power
or duplicate timestamps still invalidate the corresponding run.

Target: window-array log-power change. Controls: predict zero, predict
fit-run mean, and intercept+slope from room-wall array change using run
0d51 only. Compare this same fitted predictor using the correctly
aligned source or one adjacent block later in the same range (wrap within
range). This offset control is paired for inputs, but is not a valid
unrestricted randomization test. Report across ranges and by range,
with squared error in dB^2. Positional annotations are optional diagnostics,
never predictor features. These are sparse replay slices, not full-run
evaluation or independent device generalization. No model selection
on either test run.
