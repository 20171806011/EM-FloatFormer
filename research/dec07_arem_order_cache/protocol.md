# AReM: original order versus same row multiset

Use only the three released 250 ms mean RSS columns. Freeze six
uint8 coordinates per recording, two per link. The classifier sees
the bytes, not timestamps, file IDs, sample counts, or folder names.
Three codecs have different intended invariance: mean + standard
deviation; standard deviation + 10–90% span; standard deviation +
lag-one RMS increment. Fit three-nearest-neighbor in train-standardized
byte coordinates. Hold out every whole recording carrying the same
numeric suffix at once. Score seven documented labels, not subject
generalization. The first 48 adjacent rows are the primary test,
last 48 a second view; repeat with one score per file per view.

Check whether lag features outperform magnitude summaries and
compare test-time joint shuffling of all three links, keeping the
row multiset and instantaneous interlink relationships exactly.
Use 32 PRNG seeds, no selection. Test synthetic constant per-link
offsets sampled uniformly within ±4 and ±8 dB-like RSS units, changing
only the held-out recordings. Derive coding grids without consulting
test results: mean [−16,80], other scalar coordinates [0,32].
Synthetic shifts and shuffles are sensitivity tests, not new devices.

## Explicitly exploratory after the primary comparison

Add a relative-mean codec: subtract the across-link mean of the
three temporal means and quantize the resulting per-link differences
on [−48,48], keeping the same standard-deviation bytes. Compare a
simulated common ±8 offset with independent ±8 offsets. Do not
treat this extension as preregistered or choose settings by its score.
