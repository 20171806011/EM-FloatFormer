# Pre-score protocol

Use the published training/validation split of UJIIndoorLoc and only the
520 sanitized Wi-Fi RSSI columns at readout. Labels are the known joint
building-floor class. Phone IDs are used *only after prediction* to summarize
the official validation cohort, with the primary cohort fixed to phone IDs
absent from the training set. Validation cohort counts were inspected before
scoring. No lookup uses timestamp, location coordinates, user ID or phone ID.
Applies to archived, stationary scans, not live tracking of individuals.

Primary cache budget: keep the eight strongest detected APs, break RSSI
ties by AP column, and store AP IDs in ascending order. Compare mask-only
and two readouts of the same direct RSSI payload: raw absolute differences
versus differences after fitting a row-pair common offset on shared APs.
A shuffled payload control permutes the retained query values only within
each row, after AP selection. The strongest-AP mask is informative in its
own right and is identical across within-budget comparisons. Use 16 APs as
a predeclared sensitivity check, not to retune the primary result.

For each query, choose one labelled training record. Shortlist the 512
smallest Jaccard distances, ties in training row order. On this same short
list add 0.25 times the clipped shared RSSI mean absolute error divided by
30 dB. For the adjusted version subtract the median signed difference; if
fewer than three APs are shared, use the absolute comparison in both.
The primary score is joint building-floor exact agreement. Also report
building-only and each-phone counts; scan-level counts are not independent
trials. If there is no shared AP, abstain rather than choose a row. No
test-dependent tuning or estimated hardware energy.

Apply ±15 dB shifts to detected query readings, keeping the stored AP mask
fixed and not imposing an RSSI threshold after the shift. This is a known
controlled change on recorded values, not a same-scene measurement on
changed hardware. Both full and shifted experiments use the same reference
library. No validation example is used to fit the protocol.
