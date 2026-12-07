# Locked design before scoring Tampere or the UJI crossed arms

Question: does the previously observed 8-versus-16 effect follow the
candidate lookup or the signal-strength term? Freeze the original
Jaccard plus clipped RSSI rule, including 512 candidates, coefficient
0.25, 30 dB clipping, and stable tie break. Use top 8 and top 16 APs.
Cross the number of APs used for Jaccard and candidate selection with
the number used for the shared-AP absolute RSSI term, using the same
query, eligible reference library and final classification label.
The mask arm is also recorded at each budget. This crosses the
whole Jaccard path (candidate IDs and associated Jaccard penalty),
not candidate membership by itself. Correct-label shortlist coverage
and changes in individual outcomes are separate, descriptive metrics.

On the independent Tampere archive, combine official Training and
Test files and exclude all reference rows with the query's device
label. Primary floor exact accuracy includes all 4,648 rows and has
a device-balanced summary for the 15 labels with at least 81 rows
identified from the metadata preflight. Secondary sensitivity excludes
query calendar day as well as device label from the reference library.
This is not the official split. No score-based tuning, position or
date inputs to ranking, or output of individual location or device IDs.

Use the earlier 714 UJI unseen-device queries with the original
training split and compare to the pinned diagonal results. Those
diagonal outcomes were already known; crossed cells are a diagnostic,
not a new confirmatory UJI test. No new waveform measurement.
