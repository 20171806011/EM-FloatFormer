# Locked replay definition before scoring

Exact top-1 Jaccard with stable row-order ties and no-zero-overlap
readout. Every reference uses the fixed top-16 AP mask. Query AP IDs
arrive in strongest-first order. The final size k=min(16,available)
is known for free. For prefixes 4, 8, and 12, pick the positive-overlap
incumbent using the final k. Compare it with every eligible reference
under all size-k completions using the common-tail bound, against
independent min/max overlap bounds. Evaluate exact reference and
sufficient same-floor certificates. No RSS reranking. If not certified,
disclose the remainder to reach the full readout. No work saved in
obtaining radio observations is assumed: these are already recorded.

Use UJI's 714 official validation records whose device labels are absent
from its training set and Tampere's complete 4,648 leave-device-label-out
records. Both archives previously used in the lookup study; this is a
new readout and disclosure test on those archives, not a fresh external
confirmation. Score agreement with full readout and physical label
separately. For sequential stopping report mean disclosed IDs, mean
full-gallery passes, and exact cert/actual agreement. Reveal no
locations, individual IDs, or raw scans in publication.

Audit correction: the “actually shorter” denominator caps the final size
at 16; the first computation omitted that cap in the summary-only flag.
No decisions, certificate flags, early-prefix rows, or cost results changed.
