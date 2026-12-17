Fixed-wire certificate experiment using the previous factory file list,
frozen triplets and 3-, 4-, 6-bit tagged anchor format. Decode identical
bytes, keeping the same anchor and candidate counts and no rereads.
Certify the same per-tone full score as before. Compare the old separate
radius with the new shared-perturbation interval, intersected with the
old interval before summing. Report coverage and physical near-first
counts separately, no pooled strict/broad rate. No adaptation of codec
or masks from results.

Time the decoded-score plus certificate calculation, not file parsing,
packing, cache access or measurement. Use the 88 broad different-wall
four-bit cases (one fixed batch), 5 warmups, 31 alternating interleaved
measurements, one BLAS thread, median and quartiles. The timed function
returns the full lower/upper numeric arrays for either method; matched
identical arrays held in memory. Timing is descriptive CPU work, not norm
of the signal or an energy measurement. Exact numerical audit beyond
double precision, if run, is reported separately from the ordinary replay.
