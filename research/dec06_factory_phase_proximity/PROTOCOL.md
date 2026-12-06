# Locked before scoring CSI

Use the seven ARENA2036 adxx day-2 files ad10, ad11, ad12, ad13 (no wall)
and ad21, ad23, ad27 (metal reflector). Files keep their published labels;
ad23 is only the second segment of its trajectory, no first segment is
scored. Use 16 cached 2 MiB byte ranges at fractions j/17 for each file.
Check each position timestamp's actual closest known tachymeter age
≤0.08 s. Use all complete valid records in those ranges (usually three);
one timestamp-middle valid anchor per range. Never use a reference from
the anchor's own source file. Sample one near and one far reference
from each eligible target file, using fixed independent RNG streams;
the two references are always from the same target file. The distances
are horizontal; no estimation of pose from CSI is allowed into the
selection. Use the paired distance bands already measured in the
metadata-only preflight: near ≤0.6 m for the strict cohort; separate
broad proximity arm ≤1.5 m; far 2.5–7 m in both. The broad cohort cannot
certify literal same-position revisits. Do not tune gates or scores.

Show no-wall/no-wall, reflector/reflector, and cross-state comparisons
separately. Require at least eight unique anchor ranges and two unordered
file pairs in a cohort before emitting scores. Report both the raw pooled
triplet counts and per-anchor macro accuracy. Do not rank a cohort that
fails support. Per-pair sample counts and grouped performance remain
descriptive, not independent draws. Do not claim causal effects of
adding the reflector.

Same four scores as the laboratory phase-ramp ladder; 64 regular tones
and 16 antenna columns per documented array. Compare raw CSI and
publisher-supplied per-file CPO/STO corrections using the documented
formula. No fitting or selection by calibration score. Check amplitude
score invariance under this unit-magnitude calibration. No artificial
phase injection in this round. Record all checksums and source IDs.
