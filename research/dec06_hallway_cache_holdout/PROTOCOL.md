# Frozen hallway holdout before reading score values

Use published dc31/dc32 (same lobby trajectory repeated), dc33/dc34
(different lobby traverses in the same nominal setup). Keep a fixed
12 2-MiB slices at j/13 per recording and valid tachymeter age ≤0.08 s.
One middle valid anchor per slice. For each other target recording
draw one horizontal near reference at ≤0.60 m and one horizontal
far reference in the same target file. Separate easy (2.50–7.00 m)
and hard (0.75–1.50 m) far bands, with separate fixed RNG seeds and no
reuse claims across bands. The hard distance band is a predeclared
test, not a tuning criterion. No CSI used for candidate inclusion.

Partition repeat dc31↔dc32 from cross-path (any pair involving dc33 or
dc34). Minimum six distinct anchor ranges in each group; otherwise
report no score. Retain file-pair counts and exact medians of distances,
with physical positional accuracy separate from agreement with the
full-resolution per-tone score. Body speed and heading are not matched.

Use the published two 32-element array assignments, 64 regular tone
indices, published raw CSI, no added calibration or training. Use
the same phase-quotient block codec with 4 and 6 bits per component,
now scaled per 32-element vector rather than per 16-element vector.
Keep candidates at full resolution and do not reread the anchor.
Report independent and shared-perturbation certificates at the same
bytes. Also score full-precision per-tone spatial and amplitude
versions, so a preserved ranking cannot be confused with a correct
physical answer. No parameter changes based on measured outcomes.
