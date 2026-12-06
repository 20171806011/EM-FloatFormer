# Does restoring spectral phase fix the hallway ranking errors?

**Not with the tested delay-search readout.** On the already revealed
hard cross-path hallway cohort, the per-tone spatial score got 37/56
near/far comparisons right. Giving the decoder full original spectral
phase and letting it align a frequency-linear phase ramp still gave
37/56: **two wrong answers became right and two right answers
became wrong**. In this replay, storing the discarded phase just to
run this readout does not buy aggregate physical accuracy.

These are the same diagnostic [hallway cases](../dec06_hallway_cache_holdout/README.md),
not a second holdout. All three score variants see the same 64 original
tones, the same two arrays and the same full candidate records, with
no encoder limitation. They differ only in how they combine the
complex cross-products c_k across tones in each array.

| Original CSI cohort | Raw coherent | Delay-aligned, 64 bins | Per-tone spatial | Delay changes vs per-tone |
|---|---:|---:|---:|---:|
| Easier cross-path | 49/66 | 57/66 | 57/66 | 2 fixed, 2 harmed |
| Easier repeat | 12/15 | 12/15 | 13/15 | 0 fixed, 1 harmed |
| Harder cross-path | 33/56 | 37/56 | 37/56 | 2 fixed, 2 harmed |
| Harder repeat | 10/14 | 8/14 | 8/14 | 1 fixed, 1 harmed |

The [publisher of dcxx](https://dichasus.github.io/datasets/data/dichasus-dcxx/)
warns that reference phase and time offsets can vary. In a synthetic
manipulation, adding independent on-grid delays and phase offsets to
records left the delay-search and per-tone similarity values unchanged
to within 10⁻¹², as expected. Raw coherent accuracy on the hard cross-path
cases fell to 26/56 under that manipulation. Independently scrambling
the phase of each tone left the per-tone score unchanged; delay-search
then scored 34/56 on that group. Neither synthetic stress identifies a
real calibration error or the cause of the 19 original misses. The
estimated-delay comparator is a 64-bin search, not all possible
timing corrections or physical readouts.

The JSON also gives single-array diagnostics without selecting a
winner: on the harder cross-path group the north array's per-tone
score was 40/56 and the south's was 32/56, versus 37/56 averaged.
That is a reason to test view relevance prospectively, not a reason
to pick the north array based on these already scored labels.

## The current memory really can erase a different answer

Here is a separate exact counterexample, not a model of hallway distance.
Use three consecutive occupied tones with one common unit spatial
direction v. The possible old anchors are A=(v,v,v) and B=(v,v,−v).
The two late comparison candidates are exactly A and B in both worlds.
After per-tone pivot rotation, both anchors have the same vectors,
scales and residuals, so all the cache fields coincide. The executable
test places these three tones in the current layout with zeros elsewhere
and verifies equality of the packed fields at 2, 4, 6 and 8 bits.

The per-tone comparator scores both candidates 1. Under delay-aligned
coherence, self matches are 1 and cross matches are √5/3. Indeed
the cross polynomial is 1+z−z²; on z=e^(it), its squared magnitude
is 1+4 sin²(t), and the maximum occurs at z=i or −i, both visible on
the 64-bin grid. The correct matching candidate is different between
the two worlds, even though the cached anchors are indistinguishable
at arbitrarily fine spatial precision. In this specific two-world case
one additional bit suffices: a three-tone closure has opposite signs.
It is invariant under multiplying tone k by a common offset times
z^k, because the exponents cancel. This is not a general one-bit
scheme for arbitrary spectra.

Thus the score can miss evidence that the codec also discards, but
that does not imply the discarded evidence solves the particular
physical ranking problem here. The next priority is not to enlarge the
current cache just for this delay score.

## Verify

Use the parent dcxx input manifest and
`LEAN=/path/to/lean ./verify.sh /path/to/hallway-inputs`.
Lean 4.19.0 kernel-checked exact four-point integer evaluations,
the cross-versus-self comparison, the sign closure and the sign-pivot
collision. The continuous maximum is the elementary written proof above.
Replay JSON lists both transition directions and separate cohorts;
no pooled independent sample, significance claim, online
measurement, or energy inference. The raw and synthetic transforms
are diagnostic comparisons on the existing data, not external transfer
evidence.
