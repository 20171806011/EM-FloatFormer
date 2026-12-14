# UWB-CROSS-64 | frozen before opening the recording tables

Scope: one locked benchmark about **which episode owns a calibration**.
Designed after reading the public data descriptor and record metadata.
The archive transfer was initiated before this document; no archived
range row, dictionary, split or score had been inspected yet. The hash
is an internal check, not a third-party registration. No development split,
tuning, retries with alternate anchors/timing, host, weights or GPU.
This is a statistic-level test on civilian indoor radio measurements, not
a raw-waveform test of a neural encoder and not a new physical acquisition.

## Dataset and stopping

Use only the original **static** survey/ranging tables from Touiti,
Valente & Filipe, Zenodo 24408981, version 1.0, CC BY 4.0.
Archive dataset-v1.0.zip, 225601455 bytes, published MD5
ca12084d867626d072161694704f9d83. Verify the archive and relevant
members against the supplied inventory before scoring. The authors
report 18 static sessions × 3 tag positions, 175023 responses, of
which 175019 yielded a range. Verify the session key, response
uniqueness, computed-response flags and arithmetic, whether individual
antenna coordinates reconstruct the published static trueRange, and
that the range reference is constant per tag/anchor/session to 1 µm.
Consult the field dictionary to bind column spellings only. Do not
replace the surveyed geometric answer with the firmware estimate, the
operator LOS label, odometry or interpolated robot position. Stop with
the first genuine schema, checksum, source availability or validity
blocker; do not obtain a second copy if the raw transfer fails. In that
case use only a clearly marked independent synthetic dry-run fixture.

Use A1 and A5, chosen for the shortest and longest documented scheduled
response delays, without ranking performance. Group by static session,
tag and boot. Within a boot use complete distinct cycles with a computed
response for both anchors, ordered by numeric cycleSeqNum. If more than
one boot exists use the one with the most such cycles, lexical boot-ID
tie break. For each of the 54 session×tag strata take **exactly the first
128** qualifying cycles, pairing i with i+64 for i=0,…,63. No pair reuse.
If any stratum lacks 128, stop rather than change the window or discard
a placement. Do not require contiguous original clock time, interpret
this as 64 eligible-cycle lag, not a specified number of seconds. No
exclusions by power, error size, clock offset, LOS, accuracy, or truth.
Archive-wide validity and provenance checks may inspect structural
metadata before trial generation. Keep outcomes unavailable to the
policy and withhold the score join until after predictions are sealed.

## Locked intervention and input budgets

A cycle's old record consists of exactly two signed, uncorrected ranges
(rangeWithoutClockCorrection) in A1,A5 order. Quantize each separately
to nearest millimetre with ties to even, signed little-endian int32:
8 bytes total, no learning. Freeze **one** such record per cycle before
the setting. After the write, ask for anchor J=A1 or A5; expose **one**
signed int32 correction (clockCorrectionMeters rounded identically) for
the chosen anchor, plus one byte of setting. Never offer the alternative
at that decision. Freeze the corrected signed int32 millimetre estimate
obtained by integer addition before the readout. Overflow stops. After
this write ask for the distance or whether it is strictly below 6 m;
the latter is secondary and cannot rescue a failed primary decision.
Each question can be replayed in either order from the same final four
bytes. Full-history comparator = same two old and single later analog
fields, same setting, same sum before rounding, never a laser-informed
predictor. It is an arithmetic comparator, not a Bayes ceiling.

For each pair i,h and setting J evaluate the entire 2×2 table:
X_i+C_i, X_h+C_i, X_i+C_h, X_h+C_h for that anchor. These are four
**counterfactual** replays, each with the same resource cap, not four
independent episodes. Matched = main diagonal. Crossed = off-diagonal.
Each old record occurs once in each condition. Each identical suffix
(J,C) is applied to **both** old records; even the exact distribution
of late messages within every stratum/setting is unchanged by swapping.
The policy never sees the origin/mutation bit. The later term was
captured in the original ranging response; the delay is an interface
intervention, not a claim of sensor rescanning or future channel change.
The clock term itself includes reply duration as well as oscillator
correction, so the test does not separate these mechanisms.

All policy stages are frozen arithmetic functions of the allowed message
only. No paths, truth, row numbers, session, identities, coordinates,
raw counters, unrequested correction, calibrated estimate, timestamps,
previous predictions or changing state. Shuffle wire rows before
decoding; require identical predictions after reversing the row order.
Scorer alone holds the matching map. Audit multiset equality on actual
serialized old and late values; no exposure of opaque join IDs to the
decoder. Old-only (ignore C) and correction-only (ignore X) controls
must have exactly zero paired contrast. Report their absolute errors,
but do not train alternatives. Reuse of the same physical fields is not
evidence that the archive recorded a delayed-calibration protocol.

## Primary score, decision, and falsifier

Use the geometric survey distance for that anchor rounded to nearest
millimetre, ties to even. Let L(z,y)=min(1000,|z−y|), in mm. For each
J measure Δ_J = mean(L_crossed − L_matched), giving equal weight to
both old packets, pairs, tags and sessions. No per-response independence
assumption. Report both anchors and all 18 session contrasts, not the
better arm. Narrow finite-archive null: correct episode ownership does
not improve this frozen decoder against the survey (Δ_J≤0); practical
witness requires **both** Δ_J>10 mm and **both** individually positive
on at least 12 of the 18 sessions. Nonpositive Δ on either anchor
contradicts the proposed two-anchor benefit. Other misses are no gate,
not evidence of equivalence. No p-value or causal hardware claim.

For sensitivity vary each tag/anchor survey reference **in common for
all its pairs** by any real offset in [−50,+50] mm (an analyst's test,
not a claimed metrological guarantee). Compute the minimum contrast by
the endpoints and all kinks of the sum of clipped absolute losses,
then combine minima. Label robust only if the same gates survive.
Rounded implementation versus unrounded arithmetic must differ by no
more than 1 mm per estimate, and the unrounded analog comparator is
scored separately on the same rounded geometric references.

Do not use squared-error improvement alone. For a fixed common y the
pair mean squared loss gap is exactly −(X_i−X_h)(C_i−C_h), independent
of y. Check this identity on every pair. Require a truth-dependence
control: changing the scorer's y alone to farther than 1 m from every
forecast makes the clipped gap vanish. An apparent positive effect in
the squared-only statistic is not sufficient. Data ancestry, identical
marginals, question order, byte budgets, negative controls and input
integrity are mandatory; any failed invariant stops the study. No
retrofitting after seeing the result, including an unplanned second
calibration lag.
