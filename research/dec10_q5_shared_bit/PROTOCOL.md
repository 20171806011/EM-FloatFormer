# Q5 lock: one frozen bit, a short pulse location and a thirty-second phase relation

Freeze before decoding numeric samples at these new target intervals. Reuse all
24 hash-pinned BRAMS public receiver WAV files (six stations on each of four
archive dates) from prior Q12 and BRAMS localizer sourcing; no new file or tile
selection based on any trial value. Read original first-channel signed 16-bit
PCM using the published sample rate. Treat multiple rotations, six stations
and different windows from one date as grouped/reused evidence, not independent
experiments. Nothing in the source manifest certifies a natural event.

Define every time relative to the first decoded PCM sample, with zero-based
sample index floor(time * sample_rate). Public short decision menu: a raised
matched burst of exactly 128 samples occurs in exactly one of the two slots
starting at 50.500 or 50.625 seconds. Each slot template is an L2-normalized
local cosine at bin 13 of 128. Question S asks which slot (+1 for the later);
no absent event or unbounded search is scored. Long question R asks if two
injected tones at 21.000 and 51.000 seconds have same (+1) or opposite (−1)
sign. Each tone occupies 1024 samples, bin 149 of 1024; phase is relative to
the prescribed local waveform at that window's start. The common hidden
early polarity G is independent and the target is the product of the two
injected signs, not a natural source, Doppler interpretation, or direct
old/latest difference score. Long start lag is 30.000 seconds. All four
supports are disjoint. Short support duration and template frequencies are
computed from that file's sampled timebase, not inferred analog timing.

Earlier, before the earliest allowed pulse/pilot, take 64 fixed calibration
slots at 1 + j/4 seconds, j=0..63. Short background contrast is the second
minus first local projection in two 128-sample windows separated by 1/8 s
from each calibration slot. Long background projection uses one 1024-sample
template at each calibration slot. For each of these two quantities use
median as baseline and max(1 PCM count, 1.4826 × MAD) as an RF-score scale.
No test labels used, no refit on scored target tiles or across held dates.
Use this same per-recording prefix calibration before reading its target
windows. The 24 parents are whole groups for scoring; this is not a
train/test split of a learned host.

Create all 16 rows per parent: two S signs × two relation signs × two common
early signs × two public receive-quality modes. Add a positive short template
at the S slot only. Early long amplitude is 2 times its calibrated scale.
Two modes give (short amplitude in units of the short-contrast scale,
late long amplitude in units of the late-projection scale) = (2, 1/2)
or (1/2, 2). Actual early long sign is G, late sign G*R. Each mode has all
labels equally often; the encoder is allowed the amplitude schedule as
public calibration, never the target signs or slot label. It supplies
no numeric or mode information to the decoder. Templates are added
in float64 over the *real* recorded background, no raw WAV is altered
or republished, and no new physical observation is claimed. No digital
background subtraction from test windows is admitted to the encoder.
Report the actual injected/recorded time-domain RMS ratio per support,
not just the unitless matched scale. Keep every row regardless of whether
the intended event is experimentally difficult; no tie exclusion.

Front-end score: use calibrated short difference magnitude and signs via
mS = tanh(A_short * (project_2 - project_1 - median_short)/scale_short^2);
for long use mR = tanh(A_early * (project_early - median_long)/scale_long^2)
times tanh(A_late * (project_late - median_long)/scale_long^2).
On the actual background these are fixed soft scores, not certified Bayes
posteriors or proof of Gaussian/independent noise. The zero threshold for
any sign is inclusive (+1 on tie). Fixed codecs have frozen memory:
shared 1-bit sign(mS+mR), decode that same sign for either question;
dedicated short/long 1 bit sign of its score, with other question default
+1; zero waveform baseline both +1; 2-bit both signs as unequal-budget
reference. Identical front-end observations for all legal comparisons;
specialist code cannot leak unserved bit or select differently when asked.
A fixed ± contrast could use the same mechanism theoretically; do not pick
the better diagonal after held results. Score both questions on every row from
the exact same encoded memory; no archive consult by decoder. Comparisons
target terminal state, not peak ADC/work buffers, runtime or energy.

Evaluation: export actual digitally edited sparse sample supports first.
Order blinded episodes by content/receipt digest, with only planned mode and
prelude scale available to fixed encoder. Commit both shared and control caches
before computing a second independent truth/receipts pass. The scorer can
subtract original and modified tiles to verify exactly one inserted short
pulse, confinement and independently signed late/early relation using a
different direct sum; verify this matches the balanced injection labels.
Do not make the truth product depend on noisy received predictions or
the treatment metadata. Evidence timings are incrementally recorded; raw
first-read work buffers are not in the 1-bit observation. Export whole
file receipt IDs and the per-policy joint/average scores by file/night/mode.

Describe an across-these-nights boost only if shared mean two-question
accuracy strictly beats both 1-bit specialist means in **each** of the
four archive date groups as well as pooled (these are descriptive finite
tests, not significance or a population claim). Independently report the
simultaneous both-correct rate and compare with the 1-bit combinatorial
ceiling / 2-bit reference, never reinterpret averaged success as jointly
correct explanations. Failure to pass is a result; do not retune timing,
templates, mode proportions or spectrum for this archived sample.
