# V43 low clock-support synthetic mini-lab, fixed before observations

This is synthetic, one CPU, no Qwen, GPU, training, previously hidden wave
data, network or externally shared output. One frozen grid; no retries,
seed exchange, threshold changes, or calibrating settings from outcomes.
No result from this experiment is a physical receiver guarantee.

## Mechanisms and predetermined cells

- Orthogonal mix: each of two separated measured recording bursts contains
  two independent real BPSK streams at 10 and 12 samples/symbol. They
  occupy two orthogonal quadratures under one random common carrier axis;
  each has one independently captured true reference and an exact
  two-fine-symbol foil reference. Both transmitted streams are positive
  identities, not target vs secret nuisance. In main, energy share is
  alpha for the real 10-SPS stream and 1-alpha for the imaginary 12-SPS
  stream; fixed shares 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8 crossed
  with complex-noise sigma 0.32/0.45, 8 independent roots/cell. An
  orthogonal amplitude superposition has identical unit instantaneous
  clean power, regardless of data or share.
- Common-grid dual pilot: two physically different plausible clock
  periods 8/12, with payload epochs on their common 24-sample boundary.
  A pilot in each burst has two 24-sample blocks, with a true unit-modulus
  phase transition spanning the interval between the two proposed
  boundaries, never a made-up posterior. Pilot phase-in-interval equals
  pi times a fixed fraction j/10, j=0..10; crosses sigma 0.25/0.35/
  0.45/0.55 at four independent roots/cell. Reference carries the same
  pilot and independently noisy phase/channel, then either the same
  30-symbol logical payload or one changed shared payload group. This
  nearest available shared-grid foil is a different physical severity
  than orthogonal-mixture edit2, not pooled as if equal.

Each cell acquires one two-event 8192-sample main and independent 768-sample
late observations. Early/late start positions have broad continuous
integer support and are independent of true-vs-false late roles. Every
true/foil pair uses the same actual parent and candidate slot, profile,
support length and signal-energy law; order independently permuted. The
main noiseless power envelope is exactly one within any packet for both
mechanisms; all true/foil clean references also have equal sample power.
Circular Gaussian observations have the same magnitude law conditional
on any unit-modulus clean symbol. A whole-record RMS normalization equalizes
each observed late reference; no label-specific speech or choice of stride.
Both synthetic BPSK payload mechanisms are narrow and do not test all
modulations. Code-space SHA checks forbid collisions rather than redrawing.

## Enrollment, independent readability, and score chronology

Before any V39 late answer, collect the unmodified blind V39 codec's main
hypotheses. Sum posterior probability of entries with identical integer
period so repeated codes for one clock cannot fake ambiguity. Enroll each
slot only if at least two distinct periods have strictly positive supported
mass and max aggregated period mass <=0.90. Report the weaker top-individual
hypothesis condition and period coverage separately. Full fixed grid
coverage and all failed-to-enroll roots are retained. No filtering based
on native, hard-top, or V39 late scores, no waveform feedback from V39
likelihood is used to alter the settings.

An independent raw comparator has a separately stated nuisance
calibration: common carrier of the recording, the captured reference
carrier and its configured quadrature/period or shared logical grid.
It estimates both event locations by full sliding raw energy, not true
onsets or V39 128-sample candidate bins. It reads both candidate payloads
and exact phase-gauge-equivalent words, and actually rejects if neither
matches. It has no label, code word, target event, expected interval,
V39 feature, or prior at inference. Condition this independent calibration
result as raw-readable vs raw-unreadable solely as a separate reporting
stratum, after the posterior enrollment. It is an oracle in nuisance phase
and clock only, so it does not itself prove label-free recovery with
unknown nuisance. This protocol cannot create a fake ambiguity by
modifying a stored posterior or reporting a near tie between codes of one
period.

For all admitted branches and both readability strata, freeze the
posterior enrollment and calibrated raw diagnostic before scoring V39
deterministic R_CLOCKMIX, same-parent HARD_MAP and matched RAW without
calibration. The primary report separates true location overlap >=96
versus actual absent rejection, false admits and abstentions. A mother
is the unit; references and slots are paired. Small numbers and
negative coverage results are not reliability certifications. Raw
waveforms are transient and not written anywhere. The CPU trial cap
is 180 seconds and locally sealed source, exact V39 frozen hash receipts,
generator constants and seed are bound before the first data call.

