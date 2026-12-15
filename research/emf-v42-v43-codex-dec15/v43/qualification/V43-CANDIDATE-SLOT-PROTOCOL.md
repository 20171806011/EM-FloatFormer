# Cold V43 same-budget candidate-layout contract

No study-data generation, Qwen, model weight, actual connected bank,
GPU, training or external delivery is authorized by this document.
The included test uses only hand-authored numerical fixtures.

## Interventions

Same actual observed I/Q, same immutable 14,024-byte parent,
same 83 physical features/candidate/block, same posterior and 12
ordered blocks per event/ref. Two physical events in main = 24 tokens;
one independent late reference = 12; 896 coordinates per token in
both routes. This is 129,024 bytes at FP32 (64,512 at BF16), and the
same number of native sequence/KV positions, before common text roles.
Both routes use the exact same parameter table W [896,83], bias [896],
75,264 scalars. Compute all three padded candidate affine+tanh
projections once over this table in both routes and therefore match
the leading dense forward arithmetic. Report actual latency rather
than imply identical reduction costs.

MIX is the original posterior-weighted sum of all candidate vectors.
SLOT uses each occupied candidate's own disjoint coordinate band at
each chronological block: 1 -> 896, 2 -> 448/448, 3 -> 299/299/298.
Multiply band k by active-candidate count times its own saved
posterior; scale factor restores the native order of magnitude when
vectors and weights agree. No changes to clock estimate, waveform data,
posterior hypothesis set, apparent classes, token sequence, or branch
labels. One active candidate takes the exact MIX route, not an
under-filled slot. Preserve candidate order as provided by estimator
in the base route; require a separately blinded permutation of
candidate+weight pairs as a control. A physical weak condition must
not be represented as an index or extra marker in the prompt.
Both use identical input waveform/analog bandwidth by construction,
identical digital word count/dtype and output channel usage. That
does not equate Shannon capacity or usable rank after actual finite
precision: those are quantities the proposed test is meant to probe.
Measure usable/nonzero width, numerical quantization and RMS in any
future actual comparison. Fixed RMS, strictly after projection, is a
separate intervention; zeros remain zeros.

Raw Qwen outcome cannot be inferred by changing the format of an
already trained connector at inference and calling resulting decline
a format bottleneck. A future true comparative fit would require its
own authorized, paired preprocessing, model, budget and stop lock,
or stay a native-free structural diagnostic. No such run is ordered.

## Seed-disjoint weak-clock challenge intake, prospective only

This is not permission to repeat the original phase-0.6 confirmation
recipe or enlarge any old set. Future producer preregisters this
physically distinct common-grid family, with two strata and no
output-based re-draw. Each is one fixed 192-root campaign with
independent salts/content, 8/12-SPS possible clocks, 768-sample
packet and independent circular noise of sigma .45. Place two
packet-specific events at independently randomized separated windows
as in the cold low-clock generator; use new payload code spectra and
an independent onset/noise/carrier per mother. The shared candidate
clock grid has 24-sample epochs. These are intended low-clock
observations, not manually set posterior probabilities:

1. Boundary tags at beginning and end: dual pilot at epochs 0/1 and
   30/31, calibrated 0.55/0.65 phase fractions assigned to early/late
   tags by an independent balanced bit. Independent data epochs carry
   the shared payload. Thus the latter observation breaks the
   centrally coherent single-tag confirmation recipe.
2. Fractionally sampled interior tags: same physical pilot energy in
   epochs 1/2 and 28/29, same disjoint phase-fraction assignment,
   envelope re-sampled causally as (1-delta)*s[n]+delta*s[n-1],
   delta=.25 or .55 preset balanced across mothers, then exact
   whole-packet RMS matching. Keep calibration about the analog
   apparatus outside the ordinary host input. The two true seeds
   per reference and its unrelated/one-logical-epoch-edit peers use
   independent same-law channel/noise and matched positions, lengths
   and power. No model or output criterion tunes the above.

Do not run those campaigns, or commit secret future salts, in this
cold test. First precommit exact generator and disjoint seeds if
authorized. Select solely on the blind original codec's *period
grouped* mass at or below .90 and its two leading distinct candidate
periods exactly 8/12 (harmonics/other pairs separate), before
any native or test reader outcome. The independent nuisance-calibrated
raw reader checks both truly matched/foiled measured slots and
reports readable and unresolved separately, not selecting based on
either candidate path's result. Keep full untouched denominator; if
fewer than 16 raw-readable enrolled independent roots in a stratum,
record insufficient real ambiguity there and do not fill from
exploratory roots, tweak settings, or call it a low-confidence pass.
Actual reproducibility must bind the producer/resampling law and
separate polarity/raw tolerance rules before accessing any study data.

## Required same-parent counterfactuals and reporting

Fix immutable prefix, prompt and physical metadata. In disjoint forks
replace only the 12-token late capture amongst true event0, true
event1, same-class difficult near foil and same-profile wrong-mother
capture with an independently observed message. Require both true
locations to genuinely switch (128-wide interval overlap >=96),
both wrong refs actually rejected, never treating invalid as reject.
Equal 768-sample length, power law, class balance, independent capture
noise and role order randomized before truth. Keep the native typed
labels outside both numerical tensor builder and classifier. Time-slot
or candidate rank is not a query-code identifier. Truly unmoved events
and physical swap/move pairs use the same fixed prompt and support. A
power/position-only surrogate, evidence zero after connector bias,
wrong-mother main, and timestamp-preserving candidate+weight
permutation are predeclared controls, retained even on failure.
Candidate permutation comes from a separate precommitted nuisance
stream independent of class, branch membership, positions or code.
Report score deltas under that swap, not removing disappointing cells.
True/near/wrong capture assertions are paired method checks, not
additional independent mothers.

The structural collision fixture constructs two different unordered
opposite-sign hypothesis sets that cancel under an odd hand-authored
map; slots retain differences. It is a mathematical counterexample
to universal mixture injectivity, not a physical collision observed
by either real checkpoint or proof the proposed format solves native
I/Q. Report whether a future semantic effect follows actual evidence
and survives RMS/clock-rank shams, not whether one arm wins after
changing thresholds or adding capacity.

