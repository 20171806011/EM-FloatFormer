# V39: clock-aware soft symbols from a single capture

Parent: V38 no-go and local carrier-phase repair
[e01727a](https://github.com/20171806011/EM-FloatFormer/commit/e01727a00068938deb2e124c9284df69b7c03e6f).
V39 keeps the number and duration of the synthetic bursts known and
tests a full-rate blind clock, timing, carrier and generic-channel
estimator before committing to one sealed parent. Its conditional
soft evidence and marginal weights are not claimed to be calibrated
Bayesian posteriors. Only a late reference's own independent observation
can enter its branch.

On 64 independent mothers in each primary condition (standard 20/8 dB,
slow 8/12 samples per symbol, held-only 6/10 with continuous phase and
timing, off-bank CFO, sweep, and pulse / weak two-path), R_CLOCKMIX is
64/64 strict: 512/512 true actual regions, each class 256/256, each
absent family 512/512 rejected and no false admissions. The paired
layouts and references are not additional independent samples. The
old 9,472 B V38 repair gives 33/38/1/2 strict mothers of 64 in the
same held 8/12/6/10 conditions. Held-only 6/10 were unseen in development,
but already in the physically specified integer-search support 4..12.
Former cross-generation comparisons are not at equal byte budgets.

The 14,024 B candidate and HARD_MAP use identical stored parent bytes.
HARD_MAP and the RAW_MATCHED 65,536 B full-I/Q comparison match its
actual output decisions, regions and class outcomes on the nine
primary cells. Thus this run does **not** show that keeping a mixture
of clocks is necessary; the newly robust readout may be driven by
the blind estimator and symbol evidence sufficient for the tested
signals. The oracle is nonqualifying; it receives only a true period
and unassigned clock/initial-phase hints, not true intervals, messages,
classes, simulator carrier trajectory or channel taps. It passes
the primary gate; this is not a general bound on identifiability.
At nominal 0 dB all four new arms reject all true references (512/512)
while the top clock can remain correct. No claim of physical impossibility
or universal low-SNR performance follows.

Prelocked dev/held contain 64/640 independent mothers, 7,040 distinct
synthetic content digests, no clock6 or clock10 in dev. No training for
representation. Primary exact no-false-admit point result does not bound
the population error below 1%; 0/64 gives one-sided 95% upper 4.57%.
Sample-wise phase-erasure keeps magnitudes and coarse regions on a small
preselected 4-mother control; classes fall to 4/8 and all 32 absent
branches falsely admit. Do not turn this small control into a single
standalone power matched population trial.

The checked representation readout had wall 39.013 s + 414.431 s,
one CPU/thread each, peak 61,272,064 B (process RSS, not stored bytes).
No hardware, RF recordings, CUDA, G2, LoRA, or extra charge. Host
has a separate conditional stage and must be interpreted separately.

## Conditional frozen Qwen stage: NO_GO

The representation passed and hence authorized this bounded native
host test. Freeze base Qwen2.5-0.5B revision
060db6499f32faf8b98477b0a26969ef7d8b9987. The shared 517,888-parameter
projection maps the estimated continuous soft-symbol/variance/position
statistics to two event tokens plus each late reference token; no
deterministic decoder result, case condition or truth enters the
host input. The same immutable 14,024 B evidence source is used on
later branches. The two continuous host KV tokens cost 49,152 B
per live cache separately. This is not a combined memory/energy
improvement claim.

Only the projection was trained: 16 updates on 28 independent
host-development mothers; CE targets for class, position and
true/absent reference outputs. Actual native metric test: 72 new
mothers (8 × 9), 24 outputs per mother and 1,728 full-vocabulary
first-token choices. Parent caches and frozen Qwen digest checked.
Only iid same-class absent queries and two equivalent phrasings
of the key true/absent queries enter the host negative/style gate,
not the representation stage's more difficult edit families.

**0/9 host conditions passed.** Strict 0/72, class 0/288, direct
regions 0/288, true reference intervals 1/576, correct rejection
1/288 with 4 false admissions, genuine swap and movement each 0/72,
same-fork revision 0/144, equivalent true and absent wording each
0/144. Of 1,728 outputs, 1,702 do not satisfy the prelocked single-
token alphabet (including 685 emitted space tokens). These are
invalid, not correct abstentions. Only two raw outputs are correct.
This is a clear negative for this short native typed-output and
projection path, not proof Qwen cannot read any RF encoding or that
another allowed output interface would also fail.

A first attempt loaded the exact model then hit a CLI variable-name
collision before any update or blind sampling. Only that mechanics
was repaired; the same sole projection/seed/16-update plan was
rerun successfully within the original allocation. An official
post-run per-class aggregation KeyError was also corrected in a
separate replayer by summing the union of exposure keys under the
same denominators/gate. No model or dataset was rerun for scoring.
Independent code agreed with the corrected official score. Wall
19.410 + 177.029 = 196.439 s for host attempts; combined with the
representation producer stages ≈649.88 s before small preflight/
offline audits. Host peak RSS 3,292,397,568 B on three CPU threads,
0 GPU/charge, no field data. Do not admit independent recordings.
Next test should isolate native answer-format production on held
text controls, then test causal late evidence uptake with a better
shared interface while leaving the accepted representation intact.

## Replay archives

- [Representation part 00](v39-representation-execution.tar.xz.part00)
- [Representation part 01](v39-representation-execution.tar.xz.part01)
- [Representation part 02](v39-representation-execution.tar.xz.part02)
- [Native host archive](v39-host-execution.tar.xz)
- [Published file hashes](SHA256SUMS)

The first three files are parts of one complete XZ tar, not summaries.
Download all of them, then concatenate in filename order and extract:

    sha256sum -c SHA256SUMS
    cat v39-representation-execution.tar.xz.part00 v39-representation-execution.tar.xz.part01 v39-representation-execution.tar.xz.part02 > v39-representation-execution.tar.xz
    tar -xJf v39-representation-execution.tar.xz
    tar -xJf v39-host-execution.tar.xz

SHA-256 of the reconstructed representation archive:
`3f4b490fde6f72469bcdccf94679962bafd11ed1dd4bf5f66aace6767ef6d229`.
Both directories contain exact sealed ledgers, separate audit scripts,
role and condition summaries, locked sources and scope notes. See
their EXPORT-NOTES.md files for offline replays without model inference.
No checkpoints, fitted arrays, waveform recordings, live caches,
hidden states or credentials are included.
