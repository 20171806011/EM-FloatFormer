# Stage 14 amplitude: public route-matched controls exclude a direct metadata shortcut

**Decision.** The archive already distinguishes a fixed
coordinate/mask/header shortcut from usable waveform-dependent
evidence in the **CPU fixed-slot refit**. Acute removal of all
non-query pools, including every direct metadata token, preserves
the high pair score. On the same waves and fixed weights, changing
which interval is queried reverses both output signs in at least
**505/512** ordinary and **453/512** held-template pairs that were
correct under the original query. This is not a per-ID recovery
of those successes or a proof that every global-RMS shortcut is
gone; the archived routed spectral tokens themselves encode page RMS.

## What is actually matched

The [public GPU pair ledger](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/results_phase1_option_a/phase1_option_a_per_pair_records.json)
and [GPU summary](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/results_phase1_option_a/phase1_option_a_report.json)
are not the new route-control experiment. Instead use the
[public CPU F.A1 archive](https://github.com/20171806011/EM-FloatFormer/blob/5cf2e3d9f02c168fa2fa9560059516bb89f3a0af/research/stage14_open_signal/results_phase1_option_a_cpu/phase1_option_a_cpu_controls_report.json).
The source at both commits pins the same generator, frontend, and
coordinate builder (Git blobs e2bd212f…, c2293e5e…, 5e5591e1…).
Both reports use the same frontend checkpoint SHA, and
[CPU generation](https://github.com/20171806011/EM-FloatFormer/blob/5cf2e3d9f02c168fa2fa9560059516bb89f3a0af/research/stage14_open_signal/phase1_option_a_cpu_controls.py#L1370-L1391)
uses the same split family, generator defaults and 512 examples of each
pair position. The two original GPU lists contain exactly their
namespace's 512 sequential IDs, with 64 instances of each template.
But the CPU reader is [refit separately](https://github.com/20171806011/EM-FloatFormer/blob/5cf2e3d9f02c168fa2fa9560059516bb89f3a0af/research/stage14_open_signal/phase1_option_a_cpu_controls.py#L1163-L1169);
matching checkpoints and report accuracies do not establish identical
CPU/GPU reader weights or identical tensor bytes. The comparisons
below join only arms within one CPU panel.

[Original amplitude twins](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L391-L423)
swap high/low amplitudes on the same two intervals, using a shared
noise draw, metadata record, carrier settings and full valid length.
[Both members actually receive the same ordered interval tuple and
metadata record](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L587-L628).
Thus their [coordinate features and masks](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_legibility_probe.py#L1426-L1480)
are equal within each pair; the mask is derived from valid length,
not signal activity. A deterministic per-member read of only those
and static acquisition fields cannot output opposite labels for a
pair. Coordinates can still tell the successful reader **which**
signal token to use. The held template reversal places interval B
physically before interval A and changes durations/envelopes
([template definitions](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L186-L225)
and [taper switch](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L382-L389)).
It is a synthetic held-template control, not an independent device or recording.

## Frozen route intervention and exact aggregate certificate

In the CPU refit, factorization to Wrows19 changes no BF16 output
signs. The [acute ablations](https://github.com/20171806011/EM-FloatFormer/blob/5cf2e3d9f02c168fa2fa9560059516bb89f3a0af/research/stage14_open_signal/phase1_option_a_cpu_controls.py#L1232-L1250)
reuse those weights and bias, zeroing either slots 0–14 or 15–18.
The [routing matrix](https://github.com/20171806011/EM-FloatFormer/blob/5cf2e3d9f02c168fa2fa9560059516bb89f3a0af/research/stage14_open_signal/phase1_option_a_cpu_controls.py#L390-L423)
routes direct metadata to slots 11–14; slots 15–18 use **only** raw
and spectral tokens with query-interval overlap weights. They do not
peek at exact interval RMS or the target. These are pooled overlapping
tokens, not a certified exact crop of physical samples. This is stronger
than a comparison between separately trained models: the acute routed
and unrouted outcomes come from the same refit.

| CPU BF16-input panel | Full Wrows both correct | Only routed acute | Only unrouted acute | Full and routed correct, unrouted not: at least | Routed-only A/B swap member flips | Routed originally correct and both signs flip: at least |
|---|---:|---:|---:|---:|---:|---:|
| Ordinary (512 pairs) | 473 | 510 | 174 | **297** | 1019/1024 | **505** |
| Held template (512 pairs) | 303 | 484 | 0 | **275** | 993/1024 | **453** |

The [A/B swap](https://github.com/20171806011/EM-FloatFormer/blob/5cf2e3d9f02c168fa2fa9560059516bb89f3a0af/research/stage14_open_signal/phase1_option_a_cpu_controls.py#L936-L972)
only exchanges the two interval coordinate blocks, holding the raw,
spectral, metadata token tensors and masks frozen. The task's ordered
amplitude comparison would reverse its truth when its two interval
roles are reversed; no underlying waveform or physical acquisition
was changed by this control. The numbers above use observed
**sign flips**, not an unseen intervention truth score. At most
5/31 members do not flip, so no more than 5/31 pairs can spoil
an originally correct twin's double reversal. Also, among \(N\)
matched pairs, \(|F\cap R\cap U^c|\ge |F|+|R|-N-|U|\) for full,
routed, and unrouted success sets. These are exact aggregate lower
bounds. CPU paired logits/outcomes are in memory during scoring but
[are not written to its public report](https://github.com/20171806011/EM-FloatFormer/blob/5cf2e3d9f02c168fa2fa9560059516bb89f3a0af/research/stage14_open_signal/phase1_option_a_cpu_controls.py#L1415-L1432);
no exact list of the successful IDs can be claimed.

The GPU ledger's name **swap** refers instead to a
[full donor-waveform replacement](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L679-L754)
at fixed recipient coordinates/metadata, with fresh feature
encoding from that donor. All 512 donor IDs per split attach to
different originals of the same template and stratum; the recipient
and donor label orientation differ in 262/256 pairs. The archived
shallow swap predicts \(+,+\) for all, so both-correct is 0 under
either labeling. This is not the CPU query test and applies to
a collapsed reader.

## What remains missing

The token named metadata is not purely fixed status.
[Metadata token 3](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/iq_frontend.py#L555-L573)
gets page RMS calculated from the **actual** valid waveform
([calculation](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/iq_frontend.py#L692-L708));
it is the only waveform-derived metadata feature there. Unit-vector
encoding and orthogonal projection do not inherently cancel its
directional code. The [spectral header also includes this RMS
code](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/iq_frontend.py#L467-L479),
and page power also enters its spectral normalization/floor. Raw
tokens use local companding with explicit local gain coordinates.
There is no global waveform normalization that silently removes
all scale. Thus even the routed acute test does not certify independence
from every possible global-summary cue inside signal tokens. The
GPU donor swap changes waveform-derived RMS concurrently with the
raw/spectral signal, and the metadata-only GPU arm is separately fit.
The word "equal" in the GPU metadata summary is an amplitude
default flag, not a measurement: its actual pair equality test
[only runs on timing](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L2571-L2583).

The existing 512/512 inverted-DSP amplitude control does show
physical interval amplitude is available after reconstruction of
the full BF16 raw slice, but it uses the example's exact supplied
[query intervals](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_legibility_probe.py#L1195-L1202).
It does not localize what the refit internally used. For the stronger
claim of **local amplitude-distribution** use, the missing arm is
the successful frozen comparator on a lawful within-parent amplitude
reassignment with unchanged calibrated global RMS, positional
status, interval definitions and mask, and stored paired outcomes.
Erasing metadata alone would not enforce that control. No such
same-head RMS-controlled arm or per-ID CPU outcome ledger is in
these pinned public artifacts.

## Reproduction

Save the three public JSON inputs above as public-pairs.json,
public-report.json and public-cpu.json. No archive is copied here.

~~~sh
python verify.py public-pairs.json public-report.json public-cpu.json | diff - exact-check.txt
lean --trust=0 -DwarningAsError=true MatchedCounts.lean | diff - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The script verifies all three original Git blobs and checks the exact
GPU IDs and aggregate CPU bounds. Lean 4.19 verifies the generic
list-count intersection and double-flip bounds, deterministic
equal-cue impossibility, and fixed integers; external wiring/format
interpretation and source audit are not Lean claims. No new or
re-run model behavior, held RF qualification, or native changes.
