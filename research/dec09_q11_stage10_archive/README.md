# Q11 archive overlap audit and a Stage 10 matched eight-record pilot

At the pinned public Stage 10 checkpoint, the donor swap holds **update_accepted**, not the full public status bundle. Only **58/256** Gate 1 swaps preserve both status bytes. Among seven evaluated/development input files, all four marginal amplitude-response/status bins are populated, but **no matched coordinate/status factorial** for the proposed old-window P1 probe is present. This matters for what the ablations identify; it does not change the published Gate 1 stop verdict. The replacement below is a small verified input fixture, not a new result about a neural host.

The reference archive is [Stage 10 Qwen at ea02fff](https://github.com/20171806011/EM-FloatFormer/tree/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/qwen). The [wire/target grammar](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/qwen/blind_inputs/PROTOCOL_SPEC.md) describes whole-packet donors stratified by SNR and trusted-update status. Archives here are public and fixed by [their manifests](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/qwen/blind_inputs/PUBLIC_MANIFEST.json) and by the additional hash list public_inputs.tsv.

## 1. What the available records show

The first 32 bytes encode two windows of eight complex signed-int8 U3 coordinates each; the last two are full flags and quantized alpha/mode. The native stand-alone trust bit is therefore only one component of what a host sees in the status channel.

| Native file | Rows | Donors preserving full two-byte bundle | Donors preserving trusted bit |
|---|---:|---:|---:|
| Gate 1 | 256 | **58** | 256 |
| Gate 1 recheck | 256 | 67 | 256 |
| Gate 2, first blind batch | 512 | 133 | 512 |
| Atomic dev | 256 | 65 | 256 |
| Composite dev | 256 | 61 | 256 |

Both causal-multi-query archives are counted separately in audit.txt; they use paired or step-specific fields instead of the universal donor swap. In Gate 1, 109 swaps change flags_1 only, 89 change flags_0 only, and 58 change neither. All 256 swapped packets are exact members of the 256 native Gate 1 packets: this is full-packet replacement, not a hold-status transplant. Gate 1's two erasure fields agree with their stated semantics in every row: one zeroes all bytes, the other zeroes exactly the physical block.

**The nearest existing controls do not close the gap.** Among Gate 1's 86 archived A3-parsed P1 prompts, 19 whole-packet replacements keep both status bytes and seven of those flip the independent rule answer. Their exact IDs are in audit.txt. The retained S3/A5 outputs do not get both sides correct in those seven (0/7 under the archived grammar); this is a post hoc census of already-emitted outputs, not new inference or a matched-coordinate effect. There are no exact repeated prompts in Gate 1. The Gate 2 causal same-query/opposite-record block is a better prompt control, but only 5 of 16 pairs share full flags and even the closest pair changes 26 of 32 physical bytes (median 28). Its 32 step donors preserve both flag bytes in only 3 cases. None is the one-coordinate P1 factorial. The [published verdict](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/verdict/README.md) already stops the frozen dynamic-gate host at Gate 1, and does not unlock a Gate 2 host run at this pin.

**Exact overlap definition and result.** Among 1,728 public examples from the five files above and both causal files, there are 1,680 unique original packets. The conservative plausible-anchor subset has 1,598: valid old/new bits, no reserved or low-anchor flag, both anchors serialized as 1+0i, and either accepted cone/residual conditions or a copied fallback window. This is a necessary packet check, not analog provenance certification. The pooled original support has *zero* identical 32-byte coordinate blocks exposed at different status bundles, and zero at different trusted bits. On the full unique packet set, all 825 fallback records have byte-equal old/safe windows, while **none** of the 855 accepted records has equal halves. So the native equality stratum itself separates statuses.

For the physical test `P=1.00e1` on old, threshold 1.00, the four marginal bins nonetheless exist: 419 fallback low, 324 fallback high, 505 accepted low, 350 accepted high in that plausible subset. We require native paired packets to hold all nuisance bytes outside e1 and its mirrored safe coordinate fixed, with equal safe/old physical windows in every cell, and a full status bundle fixed within each level. The same nuisance key must then be observed with both physical response signs in both status strata. There are **0** such matched factorial keys, and zero response flips even within a single fixed bundle at that exact nuisance key. Marginal overlap is not conditional overlap. This bounded audit does not say all physically plausible interventions are impossible, nor that every private recording in the project lacks useful pairs.

### Later formats considered

At the same [Stage 14 Option A pin](https://github.com/20171806011/EM-FloatFormer/tree/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/results_phase1_option_a), the per-pair artifact exports 4,096 pair IDs with polarity and target fields. They are useful controls for that diagnostic probe, but the artifact supplies neither these packet bytes nor an independently crossed update-status bundle. [Stage 15 frozen-baseline pair records](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/results_stage15/m3b_frozen_baseline.json) have 800 pair IDs and 1,600 raw-output rows in a different structured-output format, again without the Stage 10 packet or independent flag provenance. The separately pinned [score-coordinate comparison](https://github.com/20171806011/EM-FloatFormer/tree/08d1a6b4b3af0d4e0a6e72a00fe64c8e352e4a95/research/dec08_score_coordinate_host) and [binding audit](https://github.com/20171806011/EM-FloatFormer/tree/9f1dab850107f4fcba801a519b94f100517f0332/research/dec08_host_binding_relation) operate on displayed scores or categorical labels, not incoming RF packet bytes. None can supply the missing cells for this Stage 10 P1 contrast. This does not invalidate their own tests, and does not duplicate the Q12/Q13 BRAMS retraction/lineage audit.

## 2. A legal on-wire factorial pilot, with a nuisance-only control

Keep one prompt byte-for-byte fixed:

    On the old window, test whether P=1.00e1 gives normalized amplitude >= 1.00.

The outcome is physical: for this one-tap probe the normalized amplitude is |q_old[1]|. Set it to **0.5 or 1.5** (both strict margin 0.5). At the same time include a nuisance factor on e2 (0.625 or 1.375), which never enters this probe. All eight full inputs cross these two levels with a legal fallback/accepted scalar-shrink status bundle.

The status crossing is **not** a blind byte toggle. Run the exact pinned [U5 scalar shrink function](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/sdr/u5_operators.py#L73) with old reference pilots (3,4), no certified uncertainty, and ridge zero. A clean new observation (65/64)·(3,4) gives residual zero and alpha 1; its update only scales the whole channel, and U3 anchor normalization cancels that scale. To produce a legitimate fallback instead, add the orthogonal pilot component (−4,3)/8. This leaves the fitted gain unchanged, but the residual norm squared is 25/64 outside the exact bound, so alpha is 0 and fallback copies the old channel. Thus both gate outcomes generate the **same** byte-for-byte physical block, with consistent full status bundles `1f3f` (accepted scalar shrink) and `2710` (fallback, cone pass, residual fail). The pure function is loaded from the pinned source in an isolated NumPy namespace without other module side effects. Code uses the canonical U3 codec with strict decode.

Within each fixed nuisance/status case, changing the relevant amplitude changes only its old/safe real bytes (positions 2 and 18). The nuisance control changes only positions 4 and 20. Across legal status bundles with nuisance/response fixed, the 32 physical bytes are identical. A separate signed-byte integer oracle compares re²+im² with 32²; it agrees with the repository's rule A3 on all eight rows. Serialized rows have the canonical `packet_hex`, `example_id`, `record_id`, and `prompt` fields; reference answers use `S1:HI ANS:YES` and `S1:LO ANS:NO`. Synthetic ground truth and intervention keys are stored separately from host inputs.

**Interpretation if this is later run on a frozen host.** Use four physical, four nuisance and four status-bundle pairs, separately reporting malformed/missing outputs. A correct amplitude-response reader must flip LO→HI on every P pair, remain unchanged on nuisance pairs, and not let the status bundle alter this old-only question. Score per bundle, not just pooled; a cross-bundle difference on P pairs is a behavior interaction. This fixture compares *bundle* effects, not the isolated trusted bit: residual, alpha, and mode also change together. The accepted scalar `1f3f` is protocol-valid but not in the inspected archive's observed shape-update bundles `1f2a…1f2f`. Therefore do not extrapolate any result from this diagnostic to in-distribution trusted shape-update behavior; obtain a separate matched capture in those native modes for that claim. Label the fixture as synthetic, not as an alias for a captured RF record.

## 3. Reproduce without a model

Using Python 3 and NumPy, in this directory:

    python3 -B fetch_inputs.py
    python3 -B audit.py | cmp - audit.txt
    python3 -B pilot.py | cmp - pilot-check.txt
    python3 -B pilot.py --score fixture/pilot_oracle.jsonl | cmp - score-check.txt

The fetcher verifies SHA-256 for 26 pinned public artifacts; the audit independently checks the selected Stage 10 input and emit manifests. The reference-output self-test exercises the host-output grammar and pairing; it does not score a new language-model output. To analyze an authorized future run, pass its JSONL (one `example_id` and `raw_output` row per case) to `pilot.py --score`. No model, paid call, GPU, new recording, or on-device capture was used in this audit.
