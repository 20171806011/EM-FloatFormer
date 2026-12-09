# Q12/Q13 archive audit: a local citation check accepted every deliberately omitted edit

**Result on saved BRAMS fixtures, not a new receiver or host run.** On all 24 transitions where the archived detector record changed, submitting an empty delta passed a local-only evidence check but failed a complete detector-state check. The detector also made eight no-op transitions; an empty delta was correct for the archived detector in all eight, but **omitted the planted digital edit in all eight**. These are distinct targets. Do not present a correct detector no-op as a correct answer about the signal intervention.

## What the archive can independently check

| Artifact | What it establishes for this audit | What it does not establish |
|---|---|---|
| [BRAMS localizer](https://github.com/20171806011/EM-FloatFormer/tree/274cdd6dd73b19f0ecd0a23b8a3f1213bc942858/research/dec09_brams_localizer_holdout) | Named source WAVs and hashes; precomputed selector evaluations on real backgrounds with digital targets | No host answer or real natural-event truth. |
| [BRAMS typed revision fixtures](https://github.com/20171806011/EM-FloatFormer/blob/34cfb6f11b08920fceaf97eaf9bddfbc72f393dd/research/dec09_brams_typed_revision/fixtures.json) | Complete before/after **selected two-record state**, 12 logical bits in two bytes, the addressed patch, separate planted labels/tiles, and parent archive provenance. This is a completeness manifest independent of the host answer, for these pinned cases. | It is not a fresh remeasurement or sensor attestation. The stimulus description and selected records are run artifacts, not interchangeable observations. |
| [Saved typed-revision generations](https://github.com/20171806011/EM-FloatFormer/blob/34cfb6f11b08920fceaf97eaf9bddfbc72f393dd/research/dec09_brams_typed_revision/outputs.jsonl) | Saved raw text, query key, prompt content, and finish reason for each deduplicated call. An answer can be checked against the requested field once joined to a case. | No standalone evidence-source version, event ID, complete output set, patch manifest, or evidence coverage witness. An `A@NN` locator is relative to this excerpt, not an independently usable waveform reference. |
| [Separate 0.5B host-emission test](https://github.com/20171806011/EM-FloatFormer/tree/25539eb39a8142f953b6f9fec0c0f1054fee12b8/research/dec09_frozen_host_emission) and [preceding BRAMS score-pair Q13 test](https://github.com/20171806011/EM-FloatFormer/tree/b41d10d66e916ef27ea738e6067b14063635b5be/research/dec08_revision_scope) | Scripted key/value or score-derived target manifests separate expected state from host text. | The former has no RF; the latter scores receiver-derived rows without raw RF inference by the host. Neither raw one-field response alone asserts a complete revision. |

The checker recomputes the record labels and local tile indices from the archived 6-bit codes, checks the 2-byte packing, checks the addressed patch against the independently archived poststate, and recomputes the intended planted records from the pinned position table. It does not take the original scorer or the host's echoed prompt as truth. It verifies the patch result **relative to the archived selector**, not that the detector should have selected that window from raw samples.

## Controls fixed by fixture semantics

| Submitted typed delta | Cases | Local check vs detector | Complete vs detector | Complete vs planting |
|---|---:|---:|---:|---:|
| Exact detector delta | 32 | 32 | 32 | 20 |
| Deliberately omit the one required detector update | 24 | 24 | **0** | 0 |
| Empty submission when detector selected no change | 8 | 8 | **8** | **0** |
| Emit the untouched field as if updated | 32 | 0 | 0 | 0 |

Examples: `16-BEGENT 00→10` changes detector First from `A@05` to `B@08` (byte state `8a09→9109`); the empty submission omits that change even though it contains no false citation. On `17-BEHASS 00→10` the selected pair remains `B@01, A@44` (byte state `0306→0306`), so the detector accepts empty. The planted First actually changes `A@29→B@18`, so checking the planting target instead rejects empty. Here a comparison against each target uses **that target's own prestate**, so the untouched field is not scored as a retroactive fix of an old detector error. The delta-only 20/32 does not replace the original strict correctness-before-and-after score.

## What the archived host text did and didn't show

Join states by `(parent source ID, old world, new world, edit key)`, then pair a requested key and arm to the exact two-message template. Snapshot prompts use the after-state; history prompts use the old state plus the addressed patch. There are 78 required unique prompt rows and all 78 are present, with no extras. Thirty prompt rows serve multiple uses across the archived episode grid. No prompt text happened to be reused across two distinct parent IDs here, but parent IDs and source hashes are not embedded in those prompts. We require a response for **each** of the two expected keys. The executable missing-output regression deletes one stored history response: the affected pair is marked missing and unscored, not accepted as empty. Detector manifest controls stay identical.

Original host prompts requested one current record per call, **not** a complete update packet. Only for strict, in-scope two-field pairs, this audit derives a candidate delta by comparing their answers to the archived detector prestate. It does not compare to a possibly wrong previous host answer.

| Saved arm | Strict complete two-field responses / 32 | Local-only passes among those | Complete derived detector delta | Locally acceptable **but omitting a required edit** |
|---|---:|---:|---:|---:|
| History | 21 | 17 | 10 | **7** |
| Snapshot | 12 | 12 | 12 | **0** |

Among the after-call field uses, history has 11 syntax failures and 2 well-formed answers whose tile belongs to the wrong half of the excerpt; snapshot has 0 syntax failures and 20 tile-scope failures. These are use-level counts after prompt reuse. One honest archived omission example is `16-BEGENT 10→11`: history returned `B@08, A@51`, both in scope, while the detector's Second changed to `B@39`. Projecting the saved answers to a delta yielded empty; the independent manifest identified the missing Second update. These are observed one-field generations under a constrained interface, not fresh measured failures of a host tasked with emitting a certified change list.

## Design recommendation

Do not make a host citation double as the complete set of revised fields. Bind the typed reply to a checker-known source/excerpt ID and digest, pre/post detector version or state hash, reference update ID, independently enumerated field keys, and address scope. In a live two-key addressed-replacement interface the checker can derive the required delta directly; at larger scope it needs an independently validated completeness summary or must enumerate all relevant fields. Report **claimed fields justified**, **required fields omitted**, **untouched fields spuriously rewritten**, **missing response**, and **detector vs planting** separately. The archive proves neither that the frozen host understood the waveform nor that real events admit the same truth manifest.

## Reproduce

No GPU, host call, WAV download, or upstream source code execution. The only dependencies are two small pinned text files. Fetch locally through the linked exact commit or use the optional downloader; the script validates their SHA-256 and Git blob IDs before parsing.

    python -B audit.py --download | cmp - audit.json
    # If the two verified files are already present in upstream/:
    python -B audit.py | cmp - audit.json

- `fixtures.json` SHA-256: `ec1dad3d44c9dfc9de2213e7e628e33bf29675466fad2202c6300bc71404ac17`.
- `outputs.jsonl` SHA-256: `29162a80ab5988f0fd46aa22684f04c290e1ade954519e7eb9a879e459ecbb86`.

The audit is a deterministic archive recheck, not a new mathematical theorem or a Lean run.
