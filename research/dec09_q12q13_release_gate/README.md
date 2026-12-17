# A release gate for Q12/Q13 evidence and revisions

**Decision:** do not deploy a host's local correction as an authoritative revision simply because its citation parses. Require a versioned keyed state manifest, a separate external target when available, and acceptable coverage in *each* intended parent group. The runnable gate distinguishes an explicit abstention, an omitted update inside a delivered packet, a missing packet/field, an invalid field, and a correct detector answer that is wrong against external truth.

## One canonical interface

| Independent manifest per case | Host packet per case |
|---|---|
| Case ID; group ID and kind; complete keyed detector before/after records; optional separate keyed external **current** target and its kind | `{"mode":"snapshot","fields":{...}}` with every key; `{"mode":"delta","fields":{...}}` with only true updates; or `{"mode":"abstain","reason":"..."}` |
| The evaluation owner, not the host answer, binds these records, source and reference versions to the case. | Missing packet/required snapshot field is an integrity failure. An empty delivered delta asserts every old value stays; it is not abstention or missing. |

The functional track checks the exact detector current state and scopes any omitted or unauthorized change. The external track checks the reconstructed **full current answer** against a separately derived target, without using detector equality as a substitute. It reports `BLOCKED` when independent target coverage is absent; a dataset with no such evidence is not scored zero or perfect. A release that claims external correctness needs both tracks and the coverage checks. Passed external checks on only some submitted cases are explicitly `PASS_ON_REPORTED`, not a claim about abstentions. A correct detector delta can make an incorrect physical answer if the detector lost the evidence. In this gate the BRAMS external target is **digital planting**, not natural event truth.

Set the coverage limits in `gate.py`; the replay fixes illustrative floors of three quarters overall and one half per group. Hard integrity failures (including missing responses) still fail regardless of coverage. These are software-policy demonstration thresholds, not claims about a calibrated natural-world false-alarm rate. Reported coverage counts syntactically complete submissions, even when some reported values are wrong; detector/external accuracy remain separate.

## Replay against two genuinely different public formats

- [BRAMS typed revision](https://github.com/20171806011/EM-FloatFormer/tree/34cfb6f11b08920fceaf97eaf9bddfbc72f393dd): pinned compact selector state, addressed patch and separate planted records per parent/world; saved outputs are independent single-key generations indexed by exact prompt. The adapter checks the packed state and per-key scopes. There are 32 manifested transitions from four recordings and 78/78 required unique saved texts. Both archived host arms fail the release gate. For an exact detector control, the **state profile passes** all 32 while the external current profile fails (only 18/32 fully match planting). This current-pair value is not the delta-only 20/32 from the omission audit.
- [Frozen 0.5B host emission](https://github.com/20171806011/EM-FloatFormer/tree/25539eb39a8142f953b6f9fec0c0f1054fee12b8): the protocol defines 16 synthetic Lark/Moss cases, a serialized prompt inventory and 44/44 deduplicated unconstrained greedy outputs. The adapter regenerates the complete scripted keyed cases and verifies the exact inventory. Only the **functional** profile is applicable. The source lacks an external instrument target, RF recording SHA and physical parent identity. Synthetic initial-state families can exercise group-coverage logic, but are not held physical recordings. Even the exact scripted control passes functional release while external release stays `BLOCKED`. Do not duplicate the scripted oracle into the external terms.

Both source archives were read as data only, never executed. The current full-answer results for the original arms are retained for diagnostics in `result.json`, separate from synthetic verifier controls.

## Regressions that must keep failing safely

1. **Omitted edit vs missing reply.** In each format delete the required field from a correctly delivered delta and keep its envelope: the changed field is flagged as an *omitted update*. Delete that case's whole packet instead: it is a *missing response*. Neither silently passes as "unchanged" or is relabeled a deliberate abstention.
2. **Grouped coverage.** Start from exact detector outputs. Explicitly abstain on one entire group, selected by the first group ID. BRAMS retains 24/32 and the synthetic replay 12/16, meeting the illustrative aggregate floor in both. The emptied BRAMS parent and synthetic group each fail the per-group floor. The functional profile fails for this alone, with no detector error on any submitted response.
3. **Independent truth.** Correct scripted state with no independent observation remains blocked from an external claim. Correct BRAMS detector state does not bypass wrong planting, even when every required response is present.

This is an output integrity gate, not a certificate that the detector addressed a real event or that the old snapshot itself is correct. It does not rerun a receiver, discover missing manifest cases, verify an opaque raw-signal hash against the waveform, certify a detector under a different scope, train an abstention rule, or infer statistical generalization across small grouped archives. A deployed source must authenticate the manifest and case scope independently; the validator's JSON shape cannot supply provenance by itself.

## Reproduce

    python -B archive_gate.py --download | cmp - result.json
    # If the four small hash-pinned source texts are already cached in upstream/:
    python -B archive_gate.py | cmp - result.json
    python -B archive_gate.py --export examples >/dev/null
    python -B gate.py examples/brams-manifest.json examples/brams-history.json --require state  # exits 1 on the archived history arm

`archive_gate.py` optionally downloads only four pinned text files and checks their SHA-256 values; the exact source paths and hashes are in `result.json`. `gate.py` is the standalone validator and does not fetch archives. With `--require state` or `--require external` its CI exit status is 0 for pass, 1 for fail, and 2 for unavailable external evidence. No waveform, host, receiver or GPU was run. This is an executable protocol and archived replay, not a new mathematical theorem.
