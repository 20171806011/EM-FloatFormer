# C5 frozen-0.5B: development and custody contract

Scope: public source-only scaffold, no hardware claim. The available registered
noncloud computer was offline at handoff. No local checkpoint, actual 896
embedding adapter, or KV replay fixture was observed. No new confirmation seeds,
powers, model outputs, context states, weights or predictions were created.
No Python replay was performed during this handoff. Do not promote a structural
attestation or a fictional fixture to a pass. All work is zero fitting. No CI or
cloud execution is requested.

## On the already authorized local CPU

1. Run `python c5_gate.py self-test` locally (stdlib, one thread). It uses one
   fictional score-card and a tiny hand-written, noiseless arithmetic fixture.
   Independently add a local negative control where a fixed real DC offset is
   applied to both B windows *after* rotation: the delivered powers can differ and
   must fail. The provided `power POS.iq32 NEG.iq32` command verifies pointwise
   power of a standalone sample encoding, not an actual model envelope, and not
   spectral power. Format: interleaved little-endian binary32 (I,Q), f64
   squares/add before f32 serialization, canonical +0, finite only. For real ADC
   or another schema, freeze the actual quantizer and check its serialized bytes
   separately; no claims carry over automatically.
2. Independently inspect the execution boundary before creating a real roster:
   local frozen Qwen2.5-0.5B-Instruct checkpoint already present, model/checkpoint
   and dtype/scale pinned, official tokenizer/template, explicit signed answer
   mapping, actual public I/Q adapter delivering the requested 896 inputs, and
   forward evidence for legal windows/mask/positions, C5 evidence, and cache
   consumption. An I/Q conjugation is real-orthogonal but flips relative phase:
   real Q^T Q alone is insufficient. Complex-linearity and preserved Hermitian
   inner products on the actual signal span suffice for the ideal linear part;
   verify the actual input after nonlinearities. Pure *within*-burst lag or
   per-burst phase canonicalization cannot prove cross-burst retention.
3. Check once-only history prefill on a public developer fixture, with no query,
   answer or sidecar visible at prefill. For the two presentations use separate
   copies of the immutable parent's actual KV, with separate state per twin.
   Record actual prefill counter, parent lengths, dtype/shape, cache_position/mask,
   append lengths, KV and clone peak bytes, and changed-child integrity. Permuting
   question order must not change outputs, and a separately labeled diagnostic
   full-prefix run should agree within a fixed tolerance (not counted as the
   once-only route). Custodian logs are not model input; no raw-history sidecar
   after the prefix is encoded. Thinking tokens and full output policy are locked.
   Check the real tokenizer in-context at the answer boundary for NEG/POS,
   including whitespace and termination; do not score a constrained candidate
   or single-token score as free-vocabulary output. Exact reply grammar is
   ASCII-space/tab/CR/LF trim then exact NEG or POS. No regex extraction or
   reattempts. Scope receipt can be checked with `python c5_gate.py admit local.json`;
   keys are defined in ADMISSION_FIELDS and that command verifies only claims'
   presence, never genuine execution evidence. Do not let it auto-open a panel.
4. Only after external admission and absence of another same-purpose live run:
   custodian chooses a single already frozen nonzero-noise condition and exactly
   32 independent *synthetic* roots. Use distinct per-root latent/pilot/random
   draws and independent circular IQ noise for the two windows within a root;
   fix the whole noisy second segment once, then make +iU and exact negative.
   Coupling the twins intentionally preserves each arm's noise marginal, but
   is not independent RF reacquisition. Common windows are public or estimated
   with the same causal rule in both arms; do not use the generator's unexposed
   location or provide phase truth. Fixed IQ and power captures plus full
   metadata, state, shape/order, prompt/tokenization, mask and positions.
   Background samples outside B identical. Absolute phase and balanced option
   phrasing pre-locked. Pair members see the same rendering within a wording;
   two wordings are separate. Split all public tuning/ICL/dev roots from
   confirmation. No evaluation if actual input boundary is not independently
   captured. Preserve original denominators; never remove a bad root.
5. Two disjoint paths: the producer receives only random opaque 128-bit hex UID
   and the anonymous inputs, in random order; it never receives root, arm label
   as text, sign, label map or reference outputs. Its tape is JSONL
   `{"uid":"...","raw":"<unedited generation>"}`. Put it in custody and close the
   exact bytes before opening truth. Separately on the scorer side, use JSONL
   `{"uid":"...","root":"r","arm":"iq|power","wording":0,"sign":"NEG|POS","visible_hex":"..."}`
   where visible_hex is a *custodian-captured complete deterministic model
   envelope*, not a selected pretty-print or digest. Actual envelopes can use a
   schema other than cell_visible; their completeness must be independently
   admitted. Do not transfer this file to the producer or publish it. A
   production version can store blobs separately with identical custody if too
   large; do not quietly drop visible fields to fit the scaffold. Before any
   predictions, the independent custodian commits the exact private truth/UID/
   envelope-roster bytes plus a dated protocol/runner record. Give the truth
   commitment to scoring only; do not disclose the roster or any truth to the
   producer. The CLI binds both receipts to content, but their chronological
   order and independence require external custody.
6. For descriptive scoring only, use `python c5_gate.py score truth.jsonl predictions.jsonl --prelocked-truth-sha256 <pre-inference-receipt> --closed-prediction-sha256 <closed-tape-receipt>`
   on the same closed tape. Reject missing, extra, duplicate IDs/cells or
   opposite-layout power envelopes; a different raw deterministic reply across
   identical power inputs is a hard technical stop. Bad grammar is counted as
   attempted wrong. Never combine the power score or separate text/diagnostic
   controls with the native IQ root count. A root is successful only with all
   four right; 128 rows per arm, 32 independent units. Report out-of-scope
   text/blank/common-rotation/original IQ/projected IQ witnesses separately;
   they are admission records, not manufactured by this scorer. Single-sided
   exact bounds are each at 95% for IID roots; do not combine them as a joint
   95% interval or treat wordings as independent. Bins 30–32 / 22–29 / 0–21
   are the pre-agreed trial bands under the .80 target, not 1% certification
   nor authorization to launch 4B.

Next single action: obtain an actual local 896/0.5B-Instruct injection and
unchanged-parent KV receipt from the public developer fixture, without
opening 32 roots. If the adapter cannot be demonstrated, retain
BLOCKED_INTERFACE instead of fitting, switching checkpoints, replacing
observations with text or claiming bad 0.5B capacity.

## Replay and independent-root guard (supersedes statistical output of bare scoring)

Bare `c5_gate.py score` reports descriptive counts only. Globally, exact complete
visible bytes imply the exact same unedited output under the declared deterministic
runtime. This applies across different UIDs, roots, arms and wordings. A mismatch
is a technical stop, including a raw whitespace difference. Identical observation
with opposite truth is legal: preserve both rows, do not force the truths to
agree or credit both. IQ twins that become indistinguishable at the actual
model boundary are likewise retained and explicitly counted; they block a host
advancement band, without being called duplicate source material. A downstream
quantizer may map distinct source roots to
the same observation; that is not reused source material. Missing a real cache,
position, parser or runtime-state field invalidates the complete-envelope
attestation; matching outputs do not prove deterministic replay.

Before any scoring, the independent custodian must freeze three separate items:
truth/UID/complete-visible roster, original source lineage, and independent
review of scope, timing, and runtime. Keep them all private in the real run.
The commands accept SHA256 of exact already frozen bytes, not an unauthenticated
assertion that hashes prove independence. Both truth and predictions are read
from the very bytes whose receipt is checked.

Lineage JSON: `{"schema":"c5-lineage-v1","roots":[...]}`. Each root has:
- `root`: exact private ID from the truth roster. Eight rows per root are allowed
  to reuse this parent. All eight UIDs map to the SHA256 of each frozen complete
  visible byte string in `inputs`. UID is a custody ID, not model input.
- `kind`: `generator` or `capture`; `origin`: `{"namespace":"stable-source-domain","event":"original-event-or-stream","start":null,"end":null}`.
  For a generator, event is the actual independent pre-branch generator event,
  not a new exported runner job ID. For capture use original sample coordinates
  `start,end` (half-open), stable acquisition stream/clock namespace and original
  stream/event identity; expected sample extent agrees with the native IQ record.
  Any shared event conservatively suppresses IID, even when its intervals do not
  overlap. In particular a new UUID, bin, file name, reordering, transform or
  rerender is not provenance for a new observation.
- `old_f32le_hex`: actual pre-fork canonical sample sequence (interleaved LE
  f32 I/Q), **not** the quantized/power model envelope. Preserve order, channels,
  precision and samples. For other input containers, adapt only if conversion to
  this canonical format is lossless; otherwise this implementation is not an
  admission tool for that input. Signed zeros alone normalize. An exact equal
  canonical parent across two roots suppresses IID. It is not a verdict about
  why they collided. Raw pre-fork, generator-event, and dependency equality are
  checked separately, not by a composite/digest that aliases on new metadata.
- `dependency_ids`: namespaced identifiers for actual stochastic dependencies or
  shared parent acquisitions/ancestors, not the common protocol/software/calibration
  constants. Include stable identifiers for seed stream instances, latent/pilot/
  noise realizations or exact old source ancestry that can connect any roots.
  Membership shared across roots conservatively suppresses IID for the whole
  roster. We do not infer IID from different strings. Canonical-byte collision
  is checked directly. Original parent and derivation-to-row claims must be
  independently checked against actual acquisition records outside this tool.

Review JSON: `schema=c5-review-v1`; exact `truth_sha256` and `lineage_sha256` of
the precommits; `custodian` and a distinct `reviewer`; nonempty
`runtime_receipt`, `design_evidence`, `pre_inference_receipt`; boolean
`complete_visible_capture_attested` and `iid_basis_accepted` from the reviewer.
Verify authenticity, chronology, actual runner/KV and independence evidence
outside this CLI. Its structural receipt is not a signature verifier, cannot
authenticate identity or prove IID and is not permission to launch. Reports
without acceptable provenance retain all rows, whole-root and pair counts,
but have null IID confidence boundaries and null engineering band. No reweight,
replacement, dedup-selection or cluster hypothesis test. Actual replay conflict
blocks scoring, distinct from descriptive-only non-IID. Review may lawfully
document independent upstream IQs that collide only at later quantization.

Run locally:
```sh
python c5_gate.py self-test
python replay_guard.py self-test
python replay_guard.py preflight truth.jsonl --prelocked-truth-sha256 TRUTH --lineage-json lineage.json --lineage-sha256 LINEAGE --review-json review.json --review-sha256 REVIEW
python replay_guard.py score truth.jsonl predictions.jsonl --prelocked-truth-sha256 TRUTH --lineage-json lineage.json --lineage-sha256 LINEAGE --review-json review.json --review-sha256 REVIEW --closed-prediction-sha256 PRED
```

The new self-test has three cases with only public invented records (including
32 repeated mock roots). It checks inter-arm/wording/root repeat inconsistency,
valid power collisions, fake independence, disjoint observation from source
identity, source overlap/shared dependency, map mismatch, missing review,
and 21/22/29/30 thresholds. Both suites are supplied; the new Python version
was not executed during this handoff. No model, real confirmation roots,
physical acquisition or adoption of an automatic 4B promotion was attempted.
