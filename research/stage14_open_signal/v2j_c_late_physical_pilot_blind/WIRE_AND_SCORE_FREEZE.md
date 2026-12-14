# Synchronized wire and score freeze (before any heldout generation)

This implements the unmodified independent [evidence freeze](PREFREEZE.md).
A and B both settled on 769 samples, not an earlier draft of 768/IQ16.
Neither blind raw, seed nor output existed at this freeze.

- Public design: 3 development pairs; provisionally five separately salted
  confirmation pairs (10 waveforms, both orders). The custodian chooses one
  32-byte private random seed only after both participant code locks; publishes
  its SHA-256 commitment before generating any heldout waveform. HMAC receives
  seed only within the trusted generator. Never pass case IDs, namespace,
  seed, raw frame, gold window, alternate references, or generator to the
  decoder. No model/score influenced assignment drawn or rerolled after
  outcome. Preserve denominator including any invalid/ambiguous record.
- Original waveform: 8,192 dense samples, complex64 little-endian. Prefix:
  literal one-page real full116 BF16 LE 593,920 B, no ancillary state.
  Reference: exactly 769 complex64 little-endian samples (6,152 B), one
  canonical Base64 string (8,204 ASCII chars). Sole request field `ref`, no
  selector, sample coordinate, event name or nonce. Compact canonical
  JSON including line delimiter uses 8,215 bytes per request. A-prime is the
  declared 2i transform of A, deliberately equivalent, not an independent
  third physical class. Reference B carries a different pilot. Verify both
  full waveforms/private raw and acquisition metadata before evaluating.
- Raw reference score: squared normalized absolute complex correlation,
  minimum 3/4, unique best, required gap at least 1/8 to every energetic
  competing lag (including ±128). Candidate window must retain at least a
  quarter of maximal same-length window energy. Independently recompute
  exact numerator/denominator on the dyadic integer lattice. Raw support
  is [onset,onset+769). Outcome invalid on unresolved raw ambiguity. No
  threshold changes on confirmation.
- Semantic choice: compare a returned interval against both definite raw
  candidate supports by positive intersection. A strict unique larger
  overlap maps to that physical event; no positive overlap or a tie is
  unresolved. Where the producer emits separately classified identity,
  record whether it agrees with this target mapping. Approximate
  localization requires the correct physical event and signed start
  **and** stop errors each at most 64 samples in magnitude, half a
  128-sample time cell. Report exact integer onset+stop equality and signed
  errors separately; neither a mapped event nor a tolerance pass proves
  exact support recovery. For A/A-prime require actual mapped physical event
  stay; A/B require actual mapped event change, in addition to correct answers
  per reference. Record actual returned interval equality separately when
  it differs from semantic target stay. Root prior 65e88c86 measured exact
  cell-aligned windows in a different family and is not a precedent for
  looser or more favorable scoring here.
- AB/A-prime order checks: two fresh decoder processes per evaluated waveform
  consume the exact same already-sealed buffer and then see references
  A,A-prime,B versus B,A-prime,A, one request at a time. Each request
  is committed privately before its send, no unseen reference in the child,
  await and durably retain the one response before the next. No labels on
  pipe, no device state or Qwen host. Only decoder code, public constants
  and actual reference bytes. Equal aligned output is necessary for the
  order check; an UNKNOWN in both orders is not a successful selection.
- Only transport/sanitation repair as specified by E1 if the fixed algorithm
  did not run on development; no tuning after observing an attempted
  algorithm outcome, and no modification or lookup using confirmation.
  Keep exact decoder, encoder and producer source manifests and results of
  any permitted repairs. If tooling fails the blind run without any
  access/score, preserve failure; an unchanged security/protocol rerun needs
  its own explicit record.
