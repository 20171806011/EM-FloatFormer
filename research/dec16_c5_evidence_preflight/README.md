# Stage 15 evidence-only preflight

This branch adds a small **read-only** checker to historical commit
`761f2c2eabace55b86ddafcae6af8d7e6ee3433f`. It does not generate a host tape,
benchmark, audio or radio capture, generate any blind roots, use a model, or
run GitHub Actions. All included test objects are openly fictional. No local
Python run of these additions is claimed by Dot; the source and static audit
are the deliverable.

## Commands (already authorized noncloud local CPU, <=3 threads)
```sh
python evidence_preflight.py self-test
python evidence_preflight.py geometry
python evidence_preflight.py archive ../stage15_track_ca/results/c5_first_round_0p5b_blind.json
python evidence_preflight.py native-ab private-receipts.json --pinned-ef16d659-c5-gate /path/to/ef16d659/c5_gate.py
python evidence_preflight.py seal private-seal-ledger.json
```

The archive command only reads published aggregates. The original public runner
returns summaries, not the closed per-question raw answer tape/opaque UID-to-
envelope join, complete pre/post lock, or single-prefill/shared-parent receipts.
No private copy was found in the accessible indexed records searched. This is
not a statement that no private copy exists. Do not backfill these records from
code, aggregates or a fresh run. The original program prefills the full
sequence per query; its generation KV isn't shared history. Its ICL equality
counters are aggregate and not all part of its historical GO. Its direct
text control reused four prompts, not 32 independent numeric instances.
Fit-free independent C5 feature/readout checks are not native answers.

There are three separate prospective checks:

* **Evidence and raw A/B replay.** Keep truth, UID-to-actual full visible bytes,
  canonical lineage and the whole protocol prelocked with an independent
  custodian; seal raw predictions before label open. The evaluator file is a
  JSON array using the keys declared in `check_ab`. Runtime must be identical
  across this submitted tape, and prompt/demos, data/masks/positions, truly
  visible state and decoder policy reflected in the real envelope (never
  derive it from truth or supplement it with UID/root/arm). Compare untrimmed
  actual response bytes globally before mapping A/B. The per-presentation map
  is a prelocked evaluator property, never model-visible truth. EOS can only
  be extracted using the declared exact known terminal suffix, and raw is
  still compared and archived. Keep generated token IDs and stop. For each
  actual history and ICL/ZS arm, copy the same frozen parent: receipt sequence
  must show one prefill and parent seal before opening a question; unchanged
  full parent digest before/after, matching KV length, independent fork IDs
  and raw-agreement with a separate full-prefix developer replay. The full-
  prefix replay is a separately accounted diagnostic, not proof of once-only
  operation, and must have independent evidence credentials. Digests must
  cover all cache components, including recurrent/conv state if present.
  Only a complete run with both modes is accepted by this version. It uses
  the exact public ef16d659 scorer bytes for descriptive paired scoring after
  native-surface verification (Git object bound); no IID or progression
  decision is emitted. For ground-truth lineage and authenticated runtime
  claims use ef16d659 replay_guard plus external receipt review separately;
  this file checks structural consistency, not signature, clock custody,
  origin, or the actual peak byte budget.

* **Three-burst C4 control and front-end support.** The six directed
  differences must satisfy antisymmetry and the cycle equation over Z4. No
  true phase triangle has all three unoriented edges quarter-turns; one edge
  cannot change unless another edge changes in the full graph, even if coarse
  labels conceal it. Changing an unqueried packet keeps the designated edge
  fixed; changing the referenced leaf may flip it without preserving every
  other edge. Separate inadmissible edges and 0 vs pi in controls.
  **Protocol correction from #54:** the historical permuted 0,1,2 fixture is
  deliberately weak for testing memory or routing. Across six permutations,
  for i-relative-to-j on legal edges the cyclic index direction XOR
  permutation inversion parity predicts all 24/24. Use a public reference
  theta and two leaves theta ±pi/2 independently balanced; late ask reference
 →leaf1, reference→leaf2 and reverses on the same sealed parent. Equal
  frequencies of all four ordered answer vectors conditional on public layout,
  tags, query distribution, histories, without geometry/mode leak. Same-page
  root success needs both directed answers and reverse consistency. From an
  at-most-two-state message only two vectors can be obtained, so exact success
  <=2/4, and average single-question success <=6/8 (with independent balanced
  query). Independent randomness with no extra payload cannot improve these
  bounds. This does not rule out a two-bit precomputation or establish use of
  particular Qwen heads. Do not count the complementary orientations or
  sham changes as independent roots.
  `geometry` shows conservative declared raw and STFT region support from
  center=False windows and adjacent frames (64/256/1024 at hop L/4, 8 regions),
  not measured tensor provenance. Page-level RMS/normalization and the 92nd
  metadata row can make the full path global. Strict bridge should only see
  the 64 raw local blocks or verified fixed/masked known extras; audit actual
  row bytes/support under interventions. Check power collisions at the actual
  serialized observable boundary, not by approximate math or inferences from
  window geometry.

* **Per-arm seal and access receipt.** Ledger is a JSON array with keys in
  `sealed_trial`. Each root's true same old capture is paired, but AS_R0,
  AB_R1, ABS_R0 are isolated capability/sandbox domains. AS/AB have different
  allowed two-bit words, cannot both store accessible data under one arm, and
  no 3-bit envelope/old IQ/AGC state/log or cross-arm data is allowed. Auditor's
  code record must be checked against actual original hard decisions and
  independent evidence outside this script; code range alone isn't a cap.
  Every row records old end, seal, resource close, permission, and one fresh
  physically triggered ADC event for AB only (original capture and parent
  identity, same root, nonce, requested s, exactly one hard delivered bit).
  All alternative arms must close before that common late TX. No duplicate
  nonce/capture; a new wrap of old IQ is not a new source, and two genuinely
  new captures can equal after quantization without creating a replay
  contradiction. Failed or absent receipts stop claims; keep the original
  denominator in study documentation rather than removing roots.
  This shape checker never converts a simulator or a fabricated event
  receipt into hardware certification.
