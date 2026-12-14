# Independent custodian prelock: dense continuous *synthetic proxy* only

Work key EMF-6ba57aef-ec138e98-FALSIFY-20261214, follow-up to #48.
The old comparator here is the exact [content reader from ec138e98](https://github.com/20171806011/EM-FloatFormer/blob/ec138e98508d26c5a6af527bda5f928e606af83f/research/stage14_open_signal/v2j_c_same_rho_audit/content_decoder.py).
The [earlier scalar reader](https://github.com/20171806011/EM-FloatFormer/blob/e30615383ce90bc692af099716d6982b964b34f2/research/stage14_open_signal/v2j_c_late_physical_pilot_blind/public_decoder.py)
only checks that the *actual* legacy lag-128 scalar is the IEEE double 1.0 on all four reference inputs.
No old blind data is reopened. Never infer a G2 result from matching shape or datatype.
This artifact is for testing a mathematical readout and a falsifiable evaluation protocol.
The analytic surrogate has only 64 synthetic raw feature rows; **52 rows are zero padding**.

## Commit, then draw, then score once

1. Pin all detector source, dev lock and successful dev output hashes in the independent custodian;
   precommit the protocol, complete generator, scoring and transport. Public all-zero keys are
   used only in non-blind unit tests (laws, two raw oracles, malformed replies and handshake);
   no readout decision on those keys contributes to any result. Run the public tests. Announce
   the freeze digest, then create a fresh 32-byte salt and announce SHA-256(salt) to the
   coordinator **before** confirmation. The .json receipts from these steps are not themselves
   inputs to the hash. They are attestations, not a hardware root of trust.
2. Nine independent PRNG source draws via domain-separated SHA-256 labels and Python 3.12
   Random (reproducibility, not physical independence). Reject any SHA-256 collision between
   the 14 synthetic pages and the developer's six originals or between separate pages. Do
   not generate replacements, amend thresholds, run a second confirmation or train anything.
   The raw census occurs before the first projection. Failure, resource guard or unresolved
   raw premise means STOP, with the full intended denominator retained.
3. The one-shot marker is opened exclusively before generation. A salted private hash-chain
   journal records every input commitment and response, with the chain digest flushed before
   proceeding. Custodian and launchers are trusted, disjoint from the reader/producer code.
   Never publish salt, hidden inputs, their individual hashes, coordinates, page pairing, wire
   traces, per-reference linked responses, identifying paths, or any private material.
   Only aggregates and unordered anonymous page multiplicities are released.

## Law and denominators

* 8,192 complex64 LE samples per unwindowed synthetic page. Both components are nonzero
  throughout. Independent Rademacher background components of amplitude 1/32 (pilot-relative signs
  on occupied samples), no gaps. Optional unrelated nonperiodic transients of independent ±1/4 in
  each component, lengths 65–384, gaps >240; no matched code or pre-given endpoints. Full capture
  mask, no query or scene-specific metadata. Pilot spacing >1,024 if two are present.
* Clean unit-real BPSK codes A, B, C, period 128, cropped to 769 samples. Every nonzero cyclic
  self-dot and every pairwise cyclic dot has absolute value ≤64 (first admissible code, at most
  64 trials **per code**, with no signal, location, model, or outcome used for selection).
  G=2i·A. C is always missing. No inferred template titles reach the reader.
* Primary: five disjoint source draws; two physical synthetic placements (same two supports,
  swap the code, identical integer point power and metadata) per draw, nuisance counts
  0/1/2/0/1, both true supports of length 769. Four other independent controls have respectively
  zero target, A only, B only, both; lengths –, 750, 787, and 777/779, nuisance counts 0/1/3/2.
  All admissible starts are sampled by the frozen rejection law, not exposed, not grid-snapped.
  There is at most one occurrence of each distinct template. The data include zero, one and
  two matched targets, and zero to three unrelated transients, **not** arbitrary duplicates.
* For each page, four external references in a secret shuffle and its exact reverse, built and
  sent one at a time. This includes A before B and B before A, gauge probe G and true absences.
  Per reader: 80 primary requests (60 positive, 20 absent) plus 32 controls (12 positive, 20
  absent), 112 total. Two readers → 224 decisions. The 56 raw cells are not 56 independent
  experiments; swapped pages, gauge, order and duplicate deliveries are dependent.
* Raw visibility: 7,424 complete lags per cell, nonzero energy ≥max/4. Squared normalized
  complex correlation threshold ≥3/4, highest eligible runner gap ≥1/8, exact physical onset.
  All absences additionally require peak <1/2 (stricter than development); intermediate scores
  are unresolved, not negatives. Verify integer tuple at **every** lag by a direct NumPy
  complex-component scan and an independent pure-Python six-period-plus-tail scan with
  de-gauging and prefix energies. No FFT. Python unbounded integers for rankings and
  rational thresholds. The shorter/longer controls score the 769-template start and the
  separately planted end, not the best unconstrained new waveform.
* Compare old vs new on the identical sealed bytes. Log maximum multiplicity among 64
  rows and abstentions; old segmentation is demonstrably unavailable if no page in the
  primary has a strict majority and all its 60 positive requests are unanswered. The new
  reader uses its prelocked thresholds; no ranking windows, labels or raw samples supplied.
  For exact success on the primary require **all** positive events, covering grids, onsets
  and 769-derived endpoints exact, every absence UNKNOWN, every A/G gauge equality, valid
  A/B and cross-twin switches, and byte-identical semantic replies under reversal. Event =
  the reported half-open sample span overlaps the right planted support and no other
  (including transients). Grid coverage also requires containment. Count wrong-window
  endpoint errors wherever an answer exists. UNKNOWN on positives is a failure. Malformed
  packets, reordered/missing receipts or invalid schema are protocol stops, not abstentions.
* Stress controls: same hit/onset/abstention/gauge/switch/order requirements without demanding
  a fixed-width end. Always report grid, derived and independent conditional end estimates
  separately, signed range/sum, MAE, exact and ±64 counts; multiplicity-table buckets are
  absolute error 0 / 1–8 / 9–32 / 33–64 / >64. The support-law end s+769 is NOT a measured
  endpoint. The supplementary end is conditional on the chosen start/phase/sign and uses a
  model; even its exact success is not a general blind segmentation guarantee. A pass here
  is neither arbitrary-signal robustness nor physical validation. No power-only run or
  attribution. No loss claim from decoder failure.

## Isolation and accounting

* One 65,536 B input per main child → one 593,920 B prefix, once per page. Fresh processes for
  both methods and both orders, receiving only this prefix, then after READY/LF one 1,310,720 B
  BF16 bank per question, waiting for JSON/LF and recording each reply before the next.
  Every 6,152 B reference is projected in a separate cold child, including G, twins and order
  replays (224 compilations, no cache); confirm gauge and cross-run bank digest consistency.
  The reference compiler never sees the main data. Only the custodian holds truth and
  performs raw checks, which are not an input to either public reader. The SHA-256 checks,
  exact sizes, fresh processes and byte transport are part of the experiment, not a claim
  that hidden information can never pass an adversarial side channel.
* Reviewed, fixed digests before imports. Minimal environment, isolated Python, close extra
  descriptors, one thread verified, NO_NEW_PRIVS and libseccomp default deny after loading
  and **before any data**, EPERM checks for lookup, file-open, socket, spawn. Require exact
  LOCKED policy digest on stderr before sending input; clean EOF and zero exit after data.
  No fallback to a mere Python-level hook. Linux AS hard limit 2,999,984,128 B **per
  process**, distinct from RSS or Windows commit; 25 CPU s per child, 360 s wall per
  confirmation. Observed Linux per-process peaks and wait4 CPU, parent OS CPU and wall
  inside the evaluation loop including raw verification; cold-child wall sums include
  blocking waits, so do not sum wall times. Actual payload/control traffic per stage.
  No GPU, CU, training, external runtime, model selection, new budget or stage change.
