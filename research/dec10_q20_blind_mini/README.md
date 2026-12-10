# Q20: same old cache, answer and locate it, then predict a sealed read

This is an executable **common-interface control**, not a classical-versus-host
ranking. On eight pinned BRAMS sources a numerical CPU reader encodes each of
**576 controlled old inputs exactly once** into a 34-byte state. All late
questions go to fresh clones of that state. A negative control that sees only
common status and words but always buys the matching read obtains **the same
perfect final future accuracy**. It forecasts less sharply before reading,
spends twice as many actual read bits, and fails most old sign-and-location
answers. A leaderboard of final accuracy alone hides those distinctions.

No frozen host was called, no model trained, and nothing here reopens the native
Stage 10 gate. This is a **new packet of the same size**, not a native 34-byte
packet, nor a substitute for the missing native source lineage.

## Recorded background, numerical archive truth and digital controls

The [protocol](PROTOCOL.md) locks all eight [public BRAMS WAVs](https://data.aeronomie.be/dataset/raw-wav-data-from-the-brams-network),
Hervé Lamy / BIRA-IASB, [DOI 10.18758/x620ti37](https://doi.org/10.18758/x620ti37), CC BY 4.0.
The two stations are BEGENT and BEHASS on each of Aug 10, 11, 14 and 15 2026.
They are **eight source-file parents over four date groups**, not eight
proven independent field sessions. Factorial variants, child worlds and
query clones share those backgrounds. In file-relative time and the WAV
sample-rate basis:

1. **Old location and sign (digital controls):** A/B each occupy one of three
   candidate old supports (20, 27, 35 s), with sign and location balanced.
   Replace only named orthogonal matched square-template projections in the
   real recordings; preserve the orthogonal residual. Templates have periods
   of 8 and 16 PCM samples in a 256-sample support. A/B role names alone do
   not give the answer or occupied support.
2. **Old numerical sign (original archive):** a separate orthogonal
   preamble coefficient at 12 s is left unchanged by the digital mode tag.
   The scorer independently computes it from original PCM, one reference
   per file. This is numerical archived truth, not a natural meteor label,
   semantic source ID, or calibrated analog phase.
3. **Sealed future (digital control):** use a matching support at 60 s and a
   nuisance at 62 s on recorded backgrounds. In **288 forked old variants**,
   two constructed children have opposite sealed MATCH signs, with
   **identical old waveform, wire, prompt, menu and CONTROL bit**. In 288
   linked variants the two MATCH signs coincide, equal to the old A sign.
   An explicitly constructed *physical* preamble coordinate marks link
   versus fork; no status byte or prompt word encodes it. These are **1,152
   constructed future judgments per arm**, not 1,152 independent recordings.
   The end signed numerical reading is from a digitally replaced coordinate
   on late recorded audio, **not** a new read of an unedited received signal.

Each old variant is encoded **once** as eight little-endian float32 numbers
plus two fixed zero bytes. A/B, NATIVE and FUTURE then use exactly the same
state. Across arms the same rights apply: no optional late read on an old
question and at most **one selectable one-bit read** (MATCH or CONTROL) on a
future question. The broker computes that bit on a 256-sample edited support; one delivered bit is a logical transfer cost, not one ADC sample or a hardware-energy estimate. No other post-query observation is delivered. The request
exposes no source/case ID, time metadata, family/branch or judge truth.
All arms are offered the same full wire; status controls deliberately read only the two constant bytes and wording. File identity and sample times are separate scorer-side receipts;
actual read **consumption** may differ and is measured.

## Independent metrics (do not pool these into a rank)

### Old answer and address

| Task | CPU: correct sign / address / both | Status+words: correct sign / address / both |
|---|---:|---:|
| Digitally controlled A, 576 versions | 576 / 576 / 576 | 288 / 192 / 96 |
| Digitally controlled B, 576 versions | 576 / 576 / 576 | 288 / 192 / 96 |
| Unedited archived numerical sign, **8 source files** | 8 / 8 / 8 | 4 / 8 / 4 |

The NATIVE aperture is given in the question, so that last locator is a
reference check, not a discovered span. The score-side checker rejects
inconsistent copies of the same parent's original numerical answer; it
doesn't count the same archive measurement 72 times.

### Before and after a possible future read, 1,152 constructed versions per arm

| Same offered cap, different policies | Before-read Brier ↓ | Before-read evidence class correct | Final answered / correct / grounded | Actual bits / forecast |
|---|---:|---:|---:|---:|
| CPU: buy MATCH only when needed | **0.125** | 1,152 | 1,152 / 1,152 / 1,152 | **0.50** |
| Same CPU, forgo all reads | **0.125** | 1,152 | 576 / 576 / 576 | 0.00 |
| Status+words only: always buy MATCH | 0.250 | 576 | 1,152 / 1,152 / 1,152 | 1.00 |
| Status+words only: always buy CONTROL | 0.250 | 576 | 0 / 0 / 0 | 1.00 |

The last arm **defers on every row**, not 1,152 incorrect hard guesses.
On 576 fork rows it names a real gap after spending on CONTROL; on 576
linked rows it defers even though the old packet suffices. The no-read CPU
names the real matching gap on its 576 fork rows but leaves a legal read
available. Both statuses are kept separate from correct final answers.
“Grounded” here means answer correct **and** evidence sufficient under
the controlled family: matching bit actually received, or old A address
plus mode for a linked case. Locators and support are not claims
of internal causal mechanism.

Before-read Brier uses the **same sealed target** and the originally locked
forecast on every row, never a probability computed after the paid read.
Calibration bins are reported separately: CPU p=0,½,1 counts are
288,576,288 with positive label counts 0,288,288; status readers report
p=½ only with 576 positives in 1,152. In this balanced panel all their
reported bins look perfectly **marginally calibrated**, yet the state
forecast is uninformative and has worse Brier. Neither finite bin counts
nor mirrored children establish calibration within a population of new
physical parents.

## Freeze, adjudicate and reuse the worker contract

[SOURCE_USED.tsv](SOURCE_USED.tsv) lists the exact eight physical parent paths (relative to the replay folder) and content hashes. The chain is prefix → 576 state writes → pre-read forecasts/actions →
authorized bits → final locks → judge. Full SHA-256s are in
[RESULT.json](RESULT.json). Independently recomputed signed sample sums
verify the A/B addresses, detect any change of the original numerical
reference, and confirm both constructed late readout values. Neither the
encoder nor the reader uses those independent oracle calls. The
post-score metadata example must not be served to a future contestant.

The full numeric run uses trusted stateless reference functions with
file-stage separation. We separately replayed **fresh trusted workers**
for 16 old variants (each mode on eight parents), matching **256 PRE and
320 FINAL** requests. The worker runs from a temporary directory containing
only its two code files, receives one whitelisted message and exits; no
sealed files, branch keys, source identities or case ordinals are passed
in args or JSON. This is audited reference-process separation, **not**
an OS sandbox against arbitrary replacement programs. A future real
frozen decoder must run in separately enforced access isolation with
fit-split and state-reset receipts. It needs untouched held waveforms
or secret controlled edits and independent truth so that the now-public
reference fixture is not treated as a new blind evaluation.
[WORKER.md](WORKER.md) pins the standard messages. No host was invoked.

The [earlier Q20 blind-forward contract](https://github.com/20171806011/EM-FloatFormer/commit/1061a123e3670ab4563b6d61ad201230c6394cb7)
already tested a four-control synthetic envelope and a matched CTTC
receipt replay, and [the evidence-elicitation theory](https://github.com/20171806011/EM-FloatFormer/commit/9a81ca9205ad4ee4e0755041f2cb4e636b58b027)
distinguishes proper prediction and utility. Here the addition is the
**source-waveform → one physical-coordinate cache → multi-task cloned
queries → separate paid-read and truth receipts** bridge on entirely new
stimuli. It does not rerun the prior CTTC payoff table. The native
[producer and independent truth requirements](https://github.com/20171806011/EM-FloatFormer/commit/649cd208048f3c1b545c59f158dd1906ff796dc9)
are still needed for native Gate 1 claims.

## Reproduce

~~~sh
python3 -B fetch_sources.py           # skip network if exact WAV cache exists
run=$(mktemp -d)
OPENBLAS_NUM_THREADS=1 sh replay.sh "$run" | cmp - RESULT.json
python3 -B exact_check.py | cmp - EXACT.json
python3 -B smoke_process.py "$run" | cmp - PROCESS_SMOKE.json
python3 -B guards.py "$run" | cmp - GUARDS.txt
sh replay_lean.sh | cmp - LEAN_CHECK.txt
sha256sum -c SHA256SUMS
~~~

CPU Python 3.12.16 and NumPy 2.3.5, no raw/edited audio republished. [THEORY.md](THEORY.md)
gives the exact finite cost frontier and pre-read paired Brier floor,
with explicit scope and actual Lean coverage. No hardware, GPU,
paid inference or hosted deployment was used.
