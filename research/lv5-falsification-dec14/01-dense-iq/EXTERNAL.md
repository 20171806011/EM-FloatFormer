# Offline external recording entrance

There is no eligible field result here. This is a runnable preflight and a
raw-label oracle, plus a separate frozen reader for the unchanged binary ABI.
It does not acquire signals, infer permission, generate a production G2 model
or touch a holdout. A missing link is **not** a zero score.

## Before any sample or query

A trusted custodian must first obtain lawful, consented, non-reserved 8192-sample
civilian receiver pages with full sample-rate and format documentation. Verify
the license, source independence (receiver, session, time, prior disclosure,
partition), recording-unit grouping and genuine sample-aligned labels and
pilots. If only independent receiver noise is available, disclose that staged
addition and every synthetic label separately. Precommit entire gapless pages
by a rule unrelated to target location. Keep the private attestations,
waveforms, identifiers, labels, seeds, packets and banks outside public Git.
Protect and permission these inputs and generate a fresh freeze before a new run.

This exact endpoint admits a 769-sample complex64 little-endian query consisting
of a period-128 BPSK pilot times a **constant nonzero complex scalar**. The scene
must be compatible with the real signed pilot, scale, relative clock and phase
convention. Do not force a different modulation, duration or receiver protocol
through this gate. There is no blind phase demodulation, frequency tracker,
or physical negative truth inferred from a low raw score.

## Local commands

Use only in an approved private, offline lab. Command paths below denote
custodian-owned local inputs, not a download or a name for a public file.
The offline capture manifest must be a UTF-8 JSON object with **exactly**:

* recording_kind: "receiver_with_independent_truth" or
  "receiver_noise_with_staged_pilots";
* recording_unit_sha256, license_evidence_sha256, partition_lock_sha256,
  acquisition_protocol_sha256, page_sha256: 64 lowercase hex strings,
  digests of the respective independently retained records and exact page;
* format: "complex64_le_8192"; sample_rate_hz: positive finite number;
* verified_lawful_offline_use, independent_unit, unexposed_not_reserved,
  complete_gapless, precommitted_full_page_not_event_crop: all JSON true.

The program only checks form, finite samples and page binding. It cannot
authenticate the declaration, license, sample rate, identities, unseen status
or chronology. Custodian verification is mandatory.

```sh
python3 -I -B external_capture.py check capture.json < page.c64
# Do not run the next pipeline without the separately approved local producer:
set -o pipefail
python3 -I -B external_capture.py admit capture.json < page.c64 | "$APPROVED_ONE_SHOT_PRODUCER" > private.bf16
```

Omit `check` at execution if the page has already been independently bound.
`admit` emits exactly 65536 input bytes and nothing else to a non-TTY stdout
on success; downstream must reject an empty or short input and failed pipeline.
Each original is encoded **once** in the authorized production cell, never
by the reader. The development DCT proxy must not be substituted for that
cell in a physical or G2 claim. Hold a single immutable 593920-byte packet.
The trusted reference-only compiler must match the same gain/map/calibration,
including sign, cyclic phase orientation and BF16 representation. Independently
calibrate on a non-original fixture before unsealing. No model assets, main
page, pilot name, coordinates or labels belong in a reader.

For the public query process, provision three new pipes (stdin, stdout, stderr),
cwd=/, close_fds=True, no inherited challenge, audited source and launcher,
OMP_NUM_THREADS=OPENBLAS_NUM_THREADS=MKL_NUM_THREADS=1, MALLOC_ARENA_MAX=2.
Example argv (replace $DIR with the absolute verified package directory):

```sh
python3 -I -B "$DIR/sealed.py" reader "$DIR/dense_reader.py" 8710a227d1381b40a4c38998b3dfec1034eedae9c6a44b9c712798f92c4e8e27
```

Before supplying a packet, require stderr line
`LOCKED:7ac36bd43e15d534072647fdd92a0627e30ef36c33062a1930b8329e1a03f4ce`.
Send the packet once, require READY plus LF, **then** supply the first late
reference to the independent compiler. Send its 1310720-byte bank to the
reader. It returns one UTF-8 JSON line; commit this before requesting the next
reference. Use another process for reverse order, another pair for legacy.
The production compiler's protocol and pinned inputs must be recovered
independently; [the earlier public package](https://github.com/20171806011/EM-FloatFormer/blob/ec138e98508d26c5a6af527bda5f928e606af83f/research/stage14_open_signal/v2j_c_same_rho_audit/REPLAY.md)
lists only signatures for some private components. The public
`development.py` exercises this exact pipe sequence with synthetic inputs.

## Raw adjudication, never a query-side channel

After answers are sealed, a different custodian process with access to the raw
page and one late reference may run:

```sh
python3 -I -B external_capture.py oracle capture.json --reference pilot.c64 --truth truth.json < page.c64
```

The truth JSON requires page_sha256, reference_sha256, label_source_sha256,
truth_fixed_before_reveal=true, start_or_null (integer start or JSON null
only if externally verified absent), duration=769, and label_type =
"physical_independent" or "hybrid_staged" matching the recording class.
Run per query. Log failures including malformed inputs in the denominator;
never select pages by oracle result. A stricter preregistered absent threshold,
if any, must additionally be tested against the returned peak; this private
entrance's default absent gate is <0.75 and does not replace such a freeze.

The independent scanner uses exact integers scaled in units of 2⁻¹⁴⁹ for
binary32, all 7424 lags, energy ≥max/4 and exact cross-multiplied ranking.
Fewer than two eligible lags are rejected, not compared with a fictitious runner.
A constant reference scalar cancels. The positive gate requires peak ≥3/4,
gap ≥1/8 and true winner; results report no coordinates. Exit 0 = declarations
consistent (and raw gate passed in oracle mode), 2 = rejection, 3 = raw failure.
This does not score a physical system by itself. Archive exact onset, grid
coverage, ±64, gauge/order/switch, abstentions, errors and full resource ledger
separately with the sealed answer transcript; `measured_stop` is secondary.
