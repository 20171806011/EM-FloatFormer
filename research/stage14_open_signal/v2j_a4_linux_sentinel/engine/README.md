# A4: Linux-native, manually interlocked one-arm engine

**Diagnostic method only. No historical fit in this package.** The [A3 issue](https://github.com/20171806011/EM-FloatFormer/commit/ffab07274c6257bd8c02bd90a24166f8c556977e)
is an input reference, not a passing score. The
[R5 failure](https://github.com/20171806011/EM-FloatFormer/tree/51d194876ac71d5f1c89833770cd68c8719ac413/research/stage14_open_signal/v2j_a_guarded_archive)
and V2-I NO_GO both stand. A4 is a different native diagnostic; it does not equate Windows
and Linux tensors or historical outcomes, authorize independent trials, or select a model.

## What ran

Before the disposable test, [FREEZE.md](FREEZE.md), stage.py, linux_run.py, engine.py,
contract.py and audit.py were staged with joint digest
`2a6ce8b59099a361ef79a100f4f4e2c3fc93e1a68ea809aaa95e1227b763e6d2`.
One guarded child performed **one** FP32 AdamW update on random compact maps and random
targets, seed 740520. No checkpoint reads, historical waveform generators, historical
fits or GPU. Training-shaped maps: four 4,096-row inputs, 508,166,144 bytes combined.
The optimizer guard had one valid call; the negative harness directly challenged its
pre-step callback outside the allowance and again after the sole step. A wrong
FP32 packet hash was rejected. Private sidecars matched the [published synthetic
receipt](synthetic_receipt.json) on independent readback. Exit 0, 29.7934 s supervised
worker wall time / 56.8514 s summed worker CPU, peak address space 1,961,201,664 B,
wait4 max RSS 1,403,068,416 B; the hard AS limit was 2,999,984,128 B from pre-import.
These are measurements of this single run, not a duration or peak guarantee for a full fit.

The input stream and legacy materialized path matched on all four random 128-member
fixtures, paired FP32 and BF16, with 64-member forwards. The originally rounded BF16
signal goes to the same FP32 reader. The third row uses a separately initialized
192-wide reader; the fourth uses an untrained two-role reader.

| Fixture | signal / null forward calls in the checked stream |
| --- | ---: |
| TIMING full116 | 4 / 0 |
| TIMING first92 | 4 / 0 |
| TIMING direct | 4 / 0 |
| AMP first92 | 8 / 8 |

This comparison checks complete score objects for the synthetic fixtures; it is not
training parity for the three untrained protocols. There was no synthetic FREQ, C5,
full 1,280-step optimizer run, factorial run or data-bearing evaluation in this test.
The actual 13-slice A3 receipt and the private mock seal were also jointly validated
through `contract.prereq` offline with neither Torch, NumPy nor research imports,
including their equal runtime manifests. This read-only metadata check is not a new issue.
See [tests](offline_tests.txt): nine offline groups including **311** per-field defects
and **16** rejected receipt mutations (worker hashes recomputed before semantic checks).

## Design and limits

1. Assemble A3 exactly as before. Reuse its 53-file Linux base, A2 provenance loader,
   metadata, streaming and logical checks; keep A3 untouched. Materialization verifies
   two public V2-I archives but does not install them in the launcher. The child uses
   the original R5 seccomp bootstrap, one process with its restricted threads, four
   pinned CPU cores, a separate parent deadline and independent wait4 evidence. This
   is a trusted-controller workflow, not an attestation service for an adversarial host.
2. Bind each prospective action to the one separately approved A3 issue (digest hard
   pinned), a matching A4 smoke with original sidecars, this code, runtime, exact
   earlier receipts and manual deadline. All epochs of one fit are a single reservation.
   A successfully consumed prefix can be continued only at the **next** arm. The
   coordinator must separately establish exclusive custody, authorization, remaining
   exposure and absence of concurrent or off-machine fits. No design here enforces
   global accounting after restoration, across machines or against a privileged caller.
3. On an authorized arm, bind the exact Linux training inputs to A3 before any
   optimization. Use the same 4,096 compact FP32 rows for all 40 epochs; the actual
   R5 prefix drops 24 signal rows, coordinate rows and masks. Inputs live inside the
   mappings and are re-hashed after use. Full materialization of all evaluation
   packets at once is unnecessary. After the fit the frozen reader alone receives
   64-row chunks; each incoming packet, coordinate/mask pair, role direction and
   null is checked. Evaluation slices are regenerated only after fitting and must
   first match A3. A failure, including a delayed mismatch, consumes the arm and
   stops the chain. There is no fallback or automatic retry.
4. The counter hooks into one original AdamW optimizer, checking parameter identity,
   order, finite gradients, learning-rate curve and independent step states.
   Each real step is reserved before dispatch; progress is re-recorded every 32 steps
   and at the terminal step. On interruption, a last outstanding reservation can be
   ambiguous by one step. Treat the **entire arm** as unavailable, never infer it is
   safe to replay from the log. A committed receipt uses an exclusive link to a
   fully written file, not an overwrite. The arm checkpoint is an evidence receipt,
   **not** a serialized trainable reader or an in-epoch resume point.
5. The engine alone cannot issue scientific approval. Arm 1 is the original TIMING
   full116 seed 2241900. Audit and preserve this partial snapshot **before** arm 2,
   since the auditor accepts only exact terminal prefixes of 1 or 35. A 35-arm
   panel would mean 44,800 steps and 370 paired score vectors: 130 scalar-task
   vectors plus 240 orientation vectors (40 role cells × 3 conditions × 2
   directions), with 120 orientation records, 40 odd records and one auxiliary
   registered-on-this-platform factorial. AMP/C5 full116 are not in the allocation;
   they need ten *additional* fits for native matched comparisons and remain missing.
   The engine exports no scientific threshold verdict, omits no bad predictions,
   and allows no independent data, model selection or next stage.

## Reproduce the offline audit

Use a clean Linux x86-64 CPython 3.12, absolute canonical paths and Bash. Check this
directory against a separately held SHA256SUMS digest first. E is the exact CPU
environment from A3. A3_RELEASE contains A3's five pinned worker files and audit.py;
R5 is the *materialized* Linux base with its two public history archives;
A2 contains admission/ and basis/ at [36f4b5a](https://github.com/20171806011/EM-FloatFormer/commit/36f4b5a93e40e9df96e95db9e083abde9941d343).
CTRL is a new directory outside Git. No installs, web requests or scientific runs:

```bash
sha256sum -c SHA256SUMS
PY=("$E/venv/bin/python" -I -B -S -u -X pycache_prefix=/dev/null)
"${PY[@]}" stage.py "$A3_RELEASE" "$R5" "$A2" "$CTRL"
"${PY[@]}" test_offline.py "$CTRL"
"${PY[@]}" check_synthetic.py "$CTRL"
```

The checker verifies the actual public evidence, not an absent private ledger;
runtime timings and process identifiers cannot be expected to reproduce byte-for-byte.
For a **separately approved**, disposable synthetic run only: create a private 0700
SCRATCH, use a new path SMOKE under a private 0700 parent, do not set
STAGE14_PUBLIC_CACHE_DIR, and supply no cache/reference argument. Execute once:

```bash
RT=(--wheel "$E"/wheels/torch-2.12.1+cpu-cp312-cp312-manylinux_2_28_x86_64.whl
    --packages "$E/venv/lib/python3.12/site-packages")
"${PY[@]}" "$CTRL/linux_run.py" mock "${RT[@]}" --scratch "$SCRATCH" --out "$SMOKE"
"${PY[@]}" "$CTRL/audit.py" mock --control "$SMOKE" --control-sha256 "$REVIEWED_MOCK_SHA"
```

## Coordinator-only interface, not a work order

These are private interfaces, not permission. Do not send receipts, per-member
outputs, checkpoint files, paths, local approval digests or ledger contents outside
the authorized environment. A3_FILE points to the original verified issue receipt.
LEDGER is initially empty and 0700; it may contain only the consecutive arm folders.
Use distinct directories for worker scratch, the cache, A3, mock, per-arm ledger and
postflight snapshots. All paths stay outside Git and the staged controller.
Neither the script's plan printout nor a copied digest grants execution authority.

```bash
BASE=(--ledger "$LEDGER" --control "$SMOKE" --control-sha256 "$REVIEWED_MOCK_SHA"
      --reference "$A3_FILE" --reference-sha256 "$A3_SHA" --a3-permit-sha256 "$A3_PERMIT")
ONE=("${RT[@]}" "${BASE[@]}" --cache "$AUTHORIZED_CACHE" --scratch "$SCRATCH"
     --index "$INDEX" --wall-s "$WALL")
"${PY[@]}" "$CTRL/linux_run.py" plan "${ONE[@]}"
```

The deadline must be explicitly chosen (positive integral seconds ≤ 3,600 per
worker). Planning checks names, code, controlled CPU environment, input references,
scope and prior receipts without loading weights or starting a worker. Only after
independent review can the owner-authorized coordinator replace `plan` by `arm`
with exactly the same arguments and append `--approve` and that one reviewed digest.
A local spent marker is recorded before launch. Never erase it or a partial receipt.

To verify a completed **one-arm** or **35-arm** ledger, the coordinator first pins the
ordered list of raw `arm.json` SHA-256s. BUNDLE_SHA is SHA-256 of that JSON list,
compact ASCII with no spaces or newline. MODE is sentinel or complete35. SNAP is
a new path under a private parent.

```bash
"${PY[@]}" "$CTRL/audit.py" "$MODE" "${RT[@]}" "${BASE[@]}" \
  --arm-bundle-sha256 "$BUNDLE_SHA" --snapshot "$SNAP"
```

After checking all exit records, scores and associations, this writes private
`score.json` and `ledger.json` for the separate v2j_a4_scoring_input_v1 scorer.
Keep insertion order, the first snapshot and its outside digest. Every published
finding needs its own scientific audit. A failure, partial state, or missing sidecar
is not a scored result.
