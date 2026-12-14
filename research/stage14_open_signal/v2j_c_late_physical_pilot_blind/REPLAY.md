# Offline verification and custodial replay

The public part is a checksummed report and precommitment, not release of the study implementation or blind data. It contains no retained packet, per-wave output, resolved window, reference bytes, seed, waveform, weights or private path. The [source digests](SOURCE_SIGNATURES.json) identify the authorized local audit sources. Matching this public manifest proves integrity, not identical scientific replay without the authorized pinned materials.

```sh
sha256sum -c SHA256SUMS
python3 -I -B -S -m json.tool HELDOUT.json >/dev/null
python3 -I -B -S -m json.tool CUTS.json >/dev/null
```

For an authorized holder with the signed source bundles and same pinned CPU runtime, first check each SHA256SUMS and the raw CORE.sha256. These are the relevant replay entry points, not network actions. A separate custodian may supply a *new* hidden seed to independently replicate after freezing source and scoring; never ask the decoder or publication/telemetry layer to accept a seed. Audit of the historical blind run does not generate a second prefix. Exact secrets and phase records are not recoverable from these commitments.

```sh
# Verify fixed public developmental code and independently computed raw scores.
(cd "$A_METHOD" && python3.12 -I -B -S test_public.py && python3.12 -I -B -S verify_development.py)
(cd "$B_RAW" && python3.12 -B -S dev_check.py | cmp - DEV.json)

# Custodial confirmation: all paths are absolute and approved.
# $PRIVATE_RUN_PARENT holds salt.bin of exactly 32 bytes, precommitted before generation.
# $OUT is a new child of that private parent. Do not upload, view in chat, or copy its artifacts.
python3.12 -I -B -S "$AUDIT/custody_run.py" --producer-dir "$A_METHOD" --raw-dir "$B_RAW" \
  --cell "$PRIOR_SECCOMP" --py "$PINNED_PYTHON" --project-src "$SRC" --a-package "$HOST_A" \
  --linux "$LINUX_G2" --prior "$FROZEN_PRIOR" --cache "$AUTHORIZED_CHECKPOINTS" \
  --parent-host "$C25_PARENT" --scipy-wheel "$PINNED_SCIPY_WHEEL" --out "$OUT" \
  --split heldout --seed-commit "$COMMITTED_SEED_SHA256" --e4-prereg "$E4_FREEZE_SHA256" \
  --wire-freeze "$WIRE_FREEZE_SHA256"
```

The trained G2 binding and why it is Linux-diagnostic-only are documented in the [unchanged earlier review](../v2j_c_g2_linux_text_review/README.md). The reference is a real *additional synthetic physical observation*, not zero side bits and not an answer/window. No QR checkpoint, private inverse, raw capture, or corpus labels reach the reader. Observed baseline CPU/GPU accounting is simply no paid runtime and 0 CU, not zero energy. All splits are controlled civil waveforms, not field acquisition.
