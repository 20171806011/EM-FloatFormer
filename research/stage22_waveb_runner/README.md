# Stage 22 Wave-B L4 Master Orchestrator & Six-Package E1 Bundler

Fail-closed Wave-B `Q0-Q7` Colab L4 orchestrator and Dot2API #58 six-package
Checkpoint E1 bundler under `research/stage22_waveb_runner/`.

## Files

- [`__init__.py`](__init__.py): Locked spec IDs, L4 billing anchors (`2.73 CU/hr`),
  exact CFO two-half aliasing boundary (`pi / 256`), disqualified `1B-T` codecs
  (`space_alpha_bijective_63`), the 8 Dot2API #58 poison-pill IDs, and the 6 E1
  package identifiers.
- [`waveb_l4_orchestrator.py`](waveb_l4_orchestrator.py): Fail-closed `Q0-Q7`
  orchestrator enforcing:
  1. Signed, non-null `R2_GATE_TICKET_V2.json` verification (canonical HMAC-SHA256,
     strict finite/no-duplicate-key JSON, zero `null` values, rejects legacy `v1`).
  2. All 8 Dot2API #58 poison pills verifying `downstream_launch_ticket is None`
     and `launch_authorized is False` before any GPU step can launch.
  3. `_kernel_probe` bounded exponential-backoff recovery on WebSocket/transport
     disconnects (including `subprocess.TimeoutExpired`) without repeating completed
     phases.
  4. Per-phase and cumulative CU estimates/actuals with hard budget ceilings
     (`9.8 CU` Q0-Q5, `22.3 CU` Q0-Q7).
  5. Unconditional `finally:` `colab stop` cleanup hook writing an atomic pure-LF
     `waveb_run_ledger.json` even on failures or interrupts.
  6. Hard `blind64` air-gap inside `Q0-Q7` plus separate one-shot, anti-replay,
     expiring HMAC-signed `E1_SIGNED_UNSEAL_TOKEN` verification (`authorize_blind64_unseal`),
     which never opens `blind64` data itself.
- [`e1_six_package_bundler.py`](e1_six_package_bundler.py): Assembles and audits
  all 6 Dot2API #58 Checkpoint E1 packages:
  1. `pkg_1_gate_ticket_and_poison_pills`: signed v2 ticket, 8 poison pills, legacy v1 rejection.
  2. `pkg_2_role_and_data_split_ledger`: disjoint split registry (V1/V2 blind isolated,
     `confirm32` spent, `ENG-8` regression-only), role schema & zero-score missing-root policy.
  3. `pkg_3_track_1a_run_tickets_and_isolation`: `A-S1` `PASS_SIGNAL_GROUNDED`, 3+-seed `A-D0R`
     strict + counterfactual free suffix + D0R isolation, `A-S2` same-codec `A-S1` warm-start +
     `T1/T2/T12` balance + unique checkpoint, and batch-gradient/cache parity receipt.
  4. `pkg_4_track_1bt_pub128_glrt_hol`: frozen strong-host `1B-T pub128`, decoupled pre-render
     table seal, alias-free CFO admission (`< pi/256`), calibrated GLRT controls, `1B-T-HOL` A-D
     with raw-`G0` defect readout, controls, uncovered/abstention ledger, primary contrast & NI.
  5. `pkg_5_reproducible_stats_replay_lean_ci`: reproducible effect/denominator/direction/family-correction
     report (`1C` cannot substitute for `1A`/`1B`), public replay manifest, per-item Lean Cloud-CI URLs.
  6. `pkg_6_oneshot_scorer_dryrun_signoff`: non-blind one-shot scorer dry-run + independent sign-off
     manifest (`independent_arbiter` + `operator`, frozen gates, V2 independent seal).
  Emits `HOLD_E1 / HOLD_BLIND` if any single required file, field, signature, finite-number
  check, cross-package SHA-256 link, or gate threshold fails or is missing.
- [`tests/test_waveb_runner.py`](tests/test_waveb_runner.py): Pure-offline unit & E2E
  verification suite covering Gate Ticket V2, legacy V1 rejection, all 8 poison pills,
  `_kernel_probe` auto-recovery, `finally: colab stop` cleanup on success/abort, CU budget
  guards, `blind64` air-gap & one-shot unseal token anti-replay, full 6-package E1 bundler
  missing-package/missing-field HOLD checks + synthetic complete-bundle PASS, and package
  hygiene + `SHA256SUMS`.
- [`SHA256SUMS`](SHA256SUMS): POSIX-sorted pure-LF SHA-256 manifest.

## Offline Verification

```bash
python -B -m unittest -v research.stage22_waveb_runner.tests.test_waveb_runner
```

CLI tools default safely to offline checks (`--dry-run` on the orchestrator; no Colab/GPU/network
calls or `blind64` reads). Signing keys are supplied strictly via environment variable
(`EMFF_TICKET_HMAC_KEY`) or `--hmac-key-file` and are never embedded in source files.
