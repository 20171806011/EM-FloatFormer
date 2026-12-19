# Stage 22 Choice-A Single-Colab-L4 Wave-B Driver (`research/stage22_colab_driver`)

Self-contained, disconnect-proof launcher and telemetry driver for Stage 22 Wave-B under Dot2API #59 **Choice A**:

- Runs ONLY `bootstrap -> q0 -> q1 -> q2 -> q3 -> q4 -> q5` serially on a single Colab L4 (`--gpu L4`).
- Hard-blocks `q6`, `q7`, `confirm128`, `blind64`, `blind128_v2`, and `--stage all` from entering this session.
- Keeps `blind64` sealed (`HOLD_BLIND_SEALED_UNTOUCHED`) and releases the L4 immediately after Q5 (or on any error/interrupt) so Checkpoint E1 can be reviewed independently.

## Files

| File | Role |
| :--- | :--- |
| `__init__.py` | Locked Choice-A constants, pinned `Qwen/Qwen3.5-4B` revision, SHA-256 and pure-LF finite JSON helpers. |
| `remote_stage_templates.py` | Remote Colab script renderers: `render_bootstrap_script`, `render_stage_script`, and `render_kernel_probe_script`. |
| `colab_waveb_driver.py` | `--dry-run` (default) and `--live` orchestrator with `classify_stage_abort`, OOB HTTP `<stage>_status.json` polling, `_kernel_probe` reconnect recovery, Ruling M-10 `compute_abi_sha256` vs exact `backend_tuple_sha256` validation, `--halt-on-serial-fallback`, `colab usage` polling, wall-clock `est_cu` primary guard, bounded `<=45s` pre-stop champion vault salvage, and guaranteed `try ... finally` `colab stop` + bounded `<=60s` release-settle verification (`0.00/hr` & `Active assignments: 0`). |
| `checkpoint_vault.py` | Git-isolated (`assert_outside_git_repo`), chunked (`<=16 MiB`, default `8 MiB`, per-chunk + whole-file SHA-256 verified) LoRA-only (`a_s2_lora_only.pt`) & wheel (`causal_conv1d*.whl`) vault emitting D10-clean `champion_vault_manifest.json` (zero host paths/usernames). |
| `tests/__init__.py` | Test package marker. |
| `tests/test_colab_driver.py` | Offline unit test suite covering Choice-A guards, `--dry-run` zero-subprocess generation, `finally` GPU stop on failure, WebSocket drop recovery (including already-completed remote stages), tarball checkpoint exclusion, usage parsing, and pure-LF hygiene. |
| `SHA256SUMS` | Sorted POSIX relative-path SHA-256 manifest (pure LF). |

## Remote Script Behavior

- **Bootstrap (`bootstrap.py`)**: Checks CUDA availability, VRAM `>= 20.0 GiB`, and BF16 support; disables TF32 (`allow_tf32 = False`); clones or updates the repo and detaches strictly at the pinned 40-hex commit SHA; installs `flash-linear-attention`; attempts binary-only (`--only-binary=:all:`) `causal-conv1d`; ensures `transformers` exposes `Qwen3_5ForConditionalGeneration`; downloads pinned `Qwen/Qwen3.5-4B` (`851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`) into `/content/hf_cache`; writes `bootstrap_env_manifest.json`, `bootstrap.rc`, `bootstrap.log`, and `bootstrap_receipts.tar.gz`.
- **Stage Runners (`stage_q0.py`..`stage_q5.py`)**: Launch `research.stage22_waveb_glue.waveb_q0_q5_pipeline --stage <stage> --device cuda --dtype bfloat16 --out-dir <out_root>` through a `runpy` child trampoline so `allow_tf32 = False` and real in-process `torch.cuda.max_memory_allocated` / `max_memory_reserved` are captured. Stdout+stderr stream live to `<stage>.log` with periodic heartbeat lines to keep Colab WebSockets active. Checkpoints (`.pt`, `.pth`, `.safetensors`, `.bin`, `.ckpt`) stay on `/content/` for downstream `Q3 -> Q4 -> Q5` and are excluded from `<stage>_receipts.tar.gz`.
- **Kernel Probe (`probe_kernel.py`)**: Emits sentinel-delimited JSON reporting kernel liveness, CUDA memory stats, remote PID liveness, `<stage>.rc`, `<stage>_receipts.tar.gz` status, and log tail so reconnect recovery never double-launches an active GPU job and never re-runs a stage that already finished with `rc == 0`.

## Usage

```bash
# Safe offline dry-run (default; zero colab subprocess calls)
python -B -m research.stage22_colab_driver.colab_waveb_driver --dry-run --out-dir ./dryrun_waveb

# Live Choice-A single-L4 run (requires explicit --live and exact 40-hex --commit-sha)
python -B -m research.stage22_colab_driver.colab_waveb_driver --live --commit-sha <40-hex> --out-dir ./live_waveb

# Unit tests
python -B -m unittest -v research.stage22_colab_driver.tests.test_colab_driver
```

Note on Dot2API #61 closures:
- **Q0 single end-to-end gate**: live runs including `q0` without `--q0-ckpt` fail closed before calling `colab usage` or `colab new` unless `--allow-q0-sign-probe-only` is passed explicitly. When enabled, the driver forwards `--allow-diagnostic-q0-no-ckpt` into `stage_q1.py` (deduplicated, without mutating `stage_extra_args`), still rejects failed diagnostic Q0 receipts, and records `q0_scientific_ticket_issued: false` and `q0_advancement_mode: "EXPLICIT_DIAGNOSTIC_OPT_IN_NO_ARCHIVED_CKPT"` in `execution_plan.json` and `driver_summary.json`.
- **Q5 pre-registered support lock**: `validate_extra_args` blocks `--q5-n-roots`, `--q5-ctrl-n`, `--n-roots`, `--ctrl-n`, `--base-split`, `--q5-base-split`, and `--allow-exploratory-root-overlap` (plus `--q2-steps < 16`), and Q5 receipt verification rejects `DIAGNOSTIC_ONLY*` / `EXPLORATORY_ONLY*` verdicts and `formal_pub128_support_verified != true` when present.
- **Budget semantics**: `--cu-safety-reserve` (default `1.0`) lowers the local wall-clock stop trigger to `max_cu_budget - cu_safety_reserve`. In-stage `colab usage` polling runs on a daemon thread so the deadline-independent monitor terminates the stage on time even if usage polling blocks. All plan/summary/release receipts record `BEST_EFFORT_CLIENT_STOP_TRIGGER_WITH_SAFETY_RESERVE_NOT_PROVIDER_HARD_CAP`, `local_exit_equals_released_capacity: false`, and `durable_stop_receipt_required: true`.
