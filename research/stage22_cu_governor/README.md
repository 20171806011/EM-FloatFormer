# Stage 22 NVIDIA L4 VRAM, Roofline & CU Safety Governor (`research/stage22_cu_governor`)

Pure-stdlib analytical VRAM/Roofline/CU governor and reusable, dependency-injected Colab session watchdog library for the Wave-B L4 execution queue (`Q0-Q7`). Zero network, `subprocess`, Colab API, or GPU dependencies inside the library modules.

## Contents

- `l4_vram_and_cu_model.py`
  - Hardware anchor: single `NVIDIA L4` (`22.034 GiB` physical, strict `< 19.5 GiB` safety guard, `121 TFLOPS` BF16, `300 GB/s`, ridge `403.333 FLOPs/Byte`, `2.73 CU/hr`, remaining balance `2,428.76 CU`).
  - `Qwen/Qwen3.5-4B` analytical model (`4,205,751,296` tied text params, `7.2153 GFLOPs/tok` non-attention linear+GDN+conv, causal full-attention `QK^T+AV` `< 1%` share):
    - Exact `mamba_ssm_dtype='float32'` GDN cache accounting: **`49.50 MiB/page`** (`48.00 MiB` FP32 recurrent + `1.50 MiB` BF16 conv), NOT `25.50 MiB`.
    - Immutable `S_sys` (`187` tokens): **`55.34375 MiB`** (`49.50 MiB` GDN + `5.84375 MiB` FA KV).
    - Micro-batch activation memory for `B = 4 / 8 / 16` (and `B = 1`), separating GDN/FA activations, BF16 MLP activations, gathered `lm_head` logits, and `live_graphs` pair-by-pair backward.
    - Explicit **FP32-fused SwiGLU residual buffer** (`18 B/elem` across wrapped layers per live graph, preventing BF16 `+-3.91e-3` half-ULP annihilation).
    - Canonical adapter profiles: `P0_act` (`2,621,440` active, saving `524,288` dead `q_gate` params / `6.00 MiB` param+Adam), `C-QGate` (`3,145,728`), `M2-act` (`4,882,432`), `M6-act` (`4,915,200`), `P2_act` (`5,509,120`), `B1c-LoRA`, and `B1c-DoRA`.
  - Explicit **`B1c-DoRA` OOM Proof (`REJECT_OOM_GUARD`)**: autograd full-rank FP32 col-norm saves add `9.06 GB` decimal (`8.44 GiB`) across `32` MLPs + `4.04 GB` (`3.76 GiB`) across `24` GDNs (`13.10 GB` decimal / `12.20 GiB`; `13.30 GiB` incl. `8` FA layers; conservative `+13.1 GiB` note -> `22.28 GiB > 22.034 GiB`), returning `REJECT_OOM_GUARD` at every batch size `B = 1 / 4 / 8 / 16`.
  - Full `Q0-Q7` Wave-B campaign simulation (incl. `Q7` pure-attention `Qwen/Qwen2.5-3B` `S5` + `Track 1D` `4B` check) asserting every stage passes `< 19.5 GiB` and remains `< 1.5%` of `2,428.76 CU`.
  - Finite pure-LF JSON helpers (`assert_finite_json`, `dumps_finite_json`, `write_finite_json_lf`) rejecting `NaN`/`Infinity`.

- `colab_session_watchdog.py`
  - `ColabSessionWatchdog`: dependency-injected (`probe_fn`, `restart_fn`, `stop_fn`, `usage_fn`, `clock_fn`, `wall_clock_fn`, `sleep_fn`) lifecycle guard implementing:
    - `_kernel_probe`: health-check normalizer handling `bool`, `dict`, `KernelProbeResult`, timeouts, disconnect exceptions, and non-finite telemetry rejection.
    - `conn_lost` auto-restart with exponential backoff up to `max_restarts`, resetting consecutive failure counts on recovery and stopping when exhausted.
    - Idle-GPU auto-stop guard (`idle_timeout_s`, activity resets via `record_activity` or GPU utilization above threshold) and hard session CU cap stop.
    - Context manager & `run_until_stopped` loop guaranteeing `stop_and_release` in `try/finally` with stop-retry and fail-closed verification.
  - `parse_colab_usage_text`, `verify_gpu_release_receipt`, `assert_gpu_release_receipt`: strict fail-closed verifier for `gpu_release_receipt.json` checking pure LF, no UTF-8 BOM, finite JSON, canonical `receipt_sha256`, word-boundary exact `"Active assignments: 0"` AND exact `"0.00/hr"`, and zero contradictions between declared flags and raw usage text.

- `tests/test_cu_governor.py`: Fast single-thread CPU unit tests (`torch.set_num_threads(1)`).

## Quick Verification

```bash
python -B -m unittest -v research.stage22_cu_governor.tests.test_cu_governor
python -B -m research.stage22_cu_governor.l4_vram_and_cu_model --check-b1c-dora
python -B -m research.stage22_cu_governor.l4_vram_and_cu_model
```
