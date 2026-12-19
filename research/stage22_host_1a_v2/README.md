# Stage 22A Track 1A Stack v2 (`research/stage22_host_1a_v2`)

Self-contained Pure-TF optimization, anti-memorization data, diagnostic clamp, and fail-closed gate package implementing Track 1A `Stack v2` (`EMFF-S22A-STACKV2-TF-v2`, disjoint domain `EMFF_STAGE22_HOST_1A_V2`) without modifying frozen `research/stage22_host_1a/` or `research/stage22_r2/`.

## Components

| File | Purpose |
|---|---|
| `__init__.py` | Versioned constants (`EMFF-S22A-STACKV2-TF-v2`, `tau_flow=0.50`, `WSD-512`, `W_10^addr`, `W_2` stage rules, codec allowlist/banlist, public split list including `a_s2_val64`). |
| `data_s22a_v2.py` | Domain-isolated `A-S1`, `A-D0R`, `A-S2`, `a_s2_val64`, `dev_gate64`, and `B2_NONDEG64` builders reusing canonical Stage 20 / 22A physical primitives read-only. Fixes both Helium-16 memorization loopholes with exact `1:1:1 {T1, T2, T12}` dual-flip counterfactuals, stratified random-Z4 `page_a` (`H = ln 4 = 1.3863` nats), 4-view `{CLEAN, T1, T2, T12}` evaluation + forced `b == 2` stratum, and signed-decimal-only optional multi-SNR `g=0` generation (`snr ~ U(0, 20) dB`, amplitude scales `[0.7, 2.2]`; `space_alpha_bijective_63` hard-banned). |
| `train_eval_s22a_v2.py` | Pure-TF engine (`teacher_forcing=True`, `scheduled_sampling=False`, `self_roll_in=False`, strict `A-D0R -> A-S2` isolation): downward-only per-task L2 cap `tau_flow=0.50` + global clip `1.0` (`torch._foreach_norm`), dynamic EMA `W_10^addr` (`a=b=44.44%`, rest `11.11%`, automatic rebound when `ema > 0.05`), `W_2=(0.5, 0.5)` in `A-D0R`/`A-S2` (`(0.95, 0.05)` strictly in `A-S1`), `WSD-512` (`W=16, lr_peak=2e-4, S_end=410, decay=0.20, lr_end=2e-5, beta2=0.98, wd=0.01`) with `PlatCos` fallback (`ema['a']` var > `0.35`) and blind `a_s2_val64` branch selection, fixed `rsLoRA` `4.0/sqrt(r)`, `P0_act` active-only `lora_B_q[4096, r]` (mutually exclusive with `isolate_q_gate=False`), fail-closed gates (`B2_comp_strict_roots`, `STOP_ADDRESS`, `STOP_EXPOSURE_BIAS`, `STOP_MEMORIZER_TRAP`, strict union `A-S1` `PASS_SIGNAL_GROUNDED` vs `FORMAT_INIT_ONLY` / `VACUOUS_SIGNAL_BLIND`), 5-replay diagnostic clamp (`legal_wrong_A` with recomputed `truth_cf` + FP64 NLL decomposition), `per_view_ce`, `cos(g_a, g_b)` telemetry, right-padded `B=4` micro-batching, `--ckpt-every 32` / `--resume`, and full `--mock` CPU CLI. |
| `tests/test_stage22_host_1a_v2.py` | Fast single-thread CPU unit and mock E2E verification suite. |
| `SHA256SUMS` | POSIX-sorted pure-LF SHA-256 manifest covering every file in this package (excluding `SHA256SUMS`). |

## Running Tests

```bash
python -B -m unittest -v research.stage22_host_1a_v2.tests.test_stage22_host_1a_v2
```

## Mock CPU CLI

```bash
python -B -m research.stage22_host_1a_v2.train_eval_s22a_v2 preflight --out-dir /tmp/s22a_v2_mock --mock
python -B -m research.stage22_host_1a_v2.train_eval_s22a_v2 run_a_s1 --out-dir /tmp/s22a_v2_mock --mock --ckpt-every 2
python -B -m research.stage22_host_1a_v2.train_eval_s22a_v2 run_a_d0r --out-dir /tmp/s22a_v2_mock --mock --ckpt-every 2
python -B -m research.stage22_host_1a_v2.train_eval_s22a_v2 run_a_s2 --out-dir /tmp/s22a_v2_mock --mock --ckpt-every 2
```
