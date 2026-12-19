# Stage 22 Unified Colab L4 Wave-B Q0-Q5 Execution Glue (`research/stage22_waveb_glue`)

Unified, fail-closed execution glue package directly importing and wiring all six merged Stage 22 packages:

1. `research.stage22_host_1a_v2` — Track 1A `Stack v2` Pure-TF engine, `1:1:1 {T1, T2, T12}` anti-memorizer data, 5-replay clamp, and strict union `A-S1` / `A-D0R` / `A-S2` gates.
2. `research.stage22_codecs_v2` — Signed-decimal codec matrix (`base352`, `dense_signed_no_delim_155`, `arrow_colon_209`), SNR-shift OOD audit, isolated `EMFF-S22A-SUFFIX-CANON-v1`, and monkeypatch-free `PromptBlindCodecRenderHook`.
3. `research.stage22_phys_1b_v2` — 4-part GLRT `MF` frontend, `1B-T-HOL` A-D double-dissociation suite, Row 0 `solve_sealed_table_rule_host`, and fail-closed `eval_1bt_frozen_host_v2`.
4. `research.stage22_l4_engine` — `backend_tuple` lock, `P0_act` / `FP32FusedSwiGLULoRA` primitives, Phase-0 parity microbench, Wave-B manifest validator, and `GpuStopSafetyGuard`.
5. `research.stage22_stats_v2` — Dot2API #58 non-zero paired margin inference (`+0.20 / -0.05`), exact Binomial / 3D-DP shared-root Beta-Binomial calibration, and `confirm128` power tools.
6. `research.stage22_parity_strict` — 6-criterion batch-vs-serial gradient/optimizer parity certifier with automatic `SERIAL_B1_UNCACHED` fallback, per-flow clip order (`0.50 -> 1.00`), lagged training-only EMA `W_10^addr`, and SwiGLU dtype-exit benchmark.

## Files

| File | Purpose |
| :--- | :--- |
| `__init__.py` | Locked spec constants, Q0-Q5 thresholds, banned `alpha63` alias set, SHA-256 and pure-LF finite JSON helpers. |
| `waveb_q0_q5_pipeline.py` | Single fail-closed CLI & programmatic API wiring Q0 through Q5 (`--stage q0|q1|q2|q3|q4|q5|all`, `--mock`, `--device cuda --dtype bfloat16`, `--out-dir`). |
| `tests/__init__.py` | Test package marker. |
| `tests/test_waveb_q0_q5_glue.py` | Single-thread (`torch.set_num_threads(1)`) E2E `--mock` Q0-Q5 test suite and adversarial fail-closed gate tests. |
| `SHA256SUMS` | POSIX-sorted pure-LF SHA-256 manifest of every file in this package (excluding `SHA256SUMS`). |

## Stage Map

| Stage | Scope & Fail-Closed Gates |
| :--- | :--- |
| **Q0** | 5-replay diagnostic clamp (`all_free`, `clamp_A`, `free_A_clamp_B`, `clamp_AB`, `legal_wrong_A`), `T1/T2/T12` split, and M16 16-step `SIGN` orientation probe (`paired` vs `pos_only` + layer hidden-diff ratios). |
| **Q1** | M14 Phase-0 parity microbench + Wave-B manifest validation (`blind64` sealed, `49.50 MiB/page`, `<19.5 GiB`) + Ruling H6 cross-package flag reconciliation + Q14 6-criterion batch/cache parity cert with automatic fallback to `SERIAL_B1_UNCACHED` + per-flow jump-spike decoupling audit. |
| **Q2** | `base352` anchor locked to Q1's `backend_tuple` and execution mode (`B=4` when certified, `B=1` on serial fallback), `bypass == 0.0`, frozen-weight SHA-256 start/end invariance. |
| **Q3** | `Stack v2`: `A-S1 v2` strict 6-condition intersection (`FORMAT_INIT_ONLY` issues no downstream ticket) -> 3-seed `A-D0R` (`22100, 22101, 22102`, Q12 Binomial + shared-root Beta-Binomial calibration + `B|gold_A` per seed x intervention) -> `WSD-512 A-S2` with strict zero `A-D0R -> A-S2` leak guard and blind `a_s2_val64` branch selection. |
| **Q4** | 3-arm signed-decimal codec matrix (`base352` vs `dense_signed_no_delim_155` vs `arrow_colon_209`) gated on Dot #58 dual `T_ORACLE` (`>=58/64` AND `<=3/64` drop vs `10 dB`, two distinct conditions). Hard-bans all `alpha63` aliases from `1B-T`/`blind64`. |
| **Q5** | Frozen strong-host `1B-T` on `stage22_1bt_pub128` (`PromptBlindCodecRenderHook`, monkeypatch-free) + `1B-T-HOL` A-D + Q12 non-zero margin interval inversion (`+0.20 / -0.05`, zero-diff McNemar rejected, separated IUT/Holm/Bonferroni) + Row 0 `solve_sealed_table_rule_host` ceiling table. Keeps `blind64` sealed (`HOLD_BLIND_SEALED_UNTOUCHED`). |

## Cross-Package Ruling H6 Flag Mapping

- `research.stage22_host_1a_v2.train_eval_s22a_v2.validate_q_gate_flags(p0_act_active_q_only=True, isolate_q_gate=True)`
- `research.stage22_l4_engine.l4_accel_primitives.validate_qproj_flags(compact_q_only=True, isolate_q_gate=False)`

Both denote `P0_act` active-only `q_proj` (`lora_B_q[4096, r]` on Qwen3.5-4B) with `rsLoRA scaling = 4.0 / sqrt(r)` (`1.0` at `r=16`).

## Usage

```bash
# Fast CPU mock end-to-end Q0 -> Q5
python -B -m research.stage22_waveb_glue.waveb_q0_q5_pipeline --stage all --mock --out-dir /tmp/waveb_mock

# Colab L4 live run
python -B -m research.stage22_waveb_glue.waveb_q0_q5_pipeline --stage all --device cuda --dtype bfloat16 --out-dir /tmp/waveb_l4

# Unit tests (single-thread CPU)
python -B -m unittest -v research.stage22_waveb_glue.tests.test_waveb_q0_q5_glue
```
