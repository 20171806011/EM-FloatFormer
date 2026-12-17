# Stage 18: Prompt-Blind Physical Coherence Operator (`B0`) × Unlocked Host Capability

Stage 18 implements the locked 30-slot Bonferroni contract reviewed with Cloud Dot2API (Astra 6.3 `persistent`) following Stage 17 (`0f1372d7`, CI Run `50009672227`), testing the remaining untested coupling: **strictly prompt-blind `B0` $U(1)$-invariant physical coherence states paired with unlocked host capability on official `Qwen/Qwen3.5-4B` (`revision=851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`, BF16)**.

## Architecture & Locked Contract
- **Route B (Primary, `<= 12 CU`)**: Fixed orthogonal `Q_op` (`10` continuous operator tokens, zero symbolic table, zero bridge joint training, `enable_thinking=False`) + `32`-module Full-Attention Prefix-Latched LoRA on layers `{3, 7, 11, 15, 19, 23, 27, 31}` `q/k/v/o` (`r = alpha = 16`, `dropout = 0`, `3,145,728` FP32 trainable params, interleaved `q_proj` output gates isolated). Trained with equal-weight full-vocab CE over `[legal_letter, EOS]` (`AdamW`, `lr = 2e-4 -> 2e-5` cosine, `5%` warmup >= 4 steps, effective batch 8).
  - **Early Diagnostics (`<= 2 CU`, hard gate before production)**:
    - `B-Diag-1`: `16` `B1` fit replay roots, `<= 128` steps -> must reach `>= 15/16` strict.
    - `B-Diag-2`: Reset LoRA -> `128` `B1` fit roots × 2 epochs (`192` steps) -> must reach `>= 57/64` strict on independent non-blind `dev_gate` roots AND `8/8` on the selective intervention engineering panel with `0/64` `POWER_68`/`NULL_68`.
  - **Production (strictly gated on Early Diagnostics + CU projection)**: Reset LoRA -> `384` fit / `128` calib / `64` fresh blind roots per panel (`B1`, `B_ABST`, `B2`: `6/4/7` queries = `1,632` optimizer steps over 2 epochs) + independent `1,632`-step `POWER_68` checkpoint + primary paired contrast `B LoRA vs B Frozen` + `64`-root independent Direction Panel + `8`-root Selective Intervention Engineering Panel.
- **Route A (Secondary, `<= 8 CU`, independent of B early stop)**: 100% frozen `Qwen/Qwen3.5-4B` (`weights_byte_unchanged = true`) reading the identical `B0` quantized table (`render_s18_struct_table`, zero extra detector metadata absent from `B-Cont`), comparing official chat template `enable_thinking=True` (`<= 128` thinking tokens + unique `</think>` + `<= 4` answer tokens + legal EOS) vs `enable_thinking=False` (`<= 4` answer tokens + legal EOS) via strict raw-token-ID parsing (zero `\boxed{}`, zero regex rescue, zero retry). Pre-gated by an `8`-root non-blind cost smoke (`<= 1 CU`).
- **Route C (`B-Struct + LoRA`)**: Strictly `NOT_RUN` in Stage 18 (`p = 1.0`).
- **Locked 30-Slot Bonferroni Gate (`stats_30slot.py`)**: $\alpha = 0.05 / 30 = 0.0016667$:
  - `18` absolute binomial slots (`n = 64, p0 = 0.80`: `61..64 PASS`, `0..40 FAIL`, `41..60 INCONCLUSIVE`).
  - `9` paired two-sided exact McNemar slots (`p <= 0.0016667` and `w - l >= 8`; `11:0` PASS, `10:0` NOT significant).
  - `3` independent `64`-root Direction Panel slots (`both_legal >= 60`, `Y2 + Yrev >= 48`, `Y2 - Yrev >= 16`, one-sided binomial `p <= 0.0016667`).
- **Budget Hard Cap**: `<= 25 CU` total on single L4 session (`<= 2` smoke, `<= 12` B, `<= 8` A, `3` reserved exclusively for metering lag/flush/termination; guaranteed `Active assignments: 0`).

## Module Map
- [`stats_30slot.py`](stats_30slot.py) — Exact 30-slot Bonferroni absolute, paired McNemar, and 4-cell Direction Panel gates
- [`panels_s18.py`](panels_s18.py) — Domain-separated Stage 18 panels (`B1`, `B_ABST`, zero-parity-leak `B2`, `DIR` 64, `ENG` 8 even/odd orthogonal supports), dual oracles, and parity-clean `render_s18_struct_table`
- [`thinking_reader.py`](thinking_reader.py) — Exact chat-template boundary verifier, strict raw-token-ID greedy decoder (`thinking=True/False`), and deceptive-text native bypass verifier
- [`stage18_runner.py`](stage18_runner.py) — Unified CLI (`cpu_precheck`, `bf16_smoke`, `route_b_early`, `route_b_prod`, `route_a_smoke`, `route_a_full`)
- [`tests/test_stage18_operator_host.py`](tests/test_stage18_operator_host.py) — Offline CPU contract & unit test suite
