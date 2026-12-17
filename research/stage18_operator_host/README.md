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
- [`SHA256SUMS`](SHA256SUMS) — Cryptographic digest manifest for all Stage 18 code & JSON artifacts

## Real `Qwen/Qwen3.5-4B` L4 BF16 Outcomes (`5.00 CU` net: `2,475.14 -> 2,470.14 CU`, `Active assignments: 0`)

### 1. Pre-Registered Stage 18 Gates & Empirical Results
- **Offline CPU Precheck** ([`results/stage18_cpu_precheck.json`](results/stage18_cpu_precheck.json)): **`PASS`** (`all_cpu_prechecks_passed = true`; dual-oracle `B1/B_ABST/B2/DIR = 64/64`, `ENG = 8/8` cross-pair Gram `0.0`, `B2` zero-parity-leak `16/16` cells = `16`, `POWER_68` 100% byte-identical, spacings disjoint, struct header parity clean, mock deceptive bypass `0.0`).
- **Live BF16 Smoke** ([`results/colab_bf16/gpu_env_stage18.json`](results/colab_bf16/gpu_env_stage18.json), [`results/colab_bf16/stage18_bf16_smoke.json`](results/colab_bf16/stage18_bf16_smoke.json), [`results/colab_bf16/stage18_bf16_smoke_fla.json`](results/colab_bf16/stage18_bf16_smoke_fla.json)): **`PASS`** (`NVIDIA L4 22.03 GB`, `torch 2.14.1+cu130`, `transformers 5.24.1`, `peak_vram_gb = 17.928 GB`; exact chat-template boundaries under `thinking=True/False`, fork parity `<= 0.125` [Triton `flash-linear-attention 0.6.1`: `0.0` nothink / `0.0625` think], 32-module whitelist + 8-layer `q_proj` gate isolation, `deceptive_text_native_bypass = 0.0`).
- **Route B Primary — Early Diagnostics** ([`results/colab_bf16/stage18_route_b_early_bf16.json`](results/colab_bf16/stage18_route_b_early_bf16.json)): **`NOT_RUN_EARLY_GATE`** (`B-Diag-1` on 16 `B1` fit roots / 96 queries, 128 steps / 11 epochs, fixed orthogonal `Q_op` + `3.15M` 8-layer Full-Attn Prefix-Latched LoRA, `lr = 2e-4 -> 2e-5`):
  - `strict_roots = 3/16` (gate required `>= 15/16`), `query_correct = 63/96` (`65.6%`, `query_legal = 96/96`), `mean_fit_ce = 0.3375` (trapped at the `2/3` text-only majority prior / $\frac{1}{2}\ln 2 = 0.3466$ ceiling); `deceptive_text_native_bypass = 0.0`.
  - Per pre-registered contract: `B-Diag-2 = SKIPPED_AFTER_DIAG1_FAIL`, `route_b_prod = NOT_RUN_EARLY_GATE` (`p = 1.0`).
- **Route A Secondary — Non-Blind Smoke** ([`results/colab_bf16/stage18_route_a_smoke_bf16.json`](results/colab_bf16/stage18_route_a_smoke_bf16.json)): **`NOT_RUN_THINK_TRUNCATION_STOP`** (`weights_byte_unchanged = true`, `8` roots/panel = `136` queries/arm):
  - `enable_thinking=False`: `B1 = 0/8` (`24/48`), `B_ABST = 0/8` (`10/32`), `B2 = 0/8` (`12/56`, `comp = 1/8`), `136/136` legal (`42.2s`, `0.16s/query`); micro-diagnostics `SINGLE_ROW = 4/4 (100%)`, `GIVEN_MOD4 = 0/4`.
  - `enable_thinking=True` (`<= 128` think tokens): `B1 = 0/8`, `B_ABST = 0/8`, `B2 = 0/8`, **`0/136` legal — `136/136` (`100.0%`) hit `MISSING_THINK_CLOSE_OR_EXCEEDED_128`** (`mean_think_tokens = 129.0`, `1,093.4s`, `8.0s/query`), micro-diagnostics `0/4, 0/4`.
  - Halted `route_a_full` before spending `8.5h / 23.1 CU` on 100% truncated outputs after 512/1536 traces verified that `Qwen/Qwen3.5-4B`'s natural CoT length is `938–1536+` tokens.
- **Route C (`B-Struct + LoRA`)**: Strictly `NOT_RUN` under Stage 18 confirmatory endpoints (`p = 1.0`).
- **Consolidated Closure Summary**: [`results/colab_bf16/stage18_summary.json`](results/colab_bf16/stage18_summary.json).

### 2. Exploratory Post-Hoc Causal Mechanism Probes (Strictly Non-Confirmatory)
Archived separately in [`results/colab_bf16/stage18_posthoc_diag_probes.json`](results/colab_bf16/stage18_posthoc_diag_probes.json) (`exploratory_posthoc_non_confirmatory = true`) to diagnose BOTH failures causally before Stage 19:
- **Unconstrained Thinking (`max_new_tokens = 1536`)**: Frozen `Qwen/Qwen3.5-4B` correctly solved `B1_legend_q1` (`938` think tokens, `57.2s`) and counterfactual flip `B1_legend_flip1_q0` (`1,023` think tokens, `62.4s`) once allowed to close `</think>`, confirming reasoning competence while proving `<= 128` tokens is incompatible with its native CoT verbosity (`4/6` queries still exceeded `1,536` tokens).
- **Route B `B-Diag-1` Causal Ablations (`16` `B1` fit roots, `128` steps)**:
  - Raising LR `5×` (`lr = 1e-3`, fixed `Q_op` + 8L LoRA): still stuck at `fit = 3/16` (`68/96`), `loss = 0.3328`.
  - Unfreezing row-local `W_in: 307 -> 2560` + 8L LoRA: still stuck at `fit = 4/16` (`61/96`), `loss = 0.3625`.
  - Input-norm audit revealed `sig_tok_norm = 0.067` vs `text_tok_norm = 0.705` (`10.5×` mismatch, `grad_sig_norm = 644.2 -> 42.6` once matched).
  - **Test Y (`B-Cont` `10.5×` norm-matched + `30.47M` ALL-32-layer DeltaNet/MLP/Full-Attn LoRA, `10×` more params)**: STILL stuck at `fit = 3/16` (`59/96`), **unseen `dev16 = 0/16` (`41/96`)**, `pow16 = 0/16`, `loss = 0.3380` — ruling out norm mismatch, LR, and DeltaNet depth as the primary cause of the `B-Cont` cold-start cliff.
  - **Test X (`B-Struct` Symbolic `B0` Table + ONLY `3.15M` 8-Layer Full-Attn Prefix-Latched LoRA, no-think, `16` fit roots, `128` steps)**: **`loss = 0.0001`**, **`fit16 = 16/16 (96/96)`**, **completely unseen disjoint-spacing `dev16 = 16/16 (96/96 = 100.0%)`**, **`POWER_68 = 0/16`**, at **`0.15s/query` (`600×` faster than thinking)**!
- **Architectural Mechanism**: `B0` supplies the prompt-blind physical coherence sufficient statistic; expressing `B0` in the host's native symbolic manifold (`B-Struct`) eliminates the alien-subspace grounding cliff that traps `B-Cont` even at `30.47M` params; and 8-layer Full-Attention Prefix-Latched LoRA (`3.15M` params, `0.0` pure-text drift) compiles the 1,000-token verbose CoT table-lookup & conjugate-symmetry rule into single-forward-pass full-attention routing — directly motivating **Stage 19 (Pre-Registered Confirmatory Route C)** across full blind `B1 / B_ABST / B2 / DIR / ENG`.
