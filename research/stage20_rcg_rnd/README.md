# Stage 20A/B (`stage20_rcg_rnd`) — Locked Implementation (`EMFF-S20-21-A63-v1`)

> **Status**: `SPEC_LOCKED / CPU_VERIFIED / NOT_EXECUTED_ON_GPU`  
> **Host**: Frozen `Qwen/Qwen3.5-4B` (`851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`, `enable_thinking=False`, BF16, `TF32=False`, explicit SDPA)  
> **Domain Prefix**: `EMFF_STAGE20_RCG_RND_V1`

## Package Overview

- [__init__.py](__init__.py) — Locked contract constants (`S20_SPEC_ID`, `S20_DOMAIN_PREFIX`, `S20_LOCKED_EMBED_C = 0.6592190364684776`, `S20_Q_SEED = 19201`, `S20_LORA_PARAM_COUNT = 3,145,728`, `S20_SIGNAL_TABLE_TOKEN_LEN = 352`, split taxonomy, and exact rational `alpha_slot = 1/600`).
- [data_s20.py](data_s20.py) — Deterministic SHA-256 (public) / HMAC-SHA256 (sealed) 128-bit PCG64 streams, disjoint neighbor-spacing supports (`{14, 18}` vs `{11, 13, 19, 20}`), unified `int16/2048` ADC (`[-32767, 32767]`) and bit-exact integer C4 `rot_q4`, prompt-blind `B0_phys` extraction (`known_slot_starts=None`), independent dual oracles `O1` (raw I/Q FP64) and `O2` (quantized integer state), all panel builders (`B1`, `AB`, `B2` + 11-query bound `CF64`, `DIR`, `SEL`/`ENG`, strictly typed `AT`), canonical ascending-start addressing, constant-token table rendering, and Section 4.1 exhaustive `4^4 * 2^2 * 24` + C4 orbit + fit-only lookup audits.
- [bcont_rnd_s20.py](bcont_rnd_s20.py) — Frozen Stage 20B continuous `RND` orthogonal frontend (`24 -> 64 -> H`, thin QR with non-negative `diag(R)`, `seed=19201`, zero trainable parameters, ZERO SVD/bridge/MLP), lossless `24 -> 307` gate, CPU FP64 `embed_c` verification (`<= 1e-8`), and blind-anchor recovery audit (`w = (float(X)/c) @ Q`, `a = w0 + w1 > 0`, `max_abs_err <= 0.05` in BF16 without borrowing original norm).
- [lora_cache_s20.py](lora_cache_s20.py) — 8-layer full-attention (`{3,7,11,15,19,23,27,31}`) FP32 prefix-latched LoRA (`self_attn.{q,k,v,o}_proj`, `r=alpha=16`, deterministic CPU generator `init+j` in `(layer asc, q,k,v,o)` order, pre-cast `q_proj` gate isolation `[16,2,256]`), bit-exact deceptive pure-text bypass (`max_abs_diff == 0.0`), `transformers 5.27+` hybrid `DynamicCache` deep-cloning preserving `cumulative_length_linear` and all 64 KV + DeltaNet tensors, exhaustive tokenizer verifier, and strict full-vocab native argmax frame decoder (`max_new=2` or `10` for `SUM` `a|b|s|r|L<|im_end|>`) with per-field diagnostic telemetry.
- [losses_rollin_s20.py](losses_rollin_s20.py) — Shared Arm A / Arm B training objective: per-view (`batch=1`, unpadded causal) detached self roll-in within syntactic sets, unmasked full-vocab FP32 weighted CE (`(0.5, 0.5)` for 2-ID frames; `(4,1,4,1,3,1,3,1,4,2)/24` for 10-ID `SUM` frames), first-output-ID counterfactual margin-softplus (`0.25 / |D| * sum softplus(0.5 - Delta)`), L4-memory-safe single-view detached-coefficient backward, exact S1 (`192 x 8`) and S2 (`16` pairs/step, `6/6/4/4/16` pairs/root) deterministic queues, AdamW + warmup/cosine LR schedule, and exact FP64 `CE_cal`.
- [stats_s20.py](stats_s20.py) — Pure integer / `fractions.Fraction` 30-slot Bonferroni statistical engine (`alpha_slot = 1/600`): 12 absolute binomial slots (`n=64, p0=4/5`, `>=61 PASS`, `41..60 INCONCLUSIVE`, `<=40 FAIL`), 9 paired exact two-sided McNemar slots joined strictly by `root_id`, 2 one-sided `DIR-64` slots (`f=48..64` exact table), 7 permanent `RESERVED_1..7` slots, exact power at `p=0.90` & `0.95`, descriptive 95% Clopper-Pearson and simultaneous `1/600` BetaInv bounds, and full-arm PASS veto logic (`CF >= 61/64`, `ENG 8/8`, all hard controls & audits).
- [stage20_runner.py](stage20_runner.py) — Fail-closed state-machine CLI (`preflight_public`, `smoke_l4`, `run_arm_d0`, `run_arm_diag`, `run_arm_prod`, `score_sealed_blind`) with zero `--force`, `--n-blind`, or `--max-steps` bypass flags.
- [tests/test_stage20_rcg_rnd.py](tests/test_stage20_rcg_rnd.py) — Full CPU unit & integration suite covering real `Qwen/Qwen3.5-4B` tokenizer checks, spacing disjointness, HMAC isolation, `int16/2048` C4 power invariants, dual oracles, `CF64`, 24-permutation canonicalization, roll-in gradient equivalence, exact integer 30-slot boundary certificates, negative must-fail guards, and full mock-host E2E execution.

## Real-Tokenizer Constant-Length Serialization Note (`352` Tokens)

On the locked `Qwen/Qwen3.5-4B` (`851bf6e8`) BPE tokenizer:
- All `4^4 * 4 = 1,024` `SUM` target frames `a|b|s|r|L` tokenize to **exact 9 standalone single-token IDs** (`0` failures), plus `<|im_end|>` (`248046`) = **exact 10 token IDs**, with zero BPE merge across the `</think>\n\n` boundary.
- In `render_s20_struct_table`, formatting invalid `start_blk` (`sb < 0`) as `"-01"` (instead of literal `"-1"`, which triggers a BPE `" -"` merge producing 21 tokens vs 22) alongside `v:1d`, `sb:02d` (`0..63`), `p0/p1:04d` (`0..9999`), and `re/im: "+000"` if `0` else `f"{x:+04d}"` (`-127..+127`) guarantees **exact 22 tokens per slot row** and **exact 30 tokens per pair row** (23 / 31 with LF), yielding a **strictly constant `352`-token signal segment** across all 3-slot, 4-slot, `FULL`, `POWER_68`, `NULL_68`, and `TEXT_STRUCT` pages, with exact 3-segment splice equality `p_ids + sig_ids + s_ids == full_ids`.

## Verification Commands

```bash
# Inside EM-FloatFormer repo root:
python -B -m unittest -v research.stage20_rcg_rnd.tests.test_stage20_rcg_rnd

# Standalone package workspace:
python -B -m unittest -v stage20_rcg_rnd.tests.test_stage20_rcg_rnd
```
## Live Colab NVIDIA L4 BF16 Outcomes (`EMFF-S20-21-A63-v1`, Net `5.68 CU`, Zero Blind Leakage)

Executed cleanly on real `NVIDIA L4` (`22.034 GiB`, `torch 2.14.1+cu130`, `transformers 5.24.1`, `flash-linear-attention 0.6.1`, `Qwen/Qwen3.5-4B @ 851bf6e8`, `TF32=False`), followed by verified GPU release (`Active assignments: 0`, `Usage rate: 0.00/hr`, balance `2,458.79 -> 2,453.11 CU`; `+0.04 CU` prior bootstrap retry = `5.72 CU` total):

1. **Formal Cloud Lean 4.36.0 Verification (`FORMAL_OK`)**: GitHub Actions Run `50237236911` (`109ed661`) passed both `Stage20_Locked.lean` (`20-E..20-K`, 7 theorems) and `Stage21_LV5.lean` (`21-A..21-E`, 5 theorems) under `-DwarningAsError=true` and strict `{propext, Classical.choice, Quot.sound}` whitelist (zero local Lean execution).
2. **Public Preflight & Live L4 BF16 Smoke (`PASS`)**:
   - [`results/colab_bf16/cpu_receipt.json`](results/colab_bf16/cpu_receipt.json) (`8.2s`): PASS (`0` cross-domain overlaps, lossless `24->307`, dual-oracle `100%`, exact `352`-token signal table, `1,024/1,024` `a|b|s|r|L` = exact `10` IDs).
   - [`results/colab_bf16/smoke_l4_receipt.json`](results/colab_bf16/smoke_l4_receipt.json) (`405.3s`): PASS (`RND` blind-anchor BF16 recovery max error `0.000374 <= 0.05`, `min_counterfactual_max_abs_diff = 0.0346`, frozen & post-2-step fork parity PASS across all 5 frames on both interfaces, deceptive pure-text bypass `max_abs_diff = 0.0` with `prefix_latched_empty_mask_passed = true`).
3. **Arm 20A (`B-Struct` + 10-ID `a|b|s|r|L` Detached Self Roll-In — `D0` Capacity Gate)**: [`results/colab_bf16/arm_A/d0_receipt.json`](results/colab_bf16/arm_A/d0_receipt.json) (`5,736.5s`) -> **`STOP_D0`** (`blind` untouched):
   - `step=128`: `AB = 2/16`, `B1 = 0/16`, `B2 = 0/16` (`loss = 0.6146`);
   - `step=256`: **`AB = 16/16`**, **`B1 = 7/16`**, **`B2 = 0/16`** (`loss = 0.2807`, `ce = 0.2116`, `grad_norm = 7.40`, threshold `>= 15/16` per panel).
   - Diagnostic takeaway: Unlike Stage 19 `Diag1` (`16/16 x3` in 256 steps), Stage 20 `D0` skipped `S1` atomic warmup, mixed 6 pools simultaneously (`8` epochs vs `16`), used 352-token zero-padded tables, and applied detached self roll-in on `10`-ID `SUM` where early inconsistent prefixes (`a_hat, b_hat`) caused strong gradient oscillation (`grad 5.0–9.2`) before cosine LR decayed to `2e-5`.
4. **Arm 20B (Zero-Teacher Pure Continuous `RND` — `diag S1` Held-Out `atomic_val n=32`)**: [`results/colab_bf16/arm_B/diag_receipt.json`](results/colab_bf16/arm_B/diag_receipt.json) (`1,369.3s`) -> **`STOP_ATOMIC_ID`** (`blind` untouched):
   - After `192` steps (`8` exact epochs on balanced 4-class `AT`), training converged to `mean_last_16_total_loss = 0.3339` (`ce = 0.2679`, `step=184 loss = 0.2634`, `first_id_flip_rate = 0.75`).
   - On strictly held-out, in-distribution `atomic_val (n=32)` (same renderer & templates, zero cross-template mismatch): **`9 / 32` (`28.1%`)** strict paired passes (`SIGN = 3/8`, **`PHASE = 3/8` [`6x` paired 4-way chance `6.25%`]**, **`JUMP = 2/8` [`6.25x` paired 5-way chance `4.0%`]**, `AXIS = 1/8`; required `>= 29/32`), while hard negative controls held strictly at **`POWER_68 = 0/32`**, **`NULL_68 = 0/32`**, `cache_intact_all = true`, and **`bypass_s1 = 0.0`**.
   - Diagnostic takeaway: Proves for the first time on real `Qwen3.5-4B` BF16 that frozen-projection `RND` continuous vectors do carry genuine above-chance phase/jump signal (`6x` chance on `PHASE`/`JUMP`, zero power shortcut), yet without an adapter before frozen Layers `0–2` (and with `83.4%` unscaled structural norm), frozen 10-vector continuous injection does not cross atomic generalization (`9/32 < 29/32`).
5. **30-Slot Exact Integer Bonferroni Closure**: [`results/colab_bf16/slot_table.json`](results/colab_bf16/slot_table.json) & [`results/colab_bf16/stage20_summary.json`](results/colab_bf16/stage20_summary.json) — `blind_instantiated = false`, `sealed_keys_released = false`, all 30 slots `NOT_RUN (p = 1.0)`, zero post-hoc rescue.
