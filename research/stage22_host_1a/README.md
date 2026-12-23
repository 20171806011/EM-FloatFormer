# Stage 22A (`research/stage22_host_1a`): `B-Struct` 100% Teacher-Forcing Curriculum, Field Diagnostics, `B2_NONDEG64` & Compact BPE Audit

Self-contained, L4-BF16-ready package implementing Astra 6.3 Max Audit Sections 2–5 on top of the frozen `Qwen/Qwen3.5-4B @ 851bf6e8` host contract (reusing Stage 20's verified `int16/2048` ADC, exact C4 `rot_q4`, prompt-blind `B0_phys`, canonical ascending-start relabeling, constant `352`-token Round-1 signal table, and dual oracles `O1 + O2` read-only).

## Key Components

| File | Purpose |
|---|---|
| `P0_ROLLIN_GRAPH_AUDIT.md` | Forensic code & empirical autograd audit of Stage 20 `losses_rollin_s20.py` / `lora_cache_s20.py` / `cmd_run_arm_d0`: verifies signal-prefix gradient flow is intact (`token_only` norm `> 0`), quantifies wrong `(r_0, r_2)` poisoned downstream `(s, r, L)` supervision (`93.75%` wrong `a,b` -> `~60x` anti-arithmetic CE amplification on pretrained host), and documents exact 6-pool `D0` composition (`AT, B1, AB, B2-jump, B2-comp, SEL`). |
| `data_s22a.py` | New disjoint public prefix `EMFF_STAGE22_HOST_1A_V1`. Implements `A-S1` (`5 x 128 = 640` pairs x 2 epochs / 8 = `160` steps, full 4-slot `S0..S3` support across all 5 tasks, `24/24` `S_4` alias perms), `A-D0R` (`16`-root recovery manifest, `256` steps), `A-S2` (`4 x 256` independent roots x 2 epochs / 8 = `256` steps, exact `32`-combo `(k1, k2, d)` = `8` roots/combo, `structural_class` tagging), `B2_NONDEG64` (`64/64` canonical `Z4^4/Z4` states with `p_0 = 0`, 4 distinct slots, 100% `four_distinct` Case D, exact `(k1, k2, d)` balance), matched `dev_gate64` (`+ CF64 + joint_root64`), and `ENG-8` (explicitly labeled as regression stress set, NOT unseen blind). |
| `train_eval_s22a.py` | Strictly locked 100% Teacher-Forcing engine (`teacher_forcing=True`, `self_roll_in=False`, `scheduled_sampling=False`, `margin_loss=False`, `enable_thinking=False`, pure unmasked full-vocab FP32 weighted CE, clip `1.0`, warmup `16` + cosine `2e-4 -> 2e-5`), rich per-step telemetry (`grad_norm_preclip`, `grad_norm_postclip`, `grad_norm_by_layer`, `grad_norm_by_task`, `optimizer_update_norm`, `lr`, `loss_by_output_field`, `nonfinite_grad_count`), strictly separated field-level `B2-comp` diagnostics (`A_exact..L_exact`, `FORMAT_exact`, `FREE_10ID_exact` only for gates), structured `A-D0R` stop classifier (`STOP_ADDRESS \| STOP_ARITHMETIC \| STOP_OPTION_MAP \| STOP_FORMAT \| STOP_IMPLEMENTATION`), and enhanced anti-shortcut & equivariance audit (`matched_signal_shuffle`, `alias_equivariance`, `option_remap_equivariance`, `prefix_hash_invariance`, `POWER_68`, `NULL_68`, deceptive pure-text `bypass == 0.0`). |
| `compact_bpe_audit.py` | Searches and exhaustively verifies lossless, bijective, zero-merge, constant-width compact serializations on the real locally cached `Qwen/Qwen3.5-4B @ 851bf6e8` tokenizer -> `results/compact_bpe_certificate.json` (certified future ablation; Round 1 GPU retains `352`-token table). |
| `stage22a_runner.py` | CLI driver with `preflight`, `smoke`, `run_a_s1`, `run_a_d0r`, `run_a_s2`, `eval_public` supporting `--mock` (fast CPU E2E) and real CUDA BF16 (`TF32=False`, explicit SDPA, atomic checkpoints, `A-S2` strictly resumes from `A-S1` checkpoint and NEVER from `A-D0R`). |
| `tests/test_stage22_host_1a.py` | 10-part CPU unit & full `--mock` E2E test suite + repo hygiene audit. |

## CLI Usage

```bash
# 1. CPU preflight & Compact BPE certificate (0 GPU required)
python -B -m research.stage22_host_1a.compact_bpe_audit
python -B -m research.stage22_host_1a.stage22a_runner preflight

# 2. Full CPU unit & --mock E2E test suite
python -B -m unittest -v research.stage22_host_1a.tests.test_stage22_host_1a

# 3. L4 BF16 execution sequence (Colab / CUDA GPU)
python -B -m research.stage22_host_1a.stage22a_runner smoke --device cuda --dtype bfloat16
python -B -m research.stage22_host_1a.stage22a_runner run_a_s1 --device cuda --dtype bfloat16
python -B -m research.stage22_host_1a.stage22a_runner run_a_d0r --device cuda --dtype bfloat16
python -B -m research.stage22_host_1a.stage22a_runner run_a_s2 --device cuda --dtype bfloat16
python -B -m research.stage22_host_1a.stage22a_runner eval_public --device cuda --dtype bfloat16
```

## Certified CPU Receipts (`results/`)
- `results/compact_bpe_certificate.json`: Certified lossless zero-merge `space_alpha_bijective_63` (`63` tokens vs `352`, `5.587x` compression, `0` merges, `0` counterfactual/question boundary mismatches), plus certified numeric alternatives `dense_offset_digit_131` (`131` tokens, `2.687x`) and `piped_offset_digit_167` (`167` tokens, `2.108x`), and caught-and-rejected `|-` contrast `piped_signed_decimal_186`.
- `results/stage22a_cpu_preflight.json`: Full CPU preflight receipt verifying `A-S1` (`160` steps, full `S0..S3` & `24/24` `S_4` coverage), `A-D0R` (`256` steps), `A-S2` (`256` steps, exact `32`-combo `8/combo` balance), `B2_NONDEG64` (`64/64` canonical states, `24/24` perms, exact `2x` `(k1,k2,d)` balance), cross-split isolation, and real `Qwen/Qwen3.5-4B` `352`-token Round-1 contract.
