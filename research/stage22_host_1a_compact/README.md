# Stage 22A Wave-2 (`research/stage22_host_1a_compact`): Drop-In Certified `63`-Token / `131`-Token Compact BPE Ablation Harness

Strictly matched Round-2 GPU ablation package implementing Astra 6.3 §4.2 on top of locked Round-1 [`research/stage22_host_1a/`](../stage22_host_1a/README.md) (`Qwen/Qwen3.5-4B @ 851bf6e8`, `enable_thinking=False`).

Reuses **100% identically** (imported read-only from `research.stage22_host_1a` and `research.stage20_rcg_rnd` with zero mutations to either directory):
- Exact `EMFF_STAGE22_HOST_1A_V1` roots, step orders, and cross-split isolation (`A-S1` `160` steps, `A-D0R` `256` steps, `A-S2` `256` steps, `dev_gate64`, `CF64`, `B2_NONDEG64`, `ENG-8` regression stress set).
- Exact LoRA architecture, seeds (`22000`, `smoke=22100`, `a_s1=a_d0r=a_s2=22200`), and locked `100% Teacher-Forcing` optimizer (`lr 2e-4 -> 2e-5`, warmup `16`, `max_grad_norm=1.0`, `weight_decay=0.01`, `self_roll_in=False`, `scheduled_sampling=False`, `margin_loss=False`, `enable_thinking=False`).
- Exact field diagnostics, structured `A-D0R` stop taxonomy, `A-S2` resume-from-`A-S1` (never `A-D0R`) guard, `matched_signal_shuffle`, `POWER_68`/`NULL_68` hard controls, and deceptive pure-text `bypass == 0.0`.

Swaps **ONLY** the signal-table serializer (`train_eval_s22a.render_s20_struct_table`) inside a thread-safe, fail-closed `try/finally` context manager:
- **`space_alpha_bijective_63`** (default): `63` constant signal tokens on `Qwen/Qwen3.5-4B @ 851bf6e8` (`5.587302x` vs `352`, `-289` tokens/view, certified alphabet SHA-256 `e41f50c3b3c4cd9a56fbd76c418b1806c8cc0484b62e496b79e6699b6a809fcd`).
- **`dense_offset_digit_131`** (pure-numeric alternative): `131` constant signal tokens (`2.687023x` vs `352`, `-221` tokens/view).

## Package Layout

| File | Purpose |
|---|---|
| [`__init__.py`](__init__.py) | Locked spec ID (`EMFF-S22A-COMPACT-ABLATION-v1`), supported codecs (`space_alpha_bijective_63`, `dense_offset_digit_131`), certified SHA-256 locks, and re-exported Stage 22A matched constants. |
| [`compact_codec_s22c.py`](compact_codec_s22c.py) | Certified codec loader, fail-closed bijective roundtrip (`decode(encode(st)) == st`) & constant-width serializer wrapper, thread-safe `compact_signal_serializer_context`, tokenizer contract verifier, and exhaustive all-pages dataset + 5-task speedup auditor. |
| [`compact_ablation_runner.py`](compact_ablation_runner.py) | Drop-in CLI driver (`preflight`, `smoke`, `run_a_s1`, `run_a_d0r`, `run_a_s2`, `eval_public`) with `--codec {space_alpha_bijective_63, dense_offset_digit_131}`, codec-isolated checkpoints/receipts, `--mock` CPU E2E, and real CUDA BF16 execution. |
| [`results/compact63_cpu_preflight.json`](results/compact63_cpu_preflight.json) | Real CPU preflight receipt auditing `4,997` unique physical pages (`15,312` `(page, mode)` instances across `FULL`/`POWER_68`/`NULL_68`, `5,994` 3-segment splices, `2,488` `POWER_68` & `2,488` `NULL_68` twin pairs), exact 5-task speedup benchmark, and embedded `--mock` E2E verification (`PASS`). |
| [`tests/test_stage22_compact_ablation.py`](tests/test_stage22_compact_ablation.py) | 8-part CPU unit & `--mock` E2E verification suite + hygiene & `SHA256SUMS` audit. |

## Certified CPU Token-Speedup Benchmark (`Qwen/Qwen3.5-4B @ 851bf6e8`)

Verified on `100%` of `A-S1`, `A-D0R`, `A-S2`, `dev_gate64` (`+ CF64`), `B2_NONDEG64`, and `ENG-8` (`5,984` queries; prefix = `187` tokens; `0` roundtrip failures, `0` length mismatches, `0` BPE boundary merges, `0` `POWER_68`/`NULL_68` twin mismatches, `bypass == 0.0`):

| Task (`n`) | Baseline `352` Prompt Mean | `space_alpha_bijective_63` Mean | `63` Prompt Reduction | `63` Attn^2 Proxy | `dense_offset_digit_131` Mean | `131` Prompt Reduction |
|---|---:|---:|---:|---:|---:|---:|
| `SIGN` (`1,584`) | `587.64` | `298.64` | `1.968x` (`-49.18%`) | `3.859x` | `366.64` | `1.603x` (`-37.61%`) |
| `PHASE` (`256`) | `589.95` | `300.95` | `1.960x` (`-48.99%`) | `3.830x` | `368.95` | `1.599x` (`-37.46%`) |
| `AXIS` (`1,168`) | `594.09` | `305.09` | `1.947x` (`-48.65%`) | `3.780x` | `373.09` | `1.592x` (`-37.20%`) |
| `JUMP` (`1,168`) | `603.32` | `314.32` | `1.919x` (`-47.90%`) | `3.673x` | `382.32` | `1.578x` (`-36.63%`) |
| `SUM` (`1,808`) | `605.62` | `316.62` | `1.913x` (`-47.72%`) | `3.563x` | `384.62` | `1.575x` (`-36.49%`) |
| **All (`5,984`)** | **`597.49`** | **`308.49`** | **`1.937x` (`-48.37%`)** | **`3.712x`** | **`376.49`** | **`1.587x` (`-36.99%`)** |

Parent KV-cache prefix (`prefix + signal`) shrinks from `539` tokens to `250` tokens (`2.156x` smaller for `space_alpha_bijective_63`) or `318` tokens (`1.695x` smaller for `dense_offset_digit_131`).

## CLI Usage

```bash
# 1. Real CPU preflight, all-pages Qwen3.5-4B BPE audit, 5-task speedup benchmark & --mock E2E
python -B -m research.stage22_host_1a_compact.compact_ablation_runner preflight

# 2. Full CPU unit & --mock E2E verification suite
python -B -m unittest -v research.stage22_host_1a_compact.tests.test_stage22_compact_ablation

# 3. Round-2 L4 BF16 execution (default: space_alpha_bijective_63; swap --codec dense_offset_digit_131 for numeric ablation)
python -B -m research.stage22_host_1a_compact.compact_ablation_runner smoke --codec space_alpha_bijective_63 --device cuda --dtype bfloat16
python -B -m research.stage22_host_1a_compact.compact_ablation_runner run_a_s1 --codec space_alpha_bijective_63 --device cuda --dtype bfloat16
python -B -m research.stage22_host_1a_compact.compact_ablation_runner run_a_d0r --codec space_alpha_bijective_63 --device cuda --dtype bfloat16
python -B -m research.stage22_host_1a_compact.compact_ablation_runner run_a_s2 --codec space_alpha_bijective_63 --device cuda --dtype bfloat16
python -B -m research.stage22_host_1a_compact.compact_ablation_runner eval_public --codec space_alpha_bijective_63 --device cuda --dtype bfloat16
```
