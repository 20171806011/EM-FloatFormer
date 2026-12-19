# Stage 22 Dot2API #58 Strict Parity Suite (`research/stage22_parity_strict`)

Implements Dot2API #58 Amendments #2 and #5 strictly inside this directory
with zero modifications to frozen historical directories, GPU/network APIs, or
local Lean tooling.

## Modules

- [`__init__.py`](__init__.py): Shared spec identifier (`EMFF-S22-PARITY-STRICT-v1`), locked Dot #58 constants, canonical `W_10` definitions, SHA-256 helpers, and fail-closed pure-LF finite JSON writer.
- [`batch_gradient_cert.py`](batch_gradient_cert.py): Six-criterion batch-vs-serial gradient and optimizer parity certifier between serial `B=1` (uncached reference) and right-padded `B=4/8` with optional immutable `S_sys` prefix cache:
  1. Global FP64 cosine similarity (`cos_sim >= cos_min`).
  2. Global L2 norm ratio (`1 +- norm_ratio_eps`) and relative L2 error (`<= rel_l2_max`).
  3. Per-layer discrepancy table enforcing per-layer cosine, norm ratio, relative L2 error, and tiny-layer bounds.
  4. Exact zero-gradient rule for whole zero tensors, designated `must_be_zero_params`, static elementwise `zero_masks`, and `S_sys` cache immutability/zero-grad.
  5. Exact raw-byte identity (`dtype`, `shape`, SHA-256) of unpadded `input_ids`, `target_ids`, `loss_mask`, `attention_mask` (strictly right-padded — left-padding fails closed), and `signal_mask` (strictly `False` on `S_sys` prefix and padding).
  6. Single-step FP32 AdamW parameter delta tolerance (cosine, norm ratio, relative L2, and max abs elementwise delta).
  Includes factor-by-factor isolation (`certify_factor_ladder_with_fallback`) and automatic fail-closed fallback to `SERIAL_B1_UNCACHED` (`certify_or_fallback`).
- [`per_flow_clip_order.py`](per_flow_clip_order.py):
  - Exact `per-task mean -> per-task L2 clip (0.50, downward-only) -> pre-registered weighted sum -> optional logged second global clip (1.00)` implementation with explicit denominator modes and anti-smuggling audit proving `B2-jump` weight amplification cannot silently crush `B2-comp` outside the clip stage.
  - Lagged, training-only EMA `W_10^addr` scheduler (`LaggedTrainingOnlyW10EMA`) locking all 7 Dot #58 fields: initial value, half-life, min/max clamp bounds (loss and weight), box-simplex normalization (`sum == 1.0`), restart policy (`resume_exact` with config SHA-256 lock vs explicit `reset_to_init`), and zero-target handling (`skip_freeze`).
  - Supporting diagnostic calculators: `adamw_beta2_half_life` (tagged diagnostic-only), `wsd_lr_segment_integrals`, `rslora_scaling` (`sqrt(16/r) = 4/sqrt(r)`), and `active_lora_q_rows_summary`.
- [`swiglu_dtype_exit_bench.py`](swiglu_dtype_exit_bench.py): Matched-exit-dtype SwiGLU quadratic cross-term benchmark comparing `pure_bf16`, `fp32_fused_bf16_exit`, `fp32_fused_bf16_exit_bf16in`, and `fp32_exit` across 8 realistic `(base_mag, delta_mag)` regimes against both continuous FP64 and matched BF16-exit oracle (`ref_fp64.to(bfloat16)`). Reports both the numerically stable factored term `(SiLU(g0+dg)-SiLU(g0))*du` and naive 4-point mixed difference (exposing FP32 cancellation when `dg*du` drops below FP32 half-ULP at `|g0*u0|`), and contrasts re-centered `down_proj(dy)` BF16 exit against additive large-magnitude residual exit.
- [`tests/test_parity_strict.py`](tests/test_parity_strict.py): Single-threaded (`torch.set_num_threads(1)`) CPU unit test suite covering pass cases, all adversarial failure modes, and fail-closed fallback.
- [`SHA256SUMS`](SHA256SUMS): POSIX-sorted pure-LF integrity manifest covering every file in this package except `SHA256SUMS`.

## Verification Commands

```bash
python -B -m unittest -v research.stage22_parity_strict.tests.test_parity_strict
python -B -m research.stage22_parity_strict.batch_gradient_cert --self-check
python -B -m research.stage22_parity_strict.per_flow_clip_order --self-check
python -B -m research.stage22_parity_strict.swiglu_dtype_exit_bench --run
```
