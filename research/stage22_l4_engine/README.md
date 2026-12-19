# Stage 22 M14 Parity-Gated L4 Acceleration Engine (`research/stage22_l4_engine`)

Additive, fail-closed L4 acceleration wrappers, parity verification suite, and Wave-B Q0-Q7 execution planner engineered beside frozen `research/stage20_rcg_rnd/lora_cache_s20.py` (zero modifications to frozen historical files).

## Contents

- `l4_accel_primitives.py`
  - `lock_backend_tuple(device)`: locks `TF32=False` and captures exact `(torch, cuda, triton, fla, causal_conv1d, gpu_name, sm_arch)` provenance tuple (`assert_backend_tuple_match` forbids cross-backend paired McNemar/DiD).
  - `ActiveOnlyQProjLoRA` (`P0_act`): subclass of `S20PrefixLatchedLoRALinear` allocating active-only `lora_B_q[4096, r]` on Qwen3.5-4B (saving `524,288` dead params / `2.00 MiB` FP32 weights + `4.00 MiB` AdamW `m/v` = **`6.00 MiB`**, `8.00 MiB` incl. grads, halving `q_proj` B-GEMM), mutually exclusive `compact_q_only` vs `isolate_q_gate` flags (Ruling H6), and locked `rsLoRA scaling = 4.0 / sqrt(r)` (rejecting silent `16.0 / sqrt(r)` jumps).
  - `FP32FusedSwiGLULoRA` / `fp32_fused_swiglu_delta`: computes `F.silu(g0.float()+dg)*(u0.float()+du) - F.silu(g0.float())*u0.float()` in FP32 before clean cast back, preventing BF16 `+-3.91e-3` half-ULP annihilation of quadratic cross-terms.
  - `keyed_splitmix_digest_128(...)`: keyed nonlinear 128-bit SplitMix/AR-mul digest (zero plain XOR operators anywhere in the hash!) covering shape, dtype, order, duplicate changes, and raw IEEE-754 bytes; plus `frozen_weights_sha256(model)` for full CPU SHA-256 start+end audits.
  - `ImmutablePrefixKVCache`: isolated `S_sys` prefix KV cache wrapper using strict `repeat_interleave(Q, dim=0).contiguous()` fork decode (forbidding `.expand()` zero-stride views), GDN `DynamicCache` metadata/byte mutation guards, and explicit `49.50 MiB/page` FP32 `mamba_ssm_dtype` memory accounting (`48.00 MiB` recurrent + `1.50 MiB` conv).
  - `build_right_padded_batch(...)`: right-padded micro-batcher (`B=4` `1A` / `B=8..16` `1C`) with pre-`lm_head` hidden gather; explicitly raises `ValueError` if left-padding is requested on a hybrid GDN model.
  - `create_fused_adamw(...)` & `fast_grad_norm_and_fused_adamw(...)`: `torch._foreach_norm` + `AdamW(fused=True)` reducing host/device syncs from `>500` to `~2-5`/step with fail-closed finite-norm gating and optional per-task L2 caps.
- `parity_microbench.py`: Phase-0 verification suite (`--mock` CPU and real CUDA L4), optional 5-minute time-boxed SM `8.9` `causal-conv1d` wheel check/build with automatic fallback to `fla 0.6.2` + PyTorch conv, `bypass == 0.0` byte-exact, FP32 `<= 1e-4 / cos >= 0.99999`, BF16 `<= 0.125` (`<= 0.25` if `|z| > 24`, `0/32` flips), train `cos_sim >= 0.9999`, `verify_parent_intact == True`, VRAM `< 19.5 GiB`, and checksum benchmark auto-selecting full CPU SHA-256 everywhere if projected `1B-T` total `<= 45.0s`.
- `wave_b_l4_plan.py`: Resumable, fail-closed Q0-Q7 Wave-B manifest builder, preflight validator, `HOLD_BLIND` seal guard, and local `GpuStopSafetyGuard` hooks (zero Colab/network API imports).
- `tests/test_l4_engine.py`: Fast single-thread CPU unit tests (`torch.set_num_threads(1)`).

## Quick Verification

```bash
python -B -m unittest -v research.stage22_l4_engine.tests.test_l4_engine
python -B -m research.stage22_l4_engine.parity_microbench --mock
python -B -m research.stage22_l4_engine.wave_b_l4_plan init --output /tmp/wave_b_manifest.json
python -B -m research.stage22_l4_engine.wave_b_l4_plan validate --manifest /tmp/wave_b_manifest.json
```
