# EM-FloatFormer Stage 14A — Open Real-Signal Infrastructure & Verification

Stage 14A implements and verifies the task-agnostic physics-preserving frontend, causal prefix-latched gated LoRA backbone interface, anti-hardwiring analytic verification suite, and strict zero-leak open-access RF/CSI loader for adapting `Qwen/Qwen3.5-4B` to real electromagnetic signals without hardwiring single-task receiver circuits.

## Modules

- `iq_frontend.py`:
  - `ReversibleIQFrontend`: 92-token/page C1+C5 complex I/Q encoder (`8,192` complex samples/page) replacing Layer-0 input embeddings:
    - `64` raw waveform tokens (`128` complex samples/token via invertible phase-preserving `asinh(32 * |x|/a_j) / asinh(32)` companding, singularity-free sphere lift, and independent per-block C1 paired gain `a_j` honoring `dec05-wiar-gain-ceiling`);
    - `24` multi-scale Hann STFT (`64/256/1024`, hop `L/4`, signed two-sided `[-fs/2, +fs/2)`) complex lag-coherence tokens (`8` time regions x `16` frequency bands) implementing C5 neighbor-time and neighbor-frequency complex lag products;
    - `4` acquisition coordinate & calibration metadata tokens (sample rate, split coarse+fine center frequency avoiding GHz BF16 roundoff, ADC/calibration validity masks, page offsets/gaps).
  - `OrthogonalIsometricLinear`: exact FP32 differentiable reduced Householder QR (`Q^T Q = I`, `||Q^T Q - I||_2 < 1e-6` before and after AdamW updates with weight decay).
  - `TypedCSIEncoder`: typed `(time, antenna, subcarrier)` complex CSI encoder keeping per-packet/per-antenna gains and cross-subcarrier coherence independent.
- `gated_lora.py`:
  - `PrefixLatchedLoRALinear` & `build_causal_gate_mask`: supports all 4 Stage 15 arms (`frozen`, `token_only`, `prefix_latched`, `ungated`) with true bit-exact native bypass (`clean_bypass=True`) and per-position `torch.where` isolation.
  - `inject_gated_lora_qwen35`: targets ONLY Qwen3.5 text backbone Full-Attention (`q/k/v/o_proj`), Gated DeltaNet (`in_proj_qkv`, `in_proj_z`, `out_proj`; `in_proj_a`/`in_proj_b` excluded), and SwiGLU MLP (`gate/up/down_proj`), never touching vision tower, `embed_tokens`, or `lm_head`.
  - `CacheIdentityKey` & `ConversationSignalSession`: strict KV + DeltaNet cache invalidation upon attachment replacement or mode change.
  - `TinyHybridQwen35`: stateful hybrid Full-Attention + Gated DeltaNet mock for exhaustive CPU verification.
- `analytic_sim.py`:
  - 1,000-page physical stress suite (`silence`, `hard_clipping`, `signed_freq`, `opposite_phase`, `block_edge_impulse`, `weak_strong_mixture`, `wide_dynamic_bursts`, `non_stationary_mixed`);
  - `-30 dBc` faint component sign/phase recovery benchmark;
  - Exact continuous counterfactual operator `x'[n] = a * x[n - d] * exp(i(2*pi*delta*n/fs + phi))`;
  - C5 exact power-frontend phase-collision generators.
- `public_datasets.py`:
  - Live registry, checksum verifier, external-only cache enforcement, zero-leak allowlist sanitizer (`FORBIDDEN_LEAK_KEYS`), deterministic parent-group splitter (before page slicing), and binary decoders for open-access CC BY 4.0 RF/CSI sources (Intel MultiX CSI, CAMRAS SatNOGS I/Q, Madrid ADS-B SigMF, CTTC Indoor RF, LoRadar).
- `verify_stage14a.py`: Local + live public RF/CSI Go/No-Go gate runner.
- `run_stage14a_qwen_verify.py` & `launch_colab_stage14a.py`: Real pinned `Qwen/Qwen3.5-4B` BF16 GPU verification harness & zero-leak Colab launcher.

## Quick Run

```bash
# Offline unit tests (zero network)
pytest research/stage14_open_signal/tests -v

# Full local + live public RF/CSI Stage 14A verification
python -m research.stage14_open_signal.verify_stage14a

# Real Qwen/Qwen3.5-4B BF16 GPU verification via Colab CLI
python -u -m research.stage14_open_signal.launch_colab_stage14a
```
