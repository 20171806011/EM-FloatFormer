# Stage 14B — Frozen-Base Frontend Alignment Report

- **Generated UTC**: `2026-12-06T07:36:07.929050+00:00`
- **Base Model**: `Qwen/Qwen3.5-4B` @ `851bf6e806` (100% frozen, zero LoRA)
- **GPU**: `NVIDIA L4` (`22.03` GB)
- **Stage 14B Status**: **`FAILED_FALLBACK_ELIGIBLE`** (fallback_allowed=`True`)

## 1. Stage 14A Step-5 Telemetry
- Saved: `True`, Steps: `30`, Peak VRAM: `10.08 GB`, Throughput: `341.5 tok/s`

## 2. Primary 500-Pair Balanced Dev Results (`full` vs `raw_only`)
| Family | `full` Both-Correct | `full` Swap | `full` Lead | `raw_only` Both-Correct | `raw_only` Lead |
|---|---:|---:|---:|---:|---:|
| `amplitude_ordering` | 1.60% | 0.40% | +1.20 pp | 0.00% | +0.00 pp |
| `signed_frequency_offset` | 0.00% | 0.00% | +0.00 pp | 0.00% | +0.00 pp |
| `c5_relative_phase` | 0.00% | 0.00% | +0.00 pp | 0.00% | +0.00 pp |

## 3. Post-Training BF16 Reversibility Audit
- QR Isometry Max Error: `6.683e-07` (gate `< 1e-4`)
- 1,000-Page Stress NRMSE < 2%: `100.00%` (median `0.233%`, p99 `0.272%`)
- Silence Max Abs: `0.0e+00` (gate `== 0.0`)
- -30 dBc Joint Recovery: `100.00%` (gate `>= 95.0%`)

## 4. Checkpoints & Leakage Audit
- Train/Dev Zero Leakage Passed: `True`
- `full` checkpoint: `/content/checkpoints/stage14b/stage14b_full_final.pt` (SHA-256: `ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698`)
- `raw_only` checkpoint: `/content/checkpoints/stage14b/stage14b_raw_only_final.pt` (SHA-256: `cc153d6366a897803c77f47612e5b9ef5f418df04496c92630b8a8124623a9d0`)

- Failed gates: `['family_amplitude_ordering', 'family_signed_frequency_offset', 'family_c5_relative_phase']`
