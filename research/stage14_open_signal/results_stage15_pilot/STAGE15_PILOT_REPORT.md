# Stage 15 — Preregistered Adapter Pilot Report

- **Generated UTC**: `2026-12-06T13:33:31.492359+00:00`
- **Base Model**: `Qwen/Qwen3.5-4B` @ `851bf6e806`
- **GPU**: `NVIDIA L4` (`22.03` GB)
- **Pilot Verdict**: **`PILOT_FAILED`**

## 1. Training & Release Gates
- Arm: `prefix_latched`, Seed: `15001`, Student Tokens: `250409` (grounded=`187811`, anchor=`62598`)
- Train Speed: `157.1 tok/s` (`1594.09 s`, peak VRAM `9.21 GB`)
- Q1 EBQ Fork Gate Passed: `True` (distinct pointers=`192`)
- 2560-D C5 Collision Admission Passed: `True`

## 2. Primary 500-Pair Diagnostic Evaluation
| Family | `prefix_latched` | Swap | Swap Lead | `frozen` Control | Frozen Lead | Gate |
|---|---:|---:|---:|---:|---:|---|
| `amplitude_ordering` | 12.00% | 13.40% | -1.40 pp | 1.80% | +10.20 pp | FAIL |
| `signed_frequency_offset` | 0.00% | 0.00% | +0.00 pp | 0.00% | +0.00 pp | FAIL |
| `c5_relative_phase` | 0.00% | 0.00% | +0.00 pp | 0.00% | +0.00 pp | FAIL |

## 3. 50-Pair EBQ Cache-Clone Readout vs Write Decomposition
- NativeWrite + NativeRead: `0.00%`
- AdaptedWrite + NativeRead: `0.00%` (write gain `+0.00 pp`)
- AdaptedWrite + AdaptedRead: `6.00%` (readout gain `+6.00 pp`)

## 4. Throughput & Phase B Projection (2.25M Student Tokens)
- Pilot Total Wall Time: `7284.59 s` (`2.023 GPU-hr`)
- Projected Phase B Train (9x250k): `3.98 GPU-hr`
- Projected Phase B Eval + 5k Retention: `21.93 GPU-hr`
- Projected Phase B Total: **`25.91 GPU-hr`** (fits 15h cap on this GPU: `False`)

- Failed Gates: `['family_amplitude_ordering', 'family_signed_frequency_offset', 'family_c5_relative_phase']`