# M3B.1d Q7 Kernel Admission & Pre-Training Artifact Summary

Generated UTC: `2026-12-07T04:15:30.077901+00:00`

## 1. Per-GPU Backend Admission Decisions

| GPU Tier | Hardware | Selected Backend | Fast-Stack Status | Step 5 (ref -> fast tok/s) | Arm A Train (ref -> fast tok/s) | Arm B QR Train (ref -> fast tok/s) | E2E Speedup |
|---|---|---|---|---:|---:|---:|---:|
| L4 | NVIDIA L4 | `fast_stack` | `partial_fla_only` | 338.8 -> 634.9 | 151.98 -> 184.34 | 151.41 -> 186.51 | 1.1028 |
| A100 | NVIDIA A100-SXM4-40GB | `fast_stack` | `partial_fla_only` | 614.5 -> 1538.2 | 147.34 -> 184.93 | 152.81 -> 187.39 | 1.1071 |

## 2. Gate & Runtime Dispatch Details

### L4 (`NVIDIA L4`)
- Selected backend: `fast_stack` (admitted fast stack: `True`)
- Reason: Admitted fast_stack (partial_fla_only): all gates passed and e2e_workload_speedup=1.1028x
- `pytorch_ref`: GateC=`528/528` (max_abs=`0.0`), GateD=`True`, Q1=`True` (ptrs=`192`), Dispatch=`True` (`none`), GradDet=`True`, Reload=`True`
- `fast_stack`: GateC=`528/528` (max_abs=`0.0`), GateD=`True`, Q1=`True` (ptrs=`192`), Dispatch=`True` (`partial_fla_only`), GradDet=`True`, Reload=`True`

### A100 (`NVIDIA A100-SXM4-40GB`)
- Selected backend: `fast_stack` (admitted fast stack: `True`)
- Reason: Admitted fast_stack (partial_fla_only): all gates passed and e2e_workload_speedup=1.1071x
- `pytorch_ref`: GateC=`528/528` (max_abs=`0.0`), GateD=`True`, Q1=`True` (ptrs=`192`), Dispatch=`True` (`none`), GradDet=`True`, Reload=`True`
- `fast_stack`: GateC=`528/528` (max_abs=`0.0`), GateD=`True`, Q1=`True` (ptrs=`192`), Dispatch=`True` (`partial_fla_only`), GradDet=`True`, Reload=`True`

## 3. B>1 vs B=1 Engineering-Panel Parity

- Authoritative EBQ batch size: `1`
- Authoritative qualification batch size: `1`
- `intact`: selected_batch_size=`8`, strategy=`equal_len_scored_exact`
- `swap`: selected_batch_size=`8`, strategy=`equal_len_scored_exact`
- `retention_clean`: selected_batch_size=`8`, strategy=`equal_len_scored_exact`
- `retention_attached`: selected_batch_size=`8`, strategy=`equal_len_scored_exact`

## 4. Shared LoRA Init & 1.5M Pretokenized Stream Manifests

- Shared LoRA init (`stage15_pilot_v2_shared_init.pt`): `file_sha256=5211be8cae79c4d704274cc1d5df900defcb7a402943542633085067dec3e501`, `lora_state_sha256=73e53c7b3fb9ec973b211044512864861dc7ffa734f600912c0e858fd825f678`, params=`60948480`
- Pilot stream (`m3b_pretokenized_stream_manifest.pt`): `manifest_sha256=03d5bd39fb8e36017277d6e7405798cf6de918dd2c69e7e472938a7ce66144c8`, `file_sha256=3b34fc2bae9e523106fc890eb6be031aebf6e548a181ccdec7be62597bbaeb89`
- Bridge stream (`m3b_bridge_pretokenized_stream.pt`): `manifest_sha256=4b3d27ef279915b7934394edf2c3d48caa55b49eba81d148426567f88ae85b0a`, `file_sha256=cae01626a9130ce7035ae91e15e0370fbd33b487171f36c0e6c52792833d2130`

