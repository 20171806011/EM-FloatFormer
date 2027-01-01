# Empirical Validation Pillar: `Qwen3.5-4B-EM` (`v4.0 GA` & `v5.0 GA`)

> **Primary Verification Tier:** `EMPIRICAL_OFFLINE` (strictly capture-disjoint real SDR windows; prospective hardware capture remains explicitly separated as `EMPIRICAL_PROSPECTIVE`).
> **Model Repository:** [20171806011/Qwen3.5-4B-EM](https://github.com/20171806011/Qwen3.5-4B-EM) · **GitHub Latest Release:** [`v5.0`](https://github.com/20171806011/Qwen3.5-4B-EM/releases/tag/v5.0) · **ModelScope Mirror:** [`Z20171806011/Qwen3.5-4B-EM-v5.0`](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v5.0)

## Epistemic Positioning (Zero Overclaiming)
- **Real Base Weights:** All training and evaluation runs load full 4B `Qwen/Qwen3.5-4B` BF16 weights (`revision: 851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`) on real NVIDIA GPUs (`A100` for `v4.0 GA`, `L4` for `v5.0 GA`).
- **Strict Capture-Disjoint Split:** Real-world SigMF / IQEngine / SatNOGS / wild RF captures are split strictly by independent capture session (zero window leakage across train/test).
- **Runtime Hard-Gate Check:** Because symbolic zero-gate identity does not by itself prove runtime equivalence ([Museum M-014](../../museum/INDEX.md#m-014)), pure-text non-regression (`Gate E: byte_equal = True, max_abs_diff = 0.0`) is empirically verified both before and after disk reload.
- **Cryptographic Release Provenance (`v5.0 GA`):** `em_native_v50.safetensors` (`47,190,632` bytes / `45.00 MiB`, `11,782,760` params, `518` tensors; file SHA-256 `ef54aa555cf961e151a2a2749fe9df29cae9a89db16c2029df251b78e56df867`, tensor SHA-256 `2fa007b2447da41851ddd22fee5e02d28d88de21a1eb6a294e44d1fe702595b7`, calibrator SHA-256 `cfe9fe81bd7b3cc96bc7034f50bec29003d866e54e7eb4be12ea6d564ec480d5`).

## Release Gate Summary (`all_gates_passed = True`, 5/5 PASS)
| Gate | Theoretical Pillar Tested | Target Threshold | `v4.0 GA` (A100) | **`v5.0 GA` (`seed=50005`, L4 BF16)** |
| :---: | :--- | :---: | :---: | :---: |
| **Gate A** | Wild 7-superfamily RF (262 capture-disjoint windows) + UMT-1 `power68`/`null68` abstention | `>= 0.80` (all 262) & `power68=null68=1.0` | `79.39%` all-262 (`80.93%` INFO_OK) | **`80.53% (211/262)`** bare neural (`conformal_cov=93.89%`, `power68=null68=1.0`) — **PASS** |
| **Gate B** | Law I Hardware Deconfounding (cross-device I/Q + tilt + AR(1) noise) | `>= 0.85` & `drift_red >= 0.50` | N/A | **`98.75%`** (vs `25.0%` FFT / `12.5%` cumulants, `99.03%` drift red.) — **PASS** |
| **Gate C** | Law I/UMT-3 Co-Channel Overlap Separation + Unidentifiable Honest Abstention | `SIR gain >= +6 dB`, abstain `1.0` | N/A | **`+9.33 dB`** mean SIR (`+14.60/+8.40/+8.32/+6.01 dB`), **`1.0` (`4/4`)** abstain — **PASS** |
| **Gate D** | AGY-1 Hierarchical Mondrian Conformal Open-Set Discovery & 6-D Physical Intervals | `FPR <= 0.10`, `0` unseen leaks | N/A | **`FPR=0.06`**, **`0`** unseen-leaf leaks (`19` OOD), **`92.86%`** phys cov. — **PASS** |
| **Gate E** | Law V / M01 Zero-Leakage Pure-Text Byte Equality (pre & post reload) & Prompt-Blind `SHA-256` | `max_abs_diff == 0.0` | `0.0` (PASS) | **`byte_equal=True`, `max_abs_diff=0.0`** (pre/post reload), `prompt_blind=True` — **PASS** |

### Gate A Per-Superfamily Breakdown (`v5.0 GA`, 262 Capture-Disjoint Wild Windows)
- `FSK_CPM`: `92.86%` (`26/28`) · `FM_ANALOG`: `86.76%` (`59/68`) · `CSS`: `84.21%` (`16/19`) · `PSK_QAM`: `83.33%` (`30/36`) · `OOK_ASK`: `80.00%` (`16/20`) · `MULTI_EMITTER` (`CW_HF_WAV`): `71.43%` (`30/42`) · `OFDM`: `69.39%` (`34/49`).
