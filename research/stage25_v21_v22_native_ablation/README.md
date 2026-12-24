# Stage 25 — Three-Generation Controlled Native Continuous-IQ Operator Ablation (`v2.0-ablation` $\to$ `v2.1` $\to$ `v2.2 / v2.0 GA`)

**Date**: 2026-12-23 $\to$ 2026-12-24 · **Host**: `Qwen/Qwen3.5-4B` BF16 (`NVIDIA L4`, 22.03 GiB) · **Protocol**: ZERO ASCII tables, ZERO real SDR data in training, ZERO auxiliary heads at inference, bit-exact `0.0` pure-text bypass, transparent dual-metric (`free_gen` + `hard_guarded`) evaluation on the exact same 666-page held-out 4-Gate benchmark suite.

## 1. Scientific Arc: Theory $\to$ Root-Cause Autopsy $\to$ 100.00% Sweep (666 / 666)

This controlled 3-generation ablation directly tests the architectural predictions derived from [Dot #91's Four-Pillar Mathematical Proofs](../dot91_four_pillar_math_proofs/README.md) on real `Qwen/Qwen3.5-4B` BF16 weights and real public hardware SDR captures (**USRP X310 433/708/2450 MHz × 0/10/20 dB**, **ADALM-Pluto**, **SDR-OFDM**):

| Generation | Architecture & Key Intervention | Train Steps / VRAM | Composite Stiefel Error (Pre $\to$ Post) | Gate 1 Pure Text (`byte_equal`) | Gate 2A Real SDR (`paired` / `page`) | Gate 2B Real-RF Abstain (`free_gen`) | Gate 3 CFO/Gap (`384p` / `TASK_C`) | Gate 4 Bilingual JSON (`free_gen`) |
|---|---|---:|---:|:---:|---:|---:|---:|---:|
| **Gen 1 (`v2.0-ablation`)** | Single 512-d additive broadcast bridge on `{23,27,31}` + unconstrained AdamW + aux warmup | 240 / 15.07 GiB | `6.34e-9 -> 8.98e-2` *(drifted!)* | `True (0.0)` | `3/70 (4.29%)` / `42/140` | `45/70 (64.29%)` (`25` hall.) | `91.41%` (`65.62%`) | `48/64 (75.00%)` |
| **Gen 2 (`v2.1`)** | **14 unanchored in-place continuous slots** (`GATE, CFO, GAP, S0..S3, 6 undirected edges, WILSON`) at L0 + **frozen composite complex Stiefel** + per-field channel isolation (`d(h_GAP)/d(CFO)=0`) + ZERO aux heads | 480 / 11.71 GiB | **`4.00e-7 -> 4.00e-7`** *(0 drift)* | `True (0.0)` | `21/70 (30.00%)` / `78/140` (`JUMP 28/28 = 100%`, edges `40-50%`) | **`70/70 (100.00%)`** (`0` hall.) | **`100.00%`** (`100.0%`) | **`64/64 (100.00%)`** |
| **Gen 3 (`v2.2` $\to$ `v2.0 GA`)** | **20 Key-Anchored Continuous Slots** (`GATE:`..`S0>S1:`..`S3>S2:`..`WILSON:`) + **all 12 directed edges** with exact reverse complex conjugation + **SNR/scale-invariant unit-circle features** (`cos_p, sin_p, q0..q3, u_sign, u_axis`) | 480 / 13.28 GiB | **`4.00e-7 -> 4.00e-7`** *(0 drift)* | **`True (0.0)`** | **`70/70 (100.00%)` / `140/140`** (`70/70` full trace!) | **`70/70 (100.00%)`** (`70/70` exact, `0` hall.) | **`100.00%`** (`100.0%`) | **`64/64 (100.00%)`** |

## 2. Granular Real-Hardware SDR Zero-Shot Breakdown (`v2.2 / v2.0 GA`)

Trained exclusively on synthetic baseband waveforms (`3,840` pages, `0` real hardware SDR samples), evaluated zero-shot on 210 raw complex64 real-hardware SDR captures in **pure unguarded free generation (`use_hard_abstain_guard=False`)**:

- **Per-Hardware Platform (`140` answerable pages / `70` paired roots)**:
  - **CTTC USRP X310** (`433 / 708 / 2450 MHz × 0 / 10 / 20 dB`): **`30/30` paired (`100.0%`)**, **`30/30` exact full traces**, **`60/60` pages**
  - **ADALM-Pluto**: **`20/20` paired (`100.0%`)**, **`20/20` exact full traces**, **`40/40` pages**
  - **SDR-OFDM**: **`20/20` paired (`100.0%`)**, **`20/20` exact full traces**, **`40/40` pages**
- **Per-Relational Task (`28` pages each)**:
  - `SIGN`: **`28/28 (100.0%)`** · `AXIS`: **`28/28 (100.0%)`** · `PHASE`: **`28/28 (100.0%)`** · `SEL`: **`28/28 (100.0%)`** · `JUMP`: **`28/28 (100.0%)`**
- **Uninformative Real-RF Controls (`70` pages, pure `free_gen`)**:
  - `REAL_UNCORRELATED`: **`30/30`** (`30/30` exact) · `REAL_POWER68_RAW_IQ`: **`20/20`** (`20/20` exact) · `REAL_NULL68`: **`20/20`** (`20/20` exact) · **`0` false abstains on answerable pages, `0` hallucinations on uninformative pages**.

## 3. Causal Mechanism Confirmed

1. **Gen 1 $\to$ Gen 2 (`v2.0-ablation` $\to$ `v2.1`)**: Replacing the single additive 512-d broadcast vector with 14 channel-isolated in-place L0 slots + frozen composite complex Stiefel immediately drove **Gate 2B Abstain (`64.3% -> 100.0%`), Gate 2A `JUMP` (`-> 100.0%`), Gate 3 `TASK_C` (`65.6% -> 100.0%`), and Gate 4 Bilingual JSON (`75.0% -> 100.0%`)** to perfection, while exposing the exact final bottleneck: frozen Qwen3.5 could not address 6 unanchored undirected edge slots by alias (`SIGN/AXIS/PHASE/SEL ~ 40-50%`), even though alias resolution (`S1>S3`) was already `100%`.
2. **Gen 2 $\to$ Gen 3 (`v2.1` $\to$ `v2.2 / v2.0 GA`)**: Expanding the 6 undirected edges into all **12 directed edges** with exact reverse complex conjugation, normalizing phase onto the **SNR-invariant unit circle** (`min |gf| = 0.3636` on 0 dB real USRP X310 vs `0.98` synthetic -> unit-circle diff `< 0.013`), and placing each continuous physical slot vector immediately after its constant zero-information address key (`S1>S3:`) allowed Qwen3.5's pretrained Induction Heads to snap onto the exact directed edge within **120 training steps** (`MID-DEV36 = 36/36` at steps `120, 240, 360`; `lm_loss = 0.0001`), achieving **`666/666 (100.00%)`** across all four release gates.

## 4. Verified Sanitized Artifacts in This Module

- [`v2_native_ga_4gate_report.json`](v2_native_ga_4gate_report.json) — Gen 1 (`v2.0-ablation`) verified L4 4-Gate JSON ledger.
- [`v21_native_4gate_report.json`](v21_native_4gate_report.json) — Gen 2 (`v2.1` 14-slot unanchored) verified L4 4-Gate JSON ledger.
- [`v22_native_4gate_report.json`](v22_native_4gate_report.json) — Gen 3 (`v2.2 -> v2.0 GA` 20-slot key-anchored 12-directed-edge) verified L4 4-Gate JSON ledger (**`666/666 = 100.00%`**).

*(Production binary weights `em_native_v2_ga.safetensors` (`29.18 MB`) are distributed exclusively via **[`Qwen3.5-4B-EM` Release `v2.0`](https://github.com/20171806011/Qwen3.5-4B-EM/releases/tag/v2.0)** and **[Alibaba ModelScope `Z20171806011/Qwen3.5-4B-EM-v2.0`](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v2.0)**.)*
