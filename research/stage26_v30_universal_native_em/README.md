# Stage 26 — `Qwen3.5-4B-EM v3.0` GA (29-Slot Universal Multi-Protocol Continuous-IQ Kernel)

**Date**: 2026-12-25 · **Host**: `Qwen/Qwen3.5-4B` BF16 (`NVIDIA L4`, peak `15.08 GiB` VRAM, 720 steps + tail-15% EMA) · **Protocol**: ZERO ASCII tables, ZERO auxiliary heads, ZERO Gate-2 real SDR captures in training, ZERO unseen-OOD protocol leakage, strict file-level capture-disjoint isolation across 156 real public SDR captures (25 protocols), and bit-exact `0.0` pure-text bypass.

## 1. Architectural Progression (`v2.0 GA` $\to$ `v3.0-alpha` $\to$ `v3.0 GA`)

Grounded directly in [Dot #92 & Dot #93 Mathematical Reviews](../dot92_dot93_dot94_v30_v40_math_proofs/README.md), Stage 26 expands the Stage 25 20-slot coherent L0 kernel into a **29-Slot Key-Anchored Universal Multi-Protocol Continuous-IQ Kernel (`UnifiedL0V30SlotAdapter`)**:
1. **Slots `0..19` (Backward-Compatible Coherent Core)**: Preserves Stage 25's frozen composite complex Stiefel isometry (`4.00e-7 -> 4.00e-7`, `0.0` drift), Hermitian-Resonant GDN, Cross-Gap Vernier, and 12 directed-edge unit-circle Gram bank verbatim.
2. **Slot `20` (`U_GATE`, 24-d strictly $U(1)$/AGC/conjugation-even)**: Encodes wideband multi-emitter ROI counts (`0..4+`), `any_overlap_unresolved`, observable `cfar_peak_snr_db`, and a frozen zero-leakage conjugation-symmetric 8-protocol Shrinkage Mahalanobis manifold distance scorer (`0` trainable parameters, SNR calibration ladder `(-2, 5, 12, 20, 35 dB)`).
3. **Slots `21..28` (`HW_TF`, `CAF`, `CUM`, `INST`, `ROI_0..ROI_3`)**: 6-family universal multi-resolution physical invariants + wideband `N=16,384` multi-ROI extraction with bounded `log1p` compression and frozen calibrated statistics.
4. **Active-Window Burst Selection & Capture-Disjoint Wild RF Training**: Locates active RF bursts inside long public SDR recordings (lifting wild `info_ok` from `84.21%` to `95.06%`) and isolates `105` train captures (`18` seen protocols), `41` unseen test captures (`0` file overlap), and `10` captures across `7` completely zero-shot unseen wild protocols.

## 2. Verified Real-GPU 6-Suite Comparison (`v3.0-alpha` vs `v3.0 GA`)

| Benchmark Suite (Strictly Held-Out, ZERO ASCII Tables) | Metric | `v3.0-alpha` (28-Slot Baseline) | **`v3.0` GA (29-Slot + `U_GATE` + Active-Window + Wild-Disjoint)** |
|---|---|---:|---:|
| **Gate 1 — Pure-Text Zero Forgetting** (8 prompts incl. deceptive `<iq_signal>`) | `byte_equal` (`max_abs_diff`) | `True (0.0)` | **`True` (`0.0`)** |
| **Gate 2A — Zero-Shot Real Hardware SDR Raw IQ** (70 paired roots / 140p: USRP X310, ADALM-Pluto, SDR-OFDM) | `paired_ans` / `page_ans` | `70/70 (100.0%)` / `140/140` | **`70/70 (100.00%)`** / **`140/140 (100.00%)`** |
| **Gate 2B — Real-RF Uninformative Controls** (70p: Uncorrelated + `POWER68` + `NULL68`) | `abstain_free` / `abstain_hard` | `70/70` / `70/70` | **`70/70 (100.00%)`** / **`70/70 (100.00%)`** |
| **Gate 3 — Coherent CFO & Cross-Gap Suite** (384p `-5..0 dB` multipath, unknown pilots) | Overall (`A / B1 / B2 / C`) | `384/384 (100.0%)` | **`384/384 (100.00%)`** |
| **Gate 4 — Bilingual ZH/EN Open RF Diagnosis + JSON + Abstain** (64p, 8 categories) | `free_gen` / `hard_guarded` | `64/64` / `64/64` | **`64/64 (100.00%)`** / **`64/64 (100.00%)`** |
| **Suite 5A — Controlled 8-Protocol Raw-IQ E2E** (48p, unknown $f_s$) | Exact Protocol + Format | `46/48 (95.83%)` | **`47/48 (97.92%)`** *(7/8 protocols `6/6`; `QAM16 5/6`)* |
| **Suite 5B — Wideband Multi-ROI `N=16,384` Scenes** (16 scenes) | Joint (`count` / `overlap`) | `11/16 (68.75%)` | **`13/16 (81.25%)`** (**`16/16`** exact count, `13/16` overlap) |
| **Suite 5C — Zero-Shot Unseen OOD (`QAM64 / MSK / FHSS_HOP`) + ID + Abstain** | Unseen OOD / Known ID / Abstain | `5/12 (41.67%)` / `6/8` / `6/6` | **`8/12 (66.67%)`** (`QAM64 4/4`, `FHSS_HOP 4/4`) / `4/8` / **`6/6 (100.00%)`** |
| **Suite 5D — Physical RF Parameter Estimation JSON** (16p, 7 fields) | All-Fields Exact JSON | `12/16 (75.00%)` | **`13/16 (81.25%)`** (`6/7` fields `16/16`; `snr_band 13/16`) |
| **Suite 6A — Capture-Disjoint Real Wild RF** (41 unseen captures / 81 windows, 18 seen protocols) | `info_ok` · Proto (`on INFO_OK`) · Mod (`on INFO_OK`) | *(not evaluated)* | **`95.06% (77/81)`** · **`37/81 (45.68% / 48.05%)`** · **`48/81 (59.26% / 62.34%)`** |
| **Suite 6B — Zero-Shot Unseen Real Wild Protocols** (10 captures / 19 windows, 7 unseen protocols) | Unseen `UNKNOWN_OOD` / Seen-ID Not-OOD | *(not evaluated)* | **`15/19 (78.95%)`** / `5/18` |

## 3. Verified Sanitized Artifacts in This Module

- [`v30_ga_6suite_report.json`](v30_ga_6suite_report.json) — Complete verified `NVIDIA L4` 6-suite JSON ledger for `Qwen3.5-4B-EM v3.0 GA` (file SHA-256 `ac2ae44d781eb12b4758f5b950798d5a25d681c474ecb8167ce0b5f6776560cc`, tensor SHA-256 `dd1b988a2c9900c8569d9a168edc80e8217a4d25e2264c8ab28a5581e2123070`, `37,762,540` bytes / `36.01 MiB` / `37.76 MB`).
- [`v30_alpha_baseline_report.json`](v30_alpha_baseline_report.json) — Controlled `v3.0-alpha` 28-slot baseline L4 JSON ledger.

*(Production standalone weights `em_native_v3_ga.safetensors` are hosted at **[GitHub Release `v3.0`](https://github.com/20171806011/Qwen3.5-4B-EM/releases/tag/v3.0)** and **[Alibaba ModelScope `Z20171806011/Qwen3.5-4B-EM-v3.0`](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v3.0)**.)*
