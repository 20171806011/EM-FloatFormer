# EM-FloatFormer — From Physics-Native Electromagnetic Receivers to Resource-Bounded Causal Memory, Formal Lean 4 Verification & Production Baseband LLMs

> **NEW (2026-12-25 · Epoch IX `v3.0` GA 29-Slot Universal Multi-Protocol Native EM Kernel + Dot #94 `v4.0` Math Proofs!)**: Open-source (**Apache-2.0**) physics-grounded **`Qwen/Qwen3.5-4B`** baseband I/Q models built directly from this program are now live on GitHub & Alibaba ModelScope — guaranteeing **bit-exact (`byte_equal = True`, `max_abs_diff = 0.0`) zero pure-text forgetting**:
> - **Latest Flagship (`v3.0` GA — Track 1 Native 29-Slot Universal Multi-Protocol Kernel, `36.01 MiB` / `37.76 MB`, ZERO ASCII Tables, ZERO Aux Heads)**: **[`GitHub Release v3.0`](https://github.com/20171806011/Qwen3.5-4B-EM/releases/tag/v3.0)** · **[`ModelScope Qwen3.5-4B-EM-v3.0`](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v3.0)** — retains the full **`100.00% (666/666)`** 4-Gate sweep while adding 24-d `U_GATE` + frozen Mahalanobis OOD + 6-family universal invariants + wideband `N=16,384` multi-ROI (`97.92%` 8-proto, `16/16` multi-ROI count, `95.06%` active-window `INFO_OK` & `48.05%` 18-proto / `62.34%` Mod on 41 strictly unseen real wild SDR captures, `78.95%` zero-shot OOD across 7 unseen real wild protocols). [Stage 26 Report](research/stage26_v30_universal_native_em/README.md) · [Dot #92/#93/#94 Proofs](research/dot92_dot93_dot94_v30_v40_math_proofs/README.md)
> - **Track 1 Coherent GA (`v2.0`, `29.18 MiB` / `30.59 MB`) · Track 2 Flagship (`v1.0`, `18.64 MiB` / `19.54 MB`) · Preview (`v2.0-native-preview`, `33.88 MiB` / `35.52 MB`)**: **[`20171806011/Qwen3.5-4B-EM`](https://github.com/20171806011/Qwen3.5-4B-EM)** · [`ModelScope v2.0`](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v2.0) · [`ModelScope v1.0`](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v1.0) · [`ModelScope v2.0-preview`](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v2.0-native-preview) · [Dot #91 Math Proofs](research/dot91_four_pillar_math_proofs/README.md) · [Stage 25 3-Gen Ablation](research/stage25_v21_v22_native_ablation/README.md)
> - **Launch Thread (X)**: https://x.com/ZEXU141810/status/2135630058584670236

## At a Glance — Key Verified Engineering & Research Highlights (Through Dec 25, 2026)

| Pillar | Headline Verified Result | Primary Artifacts & Audit Trail |
|---|---|---|
| **0. Production Baseband LLMs (`Qwen3.5-4B-EM` · Epoch IX, Stages 23–26)** | Shipped **Apache-2.0 `Qwen/Qwen3.5-4B` BF16 releases** with **0 Gate-2 real SDR in training** and **bit-exact `0.0` pure-text bypass**: **(a) Track 1 Universal GA (`v3.0`, `36.01 MiB` / `37.76 MB`, `9.43M` params, 29 key-anchored slots, ZERO ASCII tables, ZERO aux heads)** preserves **`100.00% (666/666)`** across all 4 coherent gates (`byte_equal = 0.0`, `70/70` USRP X310/Pluto/OFDM, `70/70` abstain, `384/384` `-5..0 dB` CFO/gap, `64/64` ZH/EN JSON) and adds 24-d `U_GATE` + frozen Mahalanobis OOD + wideband `N=16,384` multi-ROI (`97.92%` 8-proto, `81.25%` multi-ROI / `16/16` count, `95.06%` `INFO_OK` & `48.05%`/`62.34%` capture-disjoint wild 18-proto/Mod on 41 unseen SDR files, `78.95%` zero-shot unseen wild OOD across 7 unseen protocols; Dot #92/#93/#94 math archived); **(b) Track 1 Coherent GA (`v2.0`, `29.18 MiB` / `30.59 MB`, `7.64M` params)** (`100.00%` 666/666 via Stage 25 3-gen ablation); **(c) Track 2 Flagship (`v1.0`, `18.64 MiB` / `19.54 MB`)** (`98.57%` real SDR, `98.57%` abstain, `99.74%` CFO/gap, `100%` ZH/EN JSON). | [`Qwen3.5-4B-EM`](https://github.com/20171806011/Qwen3.5-4B-EM) · [Release `v3.0` GA](https://github.com/20171806011/Qwen3.5-4B-EM/releases/tag/v3.0) · [ModelScope `v3.0` GA](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v3.0) · [Stage 26 Report](research/stage26_v30_universal_native_em/README.md) · [Dot #92/#93/#94 Proofs](research/dot92_dot93_dot94_v30_v40_math_proofs/README.md) · [Stage 25 Ablation](research/stage25_v21_v22_native_ablation/README.md) |
| **1. Hybrid LLM Numerics & Zero-Degradation Multimodal LoRA** | On real **`Qwen/Qwen3.5-4B`** (24 GatedDeltaNet + 8 Full-Attn layers), isolated & bypassed upstream **`fla#1598`** early-layer BF16 gradient corruption (`Layer 3 cos ~ 0.47, rel_l2 ~ 1.21`) via exact IEEE FP32 `torch_chunk_gated_delta_rule` + `TRITON_F32_DEFAULT=ieee`; engineered **Prefix-Latched 8L LoRA** (`3.15M` params) with **bit-exact `0.0` pure-text bypass** even under deceptive `<iq_signal>` prompts, immutable 64-tensor hybrid `KV + DeltaNet` cache fork, lossless `352 -> 63` token (`5.59×`) BPE-safe compression, and **`59/59` dev-gate pass** (`79/80` pages, `39/40` paired roots) on Stage 22 P3.7 *(single-seed dev screening; blind splits remain sealed)*. | [`l4_accel_primitives.py`](https://github.com/20171806011/EM-FloatFormer/blob/e24a5389/research/stage22_l4_engine/l4_accel_primitives.py) (`e24a5389`) · [`option_i_trace_s22a_v2.py`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_host_1a_v2/option_i_trace_s22a_v2.py) · [`p3_7_horizon_continue_audit_summary.json`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_host_1a_v2/evidence_option_i_p2/p3_7_horizon_continue_audit_summary.json) (`29905aab`) |
| **2. Machine-Checked Lean 4.36.0 & Exact Anti-Shortcut Statistics** | **3,253 `.lean` files** across the unified repository, including the Stage 22 canonical formal portfolio (`28` unique files · `29,647` unique LOC · `495` unique public declarations · **`177` public theorems `VERIFIED_IN_CLOUD_CI`** under `-DwarningAsError=true` and strict `{propext, Classical.choice, Quot.sound}` whitelist, **`0` `sorry`/`axiom`/`bv_decide`**). Paired with a **5,191-LOC exact inference engine** implementing **Strassen-coupled interval-certified delta-hull Branch-and-Bound** (50-digit outward-rounded `Decimal`), Tango constrained MLE, and exact rational `30`-slot Bonferroni/McNemar gates. | [`FORMAL_THEOREM_MAP.json`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_evidence/FORMAL_THEOREM_MAP.json) · [`paired_nonzero_inference.py`](https://github.com/20171806011/EM-FloatFormer/blob/1c35c54d/research/stage22_stats_v2/paired_nonzero_inference.py) (`1c35c54d`) · [`Stage20_Locked.lean`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage20_rcg_rnd/formal/Stage20_Locked.lean) · [`Stage22_CFO_NonDeg.lean`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean) |
| **3. Gauge-Equivariant RF Operators & Real-Hardware SDR Audits** | Prompt-blind $U(1)/C_4$ gauge-equivariant coherent operator (`F/MF/EM2` with matched-filter CFO derotation & triangle Wilson loops $W_{ijk}=U_{ij}U_{jk}U_{ki}$) achieves **`64/64` across all 54 `(grid, panel)` cells and 18 counterfactuals** at **`35.21 ms/page`** single-thread CPU (`g in [0, 4]` rad CFO, `0/64` on `POWER`/`NULL` controls). Audited on **`4.02 GB` (`449,680,104` complex entries)** of verified offline **ADALM-PLUTO & CTTC USRP X310** archives: CTTC 9-fold LOCO AUROC **`0.999171`**, beat-spur FER AUROC **`0.9154`** (**`+33.42 pp`** over `dd_evm`), Pluto stress `WILSON_REPLAY` **`-1.5024 pp`** SER vs matched-budget random replay *(strictly scoped as offline archive replay; prospective shielded OTA capture marked `PENDING`)*. | [`stage20_pairformer_cpu`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage20_pairformer_cpu/README.md) · [`stage21_realrf_archive`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage21_realrf_archive/README.md) · [`PAPER_B_MANUSCRIPT.md`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md) |
| **4. LV5 Causal Memory & R304 Archival Coding (7 Live Zenodo DOIs + 3,253 Lean 4 Files)** | Complete **Rounds R1–R304** theoretical program (**180 pages**, **7 revised Zenodo preprints** [`papers/zenodo-20261222/`](papers/zenodo-20261222/README.md) + **5 Dec 18 monographs** [`papers/lv5-dec18/`](papers/lv5-dec18/README.md) + **5 Dec 13 monographs** [`papers/lv5-dec13/`](papers/lv5-dec13/README.md)): closes finite-state online memory beyond predictive rank, destructive-read costs (`125` vs `14`), safe revision peak rate ($T/\log_A T$), **R201-Persistent** (`162` Lean 4.36.0 theorems), and proves the **R304 Main Conjecture** $\Gamma_2 = \gamma_* \in (0.06665445259774145, 0.06665445259774146)$ with exact second-order law $R_n = \gamma_* + \frac{\ln n}{4 S_* n} + O(1/n)$ (Cloud Lean 4 CI Run `50989024963`). | [`papers/zenodo-20261222/`](papers/zenodo-20261222/README.md) (7 DOIs) · [`papers/lv5-dec18/`](papers/lv5-dec18/README.md) · [`research/lv5-r304-adaptive-double-read/`](research/lv5-r304-adaptive-double-read/README.md) · [`papers/reversible-clock/`](papers/reversible-clock/retention-recomputation.pdf) |

> **Zero-Premature-Claim Governance**: Every headline number above is bound by SHA-256 to a single canonical ledger ([`evidence.jsonl`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_evidence/evidence.jsonl)) and downgrade registry ([`CLAIM_LEDGER.md`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_evidence/CLAIM_LEDGER.md)). Sealed blind splits (`blind64`) remain cryptographically untouched (`SEALED_UNTOUCHED`); negative controls (`POWER_68 = 0/N`, `NULL_68 = 0/N`) and honest early-stop failures are published alongside passing results.

> **100% Complete Repository Unification on `main` (Zero Unmerged Branches)**: Every single research branch (**951 / 951 remote branches · 0 unmerged remote · 0 unmerged local**) across **Epochs I–IX** — including all **LV5 R1–R304** proofs, **7 revised Zenodo preprints with live DOIs** (`papers/zenodo-20261222/`), **5 LV5 Dec 18 English monographs** (`papers/lv5-dec18/`), **all 41 Stage 20–23 modules & 12 `publication/stage22_*` suites**, and **sanitized Stage 23–26 Epoch IX reports + Dot #91–#94 mathematical proofs** — is now **losslessly unified directly on `main`** (**18,942 files · 743 `research/` modules · 7 paper suites / 31 PDFs · 3,253 `.lean` files · 24 Cloud CI workflows**). Shippable model weights live in the companion Apache-2.0 repository **[`20171806011/Qwen3.5-4B-EM`](https://github.com/20171806011/Qwen3.5-4B-EM)** and on **Alibaba ModelScope**.

> **Research Scope & Scientific Integrity Notice**
> This repository is an open scientific benchmark and formal theory program covering **receive-only synthetic and public civilian QPSK/OFDM/SDR baseband processing, pretrained LLM physical-interface diagnostics, finite-resource information theory, and Lean 4 kernel verification**. It contains **no radar, electronic-warfare logic, jamming, transmitting hardware control, or private communications traffic**. We publish **negative findings, early-stop gates, and counterexamples on equal footing with positive breakthroughs** — in this program, nearly every genuine architectural advance was forced directly out of an honest negative boundary from the preceding stage.

---

## Quick Navigation

| Destination | Direct Links |
|---|---|
| **Production Models (Epoch IX · Dec 25)** | [`Qwen3.5-4B-EM` Repo](https://github.com/20171806011/Qwen3.5-4B-EM) · [ModelScope `v3.0` GA (29-Slot Universal)](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v3.0) · [ModelScope `v2.0` GA (100% 4-Gate)](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v2.0) · [Stage 26 Report](research/stage26_v30_universal_native_em/README.md) · [Dot #92–#94 Proofs](research/dot92_dot93_dot94_v30_v40_math_proofs/README.md) · [Stage 25 Ablation](research/stage25_v21_v22_native_ablation/README.md) |
| **Master Research Graph & Directory Map** | [Dependency & Feedback Graph (Epochs I–IX)](#1-panoramic-research-roadmap-how-the-program-evolved-and-interlocks) · [How Everything Connects](#2-how-different-results-connect-and-reinforce-each-other) · [Nine Research Epochs](#3-the-nine-research-epochs-causal-progression) · [Complete Repository Directory Map](#5b-complete-repository--research-directory-map) |
| **Papers & PDFs (7 Suites · 31 PDFs · 7 Live Zenodo DOIs)** | [Papers Table](#4-papers-and-pdfs-click-to-read) · [`papers/zenodo-20261222/`](papers/zenodo-20261222/README.md) (7 DOIs) · [`papers/lv5-dec18/`](papers/lv5-dec18/README.md) · [`papers/lv5-dec13/`](papers/lv5-dec13/README.md) · [`papers/reversible-clock/`](papers/reversible-clock/retention-recomputation.pdf) · [`papers/finite_continuum_memory/`](papers/finite_continuum_memory/README.md) · [`papers/decision_relevant_memory/`](papers/decision_relevant_memory/README.md) · [`papers/payload_reconstruction_phase_consistent_assimilation/`](papers/payload_reconstruction_phase_consistent_assimilation/README.md) |
| **Epoch VI–VIII Breakthroughs (Stages 18–22)** | [Stage 18 `B-Struct + 8L LoRA` 16/16](research/stage18_operator_host/README.md) · [Stage 19 LV5 Bridge: 92 Lean 4.36.0 Theorems & 19/19 I/Q Gates](research/stage19_lv5_bridge/README.md) · [1-to-1 Prose-to-Lean Traceability Matrix](research/stage19_lv5_bridge/THEOREM_TRACEABILITY.md) · [Epoch VIII Stage 20–22 Highlights (`fla#1598`, P3.7 `59/59`, Real-RF & Lean 4)](#epoch-viii--stage-2022-verification-real-rf-archive-audit-hybrid-llm-numerics--p37-closure-2026-12-18--12-21) |
| **LV5 Open Cognition Track (13+ Rounds)** | [`research/lv5-open-dec17/README.md`](research/lv5-open-dec17/README.md) · [Hermite-Root Second-Order Law `MARGINALS.md`](research/lv5-open-dec17/intervention/MARGINALS.md) · [Moment Indistinguishability & Calibration Wall `MOMENTS.md`](research/lv5-open-dec17/information/MOMENTS.md) · [Correlated Fallible Reference `FALLIBLE_REFERENCE.md`](research/lv5-open-dec17/adaptation/FALLIBLE_REFERENCE.md) |
| **Full Archive & Master Catalog** | [Complete Research Catalog (All 951 Branches · 743 `research/` Modules)](docs/COMPLETE_RESEARCH_CATALOG.md) · [Machine-Readable Integration Manifest](docs/BRANCH_INTEGRATION_MANIFEST.json) · [Research Progress Log](docs/RESEARCH_PROGRESS.md) · [Long-Term Research Plan](docs/LONG_TERM_RESEARCH_PLAN.md) · [Reports & Forensics Index](docs/reports/INDEX.md) |

---

## 1. Panoramic Research Roadmap: How the Program Evolved and Interlocks

EM-FloatFormer is not a disconnected collection of papers or an open-problem benchmark sweep. It is a single continuous closed loop — **physical engineering bottleneck $\rightarrow$ native mathematical formulation $\rightarrow$ Lean 4 kernel verification $\rightarrow$ architecture, audit gate, and compute pruning fed straight back into the next engineering stage**.

The graph below traces the causal dependencies and bidirectional feedback loops across all **Nine Research Epochs (Epoch I $\to$ IX)** (Epochs I–IX — including Stage 20–22 `research/stage22-option-i-p2-candidate` and Epoch IX Stage 23–25 archives — are 100% unified on `main`; standalone weights shipped in `Qwen3.5-4B-EM`):

```mermaid
flowchart TD
    E1["Epoch I: Physics-Native Receivers (P1-P12, Pluto/CTTC/SDR Captures)"]
    E2["Epoch II: Late-Query Cache & Feedback (Stage 1-7, UniversalToolkit)"]
    E3["Epoch III: M1-M9 Mathematical Frontier (Stage 8, 117 Lean4, 7/8 vs 1 Jump)"]
    E4["Epoch IV: LLM Geometric Obstructions (Stage 9-12, C1-C5, 139 Lean4)"]
    E5["Epoch V: LV5 Causal Memory Theory (Zenodo Reversible Clock, 5 LV5 Papers)"]
    E6["Epoch VI: Open-Signal LLM Campaign (Stage 13-18, B-Struct + 8L LoRA 16/16)"]
    E7A["Epoch VII-A: LV5 Safe Forgetting Track (lv5-open-dec17, Hermite-Root Law)"]
    E7B["Epoch VII-B: Stage 19 Formal & I/Q Bridge (92 Lean4.36, 19/19 B0 Gates)"]
    E8["Epoch VIII: Stage 20-22 Closure (fla#1598 Fix, Real-RF 4.02 GB, P3.7 59/59)"]
    E9A["Epoch IX Track 2: Stage 23A-v3 (100% Real SDR) -> Qwen3.5-4B-EM v1.0 Flagship"]
    E9B["Epoch IX Track 1: Dot #91-#94 Proofs -> Stage 25 v2.0 GA (666/666) -> Stage 26 v3.0 GA (29-Slot Universal + Wild RF)"]

    E1 -->|"Multi-window compression asks: what to remember before the query?"| E2
    E2 -->|"Stage 7 exposes power trap & open barriers M1-M9"| E3
    E3 -->|"Physical limits locked -> test direct pretrained LLM coupling"| E4
    E3 -->|"Late-query state costs generalize into causal memory laws"| E5
    E4 -->|"C3 guides S_absorb saddle escape; C5 defines POWER_68 & B0"| E6
    E5 -->|"Stage 15/16 4-process OS-isolated LV5 benchmark"| E6
    E5 -->|"Asks: how much world law is needed to safely forget?"| E7A
    E6 -->|"B0 + B-Struct single-window solved -> streaming & auditing next"| E7B
    E7A -->|"Deep Lean4 formalization (92 thms) + continuous I/Q translation"| E7B
    E7B -.->|"Feeds Stage 19: drift flip / 3-layer audit gate / k=3 holonomy tax"| E6
    E7B -->|"Leads to Stage 20-22 formal portfolio, Real-RF audit & P3.7 trace closure"| E8
    E8 -->|"Zero-shot real-SDR transfer + unified physics frontend v2 + abstain gate"| E9A
    E8 -->|"Eliminate ASCII tables: native L0 Hermitian-Resonant+Vernier GDN + bridge"| E9B
```

### 1B. Dual-Track Production Architecture (Epoch IX — `Qwen3.5-4B-EM`)

Every theoretical barrier from Epochs I–VIII directly shaped the **two production architectures** now released in **[`20171806011/Qwen3.5-4B-EM`](https://github.com/20171806011/Qwen3.5-4B-EM)**:

```mermaid
flowchart LR
    IN["Prompt + Optional Raw Complex Baseband I/Q (.sigmf-data / .cf32 / .sc16 / .npy)"] --> GATE{"EM Payload Present?"}

    GATE -->|"No (Pure Text / Deceptive Tags)"| BYPASS["Bit-Exact Bypass (All EM Adapters OFF)"]
    BYPASS --> BASE["Frozen Qwen/Qwen3.5-4B (byte_equal = True, max_abs_diff = 0.0)"]

    GATE -->|"Yes -> Track 2 Flagship (v1.0)"| FE["Unified Physics Operator Frontend v2 (U1/AGC Gram + Vernier CFO/Gap + Abstain Gate)"]
    FE --> LORA["Prefix-Latched 8L Conditional LoRA (4.88M params, 19.54 MB / 18.64 MiB safetensors)"]
    LORA --> OUT2["Real SDR 98.57% | Abstain 98.57% | CFO/Gap 99.74% | ZH/EN RF JSON 100%"]

    GATE -->|"Yes -> Track 1 Universal GA (v3.0, RECOMMENDED)"| PATCH["Raw Complex IQ (N<=16384, ZERO ASCII Tables, ZERO Aux Heads)"]
    PATCH --> L0["Modified Qwen3.5 L0 (29 Key-Anchored Slots): Coherent Stiefel+12-Edge Core + 24-d U_GATE/Mahalanobis OOD + 6-Family Invariants & 4-ROI"]
    L0 --> BRIDGE["Frozen L1-L31 + 8L Conditional LoRA (9.43M params, 36.01 MiB / 37.76 MB; v2.0 20-Slot GA also available at 29.18 MiB)"]
    BRIDGE --> OUT1["666/666 (100%) 4-Gate Sweep + 97.92% 8-Proto + 16/16 Multi-ROI Count + 156-Capture Wild RF & 78.95% Zero-Shot Unseen OOD"]
```

---

## 2. How Different Results Connect and Reinforce Each Other

A first-time visitor may ask: **why does a repository that started as a complex-baseband OFDM/QPSK neural receiver contain real SDR captures, `Qwen3.5-4B` LoRA dissections, a 5-paper causal memory theory, Hermite-root dispersion laws, and 3,253 Lean 4 files?**

Four tightly coupled mechanisms bind the entire repository into one coherent architecture:

### 1. Engineering Bottlenecks $\longrightarrow$ Native Mathematical Problems
- In **Epoch I (`P1–P12`)**, building complex-baseband neural receivers revealed that real wireless systems cannot store raw I/Q waveforms indefinitely: a receiver must compress and seal early observations **before** learning which future frame will be queried, how the shared phase reference will drift, or which bursts will fail.
- This forced the exact theoretical questions of **Epoch II–III (`Stage 1–8`, `M1–M9`)**: *how many bits must survive before the query is revealed?* That line produced [`papers/decision_relevant_memory/`](papers/decision_relevant_memory/README.md) and [`papers/finite_continuum_memory/`](papers/finite_continuum_memory/README.md), culminating in the unconditional **`7/8` (fixed finite query set) vs `1` (continuum query set)** sharp scaling jump with zero Diophantine assumptions.
- Extending single-shot sealing to **recursive online updates, destructive rescans, irreversible revisions, and unknown world laws $\theta$** directly gave rise to **Epoch V & VII** (`papers/lv5-dec13/`, the Zenodo reversible-clock preprint, and `research/lv5-open-dec17/`).

### 2. Theorems $\longrightarrow$ Engineering Scalpels, Anti-Shortcut Gates & Compute Pruning
Every major theoretical cluster immediately translated back into concrete architecture design, fail-closed negative controls, or GPU-saving early-stop rules:
- **`Stage 8 M1–M9` $\to$ Zero-Wasted-GPU Experimental Sizing**: Non-asymptotic power laws locked exact sample sizes (`N* = 131,072 / 262,144`) and covariance-orthogonal surgical revision ($C_{\mathrm{new}}\Sigma_0 q = 0$), capping the `4B -> 9B -> 27B` GPU waterfall under `3.36 CU`.
- **`Stage 12 C1` (RMSNorm Saturation) & `C3` (Simplex Saddle) $\to$ `S_absorb` Zero-Overhead Escape**: `C3`'s formal proof of spherical-square simplex vertex gradient death directly led to `S_absorb` reparameterization in Phase 2 V2-I — zero architecture or parameter change, escaping saddle collapse on **20/20** fits across `{v2i_s3, C25} × {AMP, C5} × 5 seeds`.
- **`Stage 12 C5` ($U(1)^d$ Phase Blindness) $\to$ `POWER_68` Veto & Prompt-Blind `B0` Operator**: `C5` proved that any diagonal/pointwise-power observable is algebraically blind to relative phase. This established the byte-identical equal-power negative control **`POWER_68`** used across Stages 15–19 and motivated the strictly prompt-blind $U(1)$ physical coherence operator **`B0`** (`extract_prompt_blind_operator_state`).
- **`Stage 16–17` Honest Negative Decoupling $\to$ `Stage 18` `B-Struct + 8L LoRA` 16/16 Breakthrough**: Stage 16 falsified frozen-host tokenwise linear bridges (`0/64` across `0.5B/3B/4B`), and Stage 17 falsified raw-I/Q 3.15M full-attention LoRA (`13/64`, `13:11` twin flip ratio — standard gradients fail to synthesize cross-burst bilinear inner products $\operatorname{Im}(u^\dagger v)$) alongside frozen no-think `B0` readout. Eliminating three quadrants of the $2\times 2$ bottleneck left one quadrant: Stage 18 Test X paired **`B0`'s structured physical table `B-Struct` with 8-layer 3.15M prefix-latched full-attention LoRA**, achieving **`16/16` strict unseen-dev accuracy (`96/96` queries, `POWER_68 = 0/16`, `loss = 0.0001`, `0.15s/query`)**.
- **`LV5 Rounds 1/6/7/8` $\to$ `Stage 19` Three-Pillar Production Feedback**:
  1. Shared-LO phase drift early-vs-late calibration timing reversal at equal SNR and equal sample count (analytical crossover `0.6784 rad` vs empirical `B0` `0.7042 rad`) + private randomized timing minimax breakthrough (`12.30%` worst-case vs `23.23%` pure early and `15.37%` pure late);
  2. Production Stage 19 3-layer audit gate (`B-Struct` zero-metadata-leak verifier + `0%` vs `20%` identical-log correlated-reference detector via locked-context row-space inversion + fail-closed priced sequential blind auditor);
  3. Direct mapping of Round 8's **Hermite-root second-order law** ($r_1 = 0 \to r_2 = 1$) onto `B0` slot compression: preserving **$k=2$ pairwise coherence** incurs zero $\sqrt{n}$ dispersion tax, whereas preserving **$k=3$ local-$U(1)^3$-invariant Bargmann triangle holonomy** triggers an irreducible $+\sqrt{n V_{\max}}$ storage tax.

### 3. Formal Lean 4 Verification + Pre-Registered Blind Testing $\longrightarrow$ Anti-Self-Deception Backbone
- Across the unified `main` tree, **3,253 `.lean` files** machine-check load-bearing algebraic, geometric, information-theoretic, and statistical claims. The flagship suites (`Stage 7`, `Stage 8`, `Stage 12`, `Stage 14 v2j_c`, `Stage 19 LV5 Bridge`) verify under **Lean 4.36.0 + Mathlib4 (`fc4f59e5`)** with `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`/`unsafe`/custom `axiom`, and strict 3-axiom whitelist `{propext, Classical.choice, Quot.sound}`.
- On the empirical side, every milestone enforces **pre-registered JSON predictions with frozen SHA-256 hashes, domain-separated unseen seeds, byte-identical `POWER_68` controls, and a strict prohibition on replaying saved tables as fresh physical acquisitions**.

---

## 3. The Nine Research Epochs (Causal Progression)

### Epoch I · Physics-Native Electromagnetic Receivers & Real SDR Captures (`2026-11-14 → 11-26`)
> **Core Question**: How should complex-baseband I/Q symmetries be built into neural receivers, and how do they compare against classical DFT/LS/LMMSE baselines on synthetic and real SDR data?

- **`P1–P3` Synthetic OFDM/QPSK Foundations & Audits**: [`P1B_REPORT.md`](P1B_REPORT.md) · [`P1E_REPORT.md`](P1E_REPORT.md) · [`P2_FINAL_AUDIT.md`](P2_FINAL_AUDIT.md) (2,060-param phase-equivariant FIR `res_equiv_local` beats 38k-param P1 CNN at `6.347% / 7.374%` vs `6.574% / 8.323%` BER while honestly reporting remaining gap to privileged DFT-8) · [`P3_A_MECHANISM_REPORT.md`](P3_A_MECHANISM_REPORT.md) · [`P3B_REPORT.md`](P3B_REPORT.md) · [`P3C_REPORT.md`](P3C_REPORT.md)
- **`P4–P12` Dynamic Multipath Payload Reconstruction & Codeword Assimilation**: [`p4/`](p4) – [`p12/`](p12) · Full 20-page manuscript **[`papers/payload_reconstruction_phase_consistent_assimilation/`](papers/payload_reconstruction_phase_consistent_assimilation/README.md)** ([PDF](papers/payload_reconstruction_phase_consistent_assimilation/EM_FloatFormer_Manuscript.pdf))
- **Real SDR & Public RF Captures**: [`research/realdata_pluto_qpsk/`](research/realdata_pluto_qpsk) · [`research/realdata_cttc_qpsk/`](research/realdata_cttc_qpsk) · [`research/realdata_sdr_ofdm/`](research/realdata_sdr_ofdm) · [`research/realdata_ofdm_stress_and_theory/`](research/realdata_ofdm_stress_and_theory) (PlutoSDR / USRP X310 captures; 8-bit rotation-constrained encoder `69.30%` vs hand-crafted `68.95%`)

---

### Epoch II · Late-Query Caching, Feedback Weighting & Early Lean 4 Formalizations (`2026-11-23 → 11-30`)
> **Core Question**: When a receiver seals observations before delayed queries and sequential feedback arrive, what are the exact physical, causal, and algorithmic memory bounds?

- **`Stage 1–4` Phase-Cache Boundaries & Mathematical Pilots**: [`stage3-third-window-ministral/`](stage3-third-window-ministral) · [`research/stage3b_math/`](research/stage3b_math) · [`research/stage3c/`](research/stage3c) · [`research/stage4_math_and_design/`](research/stage4_math_and_design) · [`research/fourphase_memory_pilot/`](research/fourphase_memory_pilot)
- **Late-Query Cache Frontier**: [`research/late_query_cache/`](research/late_query_cache) (3D EM evanescent-mode $L^3/3$ reverse water-filling, computation-limited readout inflation, observational vs `do`-interventional causal cache premium, and sequential re-compression forgetting phase transition with $|\lambda|=1$ Jordan-block $\Omega(t^{k-1})$ divergence)
- **`Stage 7` Feedback Weighting (Measure-Theoretic Lean 4)**: [`research/stage7_feedback_weighting/`](research/stage7_feedback_weighting) (Borel triangular-Gaussian adaptive posterior square-risk split without policy differentiability, rank-truncated water-filling spectral bounds, quarter-turn leakage witnesses)
- **Universal Mathematical Toolkit**: [`research/universal_math_toolkit/`](research/universal_math_toolkit) (non-commutative time-varying state-space exact trajectory attribution telescope, quotient harmonic sieve, maximal-measure culling & incidence converse)

---

### Epoch III · Stage 8 `M1–M9` Mathematical Frontier & Foundational Papers (`2026-12-01 → 12-08`)
> **Core Question**: Can all nine open theoretical bottlenecks (`M1–M9`) governing late-query caching, readout complexity, and multi-parameter EM confounding be closed mathematically before spending further GPU compute?

- **`Stage 8` Mathematical Closure & Lean 4.36.0 Suite**: [`research/stage8_math_optimal/REPORT.md`](research/stage8_math_optimal/REPORT.md) (5 Lean 4.36.0 modules, `6,848` lines, **117 root theorems** verified under standard axioms + 4 zero-counterexample numerical falsifiers):
  - **`M1–M4`**: Unconditional **`7/8`** leading slope for every fixed finite real query set (zero Diophantine hypothesis, covering all Liouville and Mahler $S, T, U_k$ numbers) vs exact **`1`** on the continuum $Q=[0,1]$ (two independent Fourier-free proofs + $\sigma = \kappa r$ boundary constant trap) and exact irremovable $\frac{1}{2}\log_2\log_2(1/\varepsilon)$ secondary term;
  - **`M5–M7`**: Log-free master readout frontier $N r^2 \sqrt{S+1} \ge c$, zero-sqrt tight BSS replay pool $r(\sqrt{K}+1)^2$ (exact leading constant `1.000`), and uniform-prior jointly-$C^\infty$ Carleman $\kappa > 1$ super-polylogarithmic adaptive separation;
  - **`M8–M9`**: 4-tier binary Wyner–Ziv hierarchy, hidden-provenance BPSK 4th mixed cumulant break ($-2\rho\sigma_s^4$), 7-parameter EM confounding all-order nonlinear QPSK $K=4$ ambiguity curve, and **covariance-orthogonal surgical revision** ($C_{\mathrm{new}}\Sigma_0 q = 0$).
- **Two Standalone Preprint Papers** + `Dec02 / Dec03 / Dec08` Closure Clusters:
  - **[`papers/decision_relevant_memory/`](papers/decision_relevant_memory/README.md)** (*What Should a Receiver Remember Before Knowing the Question?*, English & Chinese PDFs + verifier)
  - **[`papers/finite_continuum_memory/`](papers/finite_continuum_memory/README.md)** (*How Much Memory Does a Continuum of Queries Require?*, PDF + LaTeX)
  - [`research/m2_m3_exact_frontier/`](research/m2_m3_exact_frontier) · [`research/u1_shared_evidence/`](research/u1_shared_evidence) · [`research/one_bit_evidence_routing/`](research/one_bit_evidence_routing) · [`research/prefix_routing_dynamics/`](research/prefix_routing_dynamics)

---

### Epoch IV · LLM Geometric Dissection & Stage 12 `C1–C5` Obstruction Theorems (`2026-12-01 → 12-06`)
> **Core Question**: Why do pretrained text LLMs (`Qwen3.5-4B`, etc.) systematically resist naive continuous electromagnetic injection, and what exact geometric/algebraic laws govern those barriers?

- **`Stage 9–11` Host Dissection & Observation-to-Operator Framework**: [`research/stage9a/`](research/stage9a) · [`research/stage9b_4b_dissection/`](research/stage9b_4b_dissection) · [`research/stage9b_sdr_soft_routing/`](research/stage9b_sdr_soft_routing) · [`research/observation_to_operator/`](research/observation_to_operator) · [`research/stage10/`](research/stage10) · [`research/stage11_pilot/`](research/stage11_pilot) (honest negative closure `STOP_P3_LEVERAGE_FAILED`)
- **`Stage 12` `C1–C5` Formal Obstructions in Lean 4.36.0** ([`research/stage12_math/`](research/stage12_math), `13,259` lines, **139 theorems** + cloud CI certificates [`docs/ci_certs/stage12_math/`](docs/ci_certs/stage12_math)):
  - [`C1_RMSNormSaturation.lean`](research/stage12_math/formal/C1_RMSNormSaturation.lean) — RMSNorm ray-saturation two-point product law & paired quadrature basis isometric compression
  - [`C2_NumeralManifold.lean`](research/stage12_math/formal/C2_NumeralManifold.lean) — Numeral-symbol manifold reconstruction barriers & barycentric knot interpolation
  - [`C3_SimplexSaddleSoftmax.lean`](research/stage12_math/formal/C3_SimplexSaddleSoftmax.lean) — Spherical-square simplex saddle & vertex gradient death vs Softmax convexity
  - [`C4_WriteCollisionWindow.lean`](research/stage12_math/formal/C4_WriteCollisionWindow.lean) — Direct-logit cross-primitive spillover & write-collision collapse
  - [`C5_PhaseBlindCoherentLift.lean`](research/stage12_math/formal/C5_PhaseBlindCoherentLift.lean) — Diagonal-operator $U(1)^d$ phase blindness (4-way equivalence) & sharp $3d-2$ chart probe minimality

---

### Epoch V · LV5 Causal Memory Theory & Zenodo Preprints (`2026-12-06 → 12-15`)
> **Core Question**: Beyond static single-shot compression, what exact laws govern finite-state recursive memory, destructive reads, pre/post-observation budget exchange, causal cuts, and zero-harm online revision?

- **Zenodo Preprint (Published 2026-12-16)**: **[`papers/reversible-clock/retention-recomputation.pdf`](papers/reversible-clock/retention-recomputation.pdf)** (source & extensions in [`research/reversible-clock/`](research/reversible-clock))
- **Five LV5 Manuscript Drafts** ([`papers/lv5-dec13/README.md`](papers/lv5-dec13/README.md), complete Markdown + standalone HTML + SHA-256):
  1. [`01-online-memory.md`](papers/lv5-dec13/01-online-memory.md) — *Online Memory Beyond Predictive Rank* (both processes have predictive rank 2, yet clocked deterministic width separates `2` vs exact $\lfloor T/2\rfloor + 2$; expectation and equal-posterior constraints yield exact $3$ vs $\Theta(\sqrt{T})$ vs $T/4 + O(\sqrt{T})$ tiers)
  2. [`02-active-evidence.md`](papers/lv5-dec13/02-active-evidence.md) — *What survives a destructive read?* (incidence reduction to $p+1$ prefixes; 8 ones in 31 positions with 22 rescanned has counting lower bound `14` vs exact optimum **`125`**, scaling asymptotically to $\binom{m}{\lfloor m/2\rfloor}$ vs endpoint-test `2`)
  3. [`03-freshness-budgets.md`](papers/lv5-dec13/03-freshness-budgets.md) — *When does seeing the next symbol count twice?* (on 4 ternary symbols, two advance opportunities and one reactive opportunity share worst-case success `29/54`, yet two equal-mass events reverse their ranking at every positive strength)
  4. [`04-causal-composition.md`](papers/lv5-dec13/04-causal-composition.md) — *What Must Survive a Memory Cut?* (exact minimum-memory replacement criterion via normalized joint evidence columns & conditional peak charges; universal context replacement at most doubles required symbols under ordered charges)
  5. [`05-safe-revision.md`](papers/lv5-dec13/05-safe-revision.md) — *The Price of Never Writing a Wrong Bit* (costless intermediate protection holds iff any three target words are closed under coordinatewise majority; general fixed-alphabet conversion requires peak rate asymptotic to $T/\log_A T$)
- **300+ Granular Theory & Certificate Modules**: `Dec05–Dec10` observation-coupling, provenance, calibration, and audit clusters, `causal-*` certificates, and 22 `Dec14–Dec15` LV5 extensions ([`research/lv5-resource-realization-dec14/`](research/lv5-resource-realization-dec14), [`research/lv5-pair-reset-robust-switch-dec14/`](research/lv5-pair-reset-robust-switch-dec14), [`research/lv5-memory-measurement-exchange-dec14/`](research/lv5-memory-measurement-exchange-dec14), etc. — all indexed in [`docs/COMPLETE_RESEARCH_CATALOG.md`](docs/COMPLETE_RESEARCH_CATALOG.md)).

---

### Epoch VI · Open-Signal LLM Campaign & Stage 18 `B-Struct` Breakthrough (`2026-12-06 → 12-17`)
> **Core Question**: Under strict zero-leak, byte-identical `POWER_68` controls, and disjoint unseen burst spacings/aliases, what exact architecture allows a real `4B` LLM (`Qwen3.5-4B` BF16) to reliably read and reason over native $U(1)$ electromagnetic coherence?

- **`Stage 13–14` & `V2-A..V2-J` Open-Signal Frontend & Tolerance Automata**: [`research/stage14_open_signal/`](research/stage14_open_signal)
  - `V2-I`: `S_absorb` reparameterization achieved `20/20` escape from saddle collapse;
  - `v2j_c`: four standalone `Init`-only Lean 4.36.0 sharp witness bounds ([`ForkRank.lean`](research/stage14_open_signal/v2j_c_fork_lean_tight/ForkRank.lean) all-orders $\binom{N-m+1}{2}$, [`RingPeriod.lean`](research/stage14_open_signal/v2j_c_ring_period/RingPeriod.lean) 2-color vs $2^{v_2(N)}$ unbounded online gap, [`CacheColors.lean`](research/stage14_open_signal/v2j_c_summary_labels/CacheColors.lean) 3 fixed-quotient vs 2 online separation, [`ProductWord.lean`](research/stage14_open_signal/v2j_c_two_host_witness/ProductWord.lean) sharp $pq$ bound for non-coprime machines).
- **Native I/Q `V37–V50` & `Stage 15–16` Three-Track Real BF16 Campaign**: [`research/emf-v42-v43-codex-dec15/`](research/emf-v42-v43-codex-dec15) · [`research/emf-v44-v50-dec16/`](research/emf-v44-v50-dec16) · [`research/stage15_track_ca/README.md`](research/stage15_track_ca/README.md) · [`research/stage16_three_tracks/README.md`](research/stage16_three_tracks/README.md)
  - A100/L4 BF16 established lossless frontend propagation (`100%` analytic inverse) alongside an honest negative boundary (`0/64`) for frozen-host zero-shot and tokenwise linear bridges across `0.5B / 3B / 4B`;
  - Track 3 deployed the **4-process OS-isolated LV5 benchmark** (`N = 4,000`/regime, 6/6 fault-injection fail-closed checks, reproducing `2b+1` vs `3b` crossover and TOST equivalence at $q = 0.02 / 0.10 / 0.25$).
- **`Stage 17` $2\times 2$ Bottleneck Decoupling (L4 BF16, `8.50 CU`)**: [`research/stage17_route_ab/README.md`](research/stage17_route_ab/README.md)
  - Unlocked 8-layer 3.15M full-attention LoRA on raw I/Q scored `13/64` (`13` both-right vs `11` both-wrong vs `40` unflipped, $p=0.8388$), proving standard gradients do not spontaneously learn cross-burst bilinear inner products $\operatorname{Im}(u^\dagger v)$, while frozen no-think readout over `B0` remained readout-limited.
- **`Stage 18` Pre-Registered Early Stop + `B-Struct + 8L LoRA` Breakthrough (L4 BF16, `5.00 CU`)**: [`research/stage18_operator_host/README.md`](research/stage18_operator_host/README.md) · [`stage18_summary.json`](research/stage18_operator_host/results/colab_bf16/stage18_summary.json)
  - Pre-registered early gates honestly stopped `B-Cont` continuous tokens and `128`-token thinking truncation;
  - Exploratory **Test X** broke through on **`B0`'s prompt-blind structured physical table `B-Struct` + 8-layer 3.15M prefix-latched full-attention LoRA** (`nothink`, `0.15s/query`): fit `16/16`, **unseen dev `16/16` (`96/96` queries)**, **`POWER_68 = 0/16`**, `loss = 0.0001` — promoted as the primary Stage 19 production candidate.

---

### Epoch VII · LV5 Safe Forgetting & Stage 19 Formal/Engineering Closure (`2026-12-17`)
> **Core Question**: Once `B0 + B-Struct LoRA` unlocks single-window $U(1)$ coherence readout, how much must an online agent know about an unknown, drifting physical world to safely forget past observations and audit its own reliability?

- **LV5 Open Cognition Track (13+ Rounds)**: [`research/lv5-open-dec17/README.md`](research/lv5-open-dec17/README.md)
  - Establishes equal-Shannon-information forgetting separations, private randomized calibration-timing breakthroughs, $3$-wise inversive-plane and growing-order $\Theta(q/\log q)$ moment-matched $2^{q+o(q)}$ calibration walls ([`MOMENTS.md`](research/lv5-open-dec17/information/MOMENTS.md)), cross-stage "more accurate experiment strictly worse" composition ([`COMPOSITION.md`](research/lv5-open-dec17/adaptation/COMPOSITION.md)), external metadata accounting ([`METADATA.md`](research/lv5-open-dec17/information/METADATA.md)), correlated fallible-reference `0%` vs `20%` identical-log blind spots ([`FALLIBLE_REFERENCE.md`](research/lv5-open-dec17/adaptation/FALLIBLE_REFERENCE.md)), and the **Hermite-root second-order law for exact finite-marginal synthesis** ([`MARGINALS.md`](research/lv5-open-dec17/intervention/MARGINALS.md): $B_n = nC + r_{\lceil k/2\rceil}\sqrt{n V_{\max}} + o(\sqrt{n})$ with $r_1=0, r_2=1, r_3=\sqrt{3}, r_4=\sqrt{3+\sqrt{6}}$).
- **`Stage 19` LV5-to-EM-FloatFormer Bridge (92 Lean 4.36.0 Theorems + 19/19 Continuous I/Q Gates)**: [`research/stage19_lv5_bridge/README.md`](research/stage19_lv5_bridge/README.md) · **[1-to-1 Prose-to-Lean Traceability Matrix `THEOREM_TRACEABILITY.md`](research/stage19_lv5_bridge/THEOREM_TRACEABILITY.md)**
  - **92 machine-verified Lean 4.36.0 (`mathlib4 @ fc4f59e5`) public theorems** ([Cloud CI Run `50056477520`](https://github.com/20171806011/EM-FloatFormer/actions/runs/50056477520) & [`50057709170`](https://github.com/20171806011/EM-FloatFormer/actions/runs/50057709170) — 5/5 green, `-DwarningAsError=true`, zero `sorry`, strict `{propext, Classical.choice, Quot.sound}`):
    - [`LV5_01_ChannelFactorization.lean`](research/stage19_lv5_bridge/formal/LV5_01_ChannelFactorization.lean) (14 theorems: adaptive multi-channel factorization $R_n(B,r) = \rho_r D_n(B)$, prior-cue breakdown, `B0` $U(1)$ gauge & $k=3$ Bargmann holonomy invariance)
    - [`LV5_02_HermiteMarginalLaw.lean`](research/stage19_lv5_bridge/formal/LV5_02_HermiteMarginalLaw.lean) (39 theorems: Stein identity & all-order Hermite orthogonality, exact largest roots $0 < 1 < \sqrt{3} < \sqrt{3+\sqrt{6}}$, Gauss–Hermite quadrature & halfspace strict positivity, converse witness & $k \le 2$ KL cancellation)
    - [`LV5_03_MomentsAndCalibrationWall.lean`](research/stage19_lv5_bridge/formal/LV5_03_MomentsAndCalibrationWall.lean) (20 theorems: symmetric constant-diagonal projection, deleted-distribution moment repair & $(1+8D)\delta$ TV bound, adaptive $m$-reveal TV coupling wall, exact discrete piecewise-linear Jensen bound $L_a(\mathbb{E}[M]) \le \mathbb{E}[a^M]$, metadata tax & composition counterexample)
    - [`LV5_04_FallibleReferenceAndTimingFlip.lean`](research/stage19_lv5_bridge/formal/LV5_04_FallibleReferenceAndTimingFlip.lean) (19 theorems: `0%..40%` identical-log blind-spot family, locked-context row-space inversion & tight TV amplification, drift-flip trichotomy, dual minimax-optimal private timing & exposed-coin collapse, $\mathcal{F}_{t-1}$-predictable Horvitz–Thompson priced sequential blind audit)
  - **19/19 Pre-Registered Continuous `complex64` `B0` Gates PASSED** ([`stage19_lv5_bridge_report.json`](research/stage19_lv5_bridge/results/stage19_lv5_bridge_report.json)):
    - E1: Equal-SNR (`-12.0 dB`), equal-sample (`512`) drift reversal on prompt-blind `B0` (analytical `0.6784 rad` vs empirical `0.7042 rad`), private randomized timing cutting worst-case error from `23.23%/15.37%` down to `12.30%`, and nonuniform multi-query `B0` reuse cutting joint error by `-2.03 pp`;
    - E2: Production `B-Struct` zero-metadata-leak verifier + `0%` vs `20%` identical-log (`TV = 0.0086`) locked-context separation (Healthy upper bound `2.92%` vs Broken lower bound `16.65%`) + fail-closed priced sequential auditor;
    - E3: `B0` local-$U(1)^3$ Bargmann holonomy invariance (`1.25e-8`), $k=2$-modulus-matched / $k=3$-chirality-opposite twin gap (`2.000`, `POWER_68 = 0.0`), exact rational `BSC(48, 1/4)` witnesses (`-27/2`, `-27/8`), and Stage 19 streaming $k=2 \to k=3$ slot-tax design table.

---

### Epoch VIII · Stage 20–22 Verification, Real-RF Archive Audit, Hybrid-LLM Numerics & P3.7 Closure (`2026-12-18 → 12-21`)
> **Core Question**: Can gauge-equivariant physical operators, exact non-zero-margin statistical gates, machine-checked Lean 4 theorems, and bit-exact IEEE-FP32 GatedDeltaNet training close the multi-hop compositional gap on `Qwen/Qwen3.5-4B` without shortcut leakage or blind-split contamination?

- **Stage 20A/B/C & Cloud Lean 4.36.0 (`Run 50237236911`, `5.68 CU` net)**:
  - Certified `12` new public theorems ([`Stage20_Locked.lean`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage20_rcg_rnd/formal/Stage20_Locked.lean), [`Stage21_LV5.lean`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage20_rcg_rnd/formal/Stage21_LV5.lean)) under strict 3-axiom whitelist (`0` banned tokens).
  - Locked CPU physical operator `F/MF/EM2` ([`stage20_pairformer_cpu`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage20_pairformer_cpu/README.md), `3,456` roots) reached `64/64` across all `54` `(grid, panel)` cells (`p50 = 35.21 ms/page`, tying `SINGER`/`EDGE` and separating cleanly from `RAW`, `LAG1`, `Q4`, `B0_phys` with exact McNemar `p = 1.084e-19` at `g = 4.0`).
- **Stage 21-O Real-RF Offline Archive Audit (`0.0 CU`, `4,019,724,575 B` across 30 SHA-256-verified files)**:
  - Audited ADALM-PLUTO (850 MHz) and CTTC USRP X310 (433/708/2450 MHz) captures ([`stage21_realrf_archive`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage21_realrf_archive/README.md) · [`PAPER_B_MANUSCRIPT.md`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md)) under strict `HISTORICAL_OFFLINE_ARCHIVE` provenance (`prospective shielded OTA capture: PENDING`): CTTC 9-fold LOCO `r` AUROC `0.999171`, `f708_snr10` beat-spur FER AUROC `0.9154` (`+33.42 pp` vs `dd_evm`), Pluto calibrated stress `WILSON_REPLAY` `1.5024 pp` below equal-budget random replay, while Level-2 fail-closed auditing surfaced receiver `dc0` and header-gate amplitude-to-phase leakage.
- **Stage 22 Wave-1..4, `fla#1598` Numerics Fix, `stats_v2` & P3.7 `59/59` Dev-Gate Pass (`research/stage22-option-i-p2-candidate`)**:
  - **Formal Proofs (`Run 50314913121`)**: [`Stage22_CFO_NonDeg.lean`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean) (`5` public theorems + `57` private lemmas, `1,486` LOC) verified CFO gauge non-identifiability, half-window symmetry breaking, and deterministic frontend-to-host error bounds (full portfolio in [`FORMAL_THEOREM_MAP.json`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_evidence/FORMAL_THEOREM_MAP.json)).
  - **Hybrid LLM Kernel Fix (`e24a5389`)**: Identified and bypassed `fla-org/flash-linear-attention#1598` early-layer BF16 gradient corruption on `Qwen/Qwen3.5-4B` (`Layer 3 cos ~ 0.47, rel_l2 ~ 1.21`) by forcing exact IEEE FP32 `torch_chunk_gated_delta_rule` and `TRITON_F32_DEFAULT=ieee` in [`l4_accel_primitives.py`](https://github.com/20171806011/EM-FloatFormer/blob/e24a5389/research/stage22_l4_engine/l4_accel_primitives.py).
  - **Exact Statistical Inversion (`1c35c54d` / `23f935da`)**: Built [`stage22_stats_v2/paired_nonzero_inference.py`](https://github.com/20171806011/EM-FloatFormer/blob/1c35c54d/research/stage22_stats_v2/paired_nonzero_inference.py) (`5,191` LOC) implementing Strassen-coupled interval-certified delta-hull Branch-and-Bound with 50-digit outward-rounded `Decimal` arithmetic and composite-null outer-exclusion in production IUT gates.
  - **P3.7 Grounded Trace Milestone (`29905aab`, 2026-12-21)**: Using opt-in 5-task Option (i) explicit grounded traces (`SIGN`, `AXIS`, `JUMP`, `PHASE`, `SEL`) in [`option_i_trace_s22a_v2.py`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_host_1a_v2/option_i_trace_s22a_v2.py) with BPE cross-group merge guard (`159dd7ef`), `ckpt_s96` passed **`59/59` dev-gate checks** ([`p3_7_horizon_continue_audit_summary.json`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_host_1a_v2/evidence_option_i_p2/p3_7_horizon_continue_audit_summary.json): `79/80` pages, `39/40` paired roots, `0/N` on `POWER_68`/`NULL_68`). Explicitly scoped as a **single-seed, single-domain dev screening pass** — multi-seed confirmation and sealed blind splits (`HOLD_Q4/Q5/E1/BLIND`) remain locked pending P4.0.

---

### Epoch IX · Stage 23–26 Zero-Shot Real-SDR Transfer, Dot #91–#94 Math Proofs, `v2.0` GA 100% Sweep & `v3.0` GA Universal Multi-Protocol Kernel (`2026-12-22 → 12-25`)
> **Core Question**: Do synthetic physics-grounded traces transfer zero-shot onto real hardware SDR captures with honest noise abstention, AND can we eliminate ASCII tables altogether by surgically modifying `Qwen/Qwen3.5-4B`'s native Layer 0 Gated DeltaNet kernel while keeping pure-text behavior bit-exact (`0.0`)?

- **Stage 23A-v3 · Zero-Shot Real-Hardware SDR Transfer (`140/140 = 100%`)**:
  - Trained strictly on synthetic baseband physics traces (0 real SDR captures in training) on real `Qwen/Qwen3.5-4B` BF16; generalized **`140/140 (100.0%)` zero-shot** across held-out real hardware SDR captures (**CTTC USRP X310** 433/708/2450 MHz × 0/10/20 dB, **ADALM-Pluto**, **SDR-OFDM**) with bit-exact pure-text bypass (`byte_equal = True, 0.0`).
- **Stage 24A / 24A-v2 · Native Operator Litmus Test & Forensic Autopsy**:
  - Tested modifying `Qwen/Qwen3.5-4B`'s Layer 0 Gated DeltaNet directly on raw 256-patch complex IQ; initial 2-arm L4 litmus test stalled at `42.19%` (`L31` constant `'B'` collapse).
  - Forensic layer-by-layer probing proved `L0` itself already achieved **`95%` (`TASK_A`), `100%` (`TASK_B_SIGN`), `100%` (`TASK_B_QUAD`)**, isolating the four exact root causes of downstream collapse: (1) randomized `A/B` OptionOrder XOR zero-gradient barren plateau, (2) Step-8 format-prior collapse (`1,440×` drop in `gn_ab`), (3) `L0` signal features unable to reach late query suffix tokens across frozen layers, and (4) 32-bin phase aliasing across 128-patch silent gaps.
- **Stage 24B (`H_V2B`) · Track 1 Native Continuous-IQ Kernel Breakthrough (`379/384 = 98.70%`, ZERO ASCII Tables)**:
  - Replaced `Qwen/Qwen3.5-4B` Layer 0 GDN with a **Hermitian-Resonant + Differentiable Cross-Gap Vernier GDN** paired with a **Conditional `{23,27,31}` Skip Bridge** (`8,875,833` params, `35.52 MB` safetensors; auxiliary warmup head completely discarded at inference).
  - Real `Qwen/Qwen3.5-4B` BF16 L4 GPU evaluation on 384 held-out raw complex-IQ pages (strict free generation, **zero ASCII tables**): **Overall `379/384 (98.70%)`**, `TASK_A_CFO_SIGN = 64/64 (100%)`, `TASK_B_CFO_SIGN = 128/128 (100%)` (including **`-5.0 dB = 76/76 (100%)`**), `TASK_B_CFO_QUAD = 95/96 (98.96%)`, `TASK_C_GAP_PHASE = 92/96 (95.83%)`, Unseen CFO Band extrapolation **`137/139 (98.56%)`**, and pure-text **`byte_equal = True (max_abs_diff = 0.0)`**.
- **Production Release · [`20171806011/Qwen3.5-4B-EM`](https://github.com/20171806011/Qwen3.5-4B-EM) (`v1.0` & `v2.0-native-preview`, Apache-2.0)**:
  - **Track 2 Flagship `v1.0`** ([GitHub Release](https://github.com/20171806011/Qwen3.5-4B-EM/releases/tag/v1.0) · [ModelScope](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v1.0), `19.54 MB` `em_adapter.safetensors`): Unified Physics Operator Frontend v2 (`.npy` / `.cf32` / `.sc16` / SigMF) + Prefix-Latched 8L Conditional LoRA passes all **4 Real-GPU BF16 Release Gates** — Gate 1 Pure-Text **`byte_equal = True (0.0)`**, Gate 2 Zero-Shot Real Hardware SDR **`69/70 (98.57%)` paired answerable** + **`69/70 (98.57%)` exact uninformative `ABSTAIN`** (`1.43%` hallucination, `+21.4 pp` over Stage 23A-v3), Gate 3 Coherent CFO & Cross-Gap **`383/384 (99.74%)`**, Gate 4 Bilingual ZH/EN Open RF Diagnosis + JSON Telemetry **`64/64 (100.0%)`**.
  - **Track 1 Native Preview `v2.0-native-preview`** ([GitHub Release](https://github.com/20171806011/Qwen3.5-4B-EM/releases/tag/v2.0-native-preview) · [ModelScope](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v2.0-native-preview), `35.52 MB` `em_native_v2_kernel.safetensors`): Full Stage 24B modified `Qwen3.5` L0 GDN + `{23,27,31}` bridge weights and source code.
- **Dot #91 Four-Pillar Proofs & Stage 25 3-Generation Controlled Ablation $\to$ `Qwen3.5-4B-EM v2.0` GA (`666/666 = 100.00%`, 2026-12-24)**:
  - **Four-Pillar Mathematical Archive ([`research/dot91_four_pillar_math_proofs/`](research/dot91_four_pillar_math_proofs/README.md))**: Established (A) the tight 2D SPD rotation-decay bound + 3D counterexample + $\mathbb{R}_+\times\mathrm{HW}$ complex lift; (B) $S_4$ $\Lambda^2\mathbb{R}^4 = 3\oplus 3'$ explicit decomposition (`144/144` exact) + PSD Gram orbit collision + isolated continuous slot tokenization; (C) rectangular composite complex Stiefel theorem (`NestedComplexStiefelPair` + Wen–Yin low-rank Cayley) + PCGrad failure counterexample vs Simplex MGDA QP; and (D) non-existence of universal $\alpha(\kappa,H_{\mathrm{ref}})$ + exact rational `BSC(n=12288)` $k=4$ refutation proving the true Hermite index $j=\lceil k/2\rceil$ (`verify_dot91_math_cpu.py`, 5/5 CPU verified).
  - **Controlled 3-Gen Native Ablation ([`research/stage25_v21_v22_native_ablation/`](research/stage25_v21_v22_native_ablation/README.md))**: On real `Qwen/Qwen3.5-4B` BF16 (`NVIDIA L4`, exact same 666-page 4-Gate suite, ZERO ASCII tables, ZERO aux heads, ZERO real SDR in training): Gen 1 single-vector broadcast (`4.29%` paired, `64.29%` abstain, Stiefel drift `8.98e-2`) $\to$ Gen 2 `v2.1` 14-slot unanchored + frozen Stiefel (`4.00e-7` zero drift, `100%` Gate 2B/3/4/JUMP, `30%` paired due to unanchored 6-edge addressing) $\to$ **Gen 3 `v2.2` (`Qwen3.5-4B-EM v2.0` GA, `29.18 MiB` / `30.59 MB`, `7.64M` params)** with **20 key-anchored continuous slots** and **12 exact-conjugation directed edges on the unit circle** — sweeping **`100.00% (666/666)`** in pure `free_gen` (**Gate 1 `0.0`**, **Gate 2A `70/70` paired & `70/70` full trace** across USRP X310/Pluto/OFDM, **Gate 2B `70/70` exact abstain / `0` hallucinations**, **Gate 3 `384/384`**, **Gate 4 `64/64`**). Live on **[GitHub Release `v2.0`](https://github.com/20171806011/Qwen3.5-4B-EM/releases/tag/v2.0)** and **[ModelScope `Z20171806011/Qwen3.5-4B-EM-v2.0`](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v2.0)**.
- **Stage 26 `Qwen3.5-4B-EM v3.0` GA (29-Slot Universal Kernel) & Dot #92/#93/#94 Proofs (`2026-12-25`)**:
  - **Stage 26 Universal Kernel ([`research/stage26_v30_universal_native_em/`](research/stage26_v30_universal_native_em/README.md))**: Expands Layer 0 to **29 key-anchored continuous slots** (`36.01 MiB` / `37.76 MB`, `9,432,351` params/buffers, ZERO ASCII tables, ZERO aux heads) adding 24-d `U_GATE` + frozen zero-leakage Shrinkage Mahalanobis OOD + 6-family universal physical invariants + wideband `N=16,384` 4-ROI sensing and active-window burst selection. Retains **`100.00% (666/666)`** across Gates 1–4 while lifting 8-protocol raw-IQ E2E to **`97.92% (47/48)`**, wideband multi-ROI to **`81.25% (13/16)`** (**`16/16`** exact count), unseen synthetic OOD to **`66.67% (8/12)`**, 7-field RF JSON to **`81.25% (13/16)`**, capture-disjoint real wild RF (41 unseen captures / 81 windows, 18 protocols) to **`95.06%`** `INFO_OK` / **`48.05%`** protocol / **`62.34%`** mod-family, and zero-shot unseen real wild OOD (7 unseen protocols / 19 windows) to **`78.95% (15/19)`**. Live on **[GitHub Release `v3.0`](https://github.com/20171806011/Qwen3.5-4B-EM/releases/tag/v3.0)** and **[ModelScope `Z20171806011/Qwen3.5-4B-EM-v3.0`](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v3.0)**.
  - **Dot #92/#93/#94 Mathematical Archive ([`research/dot92_dot93_dot94_v30_v40_math_proofs/`](research/dot92_dot93_dot94_v30_v40_math_proofs/README.md))**: Complete independent mathematical foundations for `v3.0 GA` (multi-res CFAR, finite-sample cumulant MSE, blind 1-SPS/CPM boundaries) and `v4.0` (EM-L3/L4) across five pillars: contractive $O(N)$ streaming complex GDN, 16-point 6th-order overlap moment-collision boundary (`2.18e-15`), hardware band-limiting ($1/K, 1/K^2$) & 8-bit quantization Stirling ($T_2=2, T_4=26, T_6=1082$) cumulant deconfounding, hierarchical Mondrian finite-sample ranks ($m \ge 19 / 59$), and Softmax slot-separation & Welch capacity bounds.

---

## 4. Papers and PDFs (Click to Read)

| Paper Suite / Standalone Manuscript | Core Topic | Entry & PDFs |
|---|---|---|
| **Payload-Aided Channel Reconstruction** | Unknown-payload covariance reconstruction & phase-consistent codeword assimilation (20-page paper) | [README](papers/payload_reconstruction_phase_consistent_assimilation/README.md) · [PDF](papers/payload_reconstruction_phase_consistent_assimilation/EM_FloatFormer_Manuscript.pdf) |
| **Decision-Relevant Memory for Receivers** | Decision loss, shared phase reference & observation order before query revelation (English & Chinese) | [README](papers/decision_relevant_memory/README.md) · [English PDF](papers/decision_relevant_memory/paper.pdf) · [Chinese PDF](papers/decision_relevant_memory/paper_zh.pdf) |
| **How Much Memory Does a Continuum of Queries Require?** | Exact transition from 2 endpoints to uniform query grids and the continuum | [README](papers/finite_continuum_memory/README.md) · [PDF](papers/finite_continuum_memory/paper.pdf) |
| **Retention vs. Recomputation (Reversible Clock)** | Reversible-clock retention and recomputation frontier (published on Zenodo, 2026-12-16) | [PDF](papers/reversible-clock/retention-recomputation.pdf) · [Source](research/reversible-clock) |
| **Seven Revised Zenodo Preprints (`2026-12-22`, 180 pp, Live DOIs)** | LV5 `01–05` (Calibration Timing, Causal Erasure Recorders, Coherent Aperture, Archive Certificates, R201 Noisy Law Acquisition) + R304 `06–07` (Adaptive Double-Read Pairing Frontier $\Gamma_2=\gamma_*$ & Second-Order Asymptotics) | [Index & DOIs](papers/zenodo-20261222/README.md) · [01](https://doi.org/10.5281/zenodo.25519844) · [02](https://doi.org/10.5281/zenodo.25520026) · [03](https://doi.org/10.5281/zenodo.25520077) · [04](https://doi.org/10.5281/zenodo.25520112) · [05](https://doi.org/10.5281/zenodo.25520136) · [06](https://doi.org/10.5281/zenodo.25520013) · [07](https://doi.org/10.5281/zenodo.25519897) |
| **LV5 R1–R303 + R201-Persistent English Monographs (`2026-12-18`, 139 pp)** | Five standalone PDF + LaTeX + Markdown monographs with 41 zero-`sorry` Lean 4 files & Cloud CI | [Overview](papers/lv5-dec18/README.md) · [00-Overview PDF](papers/lv5-dec18/00-overview.pdf) · [01](papers/lv5-dec18/01-calibration-timing-and-credit-accounting.pdf) · [02](papers/lv5-dec18/02-causal-erasure-recorders-and-support-complexity.pdf) · [03](papers/lv5-dec18/03-coherent-aperture-and-harmonic-archives.pdf) · [04](papers/lv5-dec18/04-archive-certificates-coupled-destructive-frontiers.pdf) · [05](papers/lv5-dec18/05-amortized-noisy-law-acquisition.pdf) |
| **Stage 22 Paper A (Theory) & Paper B (Real-Hardware Archive)** | Formal obstruction + LV5 bridge theory (Paper A) and 4.02 GB ADALM-Pluto / USRP X310 offline replay & Stage 20C CPU operator benchmark (Paper B) | [Omnibus Index](publication/stage22_omnibus/OMNIBUS_INDEX.md) · [Paper A](publication/stage22_paper_a_theory/README.md) · [Paper B](publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md) |
| **LV5 Causal Memory Five-Paper Series (`01–05`)** | Beyond predictive rank, destructive reads, freshness budget reversals, causal cuts, safe revision | [Overview](papers/lv5-dec13/README.md) · [01](papers/lv5-dec13/01-online-memory.md) · [02](papers/lv5-dec13/02-active-evidence.md) · [03](papers/lv5-dec13/03-freshness-budgets.md) · [04](papers/lv5-dec13/04-causal-composition.md) · [05](papers/lv5-dec13/05-safe-revision.md) |
| **Technical PDF Reports** | Scalar content addressing & posterior fusion | [`EM_FloatFormer_Content_Addressing.pdf`](research/content_addressing_scalar/EM_FloatFormer_Content_Addressing.pdf) · [`posterior_fusion/REPORT.pdf`](research/posterior_fusion/REPORT.pdf) |

---

## 5. Lean 4 Formalization & Cloud CI Matrix (`3,253` `.lean` Files on `main`)

Flagship **Lean 4.36.0 (`mathlib4 @ fc4f59e5`)** kernel-verified suites (zero `sorry`, zero `admit`, zero `native_decide`, strict `{propext, Classical.choice, Quot.sound}`):

| Formalization Suite | Location on `main` | Scale / Theorems | Cloud CI Workflow |
|---|---|---:|---|
| **Stage 19 LV5 Bridge (`LV5_01..04`)** | [`research/stage19_lv5_bridge/formal/`](research/stage19_lv5_bridge/formal) | 4 modules · **92 public theorems** | [`.github/workflows/stage19-lv5-bridge-lean.yml`](.github/workflows/stage19-lv5-bridge-lean.yml) |
| **Stage 12 LLM Obstructions (`C1–C5`)** | [`research/stage12_math/formal/`](research/stage12_math/formal) | 5 modules · `13,259` lines · **139 theorems** | [`.github/workflows/stage12-math-lean.yml`](.github/workflows/stage12-math-lean.yml) |
| **Stage 8 Pure-Math Frontier (`M1–M9`)** | [`research/stage8_math_optimal/lean4/Stage8Math/`](research/stage8_math_optimal/lean4/Stage8Math) | 5 modules · `6,848` lines · **117 root theorems** | `dec03-{m2,m3,m5..m9}-lean-ci.yml` |
| **Stage 14 `v2j_c` Tolerance Automata** | [`research/stage14_open_signal/`](research/stage14_open_signal) (`v2j_c_*`) | 6 modules · pure `Init` (zero Mathlib) | Standalone `verify.sh --fresh` |
| **Stage 7 Feedback & Universal Toolkit** | [`research/stage7_feedback_weighting/`](research/stage7_feedback_weighting) · [`research/universal_math_toolkit/`](research/universal_math_toolkit) | Measure-theoretic Gaussian / water-filling / quadratic flux | [`lean-and-audit.yml`](.github/workflows/lean-and-audit.yml) |
| **Stage 10 Observation-to-Operator** | [`research/stage10/formal/`](research/stage10/formal) · [`research/observation_to_operator/formal/`](research/observation_to_operator/formal) | `Stage10TheoremSuite.lean` & routing proofs | [`stage10-lean-and-audit.yml`](.github/workflows/stage10-lean-and-audit.yml) |
| **LV5 R1–R303 + R201 & R304 Suites (Dec 18–22)** | [`research/lv5-open-dec17/`](research/lv5-open-dec17) · [`research/lv5-r304-adaptive-double-read/lean4/`](research/lv5-r304-adaptive-double-read/lean4) · [`PublicationChecks.lean`](papers/zenodo-20261222/checks/PublicationChecks.lean) | **41+ zero-`sorry` Lean 4 files** (`162` R201 thms + R304 cert bridge + 11 pub checks) | [`lv5-dec18-lean-and-audit.yml`](.github/workflows/lv5-dec18-lean-and-audit.yml) · [`r304-lean-and-audit.yml`](.github/workflows/r304-lean-and-audit.yml) (Run `50989024963`) |
| **Stage 20–22 Locked Portfolio (Epoch VIII)** | [`Stage20_Locked.lean`](research/stage20_rcg_rnd/formal/Stage20_Locked.lean) · [`Stage21_LV5.lean`](research/stage20_rcg_rnd/formal/Stage21_LV5.lean) · [`Stage22_CFO_NonDeg.lean`](research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean) | **17 new public theorems** (`5,000+` LOC, `VERIFIED_IN_CLOUD_CI`) | [`stage20-21-lean.yml`](.github/workflows/stage20-21-lean.yml) · [`stage22-cfo-nondeg-lean.yml`](.github/workflows/stage22-cfo-nondeg-lean.yml) |

---

## 5B. Complete Repository & Research Directory Map

Visitors can navigate the entire program across **this research archive (`EM-FloatFormer`)** and its **companion standalone production release (`Qwen3.5-4B-EM`)**:

```text
EM-FloatFormer/  (main: 100% unified — 951/951 branches, 0 unmerged, 18,942 files)
├── README.md                                # Master roadmap, dual-track architecture & Epoch I-IX summary
├── docs/
│   ├── COMPLETE_RESEARCH_CATALOG.md         # Master index of 697 cataloged modules (743 total `research/` directories on `main`, Epochs I-IX)
│   ├── BRANCH_INTEGRATION_MANIFEST.json     # Exact SHA provenance of integrated branches (697 pre-Epoch VIII + 256 Epoch VIII-IX; 951 total remote branches)
│   ├── RESEARCH_PROGRESS.md                 # Chronological engineering & GPU audit log
│   ├── LONG_TERM_RESEARCH_PLAN.md           # Six-phase foundational roadmap
│   ├── MULTIMODAL_INTEGRATION_PLAN.md       # 3B-27B LLM multimodal host integration design
│   ├── ci_certs/ · forensics/ · plans/ · reports/
├── papers/                                  # 7 paper suites (31 PDFs + TeX + Lean/Markdown)
│   ├── zenodo-20261222/                     # 7 revised Zenodo preprints with live DOIs (180 pp, LV5 01-05 + R304 I-II)
│   ├── lv5-dec18/                           # 5 standalone LV5 R1-R303 + R201 English monographs (139 pp + overview)
│   ├── payload_reconstruction_phase_consistent_assimilation/
│   ├── decision_relevant_memory/            # EN & ZH PDFs
│   ├── finite_continuum_memory/             # 7/8 vs 1 jump paper
│   ├── reversible-clock/                    # Zenodo preprint (published 2026-12-16)
│   └── lv5-dec13/                           # 5-paper LV5 Causal Memory series (01-05)
├── p1*_results/ .. p12/ & P1*_REPORT.md .. P3C_REPORT.md
│                                            # Epoch I foundational OFDM/QPSK receiver studies & audits
├── research/                                # ALL 743 modules directly on main (Epochs I-IX)
│   ├── realdata_{pluto_qpsk,cttc_qpsk,sdr_ofdm,ofdm_stress_and_theory}/  # Real SDR archives (Epoch I)
│   ├── late_query_cache/ · stage3..7*/ · universal_math_toolkit/         # Late-query & Lean4 (Epoch II)
│   ├── stage8_math_optimal/ · m2_m3_*/ · dec02..08*/                     # M1-M9 frontier (Epoch III)
│   ├── stage9..12*/                                                      # LLM geometry & C1-C5 (Epoch IV)
│   ├── causal-*/ · dec09..10*/ · lv5-*-dec14/ · reversible-clock/        # LV5 causal memory (Epoch V)
│   ├── stage13..18*/ · emf-v42..v50*/                                    # Open-signal LLM & Test X (Epoch VI)
│   ├── lv5-open-dec17/ · lv5-r304-adaptive-double-read/                  # LV5 R1-R304 & Gamma_2=gamma_* proof (Epochs VII-VIII)
│   ├── stage19_{lv5_bridge,routec_bcont}/                                # 92 Lean 4.36 thms & 19/19 B0 gates (Epoch VII)
│   ├── stage20_{rcg_rnd,pairformer_cpu}/ · stage21_realrf_archive/       # 12 Lean4 thms, 64/64 CPU, 4.02 GB RF (Epoch VIII)
│   ├── stage22_{l4_engine,host_1a_v2,phys_1b,stats_v2,evidence}/         # fla#1598 fix, stats v2, P3.7 59/59 (Epoch VIII)
│   ├── stage23_{abstain_realrf,biprefix_study}/ · stage24_em_native_gdn/ # 100% Real-SDR & 98.70% Native GDN (Epoch IX)
│   ├── dot91_four_pillar_math_proofs/ · stage25_v21_v22_native_ablation/ # Dot #91 Proofs & v2.0 GA 100% 3-Gen Ablation (Epoch IX)
│   └── dot92_dot93_dot94_v30_v40_math_proofs/ · stage26_v30_universal_native_em/ # Dot #92-#94 Proofs & v3.0 GA 29-Slot Universal Kernel (Epoch IX)
├── publication/                             # 12 Stage 22 canonical paper, figures & audit suites directly on main
├── scripts/ · tests/ · .github/workflows/   # Automated Cloud Lean 4.36.0 & integrity CI pipelines
└── [Companion Production Repository — Epoch IX]:
    └── https://github.com/20171806011/Qwen3.5-4B-EM
        ├── qwen35_em/                       # Installable Python SDK (`qwen35-em==3.0.0`, Tracks 1 & 2)
        ├── [Release v3.0 / ModelScope]      # Track 1 v3.0 GA (`em_native_v3_ga.safetensors`, 36.01 MiB / 37.76 MB; gitignored in repo)
        ├── [Release v2.0 / ModelScope]      # Track 1 v2.0 GA (`em_native_v2_ga.safetensors`, 29.18 MiB / 30.59 MB; gitignored in repo)
        ├── hf_release_v1_0/                 # Track 2 Flagship (18.64 MiB / 19.54 MB safetensors, 4-Gate BF16 verified)
        └── hf_release_v2_0_native_preview/  # Track 1 Stage 24B preview (33.88 MiB / 35.52 MB, ZERO ASCII tables)
```

---

## 6. Reader Entry Points by Background

- **ML / RF Engineers & End Users (Want Downloadable Models First)**: Go straight to **[`20171806011/Qwen3.5-4B-EM`](https://github.com/20171806011/Qwen3.5-4B-EM)** (or **ModelScope** [`v3.0` GA](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v3.0) / [`v2.0` GA](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v2.0) / [`v1.0`](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v1.0) / [`v2.0-native-preview`](https://modelscope.cn/models/Z20171806011/Qwen3.5-4B-EM-v2.0-native-preview)), then trace back through [Epoch IX](#epoch-ix--stage-2326-zero-shot-real-sdr-transfer-dot-9194-math-proofs-v20-ga-100-sweep--v30-ga-universal-multi-protocol-kernel-2026-12-22--12-25), [Epoch VIII `fla#1598` & P3.7](#epoch-viii--stage-2022-verification-real-rf-archive-audit-hybrid-llm-numerics--p37-closure-2026-12-18--12-21), [Stage 18 `B-Struct + 8L LoRA`](research/stage18_operator_host/README.md), and `P1–P12` + Pluto/CTTC SDR captures.
- **Information Theory / Learning Theory / TCS Researchers**: Start with [`papers/lv5-dec13/`](papers/lv5-dec13/README.md), [`papers/finite_continuum_memory/`](papers/finite_continuum_memory/README.md), [`research/lv5-open-dec17/`](research/lv5-open-dec17/README.md) (especially `MARGINALS.md` and `MOMENTS.md`), and [`research/stage8_math_optimal/REPORT.md`](research/stage8_math_optimal/REPORT.md).
- **Formal Verification / Lean 4 Specialists**: Start with [`FORMAL_THEOREM_MAP.json`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_evidence/FORMAL_THEOREM_MAP.json), [`research/stage19_lv5_bridge/THEOREM_TRACEABILITY.md`](research/stage19_lv5_bridge/THEOREM_TRACEABILITY.md) (exact prose $\leftrightarrow$ Lean 4 mapping), [`research/stage12_math/formal/`](research/stage12_math/formal), and [`research/stage8_math_optimal/lean4/Stage8Math/`](research/stage8_math_optimal/lean4/Stage8Math).
- **Complete Archive Browsing**: Inspect the master **[`docs/COMPLETE_RESEARCH_CATALOG.md`](docs/COMPLETE_RESEARCH_CATALOG.md)** (Epochs I–IX, 697 cataloged of 743 `research/` directories & 951 integrated branches) and **[`docs/BRANCH_INTEGRATION_MANIFEST.json`](docs/BRANCH_INTEGRATION_MANIFEST.json)** (exact SHA provenance of 697 base + 256 Epoch VIII–IX integrated branches).

---

## 7. Quick Reproduction (CPU-Ready)

```bash
# 1. Stage 19 LV5-to-EM-FloatFormer continuous complex64 I/Q + B0 bridge (6 pytest + 19/19 gates)
PYTHONPATH=. python -B -m pytest research/stage19_lv5_bridge/tests/test_stage19_lv5_bridge.py -v
PYTHONPATH=. python -B research/stage19_lv5_bridge/run_stage19_lv5_bridge.py

# 2. Stage 19 92-theorem Lean 4.36.0 static & axiom audit
python -B scripts/ci/stage19_lv5_lean_audit.py --static-only

# 3. Foundational P1-P3 OFDM/QPSK receiver integrity and smoke tests
python -m unittest test_p2_integrity test_p1d_invariants test_p1e_integrity -v
python p2_run.py --mode smoke
```

> All original `P1–P3` reports, protocols, and audit files remain preserved untouched at the repository root (`P1B_REPORT.md` – `P3C_REPORT.md`, `P2_FINAL_AUDIT.md`, `P3_A_MECHANISM_REPORT.md`, etc.).
