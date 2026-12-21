# EM-FloatFormer — From Physics-Native Electromagnetic Receivers to Resource-Bounded Causal Memory & Formal Lean 4 Verification

## At a Glance — Key Verified Engineering & Research Highlights (Through Dec 2026)

| Pillar | Headline Verified Result | Primary Artifacts & Audit Trail |
|---|---|---|
| **1. Hybrid LLM Numerics & Zero-Degradation Multimodal LoRA** | On real **`Qwen/Qwen3.5-4B`** (24 GatedDeltaNet + 8 Full-Attn layers), isolated & bypassed upstream **`fla#1598`** early-layer BF16 gradient corruption (`Layer 3 cos ~ 0.47, rel_l2 ~ 1.21`) via exact IEEE FP32 `torch_chunk_gated_delta_rule` + `TRITON_F32_DEFAULT=ieee`; engineered **Prefix-Latched 8L LoRA** (`3.15M` params) with **bit-exact `0.0` pure-text bypass** even under deceptive `<iq_signal>` prompts, immutable 64-tensor hybrid `KV + DeltaNet` cache fork, lossless `352 -> 63` token (`5.59×`) BPE-safe compression, and **`59/59` dev-gate pass** (`79/80` pages, `39/40` paired roots) on Stage 22 P3.7 *(single-seed dev screening; blind splits remain sealed)*. | [`l4_accel_primitives.py`](https://github.com/20171806011/EM-FloatFormer/blob/e24a5389/research/stage22_l4_engine/l4_accel_primitives.py) (`e24a5389`) · [`option_i_trace_s22a_v2.py`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_host_1a_v2/option_i_trace_s22a_v2.py) · [`p3_7_horizon_continue_audit_summary.json`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_host_1a_v2/evidence_option_i_p2/p3_7_horizon_continue_audit_summary.json) (`29905aab`) |
| **2. Machine-Checked Lean 4.36.0 & Exact Anti-Shortcut Statistics** | **3,211 `.lean` files** across the unified repository, including the Stage 22 canonical formal portfolio (`28` unique files · `29,647` unique LOC · `495` unique public declarations · **`177` public theorems `VERIFIED_IN_CLOUD_CI`** under `-DwarningAsError=true` and strict `{propext, Classical.choice, Quot.sound}` whitelist, **`0` `sorry`/`axiom`/`bv_decide`**). Paired with a **5,191-LOC exact inference engine** implementing **Strassen-coupled interval-certified delta-hull Branch-and-Bound** (50-digit outward-rounded `Decimal`), Tango constrained MLE, and exact rational `30`-slot Bonferroni/McNemar gates. | [`FORMAL_THEOREM_MAP.json`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_evidence/FORMAL_THEOREM_MAP.json) · [`paired_nonzero_inference.py`](https://github.com/20171806011/EM-FloatFormer/blob/1c35c54d/research/stage22_stats_v2/paired_nonzero_inference.py) (`1c35c54d`) · [`Stage20_Locked.lean`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage20_rcg_rnd/formal/Stage20_Locked.lean) · [`Stage22_CFO_NonDeg.lean`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean) |
| **3. Gauge-Equivariant RF Operators & Real-Hardware SDR Audits** | Prompt-blind $U(1)/C_4$ gauge-equivariant coherent operator (`F/MF/EM2` with matched-filter CFO derotation & triangle Wilson loops $W_{ijk}=U_{ij}U_{jk}U_{ki}$) achieves **`64/64` across all 54 `(grid, panel)` cells and 18 counterfactuals** at **`35.21 ms/page`** single-thread CPU (`g in [0, 4]` rad CFO, `0/64` on `POWER`/`NULL` controls). Audited on **`4.02 GB` (`449,680,104` complex entries)** of verified offline **ADALM-PLUTO & CTTC USRP X310** archives: CTTC 9-fold LOCO AUROC **`0.999171`**, beat-spur FER AUROC **`0.9154`** (**`+33.42 pp`** over `dd_evm`), Pluto stress `WILSON_REPLAY` **`-1.5024 pp`** SER vs matched-budget random replay *(strictly scoped as offline archive replay; prospective shielded OTA capture marked `PENDING`)*. | [`stage20_pairformer_cpu`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage20_pairformer_cpu/README.md) · [`stage21_realrf_archive`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage21_realrf_archive/README.md) · [`PAPER_B_MANUSCRIPT.md`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md) |
| **4. Online Memory & Safe Revision Theory (5 Zenodo Preprints)** | Five commit-pinned mathematical monographs establishing exact finite-state recursive memory widths beyond predictive rank ($\lfloor T/2 \rfloor + 2$ vs `2` for rank-2 processes), destructive-read evidence costs (`125` vs counting bound `14`), freshness-budget reversals, causal cut sufficiency, and the universal peak-rate law ($T / \log_A T$) for zero-harm online revision (*"The Price of Never Writing a Wrong Bit"*). | [`papers/lv5-dec13/`](papers/lv5-dec13/README.md) (`a603b948`) · [`papers/reversible-clock/`](papers/reversible-clock/retention-recomputation.pdf) (`ccd53774`) |

> **Zero-Premature-Claim Governance**: Every headline number above is bound by SHA-256 to a single canonical ledger ([`evidence.jsonl`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_evidence/evidence.jsonl)) and downgrade registry ([`CLAIM_LEDGER.md`](https://github.com/20171806011/EM-FloatFormer/blob/29905aab/research/stage22_evidence/CLAIM_LEDGER.md)). Sealed blind splits (`blind64`) remain cryptographically untouched (`SEALED_UNTOUCHED`); negative controls (`POWER_68 = 0/N`, `NULL_68 = 0/N`) and honest early-stop failures are published alongside passing results.

> **Repository Unification on `main` & Active Epoch VIII Branch**: Every paper, Lean 4 formalization, continuous complex-baseband I/Q experiment, real-hardware SDR benchmark, and LLM host diagnostic from the **697 prior research branches** (Epochs I–VII) was **losslessly integrated onto `main`** (**16,414 files · 697 `research/` modules · 5 paper suites / 16 PDFs · 3,211 `.lean` formalization files · 17 CI workflows**), while **active Epoch VIII (Stage 20–22) development** continues on `research/stage22-option-i-p2-candidate` with all Stage 20–22 artifacts pinned via immutable commit SHA links above and in Epoch VIII.

> **Research Scope & Scientific Integrity Notice**
> This repository is an open scientific benchmark and formal theory program covering **receive-only synthetic and public civilian QPSK/OFDM/SDR baseband processing, pretrained LLM physical-interface diagnostics, finite-resource information theory, and Lean 4 kernel verification**. It contains **no radar, electronic-warfare logic, jamming, transmitting hardware control, or private communications traffic**. We publish **negative findings, early-stop gates, and counterexamples on equal footing with positive breakthroughs** — in this program, nearly every genuine architectural advance was forced directly out of an honest negative boundary from the preceding stage.

---

## Quick Navigation

| Destination | Direct Links (All on `main`) |
|---|---|
| **Master Research Graph (Below)** | [Dependency & Feedback Graph](#1-panoramic-research-roadmap-how-the-program-evolved-and-interlocks) · [How Everything Connects](#2-how-different-results-connect-and-reinforce-each-other) · [Eight Research Epochs](#3-the-eight-research-epochs-causal-progression) |
| **Papers & PDFs (5 Suites · 16 PDFs)** | [Papers Table](#4-papers-and-pdfs-click-to-read) · [`papers/lv5-dec13/`](papers/lv5-dec13/README.md) · [`papers/reversible-clock/`](papers/reversible-clock/retention-recomputation.pdf) · [`papers/finite_continuum_memory/`](papers/finite_continuum_memory/README.md) · [`papers/decision_relevant_memory/`](papers/decision_relevant_memory/README.md) · [`papers/payload_reconstruction_phase_consistent_assimilation/`](papers/payload_reconstruction_phase_consistent_assimilation/README.md) |
| **Latest Breakthroughs (Stage 18–19 on `main` · Epoch VIII Stage 20–22)** | [Stage 18 `B-Struct + 8L LoRA` 16/16](research/stage18_operator_host/README.md) · [Stage 19 LV5 Bridge: 92 Lean 4.36.0 Theorems & 19/19 I/Q Gates](research/stage19_lv5_bridge/README.md) · [1-to-1 Prose-to-Lean Traceability Matrix](research/stage19_lv5_bridge/THEOREM_TRACEABILITY.md) · [Epoch VIII Stage 20–22 Highlights (`fla#1598`, P3.7 `59/59`, Real-RF & Lean 4)](#epoch-viii--stage-2022-verification-real-rf-archive-audit-hybrid-llm-numerics--p37-closure-2026-12-18--12-21) |
| **LV5 Open Cognition Track (13+ Rounds)** | [`research/lv5-open-dec17/README.md`](research/lv5-open-dec17/README.md) · [Hermite-Root Second-Order Law `MARGINALS.md`](research/lv5-open-dec17/intervention/MARGINALS.md) · [Moment Indistinguishability & Calibration Wall `MOMENTS.md`](research/lv5-open-dec17/information/MOMENTS.md) · [Correlated Fallible Reference `FALLIBLE_REFERENCE.md`](research/lv5-open-dec17/adaptation/FALLIBLE_REFERENCE.md) |
| **Full 697-Directory Archive & Logs** | [Complete 697-Module Catalog](docs/COMPLETE_RESEARCH_CATALOG.md) · [Machine-Readable Integration Manifest](docs/BRANCH_INTEGRATION_MANIFEST.json) · [Research Progress Log](docs/RESEARCH_PROGRESS.md) · [Long-Term Research Plan](docs/LONG_TERM_RESEARCH_PLAN.md) · [Reports & Forensics Index](docs/reports/INDEX.md) |

---

## 1. Panoramic Research Roadmap: How the Program Evolved and Interlocks

EM-FloatFormer is not a disconnected collection of papers or an open-problem benchmark sweep. It is a single continuous closed loop — **physical engineering bottleneck $\rightarrow$ native mathematical formulation $\rightarrow$ Lean 4 kernel verification $\rightarrow$ architecture, audit gate, and compute pruning fed straight back into the next engineering stage**.

The graph below traces the causal dependencies and bidirectional feedback loops across all **Eight Research Epochs (Epoch I $\to$ VIII)** (Epochs I–VII unified on `main`; Epoch VIII Stages 20–22 active on `research/stage22-option-i-p2-candidate`):

```mermaid
flowchart TD
    E1["Epoch I: Physics-Native Receivers<br/>P1-P12 · Pluto/CTTC/SDR Captures<br/>Payload Reconstruction Paper"]
    E2["Epoch II: Late-Query Cache & Feedback<br/>Stage 1-7 · LateQueryCache<br/>TriangularGaussian / UniversalToolkit"]
    E3["Epoch III: M1-M9 Mathematical Frontier<br/>Stage 8 (117 Lean4) · Dec02-Dec08<br/>2 Papers: Finite 7/8 vs Continuum 1 Jump"]
    E4["Epoch IV: LLM Geometric Obstructions<br/>Stage 9-12 · C1-C5 (139 Lean4)<br/>RMSNorm Saturation · Simplex Saddle · U1 Blindness"]
    E5["Epoch V: LV5 Causal Memory Theory<br/>Zenodo Reversible Clock · 5 LV5 Papers 01-05<br/>300+ Dec06-Dec15 Theory Modules"]
    E6["Epoch VI: Open-Signal LLM Campaign<br/>Stage 13-18 · V2-A..J · V37-V50<br/>Stage 18 Test X: B-Struct + 8L LoRA 16/16"]
    E7A["Epoch VII-A: LV5 Safe Forgetting Track<br/>research/lv5-open-dec17 (13+ Rounds)<br/>Hermite-Root Law · Calibration Wall · Fallible Ref"]
    E7B["Epoch VII-B: Stage 19 Formal & I/Q Bridge<br/>research/stage19_lv5_bridge (92 Lean4.36)<br/>19/19 Continuous I/Q B0 Gates · 5/5 Cloud CI"]
    E8["Epoch VIII: Stage 20-22 Closure (Active Branch)<br/>Stage 20C CPU 64/64 · Real-RF 4.02 GB Archive<br/>fla#1598 IEEE FP32 · Stats v2 · P3.7 59/59 Dev"]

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
```

---

## 2. How Different Results Connect and Reinforce Each Other

A first-time visitor may ask: **why does a repository that started as a complex-baseband OFDM/QPSK neural receiver contain real SDR captures, `Qwen3.5-4B` LoRA dissections, a 5-paper causal memory theory, Hermite-root dispersion laws, and 3,211 Lean 4 files?**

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
- Across the unified `main` tree, **3,211 `.lean` files** machine-check load-bearing algebraic, geometric, information-theoretic, and statistical claims. The flagship suites (`Stage 7`, `Stage 8`, `Stage 12`, `Stage 14 v2j_c`, `Stage 19 LV5 Bridge`) verify under **Lean 4.36.0 + Mathlib4 (`fc4f59e5`)** with `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`/`unsafe`/custom `axiom`, and strict 3-axiom whitelist `{propext, Classical.choice, Quot.sound}`.
- On the empirical side, every milestone enforces **pre-registered JSON predictions with frozen SHA-256 hashes, domain-separated unseen seeds, byte-identical `POWER_68` controls, and a strict prohibition on replaying saved tables as fresh physical acquisitions**.

---

## 3. The Eight Research Epochs (Causal Progression)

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
- **`Stage 12` `C1–C5` Formal Obstructions in Lean 4.36.0** ([`research/stage12_math/`](research/stage12_math), `12,359` lines, **139 theorems** + cloud CI certificates [`docs/ci_certs/stage12_math/`](docs/ci_certs/stage12_math)):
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

## 4. Papers and PDFs (Click to Read)

| Paper Suite / Standalone Manuscript | Core Topic | Entry & PDFs |
|---|---|---|
| **Payload-Aided Channel Reconstruction** | Unknown-payload covariance reconstruction & phase-consistent codeword assimilation (20-page paper) | [README](papers/payload_reconstruction_phase_consistent_assimilation/README.md) · [PDF](papers/payload_reconstruction_phase_consistent_assimilation/EM_FloatFormer_Manuscript.pdf) |
| **Decision-Relevant Memory for Receivers** | Decision loss, shared phase reference & observation order before query revelation (English & Chinese) | [README](papers/decision_relevant_memory/README.md) · [English PDF](papers/decision_relevant_memory/paper.pdf) · [Chinese PDF](papers/decision_relevant_memory/paper_zh.pdf) |
| **How Much Memory Does a Continuum of Queries Require?** | Exact transition from 2 endpoints to uniform query grids and the continuum | [README](papers/finite_continuum_memory/README.md) · [PDF](papers/finite_continuum_memory/paper.pdf) |
| **Retention vs. Recomputation (Reversible Clock)** | Reversible-clock retention and recomputation frontier (published on Zenodo, 2026-12-16) | [PDF](papers/reversible-clock/retention-recomputation.pdf) · [Source](research/reversible-clock) |
| **LV5 Causal Memory Five-Paper Series (`01–05`)** | Beyond predictive rank, destructive reads, freshness budget reversals, causal cuts, safe revision | [Overview](papers/lv5-dec13/README.md) · [01](papers/lv5-dec13/01-online-memory.md) · [02](papers/lv5-dec13/02-active-evidence.md) · [03](papers/lv5-dec13/03-freshness-budgets.md) · [04](papers/lv5-dec13/04-causal-composition.md) · [05](papers/lv5-dec13/05-safe-revision.md) |
| **Technical PDF Reports** | Scalar content addressing & posterior fusion | [`EM_FloatFormer_Content_Addressing.pdf`](research/content_addressing_scalar/EM_FloatFormer_Content_Addressing.pdf) · [`posterior_fusion/REPORT.pdf`](research/posterior_fusion/REPORT.pdf) |

---

## 5. Lean 4 Formalization & Cloud CI Matrix (`3,211` `.lean` Files on `main`)

Flagship **Lean 4.36.0 (`mathlib4 @ fc4f59e5`)** kernel-verified suites (zero `sorry`, zero `admit`, zero `native_decide`, strict `{propext, Classical.choice, Quot.sound}`):

| Formalization Suite | Location on `main` | Scale / Theorems | Cloud CI Workflow |
|---|---|---:|---|
| **Stage 19 LV5 Bridge (`LV5_01..04`)** | [`research/stage19_lv5_bridge/formal/`](research/stage19_lv5_bridge/formal) | 4 modules · **92 public theorems** | [`.github/workflows/stage19-lv5-bridge-lean.yml`](.github/workflows/stage19-lv5-bridge-lean.yml) |
| **Stage 12 LLM Obstructions (`C1–C5`)** | [`research/stage12_math/formal/`](research/stage12_math/formal) | 5 modules · `12,359` lines · **139 theorems** | [`.github/workflows/stage12-math-lean.yml`](.github/workflows/stage12-math-lean.yml) |
| **Stage 8 Pure-Math Frontier (`M1–M9`)** | [`research/stage8_math_optimal/lean4/Stage8Math/`](research/stage8_math_optimal/lean4/Stage8Math) | 5 modules · `6,848` lines · **117 root theorems** | `dec03-m2..m9-lean-ci.yml` |
| **Stage 14 `v2j_c` Tolerance Automata** | [`research/stage14_open_signal/`](research/stage14_open_signal) (`v2j_c_*`) | 6 modules · pure `Init` (zero Mathlib) | Standalone `verify.sh --fresh` |
| **Stage 7 Feedback & Universal Toolkit** | [`research/stage7_feedback_weighting/`](research/stage7_feedback_weighting) · [`research/universal_math_toolkit/`](research/universal_math_toolkit) | Measure-theoretic Gaussian / water-filling / quadratic flux | [`lean-and-audit.yml`](.github/workflows/lean-and-audit.yml) |
| **Stage 10 Observation-to-Operator** | [`research/stage10/formal/`](research/stage10/formal) · [`research/observation_to_operator/formal/`](research/observation_to_operator/formal) | `Stage10TheoremSuite.lean` & routing proofs | [`stage10-lean-and-audit.yml`](.github/workflows/stage10-lean-and-audit.yml) |

---

## 6. Reader Entry Points by Background

- **Wireless / Signal Processing / Multimodal LLM Engineers**: Start with the [Stage 18 `B-Struct + 8L LoRA` breakthrough](research/stage18_operator_host/README.md) and [Stage 19 continuous I/Q bridge](research/stage19_lv5_bridge/README.md), then trace back through Stage 17's $2\times 2$ decoupling, Stage 12 `C1–C5` geometric barriers, and `P1–P12` + Pluto/CTTC SDR captures.
- **Information Theory / Learning Theory / TCS Researchers**: Start with [`papers/lv5-dec13/`](papers/lv5-dec13/README.md), [`papers/finite_continuum_memory/`](papers/finite_continuum_memory/README.md), [`research/lv5-open-dec17/`](research/lv5-open-dec17/README.md) (especially `MARGINALS.md` and `MOMENTS.md`), and [`research/stage8_math_optimal/REPORT.md`](research/stage8_math_optimal/REPORT.md).
- **Formal Verification / Lean 4 Specialists**: Start with [`research/stage19_lv5_bridge/THEOREM_TRACEABILITY.md`](research/stage19_lv5_bridge/THEOREM_TRACEABILITY.md) (exact prose $\leftrightarrow$ Lean 4 mapping), [`research/stage12_math/formal/`](research/stage12_math/formal), and [`research/stage8_math_optimal/lean4/Stage8Math/`](research/stage8_math_optimal/lean4/Stage8Math).
- **Complete Archive Browsing**: Inspect the auto-generated **[`docs/COMPLETE_RESEARCH_CATALOG.md`](docs/COMPLETE_RESEARCH_CATALOG.md)** (all 697 research directories) and **[`docs/BRANCH_INTEGRATION_MANIFEST.json`](docs/BRANCH_INTEGRATION_MANIFEST.json)** (exact SHA provenance of all 697 integrated branches).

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
