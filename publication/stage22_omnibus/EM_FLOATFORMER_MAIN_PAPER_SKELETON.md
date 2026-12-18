# EM-FloatFormer: Gauge-Equivariant Physical Coherent Operators, Prefix-Latched Host Routing, and Anti-Shortcut Evaluation for Electromagnetic Signal Understanding

> **Document Status**: `STAGE22_MAIN_PAPER_SKELETON` (Route 2 Backbone, Base Commit `ea054e42` / Historical Evidence Anchor `dad4d52c`)  
> **Single Canonical Numerical Source**: [`research/stage22_evidence/evidence.jsonl`](../../research/stage22_evidence/evidence.jsonl) (`101` records)  
> **Enforced Claim Boundaries**: [`research/stage22_evidence/CLAIM_LEDGER.md`](../../research/stage22_evidence/CLAIM_LEDGER.md) · [`SPLIT_REGISTRY.json`](../../research/stage22_evidence/SPLIT_REGISTRY.json) · [`FORMAL_THEOREM_MAP.json`](../../research/stage22_evidence/FORMAL_THEOREM_MAP.json)  
> **Route 2 Companion Manuscripts**: [Paper A (Formal Theory)](../stage22_paper_a_theory/PAPER_A_MANUSCRIPT.md) · [Paper B (Offline Hardware Archive & Synthetic Operator Benchmark)](../stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.md)  
> **Frozen Host Lock**: `Qwen/Qwen3.5-4B` (`revision=851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`, `BF16`, `TF32=False`, `enable_thinking=False`)  
> **Zero-Premature-Claim Invariant**: Every Stage 22 experimental endpoint in this manuscript is strictly marked `PENDING`. Historical results (Stages 15–21O) are auto-generated directly from `evidence.jsonl` and audited under mandatory Astra 6.3 Section 2.3 downgrades.

---

## Abstract

Connecting physical complex baseband electromagnetic (I/Q) waveforms to general-purpose language models requires distinguishing true cross-burst coherent phase algebra from power-envelope shortcuts, unaligned embedding collapse, and multi-hop symbolic composition bottlenecks. We present **EM-FloatFormer**, a modular physical-to-host architecture and falsifiable audit program evaluated on a frozen `Qwen/Qwen3.5-4B@851bf6e8` host alongside machine-checked Lean `4.36.0` proofs (`177` public theorems across `11` files `VERIFIED_IN_CLOUD_CI`—including `12` Stage 20–21 theorems in Cloud CI Run `50237236911` [1] and `5` Stage 22B CFO/non-degeneracy theorems in Run `50314913121` [2]—within `29` raw / `28` unique `.lean` files totaling `519` raw / `495` unique public declarations [`509` raw / `485` unique public `theorem` + `10` public `lemma`], `383` private helpers [`8` private `theorem` + `375` private `lemma`], `29,991` raw / `29,647` unique physical LOC, and `0` banned tokens) and offline hardware archive audits (`4,019,724,575 B` exact across `30` manifest-verified files; `449,680,104` oversampled complex entries across ADALM-PLUTO and CTTC USRP X310 [6, 9, 10]). Across Stages 15–20B, controlled ablations isolate why frozen hosts (`0/32` zero-shot across `0.5B/3B/4B`), per-token input bridges (`0/64`), raw-I/Q LoRA (`13/64`, algebraic twin decomposition `13:11:40`, exact sign-test `p = 0.8388197422`, 6-dp `0.838820`), single-pass symbolic LoRA on 2-hop composition (`B2-comp = 3/64` Attn, `4/64` AttnMLP), detached 6-pool Stage 20A self roll-in (`STOP_D0: AB 16/16, B1 7/16, B2 0/16`), and zero-teacher frozen continuous `RND` injection in Stage 20B (`STOP_ATOMIC_ID: 9/32 = 28.125%`, exact omnibus PGF `p = 0.006637` vs independent uniform null $E[X] = 1669/450 = 3.7089/32$—non-trivial signal survival yet far below stable atomic decoding `< 29/32`) fail to achieve full compositional decoding, while 1-hop signed readout (`B1 = 64/64`, `B_ABST = 64/64`) and 5-page jump localization (`63/64`) saturate with zero pure-text degradation (`max_abs_diff = 0.0`) and necessary negative controls `POWER_68 = 0/N` and `NULL_68 = 0/N` (`5.68 CU` net `+ 0.04 CU` bootstrap retry = `5.72 CU` total in Stage 20A/B). Independently, our locked 3,456-root CPU physical operator (`F/MF/EM2` [7]) attains `64/64` across all `54` `(grid, panel)` cells and `18` counterfactual cells (`C_READY`, tying `SINGER` [17] and `EDGE` at the ceiling while separating cleanly from `RAW`, `LAG1`, `Q4`, and `B0_phys`), and our offline USRP/Pluto audit [6] quantifies calibrated utility (`WILSON_REPLAY` vs `RANDOM_WOR_1024`: `0.01502383` = `1.502383 pp` exact; 6-dp: `1.5024 pp` on Pluto calibrated stress; `FRESH_SHIELDED_OTA_8_4_8_PENDING`) while exposing receiver-level amplitude-to-phase leakage fail-closed. In Stage 22, we test all `10/10` pre-registered endpoints on fresh disjoint splits (`B2_NONDEG64`, `CF64`, `atomic_dev32`, `atomic_confirm32`, sealed `blind64`): Track 22A (`Stage22A_D0R = PENDING`, `Stage22A_B2_COMP = PENDING`, `Stage22A_NONDEG64 = PENDING`, `Stage22A_CF64 = PENDING`, `Stage22A_ENG8 = PENDING` [regression-only stress set], `Stage22A_BLIND64 = PENDING`), Track 22B (`Stage22B_PHYS_HOST = PENDING`), and Track 22C (`Stage22C_C1_C2 = PENDING`, `Stage22C_ATOMIC_CONFIRM = PENDING`, `Stage22C_COMPOSITION = PENDING`).

---

## 1. Introduction: Four Separable Scientific Questions

Prior multimodal signal-LLM prototypes frequently conflate waveform encoding, power-envelope detection, host instruction following, and multi-hop relational reasoning into a single unstratified accuracy number. EM-FloatFormer decomposes electromagnetic understanding into **four strictly separable scientific questions**, each governed by independent mathematical invariants, negative controls, and split registries:

1. **Q1 — Gauge-Equivariant Physical Signal Extraction**: Can a prompt-blind physical operator extract signed relative phase, half-window $\pi$-reversals, and non-collinear Wilson-loop curvature under carrier frequency offset (CFO) and AWGN while maintaining exact $U(1)$/C4 gauge invariance and `0/64` strict abstention on `POWER0`, `POWERR`, and `NULL` controls?
2. **Q2 — Symbolic-Manifold Host Compilation vs. Multi-Hop Composition**: When physical operator invariants are serialized into a constant-length token table (`B-Struct`) and read by a frozen `Qwen/Qwen3.5-4B` host equipped with prefix-latched 8-layer full-attention LoRA (`3,145,728` params, bit-exact `0.0` deceptive pure-text bypass), why do 1-hop readout (`B1`, `B_ABST`) and 5-page jump detection (`B2-jump`) reach `64/64` and `63/64` while 2-hop modular composition (`B2-comp`) stalls at `3/64` (`loss ~ ln(4)/12`)? Can staged curriculum + `SUM` factorization (`Stage 22A`) resolve composition on non-degenerate splits (`B2_NONDEG64`, `CF64`, sealed `blind64`)?
3. **Q3 — Pure Continuous Signal-to-Host Injection**: Why does injecting lossless orthogonal continuous embeddings (`24 -> 64 -> 2560`, row-L2 RMS scaled `c = 0.659219`) into frozen early layers (`Layers 0–2` DeltaNet) fail full atomic generalization (`Stage 19B` fit16 flip fail; `Stage 20B` `9/32 = 28.125%`, exact PGF `p = 0.006637` vs uniform null, `STOP_ATOMIC_ID`) even though phase differences survive to the final layer? What minimal continuous front-end adaptation (`Stage 22C`) crosses fresh `atomic_confirm32` and `composition` without power shortcuts?
4. **Q4 — Causal Memory Budgets, Anti-Shortcut Receivers, and Real-RF Archive Boundaries**: Under strict sealed-bit memory channels (LV5) and two-level anti-shortcut receivers on real hardware archives (`ADALM-PLUTO 850 MHz`, `CTTC USRP X310 433/708/2450 MHz`), where do phase-coherent loop statistics provide calibrated replay gains, how do receiver-level `dc0` / header-gate amplitude leaks manifest fail-closed, and what remains strictly deferred until prospective shielded OTA hardware capture (`FRESH_SHIELDED_OTA_8_4_8_PENDING`)?

---

## 2. Physical-to-Host Architecture

### 2.1 Prompt-Blind Coherent Physical Operators (`B0_phys` and Stage 20C `F/MF/EM2`)
- **Quantized Acquisition & Exact C4 Power Invariance**: Baseband complex pages undergo unified `int16/2048` ADC quantization (`[-32767, 32767]`), where integer $C_4$ phase rotations (`rot_q4`) preserve per-sample instantaneous power identically in `int64`, `FP32`, and `FP64` (formally proved in `Stage20_Locked.lean::c4_exact_power`).
- **Full-Page Localizer & Matched-Filter Derotator (`F / MF`)**: Unlike fixed-threshold `B0_phys` (which collapses at `0 dB` and at $g = 4.0$ rad on `C2`), the Stage 20C `F/MF` pipeline performs full-page Parseval-audited localization and matched-filter CFO derotation, keeping `h0` phase error flat across $g \in [0, 4]$ rad (`0.043 / 0.013 / 0.0038 rad` at `0 / 10 / 20 dB`).
- **Pairwise Graph Synchronization (`EM2` vs `SINGER` / `EDGE` / `LOOP_ONLY`)**: Constructs the Hermitian pairwise affinity matrix and gauge-invariant triangle Wilson loops $W_{ijk} = U_{ij} U_{jk} U_{ki}$, cleanly separating rank-1 collinear noise (`|W - 1| <= 7.57e-17`) from genuine non-collinear/edge defects (`Suite 2: 64/64`).

### 2.2 Dual Host Interfaces (`B-Struct` Symbolic Manifold vs. `B-Cont` Isotropic `RND`)
- **`B-Struct` Constant-352-Token Serialization**: Canonical ascending-start slot/pair tables with fixed-width formatting (`"-01"` invalid start, `v:1d`, `sb:02d`, `p0/p1:04d`, signed 3-digit `re/im`) guarantee an exact `352`-token signal segment across all `FULL`, `POWER_68`, `NULL_68`, and `TEXT_STRUCT` pages on `Qwen/Qwen3.5-4B@851bf6e8`, paired with a verified `10`-token `SUM` frame (`a|b|s|r|L<|im_end|>`, `1,024/1,024` exact single-token IDs, zero BPE merge across `</think>\n\n`).
- **`B-Cont` Zero-Teacher Frozen Continuous `RND` Injection**: Lossless `24 -> 307` check, zero-pad `24 -> 64`, unit normalization with blind-anchor recovery (`max_abs_err = 0.000374 <= 0.05` in BF16), scaling by measured CPU FP64 vocabulary row-L2 RMS `c = 0.6592190364684776`, and thin-QR orthogonal lift (`seed = 19201`, `0` trainable projection parameters).

### 2.3 Prefix-Latched 8-Layer Full-Attention LoRA & Hybrid Cache Fork
- **Hybrid Architecture Awareness**: `Qwen/Qwen3.5-4B` interleaves `24` GatedDeltaNet linear-attention layers with `8` full-attention layers (`{3, 7, 11, 15, 19, 23, 27, 31}`). Prefix-latched LoRA (`r = alpha = 16`, `self_attn.{q,k,v,o}_proj`, `3,145,728` trainable params) isolates the `q_proj` output gate (`[16, 2, 256]`) and activates strictly on tokens inside the verified signal span, guaranteeing **bit-exact `max_abs_diff = 0.0`** on deceptive pure-text prompts containing literal `<iq_signal>` strings.
- **Immutable Shared Parent Cache Fork**: Each physical page is prefilled once into a `64`-tensor `DynamicCache` (`8` KV layers + `24` DeltaNet recurrent states preserving `cumulative_length_linear`), cryptographically hashed before and after read-only child forks.

---

## 3. Historical Evidence Ledger (Stages 15–21O)

All numbers below are deterministically materialized from [`research/stage22_evidence/evidence.jsonl`](../../research/stage22_evidence/evidence.jsonl) and inherit every downgrade in [`CLAIM_LEDGER.md`](../../research/stage22_evidence/CLAIM_LEDGER.md).

<!-- BEGIN AUTO-GENERATED EVIDENCE TABLES -->
### Table H1 — Host & Continuous-Interface Empirical Progression (Stages 15–20B, Auto-Generated from `evidence.jsonl`)

| Claim ID | Stage / Arm | Split | Metric | Canonical / Displayed Value | Status | Source SHA-256 (12) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `S15_C5_0P5B_GATE0A_TEXT_DIRECT` | Stage 15 · Frozen 0.5B Gate 0a (Text Direct) | `stage15_c5_blind32` | `strict_root_pass_rate` | `32/32` (100.00%) | `OBSERVED` | `6c5d9631b5f5` |
| `S15_C5_0P5B_GATE0B_TEXT_NUMERIC` | Stage 15 · Frozen 0.5B Gate 0b (Text Im) | `stage15_c5_blind32` | `strict_root_pass_rate` | `0/32` (0.00%) | `OBSERVED` | `6c5d9631b5f5` |
| `S15_C5_0P5B_GATE3_ZEROSHOT` | Stage 15 · Frozen 0.5B Zero-Shot I/Q | `stage15_c5_blind32` | `strict_root_pass_rate` | `0/32` (0.00%) | `OBSERVED` | `6c5d9631b5f5` |
| `S16_T1_4B_GATE0B_NUMERIC` | Stage 16 T1 · Frozen Qwen3.5-4B Gate 0b | `stage16_track1_3col_blind32` | `strict_root_pass_rate` | `32/32` (100.00%) | `OBSERVED` | `d0f84985b1da` |
| `S16_T1_4B_ZEROSHOT_BLIND` | Stage 16 T1 · Frozen Qwen3.5-4B Zero-Shot I/Q | `stage16_track1_3col_blind32` | `strict_root_pass_rate` | `0/32` (0.00%) | `OBSERVED` | `d0f84985b1da` |
| `S16_T2_4B_BRIDGE_BLIND64` | Stage 16 T2 · Frozen 4B + 307D Per-Token Bridge | `stage16_track2_stage3b_blind64` | `strict_root_pass_rate` | `0/64` (0.00%) | `OBSERVED` | `0587edfeb6ce` |
| `S17_RB_BSTRUCT_FROZEN_B1` | Stage 17 RB · B0 B-Struct + Frozen 4B (B1) | `stage17_route_b_blind64` | `strict_root_pass_rate` | `2/64` (3.125%) | `OBSERVED` | `2628f6e9470d` |
| `S17_RA_A1_STRICT64` | Stage 17 RA · Raw IQ + 3.15M 8L LoRA (A1) | `stage17_route_a_a1_blind64` | `strict_root_pass_rate` | `13/64` (20.312%) | `OBSERVED` | `3cd39c06f21e` |
| `S18_RB_BDIAG1_STRICT16` | Stage 18 RB · B-Cont + 3.15M 8L LoRA (B-Diag-1) | `stage18_bdiag1_fit16` | `strict_root_pass_rate` | `3/16` (18.75%) | `OBSERVED` | `572980826d5d` |
| `S18_POSTHOC_TESTX_BSTRUCT_DEV16` | Stage 18 Post-Hoc Test X · B-Struct + 3.15M 8L LoRA (Exploratory) | `stage18_posthoc_dev16` | `strict_root_pass_rate` | `16/16` (100.00%) | `OBSERVED` | `68ade3fe11de` |
| `S18_POSTHOC_TESTY_BCONT32L_DEV16` | Stage 18 Post-Hoc Test Y · B-Cont 10.5x + 30.47M 32L LoRA (Exploratory Contrast) | `stage18_posthoc_dev16` | `strict_root_pass_rate` | `0/16` (0.00%) | `OBSERVED` | `68ade3fe11de` |
| `S19A_ATTN_DEV64_B1` | Stage 19A · B-Struct Attn 3.15M (B1) | `stage19_dev_gate64` | `strict_root_pass_rate` | `64/64` (100.00%) | `OBSERVED` | `8ba9831ce038` |
| `S19A_ATTN_DEV64_B_ABST` | Stage 19A · B-Struct Attn 3.15M (B_ABST) | `stage19_dev_gate64` | `strict_root_pass_rate` | `64/64` (100.00%) | `OBSERVED` | `8ba9831ce038` |
| `S19A_ATTN_DEV64_B2_JUMP` | Stage 19A · B-Struct Attn 3.15M (B2-jump) | `stage19_dev_gate64` | `strict_root_pass_rate` | `63/64` (98.438%) | `OBSERVED` | `8ba9831ce038` |
| `S19A_ATTN_DEV64_B2_COMP` | Stage 19A · B-Struct Attn 3.15M (B2-comp) | `stage19_dev_gate64` | `strict_root_pass_rate` | `3/64` (4.688%) | `OBSERVED` | `8ba9831ce038` |
| `S19A_ATTNMLP_DEV64_B2_COMP` | Stage 19A · B-Struct AttnMLP 7.67M (B2-comp) | `stage19_dev_gate64` | `strict_root_pass_rate` | `4/64` (6.25%) | `OBSERVED` | `8ba9831ce038` |
| `S19A_ATTN_ENG8_STRICT` | Stage 19A · B-Struct Attn ENG-8 (Regression Stress) | `stage19_eng8` | `strict_2x2_selective_rate` | `4/8` (50.00%) | `OBSERVED` | `8ba9831ce038` |
| `S19B_RND_STAGE1_LOSS` | Stage 19B · Pure Continuous RND Stage-1 Loss | `stage19_atomic_fit_diag` | `stage1_mean_final_loss` | `0.022557` | `OBSERVED` | `3b2c16597664` |
| `S19B_SVD_STAGE1_LOSS` | Stage 19B · Pure Continuous SVD Stage-1 Loss | `stage19_atomic_fit_diag` | `stage1_mean_final_loss` | `0.239955` | `OBSERVED` | `3b2c16597664` |
| `S20A_D0_STEP256_AB` | Stage 20A · 10-ID SUM D0 step 256 (AB) | `stage20_d0_fit16` | `strict_root_pass_rate` | `16/16` (100.00%) | `OBSERVED` | `65f4c73fcb2b` |
| `S20A_D0_STEP256_B1` | Stage 20A · 10-ID SUM D0 step 256 (B1) | `stage20_d0_fit16` | `strict_root_pass_rate` | `7/16` (43.75%) | `OBSERVED` | `65f4c73fcb2b` |
| `S20A_D0_STEP256_B2` | Stage 20A · 10-ID SUM D0 step 256 (B2) | `stage20_d0_fit16` | `strict_root_pass_rate` | `0/16` (0.00%) | `OBSERVED` | `65f4c73fcb2b` |
| `S20B_ATOMIC_VAL32_STRICT` | Stage 20B · Frozen RND atomic_val32 (4x8) | `stage20_atomic_val32` | `strict_paired_pass_rate` | `9/32` (28.125%) | `OBSERVED` | `ca8e23117a02` |

### Table H2 — Physical Operator CPU Pre-Audit, Offline RF Archive, Exact Reconciliations & Cloud-CI Formal Proofs (Stages 20C–22, Auto-Generated from `evidence.jsonl`)

| Claim ID | Domain / Audit | Split | Canonical / Displayed Value | Status | Source SHA-256 (12) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `S20C_EM2_MIN_JOINT_STRICT` | Stage 20C · F/MF/EM2 min joint strict (54 cells; 54/54 tie w/ SINGER & EDGE) | `stage20c_grid_18x3x64` | `64/64` (100.00%) | `OBSERVED` | `3e3f590c2992` |
| `S20C_MF_VS_RAW_C2_G4_20DB_MCNEMAR_P` | Stage 20C · F/MF/EM2 vs F/RAW/EM2 at g=4.0 C2 (exact McNemar p) | `stage20c_grid_18x3x64` | `1.0842e-19` | `OBSERVED` | `3e3f590c2992` |
| `S20C_F_MF_EM2_LATENCY_P50_MS` | Stage 20C · F/MF/EM2 CPU single-thread p50 latency (ms/page) | `stage20c_grid_18x3x64` | `35.21` | `OBSERVED` | `3e3f590c2992` |
| `S21O_COMPLEX_ENTRIES_COMBINED` | Stage 21-O · Verified Pluto + CTTC archive complex entries (non-i.i.d.) | `stage21_o_archive_intake` | `449,680,104` | `OBSERVED` | `d7e2bd5349cf` |
| `S21O_CTTC_POOLED_R_AUROC_SER05` | Stage 21-O · CTTC USRP X310 9-fold LOCO r AUROC (SER>=0.05) | `stage21_o_cttc_9fold_cyclic_loco` | `0.999171` | `OBSERVED` | `d7e2bd5349cf` |
| `S21O_CTTC_F708_SNR10_FER_AUROC` | Stage 21-O · CTTC f708_snr10 within-capture beat-spur FER AUROC | `stage21_o_cttc_9fold_cyclic_loco` | `0.915398` | `OBSERVED` | `d7e2bd5349cf` |
| `S21O_PLUTO_STRESS_R_AUROC_SER05` | Stage 21-O · PlutoSDR calibrated stress r AUROC (SER>=0.05) | `stage21_o_pluto_stress_2040` | `0.973132` | `OBSERVED` | `d7e2bd5349cf` |
| `S21O_PLUTO_STRESS_WILSON_REPLAY_SER` | Stage 21-O · PlutoSDR calibrated stress WILSON_REPLAY SER | `stage21_o_pluto_stress_2040` | `0.166814` | `OBSERVED` | `d7e2bd5349cf` |
| `S21O_PLUTO_STRESS_RANDOM_WOR_SER` | Stage 21-O · PlutoSDR calibrated stress RANDOM_WOR_1024 SER | `stage21_o_pluto_stress_2040` | `0.181838` | `OBSERVED` | `d7e2bd5349cf` |
| `S21O_RECON_PLUTO_RANDOM_MINUS_WILSON_PP` | Reconciliation · Pluto RANDOM - WILSON (exact vs 6-dp display) | `stage21_o_pluto_stress_2040` | `0.01502383` (`1.502383 pp` exact; 6-dp: `1.5024 pp`) | `DERIVED` | `d7e2bd5349cf` |
| `S19B_RECON_SVD_OVER_RND_EXACT_VS_ROUNDED` | Reconciliation · Stage 19B SVD/RND exact vs 4-dp rounded (10.6377x vs 10.6195x) | `stage19_atomic_fit_diag` | `10.6377x` (4-dp: `10.6195x`) | `DERIVED` | `3b2c16597664` |
| `S20B_RECON_ATOMIC_VAL32_EXACT_PGF_P` | Reconciliation · Stage 20B 9/32 exact PGF p-value (E[X]=1669/450) | `stage20_atomic_val32` | `0.006637` | `DERIVED` | `ca8e23117a02` |
| `S20_RECON_COLAB_L4_CU_NET` | Reconciliation · Stage 20A/B Colab L4 CU spend (2458.79 - 2453.11) | `stage20_session_accounting` | `5.68 CU` (`+ 0.04 CU` bootstrap retry = `5.72 CU` total) | `DERIVED` | `8bf45b3063da` |
| `FORMAL_STAGE20_LOCKED_THEOREMS` | Cloud Lean 4.36.0 Run 50237236911 · Stage20_Locked.lean | `cloud_ci_run_50237236911` | `7/7` public theorems (`VERIFIED_IN_CLOUD_CI`) | `FORMALLY_PROVED` | `fed79968705a` |
| `FORMAL_STAGE21_LV5_THEOREMS` | Cloud Lean 4.36.0 Run 50237236911 · Stage21_LV5.lean | `cloud_ci_run_50237236911` | `5/5` public theorems (`VERIFIED_IN_CLOUD_CI`) | `FORMALLY_PROVED` | `1884c1b796b2` |
| `FORMAL_STAGE22_CFO_NONDEG_THEOREMS` | Cloud Lean 4.36.0 Run 50314913121 · Stage22_CFO_NonDeg.lean | `cloud_ci_run_50314913121` | `5/5` public theorems (`VERIFIED_IN_CLOUD_CI`) | `FORMALLY_PROVED` | `a2924313147a` |
<!-- END AUTO-GENERATED EVIDENCE TABLES -->

---

## 4. Anti-Shortcut, Formal Verification & Statistical Methodology

### 4.1 Exact Integer 30-Slot Bonferroni Gate (`alpha_slot = 1/600`)
- All primary confirmatory blind evaluations follow the locked `30`-slot exact integer / `fractions.Fraction` Bonferroni engine (`Stage20_Locked.lean::integer_gate_certificates`, `stats_s20.py`): `12` absolute binomial slots (`n = 64, p_0 = 4/5`: `>= 61` PASS, `41..60` INCONCLUSIVE, `<= 40` FAIL), `9` paired exact two-sided McNemar slots joined by `root_id` (`|w - l| >= 8`), `2` one-sided `DIR-64` slots, and `7` permanent placeholder slots (`p = 1.0`), plus full-arm `CF64` (`>= 61/64`) and hard-control vetoes.
- **Strict Split Hygiene**: Per [`SPLIT_REGISTRY.json`](../../research/stage22_evidence/SPLIT_REGISTRY.json), Stage 19 `blind64`/`dir64` and Stage 20 `blind64` are permanently retired untouched; `ENG-8` is strictly a regression-only stress set; Stage 20B `atomic_val32` (`9/32`) is permanently frozen as a historical regression split. Stage 22 operates exclusively on fresh disjoint splits (`B2_NONDEG64`, `CF64`, `atomic_dev32`, `atomic_confirm32`, sealed `blind64`).

### 4.2 Two-Level Anti-Shortcut Controls (Necessary vs. Sufficient)
- **Synthetic Host & Operator Level**: Byte-identical `POWER_68`, `NULL_68`, `POWER0`, and `POWERR` controls enforce `0/N` strict pass rates. Per Astra 6.3 Section 2.3 (**D6**), `POWER_68 = 0/N` is a **necessary negative control**, NOT sufficient causal attribution of coherent phase algebra (as illustrated by Stage 17A `13:11:40` linear sign-flip response).
- **Real-RF Archive Level (Stage 21-O sec. 8.2)**: Level-1 fixed-window operator entry (`ZERO_PHASE = 0.500000`, `RAND_PHASE` 95% CI covering `0.50`) is paired with Level-2 end-to-end raw-I/Q receiver entry. Level-2 purposefully catches amplitude-to-phase leakage from complex LS `dc0` estimation and `< 0.35` demeaned header correlation gates fail-closed.

### 4.3 Machine-Checked Cloud Lean `4.36.0` Formal Map (Zero Local Execution)
- Static parsing of all **`29` raw (`28` unique)** repository `.lean` files ([`FORMAL_THEOREM_MAP.json`](../../research/stage22_evidence/FORMAL_THEOREM_MAP.json), deduplicating byte-identical `research/stage14_open_signal/v2j_c_fork_lean_tight/ForkCert.lean`: `344` LOC, `24` public theorems) records **`29,991` raw (`29,647` unique)** physical LOC, **`25,872` raw (`25,590` unique)** comment-stripped code LOC, **`519` raw (`495` unique)** public declarations (**`509` raw / `485` unique** public `theorem` + **`10`** public `lemma`), **`383`** private helpers (**`8`** private `theorem` + **`375`** private `lemma`), **`902` raw (`878` unique)** total declarations, and **`0`** banned tokens (`sorry`, `admit`, `native_decide`, `implemented_by`, `unsafe`, `axiom`, `bv_decide`).
- **Unified Cloud CI Verification Tiers (Harmonized with Paper A)**:
  - **`VERIFIED_IN_CLOUD_CI` (`11` files, `177` public theorems, `345` private lemmas)**: Stage 20–21 `Stage20_Locked.lean` (`7` + `96`) & `Stage21_LV5.lean` (`5` + `13`) in Run `50237236911` (`109ed661`) [1]; Stage 22B `Stage22_CFO_NonDeg.lean` (`5` + `57`, `1,486` LOC) in Run `50314913121` (Job `155202368183`, commit `ea054e42`, `-DwarningAsError=true`) [2]; Stage 12 `C1–C5` (`5` files, `139` + `158`, committed JSON certs) in Run `47431585826` (`f4a5ed8c`) [3]; Stage 10 `Stage10TheoremSuite.lean` (`7` + `21`) & `ObservationOperator.lean` (`3` + `0`) in Run `50266044723` (`dad4d52c`, via `scripts/ci/stage10_audit.py`) [4]; and Stage 9 Q3 `Routing.lean` (`11` + `0`, in-repo `LEAN_CHECK.txt`) in Run `46439135970` (`9512732e`) [5]. All pass the strict `{propext, Classical.choice, Quot.sound}` 3-axiom whitelist.
  - **`CI_RUN_RECORDED_NO_INREPO_CERT` (`12` files, `191` public declarations = `181` pub `theorem` + `10` pub `lemma`, `38` private helpers)**: `Stage19_20_EMTheorems.lean` (`7` pub `theorem` + `9` priv `lemma`, Run `50074071574` recorded without committed JSON cert) and `11` Stage 8–9A modules (`184` public decls, Run `46768239682` recorded without committed JSON cert) — harmonized conservatively with Paper A's `STATIC_ONLY_NEEDS_CI_CHECK`.
  - **`ARCHIVED_STANDALONE_LEAN_PACKAGE` (`6` raw / `5` unique files, `151` raw / `127` unique public theorems)**: Stage 14 `v2j_c_*` auxiliary finite-state witness packages not wired into `.github/workflows/`.
- Our causal memory, phase-retrieval, gauge-holonomy, and paired-bound results build on and extend classical foundations in finite-memory hypothesis testing [13], write-once memory [14], combinatorics [15, 16], phase retrieval [11, 12], lattice Wilson loops [18], angular synchronization [17], Fréchet bounds [19], and distribution-free inequalities / rank tests [20, 21], while remaining cleanly delimited from our prior commit-pinned LV5 and reversible-clock preprints [8].

---

## 5. Stage 22 Experimental Design & Strictly `PENDING` Results

All Stage 22 empirical results are strictly **`PENDING`** until executed under the locked Stage 22 contracts by Fleets A, B, and C. Zero placeholder or projected performance values appear below.

### Table S22-1 — Stage 22 Pre-Registered Confirmatory & Diagnostic Endpoints (All Strictly `PENDING`)

| Claim ID | Fleet / Track | Target Split | Unit / Denom | Pre-Registered Role & Gating | Observed Result | Status |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `Stage22A_D0R` | Fleet-A (22A) | `stage22_d0r_fit16` | `strict_roots / 16` | Repaired `D0-R` capacity gate (staged S1->S2 / teacher-forced `SUM`) | `PENDING` | `PENDING` |
| `Stage22A_B2_COMP` | Fleet-A (22A) | `stage22_dev_gate64` | `strict_roots / 64` | 2-hop modular phase composition gate (superseding 19A `3/64`, `4/64`) | `PENDING` | `PENDING` |
| `Stage22A_NONDEG64` | Fleet-A (22A) | `stage22_b2_nondeg64` | `strict_roots / 64` | New non-degenerate 4-slot composition split (zero edge `0->3` parity leak) | `PENDING` | `PENDING` |
| `Stage22A_CF64` | Fleet-A (22A) | `stage22_cf64` | `strict_roots / 64` | Paired counterfactual intervention veto gate | `PENDING` | `PENDING` |
| `Stage22A_ENG8` | Fleet-A (22A) | `stage22_eng8_regression` | `strict_roots / 8` | **Regression-only stress set** (never standalone inferential primary) | `PENDING` | `PENDING` |
| `Stage22A_BLIND64` | Fleet-A (22A) | `stage22_blind64` | `strict_roots / 64` | One-shot HMAC-escrowed sealed `blind64` confirmatory endpoint | `PENDING` | `PENDING` |
| `Stage22B_PHYS_HOST` | Fleet-B (22B) | `stage22_blind64` | `strict_roots / 64` | Stage 20C `EM2/MF` physical operator coupled to `Qwen3.5-4B` host | `PENDING` | `PENDING` |
| `Stage22C_C1_C2` | Fleet-C (22C) | `stage22_atomic_dev32` | `strict_paired / 32` | Continuous interface C1/C2 dev gate (disjoint from `stage20_atomic_val32`) | `PENDING` | `PENDING` |
| `Stage22C_ATOMIC_CONFIRM` | Fleet-C (22C) | `stage22_atomic_confirm32` | `strict_paired / 32` | Fresh one-shot confirmatory atomic decoding split | `PENDING` | `PENDING` |
| `Stage22C_COMPOSITION` | Fleet-C (22C) | `stage22_b2_nondeg64` | `strict_roots / 64` | Continuous-interface multi-hop composition gated behind `ATOMIC_CONFIRM` | `PENDING` | `PENDING` |

---

## 6. Honest Limitations & Scope Boundaries

1. **No Fresh Shielded OTA Hardware Claims**: All real-RF findings in Stage 21-O carry `PROVENANCE = HISTORICAL_OFFLINE_ARCHIVE`, `EVAL_MODE = ARCHIVE_REPLAY`, `IS_BLIND = false`, `FRESH_SHIELDED_OTA_8_4_8_PENDING`, `BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS`, and `ZERO_FABRICATED_JOULES = true`. The `449,680,104` verified complex entries are oversampled/filtered archive entries, not independent samples.
2. **Synthetic Ceiling Ties (`Stage 20C`)**: `C_READY` certifies standalone CPU operator readiness in `EMFF_STAGE20_PAIR_CPU_V1` only. `EM2`, `SINGER`, and `EDGE` tie at `64/64` on all `54/54` cells under `F/MF`; superiority holds solely against `RAW` (`g = 4.0` C2), `LAG1`, `Q4` (`0 dB`), `LOOP_ONLY`, and `B0_phys`. Heavy single-slot fading (`Suite 5`, `amp 0.25..0.60`) triggers explicit `0/64` abstention (`0` false accepts).
3. **Single Frozen Host Architecture**: Live GPU evaluations in Stages 17–20B are anchored to `Qwen/Qwen3.5-4B@851bf6e8` (`BF16`, `enable_thinking=False`). Cross-architecture transfer to other hybrid or pure-attention backbones remains out of scope unless explicitly re-verified.
4. **Mandatory Mechanism Downgrades (`D1`–`D8`)**: Stage 17A `13:11:40` is compatible with first-order sign flip (not unique circuit identification); Stage 19A `loss ~ ln(4)/12` is consistent with a `B2-comp` uniform plateau (not a uniqueness proof); Stage 19B `SVD/RND` (`10.6377x` exact vs `10.6195x` rounded) is a Stage-1 co-occurrence where both failed `fit16`; Stage 20B `9/32` (`p = 0.006637`) is non-trivial against uniform null yet not stable decoding; `POWER_68 = 0/N` is necessary but not sufficient causal attribution.
5. **Stage 22 Confirmatory Closure Pending**: Final empirical conclusions for multi-hop symbolic composition (`22A`), coupled physical-operator-to-host inference (`22B`), and continuous-interface atomic/compositional decoding (`22C`) await execution and will only replace `PENDING` slots upon SHA-256-verified archival of fresh receipts.

---

## References

1. EM-FloatFormer Stage 20–21 Locked & LV5 Formalization and Cloud CI (`Run 50237236911`, commit `109ed661`, `.github/workflows/stage20-21-lean.yml`): `research/stage20_rcg_rnd/formal/Stage20_Locked.lean`, `research/stage20_rcg_rnd/formal/Stage21_LV5.lean`, `research/stage20_rcg_rnd/locks/s20_lock_manifest.json`.
2. EM-FloatFormer Stage 22B CFO Non-Identifiability & `B2_NONDEG64` Formalization and Cloud CI (`Run 50314913121`, Job `155202368183`, commit `ea054e42`, `.github/workflows/stage22-cfo-nondeg-lean.yml`): `research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean`, `research/stage22_phys_1b/CFO_IDENTIFIABILITY_SPEC.md`.
3. EM-FloatFormer Stage 12 Mathematical Bottlenecks `C1–C5` & Cloud CI Certificates (`Run 47431585826`, commit `f4a5ed8c`, `.github/workflows/stage12-math-lean.yml`): `research/stage12_math/formal/C1_RMSNormSaturation.lean` .. `C5_PhaseBlindCoherentLift.lean`, `docs/ci_certs/stage12_math/stage12_math_C1..C5.json`.
4. EM-FloatFormer Stage 10 Formal Theorem Suite & Operator Baseline (`Run 50266044723`, commit `dad4d52c`, `.github/workflows/stage10-lean-and-audit.yml`): `research/stage10/formal/Stage10TheoremSuite.lean`, `research/observation_to_operator/formal/ObservationOperator.lean`, `scripts/ci/stage10_audit.py`.
5. EM-FloatFormer Stage 9 Q3 Prefix-Gated Routing Formalization (`Run 46439135970`, Job `141919101950`, commit `9512732e`, `.github/workflows/lean-and-audit.yml`): `research/prefix_routing_dynamics/Routing.lean`, `research/prefix_routing_dynamics/LEAN_CHECK.txt`.
6. EM-FloatFormer Stage 21-O Historical Offline PlutoSDR & CTTC USRP X310 Archive Audit (`00ef62a4`) & Paper B (`publication/stage22_paper_b_hardware/`): `research/stage9a/inputs.json`, `research/stage21_realrf_archive/results/stage21_o_results.json`.
7. EM-FloatFormer Stage 20C 3,456-Root CPU Physical Operator Pre-Audit (`6c3d28ac`): `research/stage20_pairformer_cpu/README.md`, `research/stage20_pairformer_cpu/results/stage20c_results.json`.
8. EM-FloatFormer Prior Commit-Pinned Preprints (Zenodo release `2026-12-16`): Five LV5 Manuscripts (`origin/main:papers/lv5-dec13/`, commit `a603b948`: `01-online-memory.md` .. `05-safe-revision.md`) and Reversible-Clock Companion (`ccd53774`: `papers/reversible-clock/retention-recomputation.pdf`).
9. CTTC Ettus USRP X310 QPSK Real-Hardware Capture Archive (`433 / 708 / 2450 MHz`). Zenodo Record `4895133`, DOI: `10.5281/zenodo.4895133`.
10. ADALM-PLUTO `850 MHz` QPSK Hardware Link Archive (`QPSKlink.mat`, Mendeley Data, DOI: `10.17632/k72b4pnc5g.1`) and SDR OFDM Dataset v1 (manifest-verified, quarantined from QPSK streams, commit `6f9821d6390d212884fea3d6621267ebe70c7246`).
11. Conca, A., Edidin, D., Hering, M., & Vinzant, C. (2015). An algebraic characterization of injectivity in phase retrieval. *Applied and Computational Harmonic Analysis*, 38(2), 346–356.
12. Vinzant, C. (2015). A small frame and a certificate of its injectivity. *Sampling Theory and Applications (SampTA)*, `arXiv:1502.04656`.
13. Cover, T. M. (1969). Hypothesis testing with finite statistics. *Annals of Mathematical Statistics*, 40(3), 828–835.
14. Rivest, R. L., & Shamir, A. (1982). How to reuse a "write-once" memory. *Information and Control*, 55(1–3), 1–19.
15. Hall, P. (1935). On representatives of subsets. *Journal of the London Mathematical Society*, s1-10(1), 26–30.
16. Harper, L. H. (1966). Optimal numberings and isoperimetric problems on graphs. *Journal of Combinatorial Theory*, 1(3), 385–393.
17. Singer, A. (2011). Angular synchronization by eigenvectors and semidefinite programming. *Applied and Computational Harmonic Analysis*, 30(1), 20–36.
18. Wilson, K. G. (1974). Confinement of quarks. *Physical Review D*, 10(8), 2445–2459.
19. Fréchet, M. (1951). Sur les tableaux de corrélation dont les marges sont données. *Annales de l'Université de Lyon*, Section A, 14, 53–77.
20. Cantelli, F. P. (1929). Sui confini della probabilità. *Atti del Congresso Internazionale dei Matematici*, Bologna, 6, 47–59.
21. Wilcoxon, F. (1945). Individual comparisons by ranking methods. *Biometrics Bulletin*, 1(6), 80–83.
