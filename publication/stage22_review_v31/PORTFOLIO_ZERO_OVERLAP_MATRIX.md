# Four-Manuscript Portfolio Zero-Overlap & Anti-Salami Matrix

> **Governance Contract:** Enforced automatically by `check_cross_paper_consistency_v31.py` (`D12`). No two manuscripts in the 4-paper Stage 22 portfolio — and none relative to the 5 prior commit-pinned Zenodo preprints (`01-online-memory` through `05-safe-revision`) plus the `reversible-clock` companion — may share a **main theorem ID**, **primary figure**, or **primary results table**. Cross-references must use citations only.

---

## 1. Four-Manuscript Exclusive Scope Partition

| Portfolio Role | Target Venue & Size | Exclusive Scope (Owned Here Only) | Owned Main Theorem IDs | Owned Primary Figures | Owned Primary Tables | Explicitly Excluded (Forbidden Overlap) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **1. Paper A — Formal Theory** (`paper_a_formal`) | `ITP / CPP / IEEE TIT` (`~5.5k–6.0k` words, `3` vector figs, `40+` refs) | Cloud-CI-verified Lean `4.36.0` core only (`177` base; `185` **only** after green Cloud-CI URL for `Stage22_CFO_Unwrap.lean`). | `21-A..21-E`, `20-E..20-K`, `S10-T1..T5`, `22B-1..22B-4`, Prop. 1 (`22B-5` contract lemma), `T1–T8` + HW Appendix (post-CI). | `fig_pa1_lv5_identifiability`, `fig_pa2_cfo_unwrap_ladder`, `fig_pa3_integer_gate_frontier` (`3` vector figs). | `tab_pa1_ci_verified_theorems`, `tab_pa2_ksubset_census`, `tab_pa3_hw_appendix_summary`. | Zero `PENDING` placeholders; zero `STATIC_ONLY` / `519` / `29,991` headline claims; zero `Stage12Math.C1..C5`; zero LLM tables; zero SDR empirical tables. |
| **2. Companion Theory Note** (`companion_frozen_note`) | `TMLR` / Workshop short note (`20+` refs) | Frozen-host geometric & optimization obstructions explicitly labeled **non-LoRA**. | `Stage12Math.C1..C5` (`C1`: 38, `C2`: 9, `C3`: 38, `C4`: 37, `C5`: 17 = `139` public theorems). | `fig_cn1_rmsnorm_and_simplex`, `fig_cn2_diagonal_gram_quotient`. | `tab_cn1_stage12_module_summary`, `tab_cn2_non_lora_scope_map`. | Zero `21-*`, `20-*`, `22B-*`, `S10-*` main theorems; zero real-RF archive tables; zero Round-2 LLM empirical claims. |
| **3. Paper B — Real RF & Anti-Shortcut Audit** (`paper_b_real_rf`) | `IEEE TSP` *(with `LV5-ANG-v1` ≤30d)* or `NeurIPS D&B / IEEE TCCN` *(archive-only)* (`30+` refs) | Two-Level Anti-Shortcut Audit + `PB-v2` SDR Replay (`102/102` Pluto, `1,024` WOR, `Moose/Fitz/Kay`, `2x2` fixed/adaptive ECE, Pluto L2 fix, `VoI(r)`) + optional `LV5-ANG-v1` `3blk-QPSK CURVED(+/-)` + aux `FLAT(0)` (`CONTROLLED_CABLED_RF`). Stage 20C CPU synthetic domain segregated as Domain 2. | None (cites Paper A for `21-A..21-E` and `20-H`). | `fig_pb1_level2_antishortcut`, `fig_pb2_cttc_pluto_pbv2`, `fig_pb3_usrp_lv5_and_cabled`, `fig_pb4_stage20c_phase_diagram`. | `tab_pb1_corpus_units`, `tab_pb2_antishortcut_audit`, `tab_pb3a_binfree_scores_dsp`, `tab_pb3b_ece_brier_2x2`, `tab_pb4_pluto_matched_k_102`, `tab_pb5_stage20c_suites`. | Zero LLM tables; zero `1A`/`1B-T`/`1C`/`1D` host results; zero `Stage12Math.C1..C5` proofs; zero unverified OTA energy/joule claims. |
| **4. Main ML Paper** (`main_ml_paper`) | `NeurIPS / ICLR Main` *(Alpha/Beta + `S5` + `Track 1D`)* or `TMLR / NeurIPS D&B` *(Gamma, `blind64` sealed)* (`45+` refs) | `EM-FloatFormer` Track `1A` (`Stack v2` + codec matrix), Track `1B-T` (`pub128` + `1B-T-HOL`), Track `1C-Conjugation` (`Z_corr`, `BD-Orth-ConstNorm`, `M2-act` vs `M6-act`), `S5` (`Qwen2.5-3B` pure-attn), `Track 1D` (open-spec NL RF), and `0.5`-page Roofline/Systems table. **Row 0 = `solve_sealed_table_rule_host` in every empirical benchmark table.** | None (cites Paper A & Companion Note; empirical mechanisms framed via `D1–D9` scope rules). | `fig_ml1_pipeline_and_codecs`, `fig_ml2_1a_stack_v2_dynamics`, `fig_ml3_1bt_pub128_and_hol`, `fig_ml4_1c_double_dissociation`, `fig_ml5_s5_and_track1d`. | `tab_ml1_1a_codec_matrix`, `tab_ml2_1bt_pub128_hol`, `tab_ml3_1c_conjugation_regimes`, `tab_ml4_s5_crossarch_track1d`, `tab_ml5_roofline_systems`. | Zero Paper A main theorem re-proofs; zero `Stage12Math.C1..C5` re-proofs; zero Paper B primary SDR replay tables/figures; zero bare `16.3x`, `3.712x`, `Proto-Grokking`, `7x PHASE`, or query-level p-values. |

---

## 2. Boundary Against 5 Prior Zenodo Preprints + Reversible-Clock Companion

| Prior Preprint | Exclusive Prior Claims (Must NOT Be Re-Claimed) | Allowed Usage in Stage 22 Portfolio |
| :--- | :--- | :--- |
| **`01-online-memory`** | Rank-2 discrete coin-mixture state-width separations (`Theorems 1–6`, `Prop. 3`); write-once binary cell capacities. | Background citation only (Paper A Sec. 1 / Related Work). |
| **`02-active-evidence`** | Deterministic zero-error destructive-read Hall-matching / Turán bounds (`Theorems 1–5, 7`, `Props. 6, 8`). | Citation only; Paper A `21-D` explicitly scoped to noisy-RF ledger invariants. |
| **`03-freshness-budgets`** | Discrete pre/post symbol-replacement budget games (`Theorems 1–5, 7`, `Prop. 6`). | Citation only; Paper A `21-A..21-C` explicitly scoped to latent reset-rate identifiability. |
| **`04-causal-composition`** | Serial finite module-table composition `A diamond B` and two-tolerance substitution (`Theorems 1–3, 5, 7`, `Lemmas 4, 6`, `Prop. 8`). | Citation only; Paper A `21-E` explicitly scoped to single-stage coupling/TV loss transport. |
| **`05-safe-revision`** | Discrete bit-flip safe-revision scheduling & median-closed codebooks (`Theorems 1, 3, 5, 6, 8, 9`, `Props. 2, 4, 7`). | Citation only; Paper A `S10-T1..T5` explicitly scoped to continuous complex-Hilbert shrinkage. |
| **`reversible-clock`** | Reversible-clock retention vs. recomputation tradeoffs. | Disjoint citation only; zero claims in any of the 4 manuscripts. |

---

## 3. Mandatory `main_ml_paper` Table Regime & Row-0 Contract

1. **Row 0 Ceiling Comparator:** Every `1A`, `1B-T`, `1C`, and `Track 1D` empirical benchmark table in `main_ml_paper` MUST place **`solve_sealed_table_rule_host`** (`<0.1 ms`, `0` params) as **Row 0** (first data row immediately below the header separator).
2. **Strict Regime Segregation:** Do not mix rows from incompatible frontends/regimes in one block:
   - `B-Cont-Fixed` (`BD-Orth-ConstNorm`, `k=1`)
   - `B-Cont-Fixed-Herm16`
   - `B-Cont-Fixed-Harm` (`k=2` only; `k=4` prohibited)
   - `B-Cont-Adapt-Loc` (`I1–I6`)
   - `Tier-2: STRONGER_FRONTEND_NON_COMPARABLE` (`C7-Bilin`, `B3-pair`)

---

## 4. Main ML Outcome Routing Gate (Locked Pre-Execution)

| Outcome | Trigger | Target Venue | `blind64` State |
| :--- | :--- | :--- | :--- |
| **Alpha** | `1A` `A-S2 >= 60/64` + `1B-T pub128` Holm `K=2` & `1B-T-HOL` A+B PASS + `1C` `M2-act - M6-act >= +1.0` (`p<0.025`) + `Track 1D` LLM `>= 80%` vs `RuleHost < 20%` + `S5` | `NeurIPS / ICLR Main` | One-shot E1 signed release |
| **Beta** | `1A` + `1B-T` PASS; `1C` `M2-act` fails while `C-Herm16 >= +4.0` (or `Track 1D` passes without `M2-act`) | `ICLR / NeurIPS Main` (mechanistic barrier split, requires `S5` + `Track 1D`) | One-shot E1 signed release |
| **Gamma** | `1A` `< 58/64` across `Stack v2` + codec matrix + Rungs 1–4, **or** `Track 1D` LLM `< 80%` | `TMLR / NeurIPS D&B` (diagnostic/audit landmark) | **Kept `SEALED_UNTOUCHED`** |

---

## 5. Non-Negotiable Epistemic Rules (Checked by `v3.1`)

1. Never publish `CAMERA_READY_PASS` when any claim in `evidence.jsonl` or `CLAIM_LEDGER.md` is `PENDING`.
2. Never claim `519` decls, `29,991` LOC, or `342 STATIC_ONLY` as headline verified theorem counts; lead with `177` (or `185` only with a registered green Cloud-CI URL).
3. Never publish `3.712x` attention speedup, `Stage-1 Proto-Grokking`, `7x PHASE`, bare `16.3x`, or aggregate/query-level p-values without root clustering.
4. Always disclose Paper B's `r == r_mag`, Pluto `dd_evm` Brier (`0.069093` vs `0.087135`), Pluto FER `+3.02 pp`, `L1014` 3-loop asymmetry, `Q4` $\omega = \pi \to 0$ aliasing, and `FRESH_SHIELDED_OTA_8_4_8_PENDING`.
5. Zero internal codenames, host paths, usernames, emails, raw commit SHAs, or Colab CU balances inside submission `.tex` manuscripts.
