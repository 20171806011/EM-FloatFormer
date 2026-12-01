# Stage 9B-0 & Stage 9B-1 Report: Qwen3.5-4B Mechanistic Dissection & Clean Tolerance-Relaxed Gate

**Model & Precision**: `Qwen/Qwen3.5-4B` (`revision: 851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`, BF16, `4,205,751,296` frozen parameters, `hidden_size = 2560`, NVIDIA L4 `22.03 GiB`)  
**Protocol IDs**: `stage9b0-4b-mechanistic-dissection-v1.0` & `stage9b1-clean-task-a-and-gate-v1.0`  
**Gate Decision**: **`STOP`** (`triggered_branch = STOP_INTEGRITY_PRECONDITION_FAILED`)

---

## Executive Summary

1. **Exact Gated-DeltaNet Mathematical Equivalence & 4B Trajectory Verification (Stage 9B-0)**:
   - Using the row-wise vs column-wise state transpose isomorphism $S_t = M_t^\top$, exact FP32 DeltaNet core replay matches HuggingFace `Qwen3_5GatedDeltaNet` (Layer 24) to **`1.016e-8`** (`fp32_max_abs_y_out_err = 9.537e-7`) and BF16 forward replay matches within 1 ULP (`bf16_max_abs_y_err = 0.015625` at `hf_out_max_abs = 4.90625`, `bf16_mean_abs_y_err = 1.709e-4`, `bf16_rel_max_err = 0.00318`).
   - Un-gated `S3` (`L8 -> L24`, `r_tap = 64`, `327,681` params, `seed = 20260850`) induces severe pure-text language-modeling drift across `256` bilingual guard prompts (`21,768` tokens): **`mean_token_kl_nat = 1.997048 nat`**, `mean_seq_kl_nat = 169.811530 nat`, `abs_nll_drift_nat = 1.553881 nat` (`4.0793 -> 5.6332`), `max_abs_h_diff = 95.0`, `max_abs_logit_diff = 27.764`.
   - Prefix hard-gating (`m_EM in {0, 1}`, active only on `[0:n_soft]`, strictly `0` on post-prefix and pure-text sequences) enforces **exact `KL == 0.000000 nat`**, `max_abs_logit_diff == 0.0`, `max_abs_h_diff == 0.0`, and `W_pure_nl == 0.0` across all `256` NL guard sequences (`21,768` tokens).

2. **Causal Dissociation Between EM Signal Transfer and Pure-Text Intrusion (Stage 9B-0)**:
   - FP64 transport-key dissipation analysis ($\bar{W}_{a:b} - W_{a:b}$ with Gram-vs-telescoping discrepancy $\le 6.31 \times 10^{-14}$) shows strong prefix-window dissipation amplification inside the physical discriminant subspace $E^\top (\bar{W}_{a:b} - W_{a:b}) E$: `W_prefix` `accelerated_erasure_fraction = 0.8666` (`subspace_mean_lambda_max = 0.2924`) for prefix hard-gated `S3` and `0.8789` (`0.3517`) for un-gated `S3`, continuing downstream across `W_post_prefix` (`+0.0454` gated vs `-0.0670` ungated) and `W_post_conv` (`+0.0289` gated vs `-0.0835` ungated).
   - Closed-loop single-factor counterfactual injection (`S0 -> S3` across all tail GDN layers `L24, 25, 26, 28, 29, 30`) reveals a clean mechanistic dissociation:
     - **EM State Readout (`S7` test, frozen `S0` probe)**: injecting `alpha_t` alone recovers **`47.66%`** (`NLL = 1.8646`) and `beta_t` alone recovers **`44.73%`** (`NLL = 1.9050`), whereas `z_t` (`6.45%`) stays at random `1/16` (`6.25%`) chance. Leave-one-out restoration (`S3 -> S0`) collapses every single-factor restoration back to `6.25%–8.59%`, showing multi-factor co-dependence on the `S3` manifold.
     - **Pure-Text KL Intrusion (`21,768` NL tokens)**: `z_t` (**`0.302610 nat`**) and `v_t` (**`0.123809 nat`**) are the dominant single-factor drivers of pure-NL KL divergence under `S0 -> S3` injection, whereas `alpha_t` (`0.010011 nat`) and `beta_t` (`0.013043 nat`) cause minimal standalone NL KL.

3. **Clean Leak-Free Task A/C/B & Tolerance-Relaxed Gate (Stage 9B-1)**:
   - After eliminating all 8 Stage 8B-1 leaks/asymmetries (`compose_f2_parity_probabilities`, `ROUTE=`/`SCHEMA_V1` text markers, `u_zs_te` bypass, `u_pred=None` `A5` bypass, asymmetric pre-decoded invariants, oracle `A3`), prefix hard-gated `S3` (`L32_last_prose`, `332,803` params) scores **`49.84%`** (`0.4984375`, `NLL = 0.693225`) on `1,280` unseen clean non-commutative Task A packets (`train = 1024`, `dev = 512`, `test = 1280`).
   - It shows **no advantage over matched-budget zero-intrusion taps** (`L8_last_prose_tier2_gelu96`: `50.39%`, `-0.55 pp`, `p_holm = 1.0`; `S2_F3_matched_328k`: `50.08%`, `-0.23 pp`, `p_holm = 1.0`; `A3_fixed_rule_linear`: `52.03%`, `-2.19 pp`, `p_holm = 1.0`) and **zero waveform sensitivity under real `A5` erasure**: `A5_erased = 49.92%`, `erasure_acc_drop = -0.08 pp` (`95% CI [-2.66 pp, +2.58 pp]`, `p_mcnemar = 1.0`, `p_holm = 1.0`, `waveform_erasure_veto_pass = false`).
   - On Task C soft-feature windowing (`research/stage9b_sdr_soft_routing/`, read-only), `S3_prefix_hard_gated` achieves `arm1_cttc_diff_vs_0bit = +0.0075` (`95% CI [-0.0136, +0.0286]`, `p = 0.380`, `INCONCLUSIVE`), identical to zero-intrusion `L8_last_prose` (`+0.0075`, `INCONCLUSIVE`).
   - **Gate Outcome**: **`STOP`** (`STOP_INTEGRITY_PRECONDITION_FAILED`).

---

## Stage 9B-0: Mechanistic Dissection Results

### 1. Replay Parity & Language Modeling Guard (`256` prompts, `21,768` tokens)

| Metric | `S3_ungated` | `S3_prefix_hard_gated` |
|---|---|---|
| Trainable Shortcut Params | `327,681` | `327,681` |
| Best Dev CE (`S7`) | `4.589554` | `3.173696` |
| `alpha_gate` Final | `-0.439453` | `0.006927` |
| Pure-NL `mean_token_kl_nat` | `1.997048` | **`0.000000`** |
| Pure-NL `mean_seq_kl_nat` | `169.811530` | **`0.000000`** |
| Pure-NL `abs_nll_drift_nat` | `1.553881` | **`0.000000`** |
| Pure-NL `max_abs_h_diff` | `95.0` | **`0.0`** |
| Pure-NL `max_abs_logit_diff` | `27.764294` | **`0.0`** |
| `W_pure_nl` `mean_lambda_max` | `0.067601` | **`0.0`** |

### 2. Transport-Key Dissipation Difference $\bar{W}_{a:b} - W_{a:b}$ (FP64)

Across all 6 tail Gated-DeltaNet layers (`L24, L25, L26, L28, L29, L30`), telescoping-vs-Gram identity error stayed $\le 6.31 \times 10^{-14}$:

| Window | `S3_ungated` $\bar{\lambda}_{\max}$ | `S3_ungated` $E^\top \Delta W E$ $\bar{\lambda}_{\max}$ (frac > 0) | `S3_gated` $\bar{\lambda}_{\max}$ | `S3_gated` $E^\top \Delta W E$ $\bar{\lambda}_{\max}$ (frac > 0) |
|---|---|---|---|---|
| `W_prefix` (`[0, n_soft-1]`) | `0.498982` | `+0.351665` (`0.8789`) | `0.495177` | `+0.292358` (`0.8666`) |
| `W_post_prefix` (`[n_soft, T-1]`) | `0.242742` | `-0.066951` (`0.2582`) | `0.114071` | `+0.045407` (`0.5774`) |
| `W_post_conv` (`[n_soft+3, T-1]`) | `0.252339` | `-0.083516` (`0.2470`) | `0.068298` | `+0.028895` (`0.4602`) |
| `W_full_em` (`[0, T-1]`) | `0.238113` | `+0.102663` (`0.3948`) | `0.231862` | `+0.109648` (`0.5717`) |
| `W_pure_nl` (`[0, T-1]`) | `0.067601` | — | **`0.000000`** | — |

### 3. Closed-Loop Single-Factor Counterfactuals (`S3_ungated`, Layers `L24..L30` Re-Forward)

| Factor Replaced | Forward `S0->S3` `S7` Acc | Forward `S0->S3` `S7` NLL | Forward `S0->S3` NL KL (nat) | LOO `S3->S0` `S7` Acc | LOO `S3->S0` NL KL (nat) |
|---|---|---|---|---|---|
| `alpha_t` | **`0.476563`** | **`1.864643`** | `0.010011` | `0.062500` | `1.976100` |
| `beta_t` | **`0.447266`** | **`1.904990`** | `0.013043` | `0.066406` | `1.972584` |
| `v_t` | `0.191406` | `3.116595` | `0.123809` | `0.082031` | `1.880663` |
| `k_alpha_beta` | `0.158203` | `4.191556` | `0.054518` | `0.062500` | `1.938631` |
| `k_t` | `0.140625` | `4.245037` | `0.024081` | `0.062500` | `1.968418` |
| `q_t` | `0.117188` | `4.926993` | `0.037060` | `0.064453` | `1.876155` |
| `z_t` | `0.064453` | `5.550357` | **`0.302610`** | `0.085938` | `2.055951` |

---

## Stage 9B-1: Clean Task A, Task C, Task B & Gate Evaluation

### 1. Clean Non-Commutative Task A (`n_train = 1024`, `n_dev = 512`, `n_test = 1280`)

| Arm | Params | Frozen Layers Run | Unseen Acc | Unseen NLL | In-Schema Acc | `k=2` Swapped Acc | Out-of-Schema Acc | Routing $\cos^2$ | Post-Read Routing Acc |
|---|---|---|---|---|---|---|---|---|---|
| `S3_prefix_hard_gated` (`L32_last_prose`) | `332,803` | `32` | `0.498438` | `0.693225` | `0.509375` | `0.488281` | `0.487500` | `0.116704` | `0.583594` |
| `L8_last_prose_tier1_affine` | `5,122` | `8` | `0.492969` | `0.693144` | `0.476563` | `0.511719` | `0.509375` | `0.138362` | `0.585938` |
| `L8_last_prose_tier2_gelu96` *(gate sel.)* | `251,170` | `8` | `0.503906` | `0.693152` | `0.498438` | `0.525391` | `0.509375` | `0.138362` | `0.585938` |
| `L8_last_prose_matched_328k` | `333,186` | `8` | `0.484375` | `0.693152` | `0.476563` | `0.513672` | `0.492188` | `0.138362` | `0.585938` |
| `S2_F3_tier1_affine` | `20,482` | `24` | `0.508594` | `0.695084` | `0.512500` | `0.513672` | `0.504688` | `0.136000` | `0.581250` |
| `S2_F3_matched_328k` *(gate sel.)* | `348,258` | `24` | `0.500781` | `0.693154` | `0.489063` | `0.519531` | `0.512500` | `0.136000` | `0.581250` |
| `A3_fixed_rule_linear` *(leading)* | `426` | `0` | **`0.520313`** | **`0.692799`** | `0.517188` | `0.537109` | `0.523438` | `0.147888` | `0.578906` |
| `A3_fixed_rule_bilinear_order_blind` | `14,648` | `0` | `0.514063` | `0.693096` | `0.521875` | `0.523438` | `0.506250` | `0.146029` | `0.592969` |

Test packets (`1,280`) comprise `512` `k=2` order-swapped packets (`swap_pair_id 0..3`, shared `group_id`, 100% `AB != BA` flip; reported in `` `k=2` Swapped Acc ``), `384` `unseen_k3`, and `384` `unseen_k4` packets (non-gating `k=3`/`k=4` `swap_pair_id 10,11,20,21` are excluded from `` `k=2` Swapped Acc `` and increment `group_id` sequentially, with pairs `11` and `20` canceling under trailing `OP_SWAP`).

Real Host `A5` Waveform Counterfactuals (`S3_prefix_hard_gated`):
- `A5_erased`: `unseen_acc = 0.499219`, `unseen_nll = 0.693236`, `routing_cos2 = 0.116627`
- `A5_mismatched`: `unseen_acc = 0.495313`, `unseen_nll = 0.693181`, `routing_cos2 = 0.116648`
- `A5_same_query_swap` (`535` paired queries): `swapped_target_acc = 0.501563`, `prediction_flip_rate_under_fixed_Q = 0.274766`

### 2. Paired Contrasts & Tolerance-Relaxed Gate Decision (`10,000` Bootstrap Draws, Holm-Bonferroni)

| Contrast | Mean Diff | 95% Bootstrap CI | Exact/Perm `p_raw` | `p_holm` |
|---|---|---|---|---|
| `S3 - A5_erased` Acc Drop | `-0.000781` | `[-0.026563, +0.025781]` | `1.000000` (McNemar) | `1.000000` |
| `A5_erased - S3` NLL Gain | `+0.000010` | `[-0.000186, +0.000212]` | `0.921108` (`p_wilcoxon = 0.836311`) | `1.000000` |
| `S3 - L8_last_prose_tier2_gelu96` Acc | `-0.005469` | `[-0.039063, +0.028906]` | `0.784880` (McNemar) | `1.000000` |
| `L8_tier2_gelu96 - S3` NLL Gain | `-0.000073` | `[-0.000266, +0.000124]` | `0.455854` (`p_wilcoxon = 0.337186`) | `1.000000` |
| `S3 - S2_F3_matched_328k` Acc | `-0.002344` | `[-0.053125, +0.048438]` | `0.951136` (McNemar) | `1.000000` |
| `S2_F3_matched_328k - S3` NLL Gain | `-0.000072` | `[-0.000522, +0.000384]` | `0.754325` (`p_wilcoxon = 0.660436`) | `1.000000` |
| `S3 - A3_fixed_rule_linear` Acc | `-0.021875` | `[-0.062500, +0.020313]` | `0.316313` (McNemar) | `1.000000` |
| `A3_fixed_rule_linear - S3` NLL Gain | `-0.000426` | `[-0.001432, +0.000613]` | `0.416258` (`p_wilcoxon = 0.328505`) | `1.000000` |

- **Integrity Preconditions**: `pure_text_kl_zero = true` (`KL = 0.0`, `abs_nll_drift = 0.0`), `waveform_erasure_veto_pass = false` (`erasure_acc_drop = -0.000781`, `p_holm = 1.0`).
- **Gate Decision**: **`STOP`** (`STOP_INTEGRITY_PRECONDITION_FAILED`).

### 3. Task C Soft-Feature Windowing & Exploratory Task B

- **Task C** (read-only M1 captures, acquisition-disjoint split):
  - `0bit_train_fixed`: `arm1_cttc_diff_vs_0bit = 0.0` (`INCONCLUSIVE`), `cttc = 0.8442`, `ofdm = 0.9375`, `pluto = 1.0`
  - `L8_last_prose`: `arm1_cttc_diff_vs_0bit = +0.0075` (`95% CI [-0.0136, +0.0286]`, `p = 0.3804`, `INCONCLUSIVE`), `cttc = 0.8517`, `ofdm = 0.9292`, `pluto = 1.0`
  - `S2_F3_multitap`: `arm1_cttc_diff_vs_0bit = -0.00083` (`p = 0.8662`, `INCONCLUSIVE`), `cttc = 0.8433`, `ofdm = 0.9333`, `pluto = 1.0`
  - `S3_prefix_hard_gated`: `arm1_cttc_diff_vs_0bit = +0.0075` (`95% CI [-0.0136, +0.0286]`, `p = 0.3804`, `INCONCLUSIVE`), `cttc = 0.8517`, `ofdm = 0.9292`, `pluto = 1.0`
  - *Sampling & split note*: `_prepare_task_c_pack(max_rows=1140)` subsamples `60` rows per stratum (`1,140` of `8,940` M1 rows; `4,560` queries across `19` strata). Primary `arm1_natural` `cttc` uses a strict capture-group/acquisition-disjoint split (`4` train groups / `960` queries vs `5` held-out groups / `1,200` queries, `loop_04` only, `n = 5` acquisitions); secondary `arm1_natural` controls (`ofdm`, `pluto`, `240` queries each) are evaluated `100%` in test (`0` train queries, cross-corpus), whereas `arm2_cfo_ramp` (`cttc_cfo_ramp_a/b`, `480` rows / `1,920` queries) uses `is_tr = (i % 4) == 0` (`q0` train vs `q1..q3` test on the same `480` rows with shared `soft_x`). Task C is non-gating.
- **Exploratory Task B** (`exploratory_only: true`, `excluded_from_gate: true`): terminal active-label minimax error over `m_labels = 0..6` drops `0.5000 -> 0.3750 -> 0.2813 -> 0.2109 -> 0.1582 -> 0.1187 -> 0.0890` vs `prefix_1shot_empirical_acc = 0.498438` (`err = 0.501563`).

---

## Saved Artifacts (All `<= 15.69 MiB`)

- `s3_ungated_shortcut.pt` (`657,613 B`)
- `s3_prefix_gated_shortcut.pt` (`657,722 B`)
- `s3_task_a_prefix_gated_shortcut.pt` (`657,785 B`)
- `traj_probe_s0_em.pt` (`7,397,837 B`), `traj_probe_s0_nl.pt` (`15,693,185 B`)
- `traj_probe_s3_ungated_em.pt` (`7,398,189 B`), `traj_probe_s3_ungated_nl.pt` (`15,693,777 B`)
- `traj_probe_s3_prefix_gated_em.pt` (`7,398,369 B`), `traj_probe_s3_prefix_gated_nl.pt` (`15,694,107 B`)
- `stage9b0_dissection_results.json` (`18,007 B`), `stage9b1_gate_results.json` (`23,987 B`)
