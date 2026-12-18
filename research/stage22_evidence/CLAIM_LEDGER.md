# Stage 22 Canonical Claim Ledger & Mandatory Downgrade Audit (`EMFF-S22-FLEET-E-LEDGER-V1`)

- **Base Commit**: `dad4d52c` (`dad4d52cc301e2cb288dadebe894aa4a3dbc91d2`)
- **Single Canonical Numerical Source**: [`evidence.jsonl`](evidence.jsonl) (generated deterministically by [`build_evidence_ledger.py`](build_evidence_ledger.py))
- **Audit Manifests**: [`BASELINE_MANIFEST.json`](BASELINE_MANIFEST.json) · [`SPLIT_REGISTRY.json`](SPLIT_REGISTRY.json) · [`FORMAL_THEOREM_MAP.json`](FORMAL_THEOREM_MAP.json) · [`SHA256SUMS`](SHA256SUMS)
- **Frozen Host Baseline**: `Qwen/Qwen3.5-4B` pinned at revision `851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a` (`BF16`, `TF32=False`, `enable_thinking=False`)

> **Governance Contract**: Every quantitative statement in Stage 22 papers, omnibuses, progress logs, and slide decks MUST trace to a unique `claim_id` in [`evidence.jsonl`](evidence.jsonl) with matching `source_sha256`. Any claim whose evidence is not yet executed MUST remain strictly `PENDING` with `value: null` and `source_sha256: null`.

---

## 1. Status Taxonomy

| Status | Meaning | Permitted Use in Main Paper / Omnibus |
| :--- | :--- | :--- |
| `OBSERVED` | Directly extracted from an archived, SHA-256-verified repository JSON artifact at base commit `dad4d52c`. | Permitted verbatim with exact split, scope, and mandatory downgrades below. |
| `DERIVED` | Deterministically computed from one or more `OBSERVED` records (e.g., exact PGF p-value, algebraic decomposition, arithmetic reconciliation). | Permitted with explicit formula and unrounded-vs-displayed disclosure. |
| `FORMALLY_PROVED` | Machine-checked in Cloud GitHub Actions Lean `4.36.0` (`-DwarningAsError=true`, strict `{propext, Classical.choice, Quot.sound}` whitelist, `0` `sorry`). | Permitted only for the exact formalized statement (never extrapolated beyond hypotheses or conflated with LOC/lemmas). |
| `HYPOTHESIS` | Falsifiable mechanistic or architectural conjecture motivating an upcoming experiment. | Must be labeled as untested hypothesis. |
| `PROPOSED` | Locked experimental design or protocol specification not yet run. | Must never be reported as observed evidence. |
| `PENDING` | Pre-registered Stage 22 endpoint awaiting execution (`value: null`, `source_artifact: null`, `source_sha256: null`). | Must display `PENDING` in all tables; zero projected or placeholder numbers allowed. |

---

## 2. Mandatory Astra 6.3 Section 2.3 Claim Downgrades (Enforced Globally)

Every entry below enforces a mandatory downgrade on how archived results may be interpreted. Any manuscript text violating the **Prohibited Overclaim** column fails editorial audit.

| # | Claim ID(s) | Observed / Derived Fact | Mandatory Scientific Interpretation (Allowed Wording) | Prohibited Overclaim (Strictly Disallowed) |
| :--- | :--- | :--- | :--- | :--- |
| **D1** | `S17_RA_A1_STRICT64`, `S17_RA_A1_DECOMP_13_11_40` | Stage 17 Route A `A1` scored `13/64` (`FAIL`, `q_ok = 66/128`), algebraically decomposing via $N_2 - N_0 = q_{\text{ok}} - N$ into $N_2 : N_0 : N_1 = 13 : 11 : 40$ (two-sided sign test on `13:11`, $p = 0.838820$). | **Compatible with a first-order linear sign-flip response** ($v \to -v$) without learned cross-burst bilinear phase comparison $\operatorname{Im}(u^\dagger v)$; explains `A1_vs_POWER68` McNemar `13:0` (`p = 2.44e-4`) without requiring coherent phase algebra. | Claiming `13:11:40` **uniquely identifies** a single internal neural circuit or proves that LoRA is universally incapable of bilinear circuits under all training regimes. |
| **D2** | `S19A_ATTN_DIAG2_FINAL_LOSS`, `S19A_ATTNMLP_DIAG2_FINAL_LOSS`, `S19A_RECON_LOSS_VS_LN4_OVER_12` | Stage 19A `Diag2` mean final train loss settled at `0.115083` (`Attn`) and `0.117307` (`AttnMLP`), versus $\ln(4)/12 = 0.115525$ (while `B1 = 64/64`, `B_ABST = 64/64`, `B2-jump = 63/64`, `B2-comp = 3/64` and `4/64`). | **Numerically consistent with a uniform 4-way entropy plateau on the `B2-comp` loss component** (effective panel/task weight $1/12$). | Claiming `loss ~ ln(4)/12` **formally proves** that `B2-comp` is the sole contributor to residual loss or that optimization reached a unique global stationary point. |
| **D3** | `S19B_RND_STAGE1_LOSS`, `S19B_SVD_STAGE1_LOSS`, `S19B_RECON_SVD_OVER_RND_EXACT_VS_ROUNDED` | Stage 19B Stage-1 atomic training loss converged to `0.022557` (`RND`) vs `0.239955` (`SVD`), exact ratio `10.6377x` (4-dp displayed `0.2400/0.0226 = 10.6195x`); both failed the `fit16` flip gate (`RND: 2/3/0`, `SVD: 2/2/1 < 15/16`). | **Observed geometric + optimization co-occurrence** under frozen `24 -> 64 -> 2560` injection into 8 full-attention LoRA layers; neither projection crossed the Stage-1 atomic flip gate. | Claiming isotropic `RND` is **universally superior to `SVD`** across tasks, architectures, or adapted frontends, or citing `10.6x` without reconciling unrounded vs displayed ratios and noting both failed `fit16`. |
| **D4** | `S20B_ATOMIC_VAL32_STRICT`, `S20B_RECON_ATOMIC_VAL32_EXACT_PGF_P` | Stage 20B frozen-`RND` achieved `9/32` (`28.125%`) strict paired passes on held-out `atomic_val32` (`SIGN 3/8`, `PHASE 3/8`, `JUMP 2/8`, `AXIS 1/8`; `POWER_68 = 0/32`, `NULL_68 = 0/32`). Exact PGF against independent uniform paired null ($E[X] = 3.7089/32$) yields $p = 0.006637$. | **Statistically non-trivial departure from independent uniform random guessing** (`p = 0.006637`), confirming nonzero phase/jump signal survival through frozen `RND` injection into real `Qwen3.5-4B` BF16; **far below stable atomic decoding** (`9/32 < 29/32`, `STOP_ATOMIC_ID`). `stage20_atomic_val32` is permanently retired as a historical regression split. | Claiming `9/32` demonstrates usable/stable continuous I/Q decoding, extrapolating `6x` per-class multiples (`PHASE 3/8`, `JUMP 2/8`) into confirmatory claims, or reusing `stage20_atomic_val32` for Stage 22C confirmatory testing. |
| **D5** | `S20C_EM2_MIN_JOINT_STRICT`, `S20C_EM2_VS_SINGER_CEILING_TIES`, `S20C_MF_VS_RAW_C2_G4_20DB_MCNEMAR_P` | Stage 20C `F/MF/EM2` achieved `64/64` on all 54 `(grid, panel)` cells and 18 `C2 CF` cells (`3,456` roots, `C_READY`), matching `F/MF/SINGER` and `F/MF/EDGE` identically (`54/54` ceiling ties, `[0,0,0,64]`, `p = 1.0`). | **Exact ceiling tie with `SINGER` and `EDGE` under `F/MF`**; demonstrated empirical superiority holds **ONLY against `RAW`** (`C2` at $g = 4.0$ rad: `64/64` vs `0/64`, exact McNemar $p = 1.084 \times 10^{-19}$), **`LAG1`** (`0/64`), **`Q4`** (`0 dB`: `0/64`), **`LOOP_ONLY`** (`0/64`), and **`B0_phys`** (`0 dB` and `C2 g = 4.0`: `0/64`). Scoped strictly to synthetic CPU domain `EMFF_STAGE20_PAIR_CPU_V1`. | Claiming `EM2` outperforms `SINGER` or `EDGE`, claiming `C_READY` proves end-to-end LLM mastery, or claiming `EM2` solves single-slot heavy fading (Suite 5 honestly records `0/64` with `0` false accepts under the `psi >= 0.20 max_psi` gate). |
| **D6** | `S20B_ATOMIC_VAL32_POWER68_CONTROL`, Stage 15–20C `POWER_68` / `NULL_68` / `POWER0` / `POWERR` | `POWER_68 = 0/N`, `NULL_68 = 0/N`, and byte-identical power twins hold across Stages 15–20C. | **Necessary negative control** ruling out pure-power / energy-envelope shortcuts under the tested byte-equality / zero-phase construction. | Treating `POWER_68 = 0/N` as **sufficient causal attribution** that the model computes coherent complex inner products (falsified by Stage 17A `13:11:40` linear sign-flip response and Stage 21-O Level-2 literal receiver `dc0` amplitude-to-phase leakage). |
| **D7** | `S21O_COMPLEX_ENTRIES_COMBINED`, `S21O_CTTC_*`, `S21O_PLUTO_*`, `S21O_RECON_PLUTO_RANDOM_MINUS_WILSON_PP` | Stage 21-O verified `30/30` files (`4,019,724,575 B`, `449,680,104` complex entries), CTTC pooled `r` AUROC `0.999171`, Pluto stress `WILSON_REPLAY` `0.166814` vs `RANDOM_WOR_1024` `0.181838` (`-1.5024 pp`), and Level-1/2 anti-shortcut audits. | Strictly **`HISTORICAL_OFFLINE_ARCHIVE` / `ARCHIVE_REPLAY`** (`IS_BLIND = false`, `BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS`, `ZERO_FABRICATED_JOULES = true`). `449,680,104` are oversampled/filtered complex entries (not independent samples). CTTC single-capture cyclic LOCO `matched_k` saturates (`100%/0%` across SNRs, yielding identical `SER = 0.134212` across all matched-`k` arms). Level-2 literal sec. 8.2 receiver fails closed on `ZERO_PHASE` (`dc0` + header gate). | Claiming fresh shielded OTA bench validation, citing `449.7M` as independent samples, fabricating RF joule savings, or hiding CTTC cross-SNR saturation / Level-2 literal receiver fail-closed behavior. |
| **D8** | `S15_C5_0P5B_GATE0B_TEXT_NUMERIC`, `S18_POSTHOC_TESTX_BSTRUCT_DEV16`, `FORMAL_*` | Stage 15 C5 verdict rectified to `UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE`; Stage 18 Test X (`16/16`) was post-hoc exploratory; repo contains `28,505` Lean LOC / `512` `theorem` / `328` `lemma` declarations (`12` headline theorems verified in Run `50237236911`). | Report rectified verdicts verbatim; segregate exploratory post-hoc probes (`Stage 18 Test X/Y`) from pre-registered gates; strictly separate Lean LOC, helper `lemma` counts, and headline `theorem` counts. | Citing unrectified Stage 15 `GO_TO_4B` as confirmatory, presenting Stage 18 Test X as a pre-registered blind pass, or quoting Lean LOC / lemma totals as headline theorem counts. |

---

## 3. Mandatory Arithmetic Reconciliation Table (Zero Silent Rounding Discrepancies)

Every arithmetic tension observed across historical READMEs, summaries, and raw JSONs is audited below and encoded as an explicit `DERIVED` or `OBSERVED` record in [`evidence.jsonl`](evidence.jsonl):

| Audit Item | Claim ID | Unrounded Exact Value (from Archived JSON) | Displayed / Rounded Value | Delta / Reconciliation Note | Source Artifact |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Stage 19B `SVD / RND` Loss Ratio** | `S19B_RECON_SVD_OVER_RND_EXACT_VS_ROUNDED` | `0.239955 / 0.022557 = 10.637718x` (`10.6377x`) | `0.2400 / 0.0226 = 10.619469x` (`10.6195x`) | `+0.018249x` (`+0.172%`); both unrounded and 4-dp displayed ratios must be reported together. | [`s19_track19b_diag.json`](../stage19_routec_bcont/results/colab_bf16/s19_track19b_diag.json) |
| **Stage 21-O Pluto Stress `RANDOM - WILSON`** | `S21O_RECON_PLUTO_RANDOM_MINUS_WILSON_PP` | `0.181837560317 - 0.166813725490 = 0.015023834827` (`1.502383 pp`) | 6-dp: `0.181838 - 0.166814 = 0.015024` (`1.5024 pp`); 2-dp: `1.50 pp` | `-0.000017 pp` (6-dp vs exact); `-0.002383 pp` (2-dp vs exact). Exact value wins in machine tables. | [`stage21_o_results.json`](../stage21_realrf_archive/results/stage21_o_results.json) |
| **Stage 20A/B Colab L4 CU Spend** | `S20_RECON_COLAB_L4_CU_NET` | `2458.79 - 2453.11 = 5.68 CU` net | `5.68 CU` net (`+ 0.04 CU` prior bootstrap retry = `5.72 CU` total) | Exact match to 2 decimals; full Stage 18->19->20 trajectory reconciles to the cent: `2475.14 -> 2470.14 (-5.00) -> 2458.83 (-11.31; session 11.08) -> 2453.11 (-5.72; session 5.68)`. | [`gpu_release_receipt.json`](../stage20_rcg_rnd/results/colab_bf16/gpu_release_receipt.json) |
| **Stage 20B `9/32` Exact PGF `p`-value** | `S20B_RECON_ATOMIC_VAL32_EXACT_PGF_P` | `9/32 = 0.28125 (28.125%)`; $E[X] = 3338/900 = 3.708889$; $P(X \ge 9) = 0.0066371627$ | `28.1%` (or `28.125%`), `p = 0.006637` (`p = 0.00664`) | Computed via exact `fractions.Fraction` PGF convolution over `8x(1/4), 8x(1/9), 8x(1/16), 8x(1/25)`. | [`diag_receipt.json`](../stage20_rcg_rnd/results/colab_bf16/arm_B/diag_receipt.json) |
| **Stage 17A `13:11:40` Sign Test** | `S17_RA_A1_DECOMP_13_11_40` | $N=64, q_{\text{ok}}=66, N_2=13 \Rightarrow N_0=11, N_1=40$; two-sided $p = 0.8388202190$ | `13 : 11 : 40`, `p = 0.8388` | Exact rational binomial two-sided tail over $n = 24$ flipped twins. | [`stage17_route_a_bf16.json`](../stage17_route_ab/results/colab_bf16/stage17_route_a_bf16.json) |
| **Stage 19A `Diag2` Loss vs `ln(4)/12`** | `S19A_RECON_LOSS_VS_LN4_OVER_12` | $\ln(4)/12 = 0.11552453$; `Attn = 0.115083` (`-0.000442`), `AttnMLP = 0.117307` (`+0.001782`) | `~0.1155` vs `0.1151 / 0.1173` | Consistent with 4-way uniform entropy on 1/12-weighted `B2-comp`; downgraded per D2. | [`s19_track19a_diag.json`](../stage19_routec_bcont/results/colab_bf16/s19_track19a_diag.json) |
| **Stage 9A Corpus Exact Byte Sum** | `S9A_SDR_CORPUS_EXACT_BYTES` | `4,019,724,575 B` (exact sum of 30 entries in `inputs.json` & `stage21_o_results.json`) | Stage 21 README prose printed `4,019,724,800 B` (`+225 B`) | Canonical byte total locked to exact `4,019,724,575 B`. | [`inputs.json`](../stage9a/inputs.json) |

---

## 4. Stage 22 Strictly `PENDING` Endpoints (Zero Premature Claims)

All 10 Stage 22 endpoints below exist in [`evidence.jsonl`](evidence.jsonl) with `status: "PENDING"`, `value: null`, `source_artifact: null`, and `source_sha256: null`:

| Claim ID | Fleet / Track | Target Split (`SPLIT_REGISTRY.json`) | Denominator | Status | Governance / Gating Rule |
| :--- | :--- | :--- | ---: | :--- | :--- |
| `Stage22A_D0R` | Fleet-A (22A) | `stage22_d0r_fit16` | 16 | `PENDING` | Repaired `D0-R` capacity gate (staged S1->S2 / teacher-forced `SUM`). |
| `Stage22A_B2_COMP` | Fleet-A (22A) | `stage22_dev_gate64` | 64 | `PENDING` | 2-hop modular phase composition gate superseding Stage 19A `3/64` & `4/64`. |
| `Stage22A_NONDEG64` | Fleet-A (22A) | `stage22_b2_nondeg64` | 64 | `PENDING` | New non-degenerate 4-slot composition split (zero edge `0->3` parity leak). |
| `Stage22A_CF64` | Fleet-A (22A) | `stage22_cf64` | 64 | `PENDING` | Paired counterfactual intervention veto gate. |
| `Stage22A_ENG8` | Fleet-A (22A) | `stage22_eng8_regression` | 8 | `PENDING` | **Regression-only stress set** (never standalone confirmatory power claim). |
| `Stage22A_BLIND64` | Fleet-A (22A) | `stage22_blind64` | 64 | `PENDING` | One-shot HMAC-escrowed sealed `blind64` confirmatory endpoint. |
| `Stage22B_PHYS_HOST` | Fleet-B (22B) | `stage22_blind64` | 64 | `PENDING` | Stage 20C `EM2/MF` physical operator coupled to `Qwen3.5-4B` host. |
| `Stage22C_C1_C2` | Fleet-C (22C) | `stage22_atomic_dev32` | 32 | `PENDING` | Fresh continuous-interface C1/C2 development gate (disjoint from `stage20_atomic_val32`). |
| `Stage22C_ATOMIC_CONFIRM` | Fleet-C (22C) | `stage22_atomic_confirm32` | 32 | `PENDING` | Fresh one-shot confirmatory continuous atomic decoding split. |
| `Stage22C_COMPOSITION` | Fleet-C (22C) | `stage22_b2_nondeg64` | 64 | `PENDING` | Continuous-interface multi-hop composition gated behind `Stage22C_ATOMIC_CONFIRM`. |
