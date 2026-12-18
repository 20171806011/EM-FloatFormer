# EM-FloatFormer Archival Omnibus Index (`dad4d52c`)

- **Fixed-Version Anchor**: Commit `dad4d52c` (`dad4d52cc301e2cb288dadebe894aa4a3dbc91d2`, branch `research/stage10-obs-to-operator-v2` -> Stage 22 Fleet-E worktree `stage22/ledger`)
- **Single Canonical Numerical Source**: [`evidence.jsonl`](../../research/stage22_evidence/evidence.jsonl) (`100` records: `81 OBSERVED`, `6 DERIVED`, `3 FORMALLY_PROVED`, `10 PENDING`)
- **Governance & Audit Manifests**: [`CLAIM_LEDGER.md`](../../research/stage22_evidence/CLAIM_LEDGER.md) · [`BASELINE_MANIFEST.json`](../../research/stage22_evidence/BASELINE_MANIFEST.json) · [`SPLIT_REGISTRY.json`](../../research/stage22_evidence/SPLIT_REGISTRY.json) · [`FORMAL_THEOREM_MAP.json`](../../research/stage22_evidence/FORMAL_THEOREM_MAP.json)
- **Flagship Main Paper Skeleton**: [`EM_FLOATFORMER_MAIN_PAPER_SKELETON.md`](EM_FLOATFORMER_MAIN_PAPER_SKELETON.md)
- **Research Progress Log**: [`RESEARCH_PROGRESS.md`](../../docs/RESEARCH_PROGRESS.md) · [`INDEX.md`](../../docs/reports/INDEX.md)

---

## 1. Stage-by-Stage Archival Evidence Map (Stages 1 -> 21O + Stage 22 Fleet Plan)

| Stage / Program | Status at `dad4d52c` | Primary Artifact / Package | Headline Verified Outcome & Scope |
| :--- | :--- | :--- | :--- |
| **Stages 1–3 · Phase Boundaries & Constrained Encoders** | Archived | [Pluto Report](https://github.com/20171806011/EM-FloatFormer/blob/ade8333fb68126251a83e484b69b821b5d97bcea/research/realdata_pluto_qpsk/REPORT.md) · [CTTC Report](https://github.com/20171806011/EM-FloatFormer/blob/1887aee6de9649bc0dd8a4f05fe3c4542f3f6d77/research/realdata_cttc_qpsk/REPORT.md) | Established relative 2-bit / 4-bit phase cache boundaries and rotation-constrained encoders (`69.30%` vs `68.95%`, `+0.36 pp`, 95% CI `-0.49` to `+1.20`). |
| **Stages 8–10 · Observation-to-Operator & Formal Core** | Verified (`FORMAL_OK`) | [`stage8_math_optimal`](../../research/stage8_math_optimal/MANIFEST.sha256) · [`stage9a`](../../research/stage9a/SHA256SUMS) · [`stage10`](../../research/stage10/formal/Stage10TheoremSuite.lean) | Immutable `stage9a` tree (`3ea7965fe6fc6add59525401cccd5c1f39ff05e5`, 50 files, `inputs.json` exact `4,019,724,575 B`); Cloud Lean 4.36.0 Runs `46768239682` & `50266044723`. |
| **Stage 11 · Qwen3.5-4B Pilot** | Negative Closure | [`research/stage11_pilot/`](../../research/stage11_pilot/) | Honest stop `STOP_P3_LEVERAGE_FAILED` on Tier-2 P3 flag leverage. |
| **Stage 12 · Formal Bottlenecks (C1–C5)** | Verified (`FORMAL_OK`) | [`research/stage12_math/formal/`](../../research/stage12_math/formal/C1_RMSNormSaturation.lean) · [`ci_certs`](../../docs/ci_certs/stage12_math/stage12_math_C1.json) | 5 Lean 4.36.0 files (`13,259` LOC, `139` `theorem`, `158` `lemma`, `0` `sorry`); Cloud CI Run `47431585826`. |
| **Stages 13–14 · Open Signal, M3B & Phase 2 (`V2-A`..`V2-J`)** | Diagnostic / `NO_GO` | [`M3B_PHASE0_NEGATIVE_CLOSURE.md`](../../research/stage14_open_signal/results_stage15/M3B_PHASE0_NEGATIVE_CLOSURE.md) · [`v2j_a4_linux_arm05/README.md`](../../research/stage14_open_signal/v2j_a4_linux_arm05/README.md) | Separated `P0` invertibility from `P1` shallow legibility; `S_absorb` escaped saddle (`20/20`), but `v2i_s3` triggered 11 failure cells and `V2-J` remained `DIAGNOSTIC_HISTORY_ONLY / NO_GO`. |
| **Native I/Q × `Qwen2.5-0.5B` (`V37`..`V50`)** | Negative Closure | [`origin/research/emf-v44-v50-dec16`](https://github.com/20171806011/EM-FloatFormer/tree/81475836) · [Dot Postmortem](https://github.com/20171806011/EM-FloatFormer/tree/8ddcbbf5/research/dec16-dot-v42-v50-0p5b-postmortem) | Analytic inverse `100%` across V43–V45, while frozen 0.5B (`0/72`, `0/18`), full-FT 0.5B (`0/32`, all-zero -> `PRESENT R26`), and standalone 59.6k comparators V49–V50 (`0/18`) failed. |
| **Stage 15 · Track C + Reduced A (Zero-GPU)** | Closed (`0.0 CU`) | [`research/stage15_track_ca/README.md`](../../research/stage15_track_ca/README.md) · [`c5_first_round_0p5b_blind.json`](../../research/stage15_track_ca/results/c5_first_round_0p5b_blind.json) | Frozen 0.5B Gate 0a `32/32`, Gate 0b `0/32`, Gate 3 `0/32` (rectified `UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE`); `sps=1` 8 dB coherent C4 AUROC `0.9891`; sealed LV5 `q=0.02` `2b+1` (`0.7983`) > `3b` (`0.7288`). |
| **Stage 16 · Three-Track GPU + 4-Proc LV5** | Closed (`21.15 CU`) | [`research/stage16_three_tracks/README.md`](../../research/stage16_three_tracks/README.md) · [`track1_3col_bf16.json`](../../research/stage16_three_tracks/results/colab_bf16/track1_3col_bf16.json) | Track 1 (`0.5B/3B/4B`): Gate 0b reaches `32/32` at 3B/4B, yet unaligned zero-shot I/Q is `0/32` across all 3 columns. Track 2: frozen-host per-token 307D bridge `0/64` on all 3 hosts (negative closure). Track 3: 4-proc OS-isolated LV5 passed (`is_hardware_rf=false`). |
| **Stage 17 · Route B (`B0` + Frozen 4B) vs Route A (LoRA Raw IQ)** | Closed (`8.50 / 9.88 CU`) | [`research/stage17_route_ab/README.md`](../../research/stage17_route_ab/README.md) · [`stage17_route_b_bf16.json`](../../research/stage17_route_ab/results/colab_bf16/stage17_route_b_bf16.json) · [`stage17_route_a_bf16.json`](../../research/stage17_route_ab/results/colab_bf16/stage17_route_a_bf16.json) | Route B frozen 4B `B-Struct` `2/64, 4/64, 0/64` (`STRUCT_SEMANTIC_OR_REASONING_FAIL`); Route A raw IQ + `3.15M` LoRA `A1 = 13/64` FAIL (`13:11:40`, `p=0.8388`, `A2 = NOT_RUN`). |
| **Stage 18 · `B0` × Unlocked Host + Exploratory Test X** | Closed (`5.00 CU`) | [`research/stage18_operator_host/README.md`](../../research/stage18_operator_host/README.md) · [`stage18_summary.json`](../../research/stage18_operator_host/results/colab_bf16/stage18_summary.json) | Pre-registered Route B halted (`3/16 < 15/16`) and Route A halted (`136/136` think truncation at 128 tok); exploratory post-hoc Test X (`B-Struct + 3.15M 8L LoRA`) hit `fit 16/16, dev16 = 16/16, POWER_68 = 0/16` vs Test Y (`B-Cont 32L 30.47M`) `dev 0/16`. |
| **Stage 19 · Route C (19A) & Zero-Teacher `B-Cont` (19B)** | Closed (`11.08 CU`, CI `50158766356`, Lean `50074071574`) | [`research/stage19_routec_bcont/README.md`](../../research/stage19_routec_bcont/README.md) · [`stage19_summary.json`](../../research/stage19_routec_bcont/results/colab_bf16/stage19_summary.json) | 19A `dev_gate64`: `B1 = 64/64`, `B_ABST = 64/64`, `B2-jump = 63/64`, failed `B2-comp` (`3/64` Attn, `4/64` AttnMLP) & `ENG-8` (`4/8`, `1/8`). 19B `RND` (`0.022557`) vs `SVD` (`0.239955`, exact `10.6377x`, rounded `10.6195x`), both failed `fit16` flip gate; `blind64` untouched & retired. |
| **Stage 20A/B · Locked 10-ID `SUM` & Frozen `RND` (`EMFF-S20-21-A63-v1`)** | Closed (`5.68 CU` net, CI `50266044723`, Lean `50237236911`) | [`research/stage20_rcg_rnd/README.md`](../../research/stage20_rcg_rnd/README.md) · [`stage20_summary.json`](../../research/stage20_rcg_rnd/results/colab_bf16/stage20_summary.json) | Cloud Lean `4.36.0` Run `50237236911` verified `12` theorems (`7 + 5`, `FORMAL_OK`). Arm 20A `STOP_D0` (`AB 16/16, B1 7/16, B2 0/16`); Arm 20B `STOP_ATOMIC_ID` (`9/32 = 28.125%`, exact PGF `p = 0.006637`, `POWER_68 = 0/32`, `NULL_68 = 0/32`); `blind64` 100% untouched. |
| **Stage 20C · 3,456-Root CPU Physical Operator Pre-Audit** | `C_READY` (`0.0 CU`, CI `50232253697`) | [`research/stage20_pairformer_cpu/README.md`](../../research/stage20_pairformer_cpu/README.md) · [`stage20c_results.json`](../../research/stage20_pairformer_cpu/results/stage20c_results.json) | `F/MF/EM2 = 64/64` across all `54` `(grid, panel)` cells + `18` `C2 CF` cells (`p50 = 35.21 ms/page`); exact `54/54` ceiling tie with `SINGER` & `EDGE`; sharp separation vs `RAW` (`g=4 C2`: `p = 1.084e-19`), `LAG1`, `Q4` (`0 dB`), `LOOP_ONLY`, `B0_phys`. |
| **Stage 21-O · Historical Offline PlutoSDR / CTTC USRP X310 Archive Audit** | `ARCHIVED_OFFLINE_ONLY` (`0.0 CU`, CI `50232398323`) | [`research/stage21_realrf_archive/README.md`](../../research/stage21_realrf_archive/README.md) · [`stage21_o_results.json`](../../research/stage21_realrf_archive/results/stage21_o_results.json) | `30/30` files (`4,019,724,575 B`, `449,680,104` non-i.i.d. complex entries); CTTC pooled `r` AUROC `0.999171`, `f708_snr10` FER `0.9154`; Pluto stress `WILSON_REPLAY` `0.166814` vs `RANDOM_WOR_1024` `0.181838` (`1.5024 pp`); `FRESH_SHIELDED_OTA_8_4_8_PENDING`. |
| **Stage 22 · Six-Fleet Parallel Execution (A/B/C/D/E/F)** | `PENDING` (Fleet-E E0 Landed) | [`research/stage22_evidence/README.md`](../../research/stage22_evidence/README.md) · [`EM_FLOATFORMER_MAIN_PAPER_SKELETON.md`](EM_FLOATFORMER_MAIN_PAPER_SKELETON.md) | 10 Stage 22 endpoints strictly `PENDING` in `evidence.jsonl`; fresh disjoint splits (`B2_NONDEG64`, `CF64`, `atomic_dev32`, `atomic_confirm32`, sealed `blind64`) locked in `SPLIT_REGISTRY.json`. |

---

## 2. Prior LV5 Five-Paper Series & External Dataset DOI / Zenodo Map

### 2.1 Five Commit-Pinned LV5 Manuscripts (`origin/main @ a603b948`) & Reversible-Clock Preprint

> **DOI Integrity Note**: Exact SHA-256 digests and commit-pinned GitHub archival paths for all five LV5 manuscripts and the reversible-clock preprint are verified directly from Git objects (`a603b948` and `ccd53774`). Individual Zenodo record DOIs for the 2026-12-16 Zenodo uploads are NOT recorded in this repository checkout and are therefore explicitly marked `ZENODO_DOI_UNRECORDED_IN_REPO` rather than inferred or fabricated.

| Series ID | Title | Commit-Pinned Source (`origin/main`) | `.md` SHA-256 (16) | `.html` / `.pdf` SHA-256 (16) | Zenodo Record Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`01-online-memory`** | *Online Memory Beyond Predictive Rank* | [`01-online-memory.md`](https://github.com/20171806011/EM-FloatFormer/blob/a603b948/papers/lv5-dec13/01-online-memory.md) | `5011d59710792018` | `bec78d594b041db9` (`.html`) | Published 2026-12-16 (`ZENODO_DOI_UNRECORDED_IN_REPO`) |
| **`02-active-evidence`** | *What survives a destructive read? Exact memory costs for timed evidence and repair* | [`02-active-evidence.md`](https://github.com/20171806011/EM-FloatFormer/blob/a603b948/papers/lv5-dec13/02-active-evidence.md) | `d0a2717d6a372bcf` | `334e4cb7b94392ec` (`.html`) | Published 2026-12-16 (`ZENODO_DOI_UNRECORDED_IN_REPO`) |
| **`03-freshness-budgets`** | *When does seeing the next symbol count twice?* | [`03-freshness-budgets.md`](https://github.com/20171806011/EM-FloatFormer/blob/a603b948/papers/lv5-dec13/03-freshness-budgets.md) | `9e771920899aee88` | `855c86a9cd2a53c9` (`.html`) | Published 2026-12-16 (`ZENODO_DOI_UNRECORDED_IN_REPO`) |
| **`04-causal-composition`** | *What Must Survive a Memory Cut?* | [`04-causal-composition.md`](https://github.com/20171806011/EM-FloatFormer/blob/a603b948/papers/lv5-dec13/04-causal-composition.md) | `42d6374d2a7e2ae2` | `4b2227f76e702a76` (`.html`) | Published 2026-12-16 (`ZENODO_DOI_UNRECORDED_IN_REPO`) |
| **`05-safe-revision`** | *The Price of Never Writing a Wrong Bit* | [`05-safe-revision.md`](https://github.com/20171806011/EM-FloatFormer/blob/a603b948/papers/lv5-dec13/05-safe-revision.md) | `25af147d168fb6c8` | `ad5003e76a4423ec` (`.html`) | Published 2026-12-16 (`ZENODO_DOI_UNRECORDED_IN_REPO`) |
| **`reversible-clock`** | *Retention vs. Recomputation (Reversible Clock)* | [`retention-recomputation.pdf`](https://github.com/20171806011/EM-FloatFormer/blob/ccd53774/papers/reversible-clock/retention-recomputation.pdf) | — | `af356dc1422c371f` (`.pdf`) | Published 2026-12-16 (`ZENODO_DOI_UNRECORDED_IN_REPO`) |

### 2.2 Verified External Real-RF Archive DOIs (Cryptographically Locked in `research/stage9a/inputs.json`)

| Corpus | Verified Persistent Identifier | Archive Role in Stage 21-O | Exact Manifest Scope |
| :--- | :--- | :--- | :--- |
| **CTTC Indoor USRP X310 QPSK** | `https://doi.org/10.5281/zenodo.4895133` | `HISTORICAL_OFFLINE_ARCHIVE` / `ARCHIVE_REPLAY` | `9` captures × `{file_1.dat, file_2.dat}` + `config.txt` + `source_QPSK.dat` (`396,034,344` `<c8` entries). |
| **ADALM-PLUTO 850 MHz QPSK** | `https://doi.org/10.17632/k72b4pnc5g.1` | `HISTORICAL_OFFLINE_ARCHIVE` / `ARCHIVE_REPLAY` | `pluto/QPSKlink.mat` (`822,762,822 B`, `Rx_data [7560, 7096] complex128 = 53,645,760` entries). |
| **SDR OFDM Validation Archive** | `https://github.com/rikluost/sdr_ofdm_dataset_v1/tree/6f9821d6390d212884fea3d6621267ebe70c7246` | Verified in manifest & strictly quarantined | `ofdm/ofdm_valset_4_8_sdr.pth` (`27,684,430 B`, `zero_ofdm_contamination = true`). |

---

## 3. Negative Results & Early-Stop Catalog

Preserving falsifications and honest early stops with equal fidelity to positive findings is a core invariant of EM-FloatFormer:

1. **Stage 11 (`STOP_P3_LEVERAGE_FAILED`)**: Halted early when Tier-2 P3 flag leverage failed threshold.
2. **Stage 14 `M3B`, `V2-I` (`NO_GO`), `V2-J` (`DIAGNOSTIC_HISTORY_ONLY`)**: `v2i_s3` triggered 11 failing cells; `V2-J` Linux vs Windows basis `U` incompatibility remained unresolved (`H` half-width bias `-42.56` samples).
3. **Native I/Q × `Qwen2.5-0.5B` (`V37`–`V50`)**: Frozen 0.5B (`0/72`, `0/18`), full-FT 0.5B (`0/32`, all-zero collapse to `PRESENT R26`), and standalone 59.6k comparators (`0/18`) failed despite 100% analytic inverse recovery.
4. **Stage 15 C5 (`UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE`)**: Frozen 0.5B failed Gate 0b (`0/32`) and Gate 3 (`0/32`); round-1 verdict rectified in archived JSON.
5. **Stage 16 Track 1 (`0/32` × 3 hosts) & Track 2 (`0/64` × 3 hosts)**: Scaling frozen hosts to `3B`/`4B` solved text-numeric Gate 0b (`32/32`) but left unaligned zero-shot I/Q at `0/32`; verified-gradient per-token 307D Rank-32 residual bridges stalled at `ln 2` (`0/64` blind across all 3 hosts).
6. **Stage 17 Route B (`STRUCT_SEMANTIC_OR_REASONING_FAIL`) & Route A (`A1 = 13/64`, `A2 = NOT_RUN`)**: Frozen non-thinking 4B could not read `B0` tables (`2/64, 4/64, 0/64`); unlocking 8L LoRA on raw IQ failed `A1` (`13:11:40` linear sign-flip response) and halted `A2`.
7. **Stage 18 Route B (`3/16` early stop) & Route A (`136/136` think truncation)**: Fixed `B-Cont` + 8L LoRA stalled at `3/16` (even 32L `30.47M` Test Y scored `dev 0/16`); natural CoT exceeded 128 tokens on `136/136` smoke queries.
8. **Stage 19A (`B2-comp 3/64` Attn, `4/64` AttnMLP; `ENG-8 4/8, 1/8`) & Stage 19B (`fit16` flip fail)**: Single-pass `B-Struct` LoRA mastered 1-hop (`B1 64/64`, `B_ABST 64/64`) and 5-page jump (`63/64`), but stalled on 2-hop composition (`loss ~ ln(4)/12`); pure continuous `RND` and `SVD` both failed `fit16` flip gates.
9. **Stage 20A (`STOP_D0`: `AB 16/16, B1 7/16, B2 0/16`) & Stage 20B (`STOP_ATOMIC_ID`: `9/32`)**: Simultaneous 6-pool detached self roll-in without S1 warmup failed D0 capacity; frozen `RND` yielded above-chance (`p = 0.006637`) yet sub-threshold (`9/32 < 29/32`) atomic generalization.
10. **Stage 20C Suite 5 Honest Stress Boundaries**: `F/MF/EM2` cleanly abstains (`0/64`, `0` false accepts) under heavy single-slot fading (`amp 0.25..0.60`), and non-overlapping equal-amplitude multiscale sweeps exhibit flat normalized scale scores (`15..20/64` exact scale, `0` pair-23 false accepts).
11. **Stage 21-O CTTC Cross-SNR Saturation & Level-2 Literal Fail-Closed**: Single-capture cyclic LOCO saturated triggers at `100%/0%` (`SER = 0.134212` across all matched-`k` arms); literal sec. 8.2 receiver failed closed on `ZERO_PHASE` by catching complex LS `dc0` and header-gate amplitude-to-phase leakage.

---

## 4. Claim Applicability Boundaries

All manuscripts and summaries derived from this omnibus MUST obey:
- [`research/stage22_evidence/CLAIM_LEDGER.md`](../../research/stage22_evidence/CLAIM_LEDGER.md) (Mandatory Astra 6.3 Section 2.3 downgrades **D1–D8** and arithmetic reconciliations).
- [`research/stage22_evidence/SPLIT_REGISTRY.json`](../../research/stage22_evidence/SPLIT_REGISTRY.json) (Strict split lifecycle enforcement: Stage 19 `blind64`/`dir64` retired, `ENG-8` regression-only, Stage 20B `atomic_val32` permanently frozen as historical regression, Stage 22 fresh disjoint splits `B2_NONDEG64`, `CF64`, `atomic_dev32`, `atomic_confirm32`, sealed `blind64`).
- [`research/stage22_evidence/FORMAL_THEOREM_MAP.json`](../../research/stage22_evidence/FORMAL_THEOREM_MAP.json) (Strict separation of Lean LOC `28,505`, helper `lemma` count `328`, and headline `theorem` count `512`).

---

## 5. Offline Reproduction & Verification Commands (Zero Local Lean / Zero GPU)

```bash
# 1. Regenerate Stage 22 canonical evidence ledger, manifests, and SHA256SUMS
python -B research/stage22_evidence/build_evidence_ledger.py --write-sha256sums

# 2. Run Stage 22 evidence integrity, reproducibility, pending-slot & hygiene suite
python -B -m unittest -v research.stage22_evidence.tests.test_stage22_evidence

# 3. Run repository-wide manifest, Stage 9A immutability, and hygiene gate
python -B scripts/ci/verify_manifests_and_hygiene.py

# 4. Run Stage 19, 20A/B, 20C, and 21-O CPU contract test suites
python -B -m unittest -v research.stage19_routec_bcont.tests.test_stage19_routec_bcont
python -B -m unittest -v research.stage20_rcg_rnd.tests.test_stage20_rcg_rnd
python -B -m unittest -v research.stage20_pairformer_cpu.tests.test_stage20c
python -B -m unittest -v research.stage21_realrf_archive.tests.test_stage21_o
```
