# Stage 21 Real-RF Paper B v2 (`PB-v2`) Replay & `LV5-ANG-v1` Coax Protocol

> **PROVENANCE & GATE STATUS (`EMFF-S22-PBV2-LV5ANG-v1`)**
> - **Provenance**: `HISTORICAL_OFFLINE_ARCHIVE` (`EVAL_MODE = "ARCHIVE_REPLAY"`)
> - **Coax Addendum Mode**: `CONTROLLED_CABLED_RF` (`LV5-ANG-v1`, strictly separate from OTA)
> - **Fresh Shielded OTA Status**: `FRESH_SHIELDED_OTA_8_4_8_PENDING = true`
> - **Gate Status**: `BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS`
> - **Resource Accounting**: `ZERO_FABRICATED_JOULES = true`
> - **Archive Immutability**: Leaves `research/stage21_realrf_archive/` completely untouched.
> - **Committed Artifact Mode**: [`results/stage21_o_v2_synthetic_audit.json`](results/stage21_o_v2_synthetic_audit.json) is explicitly stamped `DATA_SOURCE = "SYNTHETIC_REPLAY_AUDIT_NO_RAW_SDR_CACHE"` and `REAL_RF_VERIFIED = false` because the 4 GB SDR archive cache (`EMFF_DATA_CACHE`) is not mounted in this environment. Running [`run_stage21_o_v2.py`](run_stage21_o_v2.py) on a host with `EMFF_DATA_CACHE` automatically executes real-RF verification on `QPSKlink.mat` and CTTC USRP X310 captures.

---

## Package Layout

| File | Responsibility |
| :--- | :--- |
| [`__init__.py`](__init__.py) | Public package constants (`SPEC_ID`, `PROVENANCE`, `EVAL_MODE`, `COAX_PROTOCOL_MODE`, `ZERO_FABRICATED_JOULES`, `FRESH_SHIELDED_OTA_8_4_8_PENDING`). |
| [`pb_v2_replay.py`](pb_v2_replay.py) | Fixes all Stage 21-O defects: (a) `loop_matched_preseal=True` + L996 audit tag, (b) Pluto L2 real-axis zero-crossing ablation (`dc/hdr/ucfo ± unit_barker`), (c) full `102/102` batch ledger + `1,024` WOR draws + paired `102`-cluster Wilcoxon, (d) `9 × 2` estimator × binning matrix (`{r, r_mag, r_phi, b4_r_phi, Moose, Fitz, Kay, soft_LLR, dd_evm}` × `{fixed SEC83, adaptive 8-quantile}`), (e) nested 5-fold CV Pareto `VoI(r)` (`w_ser=0.5` pre-registered + `[0,1]` curve + auto-downgrade to `SER_TAIL_ONLY`), (f) upfront honest disclosures + `EMFF_DATA_CACHE` auto-detection & synthetic audit mode. |
| [`run_stage21_o_v2.py`](run_stage21_o_v2.py) | CLI runner supporting `--mode auto|real|synthetic`, emitting pure-LF, UTF-8 (no BOM), strictly finite JSON with zero host paths. |
| [`lv5_ang_v1_spec.py`](lv5_ang_v1_spec.py) | Complete executable specification & signal-synthesis harness for the `25–30 min` single-coax `LV5-ANG-v1` protocol (`500 ksym/s`, `8,470` frames total across Blocks A–D). |
| [`tests/test_stage21_realrf_v2.py`](tests/test_stage21_realrf_v2.py) | Standalone unit, invariant, downgrade-logic, CLI, and hygiene test suite (runs cleanly without raw SDR files). |
| [`results/stage21_o_v2_synthetic_audit.json`](results/stage21_o_v2_synthetic_audit.json) | Full `102`-batch synthetic replay audit (`1,024` WOR, `10,000` cluster bootstraps, `LV5-ANG-v1` Blocks A–D); `REAL_RF_VERIFIED = false`. |
| [`SHA256SUMS`](SHA256SUMS) | POSIX-sorted pure-LF SHA-256 manifest covering every file in this package (excluding `SHA256SUMS`). |

---

## Upfront Honest Disclosures (Archived Stage 21-O Baseline)

1. **`dd_unit` $\mathbb{CP}^0$ Collapse (`r == r_mag`)**: On archived CTTC X310 (`2,124` pairs), `r - r_mag = 0.000000e+00` identically on `SER >= 0.05` (`0 / 1,033,595` discordant pairs, `ECE = 0.017781`, `Brier = 0.015909`; `+3 / 1,126,163` on `FER`). On Pluto Stress (`2,040` cols), `r_mag` beats `r` slightly (`-3 / 966,959`). Hard-slicing single-antenna QPSK projects onto $\mathbb{CP}^0$; genuine angular holonomy requires un-sliced multi-segment waveforms (`LV5-ANG-v1` Block C).
2. **Pluto `dd_evm` Brier Tradeoff**: Archived `dd_evm` Brier (`0.069093`) is **`20.71%` lower** than `r` (`0.087135`, i.e., `r` is `+26.11%` higher).
3. **Pluto `WILSON_REPLAY` FER Tradeoff**: Archived fixed-`q80` `WILSON_REPLAY` improves Pluto `SER` by `-1.50 pp` (`0.166814` vs `0.181838`) but **worsens `FER` by `+3.02 pp`** (`0.757843` vs `0.727618`). `PB-v2` gates any FER claim behind nested 5-fold CV Pareto `VoI(r)` with automatic downgrade to `SER_TAIL_ONLY` whenever FER fails to beat `RANDOM_WOR_1024` at `p < 0.05`.
4. **Fixed `SEC83` Bin-0 Trap**: `SEC83_R_BIN_EDGES[0] = [0, 0.05)` traps ~99% of CTTC packets in bin 0 (`f433_snr0 r_phi ECE = 0.827284`, pooled `0.238613`; `b4_r_phi = 0.024605` rescales variance `16×`).
5. **Stage 21-O `L1014`, `L996`, & `r27` Audit Records**: Legacy `lv5_identifiability_and_frechet.py:1014` averaged `3` loops (`+4.7712 dB`) before sealing `EARLY_PILOT` vs `1` loop for `LATE_PILOT` (`f433_snr0` gap `+4.48 pp`); `L996` applied `y_new = -y_new` in host RAM rather than hardware TX; archived `r27` `world_H` (`d=0.50`) estimates `d_hat = 0.638619` (`B = -0.002594`) while weak-signal matched-SNR (`f2450_snr10` vs `f708_snr10`) fails closed as `MODEL_UNKNOWN` (`c13 = -0.004899`, `B = +0.001803`, `agreement_3way = 0.2765`).

---

## Verified Synthetic Replay Audit Summary (`REAL_RF_VERIFIED = false`)

- **Fix (a) `loop_matched_preseal=True`**: Legacy `3`-loop `d=0.00` gives `EARLY = 0.2218` vs `LATE = 0.3123` (`+4.7712 dB` confound); matched `1`-loop gives `EARLY = 0.3143` vs `LATE = 0.3123` (`0.0000 dB` advantage), cleanly reversing at `d=0.50` (`0.4530` vs `0.3121`, `LATE_PILOT`).
- **Fix (b) Pluto L2 Real-Axis Zero-Crossing Ablation (`102` batches, `2,040` cols, `10,000` cluster bootstraps)**:
  - `literal_sec82` (`dc=T, hdr=T, ucfo=F`): `ZERO_PHASE = 0.455160` (FAIL; `13,318` negative samples after `Re(dc0)` subtraction, `min = -1.7200`).
  - `dc=T, hdr=F, ucfo=T`: `ZERO_PHASE = 0.433591` (FAIL).
  - `dc=F, hdr=F, ucfo=T, stdBarker` & `unitBarker`: **`ZERO_PHASE = 0.500000`, `uniq = 1`, `cov = 1.000`**, `RAND_PHASE` 95% CI `[0.5, 0.5]` (**PASS**).
- **Fix (c) Full `102/102` Batch Ledger + `1,024` WOR + `102`-Cluster Wilcoxon**: Fixed-`q80` reproduces the tradeoff (`SER delta = -1.37 pp`, `p = 9.11e-19`; `FER delta = +3.50 pp`, `p = 1.0`).
- **Fix (d) `9 × 2` Estimator × Binning Matrix**: Under fixed `SEC83`, `r_phi`, `Moose`, `Fitz`, and `Kay` trap `100.0%` of packets in bin 0; adaptive 8-quantile bins reduce max bin occupancy to `0.143–0.246` and achieve adaptive `ECE < 0.05` across `r` (`0.0330`), `r_mag` (`0.0329`), `r_phi` (`0.0438`), `b4_r_phi` (`0.0277`), `Moose` (`0.0499`), `Fitz` (`0.0377`), `soft_LLR` (`0.0387`), and `dd_evm` (`0.0379`).
- **Fix (e) Nested 5-Fold CV Pareto `VoI(r)` (`w_ser = 0.5`)**: Synthetic audit improves both `SER` (`-0.44 pp`, Wilcoxon `p = 4.47e-6`, MC `p = 0.000976`) and `FER` (`-5.32 pp`, Wilcoxon `p = 1.80e-15`, MC `p = 0.000976`). Unit tests verify automatic downgrade to `SER_TAIL_ONLY` on both null-FER and anti-correlated tradeoff inputs.

---

## `LV5-ANG-v1` Single-Coax Protocol Summary (`8,470` Frames, `25–30 min` @ `500 ksym/s`)

- **Block A (`2,846` frames, `N <= 1200`)**: Strict `2b (R=0)` vs `2b+1 (fresh reread)` vs `3b (R=0)` (`p_old=0.10`, `q ∈ {0.02: 1184, 0.10: 1200 TOST ±0.02, 0.25: 462}`), verified via Track-3 CRC32/SHA-256 ACK chains.
- **Block B (`4,744` frames, `N <= 3339`)**: Loop-matched `1`-loop pre-seal with real TX `180° / +90°` phase flip (explicitly raises `ValueError` on `ram_flip=True`), `A=0.8`, `d ∈ {0.00: 400, 0.15: 1005, 0.50: 3339}`.
- **Block C (`480` frames, `L=60/blk`, `20 dB`, `N=160/arm`)**: Un-sliced `0 dB` PAPR `3blk-QPSK CURVED(+)/(-)` (strict triangle-by-triangle iso-radial pair) + mean-iso-radial auxiliary `FLAT(0) k=(4,5,29)` + `dd_unit` negative control (`0.0`).
  - Noiseless: `Δ|W_c| = 0.0`, `Δr_mag(+,0) = 0.0`, `Δr(+,0) = +0.086335`, `|ΔΦ(+,-)| = 1.854590 rad`, `dd_unit = 0.0`.
  - `20 dB` AWGN: `Δr_mag(+,0) = -0.000633`, `Δr(+,0) = +0.082628`, `|ΔΦ(+,-)| = 1.853683 rad`, `ρ_rad = 1.000`, `dd_unit = 0.0`.
- **Block D (`400` cal frames)**: 3-chain witness calibration (rejecting 3-copy common fault), global CFO `{0, 0.02, 0.15}` Bargmann isometry, diff-CFO ramp guard (`L=52 @ Δω=0.04`: `2.08 < 2π/3`, no flip; `L=53` and `L=60` flip), and ISI margin test around `ε_crit = 0.122180` (`matched-RC = 0.04396 < 0.122180` vs `TX-RRC = 0.44957` and `0.5-sym = 1.87276`).

---

## Reproducing Locally

```bash
# Run unit tests (no 4 GB SDR archive required):
python -B -m unittest discover -s research/stage21_realrf_v2/tests -v

# Auto-detect EMFF_DATA_CACHE (real archive) or fall back to deterministic synthetic audit:
python -B research/stage21_realrf_v2/run_stage21_o_v2.py --mode auto

# Force real-archive verification (requires EMFF_DATA_CACHE and read-only research/stage9a):
python -B research/stage21_realrf_v2/run_stage21_o_v2.py --mode real --data-cache <path> --repo-root <repo>
```
