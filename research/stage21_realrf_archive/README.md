# Stage 21-O (`HISTORICAL_OFFLINE_ARCHIVE`) Locked Verification Package

> **PROVENANCE & GATE STATUS (`EMFF-S20-21-A63-v1`)**
> - **Provenance**: `HISTORICAL_OFFLINE_ARCHIVE` (ADALM-PLUTO 850 MHz QPSK & CTTC Ettus USRP X310 433/708/2450 MHz QPSK)
> - **Evaluation Mode**: `ARCHIVE_REPLAY` (non-blind offline replay & archive verification; `IS_BLIND = false`)
> - **Fresh Bench Status**: `FRESH_SHIELDED_OTA_8_4_8_PENDING` (**zero fresh shielded OTA bench captures claimed**)
> - **Gate Status**: `BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS`
> - **Resource Accounting**: `ZERO_FABRICATED_JOULES = true` (strictly wall time, sealed bit widths, and exact billed read counts)

Drop-in repo-ready package implementing all locked Stage 21-O requirements of `EMFF-S20-21-A63-v1` (sec. 7, sec. 8.2, sec. 9.1, and sec. 9.2) for `research/stage21_realrf_archive/`.

---

## Package Layout

| File | Responsibility |
| :--- | :--- |
| [`__init__.py`](__init__.py) | Public package exports and locked contract provenance constants. |
| [`archive_intake.py`](archive_intake.py) | Read-only fail-closed (`BLOCKED_INTAKE`) SHA-256 verification of all 30 Stage 9A corpus files, exact sample-count verification (`449,680,104` complex entries), non-blind format fixtures (endianness, transpose, Barker-26, Gray QPSK, `f433_snr{0,20}` odd bit-alignment, zero OFDM contamination), and sec. 2.1 public RNG derivation. |
| [`o_reproduction_and_corrected.py`](o_reproduction_and_corrected.py) | `O-reproduction` (M2 historical replay ledger), `O-corrected` (exact sec. 7 CTTC 9-fold cyclic LOCO + Pluto 20-column clustered natural/stress + 8-bin Beta(1/2, 1/2) posterior calibration + exact matched-$k$ billing controls with `1,024` WOR draws via `order:replay:j`), and sec. 8.2 Two-Level Anti-Shortcut Audit (`10,000` whole-cluster bootstrap CIs via `order:cluster`). |
| [`lv5_identifiability_and_frechet.py`](lv5_identifiability_and_frechet.py) | Exact sec. 9.1 R22/R26 Frechet interval infimum power & `2,703 / 8,689` (`alpha=0.025`), `3,630 / 11,746` (`alpha=1/600`) certificates; exact sec. 9.2 R27 `(307,333,333,627)/1600` counterexample, 3-witness `z`-inversion, exhaustive 16-function `F(W1,W2)` invariance, `1+1i` non-collinear Wilson loop, common-fault 3-copy rejection even at `100%` agreement, `SealedMemoryChannel`, and real USRP X310 verification. |
| [`run_stage21_o.py`](run_stage21_o.py) | End-to-end CLI entrypoint writing [`results/stage21_o_results.json`](results/stage21_o_results.json) (100% finite JSON, zero host paths/usernames). |
| [`tests/test_stage21_o.py`](tests/test_stage21_o.py) | Standalone unit, mathematical-certificate, artifact-integrity, manifest, and repository-hygiene test suite (runs cleanly in CI without requiring the 4 GB SDR archive cache). |
| [`results/stage21_o_results.json`](results/stage21_o_results.json) | Complete real-hardware execution artifact (`30/30` SHA-256 verified, 100% finite JSON). |
| [`SHA256SUMS`](SHA256SUMS) | Exact LF-normalized SHA-256 digest manifest for every file in this package. |

---

## Verified Real-Hardware Execution Summary

All results below are recorded in [`results/stage21_o_results.json`](results/stage21_o_results.json) (`333.84 s` total wall time, `PROVENANCE = "HISTORICAL_OFFLINE_ARCHIVE"`, `EVAL_MODE = "ARCHIVE_REPLAY"`):

### 1. Archive Intake & Non-Blind Format Fixtures (sec. 7)
- **Cryptographic Manifest (`30/30` files)**: Every file listed in `research/stage9a/inputs.json` (`4,019,724,800` bytes total) passed read-only byte-length and SHA-256 verification (`status = "INTAKE_PASSED"`). Any mismatch raises `BlockedIntakeError("BLOCKED_INTAKE: ...")`.
- **Exact Complex Entry Counts**: `53,645,760` (`pluto/QPSKlink.mat` `Rx_data [7560, 7096] complex128`, NOT assumed raw ADC) + `396,034,344` (`9` CTTC captures × `{file_1.dat, file_2.dat}` × `22,001,908` `<c8`) = **`449,680,104`** complex entries (explicitly noted: oversampled/filtered archive entries, NOT independent samples).
- **Structural Fixtures (`all_passed = true`)**: Verified `<c8` vs `>c8` endianness across all 9 CTTC captures, Pluto non-transposed axis-0 lag-2520 periodic correlation (`min = 0.9994`), exact Barker-26 header alignment (`0.0%` payload SER on 16-column fixture), Gray QPSK adjacent Hamming distance `1` / opposite `2`, `f433_snr{0,20}` odd bit-alignment (`bit_alignment = 1`, exact theoretical `2:1` 1-bit-shift match ratio across all 9 captures), and **`zero_ofdm_contamination = true`** (`ofdm/ofdm_valset_4_8_sdr.pth` verified in manifest and strictly excluded from all time-domain QPSK streams).

### 2. `O-reproduction` vs `O-corrected` (sec. 7)

#### 2.1 `O-reproduction` (M2 Historical Replay Ledger)
- Cleanly reproduces M2's `1,458`-packet CTTC replay ledger (`SER_p1 = 0.181507`, `SER >= 0.05` `dd_unit` AUROC `= 0.999764`, `f708_snr10` within-capture FER AUROC `= 0.890557` vs `dd_evm = 0.525120`, `pow0_b4_amp` shortcut `= 0.975315`, `pow0_b4_unit = 0.500000`, `powr_b4_unit = 0.500257`, nominal 20% trigger rate `294/1458 = 20.16%`, `SER -> 0.171596`, natural Pluto FER discrimination strictly `"NA"`). Explicitly carries all sec. 7 replay caveats (soft MRC, non-disjoint loop reuse, nominal-vs-actual random `k` mismatch).

#### 2.2 `O-corrected` (Exact Astra 6.3 sec. 7 Specification)
- **CTTC USRP X310 (`9`-fold cyclic LOCO, `2,124` test pairs, non-reused loop pairs `(0,1),(2,3),(4,5),(6,7)`, disjoint TX slices `[0,200k)`, `[210k,310k)`, `[334096,455k)`, `16`-sym offline reference + `240` payload)**:
  - Pooled `r` (`dd_unit`): `SER >= 0.05` AUROC = **`0.999171`**, `FER` AUROC = **`0.987188`**, 8-bin Beta(1/2, 1/2) 10-bin **ECE = `0.017781`** (`5.8×` lower than `dd_evm = 0.103058`), **Brier = `0.015909`** (vs `dd_evm = 0.059167`), effective coverage = **`86.35%`** (`f708_snr0` at `-3.2 dB` fails closed at `0.0%` coverage under sec. 8.2's strict `PMR >= 12` + 8-packet int16 prior gate).
  - Per-frequency `SER >= 0.05` AUROC (`r`): `433 MHz = 0.9987`, `708 MHz = 0.9976`, `2450 MHz = 1.0000`.
  - Within-capture real USRP beat spur (`f708_snr10`, fold 4): `r` achieves **`SER >= 0.05` AUROC = `0.9675`** and **`FER` AUROC = `0.9154`** vs `dd_evm = 0.5812` (**`+33.42 pp`**).
  - **Honest Cross-Capture Calibration Finding (`matched_k`)**: Under single-capture cyclic `calib = (c+1)%9` ordered `(freq_asc, snr_asc)`, the 80th linear quantile calibrated on a single SNR capture triggers `100%` (`k = 236/236`) on all 6 `snr0`/`snr10` captures and `0%` (`k = 0/236`) on all 3 `snr20` captures (`total_k = 1,416 / 2,124 = 66.67%`). Consequently, all exact per-capture matched-$k$ arms (`WILSON_REPLAY`, `FIXED_FIRST_K`, `RANDOM_WOR_1024`, `HINDSIGHT`) yield identical pooled `SER = 0.134212` (vs `NO_READ = 0.173982`) — directly illustrating sec. 7's warning against conflating cross-SNR ranking with within-session calibrated utility.
- **PlutoSDR (`fit [0,4000)`, `calib [4020,5020)`, `test [5040,7080)`, `20`-column batches, natural vs stress strictly separated)**:
  - **Natural Unmodified (`2,040` test columns)**: `100.0%` coverage, `0.00%` SER / FER, `SER >= 0.05` & `FER` AUROC strictly **`"NA"`** (separate high-EVM diagnostic AUROC = `0.7255`).
  - **Calibrated Physical Stress (`2,040` test columns, `102` batches of `20`)**: `r` achieves **`SER >= 0.05` AUROC = `0.973132`** (vs `dd_evm = 0.963726`), **`FER` AUROC = `0.988115`** (vs `dd_evm = 0.983811`), **ECE = `0.002483`** (`5.1×` lower than `dd_evm = 0.012603`). Under exact per-batch matched-$k$ controls (`k = 474 / 2,040 = 23.24%`): **`WILSON_REPLAY` SER = `0.166814`** vs `RANDOM_WOR_1024 = 0.181838 [0.1795, 0.1842]` (**`-1.50 pp`**), `FIXED_FIRST_K = 0.186799` (**`-2.00 pp`**), `NO_READ = 0.200696` (**`-3.39 pp`**), and `HINDSIGHT_TRUE_GAIN_UPPER_BOUND = 0.144157`.

### 3. Two-Level Anti-Shortcut Audit (sec. 8.2, `10,000` Cluster Bootstraps)

| Corpus & Target | Level 1 (`ZERO_PHASE` `dd/b4` \| `RAND_PHASE` 95% CI \| Amp Check) | Level 2 Literal sec. 8.2 (`ZERO_PHASE` \| `RAND_PHASE` Cov.) | Level 2 Phase-Pure Diagnostic (`ZERO_PHASE` `dd/b4`) |
| :--- | :--- | :--- | :--- |
| **CTTC `SER >= 0.05`** (`9` cap clusters) | **`0.500000 / 0.500000`** \| `0.4915 [0.4726, 0.5098]` (**PASS**) \| `0.9955` | `0.502443` (`61.0%` cov) \| `0.500000` (`0.0%` cov) (**FAIL-CLOSED**) | **`0.500000 / 0.500000`** (`100%` cov, **PASS**) |
| **CTTC `FER`** (`9` cap clusters) | **`0.500000 / 0.500000`** \| `0.5061 [0.4859, 0.5269]` (**PASS**) \| `0.9801` | `0.466238` (`61.0%` cov) \| `0.500000` (`0.0%` cov) (**FAIL-CLOSED**) | **`0.500000 / 0.500000`** (`100%` cov, **PASS**) |
| **Pluto Stress `SER >= 0.05`** (`102` batches) | **`0.500000 / 0.500000`** \| `0.5016 [0.4771, 0.5264]` (**PASS**) \| `0.9632` | `0.465010` (`100%` cov) \| `0.500000` (`0.0%` cov) (**FAIL-CLOSED**) | *(RRC Barker-26 envelope timing channel)* |
| **Pluto Stress `FER`** (`102` batches) | **`0.500000 / 0.500000`** \| `0.5000 [0.4746, 0.5246]` (**PASS**) \| `0.9838` | `0.465642` (`100%` cov) \| `0.500000` (`0.0%` cov) (**FAIL-CLOSED**) | *(RRC Barker-26 envelope timing channel)* |

- **Critical Level-2 Finding (Fail-Closed as Designed by sec. 8.2)**: While Level 1 passes cleanly with exact `0.500000` on both `dd_unit` and `b4_unit`, running raw `ZERO_PHASE = sqrt(P) + 0i` through the literal sec. 8.2 receiver exposes two genuine receiver-level amplitude-to-phase channels: (1) fitting complex LS `y = h*p + dc` to real `sqrt(P)` produces nonzero `Im(dc0)` that manufactures amplitude-dependent phase, and (2) the `< 0.35` demeaned header correlation gate (plus Pluto's 20-sps RRC envelope dips at Barker-26 reversals) yields SNR-dependent pass rates. Stripping complex `dc0` and header-gate amplitude leakage restores CTTC Level-2 `ZERO_PHASE` to exact **`0.500000 / 0.500000`** (`100%` coverage).
- **Digital C4 Twins & 5-Page Jump Stars**: `100%` byte-identical twins (`59/59` CTTC, `64/64` Pluto), `0/N` strict on `B1`, `B_ABST`, and 5-page `B2` jump stars, and exact **`0.500000`** directional AUROC on both `ZERO_PHASE` and canonical-`P` `RAND_PHASE`.

### 4. LV5 Exact Numerical & Real-USRP Verification (sec. 9.1 & sec. 9.2)
- **sec. 9.1 (R22 / R26 Frechet Exact Check)**: Verified `A = 0.8` risks (`d=0.15`: `0.149975 / 0.212251`, `Delta = 0.062277`, `Q = 0.362226`; `d=0.50`: `0.250687 / 0.212251`, `Delta = 0.038435`, `Q = 0.462938`), exact integer Pascal `c_m` Frechet interval infimum power (`>= 0.9992` across all 4 contract points), and R26 certificates: **`2,703 / 8,689`** at `alpha = 0.025` (exact Frechet McNemar minimums `1,005 / 3,339`) and **`3,630 / 11,746`** at `alpha = 1/600` (exact Frechet McNemar minimums `1,681 / 5,614`).
- **sec. 9.2 (R27 Identifiability & Common-Fault Falsification)**: Verified exact `(307, 333, 333, 627)/1600` 2-witness non-identifiability (`max_diff = 5.55e-17`), stable-state calibration `d = h1*h2/(h1*h2 + C12)`, 3-witness `z`-inversion recovery (`B = 357/32000 -> 0.15`, `B = 0 -> 0.50`), exhaustive 16-function Boolean `F(W1,W2)` invariance (`max TV = 5.55e-17`), non-collinear `z1=(1,0), z2=(1,1), z3=(1,i)` loop **`= 1 + 1i`** with local `U(1)`/`C4` gauge invariance, and **common-fault 3-copy rejection (`MODEL_UNKNOWN`) even at `100.0%` 3-way agreement** (where naive moment inversion falsely returns `0.1485` for true `d = 0.50`).
- **Real USRP X310 Verification**: Verified 2-witness indistinguishability (`chi2 p = 0.556`) vs 3-witness separation (`chi2 p = 0.0115`), weak-signal matched-SNR fail-closed `MODEL_UNKNOWN`, Fréchet bounds satisfied on `9/9` real CTTC captures (`pooled rho_pair = +0.8289`, `ZERO_PHASE = 0.500000`), and within-coherence-time (`0.256 ms`) R22 Early/Late reversal under strict 2-bit `SealedMemoryChannel` (`f433_snr0` `d=0.00`: `EARLY_PILOT` `6.52%` vs `11.00%` reversing to `LATE_PILOT` `26.93%` vs `11.00%` at `d=0.50`; `f708_snr10` `d=0.00`: `EARLY_PILOT` `0.62%` vs `0.73%` reversing to `LATE_PILOT` `26.00%` vs `0.73%` at `d=0.50`).

---

## Reproducing Locally

```bash
# Run unit, mathematical-certificate, artifact, manifest, and hygiene tests (no SDR binaries needed):
python -B -m unittest discover -s tests -v

# Re-run full real-hardware verification (requires local Stage 9A SDR archive cache):
python -B run_stage21_o.py --repo-root <path-to-repo> --data-cache <path-to-sdr-cache>
```
