# Stage 21 Live Local Real-RF `PB-v2` Data Discovery & Forensic Audit

> **PROVENANCE & HONESTY STATUS (`EMFF-S22-Q26-REALRF-LIVE-AUDIT-v1`)**
> - **Status**: `CACHE_ABSENT_ARCHIVE_FORENSICS_ONLY` (`REAL_RF_VERIFIED = false`)
> - **Provenance**: `HISTORICAL_OFFLINE_ARCHIVE` (`EVAL_MODE = "ARCHIVE_FORENSIC_AUDIT"`)
> - **Fresh Shielded OTA Status**: `FRESH_SHIELDED_OTA_8_4_8_PENDING = true`
> - **Gate Status**: `BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS`
> - **Resource & Data Integrity**: `ZERO_FABRICATED_JOULES = true` · `ZERO_FABRICATED_RF_DATA = true`
> - **Immutability**: Strictly read-only on `research/stage21_realrf_archive/`, `research/stage21_realrf_v2/`, and `research/stage9a/`.

---

## Why This Package Exists

On hosts where the 4.02 GB raw SDR archive (`EMFF_DATA_CACHE`) is mounted, [`audit_realrf_archive_and_cache.py`](audit_realrf_archive_and_cache.py) executes live `PB-v2` replay (`loop_matched_preseal=True`, Pluto L2 real-axis zero-crossing ablation, `102/102` batches + `1,024` WOR draws, adaptive 8-quantile ECE, nested 5-fold Pareto `VoI`) and emits `live_pb_v2_receipt.json` (`LIVE_PB_V2_REPLAY_VERIFIED`).

On this host, `EMFF_DATA_CACHE` is unset and zero raw SDR files (`.mat`, `.iq`, `QPSKlink.mat`, `source_QPSK.dat`, `file_1.dat`, `file_2.dat`, `ofdm_valset_4_8_sdr.pth`) were found across `14` anonymized logical scan roots. Accordingly, this package emits the honest manifest [`results/cache_absent_archive_forensics_manifest.json`](results/cache_absent_archive_forensics_manifest.json) with zero fabricated RF waveforms, listing all `30` exact required corpus files (`4,019,724,575` bytes) with SHA-256 digests, full forensic checks on `stage21_o_results.json`, cross-audit against `research/stage21_realrf_v2/pb_v2_replay.py`, and `PB-v2` synthetic parity verification.

---

## Package Layout

| File | Responsibility |
| :--- | :--- |
| [`__init__.py`](__init__.py) | Package specification, provenance, and honesty constants. |
| [`audit_realrf_archive_and_cache.py`](audit_realrf_archive_and_cache.py) | Local SDR cache discovery (anonymized labels only), sibling `SHA256SUMS` verification, `30`-file required corpus manifest, `26`-check deep forensic audit of `stage21_o_results.json` + `lv5_identifiability_and_frechet.py` source-line check, `PB-v2` cross-audit, and dual-mode emitter (`live_pb_v2_receipt.json` vs `cache_absent_archive_forensics_manifest.json`). |
| [`tests/test_realrf_live_audit.py`](tests/test_realrf_live_audit.py) | Unit, tamper fail-closed, mock-live-branch wiring, manifest integrity, and strict hygiene/checksum tests. |
| [`results/cache_absent_archive_forensics_manifest.json`](results/cache_absent_archive_forensics_manifest.json) | Generated honest `CACHE_ABSENT_ARCHIVE_FORENSICS_ONLY` manifest (`REAL_RF_VERIFIED = false`). |
| [`SHA256SUMS`](SHA256SUMS) | POSIX-sorted, pure-LF SHA-256 manifest covering every file in this package (excluding `SHA256SUMS`). |

---

## Key Forensic Audit Findings (`26/26` Checks PASS)

1. **`dd_unit` $\mathbb{CP}^0$ Collapse (`r == r_mag`)**:
   - CTTC X310 (`9`-fold cyclic LOCO, `2,124` pairs): `r - r_mag = 0.000000e+00` identically on `SER >= 0.05` (`0 / 1,033,595` discordant pairs), identical across all `3` frequencies (`433/708/2450 MHz`), all `9` folds, `ECE = 0.017781205412856996`, and `Brier = 0.015908678151473055`; `FER` differs by `+3 / 1,126,163` pairs (`+2.6639e-6`).
   - Pluto Stress (`2,040` cols, `102` batches): `r_mag` beats `r` on `SER >= 0.05` by `-3 / 966,959` pairs (`-3.1025e-6`); `FER` favors `r` by `+4 / 762,671` pairs (`+5.2447e-6`).
2. **Pluto `dd_evm` Brier Reduction**: `dd_evm` (`0.06909306118692911`) is **`-20.705632%`** lower than `r` (`0.08713489154780546`), equivalently `r` is **`+26.112362%`** higher than `dd_evm`.
3. **Pluto `WILSON_REPLAY` FER Tradeoff & Truncation**: vs `RANDOM_WOR_1024`, fixed-`q80` `WILSON_REPLAY` shifts `SER` by **`-1.5024 pp`** (`0.166814` vs `0.181838`), worsens **`FER` by `+3.0226 pp`** (`0.757843` vs `0.727618`), and worsens `y_ser_ge_0p05` by **`+3.3637 pp`** (`0.629412` vs `0.595775`). Archived JSON serializes only `10 / 102` batch rows (`92` omitted) and omits `wor_draws` and Pluto's phase-pure Level-2 receiver row.
4. **Fixed `SEC83` Bin-0 `r_phi` ECE Trap**: `f433_snr0` `r_phi` `ECE = 0.827284`, pooled `r_phi` `ECE = 0.238613`, and pooled `b4_r_phi` `ECE = 0.024605` under `SEC83_R_BIN_EDGES[0] = [0.0, 0.05)`.
5. **Stage 21-O `L1014` `3`-Loop Confound & `L996` RAM Negation (Source-Confirmed)**: Direct AST/line verification of `research/stage21_realrf_archive/lv5_identifiability_and_frechet.py` confirms `L1014` (`np.mean(aligned_old, axis=0)`, `3` loops, **`+4.771213 dB`**) vs `L1018` (`aligned_old[1]`, `1` loop) — inflating `f433_snr0_coherent_d0p00` by **`+4.478237 pp`** — and `L996` (`y_new = -y_new` in host RAM).
6. **CTTC `matched_k` Saturation & `R27` / `R26` Audits**: `6/9` captures trigger `236/236` and `3/9` (`snr20`) trigger `0/236` (`1,416 / 2,124 = 66.67%`, all four matched-$k$ arms identical `SER = 0.134212`); `f708_snr0` fails closed at `0.0%` coverage; `R27` `world_H` estimates `d_hat = 0.638619` (`B = -0.002594`); weak-signal matched-SNR fails closed as `MODEL_UNKNOWN` (`c13 = -0.004899`, `B = +0.001803`, `agreement_3way = 0.2765`); `R26` `alpha=1/600, d=0.50` `ceil_mstar=True` at `N=11,746` has margin `-0.004785` (`min_N_bh_ceil_mstar = 11,747`).
7. **Three Minor Read-Only Archival Errata Surfaced (Left Untouched)**:
   - `research/stage21_realrf_archive/README.md` cites `4,019,724,800` bytes; exact `inputs.json` and `stage21_o_results.json` sum is `4,019,724,575` bytes (`+225`-byte prose discrepancy).
   - `research/stage21_realrf_archive/SHA256SUMS` has `9/9` valid LF-normalized digests but uses case-insensitive sort (`posix_sorted = false`); `research/stage21_realrf_v2/SHA256SUMS` is `7/7` valid and `posix_sorted = true`.
   - `research/stage21_realrf_v2/pb_v2_replay.py` lines `131–132` hardcode derived percentages differing by `2.32e-6` (`-20.705630%` vs exact `-20.705632%`) and `-7.66e-8` (`26.112362%` vs exact `26.112362%`) from recomputation.

*(Note: Root `.gitattributes` sets `* text=auto eol=crlf`, so working-tree checkouts of sibling packages hold CRLF while Git index blobs `i/lf` match `SHA256SUMS` exactly; this package's own files and `SHA256SUMS` are verified raw pure-LF.)*

---

## Reproducing Locally

```bash
# Run forensic audit (auto-runs live PB-v2 if EMFF_DATA_CACHE is mounted, else emits manifest):
python -B research/stage21_realrf_live_audit/audit_realrf_archive_and_cache.py

# Run unit, tamper, mock-live-branch, hygiene, and SHA256SUMS tests:
python -B -m unittest discover -s research/stage21_realrf_live_audit/tests -v
```
