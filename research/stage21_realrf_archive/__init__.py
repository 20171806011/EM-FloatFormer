"""Stage 21-O (HISTORICAL_OFFLINE_ARCHIVE) locked verification package for EMFF-S20-21-A63-v1.

Strictly implements the offline historical archive verification contract:
  - Read-only cryptographic intake of all 30 Stage 9A hardware SDR corpus files
    (ADALM-PLUTO 850 MHz QPSK + CTTC USRP X310 433/708/2450 MHz QPSK + OFDM exclusion).
  - O-reproduction (M2 historical replay ledger, tagged ARCHIVE_REPLAY).
  - O-corrected (exact Astra 6.3 sec. 7 cyclic 9-fold LOCO CTTC & 20-col clustered Pluto,
    8-bin Beta(1/2, 1/2) posterior calibration, exact matched-k controls with 1,024 WOR draws).
  - Two-level anti-shortcut audit (sec. 8.2, Level 1 operator-entry & Level 2 full receiver,
    ZERO_PHASE + canonical-P-seeded RAND_PHASE, 10,000 cluster bootstrap CIs).
  - LV5 exact numerical & real-USRP verification of sec. 9.1 (R22/R26 Frechet infimum power)
    and sec. 9.2 (R27 2-witness / 3-witness / F(W1,W2) / 1+i loop / common-fault rejection).

Provenance guardrail:
  ALL empirical outputs are strictly tagged PROVENANCE="HISTORICAL_OFFLINE_ARCHIVE" and
  EVAL_MODE="ARCHIVE_REPLAY". Zero fresh shielded OTA bench captures are claimed.
"""
from __future__ import annotations

from .archive_intake import (
    ARCHIVE_DOMAIN_PREFIX,
    BARKER13,
    CTTC_EXPECTED_SAMPLES_PER_FILE,
    CTTC_EXPECTED_TOTAL_COMPLEX_ENTRIES,
    CTTC_FS_RX,
    CTTC_FS_SYM,
    CTTC_PKT_LEN,
    CTTC_PREAMBLE_LEN,
    EVAL_MODE,
    FRESH_BENCH_STATUS,
    PLUTO_EXPECTED_COMPLEX_ENTRIES,
    PLUTO_HDR26,
    PLUTO_N_SYM,
    PLUTO_PERIOD,
    PLUTO_RX_LEN,
    PLUTO_SPS,
    PROVENANCE,
    SPEC_ID,
    STAGE21_GATE_STATUS,
    TOTAL_EXPECTED_COMPLEX_ENTRIES,
    ZERO_FABRICATED_JOULES,
    BlockedIntakeError,
    derive_public_rng,
    derive_public_seed,
    load_cttc_source,
    load_pluto_archive,
    load_stage9a_manifests,
    resolve_data_cache,
    resolve_stage9a_dir,
    run_archive_intake,
    sanitize_finite,
    sha256_file,
    verify_stage9a_manifest_sha256,
)

__all__ = [
    "ARCHIVE_DOMAIN_PREFIX",
    "BARKER13",
    "BlockedIntakeError",
    "CTTC_EXPECTED_SAMPLES_PER_FILE",
    "CTTC_EXPECTED_TOTAL_COMPLEX_ENTRIES",
    "CTTC_FS_RX",
    "CTTC_FS_SYM",
    "CTTC_PKT_LEN",
    "CTTC_PREAMBLE_LEN",
    "EVAL_MODE",
    "FRESH_BENCH_STATUS",
    "PLUTO_EXPECTED_COMPLEX_ENTRIES",
    "PLUTO_HDR26",
    "PLUTO_N_SYM",
    "PLUTO_PERIOD",
    "PLUTO_RX_LEN",
    "PLUTO_SPS",
    "PROVENANCE",
    "SPEC_ID",
    "STAGE21_GATE_STATUS",
    "TOTAL_EXPECTED_COMPLEX_ENTRIES",
    "ZERO_FABRICATED_JOULES",
    "derive_public_rng",
    "derive_public_seed",
    "load_cttc_source",
    "load_pluto_archive",
    "load_stage9a_manifests",
    "resolve_data_cache",
    "resolve_stage9a_dir",
    "run_archive_intake",
    "sanitize_finite",
    "sha256_file",
    "verify_stage9a_manifest_sha256",
]
