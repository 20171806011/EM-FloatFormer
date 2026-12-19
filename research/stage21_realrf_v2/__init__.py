"""Stage 21 Real-RF Paper B v2 (PB-v2) Replay & LV5-ANG-v1 Coax Protocol package.

Strictly additive successor package inside research/stage21_realrf_v2/; leaves
immutable historical research/stage21_realrf_archive/ completely untouched.

Locked provenance constants:
  - PROVENANCE = "HISTORICAL_OFFLINE_ARCHIVE" (for offline archive replay outputs)
  - EVAL_MODE = "ARCHIVE_REPLAY"
  - COAX_PROTOCOL_MODE = "CONTROLLED_CABLED_RF" (for LV5-ANG-v1 protocol)
  - FRESH_SHIELDED_OTA_8_4_8_PENDING = True
  - ZERO_FABRICATED_JOULES = True
"""
from __future__ import annotations

SPEC_ID: str = "EMFF-S22-PBV2-LV5ANG-v1"
LEGACY_SPEC_ID: str = "EMFF-S20-21-A63-v1"
PROVENANCE: str = "HISTORICAL_OFFLINE_ARCHIVE"
EVAL_MODE: str = "ARCHIVE_REPLAY"
FRESH_BENCH_STATUS: str = "FRESH_SHIELDED_OTA_8_4_8_PENDING"
FRESH_SHIELDED_OTA_8_4_8_PENDING: bool = True
COAX_PROTOCOL_MODE: str = "CONTROLLED_CABLED_RF"
STAGE21_GATE_STATUS: str = "BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS"
ZERO_FABRICATED_JOULES: bool = True

__all__ = [
    "COAX_PROTOCOL_MODE",
    "EVAL_MODE",
    "FRESH_BENCH_STATUS",
    "FRESH_SHIELDED_OTA_8_4_8_PENDING",
    "LEGACY_SPEC_ID",
    "PROVENANCE",
    "SPEC_ID",
    "STAGE21_GATE_STATUS",
    "ZERO_FABRICATED_JOULES",
]
