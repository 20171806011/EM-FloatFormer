"""Stage 10 Step 1B: Strict Causal Replay & Blind Scoring on 3 Real SDR Datasets.

Corpora:
- 435 MHz OFDM (`OFDM_435`, 742 post-FFT 14x128 16-QAM grids)
- Pluto 850 MHz (`PLUTO_850`, Barker-26 QPSK raw I/Q)
- CTTC X310 (`CTTC_X310`, 9 QPSK captures, doubly-disjoint loop & source-symbol holdout)

Enforces physical ``visible_view`` -> ``emit`` (SHA-256 manifest) -> isolated ``truth``
blind scoring, with strict separation between the Natural Unmodified Arm and the
Controlled Digital Intervention Arm.
"""
from __future__ import annotations

__all__ = [
    "visible_views",
    "u5_operators",
    "blind_score",
    "run_all",
    "verify",
]
