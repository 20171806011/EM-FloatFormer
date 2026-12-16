"""EM-FloatFormer Stage 16 Three-Track Execution Package.

Tracks:
  - track1_frozen_hosts: 3-column frozen host evaluation (0.5B / 3B / 4B)
  - track2_stage3b_bridge: Stage 3B strict raw-only 307D rank-32 residual bridge
  - track3_lv5_isolated: LV5 4-process OS-isolated bench & hardware protocol
  - ops_models: Pinned model manifests, verified mirror fetcher, feasibility, and Colab BF16 launcher
"""
from __future__ import annotations

STAGE = 16

__all__ = ["STAGE"]
