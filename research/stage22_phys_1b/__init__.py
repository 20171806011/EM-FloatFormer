"""Stage 22B (`stage22_phys_1b`): 1B-T Prompt-Blind EM-Pairformer Interface, CFO Identifiability & B2-comp Census.

Self-contained Stage 22 Fleet-B package implementing Astra 6.3 Max Audit Sections 2.1 and 6:
- `b2_shortcut_census.py`: Exhaustive 4-node directed edge-pair algebraic shortcut census
  (12-edge no-self-loop `6/12 = 50%` collapsible; 16-edge with-self-loop `184/256 = 71.875%`
  collapsible), read-only audit of Stage 19/20/20C actual generators (`comp1`, `comp2`),
  noisy-waveform empirical discrete-potential identity sweep (`0, 5, 10, 20 dB` x `g in {0, 2, 4}`),
  and certified 64-state non-degenerate 4-distinct-node specification (`B2_NONDEG64`).
- `cfo_identifiability_audit.py`: Exact algebraic and `< 1e-14` numerical proof of CFO vs.
  node-gauge non-identifiability on edge-only observations, pinpointing of Stage 20C's
  gauge-breaking intra-burst `MF` observable, `RAW` collapse & Nyquist/Q4 aliasing audit,
  paired with `CFO_IDENTIFIABILITY_SPEC.md` for future Cloud-CI Lean formalization.
- `frontend_1bt.py`: Strict runtime-isolated `PromptBlindPhysicalFrontend1BT` sealing
  `table_sha256` BEFORE late query construction across all 5 locked frontends (`T_EM2`,
  `T_B0_PHYS`, `T_SINGER`, `T_EDGE`, diagnostic-only `T_ORACLE`) mapped to the exact
  canonical `352`-token Stage 20/22A `B-Struct` table schema.
- `run_stage22_1b_cpu.py`: Full CPU audit across Clean & Degraded grids (`0, 5, 10, 20 dB`
  x `g in {0, 2, 4}`), panels `B1`, `AB`, `B2-jump`, `B2-comp`, `B2_NONDEG64` (`n=64` roots
  each + `POWER_68`/`NULL_68` controls) with real cached `Qwen/Qwen3.5-4B @ 851bf6e8`
  exact token-equivalence certification and deterministic conditional bounds.
- `eval_1bt_frozen_host.py`: Ready-to-run frozen-host paired evaluator for `--lora-ckpt`
  computing `Delta_phys` and `Delta_robustness` (with CPU `--mock` mode verified).
"""
from __future__ import annotations

STAGE22_1B_DOMAIN_PREFIX: str = "EMFF_STAGE22_PHYS_1B_V1"
STAGE22_1B_SPEC_ID: str = "EMFF-S22-1B-T-V1"
STAGE22_1B_HOST_REPO: str = "Qwen/Qwen3.5-4B"
STAGE22_1B_HOST_REV: str = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
STAGE22_1B_TABLE_TOKEN_LEN: int = 352

DEPLOYABLE_FRONTENDS: tuple[str, ...] = ("T_EM2", "T_B0_PHYS", "T_SINGER", "T_EDGE")
ALL_FRONTENDS: tuple[str, ...] = ("T_EM2", "T_B0_PHYS", "T_SINGER", "T_EDGE", "T_ORACLE")
PRIMARY_FRONTEND: str = "T_EM2"

__all__ = [
    "ALL_FRONTENDS",
    "DEPLOYABLE_FRONTENDS",
    "PRIMARY_FRONTEND",
    "STAGE22_1B_DOMAIN_PREFIX",
    "STAGE22_1B_HOST_REPO",
    "STAGE22_1B_HOST_REV",
    "STAGE22_1B_SPEC_ID",
    "STAGE22_1B_TABLE_TOKEN_LEN",
]
