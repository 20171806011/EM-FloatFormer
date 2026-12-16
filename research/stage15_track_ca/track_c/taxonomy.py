"""Track C: Dual-exam grading taxonomy and strict anti-conflation contracts.

Separates two fundamentally distinct scientific evaluations over the same
underlying complex baseband I/Q recordings:
  - Exam 1 (CODEWORD_STRESS): coherent codeword identity, Edit-2 near-foil
    rejection vs IID foils, P<->Q slot swap binding, and physical translation.
  - Exam 2 (PHYSICAL_INFERENCE): noisy continuous physical perception
    (signed CFO, timing delay, coherent relative phase / C5 chirality,
    amplitude ratio), physical unidentifiability abstention, and LV5
    finite-memory vs fresh-acquisition decision boundaries.

Neither exam may be pooled into a single scalar score or substituted for the
other. Both support strictly comparable evaluation across 0.5B and 4B hosts
under identical byte/re-read budgets and external ground-truth witnesses.
"""
from __future__ import annotations

from dataclasses import dataclass, asdict
from enum import Enum
from typing import Any


class ExamTrack(str, Enum):
    EXAM1_CODEWORD_STRESS = "exam1_codeword_stress"
    EXAM2_PHYSICAL_INFERENCE = "exam2_physical_inference"
    LV5_BUDGET_BRIDGE = "lv5_rf_budget_bridge"


class ClaimScope(str, Enum):
    SYNTHETIC_CALIBRATION = "synthetic_calibration"
    CONTROLLED_BASEBAND_SIM = "controlled_baseband_sim"
    PUBLIC_REAL_RF = "public_real_rf"
    PRIVATE_FROZEN_CHECKPOINT = "private_frozen_checkpoint"


@dataclass(frozen=True)
class ResourceBudgetLedger:
    """Explicit comparable resource contract across 0.5B and 4B evaluations."""
    host_family: str
    retained_state_bytes: int
    late_query_bytes: int
    fresh_acquisitions: int
    gpu_cu_spent: float
    new_training_steps: int

    def validate(self) -> None:
        if self.retained_state_bytes < 0 or self.late_query_bytes < 0:
            raise ValueError("Byte budgets must be non-negative")
        if self.fresh_acquisitions < 0 or self.new_training_steps < 0:
            raise ValueError("Counts must be non-negative")
        if self.gpu_cu_spent < 0.0:
            raise ValueError("GPU CU spent must be non-negative")


@dataclass(frozen=True)
class ExamVerdict:
    exam: ExamTrack
    scope: ClaimScope
    independent_roots: int
    strict_pass_roots: int
    witness_pass_roots: int
    metrics: dict[str, Any]
    budget: ResourceBudgetLedger
    caveats: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        self.budget.validate()
        if self.independent_roots <= 0:
            raise ValueError("independent_roots must be positive")
        if not (0 <= self.strict_pass_roots <= self.independent_roots):
            raise ValueError("strict_pass_roots out of range")
        if not (0 <= self.witness_pass_roots <= self.independent_roots):
            raise ValueError("witness_pass_roots out of range")
        return {
            "exam": self.exam.value,
            "scope": self.scope.value,
            "independent_roots": self.independent_roots,
            "strict_pass_roots": self.strict_pass_roots,
            "witness_pass_roots": self.witness_pass_roots,
            "metrics": self.metrics,
            "budget": asdict(self.budget),
            "caveats": list(self.caveats),
        }


def assert_no_cross_exam_conflation(verdicts: list[ExamVerdict]) -> dict[str, Any]:
    """Ensure Exam 1, Exam 2, and LV5 bridge verdicts stay strictly segregated."""
    seen: dict[ExamTrack, ExamVerdict] = {}
    for v in verdicts:
        if v.exam in seen:
            raise ValueError(f"Duplicate verdict for exam track: {v.exam.value}")
        seen[v.exam] = v
    return {
        "segregated_tracks": [k.value for k in seen],
        "pooled_score_prohibited": True,
        "cross_exam_substitution_prohibited": True,
        "verdicts": {k.value: v.to_dict() for k, v in seen.items()},
    }
