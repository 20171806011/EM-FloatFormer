"""Stage 22 Paper A formal theory, Lean 4.36.0 provenance map, and audit package."""

from __future__ import annotations

PAPER_A_PACKAGE_VERSION = "stage22-paper-a-v1"
BASE_COMMIT_SHORT = "dad4d52c"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
EXPECTED_LEAN_VERSION = "4.36.0"
EXPECTED_MATHLIB4_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
