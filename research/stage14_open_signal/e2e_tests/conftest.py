"""Shared deterministic CPU fixtures and progressive MilestoneResolver for Stage 14B-16 E2E tests.

Strictly runs offline on CPU with KMP_DUPLICATE_LIB_OK=TRUE and numpy imported before torch.
"""
from __future__ import annotations

import copy
import importlib
import os
import sys
from pathlib import Path
from typing import Any, Sequence

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

import numpy as np  # noqa: E402,F401  (must precede torch on Windows CPU)
import pytest  # noqa: E402
import torch  # noqa: E402

E2E_TESTS_DIR = Path(__file__).resolve().parent
STAGE14_DIR = E2E_TESTS_DIR.parent
REPO_ROOT = STAGE14_DIR.parents[1]

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage14_open_signal.gated_lora import (  # noqa: E402
    PrefixLatchedLoRALinear,
    TinyHybridQwen35,
    inject_gated_lora_qwen35,
)
from research.stage14_open_signal.iq_frontend import (  # noqa: E402
    ReversibleIQFrontend,
)


class MilestoneResolver:
    """Progressive milestone module resolver.

    Skips cleanly when an upcoming Stage 14B-16 module file does not exist on disk yet,
    and fails loudly with AssertionError if the file exists on disk but fails to import
    or is missing expected contract symbols.
    """

    PACKAGE = "research.stage14_open_signal"
    STAGE_DIR = STAGE14_DIR

    @classmethod
    def _exists_on_disk(cls, mod_name: str) -> bool:
        return (cls.STAGE_DIR / f"{mod_name}.py").is_file() or (
            cls.STAGE_DIR / mod_name / "__init__.py"
        ).is_file()

    @classmethod
    def require_module(cls, mod_name: str, milestone: str) -> Any:
        if not cls._exists_on_disk(mod_name):
            pytest.skip(f"[Pending {milestone}] Module '{cls.PACKAGE}.{mod_name}' not yet implemented.")
        full_name = f"{cls.PACKAGE}.{mod_name}"
        try:
            return importlib.import_module(full_name)
        except ModuleNotFoundError as exc:
            missing = str(getattr(exc, "name", "") or "")
            if missing.startswith(f"{cls.PACKAGE}."):
                dep_short = missing[len(cls.PACKAGE) + 1 :].split(".")[0]
                if dep_short != mod_name and not cls._exists_on_disk(dep_short):
                    pytest.skip(
                        f"[Pending {milestone}] '{full_name}' awaits unimplemented dependency '{missing}'."
                    )
            raise AssertionError(
                f"[BROKEN MODULE] '{full_name}' exists on disk but failed to import: {type(exc).__name__}: {exc}"
            ) from exc
        except Exception as exc:
            raise AssertionError(
                f"[BROKEN MODULE] '{full_name}' exists on disk but raised on import: {type(exc).__name__}: {exc}"
            ) from exc

    @classmethod
    def require_symbol(cls, mod_name: str, symbol_name: str, milestone: str) -> Any:
        mod = cls.require_module(mod_name, milestone)
        if not hasattr(mod, symbol_name):
            raise AssertionError(
                f"[BROKEN CONTRACT] Module '{cls.PACKAGE}.{mod_name}' missing symbol '{symbol_name}' ({milestone})."
            )
        return getattr(mod, symbol_name)

    @classmethod
    def require_symbols(cls, mod_name: str, symbol_names: Sequence[str], milestone: str) -> dict[str, Any]:
        mod = cls.require_module(mod_name, milestone)
        missing = [s for s in symbol_names if not hasattr(mod, s)]
        if missing:
            raise AssertionError(
                f"[BROKEN CONTRACT] Module '{cls.PACKAGE}.{mod_name}' missing symbols {missing} ({milestone})."
            )
        return {s: getattr(mod, s) for s in symbol_names}

    @classmethod
    def require_results_file(cls, results_subdir: str, filename: str, milestone: str) -> Path:
        rdir = cls.STAGE_DIR / results_subdir
        if not rdir.is_dir():
            pytest.skip(f"[Pending {milestone}] Results directory '{results_subdir}/' not present yet.")
        target = rdir / filename
        if not target.is_file():
            raise AssertionError(
                f"[BROKEN ARTIFACT] '{results_subdir}/' exists but missing '{filename}' ({milestone})."
            )
        return target


@pytest.fixture(scope="session")
def repo_root() -> Path:
    return REPO_ROOT


@pytest.fixture(scope="session")
def stage14_dir() -> Path:
    return STAGE14_DIR


@pytest.fixture(scope="module")
def frontend_320() -> ReversibleIQFrontend:
    torch.manual_seed(14001)
    return ReversibleIQFrontend(hidden_size=320, beta_init=0.5, ablation_mode="full", seed=14001).eval()


@pytest.fixture(scope="module")
def tiny_hybrid_pair_320() -> tuple[TinyHybridQwen35, TinyHybridQwen35]:
    """Return (native_base, adapted_with_nonzero_lora_B) sharing identical base weights."""
    torch.manual_seed(14222)
    base = TinyHybridQwen35(vocab_size=512, hidden_size=320, intermediate_size=640, num_layers=4).eval()
    ada = copy.deepcopy(base).eval()
    audit = inject_gated_lora_qwen35(ada, rank=8, alpha=8.0, freeze_base=True)
    assert audit["audit_passed"] is True
    with torch.no_grad():
        for mod in ada.modules():
            if isinstance(mod, PrefixLatchedLoRALinear):
                mod.lora_B.copy_(torch.randn_like(mod.lora_B) * 0.08)
    return base, ada
