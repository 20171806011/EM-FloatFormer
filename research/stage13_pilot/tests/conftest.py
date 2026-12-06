"""Shared fixtures & helpers for Stage 13 M1 unit tests."""
from __future__ import annotations

import sys
from pathlib import Path
from typing import Any

import numpy as np  # noqa: F401  (import numpy before torch to avoid Windows MKL/libiomp5md conflict)
import pytest
import torch

TESTS_DIR = Path(__file__).resolve().parent
STAGE13_DIR = TESTS_DIR.parent
REPO_ROOT = STAGE13_DIR.parents[1]
STAGE10_COMMON = REPO_ROOT / "research" / "stage10" / "common"
STAGE10_QWEN = REPO_ROOT / "research" / "stage10" / "qwen"

for _p in (str(REPO_ROOT), str(STAGE10_COMMON), str(STAGE10_QWEN)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from research.stage13_pilot import bridge_v13 as b13  # noqa: E402
from research.stage13_pilot import data_loader_v13 as dl  # noqa: E402


@pytest.fixture(scope="session")
def repo_root() -> Path:
    return REPO_ROOT


@pytest.fixture(scope="session")
def train_rows(repo_root: Path) -> list[dict[str, Any]]:
    return dl.load_allowed_jsonl("train_atomic.jsonl", repo_root=repo_root)


@pytest.fixture(scope="session")
def dev_rows(repo_root: Path) -> list[dict[str, Any]]:
    return dl.load_allowed_jsonl("dev_atomic.jsonl", repo_root=repo_root)


@pytest.fixture(scope="session")
def gate0_rows(repo_root: Path) -> list[dict[str, Any]]:
    return dl.load_allowed_jsonl("gate0_pure_text_128.jsonl", repo_root=repo_root)


@pytest.fixture(scope="session")
def train_stats(train_rows: list[dict[str, Any]]) -> dict[str, Any]:
    return dl.compute_train_stats(train_rows, num_knots=32, knot_low=0.20, knot_high=2.60)


def instantiate_tiny_mock(hidden_size: int = 128, seed: int = 13001):
    lm, tok, _dev, _dt, _meta = b13.load_stage13_backbone(
        mock_tiny=True, mock_hidden_size=hidden_size, thin_mock=True, seed=seed
    )
    return lm, tok
