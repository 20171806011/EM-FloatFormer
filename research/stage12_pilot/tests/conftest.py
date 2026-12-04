"""Shared pytest fixtures and path configuration for Stage 12 Pilot tests.

Strictly opaque-box against ``PROJECT.md`` Interface Contracts. Uses canonical
``research.stage12_pilot.<mod>`` imports via ``pytest.importorskip`` so the
test suite collects cleanly and skips gracefully only when a target M1/M2/M3
implementation module has not yet landed on disk.
"""
from __future__ import annotations

import inspect
import json
import sys
from pathlib import Path
from typing import Any

import pytest
import torch
import torch.nn as nn

REPO_ROOT = Path(__file__).resolve().parents[3]
TESTS_DIR = Path(__file__).resolve().parent
STAGE10_COMMON = REPO_ROOT / "research" / "stage10" / "common"
STAGE10_QWEN = REPO_ROOT / "research" / "stage10" / "qwen"

for _p in (str(REPO_ROOT), str(TESTS_DIR), str(STAGE10_COMMON), str(STAGE10_QWEN)):
    if _p not in sys.path:
        sys.path.insert(0, _p)


EXPECTED_ALLOWLIST: dict[str, dict[str, Any]] = {
    "train_atomic.jsonl": {
        "rel_path": "research/stage10/qwen/blind_inputs/train_atomic.jsonl",
        "sha256": "209b4b488aa46a7f0b2e34b5aa42e6fce776433ac2d30d3ca167d270046b4077",
        "row_count": 2048,
    },
    "dev_atomic.jsonl": {
        "rel_path": "research/stage10/qwen/blind_inputs/dev_atomic.jsonl",
        "sha256": "e9c454e1eb5c39bc361619d0bd3a5f99199de3a98d57b596d11006354d803e1e",
        "row_count": 256,
    },
    "gate0_pure_text_128.jsonl": {
        "rel_path": "research/stage10/qwen/blind_inputs/gate0_pure_text_128.jsonl",
        "sha256": "96122a559f2db96248efdb97baa1f7f7d0f9af6a564f2076579fa604dc7d7fa9",
        "row_count": 128,
    },
}

EXPECTED_TRAIN_STATS: dict[str, float] = {
    "mu_old": 1.81362492,
    "sigma_old": 1.94167184,
    "mu_safe": 1.66170555,
    "sigma_safe": 1.78239249,
    "s_0": 41.29907119,
    "s_1": 33.46489824,
}

CHALLENGE_CONDITIONS: tuple[str, ...] = (
    "1_orig",
    "2_w_flip",
    "3_w_preserve",
    "4_coeff_flip",
    "5_thresh_dir_flip",
    "6_paraphrase",
    "7_symm_perm",
    "8_ood_template",
)

CARRIER_PHRASE = "slot alpha beta gamma delta epsilon zeta eta"
ACTIVE_LAYERS = (14, 22, 30)


def read_jsonl(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            s = line.strip()
            if s:
                rows.append(json.loads(s))
    return rows


def write_jsonl(path: Path, rows: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8") as fh:
        for row in rows:
            fh.write(json.dumps(row, ensure_ascii=False) + "\n")


@pytest.fixture(scope="session")
def repo_root() -> Path:
    return REPO_ROOT


@pytest.fixture(scope="session")
def data_loader_mod():
    return pytest.importorskip("research.stage12_pilot.data_loader")


@pytest.fixture(scope="session")
def challenge_set_mod():
    return pytest.importorskip("research.stage12_pilot.challenge_set")


@pytest.fixture(scope="session")
def bridge_v12_mod():
    return pytest.importorskip("research.stage12_pilot.bridge_v12")


@pytest.fixture(scope="session")
def train_v12_mod():
    return pytest.importorskip("research.stage12_pilot.train_v12")


@pytest.fixture(scope="session")
def neural_worker_mod():
    return pytest.importorskip("research.stage12_pilot.neural_worker")


@pytest.fixture(scope="session")
def eval_v12_mod():
    return pytest.importorskip("research.stage12_pilot.eval_v12")


@pytest.fixture(scope="session")
def attribution_v12_mod():
    return pytest.importorskip("research.stage12_pilot.attribution_v12")


@pytest.fixture(scope="session")
def run_stage12_pilot_mod():
    return pytest.importorskip("research.stage12_pilot.run_stage12_pilot")


@pytest.fixture(scope="session")
def train_rows(repo_root: Path, data_loader_mod) -> list[dict[str, Any]]:
    return data_loader_mod.load_allowed_jsonl("train_atomic.jsonl", repo_root)


@pytest.fixture(scope="session")
def dev_rows(repo_root: Path, data_loader_mod) -> list[dict[str, Any]]:
    return data_loader_mod.load_allowed_jsonl("dev_atomic.jsonl", repo_root)


@pytest.fixture(scope="session")
def gate0_rows(repo_root: Path, data_loader_mod) -> list[dict[str, Any]]:
    return data_loader_mod.load_allowed_jsonl("gate0_pure_text_128.jsonl", repo_root)


@pytest.fixture(scope="session")
def train_stats(train_rows: list[dict[str, Any]], data_loader_mod) -> dict[str, Any]:
    return data_loader_mod.compute_train_stats(train_rows)


@pytest.fixture(scope="session")
def locked_challenge_dir(
    tmp_path_factory: pytest.TempPathFactory,
    train_rows: list[dict[str, Any]],
    dev_rows: list[dict[str, Any]],
    challenge_set_mod,
) -> tuple[Path, dict[str, Any], list[dict[str, Any]]]:
    out_dir = tmp_path_factory.mktemp("locked_challenge_set")
    report = challenge_set_mod.generate_and_lock_challenge_set(
        train_rows,
        dev_rows,
        out_dir,
        seed=12001,
        groups_per_primitive=32,
    )
    jsonl_files = sorted(out_dir.glob("*.jsonl"))
    assert len(jsonl_files) >= 1, f"Expected locked JSONL in {out_dir}"
    # Prefer challenge_set*.jsonl if multiple exist
    challenge_jsonl = next(
        (p for p in jsonl_files if "challenge" in p.name.lower()),
        jsonl_files[0],
    )
    rows = read_jsonl(challenge_jsonl)
    return out_dir, report, rows


def instantiate_tiny_mock(
    bridge_v12_mod,
    *,
    num_layers: int = 32,
    hidden_size: int = 64,
    vocab_size: int = 2048,
    dtype: torch.dtype = torch.float32,
    seed: int = 12001,
) -> tuple[nn.Module, Any]:
    """Instantiate TinyMockCausalLM and its companion tokenizer via public contract."""
    torch.manual_seed(seed)
    cls = bridge_v12_mod.TinyMockCausalLM
    sig = inspect.signature(cls.__init__)
    kwargs: dict[str, Any] = {}
    for pname in sig.parameters:
        if pname == "num_layers":
            kwargs[pname] = num_layers
        elif pname == "hidden_size":
            kwargs[pname] = hidden_size
        elif pname == "vocab_size":
            kwargs[pname] = vocab_size
        elif pname == "seed":
            kwargs[pname] = seed
        elif pname == "dtype":
            kwargs[pname] = dtype
    model = cls(**kwargs)
    if dtype != torch.float32:
        model = model.to(dtype=dtype)
    for p in model.parameters():
        p.requires_grad_(False)
    model.eval()

    tokenizer = getattr(model, "tokenizer", None)
    if tokenizer is None:
        tok_cls = getattr(bridge_v12_mod, "TinyMockTokenizer", None)
        if tok_cls is not None:
            tok_sig = inspect.signature(tok_cls.__init__)
            if "vocab_size" in tok_sig.parameters:
                tokenizer = tok_cls(vocab_size=vocab_size)
            else:
                tokenizer = tok_cls()
    if tokenizer is None:
        raise AssertionError("TinyMockCausalLM must expose .tokenizer or TinyMockTokenizer")
    return model, tokenizer


def build_bridge_2560_stub(hidden_size: int = 2560, num_layers: int = 32) -> tuple[nn.Module, Any]:
    """Lightweight 32-layer D=2560 backbone stub with shared layer instances (<5 MB RAM)."""
    pattern = ["linear_attention", "linear_attention", "linear_attention", "full_attention"]
    layer_types = [pattern[i % 4] for i in range(num_layers)]

    class _MinGDN(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.in_proj_a = nn.Identity()
            self.in_proj_b = nn.Identity()

    class _MinGDNLayer(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.linear_attn = _MinGDN()

        def forward(self, hidden_states: torch.Tensor, **kwargs: Any) -> torch.Tensor:
            return hidden_states

    class _MinAttnLayer(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.self_attn = nn.Identity()

        def forward(self, hidden_states: torch.Tensor, **kwargs: Any) -> torch.Tensor:
            return hidden_states

    class _StubTextModel(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            shared_gdn = _MinGDNLayer()
            shared_attn = _MinAttnLayer()
            self.layers = nn.ModuleList(
                [shared_attn if lt == "full_attention" else shared_gdn for lt in layer_types]
            )
            self.norm = nn.Identity()

    class _StubInnerModel(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.language_model = _StubTextModel()
            self.visual = None

    class _StubConfig:
        def __init__(self) -> None:
            self.hidden_size = hidden_size
            self.num_hidden_layers = num_layers
            self.layer_types = list(layer_types)
            self.vocab_size = 2048

    class _StubBackbone(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.config = _StubConfig()
            self.model = _StubInnerModel()
            self.lm_head = nn.Identity()
            self._dummy = nn.Parameter(torch.zeros(1), requires_grad=False)

        def forward(self, input_ids: torch.Tensor, **kwargs: Any):
            return input_ids

    class _StubTokenizer:
        pad_token_id = 0
        eos_token_id = 1

        def encode(self, text: str, add_special_tokens: bool = False) -> list[int]:
            toks = text.strip().split()
            return [2 + (abs(hash(t)) % 200) for t in toks] if toks else [2]

        def decode(self, ids: list[int], skip_special_tokens: bool = True) -> str:
            return " ".join(str(i) for i in ids)

    stub = _StubBackbone()
    for p in stub.parameters():
        p.requires_grad_(False)
    return stub, _StubTokenizer()
