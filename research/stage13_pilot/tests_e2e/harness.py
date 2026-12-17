"""Independent Opaque-Box E2E Test Harness for Stage 13 (`research/stage13_pilot/`).

Provides:
- Strict ``MilestoneResolver`` distinguishing absent unimplemented modules
  (clean ``unittest.SkipTest``) from broken on-disk modules or missing
  exported contract symbols (immediate ``AssertionError`` failure).
- Deterministic U3 34-byte packet builders and atomic row generators.
- Allowlisted Stage 10/12 data & locked challenge-set loaders with SHA-256 checks.
- Mock causal LM / 2560-dim stub helpers and subprocess CLI runner.
- Hygiene, finite-JSON, and repository purity helpers.
"""
from __future__ import annotations

import hashlib
import importlib
import inspect
import json
import math
import os
import subprocess
import sys
import unittest
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import torch

STAGE13_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = STAGE13_DIR.parents[1]
STAGE10_COMMON = REPO_ROOT / "research" / "stage10" / "common"
STAGE10_QWEN = REPO_ROOT / "research" / "stage10" / "qwen"
STAGE12_LOCKED_CS = REPO_ROOT / "research" / "stage12_pilot" / "locked_challenge_set"

for _sys_p in (str(REPO_ROOT), str(STAGE10_COMMON), str(STAGE10_QWEN)):
    if _sys_p not in sys.path:
        sys.path.insert(0, _sys_p)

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
ACTIVE_LAYERS: tuple[int, ...] = (14, 22, 30)
STAGE9A_FROZEN_TREE_OID = "3ea7965fe6fc6add59525401cccd5c1f39ff05e5"

FROZEN_TRACKED_PATHS: tuple[str, ...] = (
    "research/stage9a",
    "research/stage10",
    "research/stage12_pilot",
    "research/stage12_math",
    ".github/workflows/stage10-lean-and-audit.yml",
    ".github/workflows/stage12-math-lean.yml",
)

VALID_PAIRS_BY_PRIM: dict[str, tuple[tuple[str, str], ...]] = {
    "P1": (("HI", "YES"), ("LO", "NO")),
    "P2": (("A", "A"), ("B", "B")),
    "P3": (("SAFE", "YES"), ("SAFE", "NO"), ("OLD", "YES"), ("OLD", "NO")),
}


class MilestoneResolver:
    """Strict milestone resolver that never masks broken on-disk modules as skips.

    Python 3 treats ``research/stage13_pilot`` as a namespace package even before
    ``research/stage13_pilot/__init__.py`` exists, so disk existence checks only
    inspect ``<mod_name>.py`` or ``<mod_name>/__init__.py``.
    """

    PACKAGE = "research.stage13_pilot"
    STAGE13_DIR = STAGE13_DIR

    @classmethod
    def _module_exists_on_disk(cls, mod_name: str) -> bool:
        py_file = cls.STAGE13_DIR / f"{mod_name}.py"
        pkg_init = cls.STAGE13_DIR / mod_name / "__init__.py"
        return py_file.is_file() or pkg_init.is_file()

    @classmethod
    def require_module_path(cls, mod_name: str, milestone: str) -> Path:
        py_file = cls.STAGE13_DIR / f"{mod_name}.py"
        pkg_init = cls.STAGE13_DIR / mod_name / "__init__.py"
        if py_file.is_file():
            return py_file
        if pkg_init.is_file():
            return pkg_init
        raise unittest.SkipTest(
            f"[Pending {milestone}] Script '{cls.PACKAGE}.{mod_name}' not yet implemented."
        )

    @classmethod
    def require_module(cls, mod_name: str, milestone: str) -> Any:
        if not cls._module_exists_on_disk(mod_name):
            raise unittest.SkipTest(
                f"[Pending {milestone}] Module '{cls.PACKAGE}.{mod_name}' not yet implemented."
            )
        full_name = f"{cls.PACKAGE}.{mod_name}"
        try:
            return importlib.import_module(full_name)
        except ModuleNotFoundError as exc:
            missing = str(getattr(exc, "name", "") or "")
            if missing.startswith(f"{cls.PACKAGE}."):
                dep_short = missing[len(cls.PACKAGE) + 1 :].split(".")[0]
                if dep_short != mod_name and not cls._module_exists_on_disk(dep_short):
                    raise unittest.SkipTest(
                        f"[Pending {milestone}] '{full_name}' awaits unimplemented dependency '{missing}'."
                    ) from exc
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
                f"[BROKEN CONTRACT] Existing module '{cls.PACKAGE}.{mod_name}' "
                f"is missing required symbol '{symbol_name}' ({milestone})."
            )
        return getattr(mod, symbol_name)

    @classmethod
    def require_symbol_any(
        cls,
        mod_name: str,
        symbol_names: Sequence[str],
        milestone: str,
    ) -> Any:
        mod = cls.require_module(mod_name, milestone)
        for name in symbol_names:
            if hasattr(mod, name):
                return getattr(mod, name)
        raise AssertionError(
            f"[BROKEN CONTRACT] Existing module '{cls.PACKAGE}.{mod_name}' "
            f"is missing all expected symbols {tuple(symbol_names)!r} ({milestone})."
        )

    @classmethod
    def require_phase_artifact(
        cls,
        phase: int,
        rel_filename: str,
        milestone: str,
    ) -> Path:
        results_dir = cls.STAGE13_DIR / f"results_phase{int(phase)}_seed1"
        if not results_dir.is_dir():
            raise unittest.SkipTest(
                f"[Pending {milestone} GPU Run] Artifact directory '{results_dir.name}/' not present yet."
            )
        target = results_dir / rel_filename
        if not target.is_file():
            raise AssertionError(
                f"[BROKEN ARTIFACT] '{results_dir.name}/' exists but missing expected file '{rel_filename}' ({milestone})."
            )
        return target


# ---------------------------------------------------------------------------
# Reference Stage 10 / CI Loaders
# ---------------------------------------------------------------------------

def get_contracts_mod() -> Any:
    return importlib.import_module("research.stage10.common.contracts")


def get_baselines_mod() -> Any:
    return importlib.import_module("research.stage10.qwen.baselines")


def get_hygiene_ci_mod() -> Any:
    return importlib.import_module("scripts.ci.verify_manifests_and_hygiene")


def read_jsonl(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            s = line.strip()
            if s:
                rows.append(json.loads(s))
    return rows


def write_jsonl(path: Path, rows: Sequence[Mapping[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            fh.write(json.dumps(dict(row), sort_keys=True, ensure_ascii=False) + "\n")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_allowlist_rows(
    filename: str,
    *,
    max_rows: int | None = None,
    verify_sha256: bool = True,
) -> list[dict[str, Any]]:
    if filename not in EXPECTED_ALLOWLIST:
        raise ValueError(f"Unknown allowlisted file: {filename!r}")
    meta = EXPECTED_ALLOWLIST[filename]
    path = REPO_ROOT / meta["rel_path"]
    if verify_sha256:
        actual_sha = sha256_file(path)
        if actual_sha != meta["sha256"]:
            raise AssertionError(
                f"SHA-256 mismatch for {meta['rel_path']}: expected {meta['sha256']}, got {actual_sha}"
            )
    rows = read_jsonl(path)
    if len(rows) != int(meta["row_count"]):
        raise AssertionError(
            f"Row count mismatch for {meta['rel_path']}: expected {meta['row_count']}, got {len(rows)}"
        )
    return rows[:max_rows] if max_rows is not None else rows


def load_locked_challenge_rows(*, max_rows: int | None = None) -> list[dict[str, Any]]:
    cs_path = STAGE12_LOCKED_CS / "challenge_set.jsonl"
    manifest = load_locked_challenge_manifest()
    exp_sha = manifest["artifact_sha256"]["challenge_set.jsonl"]
    got_sha = sha256_file(cs_path)
    if got_sha != exp_sha:
        raise AssertionError(f"Locked challenge_set.jsonl SHA-256 mismatch: {got_sha} != {exp_sha}")
    rows = read_jsonl(cs_path)
    return rows[:max_rows] if max_rows is not None else rows


def load_locked_challenge_manifest() -> dict[str, Any]:
    return json.loads((STAGE12_LOCKED_CS / "manifest.json").read_text(encoding="utf-8"))


def load_locked_shortcut_report() -> dict[str, Any]:
    return json.loads((STAGE12_LOCKED_CS / "shortcut_precheck_report.json").read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# Deterministic Packet & Row Builders
# ---------------------------------------------------------------------------

def make_u3_packet_bytes(
    q_old: Sequence[complex] | np.ndarray | None = None,
    q_safe: Sequence[complex] | np.ndarray | None = None,
    *,
    valid_old: bool = True,
    valid_new: bool = True,
    cone_pass: bool = True,
    residual_pass: bool = True,
    update_accepted: bool = True,
    fallback_used: bool = False,
    low_anchor_flag: bool = False,
    reserved: bool = False,
    alpha_safe: float = 1.0,
    mode: int = 0,
    flags_0_override: int | None = None,
    flags_1_override: int | None = None,
) -> bytes:
    contracts = get_contracts_mod()
    if q_old is None:
        q_old = np.array(
            [1.0 + 0j, 0.5 + 0.25j, -0.5 + 0.25j, 0.125 - 0.5j, 0.25 + 0j, -0.25j, 0.75 + 0.25j, 0.0 + 0.5j],
            dtype=np.complex128,
        )
    if q_safe is None:
        q_safe = np.array(
            [1.0 + 0j, -0.5 + 0.5j, 0.75 - 0.25j, 0.25 + 0.25j, -0.25 + 0j, 0.5 + 0.25j, -0.5j, 0.25 - 0.25j],
            dtype=np.complex128,
        )
    f0 = (
        int(flags_0_override)
        if flags_0_override is not None
        else contracts.encode_flags_0(
            valid_old=valid_old,
            valid_new=valid_new,
            cone_pass=cone_pass,
            residual_pass=residual_pass,
            update_accepted=update_accepted,
            fallback_used=fallback_used,
            low_anchor_flag=low_anchor_flag,
            reserved=reserved,
        )
    )
    f1 = (
        int(flags_1_override)
        if flags_1_override is not None
        else contracts.encode_flags_1(alpha_safe=alpha_safe, mode=mode)
    )
    return contracts.pack_record_packet(q_old, q_safe, flags_0=f0, flags_1=f1)


def make_u3_packet_hex(*args: Any, **kwargs: Any) -> str:
    return make_u3_packet_bytes(*args, **kwargs).hex()


def make_atomic_row(
    example_id: str,
    primitive: str,
    *,
    prompt: str | None = None,
    packet_hex: str | None = None,
    target: str | None = None,
    condition: str = "1_orig",
    record_id: str | None = None,
    group_id: str | None = None,
) -> dict[str, Any]:
    prim = str(primitive).upper()
    if packet_hex is None:
        packet_hex = make_u3_packet_hex()
    if prompt is None:
        if prim == "P1":
            prompt = "Evaluate P=0.50e1+0.50e2 on safe: report HI/YES if amp >= 1.20, else LO/NO."
        elif prim == "P2":
            prompt = "Compare normalized output power of A=0.80e1+0.60e2 vs B=0.30e5+0.40e6 on safe. Pick stronger."
        elif prim == "P3":
            prompt = "Probe P=0.50e1+0.50e2. Pick trusted window (SAFE if accepted, OLD on fallback); verify amp >= 1.20."
        else:
            prompt = "Evaluate generic probe."
    if target is None:
        if prim == "P1":
            target = "S1:HI ANS:YES"
        elif prim == "P2":
            target = "S1:A ANS:A"
        else:
            target = "S1:SAFE ANS:YES"
    rid = record_id or example_id
    gid = group_id or rid
    return {
        "example_id": example_id,
        "record_id": rid,
        "group_id": gid,
        "primitive": prim,
        "condition": condition,
        "prompt": prompt,
        "packet_hex": packet_hex,
        "target": target,
    }


# ---------------------------------------------------------------------------
# Stage 13 Mock Backbone & Bridge Helpers
# ---------------------------------------------------------------------------

def instantiate_tiny_mock(
    *,
    num_layers: int = 32,
    hidden_size: int = 64,
    vocab_size: int = 256,
    seed: int = 13001,
    milestone: str = "M1",
) -> tuple[Any, Any]:
    """Instantiate TinyMockCausalLM & TinyMockTokenizer via Stage 13 public contracts."""
    torch.manual_seed(seed)
    if MilestoneResolver._module_exists_on_disk("mock_backbone"):
        lm_cls = MilestoneResolver.require_symbol_any(
            "mock_backbone", ("TinyMockCausalLM", "MockCausalLM"), milestone
        )
        tok_cls = MilestoneResolver.require_symbol_any(
            "mock_backbone", ("TinyMockTokenizer", "MockTokenizer"), milestone
        )
    else:
        lm_cls = MilestoneResolver.require_symbol_any(
            "bridge_v13", ("TinyMockCausalLM", "MockCausalLM"), milestone
        )
        tok_cls = MilestoneResolver.require_symbol_any(
            "bridge_v13", ("TinyMockTokenizer", "MockTokenizer"), milestone
        )

    tok = call_with_accepted_kwargs(tok_cls, vocab_size=vocab_size)
    lm = call_with_accepted_kwargs(
        lm_cls,
        vocab_size=getattr(tok, "vocab_size", vocab_size),
        hidden_size=hidden_size,
        num_layers=num_layers,
        num_hidden_layers=num_layers,
        d_model=hidden_size,
    )
    return lm, tok


def build_2560_stub(
    *,
    num_layers: int = 32,
    hidden_size: int = 2560,
    milestone: str = "M1",
) -> tuple[Any, Any]:
    """Build a lightweight D=2560 mock backbone stub without allocating full 4B weights."""
    bridge_mod = MilestoneResolver.require_module("bridge_v13", milestone)
    if hasattr(bridge_mod, "build_bridge_2560_stub"):
        return bridge_mod.build_bridge_2560_stub()
    if MilestoneResolver._module_exists_on_disk("mock_backbone"):
        mb = MilestoneResolver.require_module("mock_backbone", milestone)
        if hasattr(mb, "build_bridge_2560_stub"):
            return mb.build_bridge_2560_stub()

    import torch.nn as nn

    class _MinimalLayer(nn.Module):
        def forward(self, x: torch.Tensor, *args: Any, **kwargs: Any) -> torch.Tensor:
            return x

    class _MinimalConfig:
        def __init__(self) -> None:
            self.hidden_size = hidden_size
            self.num_hidden_layers = num_layers
            self.vocab_size = 256

    class _MinimalModel(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.layers = nn.ModuleList([_MinimalLayer() for _ in range(num_layers)])

    class _Minimal2560LM(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.config = _MinimalConfig()
            self.model = _MinimalModel()

        def forward(self, input_ids: torch.Tensor, **kwargs: Any) -> Any:
            raise RuntimeError("Minimal 2560 stub is for parameter/geometry verification only")

    tok_cls = None
    if MilestoneResolver._module_exists_on_disk("mock_backbone"):
        tok_cls = getattr(MilestoneResolver.require_module("mock_backbone", milestone), "TinyMockTokenizer", None)
    if tok_cls is None:
        tok_cls = getattr(bridge_mod, "TinyMockTokenizer", None)
    tok = tok_cls() if tok_cls is not None else None
    return _Minimal2560LM(), tok


def instantiate_bridge(
    lm: Any,
    tok: Any,
    *,
    arm: str = "O",
    train_stats: Mapping[str, Any] | None = None,
    milestone: str = "M1",
    **extra_kwargs: Any,
) -> Any:
    bridge_cls = MilestoneResolver.require_symbol("bridge_v13", "Stage13Bridge", milestone)
    stats = dict(train_stats or EXPECTED_TRAIN_STATS)
    kwargs = {
        "arm": arm,
        "device": torch.device("cpu"),
        "dtype": torch.float32,
        "use_grad_ckpt": False,
    }
    kwargs.update(extra_kwargs)
    return call_with_accepted_kwargs(bridge_cls, lm, tok, stats, **kwargs)


def greedy_generate_rows(
    bridge: Any,
    rows: Sequence[Mapping[str, Any]],
    *,
    mode: str = "normal",
    oracle_p: Any = None,
    pass_primitives: bool = True,
    max_new_tokens: int = 1,
    use_cache: bool = False,
    use_format_adapter: bool = True,
    return_first_step_logits: bool = True,
) -> dict[str, Any]:
    """Call ``bridge.greedy_generate_batch`` with row dicts and normalize output."""
    prompts = [str(r["prompt"]) for r in rows]
    packets = [str(r["packet_hex"]) for r in rows]
    ex_ids = [str(r.get("example_id", f"ex_{i}")) for i, r in enumerate(rows)]
    prims = [str(r.get("primitive", "")) for r in rows] if pass_primitives else None
    out = bridge.greedy_generate_batch(
        prompts,
        packets,
        mode=mode,
        oracle_p=oracle_p,
        primitive_ids=prims,
        use_format_adapter=use_format_adapter,
        max_new_tokens=max_new_tokens,
        use_cache=use_cache,
        example_ids=ex_ids,
        return_first_step_logits=return_first_step_logits,
    )
    if return_first_step_logits:
        results, first_logits = out
        stacked = torch.stack([torch.as_tensor(t).float() for t in first_logits], dim=0)
        return {"results": results, "first_step_logits": stacked}
    return {"results": out}


def make_physical_session(
    bridge: Any,
    rows: Sequence[Mapping[str, Any]],
    *,
    mode: str = "normal",
    oracle_p: Any = None,
    pass_primitives: bool = True,
    use_format_adapter: bool = True,
    rf_start: torch.Tensor | None = None,
    audit_records: list[dict[str, Any]] | None = None,
) -> Any:
    """Construct a ``PhysicalSessionV13`` from row dicts using ``bridge_v13``."""
    bridge_mod = MilestoneResolver.require_module("bridge_v13", "M1")
    pkt_batch = bridge_mod.decode_packet_batch_v13(
        [str(r["packet_hex"]) for r in rows], bridge.train_stats, device=bridge.device
    )
    bsz = len(rows)
    prim_t = (
        bridge_mod._coerce_primitive_ids([str(r.get("primitive", "")) for r in rows], bsz, bridge.device)
        if pass_primitives
        else None
    )
    rf_t = rf_start if rf_start is not None else torch.full((bsz,), 4, device=bridge.device, dtype=torch.long)
    op_t = torch.as_tensor(oracle_p, device=bridge.device, dtype=torch.float32) if oracle_p is not None else None
    return bridge_mod.PhysicalSessionV13(
        packet=pkt_batch,
        rf_start=rf_t,
        left_pad=torch.zeros((bsz,), device=bridge.device, dtype=torch.long),
        mode=mode,
        oracle_p=op_t,
        primitive_ids=prim_t,
        use_format_adapter=use_format_adapter,
        example_ids=[str(r.get("example_id", f"ex_{i}")) for i, r in enumerate(rows)],
        audit_records=audit_records,
    )


def forward_rows_differentiable(
    bridge: Any,
    rows: Sequence[Mapping[str, Any]],
    *,
    mode: str = "normal",
    oracle_p: Any = None,
    pass_primitives: bool = True,
    use_format_adapter: bool = True,
) -> tuple[torch.Tensor, Any]:
    """Run differentiable forward pass through Stage13Bridge tail for gradient tests."""
    bridge_mod = MilestoneResolver.require_module("bridge_v13", "M1")
    tok = bridge.tokenizer
    carrier = list(bridge.carrier_token_ids)
    seqs: list[list[int]] = []
    rf_starts: list[int] = []
    for r in rows:
        wrapped = bridge_mod.format_physical_prompt(str(r["prompt"]))
        p_ids = list(tok.encode(wrapped, add_special_tokens=False))
        rf_starts.append(len(p_ids))
        seqs.append(p_ids + carrier)
    max_l = max(len(s) for s in seqs)
    padded: list[list[int]] = []
    attn: list[list[int]] = []
    left_pads: list[int] = []
    pad_id = int(getattr(tok, "pad_token_id", 0) or 0)
    for s, rfs in zip(seqs, rf_starts):
        lp = max_l - len(s)
        left_pads.append(lp)
        padded.append([pad_id] * lp + s)
        attn.append([0] * lp + [1] * len(s))
    input_ids = torch.tensor(padded, device=bridge.device, dtype=torch.long)
    attn_mask = torch.tensor(attn, device=bridge.device, dtype=torch.long)
    rf_t = torch.tensor([lp + rfs for lp, rfs in zip(left_pads, rf_starts)], device=bridge.device, dtype=torch.long)
    sess = make_physical_session(
        bridge,
        rows,
        mode=mode,
        oracle_p=oracle_p,
        pass_primitives=pass_primitives,
        use_format_adapter=use_format_adapter,
        rf_start=rf_t,
    )
    sess.left_pad = torch.tensor(left_pads, device=bridge.device, dtype=torch.long)
    h_pre = bridge.extract_pre_earliest_hidden(input_ids, attn_mask)
    hf = bridge.forward_tail_from_earliest(h_pre, attn_mask, sess, use_grad_ckpt=False)
    logits = bridge.lm_head(hf[:, -1, :]).float()
    return logits, sess


class HeadWrapper(torch.nn.Module):
    """nn.Module wrapper allowing temporary logit instrumentation on bridge.lm_head."""

    def __init__(self, inner: torch.nn.Module, fn: Any) -> None:
        super().__init__()
        self.inner = inner
        self.fn = fn

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.fn(self.inner(x).float())


def freeze_for_joint_whitelist(bridge: Any) -> None:
    """Apply Stage 3 (joint) requires_grad contract on a freshly constructed bridge."""
    for p in bridge.format_adapter.parameters():
        p.requires_grad_(False)
    for p in bridge.R_F.parameters():
        p.requires_grad_(False)
    bridge.w_rf_gate.requires_grad_(False)
    for p in bridge.R_E.parameters():
        p.requires_grad_(True)
    if getattr(bridge, "P", None) is not None:
        bridge.P.requires_grad_(True)
    if getattr(bridge, "query_head", None) is not None:
        for p in bridge.query_head.parameters():
            p.requires_grad_(True)


def get_isometric_window_matrices(mod: Any) -> tuple[torch.Tensor, torch.Tensor]:
    """Extract (W_old, W_safe) from IsometricWindowWrite regardless of helper name."""
    if hasattr(mod, "get_window_matrices"):
        res = mod.get_window_matrices()
        return res[0], res[1]
    if hasattr(mod, "get_effective_matrices"):
        res = mod.get_effective_matrices()
        return res[0], res[1]
    raise AssertionError(
        f"IsometricWindowWrite ({type(mod).__name__}) exposes neither get_window_matrices nor get_effective_matrices."
    )


# ---------------------------------------------------------------------------
# Generic Contract Inspection & Utility Helpers
# ---------------------------------------------------------------------------

def call_with_accepted_kwargs(fn: Any, *args: Any, **kwargs: Any) -> Any:
    """Invoke callable passing only kwargs accepted by its signature (unless **kwargs)."""
    try:
        sig = inspect.signature(fn)
    except (TypeError, ValueError):
        return fn(*args, **kwargs)
    params = sig.parameters
    if any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params.values()):
        return fn(*args, **kwargs)
    filtered = {k: v for k, v in kwargs.items() if k in params}
    return fn(*args, **filtered)


def get_first_present(mapping: Mapping[str, Any], keys: Sequence[str], *, context: str = "mapping") -> Any:
    for key in keys:
        if key in mapping:
            return mapping[key]
    raise AssertionError(f"Expected one of {tuple(keys)!r} in {context}, found keys={sorted(mapping.keys())}")


def assert_finite_json_obj(obj: Any, path: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_finite_json_obj(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            assert_finite_json_obj(v, f"{path}[{idx}]")
    elif isinstance(obj, float):
        if not math.isfinite(obj):
            raise AssertionError(f"Non-finite float at {path}: {obj!r}")


def snapshot_tree(root: Path) -> set[str]:
    if not root.exists():
        return set()
    ignored_parts = {"__pycache__", ".pytest_cache"}
    return {
        p.relative_to(root).as_posix()
        for p in root.rglob("*")
        if p.is_file()
        and not any(part in ignored_parts for part in p.parts)
        and p.suffix.lower() not in {".pyc", ".pyo"}
    }


def run_cli(
    args: Sequence[str],
    *,
    env_overrides: Mapping[str, str] | None = None,
    timeout: int = 180,
) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if env_overrides:
        env.update(env_overrides)
    cmd = [sys.executable, "-B", *[str(a) for a in args]]
    return subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=False,
    )


def run_hygiene_scan(
    paths: Sequence[str | Path] | str | Path,
    *,
    max_file_bytes: int = 25 * 1024 * 1024,
) -> dict[str, Any]:
    contracts = get_contracts_mod()
    return contracts.check_hygiene(
        paths,
        repo_root=REPO_ROOT,
        max_file_bytes=max_file_bytes,
    )
