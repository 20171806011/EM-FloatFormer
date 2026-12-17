"""EM-FloatFormer Stage 12 Pilot — Process-Isolated Neural Worker (Feature F6).

Executes purely neural inference and query-distribution extraction (``p_hat``)
for Arms ``B0`` and ``B+`` in a dedicated subprocess strictly isolated from
``data_loader``, ``challenge_set``, ``eval_v12``, ``attribution_v12``,
``run_stage12_pilot``, ``contracts``, and ``baselines``.

Only stdlib, ``numpy``, ``torch``, and ``research.stage12_pilot.bridge_v12``
may be imported here.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Sequence

import numpy as np
import torch

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from research.stage12_pilot.bridge_v12 import (  # noqa: E402
    MAX_NEW_TOKENS,
    Stage12Bridge,
    VALID_MODES,
    load_stage12_backbone,
)

ALLOWED_WORKER_ARMS: frozenset[str] = frozenset({"B0", "B+"})
ALLOWED_INPUT_KEYS: frozenset[str] = frozenset({"example_id", "prompt", "packet_hex"})
BANNED_RUNTIME_MODULES: tuple[str, ...] = (
    "baselines",
    "contracts",
    "data_loader",
    "challenge_set",
    "eval_v12",
    "attribution_v12",
    "run_stage12_pilot",
)


def _assert_runtime_isolation() -> None:
    repo_root_resolved = _REPO_ROOT.resolve()
    for mod_name, mod_obj in list(sys.modules.items()):
        parts = mod_name.split(".")
        is_repo_mod = False
        mod_file = getattr(mod_obj, "__file__", None)
        if mod_file:
            try:
                Path(mod_file).resolve().relative_to(repo_root_resolved)
                is_repo_mod = True
            except Exception:
                is_repo_mod = False
        for bad in BANNED_RUNTIME_MODULES:
            if mod_name == bad:
                raise RuntimeError(f"Runtime isolation breach: banned module {mod_name!r} loaded")
            if bad in parts and (is_repo_mod or parts[0] in ("research", "stage10", "stage11_pilot", "stage12_pilot")):
                raise RuntimeError(f"Runtime isolation breach: banned module {mod_name!r} loaded")


def _load_sanitized_jsonl(path: Path) -> list[dict[str, str]]:
    if not path.is_file():
        raise FileNotFoundError(f"Sanitized input JSONL not found: {path}")
    rows: list[dict[str, str]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line_no, line in enumerate(fh, start=1):
            s = line.strip()
            if not s:
                continue
            obj = json.loads(s)
            if not isinstance(obj, dict):
                raise ValueError(f"Line {line_no}: expected JSON object, got {type(obj).__name__}")
            keys = set(obj.keys())
            if keys != ALLOWED_INPUT_KEYS:
                extra = sorted(keys - ALLOWED_INPUT_KEYS)
                missing = sorted(ALLOWED_INPUT_KEYS - keys)
                raise ValueError(
                    f"Line {line_no}: sanitized input keys must be exactly {sorted(ALLOWED_INPUT_KEYS)}; "
                    f"extra={extra}, missing={missing}"
                )
            ex_id = obj["example_id"]
            prompt = obj["prompt"]
            pkt_hex = obj["packet_hex"]
            if not isinstance(ex_id, str) or not isinstance(prompt, str) or not isinstance(pkt_hex, str):
                raise ValueError(f"Line {line_no}: example_id, prompt, and packet_hex must be strings")
            if len(pkt_hex) != 68:
                raise ValueError(f"Line {line_no}: packet_hex must be 68 hex chars, got {len(pkt_hex)}")
            bytes.fromhex(pkt_hex)
            rows.append(
                {
                    "example_id": ex_id,
                    "prompt": prompt,
                    "packet_hex": pkt_hex,
                }
            )
    if not rows:
        raise ValueError(f"Sanitized input JSONL is empty: {path}")
    return rows


def _load_checkpoint_metadata(ckpt_path: Path, expected_arm: str) -> tuple[int, dict[str, Any]]:
    if not ckpt_path.is_file():
        raise FileNotFoundError(f"Checkpoint not found: {ckpt_path}")
    try:
        payload = torch.load(ckpt_path, map_location="cpu", weights_only=True)
    except Exception:
        payload = torch.load(ckpt_path, map_location="cpu", weights_only=False)
    if not isinstance(payload, dict):
        raise ValueError("Invalid checkpoint payload: expected dict")
    ckpt_arm = payload.get("arm")
    if ckpt_arm != expected_arm:
        raise ValueError(f"Checkpoint arm {ckpt_arm!r} != requested arm {expected_arm!r}")
    if "hidden_size" not in payload or "train_stats" not in payload:
        raise ValueError("Checkpoint missing required 'hidden_size' or 'train_stats'")
    hidden_size = int(payload["hidden_size"])
    train_stats = dict(payload["train_stats"])
    return hidden_size, train_stats


def _build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Stage 12 process-isolated neural inference worker (B0/B+ only).")
    ap.add_argument("--checkpoint", type=Path, required=True)
    ap.add_argument("--sanitized-input-jsonl", type=Path, required=True)
    ap.add_argument("--output-jsonl", type=Path, required=True)
    ap.add_argument("--arm", type=str, required=True)
    ap.add_argument("--mode", type=str, default="normal", choices=[m for m in VALID_MODES if m != "format_only"])
    ap.add_argument("--mock-tiny", action="store_true")
    ap.add_argument("--dtype", type=str, default="bf16", choices=("bf16", "fp16", "auto"))
    ap.add_argument("--max-new-tokens", type=int, default=MAX_NEW_TOKENS)
    ap.add_argument("--max-bucket-bs", type=int, default=32)
    ap.add_argument("--no-use-cache", action="store_true")
    ap.add_argument("--seed", type=int, default=20261203)
    return ap


def run_worker(argv: Sequence[str] | None = None) -> int:
    _assert_runtime_isolation()
    args = _build_parser().parse_args(argv)

    arm = str(args.arm)
    if arm not in ALLOWED_WORKER_ARMS:
        raise ValueError(f"neural_worker allows ONLY arms {sorted(ALLOWED_WORKER_ARMS)}, got {arm!r}")

    rows = _load_sanitized_jsonl(args.sanitized_input_jsonl)
    ckpt_hidden_size, train_stats = _load_checkpoint_metadata(args.checkpoint, arm)

    lm, tok, device, dtype, meta = load_stage12_backbone(
        mock_tiny=bool(args.mock_tiny),
        mock_hidden_size=ckpt_hidden_size,
        thin_mock=True,
        seed=int(args.seed),
        dtype_str=str(args.dtype),
    )
    bridge = Stage12Bridge(
        backbone=lm,
        tokenizer=tok,
        train_stats=train_stats,
        arm=arm,
        device=device,
        dtype=dtype,
        use_grad_ckpt=False,
        model_meta=meta,
        is_mock=bool(args.mock_tiny),
        seed=int(args.seed),
    )
    bridge.load_checkpoint(args.checkpoint)
    bridge.eval()
    for p in bridge.parameters():
        p.requires_grad_(False)

    prompts = [r["prompt"] for r in rows]
    packets_hex = [r["packet_hex"] for r in rows]
    example_ids = [r["example_id"] for r in rows]

    results = bridge.greedy_generate_batch(
        prompts,
        packets_hex,
        mode=str(args.mode),
        oracle_p=None,
        use_format_adapter=True,
        max_new_tokens=int(args.max_new_tokens),
        use_cache=not bool(args.no_use_cache),
        max_bucket_bs=int(args.max_bucket_bs),
        example_ids=example_ids,
    )
    assert len(results) == len(rows)

    _assert_runtime_isolation()

    out_path = Path(args.output_jsonl)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8", newline="\n") as fh:
        for src, res in zip(rows, results):
            raw_text = str(res.get("raw_text", res.get("raw_output", "")))
            p_hat_raw = res.get("p_hat")
            p_hat_out: list[list[float]] | None = None
            if p_hat_raw is not None:
                arr = np.asarray(p_hat_raw, dtype=np.float64)
                if arr.shape != (2, 8) or not bool(np.all(np.isfinite(arr))):
                    raise ValueError(f"Invalid p_hat for {src['example_id']}: shape={arr.shape}")
                p_hat_out = [[float(v) for v in row_v] for row_v in arr.tolist()]
            out_obj = {
                "example_id": src["example_id"],
                "raw_text": raw_text,
                "raw_output": raw_text,
                "token_ids": [int(t) for t in res.get("token_ids", [])],
                "p_hat": p_hat_out,
                "fallback_count": int(res.get("fallback_count", 0)),
            }
            fh.write(json.dumps(out_obj, ensure_ascii=False) + "\n")
    return 0


def main() -> int:
    return run_worker(None)


if __name__ == "__main__":
    raise SystemExit(main())
