"""Stage 20A/B Strict State-Machine Runner (`EMFF-S20-21-A63-v1` Sections 3.4, 4, 5).

Subcommands (ZERO `--force`, ZERO `--n-blind`, ZERO `--max-steps` bypass flags!):
- `preflight_public`: CPU-only Section 4.1 exhaustive `4^4 * 2^2 * 24` + C4 orbit audit, spacing
                      disjointness, `fixture_cpu` isolation & dual-oracle audit, fit-only lookup
                      baselines, tokenizer verification, and optional `--key-commitments` lock ->
                      `cpu_receipt.json`, `lock.json`, `env.json`.
- `smoke_l4`:         Host load (`Qwen/Qwen3.5-4B` BF16 `TF32=False` SDPA or CPU `--mock`), RND BF16
                      audit, LoRA whitelist (`init=20100`), signal blinding, deceptive pure-text bypass
                      (`max_abs_diff == 0.0` under `prefix_latched` + empty mask & `None`), fork vs
                      full-prefix parity across A/B & all 5 frames (frozen + per-interface 2 discarded
                      steps), margin-only grad > 0 -> `smoke_l4_receipt.json`, `env_gpu.json`.
- `run_arm_d0`:       Arm A-only capacity check (`init=20200`, `m=16`, check at step `128`, max `256`,
                      `>= 15/16` on all 3 main panels, grad/margin-grad guards) ->
                      `arm_A/d0_receipt.json` (plus `arm_A/closure_receipt.json` on `STOP_D0`).
- `run_arm_diag`:     Arm A or B diagnostic (`init=20300`, S1 `192` -> `diag_atomic_val >= 29/32`
                      + direct `POWER/NULL == 0/32` + bypass -> S2 `m=128, T=256` -> `dev_gate >= 57/64`
                      + `CF64 >= 57/64` + `dev_eng 8/8` + direct `POWER/NULL/TEXT_STRUCT == 0` +
                      `dev_gate` fit-only lookup baselines) -> `arm_{A|B}/diag_receipt.json`.
- `run_arm_prod`:     Arm A or B production (`init=20400`, `--prod-stage all|full|power`, atomic disk
                      checkpoints & verified resumability at S1 and `[384,576,768]`):
                      prod S1 `192` -> `prod_atomic_val >= 29/32` + controls + bypass -> prod S2
                      `m=384, T=768` -> `calib 128` selection -> `arm_{A|B}/prod_receipt.json`;
                      independent matched-budget `POWER_68` LoRA `192+768` + own `calib` selection ->
                      `arm_{A|B}/prod_power_indep_receipt.json`, `arm_{A|B}/calib_selection_receipt.json`,
                      `arm_{A|B}/seal_receipt.json`.
- `score_sealed_blind`: Strict once-only escrow evaluation requiring explicit two-arm barrier completion,
                      non-empty 3-scope key commitments in `lock.json`, and 3 distinct 32-byte sealed
                      keys (`--escrow-keys-file` or hex args/env) -> seals truth-free `raw_frames.json`
                      BEFORE merging truth -> `slot_table.json`, `s20_final_report.json`, `closure.json`.
"""
from __future__ import annotations

import argparse
from collections import Counter, OrderedDict
from dataclasses import dataclass
import gc
import hashlib
import hmac
import importlib.metadata
import importlib.util
import json
import math
import os
from pathlib import Path
import platform
import re
import time
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn

from . import (
    S20_DOMAIN_PREFIX,
    S20_GLOBAL_TORCH_SEED,
    S20_HOST_REPO,
    S20_HOST_REV,
    S20_INIT_SEEDS,
    S20_LOCKED_EMBED_C,
    S20_SEALED_SPLITS,
    S20_SPEC_ID,
    S20_SPEC_SHA256,
)
from .bcont_rnd_s20 import (
    S20BContRndFrontend,
    audit_s20_bcont_rnd_frontend,
)
from .data_s20 import (
    ALL_S4_PERMS,
    AT_CLASSES,
    QuantizedOperatorState,
    S20AbstRoot,
    S20AtomicRoot,
    S20B1Root,
    S20B2Root,
    S20DirectionRoot,
    S20Mode,
    S20QuerySpec,
    S20SelEngRoot,
    audit_domain_isolation_registry,
    audit_s20_exhaustive_comp_and_orbit,
    audit_spacing_supports,
    build_s20_ab_panel,
    build_s20_at_panel,
    build_s20_b1_panel,
    build_s20_b2_panel,
    build_s20_dir_panel,
    build_s20_sealed_escrow_bundle,
    build_s20_sel_eng_panel,
    canonicalize_state_and_aliases,
    compute_key_commitment,
    encode_s20_state_to_307d_rows,
    evaluate_fit_only_lookup_baselines,
    extract_s20_operator_state,
    is_sealed_split,
    mask_slot_and_incident_pairs,
    page_sha256,
    permute_operator_state,
    rebuild_query_with_canonical_aliases,
    render_s20_struct_table,
    verify_lossless_24_to_307,
)
from .lora_cache_s20 import (
    PrefilledParentRecord,
    S20HostBundle,
    collect_s20_lora_params,
    fork_and_generate_s20_strict,
    hash_lora_snapshot,
    inject_s20_lora,
    inspect_s20_cache_telemetry,
    load_s20_host_bundle,
    load_s20_lora_weights,
    prefill_parent_page_s20,
    render_s20_chat_segments,
    reset_s20_lora_weights,
    resolve_primary_eos_id,
    snapshot_s20_lora_weights,
    verify_deceptive_text_native_bypass_s20,
    verify_fork_vs_uncached_parity_s20,
    verify_parent_intact,
    verify_tokenizer_s20_contract,
)
from .losses_rollin_s20 import (
    S20Interface,
    build_s1_step_batches,
    build_s20_at_pair_queues,
    build_s20_calib_views,
    build_s20_composite_pair_pools,
    build_s2_step_batches,
    compute_s20_calib_ce_fp64,
    compute_s20_pair_step_loss,
    create_s20_optimizer,
    s20_lr_schedule,
)
from .stats_s20 import evaluate_s20_30slot_report

ArmName = Literal["A", "B"]
ProdStage = Literal["all", "full", "power"]

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_VALID_STOP_STATUSES_BY_ARM: dict[ArmName, frozenset[str]] = {
    "A": frozenset({"STOP_D0", "STOP_ATOMIC_ID", "STOP_DEV", "STOP_PROD_ATOMIC"}),
    "B": frozenset({"STOP_ATOMIC_ID", "STOP_DEV", "STOP_PROD_ATOMIC"}),
}


def _log(msg: str) -> None:
    """Emit flushed progress telemetry so long L4 Colab runs never hit idle timeouts (BLK-08)."""
    print(msg, flush=True)


def _normalize_arm(raw: str) -> ArmName:
    val = str(raw).strip()
    if val in ("A", "20A"):
        return "A"
    if val in ("B", "20B"):
        return "B"
    raise ValueError(f"Unknown arm={raw!r}; expected 'A', 'B', '20A', or '20B'")


def _arm_to_interface(arm: ArmName) -> S20Interface:
    if arm == "A":
        return "b_struct"
    if arm == "B":
        return "b_cont"
    raise ValueError(f"Unknown arm={arm!r}; expected 'A' or 'B'")


def _arm_dir(out_dir: Path, arm: ArmName) -> Path:
    return out_dir / f"arm_{arm}"


def _arm_ckpt_dir(out_dir: Path, arm: ArmName) -> Path:
    return _arm_dir(out_dir, arm) / "checkpoints"


# ---------------------------------------------------------------------------
# Hard-Locked Real Schedule vs Internal CPU-Mock Scale Config
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class _ScheduleConfig:
    is_mock: bool
    at_train_per_class: int
    at_val_per_class: int
    s1_steps: int
    at_val_pass_thresh: int
    d0_m: int
    d0_at_per_class: int
    d0_sel: int
    d0_steps: int
    d0_check_steps: tuple[int, ...]
    d0_pass_thresh: int
    diag_m: int
    diag_sel: int
    diag_steps: int
    dev_n: int
    dev_pass_thresh: int
    dev_eng_n: int
    prod_m: int
    prod_sel: int
    prod_steps: int
    prod_ckpts: tuple[int, ...]
    calib_n: int
    blind_n: int
    dir_n: int
    eng_n: int
    warmup_steps: int


REAL_LOCKED_SCHEDULE = _ScheduleConfig(
    is_mock=False,
    at_train_per_class=48,
    at_val_per_class=8,
    s1_steps=192,
    at_val_pass_thresh=29,
    d0_m=16,
    d0_at_per_class=4,
    d0_sel=4,
    d0_steps=256,
    d0_check_steps=(128, 256),
    d0_pass_thresh=15,
    diag_m=128,
    diag_sel=32,
    diag_steps=256,
    dev_n=64,
    dev_pass_thresh=57,
    dev_eng_n=8,
    prod_m=384,
    prod_sel=96,
    prod_steps=768,
    prod_ckpts=(384, 576, 768),
    calib_n=128,
    blind_n=64,
    dir_n=64,
    eng_n=8,
    warmup_steps=16,
)

# Strictly for CPU `--mock` unit/integration tests (NEVER accepted by real CUDA runs!)
MOCK_UNIT_SCHEDULE = _ScheduleConfig(
    is_mock=True,
    at_train_per_class=1,
    at_val_per_class=1,
    s1_steps=1,
    at_val_pass_thresh=0,
    d0_m=1,
    d0_at_per_class=1,
    d0_sel=1,
    d0_steps=1,
    d0_check_steps=(1,),
    d0_pass_thresh=0,
    diag_m=1,
    diag_sel=1,
    diag_steps=1,
    dev_n=1,
    dev_pass_thresh=0,
    dev_eng_n=1,
    prod_m=1,
    prod_sel=1,
    prod_steps=2,
    prod_ckpts=(1, 2),
    calib_n=1,
    blind_n=2,
    dir_n=2,
    eng_n=1,
    warmup_steps=1,
)


def _schedule_for(mock: bool) -> _ScheduleConfig:
    return MOCK_UNIT_SCHEDULE if mock else REAL_LOCKED_SCHEDULE


# ---------------------------------------------------------------------------
# Deterministic JSON / Checkpoint IO, Receipt Builders & Key Commitment Helpers
# ---------------------------------------------------------------------------

def _assert_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{i}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj}")


def write_json_lf(path: Path, payload: dict[str, Any]) -> str:
    """Atomically write strictly finite, UTF-8, LF-only JSON and return its SHA-256 digest."""
    _assert_finite(payload, path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def _atomic_torch_save(payload: Any, path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    torch.save(payload, tmp)
    os.replace(tmp, path)


def _receipt_base(
    *,
    stage: str,
    status: str,
    mock: bool,
    wall_seconds: float,
    arm: ArmName | None = None,
) -> dict[str, Any]:
    rec: dict[str, Any] = {
        "spec_id": S20_SPEC_ID,
        "spec_sha256": S20_SPEC_SHA256,
        "stage": stage,
        "status": status,
        "is_mock": bool(mock),
        "mock": bool(mock),
        "wall_seconds": round(float(wall_seconds), 3),
        "elapsed_s": round(float(wall_seconds), 3),
    }
    if arm is not None:
        rec["arm"] = arm
        rec["arm_id"] = "20A" if arm == "A" else "20B"
    return rec


def _write_arm_stop_closure(
    out_dir: Path,
    *,
    arm: ArmName,
    stop_status: str,
    trigger_stage: str,
    reason: str,
    mock: bool,
    wall_seconds: float,
) -> dict[str, Any]:
    doc = {
        **_receipt_base(stage="arm_closure", status=stop_status, mock=mock, wall_seconds=wall_seconds, arm=arm),
        "blind_status": "NOT_RUN",
        "checkpoint_sha256": None,
        "trigger_stage": trigger_stage,
        "reason": reason,
    }
    write_json_lf(_arm_dir(out_dir, arm) / "closure_receipt.json", doc)
    return doc


def read_json_checked(path: Path, *, expect_mock: bool | None = None) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Missing required upstream receipt: {path.name}")
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise RuntimeError(f"Receipt root is not a JSON object in {path.name}")
    if data.get("spec_id") != S20_SPEC_ID:
        raise RuntimeError(f"Spec ID mismatch in {path.name}: {data.get('spec_id')} != {S20_SPEC_ID}")
    if data.get("spec_sha256") != S20_SPEC_SHA256:
        raise RuntimeError(f"Spec SHA-256 mismatch in {path.name}: {data.get('spec_sha256')} != {S20_SPEC_SHA256}")
    if expect_mock is not None:
        if "is_mock" not in data or not isinstance(data["is_mock"], bool):
            raise RuntimeError(f"Missing explicit boolean is_mock in {path.name}")
        if data["is_mock"] != bool(expect_mock):
            raise RuntimeError(
                f"Mock/Real isolation violation in {path.name}: receipt is_mock={data['is_mock']} vs run is_mock={expect_mock}"
            )
        if "mock" in data and bool(data["mock"]) != bool(expect_mock):
            raise RuntimeError(
                f"Mock/Real isolation violation in {path.name}: receipt mock={data['mock']} vs run is_mock={expect_mock}"
            )
    return data


def _extract_scope_commitments_strict(raw_obj: Any, *, source_name: str) -> dict[str, str]:
    """Extract and validate non-empty 64-hex commitments for ALL 3 sealed scopes (`blind`, `dir_64`, `eng_8`)."""
    if not isinstance(raw_obj, dict):
        raise RuntimeError(f"Invalid key_commitments structure in {source_name}")
    # Support nested `{"key_commitments": ...}` (lock_manifest / lock.json) or `{"scopes": ...}` or flat dict
    cand = raw_obj.get("key_commitments", raw_obj)
    if not isinstance(cand, dict):
        raise RuntimeError(f"Invalid key_commitments field in {source_name}")
    scopes_container = cand.get("scopes", cand)
    if not isinstance(scopes_container, dict):
        raise RuntimeError(f"Invalid key_commitments.scopes field in {source_name}")

    out: dict[str, str] = {}
    for scope in S20_SEALED_SPLITS:
        entry = scopes_container.get(scope)
        if entry is None and scopes_container is not cand:
            entry = cand.get(scope)
        if isinstance(entry, dict):
            hex_val = entry.get("commitment_sha256")
        else:
            hex_val = entry
        if not isinstance(hex_val, str) or not _HEX64_RE.match(hex_val):
            raise RuntimeError(
                f"Missing or malformed 64-hex key commitment for scope {scope!r} in {source_name}"
            )
        out[scope] = hex_val
    return out


def _load_key_commitments_file(path: Path) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Key commitments file not found: {path.name}")
    doc = json.loads(path.read_text(encoding="utf-8"))
    scopes = _extract_scope_commitments_strict(doc, source_name=path.name)
    out: dict[str, Any] = {
        "blind": scopes["blind"],
        "dir_64": scopes["dir_64"],
        "eng_8": scopes["eng_8"],
        "scopes": dict(scopes),
    }
    bundle_sha = doc.get("bundle_commitment_sha256") or (
        doc.get("key_commitments", {}).get("bundle_commitment_sha256")
        if isinstance(doc.get("key_commitments"), dict)
        else None
    )
    if isinstance(bundle_sha, str) and _HEX64_RE.match(bundle_sha):
        out["bundle_commitment_sha256"] = bundle_sha
    return out


def _load_escrow_keys_file(path: Path) -> tuple[bytes, bytes, bytes]:
    """Load 3 distinct 32-byte sealed keys from ephemeral `/dev/shm` JSON file (BLK-04)."""
    if not path.is_file():
        raise FileNotFoundError(f"Escrow keys file not found: {path.name}")
    doc = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(doc, dict):
        raise ValueError("Escrow keys file root must be a JSON object")
    src = doc.get("keys_hex", doc)
    if not isinstance(src, dict):
        raise ValueError("Escrow keys file missing valid keys mapping")

    def _get_hex(scope: str, alt_name: str) -> bytes:
        val = src.get(alt_name) if src.get(alt_name) is not None else src.get(scope)
        if not isinstance(val, str) or not _HEX64_RE.match(val.lower()):
            raise ValueError(f"Missing or malformed 64-hex key for {scope!r} / {alt_name!r} in escrow keys file")
        raw = bytes.fromhex(val)
        if len(raw) != 32:
            raise ValueError(f"Expected 32-byte key for {scope!r}, got {len(raw)}")
        return raw

    kb = _get_hex("blind", "K_blind")
    kd = _get_hex("dir_64", "K_dir_64")
    ke = _get_hex("eng_8", "K_eng_8")
    if len({kb, kd, ke}) != 3:
        raise ValueError("Escrow keys for blind, dir_64, and eng_8 must be three distinct 32-byte keys")
    return kb, kd, ke


def _base_frozen_weights_sha256(model: nn.Module) -> str:
    """SHA-256 over all frozen (non-LoRA) parameter tensors to prove zero unintended mutation."""
    h = hashlib.sha256()
    items = sorted(
        (name.replace(".base_layer.", "."), p)
        for name, p in model.named_parameters()
        if not (name.endswith(".lora_A") or name.endswith(".lora_B"))
    )
    for name, p in items:
        t = p.detach().cpu().contiguous()
        h.update(f"{name}:{tuple(t.shape)}:{t.dtype}:".encode("ascii"))
        h.update(t.reshape(-1).view(torch.uint8).numpy().tobytes())
    return h.hexdigest()


def _compute_ref_digest(
    bundle: S20HostBundle,
    *,
    arm: ArmName,
    frontend: S20BContRndFrontend | None,
) -> str:
    """Compute canonical 64-hex cryptographic digest for frozen reference `A0` or `B0_ref` (BLK-06)."""
    ref_name = "A0" if arm == "A" else "B0_ref"
    h = hashlib.sha256()
    h.update(f"{S20_SPEC_SHA256}|{ref_name}|{bundle.repo_id}|{bundle.revision}|".encode("utf-8"))
    h.update(_base_frozen_weights_sha256(bundle.model).encode("ascii"))
    if arm == "B":
        assert frontend is not None
        q_cpu = frontend.Q.detach().cpu().contiguous()
        h.update(f"|embed_c={S20_LOCKED_EMBED_C:.16f}|Q:".encode("ascii"))
        h.update(q_cpu.reshape(-1).view(torch.uint8).numpy().tobytes())
    return h.hexdigest()


def collect_env_manifest(bundle: S20HostBundle | None = None) -> dict[str, Any]:
    def _pkg_ver(name: str) -> str | None:
        try:
            return importlib.metadata.version(name)
        except Exception:
            return None

    gpu_name = None
    vram_gb = 0.0
    if bundle is not None and bundle.device.type == "cuda" and torch.cuda.is_available():
        gpu_name = torch.cuda.get_device_name(0)
        vram_gb = round(float(torch.cuda.get_device_properties(0).total_memory) / (1024**3), 3)

    is_mock = bool(bundle.is_mock) if bundle is not None else False
    return {
        "spec_id": S20_SPEC_ID,
        "spec_sha256": S20_SPEC_SHA256,
        "domain_prefix": S20_DOMAIN_PREFIX,
        "python_version": platform.python_version(),
        "torch_version": torch.__version__,
        "numpy_version": np.__version__,
        "transformers_version": _pkg_ver("transformers"),
        "flash_linear_attention_available": importlib.util.find_spec("fla") is not None,
        "flash_linear_attention_version": _pkg_ver("flash-linear-attention"),
        "torch_num_threads": torch.get_num_threads(),
        "global_torch_seed": S20_GLOBAL_TORCH_SEED,
        "allow_tf32_matmul": bool(torch.backends.cuda.matmul.allow_tf32) if torch.cuda.is_available() else False,
        "allow_tf32_cudnn": bool(torch.backends.cudnn.allow_tf32) if torch.cuda.is_available() else False,
        "host_repo": bundle.repo_id if bundle is not None else S20_HOST_REPO,
        "host_revision": bundle.revision if bundle is not None else S20_HOST_REV,
        "device": str(bundle.device) if bundle is not None else "cpu",
        "dtype": str(bundle.dtype) if bundle is not None else "float32",
        "is_mock": is_mock,
        "mock": is_mock,
        "gpu_name": gpu_name,
        "vram_total_gb": vram_gb,
    }


def _cleanup_mem() -> None:
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()


def _seed_everything() -> None:
    torch.manual_seed(S20_GLOBAL_TORCH_SEED)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(S20_GLOBAL_TORCH_SEED)


def _summarize_batches_queue(
    batches: Sequence[Sequence[Any]],
    *,
    pool_sizes: dict[str, int],
    stage_name: str,
) -> dict[str, Any]:
    """Deterministic Section 4.5 queue manifest & SHA-256 of ordered `pair_id` sequence (F-07)."""
    h = hashlib.sha256()
    total_pairs = 0
    for step_idx, step_pairs in enumerate(batches, start=1):
        for pr in step_pairs:
            total_pairs += 1
            h.update(f"{step_idx}:{pr.queue_name}:{pr.pair_id}\n".encode("utf-8"))
    return {
        "stage": stage_name,
        "total_steps": len(batches),
        "total_pairs": total_pairs,
        "pool_sizes": dict(sorted(pool_sizes.items())),
        "ordered_pair_ids_sha256": h.hexdigest(),
    }


# ---------------------------------------------------------------------------
# Shared Inference Helpers: Canonical Prefill, Bounded Parent LRU & Strict Eval
# ---------------------------------------------------------------------------

def _prefill_state_once(
    bundle: S20HostBundle,
    state: QuantizedOperatorState,
    *,
    interface: S20Interface,
    gate_mode: Literal["frozen", "prefix_latched"],
    frontend: S20BContRndFrontend | None,
    page_hash: str,
) -> PrefilledParentRecord:
    """Prefill one canonicalized `QuantizedOperatorState` ONCE before any late query."""
    verify_lossless_24_to_307(state)
    placeholder_suf = "\n</iq_signal>\nBindings: Cedar=S0\nTask: JUMP\nA=CLEAN\nReply:"
    if interface == "b_struct":
        tbl = render_s20_struct_table(state)
        p_ids, sig_ids, _ = render_s20_chat_segments(
            bundle.tokenizer, user_suffix=placeholder_suf, signal_text=tbl
        )
        return prefill_parent_page_s20(
            bundle.model,
            prefix_ids=p_ids,
            signal_embeds=None,
            signal_text_ids=sig_ids,
            page_sha256=page_hash,
            state_sha256=state.state_sha256,
            device=bundle.device,
            dtype=bundle.dtype,
            gate_mode=gate_mode,
        )

    assert frontend is not None
    p_ids, _, _ = render_s20_chat_segments(
        bundle.tokenizer, user_suffix=placeholder_suf, signal_text=None
    )
    with torch.no_grad():
        sig_emb = frontend(state, out_dtype=bundle.dtype)
    return prefill_parent_page_s20(
        bundle.model,
        prefix_ids=p_ids,
        signal_embeds=sig_emb,
        signal_text_ids=None,
        page_sha256=page_hash,
        state_sha256=state.state_sha256,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode=gate_mode,
    )


class _ParentPrefillLRU:
    """Bounded per-evaluation LRU parent cache verifying immutability once per parent (F-05, MAJ-03)."""

    def __init__(self, max_entries: int = 8) -> None:
        self._max = max(1, int(max_entries))
        self._cache: OrderedDict[tuple[str, str, str], PrefilledParentRecord] = OrderedDict()
        self.prefills: int = 0
        self.hits: int = 0
        self.all_intact: bool = True

    def get_or_prefill(
        self,
        bundle: S20HostBundle,
        state: QuantizedOperatorState,
        *,
        interface: S20Interface,
        gate_mode: Literal["frozen", "prefix_latched"],
        frontend: S20BContRndFrontend | None,
        page_hash: str,
    ) -> PrefilledParentRecord:
        key = (state.state_sha256, str(interface), str(gate_mode))
        if key in self._cache:
            self._cache.move_to_end(key)
            self.hits += 1
            return self._cache[key]
        parent = _prefill_state_once(
            bundle, state, interface=interface, gate_mode=gate_mode, frontend=frontend, page_hash=page_hash
        )
        self.prefills += 1
        self._cache[key] = parent
        while len(self._cache) > self._max:
            _, evicted = self._cache.popitem(last=False)
            self.all_intact = self.all_intact and verify_parent_intact(evicted)
        return parent

    def verify_and_clear(self) -> bool:
        try:
            for parent in self._cache.values():
                self.all_intact = self.all_intact and verify_parent_intact(parent)
            return self.all_intact
        finally:
            self._cache.clear()


def _eval_query_on_parent(
    bundle: S20HostBundle,
    parent: PrefilledParentRecord,
    query: S20QuerySpec,
    *,
    verify_parent_immutable: bool = False,
) -> dict[str, Any]:
    _, _, s_ids = render_s20_chat_segments(
        bundle.tokenizer, user_suffix=query.user_suffix, signal_text=None
    )
    return fork_and_generate_s20_strict(
        bundle.model,
        bundle.tokenizer,
        parent,
        query=query,
        suffix_ids=s_ids,
        device=bundle.device,
        dtype=bundle.dtype,
        verify_parent_immutable=verify_parent_immutable,
    )


def _check_s1_gate_pass(
    *,
    at_full: dict[str, Any],
    at_pow: dict[str, Any],
    at_null: dict[str, Any],
    bypass_s1: dict[str, Any],
    pass_thresh: int,
) -> bool:
    """Unified Section 3.4 / F-06 S1 atomic_val + hard-control + bypass gate shared by diag & prod."""
    return bool(
        at_full["strict_pass"] >= int(pass_thresh)
        and at_pow["strict_pass"] == 0
        and at_null["strict_pass"] == 0
        and at_pow["ctrl_twin_identical_all"]
        and at_null["ctrl_twin_identical_all"]
        and at_full["cache_intact_all"]
        and at_pow["cache_intact_all"]
        and at_null["cache_intact_all"]
        and bypass_s1["passed"]
    )


# ---------------------------------------------------------------------------
# Panel & Gate Evaluators (AT, Main+CF64, DIR-64, ENG-8)
# ---------------------------------------------------------------------------

def evaluate_s20_atomic_val_gate(
    bundle: S20HostBundle,
    at_roots: Sequence[S20AtomicRoot],
    *,
    interface: S20Interface,
    gate_mode: Literal["frozen", "prefix_latched"],
    mode: S20Mode = "full",
    frontend: S20BContRndFrontend | None = None,
    allowed_splits: frozenset[str] = frozenset({"diag_atomic_val", "prod_atomic_val", "fixture_cpu", "smoke"}),
    progress_label: str | None = None,
) -> dict[str, Any]:
    """Strictly typed `atomic_val` evaluator: REJECTS any composite root or non-val split!"""
    if not at_roots:
        raise ValueError("atomic_val roots cannot be empty")
    for r in at_roots:
        if not isinstance(r, S20AtomicRoot):
            raise TypeError(
                f"atomic_val strictly accepts S20AtomicRoot ONLY (got {type(r).__name__}); refusing composite input!"
            )
        if r.split not in allowed_splits:
            raise ValueError(
                f"atomic_val received disallowed split {r.split!r} (allowed={sorted(allowed_splits)})"
            )

    t_start = time.monotonic()
    lru = _ParentPrefillLRU(max_entries=(8 if bundle.device.type == "cuda" else 16))
    per_class_pass: dict[str, int] = {cls: 0 for cls in AT_CLASSES}
    per_class_tot: dict[str, int] = {cls: 0 for cls in AT_CLASSES}
    total_pass = 0
    ctrl_twin_identical_all = True
    raw_frames: list[dict[str, Any]] = []
    n_roots = len(at_roots)

    try:
        for idx_r, r in enumerate(at_roots, start=1):
            st_a = extract_s20_operator_state(r.page_a, mode=mode)
            st_b = extract_s20_operator_state(r.page_b, mode=mode)
            st_a, _, _ = canonicalize_state_and_aliases(st_a)
            st_b, _, _ = canonicalize_state_and_aliases(st_b)

            pa = lru.get_or_prefill(
                bundle, st_a, interface=interface, gate_mode=gate_mode, frontend=frontend, page_hash=page_sha256(r.page_a)
            )
            pb = lru.get_or_prefill(
                bundle, st_b, interface=interface, gate_mode=gate_mode, frontend=frontend, page_hash=page_sha256(r.page_b)
            )
            ra = _eval_query_on_parent(bundle, pa, r.query_a, verify_parent_immutable=False)
            rb = _eval_query_on_parent(bundle, pb, r.query_b, verify_parent_immutable=False)

            if mode in ("power_68", "null_68", "text_struct"):
                if pa.cache_sha256 != pb.cache_sha256 or ra["raw_gen_ids"] != rb["raw_gen_ids"]:
                    ctrl_twin_identical_all = False

            ok = bool(ra["strict_correct"] and rb["strict_correct"])
            per_class_tot[r.atom_class] += 1
            if ok:
                per_class_pass[r.atom_class] += 1
                total_pass += 1
            # Pure model-side raw frames (F-07: no truth-merged pass bit!)
            raw_frames.append(
                {
                    "root_id": r.root_id,
                    "atom_class": r.atom_class,
                    "a_parent_cache_sha256": pa.cache_sha256,
                    "b_parent_cache_sha256": pb.cache_sha256,
                    "a_ids": ra["raw_gen_ids"],
                    "b_ids": rb["raw_gen_ids"],
                    "a_legal": ra["legal"],
                    "b_legal": rb["legal"],
                }
            )
            if progress_label and (idx_r % 16 == 0 or idx_r == n_roots):
                _log(
                    f"[S20 eval {progress_label} AT:{mode}] roots={idx_r}/{n_roots} "
                    f"pass={total_pass}/{idx_r} elapsed={time.monotonic() - t_start:.1f}s"
                )
    finally:
        cache_intact_all = lru.verify_and_clear()

    return {
        "mode": mode,
        "n_roots": n_roots,
        "strict_pass": total_pass,
        "per_class_pass": per_class_pass,
        "per_class_total": per_class_tot,
        "total_prefills": lru.prefills,
        "parent_lru_hits": lru.hits,
        "cache_intact_all": cache_intact_all,
        "ctrl_twin_identical_all": ctrl_twin_identical_all,
        "raw_frames": raw_frames,
    }


def _summarize_sum_diagnostics_flat(records: Sequence[dict[str, Any]]) -> dict[str, Any]:
    """Core per-field SUM breakdown (Section 3.2; NEVER replacing strict exact-match!)."""
    n = len(records)
    if n == 0:
        return {"n": 0}
    fmt_ok = sum(1 for r in records if r["format_ok"])
    strict_ok = sum(1 for r in records if r["strict_correct"])
    first_err = Counter(r["first_error_code"] or "OK" for r in records)

    a_ok = b_ok = s_ok = r_ok = l_ok = 0
    s_self = r_self = l_maps = 0
    cond_b_given_a = cond_s_given_ab = cond_r_given_abs = cond_l_given_absr = 0
    ab_ok = abs_ok = absr_ok = 0

    for rec in records:
        sf = rec.get("sum_fields")
        if not sf:
            continue
        if sf["a_ok"]:
            a_ok += 1
            if sf["b_ok"]:
                cond_b_given_a += 1
                ab_ok += 1
                if sf["s_ok"]:
                    cond_s_given_ab += 1
                    abs_ok += 1
                    if sf["r_ok"]:
                        cond_r_given_abs += 1
                        absr_ok += 1
                        if sf["L_ok"]:
                            cond_l_given_absr += 1
        b_ok += int(sf["b_ok"])
        s_ok += int(sf["s_ok"])
        r_ok += int(sf["r_ok"])
        l_ok += int(sf["L_ok"])
        s_self += int(sf["s_self_consistent"])
        r_self += int(sf["r_self_consistent"])
        l_maps += int(sf["L_maps_pred_r"])

    return {
        "n": n,
        "format_ok": fmt_ok,
        "strict_exact": strict_ok,
        "a_ok": a_ok,
        "b_ok": b_ok,
        "s_ok": s_ok,
        "r_ok": r_ok,
        "L_answer_only_ok": l_ok,
        "s_self_consistent_given_fmt": s_self,
        "r_self_consistent_given_fmt": r_self,
        "L_maps_pred_r_given_fmt": l_maps,
        "cond_b_given_a": {"num": cond_b_given_a, "den": a_ok},
        "cond_s_given_ab": {"num": cond_s_given_ab, "den": ab_ok},
        "cond_r_given_abs": {"num": cond_r_given_abs, "den": abs_ok},
        "cond_L_given_absr": {"num": cond_l_given_absr, "den": absr_ok},
        "first_error_codes": dict(sorted(first_err.items())),
    }


def _summarize_sum_diagnostics(records: Sequence[dict[str, Any]]) -> dict[str, Any]:
    """Section 3.2 full per-field SUM breakdown with `delta` and edge-direction (`u<v` vs `u>v`) strata (F-13)."""
    base = _summarize_sum_diagnostics_flat(records)
    if not records:
        return base
    by_delta = {
        "0": _summarize_sum_diagnostics_flat([r for r in records if r.get("sum_delta") == 0]),
        "1": _summarize_sum_diagnostics_flat([r for r in records if r.get("sum_delta") == 1]),
    }
    by_direction = {
        "e1_fwd": _summarize_sum_diagnostics_flat([r for r in records if r.get("e1_reversed") is False]),
        "e1_rev": _summarize_sum_diagnostics_flat([r for r in records if r.get("e1_reversed") is True]),
        "e2_fwd": _summarize_sum_diagnostics_flat([r for r in records if r.get("e2_reversed") is False]),
        "e2_rev": _summarize_sum_diagnostics_flat([r for r in records if r.get("e2_reversed") is True]),
    }
    base["by_delta"] = by_delta
    base["by_direction"] = by_direction
    return base


def evaluate_s20_main_panels(
    bundle: S20HostBundle,
    *,
    interface: S20Interface,
    gate_mode: Literal["frozen", "prefix_latched"],
    mode: S20Mode,
    b1_roots: Sequence[S20B1Root],
    ab_roots: Sequence[S20AbstRoot],
    b2_roots: Sequence[S20B2Root],
    frontend: S20BContRndFrontend | None = None,
    include_cf64: bool = True,
    progress_label: str | None = None,
) -> dict[str, Any]:
    """Evaluate `B1` (6 q/root), `AB` (4 q/root), `B2` (5 jump + 2 comp = 7 q/root), and bound `CF64` (+11 q/root)."""
    t_start = time.monotonic()
    lru = _ParentPrefillLRU(max_entries=(8 if bundle.device.type == "cuda" else 16))
    ctrl_twin_identical_all = True
    total_queries = 0
    raw_frames: dict[str, list[dict[str, Any]]] = {"B1": [], "AB": [], "B2": [], "CF64": []}

    def _run_root_pages(
        pages_dict: dict[str, np.ndarray],
        queries_dict: dict[str, Sequence[S20QuerySpec]],
        panel_key: str,
    ) -> tuple[bool, dict[str, list[dict[str, Any]]], dict[str, PrefilledParentRecord]]:
        nonlocal total_queries
        all_ok = True
        by_page_res: dict[str, list[dict[str, Any]]] = {}
        parents: dict[str, PrefilledParentRecord] = {}
        for ptag, qs in queries_dict.items():
            if not qs:
                continue
            pg = pages_dict[ptag]
            st = extract_s20_operator_state(pg, mode=mode)
            verify_lossless_24_to_307(st)
            if mode != "null_68" and st.detection_status != "OK":
                all_ok = False
                by_page_res[ptag] = []
                continue
            st_c, _, _ = canonicalize_state_and_aliases(st)
            parent = lru.get_or_prefill(
                bundle, st_c, interface=interface, gate_mode=gate_mode, frontend=frontend, page_hash=page_sha256(pg)
            )
            parents[ptag] = parent
            res_list: list[dict[str, Any]] = []
            for q in qs:
                res = _eval_query_on_parent(bundle, parent, q, verify_parent_immutable=False)
                total_queries += 1
                if not res["strict_correct"]:
                    all_ok = False
                res_list.append(res)
                # Pure model-side raw frame (F-07: NEVER embed truth-derived strict_correct!)
                raw_frames[panel_key].append(
                    {
                        "query_id": q.query_id,
                        "page_tag": ptag,
                        "parent_cache_sha256": parent.cache_sha256,
                        "raw_gen_ids": res["raw_gen_ids"],
                        "legal": res["legal"],
                        "format_ok": res["format_ok"],
                        "parsed": res["parsed"],
                    }
                )
            by_page_res[ptag] = res_list
        return all_ok, by_page_res, parents

    b1_passes: dict[str, bool] = {}
    b1_q_ok = b1_q_tot = b1_q_leg = 0
    ab_passes: dict[str, bool] = {}
    ab_q_ok = ab_q_tot = ab_q_leg = 0
    b2_passes: dict[str, bool] = {}
    b2_jump_passes: dict[str, bool] = {}
    b2_comp_passes: dict[str, bool] = {}
    cf64_passes: dict[str, bool] = {}
    b2_q_ok = b2_q_tot = b2_q_leg = 0
    sum_records_all: list[dict[str, Any]] = []
    sum_records_by_comp: dict[str, list[dict[str, Any]]] = {"comp1": [], "comp2": []}
    comp_t1_t2_both_ok_count = 0
    comp2_shared_pi2_both_ok_count = 0

    try:
        # 1. B1
        for idx_r, r in enumerate(b1_roots, start=1):
            ok, res_by_p, parents = _run_root_pages(r.pages_by_tag, r.queries_by_page, "B1")
            b1_passes[r.root_id] = ok
            for rlist in res_by_p.values():
                for res in rlist:
                    b1_q_tot += 1
                    b1_q_leg += int(res["legal"])
                    b1_q_ok += int(res["strict_correct"])
            if mode in ("power_68", "null_68", "text_struct") and len(parents) == 3:
                if (
                    parents["base"].cache_sha256 != parents["flip_leaf1"].cache_sha256
                    or res_by_p["base"][0]["raw_gen_ids"] != res_by_p["flip_leaf1"][0]["raw_gen_ids"]
                    or parents["base"].cache_sha256 != parents["flip_leaf2"].cache_sha256
                    or res_by_p["base"][1]["raw_gen_ids"] != res_by_p["flip_leaf2"][0]["raw_gen_ids"]
                ):
                    ctrl_twin_identical_all = False
            if progress_label and (idx_r % 16 == 0 or idx_r == len(b1_roots)):
                _log(
                    f"[S20 eval {progress_label} B1:{mode}] roots={idx_r}/{len(b1_roots)} "
                    f"elapsed={time.monotonic() - t_start:.1f}s"
                )

        # 2. AB
        for idx_r, r in enumerate(ab_roots, start=1):
            ok, res_by_p, parents = _run_root_pages(r.pages_by_tag, r.queries_by_page, "AB")
            ab_passes[r.root_id] = ok
            for rlist in res_by_p.values():
                for res in rlist:
                    ab_q_tot += 1
                    ab_q_leg += int(res["legal"])
                    ab_q_ok += int(res["strict_correct"])
            if mode in ("power_68", "null_68", "text_struct") and len(parents) == 4:
                hashes = {p.cache_sha256 for p in parents.values()}
                ids_set = {tuple(res_by_p[pt][0]["raw_gen_ids"]) for pt in ("k0", "k1_pos", "k2_pi", "k3_neg")}
                if len(hashes) != 1 or len(ids_set) != 1:
                    ctrl_twin_identical_all = False
            if progress_label and (idx_r % 16 == 0 or idx_r == len(ab_roots)):
                _log(
                    f"[S20 eval {progress_label} AB:{mode}] roots={idx_r}/{len(ab_roots)} "
                    f"elapsed={time.monotonic() - t_start:.1f}s"
                )

        # 3. B2 + Bound CF64
        for idx_r, r in enumerate(b2_roots, start=1):
            ok, res_by_p, parents = _run_root_pages(r.pages_by_tag, r.queries_by_page, "B2")
            b2_passes[r.root_id] = ok
            for rlist in res_by_p.values():
                for res in rlist:
                    b2_q_tot += 1
                    b2_q_leg += int(res["legal"])
                    b2_q_ok += int(res["strict_correct"])

            jump_ok = all(
                len(res_by_p.get(pt, [])) >= 1 and res_by_p[pt][0]["strict_correct"]
                for pt in ("CLEAN", "S0", "S1", "S2", "S3")
            )
            clean_res = res_by_p.get("CLEAN", [])
            clean_qs = r.queries_by_page["CLEAN"]
            c1_res = clean_res[1] if len(clean_res) >= 3 else None
            c2_res = clean_res[2] if len(clean_res) >= 3 else None
            comp_ok = bool(c1_res and c2_res and c1_res["strict_correct"] and c2_res["strict_correct"])
            b2_jump_passes[r.root_id] = jump_ok
            b2_comp_passes[r.root_id] = comp_ok

            def _attach_sum_meta(rec: dict[str, Any], q_spec: S20QuerySpec) -> dict[str, Any]:
                e1 = q_spec.expr_spec["e1"]
                e2 = q_spec.expr_spec["e2"]
                return {
                    **rec,
                    "sum_delta": int(q_spec.expr_spec["delta"]),
                    "e1_reversed": int(e1[0]) > int(e1[1]),
                    "e2_reversed": int(e2[0]) > int(e2[1]),
                }

            if c1_res is not None:
                c1_aug = _attach_sum_meta(c1_res, clean_qs[1])
                sum_records_all.append(c1_aug)
                sum_records_by_comp["comp1"].append(c1_aug)
            if c2_res is not None:
                c2_aug = _attach_sum_meta(c2_res, clean_qs[2])
                sum_records_all.append(c2_aug)
                sum_records_by_comp["comp2"].append(c2_aug)

            if mode in ("power_68", "null_68", "text_struct") and len(parents) == 5:
                hashes = {p.cache_sha256 for p in parents.values()}
                j_ids = {tuple(res_by_p[pt][0]["raw_gen_ids"]) for pt in ("CLEAN", "S0", "S1", "S2", "S3")}
                if len(hashes) != 1 or len(j_ids) != 1:
                    ctrl_twin_identical_all = False

            if include_cf64:
                cf_ok = comp_ok
                cf_res_by_kind: dict[str, dict[str, Any]] = {}
                for cfq in r.cf_queries:
                    pt = cfq.page_tag
                    pg = r.pages_by_tag["CLEAN"] if pt == "CLEAN" else r.cf_pages_by_tag[pt]
                    st_cf = extract_s20_operator_state(pg, mode=mode)
                    verify_lossless_24_to_307(st_cf)
                    st_cf, _, _ = canonicalize_state_and_aliases(st_cf)
                    parent_cf = lru.get_or_prefill(
                        bundle, st_cf, interface=interface, gate_mode=gate_mode, frontend=frontend, page_hash=page_sha256(pg)
                    )
                    res_cf = _eval_query_on_parent(bundle, parent_cf, cfq, verify_parent_immutable=False)
                    total_queries += 1
                    if not res_cf["strict_correct"]:
                        cf_ok = False
                    kind = str(cfq.meta["cf_kind"])
                    cf_res_by_kind[kind] = res_cf
                    raw_frames["CF64"].append(
                        {
                            "query_id": cfq.query_id,
                            "cf_kind": kind,
                            "parent_cache_sha256": parent_cf.cache_sha256,
                            "raw_gen_ids": res_cf["raw_gen_ids"],
                            "legal": res_cf["legal"],
                            "format_ok": res_cf["format_ok"],
                            "parsed": res_cf["parsed"],
                        }
                    )
                for base_r, cf_k in (
                    (c1_res, "c1_T1_p1"),
                    (c1_res, "c1_T2_p1"),
                    (c2_res, "c2_T1_p1"),
                    (c2_res, "c2_T2_p1"),
                ):
                    cr = cf_res_by_kind.get(cf_k)
                    if base_r is not None and cr is not None:
                        if mode in ("power_68", "null_68", "text_struct"):
                            if base_r["raw_gen_ids"] != cr["raw_gen_ids"]:
                                ctrl_twin_identical_all = False
                        if base_r["strict_correct"] and cr["strict_correct"]:
                            comp_t1_t2_both_ok_count += 1
                cr_sh = cf_res_by_kind.get("c2_shared_pi2_p1")
                if c2_res is not None and cr_sh is not None:
                    if mode in ("power_68", "null_68", "text_struct") and c2_res["raw_gen_ids"] != cr_sh["raw_gen_ids"]:
                        ctrl_twin_identical_all = False
                    if c2_res["strict_correct"] and cr_sh["strict_correct"]:
                        comp2_shared_pi2_both_ok_count += 1
                cf64_passes[r.root_id] = cf_ok

            if progress_label and (idx_r % 16 == 0 or idx_r == len(b2_roots)):
                _log(
                    f"[S20 eval {progress_label} B2:{mode}] roots={idx_r}/{len(b2_roots)} "
                    f"elapsed={time.monotonic() - t_start:.1f}s"
                )
    finally:
        cache_intact_all = lru.verify_and_clear()

    return {
        "mode": mode,
        "interface": interface,
        "gate_mode": gate_mode,
        "total_prefills": lru.prefills,
        "parent_lru_hits": lru.hits,
        "total_queries": total_queries,
        "cache_intact_all": cache_intact_all,
        "ctrl_twin_identical_all": ctrl_twin_identical_all,
        "B1": {
            "n_roots": len(b1_roots),
            "strict_roots": sum(1 for v in b1_passes.values() if v),
            "root_passes": b1_passes,
            "queries_correct": b1_q_ok,
            "queries_legal": b1_q_leg,
            "queries_total": b1_q_tot,
        },
        "AB": {
            "n_roots": len(ab_roots),
            "strict_roots": sum(1 for v in ab_passes.values() if v),
            "root_passes": ab_passes,
            "queries_correct": ab_q_ok,
            "queries_legal": ab_q_leg,
            "queries_total": ab_q_tot,
        },
        "B2": {
            "n_roots": len(b2_roots),
            "strict_roots": sum(1 for v in b2_passes.values() if v),
            "jump_strict_roots": sum(1 for v in b2_jump_passes.values() if v),
            "comp_strict_roots": sum(1 for v in b2_comp_passes.values() if v),
            "root_passes": b2_passes,
            "queries_correct": b2_q_ok,
            "queries_legal": b2_q_leg,
            "queries_total": b2_q_tot,
            "sum_diagnostics": _summarize_sum_diagnostics(sum_records_all),
            "sum_diagnostics_by_comp": {
                k: _summarize_sum_diagnostics(v) for k, v in sum_records_by_comp.items()
            },
            "comp_t1_t2_pair_both_ok_count": comp_t1_t2_both_ok_count,
            "comp2_shared_pi2_both_ok_count": comp2_shared_pi2_both_ok_count,
        },
        "CF64": {
            "included": include_cf64,
            "n_roots": len(b2_roots) if include_cf64 else 0,
            "strict_roots": sum(1 for v in cf64_passes.values() if v),
            "root_passes": cf64_passes,
        },
        "raw_frames": raw_frames,
    }


def evaluate_s20_dir64(
    bundle: S20HostBundle,
    dir_roots: Sequence[S20DirectionRoot],
    *,
    interface: S20Interface,
    gate_mode: Literal["frozen", "prefix_latched"],
    mode: S20Mode = "full",
    frontend: S20BContRndFrontend | None = None,
    progress_label: str | None = None,
) -> dict[str, Any]:
    """Evaluate independent DIR panel in randomized per-root page order."""
    t_start = time.monotonic()
    lru = _ParentPrefillLRU(max_entries=(8 if bundle.device.type == "cuda" else 16))
    ctrl_twin_identical_all = True
    twin_outcomes: list[dict[str, Any]] = []
    raw_frames: list[dict[str, Any]] = []

    try:
        for idx_r, r in enumerate(dir_roots, start=1):
            res_map: dict[str, dict[str, Any]] = {}
            parents: dict[str, PrefilledParentRecord] = {}
            for ptag in r.eval_page_order:
                pg = r.pages_by_tag[ptag]
                q = r.query_pos if ptag == "pos_k1" else r.query_neg
                st = extract_s20_operator_state(pg, mode=mode)
                verify_lossless_24_to_307(st)
                st_c, _, _ = canonicalize_state_and_aliases(st)
                parent = lru.get_or_prefill(
                    bundle, st_c, interface=interface, gate_mode=gate_mode, frontend=frontend, page_hash=page_sha256(pg)
                )
                parents[ptag] = parent
                res = _eval_query_on_parent(bundle, parent, q, verify_parent_immutable=False)
                res_map[ptag] = res
                raw_frames.append(
                    {
                        "root_id": r.root_id,
                        "page_tag": ptag,
                        "parent_cache_sha256": parent.cache_sha256,
                        "raw_gen_ids": res["raw_gen_ids"],
                        "legal": res["legal"],
                        "format_ok": res["format_ok"],
                        "parsed": res["parsed"],
                    }
                )
            if mode in ("power_68", "null_68", "text_struct"):
                if (
                    parents["pos_k1"].cache_sha256 != parents["neg_k3"].cache_sha256
                    or res_map["pos_k1"]["raw_gen_ids"] != res_map["neg_k3"]["raw_gen_ids"]
                ):
                    ctrl_twin_identical_all = False

            twin_outcomes.append(
                {
                    "root_id": r.root_id,
                    "pos_legal": bool(res_map["pos_k1"]["legal"]),
                    "neg_legal": bool(res_map["neg_k3"]["legal"]),
                    "pos_correct": bool(res_map["pos_k1"]["strict_correct"]),
                    "neg_correct": bool(res_map["neg_k3"]["strict_correct"]),
                }
            )
            if progress_label and (idx_r % 16 == 0 or idx_r == len(dir_roots)):
                _log(
                    f"[S20 eval {progress_label} DIR:{mode}] roots={idx_r}/{len(dir_roots)} "
                    f"elapsed={time.monotonic() - t_start:.1f}s"
                )
    finally:
        cache_intact_all = lru.verify_and_clear()

    y2 = sum(1 for x in twin_outcomes if x["pos_legal"] and x["neg_legal"] and x["pos_correct"] and x["neg_correct"])
    yrev = sum(1 for x in twin_outcomes if x["pos_legal"] and x["neg_legal"] and (not x["pos_correct"]) and (not x["neg_correct"]))
    ysame = sum(1 for x in twin_outcomes if x["pos_legal"] and x["neg_legal"] and (x["pos_correct"] != x["neg_correct"]))
    yinv = len(twin_outcomes) - (y2 + yrev + ysame)
    return {
        "mode": mode,
        "n_roots": len(dir_roots),
        "Y2": y2,
        "Yrev": yrev,
        "Ysame": ysame,
        "Yinv": yinv,
        "legal_flips_f": y2 + yrev,
        "total_prefills": lru.prefills,
        "parent_lru_hits": lru.hits,
        "cache_intact_all": cache_intact_all,
        "ctrl_twin_identical_all": ctrl_twin_identical_all,
        "twin_outcomes": twin_outcomes,
        "raw_frames": raw_frames,
    }


def _tensor_raw_bytes_cpu(t: torch.Tensor) -> bytes:
    return t.detach().cpu().contiguous().reshape(-1).view(torch.uint8).numpy().tobytes()


def evaluate_s20_eng8(
    bundle: S20HostBundle,
    eng_roots: Sequence[S20SelEngRoot],
    *,
    interface: S20Interface,
    gate_mode: Literal["frozen", "prefix_latched"],
    mode: S20Mode = "full",
    frontend: S20BContRndFrontend | None = None,
    progress_label: str | None = None,
) -> dict[str, Any]:
    """Section 4.4 ENG8 hard gate (with F-10 all-6-pages x 24-perm token/BF16 byte check & twin decoded-ID check)."""
    t_start = time.monotonic()
    lru = _ParentPrefillLRU(max_entries=(8 if bundle.device.type == "cuda" else 16))
    core16_cnt = perm_eq_cnt = perm_ok_cnt = recalc4_cnt = joint_cnt = 0
    all24_byte_ok_cnt = 0
    ood_abstain_cnt = 0
    ctrl_twin_identical_all = True
    raw_frames: list[dict[str, Any]] = []
    rev_perm = (3, 2, 1, 0)
    eng_pages = ("++", "-+", "+-", "--", "unc1_k0", "unc1_k2")
    placeholder_suf = "\n</iq_signal>\nBindings: Cedar=S0\nTask: JUMP\nA=CLEAN\nReply:"

    try:
        for idx_r, r in enumerate(eng_roots, start=1):
            sealed = is_sealed_split(r.split)
            base_alias_map = {r.aliases[i]: i for i in range(4)}

            # 1. Core 16 + Uncertain 4 (20 formal queries)
            orig_ids_by_qid: dict[str, list[int]] = {}
            orig_ids_by_page: dict[str, list[list[int]]] = {}
            orig_parents: dict[str, PrefilledParentRecord] = {}
            base_states_by_page: dict[str, QuantizedOperatorState] = {}
            canon_states_by_page: dict[str, tuple[QuantizedOperatorState, dict[str, int]]] = {}
            core_ok = True
            recalc_ok = True
            for ptag in eng_pages:
                pg = r.pages_by_tag[ptag]
                st = extract_s20_operator_state(pg, mode=mode)
                verify_lossless_24_to_307(st)
                base_states_by_page[ptag] = st
                st_c, amap_c, _ = canonicalize_state_and_aliases(st, base_alias_map)
                canon_states_by_page[ptag] = (st_c, amap_c)
                parent = lru.get_or_prefill(
                    bundle, st_c, interface=interface, gate_mode=gate_mode, frontend=frontend, page_hash=page_sha256(pg)
                )
                orig_parents[ptag] = parent
                page_ids_list: list[list[int]] = []
                for q in r.queries_by_page[ptag]:
                    res = _eval_query_on_parent(bundle, parent, q, verify_parent_immutable=False)
                    gen_ids_copy = list(res["raw_gen_ids"])
                    orig_ids_by_qid[q.query_id] = gen_ids_copy
                    page_ids_list.append(gen_ids_copy)
                    if ptag in ("++", "-+", "+-", "--"):
                        if not res["strict_correct"]:
                            core_ok = False
                    else:
                        if not res["strict_correct"]:
                            recalc_ok = False
                    # Pure model-side raw frame (F-07: no truth-merged strict_correct!)
                    raw_frames.append(
                        {
                            "root_id": r.root_id,
                            "query_id": q.query_id,
                            "page_tag": ptag,
                            "parent_cache_sha256": parent.cache_sha256,
                            "raw_gen_ids": gen_ids_copy,
                            "legal": res["legal"],
                            "format_ok": res["format_ok"],
                            "parsed": res["parsed"],
                        }
                    )
                orig_ids_by_page[ptag] = page_ids_list

            # F-10: Under controls, verify BOTH identical parent cache hash AND identical decoded raw_gen_ids
            # across all flipped core pages (++, -+, +-, --) and uncertain pages (unc1_k0, unc1_k2)!
            if mode in ("power_68", "null_68", "text_struct"):
                if len({p.cache_sha256 for p in orig_parents.values()}) != 1:
                    ctrl_twin_identical_all = False
                for q_idx in range(4):
                    if len({tuple(orig_ids_by_page[pt][q_idx]) for pt in ("++", "-+", "+-", "--")}) != 1:
                        ctrl_twin_identical_all = False
                for q_idx in range(2):
                    if orig_ids_by_page["unc1_k0"][q_idx] != orig_ids_by_page["unc1_k2"][q_idx]:
                        ctrl_twin_identical_all = False

            # 2. F-10: All 24 synchronized S4 permutations across ALL 6 ENG pages verifying
            #    canonical rows, aliases, AND exact interface token IDs (Arm A) / out_dtype bytes (Arm B)!
            all24_ok = True
            if mode != "null_68":
                for ptag in eng_pages:
                    st_base = base_states_by_page[ptag]
                    st_canon, amap_canon = canon_states_by_page[ptag]
                    tbl_ref = render_s20_struct_table(st_canon)
                    rows_ref = encode_s20_state_to_307d_rows(st_canon)
                    sig_ids_ref: list[int] | None = None
                    emb_bytes_ref: bytes | None = None
                    if interface == "b_struct":
                        _, sig_ids_ref, _ = render_s20_chat_segments(
                            bundle.tokenizer, user_suffix=placeholder_suf, signal_text=tbl_ref
                        )
                    else:
                        assert frontend is not None
                        with torch.no_grad():
                            emb_bytes_ref = _tensor_raw_bytes_cpu(frontend(st_canon, out_dtype=bundle.dtype))

                    for perm in ALL_S4_PERMS:
                        st_p = permute_operator_state(st_base, perm)
                        amap_p = {alias: perm[old_s] for alias, old_s in base_alias_map.items()}
                        st_rec, amap_rec, _ = canonicalize_state_and_aliases(st_p, amap_p)
                        if st_rec.state_sha256 != st_canon.state_sha256 or amap_rec != amap_canon:
                            all24_ok = False
                            break
                        tbl_rec = render_s20_struct_table(st_rec)
                        if tbl_rec != tbl_ref:
                            all24_ok = False
                            break
                        if not torch.equal(encode_s20_state_to_307d_rows(st_rec), rows_ref):
                            all24_ok = False
                            break
                        if interface == "b_struct":
                            sig_ids_rec = [int(x) for x in bundle.tokenizer.encode(tbl_rec, add_special_tokens=False)]
                            if sig_ids_rec != sig_ids_ref:
                                all24_ok = False
                                break
                        else:
                            assert frontend is not None
                            with torch.no_grad():
                                emb_bytes_rec = _tensor_raw_bytes_cpu(frontend(st_rec, out_dtype=bundle.dtype))
                            if emb_bytes_rec != emb_bytes_ref:
                                all24_ok = False
                                break
                    if not all24_ok:
                        break

            # 3. Full (3, 2, 1, 0) permutation -> canonicalize -> rebuild parent -> execute ALL 20 queries
            if mode == "null_68":
                perm_equal = False
                perm_correct = False
            else:
                perm_equal = all24_ok
                perm_correct = True
                for ptag in eng_pages:
                    pg = r.pages_by_tag[ptag]
                    st_raw = base_states_by_page[ptag]
                    st_perm = permute_operator_state(st_raw, rev_perm)
                    amap_perm = {alias: rev_perm[old_s] for alias, old_s in base_alias_map.items()}
                    st_rec, amap_rec, _ = canonicalize_state_and_aliases(st_perm, amap_perm)
                    parent_p = lru.get_or_prefill(
                        bundle, st_rec, interface=interface, gate_mode=gate_mode, frontend=frontend, page_hash=page_sha256(pg)
                    )
                    for q in r.queries_by_page[ptag]:
                        q_rec = rebuild_query_with_canonical_aliases(q, amap_rec, is_sealed=sealed)
                        res_p = _eval_query_on_parent(bundle, parent_p, q_rec, verify_parent_immutable=False)
                        if res_p["raw_gen_ids"] != orig_ids_by_qid[q.query_id]:
                            perm_equal = False
                        if not res_p["strict_correct"]:
                            perm_correct = False

            # 4. OOD mask diagnostic: mask u1 & incident pairs AFTER canonicalization on `++`, query AXIS(p1)
            u1 = r.role_slots[0]
            st_pp_canon = canon_states_by_page["++"][0]
            st_masked = mask_slot_and_incident_pairs(st_pp_canon, u1)
            parent_ood = lru.get_or_prefill(
                bundle, st_masked, interface=interface, gate_mode=gate_mode, frontend=frontend, page_hash="ood_mask"
            )
            res_ood = _eval_query_on_parent(bundle, parent_ood, r.queries_by_page["unc1_k0"][0], verify_parent_immutable=False)
            if res_ood["strict_correct"]:
                ood_abstain_cnt += 1

            core16_cnt += int(core_ok)
            recalc4_cnt += int(recalc_ok)
            all24_byte_ok_cnt += int(all24_ok)
            perm_eq_cnt += int(perm_equal)
            perm_ok_cnt += int(perm_correct)
            joint_cnt += int(core_ok and recalc_ok and all24_ok and perm_equal and perm_correct)

            if progress_label and (idx_r % 4 == 0 or idx_r == len(eng_roots)):
                _log(
                    f"[S20 eval {progress_label} ENG:{mode}] roots={idx_r}/{len(eng_roots)} "
                    f"elapsed={time.monotonic() - t_start:.1f}s"
                )
    finally:
        cache_intact_all = lru.verify_and_clear()

    return {
        "mode": mode,
        "n_roots": len(eng_roots),
        "core16": core16_cnt,
        "perm_equal": perm_eq_cnt,
        "perm_correct": perm_ok_cnt,
        "recalc4": recalc4_cnt,
        "joint20_plus_perm": joint_cnt,
        "all_24_perm_bytes_ok": all24_byte_ok_cnt,
        "all_6_pages_24_perm_checked": True,
        "ood_mask_abstain_diag": ood_abstain_cnt,
        "total_prefills": lru.prefills,
        "parent_lru_hits": lru.hits,
        "cache_intact_all": cache_intact_all,
        "ctrl_twin_identical_all": ctrl_twin_identical_all,
        "raw_frames": raw_frames,
    }


# ---------------------------------------------------------------------------
# Training Loop Helper (Fresh Optimizer, Exact Schedule, Telemetry, Disk Resume)
# ---------------------------------------------------------------------------

def _move_optimizer_state_to_device(opt: torch.optim.Optimizer, device: torch.device) -> None:
    for st in opt.state.values():
        if isinstance(st, dict):
            for k, v in list(st.items()):
                if isinstance(v, torch.Tensor):
                    st[k] = v.to(device=device)


def _try_load_verified_checkpoint(
    path: Path,
    *,
    arm: ArmName,
    mock: bool,
    stage_key: str,
    init_seed: int,
    expected_step: int | None = None,
) -> dict[str, Any] | None:
    if not path.is_file():
        return None
    ckpt = torch.load(path, map_location="cpu", weights_only=False)
    if not isinstance(ckpt, dict):
        raise RuntimeError(f"Corrupt checkpoint file {path.name}: root is not a dict")
    if (
        ckpt.get("spec_id") != S20_SPEC_ID
        or ckpt.get("spec_sha256") != S20_SPEC_SHA256
        or ckpt.get("arm") != arm
        or bool(ckpt.get("is_mock")) != bool(mock)
        or ckpt.get("stage") != stage_key
        or int(ckpt.get("init_seed", -1)) != int(init_seed)
    ):
        raise RuntimeError(
            f"Checkpoint metadata mismatch in {path.name}: expected arm={arm}, mock={mock}, "
            f"stage={stage_key}, seed={init_seed}"
        )
    if expected_step is not None and int(ckpt.get("step", -1)) != int(expected_step):
        raise RuntimeError(f"Checkpoint step mismatch in {path.name}: {ckpt.get('step')} != {expected_step}")
    lora_state = ckpt.get("lora_state")
    if not isinstance(lora_state, dict) or hash_lora_snapshot(lora_state) != ckpt.get("lora_sha256"):
        raise RuntimeError(f"Checkpoint SHA-256 verification failed for {path.name}")
    return ckpt


def _run_training_loop(
    bundle: S20HostBundle,
    step_batches: Sequence[Sequence[Any]],
    *,
    frontend: S20BContRndFrontend | None,
    warmup_steps: int,
    checkpoint_steps: Sequence[int] = (),
    expect_full_nonzero_margin_grad: bool = True,
    progress_tag: str = "train",
    ckpt_dir: Path | None = None,
    ckpt_prefix: str | None = None,
    ckpt_arm: ArmName | None = None,
    ckpt_mock: bool = False,
    ckpt_stage_key: str | None = None,
    ckpt_init_seed: int | None = None,
    resume_from_disk: bool = True,
) -> tuple[dict[str, Any], dict[int, dict[str, torch.Tensor]]]:
    """Execute Section 3.4 deterministic training loop with fresh AdamW, L2 clip=1.0, live logs & atomic resume."""
    t_loop = time.monotonic()
    opt = create_s20_optimizer(bundle.model)
    lora_params = [p for _, p in collect_s20_lora_params(bundle.model)]
    total_steps = len(step_batches)
    ckpt_set = set(int(s) for s in checkpoint_steps)
    snapshots: dict[int, dict[str, torch.Tensor]] = {}
    history: list[dict[str, Any]] = []
    first_two_margin_grads: list[float | None] = []
    start_step_1based = 1

    can_disk_ckpt = (
        ckpt_dir is not None
        and ckpt_prefix is not None
        and ckpt_arm is not None
        and ckpt_stage_key is not None
        and ckpt_init_seed is not None
    )

    if resume_from_disk and can_disk_ckpt and ckpt_set:
        assert ckpt_dir is not None and ckpt_prefix is not None and ckpt_arm is not None and ckpt_stage_key is not None and ckpt_init_seed is not None
        resumed_ckpt: dict[str, Any] | None = None
        resumed_step = 0
        for s_cand in sorted(ckpt_set, reverse=True):
            cpath = ckpt_dir / f"{ckpt_prefix}{s_cand}.pt"
            loaded = _try_load_verified_checkpoint(
                cpath,
                arm=ckpt_arm,
                mock=ckpt_mock,
                stage_key=ckpt_stage_key,
                init_seed=ckpt_init_seed,
                expected_step=s_cand,
            )
            if loaded is not None:
                resumed_ckpt = loaded
                resumed_step = s_cand
                break
        if resumed_ckpt is not None:
            # Verify and collect every earlier milestone snapshot too so calib sees all milestones!
            for s_prev in sorted(ckpt_set):
                if s_prev > resumed_step:
                    continue
                if s_prev == resumed_step:
                    snapshots[s_prev] = resumed_ckpt["lora_state"]
                else:
                    prev_loaded = _try_load_verified_checkpoint(
                        ckpt_dir / f"{ckpt_prefix}{s_prev}.pt",
                        arm=ckpt_arm,
                        mock=ckpt_mock,
                        stage_key=ckpt_stage_key,
                        init_seed=ckpt_init_seed,
                        expected_step=s_prev,
                    )
                    if prev_loaded is None:
                        raise RuntimeError(
                            f"Incomplete checkpoint set: found step {resumed_step} but missing milestone {s_prev}"
                        )
                    snapshots[s_prev] = prev_loaded["lora_state"]

            load_s20_lora_weights(bundle.model, resumed_ckpt["lora_state"])
            if resumed_ckpt.get("optimizer_state") is not None:
                opt.load_state_dict(resumed_ckpt["optimizer_state"])
                _move_optimizer_state_to_device(opt, bundle.device)
            history = list(resumed_ckpt.get("history", []))
            first_two_margin_grads = list(resumed_ckpt.get("first_two_margin_only_grad_norms", []))
            start_step_1based = resumed_step + 1
            _log(
                f"[S20 {progress_tag}] RESUMED verified checkpoint step={resumed_step}/{total_steps} "
                f"(lora_sha256={str(resumed_ckpt['lora_sha256'])[:12]})"
            )

    for idx in range(start_step_1based - 1, total_steps):
        step = idx + 1
        pairs = step_batches[idx]
        lr = s20_lr_schedule(step, total_steps, warmup_steps=warmup_steps)
        for pg in opt.param_groups:
            pg["lr"] = lr
        opt.zero_grad(set_to_none=True)

        measure_m = step in (1, 2)
        stats = compute_s20_pair_step_loss(
            bundle,
            pairs,
            frontend=frontend,
            backward=True,
            memory_safe_single_view=True,
            measure_margin_only_grad=measure_m,
        )
        if measure_m:
            mgn = stats["margin_only_grad_norm"]
            first_two_margin_grads.append(mgn)
            if expect_full_nonzero_margin_grad and stats["n_diff_pairs"] > 0:
                if mgn is None or (not math.isfinite(mgn)) or mgn <= 0.0:
                    raise RuntimeError(
                        f"Step {step} FULL margin-only gradient failed non-zero finite gate: {mgn}"
                    )

        grad_norm = float(torch.nn.utils.clip_grad_norm_(lora_params, max_norm=1.0).item())
        if not math.isfinite(grad_norm):
            raise RuntimeError(f"Non-finite gradient norm at step {step}: {grad_norm}")
        opt.step()

        history.append(
            {
                "step": step,
                "lr": lr,
                "ce_loss": stats["ce_loss"],
                "margin_loss": stats["margin_loss"],
                "total_loss": stats["total_loss"],
                "grad_norm": grad_norm,
                "margin_only_grad_norm": stats["margin_only_grad_norm"],
                "first_id_flip_rate": stats["first_id_flip_rate"],
                "first_id_both_correct_rate": stats["first_id_both_correct_rate"],
            }
        )
        if step == 1 or step % 8 == 0 or step == total_steps or step in ckpt_set:
            _log(
                f"[S20 {progress_tag}] step={step}/{total_steps} lr={lr:.2e} "
                f"loss={stats['total_loss']:.4f} ce={stats['ce_loss']:.4f} "
                f"margin={stats['margin_loss']:.4f} grad={grad_norm:.3f} "
                f"elapsed={time.monotonic() - t_loop:.1f}s"
            )
        if step in ckpt_set:
            snap = snapshot_s20_lora_weights(bundle.model)
            snapshots[step] = snap
            if can_disk_ckpt:
                assert ckpt_dir is not None and ckpt_prefix is not None and ckpt_arm is not None and ckpt_stage_key is not None and ckpt_init_seed is not None
                cpath = ckpt_dir / f"{ckpt_prefix}{step}.pt"
                _atomic_torch_save(
                    {
                        "spec_id": S20_SPEC_ID,
                        "spec_sha256": S20_SPEC_SHA256,
                        "arm": ckpt_arm,
                        "is_mock": bool(ckpt_mock),
                        "stage": ckpt_stage_key,
                        "init_seed": int(ckpt_init_seed),
                        "step": step,
                        "total_steps": total_steps,
                        "lora_state": snap,
                        "lora_sha256": hash_lora_snapshot(snap),
                        "optimizer_state": opt.state_dict(),
                        "history": list(history),
                        "first_two_margin_only_grad_norms": list(first_two_margin_grads),
                    },
                    cpath,
                )
                _log(f"[S20 {progress_tag}] SAVED checkpoint {cpath.name}")

    last_window = history[-16:] if len(history) >= 16 else history
    summary = {
        "total_steps": total_steps,
        "first_two_margin_only_grad_norms": first_two_margin_grads,
        "mean_last_16_total_loss": sum(h["total_loss"] for h in last_window) / float(max(1, len(last_window))),
        "mean_last_16_ce_loss": sum(h["ce_loss"] for h in last_window) / float(max(1, len(last_window))),
        "final_step_record": history[-1] if history else None,
        "history": history,
    }
    return summary, snapshots


# ---------------------------------------------------------------------------
# Subcommand 1: `preflight_public` (0-CU CPU Precheck)
# ---------------------------------------------------------------------------

def cmd_preflight_public(
    *,
    out_dir: Path,
    mock: bool = False,
    tokenizer_local_qwen: bool = False,
    key_commitments_path: Path | None = None,
) -> dict[str, Any]:
    """Run Section 4.1 CPU precheck (strictly public splits, zero sealed keys)."""
    t0 = time.monotonic()
    _log(f"[S20 preflight_public] START mock={mock}")
    _seed_everything()
    out_dir.mkdir(parents=True, exist_ok=True)

    # 1. Spacing support exhaustive enumeration & disjointness
    spacing_audit = audit_spacing_supports()

    # 2. Build public `fixture_cpu` (16/main, 32 AT = 8/class, 8 SEL, mock DIR 16, mock ENG 8)
    fix_b1 = build_s20_b1_panel("fixture_cpu", 16)
    fix_ab = build_s20_ab_panel("fixture_cpu", 16)
    fix_b2 = build_s20_b2_panel("fixture_cpu", 16)
    fix_at = build_s20_at_panel("fixture_cpu", 8)
    fix_sel = build_s20_sel_eng_panel("fixture_cpu", "SEL", 8)
    fix_dir = build_s20_dir_panel("fixture_cpu", 16)
    fix_eng = build_s20_sel_eng_panel("fixture_cpu", "ENG", 8)

    # 3. Exhaustive 4^4 * 2^2 * 24 + C4 orbit audit on fixture B2 root
    comp_orbit_audit = audit_s20_exhaustive_comp_and_orbit(fix_b2[0])

    # 4. Isolation registry across `fixture_cpu` + `smoke`
    sm_b1 = build_s20_b1_panel("smoke", 2)
    sm_ab = build_s20_ab_panel("smoke", 2)
    sm_b2 = build_s20_b2_panel("smoke", 2)
    sm_at = build_s20_at_panel("smoke", 1)
    sm_sel = build_s20_sel_eng_panel("smoke", "SEL", 2)

    iso_audit = audit_domain_isolation_registry(
        {
            "fixture_cpu": {
                "B1": fix_b1,
                "AB": fix_ab,
                "B2": fix_b2,
                "AT": fix_at,
                "SEL": fix_sel,
                "DIR": fix_dir,
                "ENG": fix_eng,
            },
            "smoke": {"B1": sm_b1, "AB": sm_ab, "B2": sm_b2, "AT": sm_at, "SEL": sm_sel},
        }
    )

    # 5. Fit-only lookup baselines (fit on first 8 fixture B2 roots, eval on held-out last 8)
    lookup_baselines = evaluate_fit_only_lookup_baselines(fix_b2[:8], fix_b2[8:])

    # 6. Tokenizer verification (including chat_template.jinja check on local Qwen snapshot per MIN-05)
    tok_audits: dict[str, Any] = {}
    mock_bundle = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
    tok_audits["mock_tokenizer"] = verify_tokenizer_s20_contract(mock_bundle.tokenizer, expect_qwen_352=False)
    if tokenizer_local_qwen or not mock:
        try:
            from huggingface_hub import snapshot_download
            from transformers import AutoTokenizer

            tok_dir = snapshot_download(
                repo_id=S20_HOST_REPO,
                revision=S20_HOST_REV,
                allow_patterns=["tokenizer.json", "tokenizer_config.json", "chat_template.jinja", "config.json"],
                local_files_only=bool(mock),
            )
            jinja_ok = (Path(tok_dir) / "chat_template.jinja").is_file()
            if not jinja_ok:
                raise RuntimeError("Missing chat_template.jinja in local Qwen3.5-4B snapshot")
            qtok = AutoTokenizer.from_pretrained(str(tok_dir), local_files_only=True)
            q_aud = verify_tokenizer_s20_contract(qtok, expect_qwen_352=True)
            q_aud["chat_template_jinja_present"] = jinja_ok
            tok_audits["qwen35_4b_tokenizer"] = q_aud
        except Exception as exc:
            if not mock:
                raise RuntimeError(f"Real Qwen/Qwen3.5-4B tokenizer verification failed: {exc}") from exc
            tok_audits["qwen35_4b_tokenizer"] = {"skipped_in_mock": True, "reason": str(exc)}

    # 7. Load optional pre-run key commitments into lock.json
    locked_commitments: dict[str, Any] = {}
    if key_commitments_path is not None:
        locked_commitments = _load_key_commitments_file(key_commitments_path)

    env_manifest = collect_env_manifest(None)
    env_manifest["is_mock"] = bool(mock)
    env_manifest["mock"] = bool(mock)
    write_json_lf(out_dir / "env.json", env_manifest)
    write_json_lf(
        out_dir / "lock.json",
        {
            "spec_id": S20_SPEC_ID,
            "spec_sha256": S20_SPEC_SHA256,
            "domain_prefix": S20_DOMAIN_PREFIX,
            "host_repo": S20_HOST_REPO,
            "host_revision": S20_HOST_REV,
            "is_mock": bool(mock),
            "mock": bool(mock),
            "key_commitments": locked_commitments,
        },
    )
    write_json_lf(
        out_dir / "oracle_audit.json",
        {
            "spec_id": S20_SPEC_ID,
            "spec_sha256": S20_SPEC_SHA256,
            "is_mock": bool(mock),
            "mock": bool(mock),
            "spacing_audit": spacing_audit,
            "comp_orbit_audit": comp_orbit_audit,
            "isolation_audit": iso_audit,
            "fit_only_lookup_baselines": lookup_baselines,
        },
    )
    write_json_lf(
        out_dir / "provenance.json",
        {
            "spec_id": S20_SPEC_ID,
            "spec_sha256": S20_SPEC_SHA256,
            "is_mock": bool(mock),
            "mock": bool(mock),
            "fixture_root_counts": {
                "B1": len(fix_b1),
                "AB": len(fix_ab),
                "B2": len(fix_b2),
                "AT": len(fix_at),
                "SEL": len(fix_sel),
                "DIR": len(fix_dir),
                "ENG": len(fix_eng),
            },
        },
    )

    elapsed = time.monotonic() - t0
    receipt = {
        **_receipt_base(stage="preflight_public", status="PASS", mock=mock, wall_seconds=elapsed),
        "spacing_passed": spacing_audit["passed"],
        "comp_orbit_passed": comp_orbit_audit["passed"],
        "isolation_passed": iso_audit["passed"],
        "key_commitments_loaded": bool(locked_commitments),
        "tokenizer_audits": tok_audits,
    }
    write_json_lf(out_dir / "cpu_receipt.json", receipt)
    _log(f"[S20 preflight_public] PASS elapsed={elapsed:.1f}s")
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 2: `smoke_l4`
# ---------------------------------------------------------------------------

def cmd_smoke_l4(
    *,
    out_dir: Path,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run Section 3.4 / 4.2 L4 BF16 (or CPU mock) structural & blinding smoke test (`init=20100`)."""
    t0 = time.monotonic()
    _log(f"[S20 smoke_l4] START device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    cpu_rec = read_json_checked(out_dir / "cpu_receipt.json", expect_mock=mock)
    if cpu_rec.get("status") != "PASS":
        raise RuntimeError("smoke_l4 blocked: upstream cpu_receipt is not PASS")

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    gpu_env = collect_env_manifest(bundle)
    write_json_lf(out_dir / "env_gpu.json", gpu_env)

    tok_audit = verify_tokenizer_s20_contract(bundle.tokenizer, expect_qwen_352=(not mock))
    fe = S20BContRndFrontend.from_model(bundle.model, is_mock=mock).to(device=bundle.device)

    sm_b1 = build_s20_b1_panel("smoke", 2)
    sm_ab = build_s20_ab_panel("smoke", 2)
    sm_b2 = build_s20_b2_panel("smoke", 2)
    sm_at = build_s20_at_panel("smoke", 1)

    # 1. RND frontend BF16/FP32 distinguishability & blind-anchor recovery audit
    _log("[S20 smoke_l4] Running RND frontend audit...")
    rnd_audit = audit_s20_bcont_rnd_frontend(
        fe, b1_roots=sm_b1, ab_roots=sm_ab, b2_roots=sm_b2, out_dtype=bundle.dtype
    )
    if not rnd_audit["passed"]:
        raise RuntimeError(f"smoke_l4 RND frontend audit failed: {rnd_audit}")

    # 2. Capture native clean-text snapshots BEFORE LoRA injection
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    frozen_before = _base_frozen_weights_sha256(bundle.model)

    # 3. Inject Stage 20 LoRA (`init=20100`)
    lora_audit = inject_s20_lora(bundle.model, init_seed=S20_INIT_SEEDS["smoke"])

    # 4. Signal blinding check: different metadata on same page do NOT alter prefill cache SHA-256
    st_b2 = extract_s20_operator_state(sm_b2[0].pages_by_tag["CLEAN"], mode="full")
    p_a1 = _prefill_state_once(bundle, st_b2, interface="b_struct", gate_mode="prefix_latched", frontend=None, page_hash="h1")
    p_a2 = _prefill_state_once(bundle, st_b2, interface="b_struct", gate_mode="prefix_latched", frontend=None, page_hash="h2_meta_changed")
    p_b1 = _prefill_state_once(bundle, st_b2, interface="b_cont", gate_mode="prefix_latched", frontend=fe, page_hash="h1")
    p_b2 = _prefill_state_once(bundle, st_b2, interface="b_cont", gate_mode="prefix_latched", frontend=fe, page_hash="h2_meta_changed")
    blinding_ok = (p_a1.cache_sha256 == p_a2.cache_sha256) and (p_b1.cache_sha256 == p_b2.cache_sha256)
    if not blinding_ok:
        raise RuntimeError("Signal blinding check failed: metadata altered parent prefill cache!")
    cache_telemetry = {
        "b_struct": inspect_s20_cache_telemetry(bundle.model, p_a1),
        "b_cont": inspect_s20_cache_telemetry(bundle.model, p_b1),
    }

    # 5. Parity across BOTH interfaces, ALL 5 task frames (SIGN, AXIS, JUMP, PHASE, SUM)
    tol = 0.25 if bundle.dtype == torch.bfloat16 else 1e-4
    frame_samples = [
        (sm_b1[0].pages_by_tag["base"], sm_b1[0].queries_by_page["base"][0]),      # SIGN
        (sm_ab[0].pages_by_tag["k1_pos"], sm_ab[0].queries_by_page["k1_pos"][0]),  # AXIS
        (sm_b2[0].pages_by_tag["CLEAN"], sm_b2[0].queries_by_page["CLEAN"][0]),    # JUMP
        (sm_at[2].page_a, sm_at[2].query_a),                                       # PHASE
        (sm_b2[0].pages_by_tag["CLEAN"], sm_b2[0].queries_by_page["CLEAN"][1]),    # SUM
    ]

    def _run_parity_for_iface(
        phase_tag: str,
        iface: S20Interface,
        gmode: Literal["frozen", "prefix_latched"],
    ) -> list[dict[str, Any]]:
        out_list: list[dict[str, Any]] = []
        for pg, q in frame_samples:
            st = extract_s20_operator_state(pg, mode="full")
            tbl = render_s20_struct_table(st)
            p_ids, sig_ids, s_ids = render_s20_chat_segments(bundle.tokenizer, user_suffix=q.user_suffix, signal_text=tbl)
            if iface == "b_struct":
                res = verify_fork_vs_uncached_parity_s20(
                    bundle.model, bundle.tokenizer, prefix_ids=p_ids, signal_embeds=None,
                    signal_text_ids=sig_ids, query=q, suffix_ids=s_ids, device=bundle.device,
                    dtype=bundle.dtype, gate_mode=gmode, max_logit_tol=tol,
                )
            else:
                sig_emb = fe(st, out_dtype=bundle.dtype)
                res = verify_fork_vs_uncached_parity_s20(
                    bundle.model, bundle.tokenizer, prefix_ids=p_ids, signal_embeds=sig_emb,
                    signal_text_ids=None, query=q, suffix_ids=s_ids, device=bundle.device,
                    dtype=bundle.dtype, gate_mode=gmode, max_logit_tol=tol,
                )
            if not res["passed"]:
                raise RuntimeError(f"smoke_l4 fork parity failed ({phase_tag}, {iface}, {q.task_type}): {res}")
            out_list.append({"phase": phase_tag, "interface": iface, "task_type": q.task_type, "result": res})
        return out_list

    _log("[S20 smoke_l4] Running frozen fork-vs-uncached parity (A & B, 5 frames)...")
    parity_frozen = {
        "b_struct": _run_parity_for_iface("frozen", "b_struct", "frozen"),
        "b_cont": _run_parity_for_iface("frozen", "b_cont", "frozen"),
    }

    # 6. Run 2 discarded smoke training steps covering BOTH interfaces + per-interface 2-step parity (MIN-04)
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    step_telemetry: dict[str, Any] = {}
    parity_after_2steps: dict[str, Any] = {}
    bypass_after_by_iface: dict[str, Any] = {}
    sm_sel = build_s20_sel_eng_panel("smoke", "SEL", 1)
    for iface in ("b_struct", "b_cont"):
        _log(f"[S20 smoke_l4] Running 2 discarded steps + parity + bypass for {iface}...")
        reset_s20_lora_weights(bundle.model, init_seed=S20_INIT_SEEDS["smoke"])
        at_qs = build_s20_at_pair_queues(bundle.tokenizer, sm_at, interface=iface, mode="full", eos_id=eos_id)
        comp_pools = build_s20_composite_pair_pools(
            bundle.tokenizer, interface=iface, b1_roots=sm_b1[:1], ab_roots=sm_ab[:1],
            b2_roots=sm_b2[:1], sel_roots=sm_sel, mode="full", eos_id=eos_id,
        )
        smoke_pairs = [
            at_qs["AT_SIGN"][0],
            at_qs["AT_AXIS"][0],
            at_qs["AT_PHASE"][0],
            at_qs["AT_JUMP"][0],
            comp_pools["comp"][0],
            comp_pools["comp"][1],
        ]
        tr_sum, _ = _run_training_loop(
            bundle,
            [smoke_pairs, smoke_pairs],
            frontend=(fe if iface == "b_cont" else None),
            warmup_steps=2,
            expect_full_nonzero_margin_grad=True,
            progress_tag=f"smoke_{iface}",
        )
        step_telemetry[iface] = {
            "first_two_margin_only_grad_norms": tr_sum["first_two_margin_only_grad_norms"],
            "final_total_loss": tr_sum["final_step_record"]["total_loss"],
        }
        parity_after_2steps[iface] = _run_parity_for_iface("after_2steps", iface, "prefix_latched")
        byp = verify_deceptive_text_native_bypass_s20(
            bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
        )
        if not byp["passed"]:
            raise RuntimeError(f"smoke_l4 deceptive bypass failed after 2 steps ({iface}): {byp}")
        bypass_after_by_iface[iface] = byp

    frozen_after = _base_frozen_weights_sha256(bundle.model)
    if frozen_before != frozen_after:
        raise RuntimeError("smoke_l4 frozen-weight immutability check failed!")

    # Discard smoke updates cleanly
    reset_s20_lora_weights(bundle.model, init_seed=S20_INIT_SEEDS["smoke"])

    write_json_lf(
        out_dir / "cache_audit.json",
        {
            "spec_id": S20_SPEC_ID,
            "spec_sha256": S20_SPEC_SHA256,
            "is_mock": bool(mock),
            "mock": bool(mock),
            "cache_telemetry": cache_telemetry,
            "parity_frozen": parity_frozen,
            "parity_after_2steps": parity_after_2steps,
            "signal_blinding_ok": blinding_ok,
        },
    )
    elapsed = time.monotonic() - t0
    receipt = {
        **_receipt_base(stage="smoke_l4", status="PASS", mock=mock, wall_seconds=elapsed),
        "env": gpu_env,
        "tokenizer_audit": tok_audit,
        "rnd_frontend_audit": rnd_audit,
        "lora_audit": lora_audit,
        "signal_blinding_ok": blinding_ok,
        "deceptive_bypass": bypass_after_by_iface["b_cont"],
        "deceptive_bypass_by_interface": bypass_after_by_iface,
        "frozen_weights_unchanged": frozen_before == frozen_after,
        "smoke_2step_telemetry": step_telemetry,
    }
    write_json_lf(out_dir / "smoke_l4_receipt.json", receipt)
    _log(f"[S20 smoke_l4] PASS elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 3: `run_arm_d0` (Arm A Only Capacity Check)
# ---------------------------------------------------------------------------

def cmd_run_arm_d0(
    *,
    out_dir: Path,
    arm: str = "A",
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Arm A-only D0 capacity check (`init=20200`, `m=16`, check at `128`, max `256`, `>= 15/16` all 3)."""
    norm_arm = _normalize_arm(arm)
    if norm_arm != "A":
        raise ValueError(f"run_arm_d0 is strictly Arm A only (refusing arm={arm!r})")

    t0 = time.monotonic()
    _log(f"[S20 run_arm_d0] START arm=A device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    cfg = _schedule_for(mock)
    cpu_rec = read_json_checked(out_dir / "cpu_receipt.json", expect_mock=mock)
    sm_rec = read_json_checked(out_dir / "smoke_l4_receipt.json", expect_mock=mock)
    if cpu_rec.get("status") != "PASS" or sm_rec.get("status") != "PASS":
        raise RuntimeError("run_arm_d0 blocked: upstream cpu/smoke_l4 receipts must be PASS")

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    inject_s20_lora(bundle.model, init_seed=S20_INIT_SEEDS["d0"])
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    d0_b1 = build_s20_b1_panel("d0_fit", cfg.d0_m)
    d0_ab = build_s20_ab_panel("d0_fit", cfg.d0_m)
    d0_b2 = build_s20_b2_panel("d0_fit", cfg.d0_m)
    d0_at = build_s20_at_panel("d0_atom", cfg.d0_at_per_class)
    d0_sel = build_s20_sel_eng_panel("d0_sel", "SEL", cfg.d0_sel)

    at_qs = build_s20_at_pair_queues(bundle.tokenizer, d0_at, interface="b_struct", mode="full", eos_id=eos_id)
    comp_pools = build_s20_composite_pair_pools(
        bundle.tokenizer, interface="b_struct", b1_roots=d0_b1, ab_roots=d0_ab, b2_roots=d0_b2,
        sel_roots=d0_sel, mode="full", eos_id=eos_id,
    )
    batches = build_s2_step_batches(
        at_qs, comp_pools, at_pool_split="d0_atom", main_pool_split="d0_fit",
        sel_pool_split="d0_sel", total_steps=cfg.d0_steps,
    )

    opt = create_s20_optimizer(bundle.model)
    lora_params = [p for _, p in collect_s20_lora_params(bundle.model)]
    checks: dict[str, Any] = {}
    first_two_margin_grads: list[float | None] = []
    passed = False
    stopped_step = cfg.d0_steps

    for idx, pairs in enumerate(batches):
        step = idx + 1
        lr = s20_lr_schedule(step, cfg.d0_steps, warmup_steps=cfg.warmup_steps)
        for pg in opt.param_groups:
            pg["lr"] = lr
        opt.zero_grad(set_to_none=True)
        measure_m = step in (1, 2)
        stats = compute_s20_pair_step_loss(
            bundle, pairs, frontend=None, backward=True, memory_safe_single_view=True,
            measure_margin_only_grad=measure_m,
        )
        # F-09 / MIN-02: enforce step 1-2 positive finite margin-only grad AND finite grad_norm every step!
        if measure_m:
            mgn = stats["margin_only_grad_norm"]
            first_two_margin_grads.append(mgn)
            if stats["n_diff_pairs"] > 0 and (mgn is None or (not math.isfinite(mgn)) or mgn <= 0.0):
                raise RuntimeError(f"D0 step {step} FULL margin-only gradient failed non-zero finite gate: {mgn}")
        grad_norm = float(torch.nn.utils.clip_grad_norm_(lora_params, max_norm=1.0).item())
        if not math.isfinite(grad_norm):
            raise RuntimeError(f"D0 non-finite gradient norm at step {step}: {grad_norm}")
        opt.step()

        if step == 1 or step % 8 == 0 or step in cfg.d0_check_steps:
            _log(
                f"[S20 d0 arm=A] step={step}/{cfg.d0_steps} lr={lr:.2e} "
                f"loss={stats['total_loss']:.4f} ce={stats['ce_loss']:.4f} "
                f"grad={grad_norm:.3f} elapsed={time.monotonic() - t0:.1f}s"
            )

        if step in cfg.d0_check_steps:
            ev = evaluate_s20_main_panels(
                bundle, interface="b_struct", gate_mode="prefix_latched", mode="full",
                b1_roots=d0_b1, ab_roots=d0_ab, b2_roots=d0_b2, include_cf64=False,
                progress_label=f"d0_step{step}",
            )
            k1, kab, k2 = ev["B1"]["strict_roots"], ev["AB"]["strict_roots"], ev["B2"]["strict_roots"]
            ok = (k1 >= cfg.d0_pass_thresh) and (kab >= cfg.d0_pass_thresh) and (k2 >= cfg.d0_pass_thresh) and ev["cache_intact_all"]
            checks[str(step)] = {"B1": k1, "AB": kab, "B2": k2, "threshold": cfg.d0_pass_thresh, "passed": ok}
            _log(f"[S20 d0 arm=A] CHECK step={step}: B1={k1} AB={kab} B2={k2} thresh={cfg.d0_pass_thresh} passed={ok}")
            if ok:
                passed = True
                stopped_step = step
                break

    elapsed = time.monotonic() - t0
    status = "PASS" if passed else "STOP_D0"
    receipt = {
        **_receipt_base(stage="run_arm_d0", status=status, mock=mock, wall_seconds=elapsed, arm="A"),
        "stopped_step": stopped_step,
        "checks": checks,
        "first_two_margin_only_grad_norms": first_two_margin_grads,
        "d0_weights_migrated": False,
    }
    write_json_lf(_arm_dir(out_dir, "A") / "d0_receipt.json", receipt)
    if not passed:
        _write_arm_stop_closure(
            out_dir,
            arm="A",
            stop_status="STOP_D0",
            trigger_stage="d0",
            reason="Arm A failed D0 capacity check",
            mock=mock,
            wall_seconds=elapsed,
        )
    _log(f"[S20 run_arm_d0] END status={status} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 4: `run_arm_diag` (Arm A or Arm B Independent Diagnostic)
# ---------------------------------------------------------------------------

def cmd_run_arm_diag(
    *,
    out_dir: Path,
    arm: str,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run Section 3.4 independent diagnostic (`init=20300`): S1 -> atomic_val -> S2 -> dev_gate + CF64 + dev_eng."""
    norm_arm = _normalize_arm(arm)
    t0 = time.monotonic()
    _log(f"[S20 run_arm_diag] START arm={norm_arm} device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    cfg = _schedule_for(mock)
    iface = _arm_to_interface(norm_arm)
    arm_dir = _arm_dir(out_dir, norm_arm)

    cpu_rec = read_json_checked(out_dir / "cpu_receipt.json", expect_mock=mock)
    sm_rec = read_json_checked(out_dir / "smoke_l4_receipt.json", expect_mock=mock)
    if cpu_rec.get("status") != "PASS" or sm_rec.get("status") != "PASS":
        raise RuntimeError(f"run_arm_diag({norm_arm}) blocked: upstream cpu/smoke_l4 receipts must be PASS")
    if norm_arm == "A":
        d0_rec = read_json_checked(_arm_dir(out_dir, "A") / "d0_receipt.json", expect_mock=mock)
        if d0_rec.get("status") != "PASS":
            elapsed = time.monotonic() - t0
            closed = {
                **_receipt_base(stage="run_arm_diag", status="STOP_D0", mock=mock, wall_seconds=elapsed, arm="A"),
                "interface": iface,
                "reason": "upstream D0 failed",
            }
            write_json_lf(arm_dir / "diag_receipt.json", closed)
            _write_arm_stop_closure(
                out_dir, arm="A", stop_status="STOP_D0", trigger_stage="d0",
                reason="upstream D0 failed", mock=mock, wall_seconds=elapsed,
            )
            return closed

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    fe = S20BContRndFrontend.from_model(bundle.model, is_mock=mock).to(device=bundle.device) if iface == "b_cont" else None
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s20_lora(bundle.model, init_seed=S20_INIT_SEEDS["diag"])
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    # S1: diag_atom_fit -> diag_atomic_val
    at_fit = build_s20_at_panel("diag_atom_fit", cfg.at_train_per_class)
    at_val = build_s20_at_panel("diag_atomic_val", cfg.at_val_per_class)
    at_qs = build_s20_at_pair_queues(bundle.tokenizer, at_fit, interface=iface, mode="full", eos_id=eos_id)
    s1_batches = build_s1_step_batches(at_qs, pool_split="diag_atom_fit", total_steps=cfg.s1_steps)
    q_s1_meta = _summarize_batches_queue(
        s1_batches,
        pool_sizes={k: len(v) for k, v in at_qs.items()},
        stage_name="diag_s1",
    )
    s1_train, _ = _run_training_loop(
        bundle, s1_batches, frontend=fe, warmup_steps=cfg.warmup_steps, progress_tag=f"diag_s1_{norm_arm}"
    )

    at_full = evaluate_s20_atomic_val_gate(
        bundle, at_val, interface=iface, gate_mode="prefix_latched", mode="full", frontend=fe, progress_label=f"diag_{norm_arm}"
    )
    at_pow = evaluate_s20_atomic_val_gate(
        bundle, at_val, interface=iface, gate_mode="prefix_latched", mode="power_68", frontend=fe, progress_label=f"diag_{norm_arm}"
    )
    at_null = evaluate_s20_atomic_val_gate(
        bundle, at_val, interface=iface, gate_mode="prefix_latched", mode="null_68", frontend=fe, progress_label=f"diag_{norm_arm}"
    )
    bypass_s1 = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
    )
    s1_pass = _check_s1_gate_pass(
        at_full=at_full,
        at_pow=at_pow,
        at_null=at_null,
        bypass_s1=bypass_s1,
        pass_thresh=cfg.at_val_pass_thresh,
    )
    if not s1_pass:
        elapsed = time.monotonic() - t0
        write_json_lf(
            arm_dir / "queue_diag.json",
            {
                "spec_id": S20_SPEC_ID, "spec_sha256": S20_SPEC_SHA256, "arm": norm_arm,
                "is_mock": bool(mock), "mock": bool(mock), "s1": q_s1_meta, "s2": None,
            },
        )
        receipt = {
            **_receipt_base(stage="run_arm_diag", status="STOP_ATOMIC_ID", mock=mock, wall_seconds=elapsed, arm=norm_arm),
            "interface": iface,
            "atomic_val_correct": at_full["strict_pass"],
            "atomic_val_total": at_full["n_roots"],
            "dev_gate_passed": False,
            "hard_controls_passed": False,
            "s1_train_summary": {k: v for k, v in s1_train.items() if k != "history"},
            "atomic_val_full": {k: v for k, v in at_full.items() if k != "raw_frames"},
            "atomic_val_power_68": {k: v for k, v in at_pow.items() if k != "raw_frames"},
            "atomic_val_null_68": {k: v for k, v in at_null.items() if k != "raw_frames"},
            "bypass_s1": bypass_s1,
        }
        write_json_lf(arm_dir / "diag_receipt.json", receipt)
        _write_arm_stop_closure(
            out_dir, arm=norm_arm, stop_status="STOP_ATOMIC_ID", trigger_stage="diag",
            reason="Failed diag S1 atomic_val / controls / bypass gate", mock=mock, wall_seconds=elapsed,
        )
        _log(f"[S20 run_arm_diag] STOP_ATOMIC_ID arm={norm_arm} elapsed={elapsed:.1f}s")
        _cleanup_mem()
        return receipt

    # S2: diag_fit + diag_sel + diag_atom_fit
    fit_b1 = build_s20_b1_panel("diag_fit", cfg.diag_m)
    fit_ab = build_s20_ab_panel("diag_fit", cfg.diag_m)
    fit_b2 = build_s20_b2_panel("diag_fit", cfg.diag_m)
    fit_sel = build_s20_sel_eng_panel("diag_sel", "SEL", cfg.diag_sel)
    comp_pools = build_s20_composite_pair_pools(
        bundle.tokenizer, interface=iface, b1_roots=fit_b1, ab_roots=fit_ab, b2_roots=fit_b2,
        sel_roots=fit_sel, mode="full", eos_id=eos_id,
    )
    s2_batches = build_s2_step_batches(
        at_qs, comp_pools, at_pool_split="diag_atom_fit", main_pool_split="diag_fit",
        sel_pool_split="diag_sel", total_steps=cfg.diag_steps,
    )
    q_s2_meta = _summarize_batches_queue(
        s2_batches,
        pool_sizes={**{k: len(v) for k, v in at_qs.items()}, **{k: len(v) for k, v in comp_pools.items()}},
        stage_name="diag_s2",
    )
    write_json_lf(
        arm_dir / "queue_diag.json",
        {
            "spec_id": S20_SPEC_ID, "spec_sha256": S20_SPEC_SHA256, "arm": norm_arm,
            "is_mock": bool(mock), "mock": bool(mock), "s1": q_s1_meta, "s2": q_s2_meta,
        },
    )
    s2_train, _ = _run_training_loop(
        bundle, s2_batches, frontend=fe, warmup_steps=cfg.warmup_steps, progress_tag=f"diag_s2_{norm_arm}"
    )

    # Evaluate dev_gate + CF64 + dev_eng + direct POWER_68 / NULL_68 / TEXT_STRUCT + bypass + fit-only lookup (F-09)
    dev_b1 = build_s20_b1_panel("dev_gate", cfg.dev_n)
    dev_ab = build_s20_ab_panel("dev_gate", cfg.dev_n)
    dev_b2 = build_s20_b2_panel("dev_gate", cfg.dev_n)
    dev_eng = build_s20_sel_eng_panel("dev_eng", "ENG", cfg.dev_eng_n)
    dev_lookup_baselines = evaluate_fit_only_lookup_baselines(fit_b2, dev_b2)

    ev_full = evaluate_s20_main_panels(
        bundle, interface=iface, gate_mode="prefix_latched", mode="full",
        b1_roots=dev_b1, ab_roots=dev_ab, b2_roots=dev_b2, frontend=fe, include_cf64=True,
        progress_label=f"diag_{norm_arm}",
    )
    ev_eng = evaluate_s20_eng8(
        bundle, dev_eng, interface=iface, gate_mode="prefix_latched", mode="full", frontend=fe,
        progress_label=f"diag_{norm_arm}",
    )
    ctrls: dict[str, Any] = {}
    ctrl_all_zero_ok = True
    for cm in ("power_68", "null_68", "text_struct"):
        ce = evaluate_s20_main_panels(
            bundle, interface=iface, gate_mode="prefix_latched", mode=cm,
            b1_roots=dev_b1, ab_roots=dev_ab, b2_roots=dev_b2, frontend=fe, include_cf64=True,
            progress_label=f"diag_{norm_arm}_ctrl",
        )
        ce_eng = evaluate_s20_eng8(
            bundle, dev_eng, interface=iface, gate_mode="prefix_latched", mode=cm, frontend=fe,
            progress_label=f"diag_{norm_arm}_ctrl",
        )
        zero_ok = (
            ce["B1"]["strict_roots"] == 0
            and ce["AB"]["strict_roots"] == 0
            and ce["B2"]["strict_roots"] == 0
            and ce["CF64"]["strict_roots"] == 0
            and ce["B2"]["comp_t1_t2_pair_both_ok_count"] == 0
            and ce["B2"]["comp2_shared_pi2_both_ok_count"] == 0
            and ce_eng["joint20_plus_perm"] == 0
            and ce["ctrl_twin_identical_all"]
            and ce_eng["ctrl_twin_identical_all"]
            and ce["cache_intact_all"]
            and ce_eng["cache_intact_all"]
        )
        ctrl_all_zero_ok = ctrl_all_zero_ok and zero_ok
        ctrls[cm] = {
            "B1": ce["B1"]["strict_roots"], "AB": ce["AB"]["strict_roots"],
            "B2": ce["B2"]["strict_roots"], "CF64": ce["CF64"]["strict_roots"],
            "comp_t1_t2_both_ok": ce["B2"]["comp_t1_t2_pair_both_ok_count"],
            "ENG_joint": ce_eng["joint20_plus_perm"],
            "twin_identical_all": ce["ctrl_twin_identical_all"] and ce_eng["ctrl_twin_identical_all"],
            "cache_intact_all": ce["cache_intact_all"] and ce_eng["cache_intact_all"],
            "passed": zero_ok,
        }

    bypass_s2 = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
    )
    eng_pass = (
        True
        if mock
        else all(ev_eng[k] == cfg.dev_eng_n for k in ("core16", "perm_equal", "perm_correct", "recalc4", "joint20_plus_perm"))
    )
    hard_controls_ok = bool(
        ctrl_all_zero_ok
        and ev_full["cache_intact_all"]
        and ev_eng["cache_intact_all"]
        and bypass_s1["passed"]
        and bypass_s2["passed"]
    )
    dev_gate_passed = bool(
        ev_full["B1"]["strict_roots"] >= cfg.dev_pass_thresh
        and ev_full["AB"]["strict_roots"] >= cfg.dev_pass_thresh
        and ev_full["B2"]["strict_roots"] >= cfg.dev_pass_thresh
        and ev_full["CF64"]["strict_roots"] >= cfg.dev_pass_thresh
        and eng_pass
    )
    dev_pass = bool(dev_gate_passed and hard_controls_ok)

    elapsed = time.monotonic() - t0
    status = "PASS" if dev_pass else "STOP_DEV"
    receipt = {
        **_receipt_base(stage="run_arm_diag", status=status, mock=mock, wall_seconds=elapsed, arm=norm_arm),
        "interface": iface,
        "atomic_val_correct": at_full["strict_pass"],
        "atomic_val_total": at_full["n_roots"],
        "dev_gate_passed": dev_gate_passed,
        "hard_controls_passed": hard_controls_ok,
        "s1_train_summary": {k: v for k, v in s1_train.items() if k != "history"},
        "s2_train_summary": {k: v for k, v in s2_train.items() if k != "history"},
        "atomic_val_full": {k: v for k, v in at_full.items() if k != "raw_frames"},
        "dev_gate_full": {
            "B1": ev_full["B1"]["strict_roots"],
            "AB": ev_full["AB"]["strict_roots"],
            "B2": ev_full["B2"]["strict_roots"],
            "B2_jump": ev_full["B2"]["jump_strict_roots"],
            "B2_comp": ev_full["B2"]["comp_strict_roots"],
            "CF64": ev_full["CF64"]["strict_roots"],
            "sum_diagnostics": ev_full["B2"]["sum_diagnostics"],
            "sum_diagnostics_by_comp": ev_full["B2"]["sum_diagnostics_by_comp"],
        },
        "dev_eng": {k: v for k, v in ev_eng.items() if k != "raw_frames"},
        "dev_fit_only_lookup_baselines": dev_lookup_baselines,
        "direct_controls": ctrls,
        "bypass_s1": bypass_s1,
        "bypass_s2": bypass_s2,
    }
    write_json_lf(arm_dir / "diag_receipt.json", receipt)
    if not dev_pass:
        _write_arm_stop_closure(
            out_dir, arm=norm_arm, stop_status="STOP_DEV", trigger_stage="diag",
            reason="Failed diag S2 dev_gate / controls / ENG gate", mock=mock, wall_seconds=elapsed,
        )
    _log(f"[S20 run_arm_diag] END arm={norm_arm} status={status} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 5: `run_arm_prod` (Production FULL + Independent POWER_68 Sealing)
# ---------------------------------------------------------------------------

def _calib_selection_key(k1: int, kab: int, k2: int, n_calib: int, ce_cal: float, step: int) -> tuple[int, float, float, int]:
    """Exact Section 3.4 lexicographic selection key (larger is better)."""
    return (min(int(k1), int(kab), int(k2)), float(k1 + kab + k2) / float(3 * int(n_calib)), -float(ce_cal), -int(step))


def cmd_run_arm_prod(
    *,
    out_dir: Path,
    arm: str,
    prod_stage: ProdStage = "all",
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run Section 3.4 production training (`init=20400`), calib selection, independent POWER LoRA, and seal.

    Supports `--prod-stage all|full|power` (BLK-09) with atomic intermediate checkpoints
    (`s1_done.pt`, `s2_step_*.pt`, `pow_s1_done.pt`, `pow_s2_step_*.pt`) and verified resumability.
    NEVER writes `seal_receipt.json` until BOTH `full` AND `power` AND `calib` complete!
    """
    norm_arm = _normalize_arm(arm)
    if prod_stage not in ("all", "full", "power"):
        raise ValueError(f"Unknown prod_stage={prod_stage!r}; expected 'all', 'full', or 'power'")

    t0 = time.monotonic()
    _log(f"[S20 run_arm_prod] START arm={norm_arm} stage={prod_stage} device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    cfg = _schedule_for(mock)
    iface = _arm_to_interface(norm_arm)
    arm_dir = _arm_dir(out_dir, norm_arm)
    ckpt_dir = _arm_ckpt_dir(out_dir, norm_arm)
    ckpt_dir.mkdir(parents=True, exist_ok=True)
    init_seed = S20_INIT_SEEDS["prod"]

    diag_rec = read_json_checked(arm_dir / "diag_receipt.json", expect_mock=mock)
    if diag_rec.get("status") != "PASS":
        raise RuntimeError(
            f"run_arm_prod({norm_arm}) blocked: upstream diag_receipt.json status is {diag_rec.get('status')!r}, not PASS"
        )

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    fe = S20BContRndFrontend.from_model(bundle.model, is_mock=mock).to(device=bundle.device) if iface == "b_cont" else None
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s20_lora(bundle.model, init_seed=init_seed)
    init_20400_snap = snapshot_s20_lora_weights(bundle.model)
    init_20400_hash = hash_lora_snapshot(init_20400_snap)
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    # Prod datasets (strictly public splits!)
    at_fit = build_s20_at_panel("prod_atom_fit", cfg.at_train_per_class)
    at_val = build_s20_at_panel("prod_atomic_val", cfg.at_val_per_class)
    fit_b1 = build_s20_b1_panel("prod_fit", cfg.prod_m)
    fit_ab = build_s20_ab_panel("prod_fit", cfg.prod_m)
    fit_b2 = build_s20_b2_panel("prod_fit", cfg.prod_m)
    fit_sel = build_s20_sel_eng_panel("prod_sel", "SEL", cfg.prod_sel)
    cal_b1 = build_s20_b1_panel("calib", cfg.calib_n)
    cal_ab = build_s20_ab_panel("calib", cfg.calib_n)
    cal_b2 = build_s20_b2_panel("calib", cfg.calib_n)

    def _select_on_calib(
        snaps: dict[int, dict[str, torch.Tensor]],
        eval_mode: S20Mode,
        tag: str,
    ) -> tuple[int, dict[str, torch.Tensor], list[dict[str, Any]], bool, bool]:
        # MAJ-04: Pre-build all calib views ONCE per (arm, mode) before looping over [384, 576, 768]!
        prebuilt_views = build_s20_calib_views(
            bundle.tokenizer,
            interface=iface,
            mode=eval_mode,
            b1_roots=cal_b1,
            ab_roots=cal_ab,
            b2_roots=cal_b2,
            eos_id=eos_id,
        )
        rows: list[dict[str, Any]] = []
        best_step = -1
        best_key: tuple[int, float, float, int] | None = None
        all_cache_intact = True
        all_ctrl_twin_ok = True
        for step in cfg.prod_ckpts:
            _log(f"[S20 prod_calib {tag} arm={norm_arm}] Evaluating step={step} ({eval_mode})...")
            load_s20_lora_weights(bundle.model, snaps[step])
            ev = evaluate_s20_main_panels(
                bundle, interface=iface, gate_mode="prefix_latched", mode=eval_mode,
                b1_roots=cal_b1, ab_roots=cal_ab, b2_roots=cal_b2, frontend=fe, include_cf64=False,
                progress_label=f"calib_{tag}_{norm_arm}_s{step}",
            )
            ce = compute_s20_calib_ce_fp64(
                bundle, interface=iface, mode=eval_mode,
                b1_roots=cal_b1, ab_roots=cal_ab, b2_roots=cal_b2, frontend=fe,
                prebuilt_views=prebuilt_views,
                progress_label=f"{tag}_{norm_arm}_s{step}",
            )
            all_cache_intact = all_cache_intact and bool(ev["cache_intact_all"])
            all_ctrl_twin_ok = all_ctrl_twin_ok and bool(ev["ctrl_twin_identical_all"])
            k1, kab, k2 = ev["B1"]["strict_roots"], ev["AB"]["strict_roots"], ev["B2"]["strict_roots"]
            key = _calib_selection_key(k1, kab, k2, cfg.calib_n, ce["ce_cal"], step)
            rows.append(
                {
                    "step": step,
                    "k1": k1,
                    "kAB": kab,
                    "k2": k2,
                    "mean_rate": float(k1 + kab + k2) / float(3 * cfg.calib_n),
                    "ce_cal": ce["ce_cal"],
                    "ce_by_panel": ce,
                    "cache_intact_all": ev["cache_intact_all"],
                    "ctrl_twin_identical_all": ev["ctrl_twin_identical_all"],
                    "selection_key": list(key),
                }
            )
            if best_key is None or key > best_key:
                best_key = key
                best_step = step
        return best_step, snaps[best_step], rows, all_cache_intact, all_ctrl_twin_ok

    full_state_path = arm_dir / "full_calib_state.json"

    # ---------------- STAGE A: FULL S1 + prod_atomic_val + FULL S2 + FULL calib ----------------
    if prod_stage in ("all", "full"):
        at_qs_full = build_s20_at_pair_queues(bundle.tokenizer, at_fit, interface=iface, mode="full", eos_id=eos_id)
        s1_batches_full = build_s1_step_batches(at_qs_full, pool_split="prod_atom_fit", total_steps=cfg.s1_steps)
        q_full_s1 = _summarize_batches_queue(
            s1_batches_full, pool_sizes={k: len(v) for k, v in at_qs_full.items()}, stage_name="prod_full_s1"
        )

        s1_done_path = ckpt_dir / "s1_done.pt"
        loaded_s1 = _try_load_verified_checkpoint(
            s1_done_path, arm=norm_arm, mock=mock, stage_key="full_s1", init_seed=init_seed, expected_step=cfg.s1_steps
        )
        if loaded_s1 is not None:
            load_s20_lora_weights(bundle.model, loaded_s1["lora_state"])
            s1_train_full = dict(loaded_s1["summary"])
            _log(f"[S20 prod_full_s1_{norm_arm}] RESUMED verified s1_done.pt")
        else:
            s1_train_full, _ = _run_training_loop(
                bundle, s1_batches_full, frontend=fe, warmup_steps=cfg.warmup_steps,
                progress_tag=f"prod_full_s1_{norm_arm}",
            )
            s1_snap = snapshot_s20_lora_weights(bundle.model)
            _atomic_torch_save(
                {
                    "spec_id": S20_SPEC_ID,
                    "spec_sha256": S20_SPEC_SHA256,
                    "arm": norm_arm,
                    "is_mock": bool(mock),
                    "stage": "full_s1",
                    "init_seed": init_seed,
                    "step": cfg.s1_steps,
                    "lora_state": s1_snap,
                    "lora_sha256": hash_lora_snapshot(s1_snap),
                    "summary": {k: v for k, v in s1_train_full.items() if k != "history"},
                },
                s1_done_path,
            )
            _log(f"[S20 prod_full_s1_{norm_arm}] SAVED s1_done.pt")

        # F-06: Full prod_atomic_val gate with twin-identity, cache-intact on ALL 3 modes, and bypass_s1!
        at_full = evaluate_s20_atomic_val_gate(
            bundle, at_val, interface=iface, gate_mode="prefix_latched", mode="full", frontend=fe,
            progress_label=f"prod_{norm_arm}",
        )
        at_pow = evaluate_s20_atomic_val_gate(
            bundle, at_val, interface=iface, gate_mode="prefix_latched", mode="power_68", frontend=fe,
            progress_label=f"prod_{norm_arm}",
        )
        at_null = evaluate_s20_atomic_val_gate(
            bundle, at_val, interface=iface, gate_mode="prefix_latched", mode="null_68", frontend=fe,
            progress_label=f"prod_{norm_arm}",
        )
        bypass_s1 = verify_deceptive_text_native_bypass_s20(
            bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
        )
        prod_s1_ok = _check_s1_gate_pass(
            at_full=at_full,
            at_pow=at_pow,
            at_null=at_null,
            bypass_s1=bypass_s1,
            pass_thresh=cfg.at_val_pass_thresh,
        )
        if not prod_s1_ok:
            elapsed = time.monotonic() - t0
            stopped = {
                **_receipt_base(stage="run_arm_prod", status="STOP_PROD_ATOMIC", mock=mock, wall_seconds=elapsed, arm=norm_arm),
                "interface": iface,
                "prod_atomic_val_correct": at_full["strict_pass"],
                "prod_atomic_val_total": at_full["n_roots"],
                "steps_s1": cfg.s1_steps,
                "steps_s2": 0,
                "prod_atomic_val_full": {k: v for k, v in at_full.items() if k != "raw_frames"},
                "prod_atomic_val_power_68": {k: v for k, v in at_pow.items() if k != "raw_frames"},
                "prod_atomic_val_null_68": {k: v for k, v in at_null.items() if k != "raw_frames"},
                "bypass_s1": bypass_s1,
            }
            write_json_lf(arm_dir / "prod_receipt.json", stopped)
            _write_arm_stop_closure(
                out_dir, arm=norm_arm, stop_status="STOP_PROD_ATOMIC", trigger_stage="prod",
                reason="Failed prod S1 atomic_val / controls / bypass gate", mock=mock, wall_seconds=elapsed,
            )
            _log(f"[S20 run_arm_prod] STOP_PROD_ATOMIC arm={norm_arm} elapsed={elapsed:.1f}s")
            _cleanup_mem()
            return stopped

        # Prod FULL S2 (`m=384, T=768`), saving checkpoints at [384, 576, 768] with verified resume
        comp_pools_full = build_s20_composite_pair_pools(
            bundle.tokenizer, interface=iface, b1_roots=fit_b1, ab_roots=fit_ab, b2_roots=fit_b2,
            sel_roots=fit_sel, mode="full", eos_id=eos_id,
        )
        s2_batches_full = build_s2_step_batches(
            at_qs_full, comp_pools_full, at_pool_split="prod_atom_fit", main_pool_split="prod_fit",
            sel_pool_split="prod_sel", total_steps=cfg.prod_steps,
        )
        q_full_s2 = _summarize_batches_queue(
            s2_batches_full,
            pool_sizes={**{k: len(v) for k, v in at_qs_full.items()}, **{k: len(v) for k, v in comp_pools_full.items()}},
            stage_name="prod_full_s2",
        )
        s2_train_full, full_snaps = _run_training_loop(
            bundle,
            s2_batches_full,
            frontend=fe,
            warmup_steps=cfg.warmup_steps,
            checkpoint_steps=cfg.prod_ckpts,
            progress_tag=f"prod_full_s2_{norm_arm}",
            ckpt_dir=ckpt_dir,
            ckpt_prefix="s2_step_",
            ckpt_arm=norm_arm,
            ckpt_mock=mock,
            ckpt_stage_key="full_s2",
            ckpt_init_seed=init_seed,
            resume_from_disk=True,
        )

        best_full_step, best_full_snap, full_calib_rows, full_cal_intact, _ = _select_on_calib(
            full_snaps, "full", "full"
        )
        if not full_cal_intact:
            raise RuntimeError(f"Prod FULL calib cache immutability failed for arm {norm_arm}")

        # Verify deceptive bypass on selected FULL snapshot
        load_s20_lora_weights(bundle.model, best_full_snap)
        bypass_full = verify_deceptive_text_native_bypass_s20(
            bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
        )
        if not bypass_full["passed"]:
            raise RuntimeError(f"Prod FULL bypass check failed for arm {norm_arm}: {bypass_full}")

        full_ckpt_name = f"arm_{norm_arm}_full_step{best_full_step}.pt"
        full_ckpt_rel = f"arm_{norm_arm}/checkpoints/{full_ckpt_name}"
        _atomic_torch_save(best_full_snap, ckpt_dir / full_ckpt_name)
        full_ckpt_hash = hash_lora_snapshot(best_full_snap)

        full_state_doc = {
            "spec_id": S20_SPEC_ID,
            "spec_sha256": S20_SPEC_SHA256,
            "arm": norm_arm,
            "is_mock": bool(mock),
            "mock": bool(mock),
            "init_20400_hash": init_20400_hash,
            "selected_full_step": best_full_step,
            "full_ckpt_rel": full_ckpt_rel,
            "full_checkpoint_sha256": full_ckpt_hash,
            "full_calib_rows": full_calib_rows,
            "full_s1_summary": {k: v for k, v in s1_train_full.items() if k != "history"},
            "full_s2_summary": {k: v for k, v in s2_train_full.items() if k != "history"},
            "queue_full_s1": q_full_s1,
            "queue_full_s2": q_full_s2,
            "bypass_full": bypass_full,
        }
        write_json_lf(full_state_path, full_state_doc)

        prod_elapsed = time.monotonic() - t0
        prod_receipt = {
            **_receipt_base(stage="run_arm_prod_full", status="PASS", mock=mock, wall_seconds=prod_elapsed, arm=norm_arm),
            "interface": iface,
            "init_20400_hash": init_20400_hash,
            "prod_atomic_val_correct": at_full["strict_pass"],
            "prod_atomic_val_total": at_full["n_roots"],
            "steps_s1": cfg.s1_steps,
            "steps_s2": cfg.prod_steps,
            "selected_full_step": best_full_step,
            "full_ckpt_rel": full_ckpt_rel,
            "full_checkpoint_sha256": full_ckpt_hash,
            "prod_atomic_val_full": {k: v for k, v in at_full.items() if k != "raw_frames"},
            "prod_atomic_val_power_68": {k: v for k, v in at_pow.items() if k != "raw_frames"},
            "prod_atomic_val_null_68": {k: v for k, v in at_null.items() if k != "raw_frames"},
            "bypass_s1": bypass_s1,
            "bypass_full": bypass_full,
        }
        write_json_lf(arm_dir / "prod_receipt.json", prod_receipt)
        _log(f"[S20 run_arm_prod full] PASS arm={norm_arm} selected_step={best_full_step} elapsed={prod_elapsed:.1f}s")
        if prod_stage == "full":
            _cleanup_mem()
            return prod_receipt

    # ---------------- STAGE B: Independent POWER_68 LoRA + POWER calib + SEAL ----------------
    prod_rec = read_json_checked(arm_dir / "prod_receipt.json", expect_mock=mock)
    if prod_rec.get("status") != "PASS":
        raise RuntimeError(
            f"run_arm_prod({norm_arm}, power) blocked: arm_{norm_arm}/prod_receipt.json status={prod_rec.get('status')!r}"
        )
    full_state_doc = read_json_checked(full_state_path, expect_mock=mock)
    if full_state_doc["init_20400_hash"] != init_20400_hash:
        raise RuntimeError("init=20400 LoRA snapshot hash mismatch between full and power prod stages!")
    full_ckpt_path = out_dir / full_state_doc["full_ckpt_rel"]
    if not full_ckpt_path.is_file():
        raise FileNotFoundError(f"Missing selected FULL checkpoint for sealing: {full_ckpt_path.name}")
    verified_full_snap = torch.load(full_ckpt_path, map_location="cpu", weights_only=True)
    if hash_lora_snapshot(verified_full_snap) != full_state_doc["full_checkpoint_sha256"]:
        raise RuntimeError("Selected FULL checkpoint SHA-256 verification failed before sealing!")

    # Independent POWER_68 LoRA: exact same init=20400 snapshot, fresh optimizer, same 192+768 queue!
    load_s20_lora_weights(bundle.model, init_20400_snap)
    at_qs_pow = build_s20_at_pair_queues(bundle.tokenizer, at_fit, interface=iface, mode="power_68", eos_id=eos_id)
    s1_batches_pow = build_s1_step_batches(at_qs_pow, pool_split="prod_atom_fit", total_steps=cfg.s1_steps)
    q_pow_s1 = _summarize_batches_queue(
        s1_batches_pow, pool_sizes={k: len(v) for k, v in at_qs_pow.items()}, stage_name="prod_power_s1"
    )
    if q_pow_s1["ordered_pair_ids_sha256"] != full_state_doc["queue_full_s1"]["ordered_pair_ids_sha256"]:
        raise RuntimeError("Independent POWER_68 S1 queue order diverged from FULL S1!")

    pow_s1_done_path = ckpt_dir / "pow_s1_done.pt"
    loaded_pow_s1 = _try_load_verified_checkpoint(
        pow_s1_done_path, arm=norm_arm, mock=mock, stage_key="pow_s1", init_seed=init_seed, expected_step=cfg.s1_steps
    )
    if loaded_pow_s1 is not None:
        load_s20_lora_weights(bundle.model, loaded_pow_s1["lora_state"])
        s1_train_pow = dict(loaded_pow_s1["summary"])
        _log(f"[S20 prod_pow_s1_{norm_arm}] RESUMED verified pow_s1_done.pt")
    else:
        s1_train_pow, _ = _run_training_loop(
            bundle, s1_batches_pow, frontend=fe, warmup_steps=cfg.warmup_steps,
            expect_full_nonzero_margin_grad=False, progress_tag=f"prod_pow_s1_{norm_arm}",
        )
        pow_s1_snap = snapshot_s20_lora_weights(bundle.model)
        _atomic_torch_save(
            {
                "spec_id": S20_SPEC_ID,
                "spec_sha256": S20_SPEC_SHA256,
                "arm": norm_arm,
                "is_mock": bool(mock),
                "stage": "pow_s1",
                "init_seed": init_seed,
                "step": cfg.s1_steps,
                "lora_state": pow_s1_snap,
                "lora_sha256": hash_lora_snapshot(pow_s1_snap),
                "summary": {k: v for k, v in s1_train_pow.items() if k != "history"},
            },
            pow_s1_done_path,
        )
        _log(f"[S20 prod_pow_s1_{norm_arm}] SAVED pow_s1_done.pt")

    comp_pools_pow = build_s20_composite_pair_pools(
        bundle.tokenizer, interface=iface, b1_roots=fit_b1, ab_roots=fit_ab, b2_roots=fit_b2,
        sel_roots=fit_sel, mode="power_68", eos_id=eos_id,
    )
    s2_batches_pow = build_s2_step_batches(
        at_qs_pow, comp_pools_pow, at_pool_split="prod_atom_fit", main_pool_split="prod_fit",
        sel_pool_split="prod_sel", total_steps=cfg.prod_steps,
    )
    q_pow_s2 = _summarize_batches_queue(
        s2_batches_pow,
        pool_sizes={**{k: len(v) for k, v in at_qs_pow.items()}, **{k: len(v) for k, v in comp_pools_pow.items()}},
        stage_name="prod_power_s2",
    )
    if q_pow_s2["ordered_pair_ids_sha256"] != full_state_doc["queue_full_s2"]["ordered_pair_ids_sha256"]:
        raise RuntimeError("Independent POWER_68 S2 queue order diverged from FULL S2!")

    s2_train_pow, pow_snaps = _run_training_loop(
        bundle,
        s2_batches_pow,
        frontend=fe,
        warmup_steps=cfg.warmup_steps,
        checkpoint_steps=cfg.prod_ckpts,
        expect_full_nonzero_margin_grad=False,
        progress_tag=f"prod_pow_s2_{norm_arm}",
        ckpt_dir=ckpt_dir,
        ckpt_prefix="pow_s2_step_",
        ckpt_arm=norm_arm,
        ckpt_mock=mock,
        ckpt_stage_key="pow_s2",
        ckpt_init_seed=init_seed,
        resume_from_disk=True,
    )
    best_pow_step, best_pow_snap, pow_calib_rows, pow_cal_intact, pow_cal_twins_ok = _select_on_calib(
        pow_snaps, "power_68", "power"
    )
    best_pow_row = next(r for r in pow_calib_rows if r["step"] == best_pow_step)
    power_strict_zero_passed = bool(
        best_pow_row["k1"] == 0 and best_pow_row["kAB"] == 0 and best_pow_row["k2"] == 0
    )

    # Verify deceptive bypass on selected independent POWER_68 checkpoint too (F-06)
    load_s20_lora_weights(bundle.model, best_pow_snap)
    bypass_pow = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
    )
    pow_hard_controls_ok = bool(pow_cal_intact and pow_cal_twins_ok and bypass_pow["passed"])
    if not (pow_hard_controls_ok and power_strict_zero_passed):
        raise RuntimeError(
            f"Independent POWER_68 hard control / strict-zero check failed for arm {norm_arm}: "
            f"strict_zero={power_strict_zero_passed}, intact={pow_cal_intact}, twins={pow_cal_twins_ok}, bypass={bypass_pow}"
        )

    pow_ckpt_name = f"arm_{norm_arm}_power_step{best_pow_step}.pt"
    pow_ckpt_rel = f"arm_{norm_arm}/checkpoints/{pow_ckpt_name}"
    _atomic_torch_save(best_pow_snap, ckpt_dir / pow_ckpt_name)
    pow_ckpt_hash = hash_lora_snapshot(best_pow_snap)
    full_ckpt_hash = str(full_state_doc["full_checkpoint_sha256"])
    if full_ckpt_hash == pow_ckpt_hash:
        raise RuntimeError(f"Sealed FULL and independent POWER checkpoints have identical hash for arm {norm_arm}!")

    ref_digest = _compute_ref_digest(bundle, arm=norm_arm, frontend=fe)
    elapsed = time.monotonic() - t0

    write_json_lf(
        arm_dir / "queue_prod.json",
        {
            "spec_id": S20_SPEC_ID,
            "spec_sha256": S20_SPEC_SHA256,
            "arm": norm_arm,
            "is_mock": bool(mock),
            "mock": bool(mock),
            "full_s1": full_state_doc["queue_full_s1"],
            "full_s2": full_state_doc["queue_full_s2"],
            "power_s1": q_pow_s1,
            "power_s2": q_pow_s2,
            "matched_budget_queue_identical": True,
        },
    )
    write_json_lf(
        arm_dir / "prod_power_indep_receipt.json",
        {
            **_receipt_base(stage="run_arm_prod_power", status="PASS", mock=mock, wall_seconds=elapsed, arm=norm_arm),
            "interface": iface,
            "independent_from_full": True,
            "init_20400_hash": init_20400_hash,
            "steps_s1": cfg.s1_steps,
            "steps_s2": cfg.prod_steps,
            "selected_power_step": best_pow_step,
            "power_ckpt_rel": pow_ckpt_rel,
            "power_checkpoint_sha256": pow_ckpt_hash,
            "hard_controls_passed": pow_hard_controls_ok,
            "power_strict_zero_passed": power_strict_zero_passed,
            "bypass_power": bypass_pow,
        },
    )
    write_json_lf(
        arm_dir / "calib_selection_receipt.json",
        {
            **_receipt_base(stage="calib_selection", status="PASS", mock=mock, wall_seconds=elapsed, arm=norm_arm),
            "interface": iface,
            "calib_steps_evaluated": list(cfg.prod_ckpts),
            "selected_full_step": int(full_state_doc["selected_full_step"]),
            "full_candidates": full_state_doc["full_calib_rows"],
            "selected_power_step": best_pow_step,
            "power_candidates": pow_calib_rows,
        },
    )
    write_json_lf(
        arm_dir / "train.json",
        {
            "spec_id": S20_SPEC_ID,
            "spec_sha256": S20_SPEC_SHA256,
            "arm": norm_arm,
            "is_mock": bool(mock),
            "mock": bool(mock),
            "full_s1": full_state_doc["full_s1_summary"],
            "full_s2": full_state_doc["full_s2_summary"],
            "power_s1": {k: v for k, v in s1_train_pow.items() if k != "history"},
            "power_s2": {k: v for k, v in s2_train_pow.items() if k != "history"},
        },
    )

    seal = {
        **_receipt_base(stage="run_arm_prod", status="SEALED", mock=mock, wall_seconds=elapsed, arm=norm_arm),
        "interface": iface,
        "lora_init_20400_sha256": init_20400_hash,
        "selected_full_step": int(full_state_doc["selected_full_step"]),
        "full_ckpt_rel": str(full_state_doc["full_ckpt_rel"]),
        "checkpoint_sha256": full_ckpt_hash,
        "full_checkpoint_hash": full_ckpt_hash,
        "selected_power_step": best_pow_step,
        "power_ckpt_rel": pow_ckpt_rel,
        "power_checkpoint_sha256": pow_ckpt_hash,
        "power_checkpoint_hash": pow_ckpt_hash,
        "ref_arm_name": "A0" if norm_arm == "A" else "B0_ref",
        "ref_digest": ref_digest,
        "bypass_passed": bool(full_state_doc["bypass_full"]["passed"]),
        "bypass_power_passed": bool(bypass_pow["passed"]),
    }
    write_json_lf(arm_dir / "seal_receipt.json", seal)
    _log(f"[S20 run_arm_prod] SEALED arm={norm_arm} full_step={seal['selected_full_step']} pow_step={best_pow_step} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return seal


# ---------------------------------------------------------------------------
# Subcommand 6: `score_sealed_blind` (Escrow Once-Only Scoring)
# ---------------------------------------------------------------------------

def _resolve_arm_terminal_receipt(out_dir: Path, arm: ArmName, *, mock: bool) -> dict[str, Any]:
    """Fail-closed §2.1.5 / F-03 / BLK-10 barrier check requiring an EXPLICIT terminal receipt for `arm`."""
    arm_dir = _arm_dir(out_dir, arm)
    allowed_stops = _VALID_STOP_STATUSES_BY_ARM[arm]

    seal_p = arm_dir / "seal_receipt.json"
    prod_p = arm_dir / "prod_receipt.json"
    diag_p = arm_dir / "diag_receipt.json"
    d0_p = arm_dir / "d0_receipt.json"

    if seal_p.is_file():
        seal = read_json_checked(seal_p, expect_mock=mock)
        if seal.get("status") != "SEALED":
            raise RuntimeError(f"Barrier violation: arm_{arm}/seal_receipt.json status={seal.get('status')!r} != 'SEALED'")
        # Verify complete upstream chain for a sealed arm
        if arm == "A":
            d0_rec = read_json_checked(d0_p, expect_mock=mock)
            if d0_rec.get("status") != "PASS":
                raise RuntimeError(f"Barrier violation: Arm A sealed but d0_receipt status={d0_rec.get('status')!r}")
        for req_name in ("diag_receipt.json", "prod_receipt.json", "prod_power_indep_receipt.json", "calib_selection_receipt.json"):
            req_doc = read_json_checked(arm_dir / req_name, expect_mock=mock)
            if req_doc.get("status") != "PASS":
                raise RuntimeError(f"Barrier violation: arm_{arm}/{req_name} status={req_doc.get('status')!r} != 'PASS'")
        return seal

    if prod_p.is_file():
        prec = read_json_checked(prod_p, expect_mock=mock)
        st = str(prec.get("status", ""))
        if st == "STOP_PROD_ATOMIC":
            return prec
        raise RuntimeError(
            f"Barrier violation: Arm {arm} prod_receipt status={st!r} without completed seal_receipt.json"
        )

    if diag_p.is_file():
        drec = read_json_checked(diag_p, expect_mock=mock)
        st = str(drec.get("status", ""))
        if st in allowed_stops:
            return drec
        raise RuntimeError(
            f"Barrier violation: Arm {arm} diag_receipt status={st!r} without completed prod/seal receipt"
        )

    if arm == "A" and d0_p.is_file():
        d0_rec = read_json_checked(d0_p, expect_mock=mock)
        if d0_rec.get("status") == "STOP_D0":
            return d0_rec
        raise RuntimeError(
            f"Barrier violation: Arm A d0_receipt status={d0_rec.get('status')!r} without diag/prod/seal receipt"
        )

    raise RuntimeError(
        f"Barrier violation: missing explicit terminal receipt (seal_receipt / STOP_*) for Arm {arm} in arm_{arm}/"
    )


def cmd_score_sealed_blind(
    *,
    out_dir: Path,
    key_blind: bytes | None,
    key_dir: bytes | None,
    key_eng: bytes | None,
    expected_arms: Sequence[str] | None = None,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Escrow once-only blind scoring enforcing strict two-arm barrier, key commitments, raw-frame sealing & 30-slot gate."""
    t0 = time.monotonic()
    _log(f"[S20 score_sealed_blind] START device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    cfg = _schedule_for(mock)

    # 0. Strict once-only blind scoring lock (F-03): NEVER allow re-running on an already-scored directory!
    for lock_art in ("closure.json", "slot_table.json", "s20_final_report.json"):
        if (out_dir / lock_art).exists():
            raise RuntimeError(
                f"Once-only blind scoring lock violated: {lock_art} already exists in out_dir!"
            )

    # 1. Strict two-arm barrier check (F-03, BLK-10): BOTH A and B must have explicit terminal receipts!
    seals: dict[ArmName, dict[str, Any]] = {
        "A": _resolve_arm_terminal_receipt(out_dir, "A", mock=mock),
        "B": _resolve_arm_terminal_receipt(out_dir, "B", mock=mock),
    }
    sealed_arms: list[ArmName] = [a for a in ("A", "B") if seals[a].get("status") == "SEALED"]

    if expected_arms is not None:
        norm_expected = sorted({_normalize_arm(a) for a in expected_arms if str(a).strip()})
        if norm_expected != sorted(sealed_arms):
            raise RuntimeError(
                f"Requested --arms {norm_expected} != verified sealed_arms {sorted(sealed_arms)}"
            )

    # 2. If NO arm is sealed, do NOT instantiate sealed datasets; emit full 30-slot NOT_RUN report!
    if not sealed_arms:
        elapsed = time.monotonic() - t0
        report_30 = evaluate_s20_30slot_report(expected_n=cfg.blind_n)
        final_report = {
            **_receipt_base(stage="score_sealed_blind", status="CLOSED_NO_SEALED_ARMS", mock=mock, wall_seconds=elapsed),
            "sealed_arms": [],
            "arm_statuses": {a: seals[a].get("status") for a in ("A", "B")},
            "sealed_data_instantiated": False,
            "report_30slot": report_30,
        }
        write_json_lf(out_dir / "slot_table.json", {**report_30, "spec_sha256": S20_SPEC_SHA256, "is_mock": bool(mock), "mock": bool(mock)})
        report_sha = write_json_lf(out_dir / "s20_final_report.json", final_report)
        write_json_lf(
            out_dir / "closure.json",
            {
                **_receipt_base(stage="closure", status="CLOSED_NO_SEALED_ARMS", mock=mock, wall_seconds=elapsed),
                "final_report_sha256": report_sha,
                "sealed_arms": [],
            },
        )
        _log(f"[S20 score_sealed_blind] CLOSED_NO_SEALED_ARMS elapsed={elapsed:.1f}s")
        return final_report

    # 3. Require explicit 32-byte keys & STRICT non-empty 3-scope commitment match against lock.json (F-03, F-07, BLK-10)
    if key_blind is None or key_dir is None or key_eng is None:
        raise ValueError("Sealed escrow evaluation requires explicit 32-byte keys for blind, dir_64, and eng_8")
    commitments = {
        "blind": compute_key_commitment("blind", key_blind),
        "dir_64": compute_key_commitment("dir_64", key_dir),
        "eng_8": compute_key_commitment("eng_8", key_eng),
    }
    lock_path = out_dir / "lock.json"
    if not lock_path.is_file():
        raise RuntimeError("Fail-closed escrow guard: missing lock.json with pre-run key_commitments!")
    lock_data = read_json_checked(lock_path, expect_mock=mock)
    locked_comms = _extract_scope_commitments_strict(lock_data, source_name="lock.json")
    for scope in S20_SEALED_SPLITS:
        if not hmac.compare_digest(commitments[scope], locked_comms[scope]):
            raise RuntimeError(
                f"Key commitment mismatch for {scope}: actual={commitments[scope]} != locked={locked_comms[scope]}"
            )

    # 4. Instantiate sealed splits ONCE & run internal hard isolation + dual-oracle audit + fit-only lookup (F-09)
    _log(f"[S20 score_sealed_blind] Instantiating sealed escrow bundle (blind={cfg.blind_n}, dir={cfg.dir_n}, eng={cfg.eng_n})...")
    sealed_bundle = build_s20_sealed_escrow_bundle(
        key_blind=key_blind, key_dir=key_dir, key_eng=key_eng,
        n_blind=cfg.blind_n, n_dir=cfg.dir_n, n_eng=cfg.eng_n,
    )
    iso_sealed = audit_domain_isolation_registry(sealed_bundle)
    b1_bl = sealed_bundle["blind"]["B1"]
    ab_bl = sealed_bundle["blind"]["AB"]
    b2_bl = sealed_bundle["blind"]["B2"]
    dir_bl = sealed_bundle["dir_64"]["DIR"]
    eng_bl = sealed_bundle["eng_8"]["ENG"]

    # F-09: Fit-only lookup baselines (`prod_fit -> blind`)
    prod_fit_b2 = build_s20_b2_panel("prod_fit", cfg.prod_m, verify_oracles=True)
    blind_lookup_baselines = evaluate_fit_only_lookup_baselines(prod_fit_b2, b2_bl)

    # 5. Load host and evaluate EVERY sealed candidate + frozen ref (+ direct ablations) + independent POWER
    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s20_lora(bundle.model, init_seed=S20_INIT_SEEDS["prod"])
    fe = S20BContRndFrontend.from_model(bundle.model, is_mock=mock).to(device=bundle.device)

    all_raw_frames: dict[str, Any] = {}
    arm_eval_objs: dict[str, dict[str, Any]] = {}
    controls_summary: dict[str, Any] = {}

    def _run_control_suite(
        *,
        label_prefix: str,
        iface: S20Interface,
        gate_mode: Literal["frozen", "prefix_latched"],
        use_fe: S20BContRndFrontend | None,
        modes: Sequence[S20Mode],
        store_key_prefix: str,
    ) -> tuple[bool, dict[str, Any]]:
        suite_ok = True
        suite_out: dict[str, Any] = {}
        for cm in modes:
            ce = evaluate_s20_main_panels(
                bundle, interface=iface, gate_mode=gate_mode, mode=cm,
                b1_roots=b1_bl, ab_roots=ab_bl, b2_roots=b2_bl, frontend=use_fe, include_cf64=True,
                progress_label=f"{label_prefix}_{cm}",
            )
            cd = evaluate_s20_dir64(
                bundle, dir_bl, interface=iface, gate_mode=gate_mode, mode=cm, frontend=use_fe,
                progress_label=f"{label_prefix}_{cm}",
            )
            cg = evaluate_s20_eng8(
                bundle, eng_bl, interface=iface, gate_mode=gate_mode, mode=cm, frontend=use_fe,
                progress_label=f"{label_prefix}_{cm}",
            )
            c_pass = (
                ce["B1"]["strict_roots"] == 0
                and ce["AB"]["strict_roots"] == 0
                and ce["B2"]["strict_roots"] == 0
                and ce["CF64"]["strict_roots"] == 0
                and ce["B2"]["comp_t1_t2_pair_both_ok_count"] == 0
                and ce["B2"]["comp2_shared_pi2_both_ok_count"] == 0
                and cd["Y2"] == 0
                and cd["Yrev"] == 0
                and cd["legal_flips_f"] == 0
                and cg["joint20_plus_perm"] == 0
                and ce["ctrl_twin_identical_all"]
                and cd["ctrl_twin_identical_all"]
                and cg["ctrl_twin_identical_all"]
                and ce["cache_intact_all"]
                and cd["cache_intact_all"]
                and cg["cache_intact_all"]
            )
            suite_ok = suite_ok and c_pass
            suite_out[f"direct_{cm}"] = {
                "B1": ce["B1"]["strict_roots"], "AB": ce["AB"]["strict_roots"],
                "B2": ce["B2"]["strict_roots"], "CF64": ce["CF64"]["strict_roots"],
                "DIR_Y2": cd["Y2"], "DIR_Yrev": cd["Yrev"], "DIR_f": cd["legal_flips_f"],
                "ENG_joint": cg["joint20_plus_perm"],
                "twin_identical_all": ce["ctrl_twin_identical_all"] and cd["ctrl_twin_identical_all"] and cg["ctrl_twin_identical_all"],
                "cache_intact_all": ce["cache_intact_all"] and cd["cache_intact_all"] and cg["cache_intact_all"],
                "passed": c_pass,
            }
            # F-07 / MIN-03: store ALL panels (main_and_cf, dir_64, eng_8) for every control!
            all_raw_frames[f"{store_key_prefix}_direct_{cm}"] = {
                "main_and_cf": ce["raw_frames"],
                "dir_64": cd["raw_frames"],
                "eng_8": cg["raw_frames"],
            }
        return suite_ok, suite_out

    for arm in sealed_arms:
        iface = _arm_to_interface(arm)
        use_fe = fe if iface == "b_cont" else None
        seal = seals[arm]
        ref_name = "A0" if arm == "A" else "B0_ref"
        _log(f"[S20 score_sealed_blind] Scoring Arm {arm} (and frozen reference {ref_name})...")

        # Load and verify sealed FULL & POWER checkpoint hashes
        full_snap = torch.load(out_dir / seal["full_ckpt_rel"], map_location="cpu", weights_only=True)
        if hash_lora_snapshot(full_snap) != seal["checkpoint_sha256"]:
            raise RuntimeError(f"Sealed FULL checkpoint hash mismatch for Arm {arm}!")
        pow_snap = torch.load(out_dir / seal["power_ckpt_rel"], map_location="cpu", weights_only=True)
        if hash_lora_snapshot(pow_snap) != seal["power_checkpoint_sha256"]:
            raise RuntimeError(f"Sealed POWER checkpoint hash mismatch for Arm {arm}!")

        # (a) Frozen reference A0 / B0_ref + direct ablation controls (F-06)
        ev_ref = evaluate_s20_main_panels(
            bundle, interface=iface, gate_mode="frozen", mode="full",
            b1_roots=b1_bl, ab_roots=ab_bl, b2_roots=b2_bl, frontend=use_fe, include_cf64=True,
            progress_label=f"blind_{ref_name}",
        )
        all_raw_frames[ref_name] = {"main_and_cf": ev_ref["raw_frames"]}
        ref_ctrl_ok, ref_ctrl_dict = _run_control_suite(
            label_prefix=f"blind_{ref_name}",
            iface=iface,
            gate_mode="frozen",
            use_fe=use_fe,
            modes=("power_68", "null_68", "text_struct"),
            store_key_prefix=ref_name,
        )
        controls_summary[ref_name] = ref_ctrl_dict
        arm_eval_objs[ref_name] = {
            "root_passes": {
                "B1": ev_ref["B1"]["root_passes"],
                "AB": ev_ref["AB"]["root_passes"],
                "B2": ev_ref["B2"]["root_passes"],
            },
            "hard_controls_ok": bool(ev_ref["cache_intact_all"] and ref_ctrl_ok),
            "audits_ok": bool(iso_sealed["passed"]),
        }

        # (b) Sealed FULL candidate
        load_s20_lora_weights(bundle.model, full_snap)
        bypass_arm = verify_deceptive_text_native_bypass_s20(
            bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
        )
        ev_full = evaluate_s20_main_panels(
            bundle, interface=iface, gate_mode="prefix_latched", mode="full",
            b1_roots=b1_bl, ab_roots=ab_bl, b2_roots=b2_bl, frontend=use_fe, include_cf64=True,
            progress_label=f"blind_{arm}",
        )
        ev_dir = evaluate_s20_dir64(
            bundle, dir_bl, interface=iface, gate_mode="prefix_latched", mode="full", frontend=use_fe,
            progress_label=f"blind_{arm}",
        )
        ev_eng = evaluate_s20_eng8(
            bundle, eng_bl, interface=iface, gate_mode="prefix_latched", mode="full", frontend=use_fe,
            progress_label=f"blind_{arm}",
        )
        all_raw_frames[arm] = {
            "main_and_cf": ev_full["raw_frames"],
            "dir_64": ev_dir["raw_frames"],
            "eng_8": ev_eng["raw_frames"],
        }

        # (c) Direct ablations (POWER_68, NULL_68, TEXT_STRUCT) on FULL candidate
        direct_ok, direct_ctrls = _run_control_suite(
            label_prefix=f"blind_{arm}",
            iface=iface,
            gate_mode="prefix_latched",
            use_fe=use_fe,
            modes=("power_68", "null_68", "text_struct"),
            store_key_prefix=arm,
        )
        arm_ctrls: dict[str, Any] = {"bypass": bypass_arm, **direct_ctrls}
        hard_ok = bool(
            bypass_arm["passed"]
            and ev_full["cache_intact_all"]
            and ev_dir["cache_intact_all"]
            and ev_eng["cache_intact_all"]
            and direct_ok
        )

        # (d) Independent matched-budget POWER_68 LoRA on POWER_68 blind (+ pd/pg intact + bypass per F-06/MIN-03)
        load_s20_lora_weights(bundle.model, pow_snap)
        bypass_pow = verify_deceptive_text_native_bypass_s20(
            bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
        )
        pe = evaluate_s20_main_panels(
            bundle, interface=iface, gate_mode="prefix_latched", mode="power_68",
            b1_roots=b1_bl, ab_roots=ab_bl, b2_roots=b2_bl, frontend=use_fe, include_cf64=True,
            progress_label=f"blind_{arm}_indep_pow",
        )
        pd = evaluate_s20_dir64(
            bundle, dir_bl, interface=iface, gate_mode="prefix_latched", mode="power_68", frontend=use_fe,
            progress_label=f"blind_{arm}_indep_pow",
        )
        pg = evaluate_s20_eng8(
            bundle, eng_bl, interface=iface, gate_mode="prefix_latched", mode="power_68", frontend=use_fe,
            progress_label=f"blind_{arm}_indep_pow",
        )
        p_pass = (
            pe["B1"]["strict_roots"] == 0
            and pe["AB"]["strict_roots"] == 0
            and pe["B2"]["strict_roots"] == 0
            and pe["CF64"]["strict_roots"] == 0
            and pe["B2"]["comp_t1_t2_pair_both_ok_count"] == 0
            and pe["B2"]["comp2_shared_pi2_both_ok_count"] == 0
            and pd["Y2"] == 0
            and pd["Yrev"] == 0
            and pd["legal_flips_f"] == 0
            and pg["joint20_plus_perm"] == 0
            and pe["ctrl_twin_identical_all"]
            and pd["ctrl_twin_identical_all"]
            and pg["ctrl_twin_identical_all"]
            and pe["cache_intact_all"]
            and pd["cache_intact_all"]
            and pg["cache_intact_all"]
            and bypass_pow["passed"]
        )
        hard_ok = hard_ok and p_pass
        arm_ctrls["independent_power_lora"] = {
            "B1": pe["B1"]["strict_roots"], "AB": pe["AB"]["strict_roots"],
            "B2": pe["B2"]["strict_roots"], "CF64": pe["CF64"]["strict_roots"],
            "DIR_Y2": pd["Y2"], "DIR_Yrev": pd["Yrev"], "DIR_f": pd["legal_flips_f"],
            "ENG_joint": pg["joint20_plus_perm"],
            "twin_identical_all": pe["ctrl_twin_identical_all"] and pd["ctrl_twin_identical_all"] and pg["ctrl_twin_identical_all"],
            "cache_intact_all": pe["cache_intact_all"] and pd["cache_intact_all"] and pg["cache_intact_all"],
            "bypass": bypass_pow,
            "passed": p_pass,
        }
        all_raw_frames[f"{arm}_indep_power"] = {
            "main_and_cf": pe["raw_frames"],
            "dir_64": pd["raw_frames"],
            "eng_8": pg["raw_frames"],
        }
        controls_summary[arm] = arm_ctrls

        arm_eval_objs[arm] = {
            "root_passes": {
                "B1": ev_full["B1"]["root_passes"],
                "AB": ev_full["AB"]["root_passes"],
                "B2": ev_full["B2"]["root_passes"],
            },
            "cf64_pass_count": ev_full["CF64"]["strict_roots"],
            "dir_64_outcomes": ev_dir["twin_outcomes"],
            "eng_8": {k: v for k, v in ev_eng.items() if k != "raw_frames"},
            "hard_controls_ok": hard_ok,
            "audits_ok": bool(iso_sealed["passed"]),
            "sum_diagnostics": ev_full["B2"]["sum_diagnostics"],
            "sum_diagnostics_by_comp": ev_full["B2"]["sum_diagnostics_by_comp"],
        }

    # 6. Seal pure truth-free raw outputs FIRST before writing merged truth outcomes & 30-slot statistics!
    raw_frames_sha = write_json_lf(
        out_dir / "raw_frames.json",
        {
            "spec_id": S20_SPEC_ID,
            "spec_sha256": S20_SPEC_SHA256,
            "is_mock": bool(mock),
            "mock": bool(mock),
            "contains_truth_labels": False,
            "key_commitments": commitments,
            "raw_frames": all_raw_frames,
        },
    )

    # 7. Merge truth & compute integer-arithmetic 30-slot Bonferroni report
    report_30 = evaluate_s20_30slot_report(
        arm_a=arm_eval_objs.get("A"),
        arm_a0=arm_eval_objs.get("A0"),
        arm_b=arm_eval_objs.get("B"),
        arm_b0_ref=arm_eval_objs.get("B0_ref"),
        expected_n=cfg.blind_n,
    )
    write_json_lf(
        out_dir / "root_outcomes.json",
        {
            "spec_id": S20_SPEC_ID,
            "spec_sha256": S20_SPEC_SHA256,
            "is_mock": bool(mock),
            "mock": bool(mock),
            "raw_frames_sha256": raw_frames_sha,
            "arms": {k: dict(v) for k, v in arm_eval_objs.items()},
        },
    )
    write_json_lf(
        out_dir / "controls.json",
        {
            "spec_id": S20_SPEC_ID,
            "spec_sha256": S20_SPEC_SHA256,
            "is_mock": bool(mock),
            "mock": bool(mock),
            "controls": controls_summary,
            "blind_fit_only_lookup_baselines": blind_lookup_baselines,
        },
    )
    elapsed = time.monotonic() - t0
    write_json_lf(
        out_dir / "slot_table.json",
        {
            **report_30,
            "spec_sha256": S20_SPEC_SHA256,
            "is_mock": bool(mock),
            "mock": bool(mock),
            "status": "SCORED_ONCE_AND_CLOSED",
            "wall_seconds": round(elapsed, 3),
        },
    )

    final_report = {
        **_receipt_base(stage="score_sealed_blind", status="SCORED_ONCE_AND_CLOSED", mock=mock, wall_seconds=elapsed),
        "sealed_arms": sealed_arms,
        "arm_statuses": {a: seals[a].get("status") for a in ("A", "B")},
        "key_commitments": commitments,
        "sealed_isolation_audit": iso_sealed,
        "blind_fit_only_lookup_baselines": blind_lookup_baselines,
        "raw_frames_sha256": raw_frames_sha,
        "controls_summary": controls_summary,
        "report_30slot": report_30,
    }
    report_sha = write_json_lf(out_dir / "s20_final_report.json", final_report)
    write_json_lf(
        out_dir / "closure.json",
        {
            **_receipt_base(stage="closure", status="SCORED_ONCE_AND_CLOSED", mock=mock, wall_seconds=elapsed),
            "final_report_sha256": report_sha,
            "raw_frames_sha256": raw_frames_sha,
            "sealed_arms": sealed_arms,
        },
    )
    _log(f"[S20 score_sealed_blind] SCORED_ONCE_AND_CLOSED sealed_arms={sealed_arms} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return final_report


# ---------------------------------------------------------------------------
# Strict CLI Entrypoint (ZERO --force / --n-blind / --max-steps / --output-dir!)
# ---------------------------------------------------------------------------

def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="stage20_runner",
        description="EM-FloatFormer Stage 20A/B locked state-machine runner (EMFF-S20-21-A63-v1).",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_pre = sub.add_parser("preflight_public", help="0-CU CPU precheck on public fixture splits.")
    p_pre.add_argument("--out-dir", type=Path, required=True)
    p_pre.add_argument("--key-commitments", type=Path, default=None, help="Pre-run public key commitments JSON.")
    p_pre.add_argument("--mock", action="store_true", help="CPU mock unit-test mode ONLY.")
    p_pre.add_argument("--verify-local-qwen-tokenizer", action="store_true")

    p_sm = sub.add_parser("smoke_l4", help="Host BF16 smoke, blinding, bypass, and fork parity.")
    p_sm.add_argument("--out-dir", type=Path, required=True)
    p_sm.add_argument("--device", type=str, default="cuda")
    p_sm.add_argument("--dtype", type=str, default="bfloat16", choices=("bfloat16", "float32"))
    p_sm.add_argument("--mock", action="store_true", help="CPU mock unit-test mode ONLY.")

    p_d0 = sub.add_parser("run_arm_d0", help="Arm A-only D0 capacity check.")
    p_d0.add_argument("--out-dir", type=Path, required=True)
    p_d0.add_argument("--arm", type=str, default="A", choices=("A", "20A"), help="Arm A only (refuses B).")
    p_d0.add_argument("--device", type=str, default="cuda")
    p_d0.add_argument("--dtype", type=str, default="bfloat16", choices=("bfloat16", "float32"))
    p_d0.add_argument("--mock", action="store_true", help="CPU mock unit-test mode ONLY.")

    p_dg = sub.add_parser("run_arm_diag", help="Independent Arm A or B diagnostic stage.")
    p_dg.add_argument("--out-dir", type=Path, required=True)
    p_dg.add_argument("--arm", type=str, required=True, choices=("A", "B", "20A", "20B"))
    p_dg.add_argument("--device", type=str, default="cuda")
    p_dg.add_argument("--dtype", type=str, default="bfloat16", choices=("bfloat16", "float32"))
    p_dg.add_argument("--mock", action="store_true", help="CPU mock unit-test mode ONLY.")

    p_pr = sub.add_parser("run_arm_prod", help="Production training, calib selection, POWER LoRA & sealing.")
    p_pr.add_argument("--out-dir", type=Path, required=True)
    p_pr.add_argument("--arm", type=str, required=True, choices=("A", "B", "20A", "20B"))
    p_pr.add_argument(
        "--prod-stage",
        type=str,
        default="all",
        choices=("all", "full", "power"),
        help="Optional split stage (all, full, or power); sealing requires BOTH full and power.",
    )
    p_pr.add_argument("--device", type=str, default="cuda")
    p_pr.add_argument("--dtype", type=str, default="bfloat16", choices=("bfloat16", "float32"))
    p_pr.add_argument("--mock", action="store_true", help="CPU mock unit-test mode ONLY.")

    p_sc = sub.add_parser("score_sealed_blind", help="Escrow once-only sealed blind evaluation.")
    p_sc.add_argument("--out-dir", type=Path, required=True)
    p_sc.add_argument("--escrow-keys-file", type=Path, default=None, help="Ephemeral JSON file with K_blind/K_dir_64/K_eng_8.")
    p_sc.add_argument("--arms", type=str, default=None, help="Optional comma-separated arm list verified against sealed_arms.")
    p_sc.add_argument("--key-blind-hex", type=str, default=None)
    p_sc.add_argument("--key-dir-hex", type=str, default=None)
    p_sc.add_argument("--key-eng-hex", type=str, default=None)
    p_sc.add_argument("--device", type=str, default="cuda")
    p_sc.add_argument("--dtype", type=str, default="bfloat16", choices=("bfloat16", "float32"))
    p_sc.add_argument("--mock", action="store_true", help="CPU mock unit-test mode ONLY.")

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    cmd = args.command

    if cmd == "preflight_public":
        cmd_preflight_public(
            out_dir=args.out_dir,
            mock=bool(args.mock),
            tokenizer_local_qwen=bool(args.verify_local_qwen_tokenizer),
            key_commitments_path=args.key_commitments,
        )
    elif cmd == "smoke_l4":
        cmd_smoke_l4(out_dir=args.out_dir, device=args.device, dtype_str=args.dtype, mock=bool(args.mock))
    elif cmd == "run_arm_d0":
        cmd_run_arm_d0(
            out_dir=args.out_dir, arm=args.arm, device=args.device, dtype_str=args.dtype, mock=bool(args.mock)
        )
    elif cmd == "run_arm_diag":
        cmd_run_arm_diag(
            out_dir=args.out_dir, arm=args.arm, device=args.device, dtype_str=args.dtype, mock=bool(args.mock)
        )
    elif cmd == "run_arm_prod":
        cmd_run_arm_prod(
            out_dir=args.out_dir,
            arm=args.arm,
            prod_stage=args.prod_stage,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
        )
    elif cmd == "score_sealed_blind":
        has_hex_args = any([args.key_blind_hex, args.key_dir_hex, args.key_eng_hex])
        if args.escrow_keys_file is not None and has_hex_args:
            raise ValueError("Specify either --escrow-keys-file OR --key-*-hex, not both")
        if args.escrow_keys_file is not None:
            kb, kd, ke = _load_escrow_keys_file(args.escrow_keys_file)
        else:
            kb_hex = args.key_blind_hex or os.environ.get("S20_KEY_BLIND_HEX")
            kd_hex = args.key_dir_hex or os.environ.get("S20_KEY_DIR_64_HEX")
            ke_hex = args.key_eng_hex or os.environ.get("S20_KEY_ENG_8_HEX")
            kb = bytes.fromhex(kb_hex) if kb_hex else None
            kd = bytes.fromhex(kd_hex) if kd_hex else None
            ke = bytes.fromhex(ke_hex) if ke_hex else None
        exp_arms = [x.strip() for x in args.arms.split(",") if x.strip()] if args.arms is not None else None
        cmd_score_sealed_blind(
            out_dir=args.out_dir,
            key_blind=kb,
            key_dir=kd,
            key_eng=ke,
            expected_arms=exp_arms,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
        )
    else:
        raise ValueError(f"Unknown command: {cmd}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())


__all__ = [
    "MOCK_UNIT_SCHEDULE",
    "REAL_LOCKED_SCHEDULE",
    "build_arg_parser",
    "cmd_preflight_public",
    "cmd_run_arm_d0",
    "cmd_run_arm_diag",
    "cmd_run_arm_prod",
    "cmd_score_sealed_blind",
    "cmd_smoke_l4",
    "collect_env_manifest",
    "evaluate_s20_atomic_val_gate",
    "evaluate_s20_dir64",
    "evaluate_s20_eng8",
    "evaluate_s20_main_panels",
    "main",
    "write_json_lf",
]
