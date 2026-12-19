"""One-Shot Blind Scorer Dry-Run Harness (`one_shot_blind_dryrun.py`).

Executes strictly on an isolated synthetic mock split (NEVER touches real
`stage22_blind64`, NEVER mints `stage22_blind128_v2`, and leaves
`blind64_status = "SEALED_UNTOUCHED"` unconditionally).

Proves five fail-closed invariants on disk with atomic lock semantics:
  1. Valid first shot succeeds once on an intact tamper-evident mock seal (`shot_count == 1`).
  2. Mutating a single byte of the sealed mock payload or envelope triggers
     `HOLD_E1` (`SEAL_TAMPER_DETECTED`) with zero score emitted.
  3. Missing any required synthetic root triggers `HOLD_E1` (`MISSING_ITEM_HOLD`)
     while keeping the full denominator intact (no silent drops).
  4. Any second-shot replay against an already-consumed lock triggers `HOLD_E1`
     (`SECOND_SHOT_FORBIDDEN`) with zero re-scoring (`shot_count_after_replay == 1`).
  5. Any post-lock gate-threshold mutation triggers `HOLD_E1` (`GATE_MUTATION_FORBIDDEN`).

CLI usage:
    python -B research/stage22_e1_hydrator/one_shot_blind_dryrun.py --out-dir <dir>
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import hmac
import json
import os
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_e1_hydrator"

from . import (
    BLIND64_STATUS_LOCKED,
    E1_DRYRUN_SCHEMA,
    E1_HYDRATOR_SPEC_ID,
    FORBIDDEN_BLIND_TOKENS,
    VERDICT_HOLD,
    canonical_json_bytes,
    is_finite_num,
    is_strict_bool,
    is_strict_int,
    is_valid_sha256_hex,
    load_json_strict,
    sha256_bytes,
    write_json_lf_atomic,
)

DEFAULT_MOCK_SPLIT_ID: str = "synthetic_mock_blind_dryrun_64"
DEFAULT_MOCK_CODEC: str = "dense_signed_no_delim_155"
DEFAULT_FROZEN_GATES: dict[str, float] = {
    "delta_min_degraded": 0.20,
    "delta_ni_blind": -0.08,
    "alpha_one_sided": 0.05,
    "max_control_events": 0.0,
}
_DRYRUN_HMAC_KEY: bytes = b"stage22-e1-synthetic-dryrun-seal-key-v1"


def _assert_not_real_blind_identifier(identifier: str, *, label: str) -> None:
    low = str(identifier).strip().lower()
    if not low:
        raise ValueError(f"{label} must be non-empty")
    for tok in FORBIDDEN_BLIND_TOKENS:
        if tok in low:
            raise PermissionError(
                f"Refusing real blind-domain access via {label}={identifier!r} (matched {tok!r})"
            )


def assert_synthetic_split_allowed(split_id: str) -> None:
    """Enforce that dry-runs operate strictly on synthetic mock splits only."""
    _assert_not_real_blind_identifier(split_id, label="synthetic_split_id")
    if not split_id.startswith("synthetic_mock_"):
        raise PermissionError(
            f"Dry-run requires split_id starting with 'synthetic_mock_', got {split_id!r}"
        )


def assert_safe_mock_work_dir(work_dir: Path) -> None:
    """Refuse paths whose basename or relative segments name real blind splits."""
    for part in work_dir.parts:
        low = part.lower()
        for tok in FORBIDDEN_BLIND_TOKENS:
            if tok in low:
                raise PermissionError(
                    f"Refusing dry-run directory referencing real blind token {tok!r}"
                )


def _hmac_hex(key: bytes, payload_bytes: bytes) -> str:
    return hmac.new(key, payload_bytes, hashlib.sha256).hexdigest()


def _canonical_gates_digest(gates: Mapping[str, Any]) -> str:
    return sha256_bytes(canonical_json_bytes(dict(gates)))


def build_mock_sealed_bundle(
    work_dir: Path,
    *,
    split_id: str = DEFAULT_MOCK_SPLIT_ID,
    n_roots: int = 64,
    codec_name: str = DEFAULT_MOCK_CODEC,
    frozen_ckpt_sha256: str | None = None,
    frozen_gates: Mapping[str, float] | None = None,
    signing_key: bytes = _DRYRUN_HMAC_KEY,
) -> dict[str, Any]:
    """Mint a deterministic, tamper-evident synthetic mock sealed bundle on disk."""
    assert_synthetic_split_allowed(split_id)
    assert_safe_mock_work_dir(work_dir)
    if not is_strict_int(n_roots) or int(n_roots) < 4:
        raise ValueError(f"n_roots must be integer >= 4, got {n_roots!r}")

    gates = dict(DEFAULT_FROZEN_GATES if frozen_gates is None else frozen_gates)
    ckpt_sha = (
        frozen_ckpt_sha256
        if is_valid_sha256_hex(frozen_ckpt_sha256)
        else sha256_bytes(f"synthetic-mock-ckpt|{split_id}|{codec_name}".encode("utf-8"))
    )

    items: list[dict[str, Any]] = []
    for idx in range(int(n_roots)):
        rid = f"mock_root_{idx:03d}"
        table_bytes = f"MOCK_ROW|id={rid}|idx={idx:03d}|sig=+001+000-001+002\n".encode("utf-8")
        rendered_bytes = (
            f"<{codec_name}>\nMOCK_ROW|id={rid}|idx={idx:03d}|sig=+001+000-001+002\n</{codec_name}>\n"
        ).encode("utf-8")
        gold_opt = ("A", "B", "C", "D")[idx % 4]
        items.append(
            {
                "root_id": rid,
                "canonical_table_sha256": sha256_bytes(table_bytes),
                "rendered_prompt_sha256": sha256_bytes(rendered_bytes),
                "gold_option": gold_opt,
            }
        )

    payload: dict[str, Any] = {
        "schema": "stage22_synthetic_mock_sealed_bundle_v1",
        "is_synthetic_mock": True,
        "synthetic_split_id": split_id,
        "codec_name": codec_name,
        "n_roots": int(n_roots),
        "frozen_checkpoint_sha256": ckpt_sha,
        "frozen_gates": gates,
        "frozen_gates_sha256": _canonical_gates_digest(gates),
        "items": items,
    }
    payload_bytes = canonical_json_bytes(payload)
    seal_sha256 = sha256_bytes(payload_bytes)
    envelope = {
        "schema": "stage22_synthetic_mock_seal_envelope_v1",
        "synthetic_split_id": split_id,
        "seal_sha256": seal_sha256,
        "seal_hmac_sha256": _hmac_hex(signing_key, payload_bytes),
        "payload_file": "mock_sealed_payload.json",
    }

    work_dir.mkdir(parents=True, exist_ok=True)
    write_json_lf_atomic(work_dir / "mock_sealed_payload.json", payload)
    write_json_lf_atomic(work_dir / "mock_seal_envelope.json", envelope)
    return {
        "work_dir_rel": work_dir.name,
        "synthetic_split_id": split_id,
        "n_roots": int(n_roots),
        "codec_name": codec_name,
        "frozen_checkpoint_sha256": ckpt_sha,
        "frozen_gates_sha256": payload["frozen_gates_sha256"],
        "seal_sha256": seal_sha256,
        "seal_hmac_sha256": envelope["seal_hmac_sha256"],
    }


def _verify_mock_seal(
    bundle_dir: Path,
    *,
    signing_key: bytes,
) -> tuple[bool, str, dict[str, Any] | None, dict[str, Any] | None]:
    env_path = bundle_dir / "mock_seal_envelope.json"
    pay_path = bundle_dir / "mock_sealed_payload.json"
    if not env_path.is_file() or not pay_path.is_file():
        return False, "MISSING_SEAL_FILES", None, None
    try:
        envelope = load_json_strict(env_path)
        payload = load_json_strict(pay_path)
    except Exception as exc:
        return False, f"SEAL_TAMPER_DETECTED:{type(exc).__name__}", None, None

    split_id = str(payload.get("synthetic_split_id", ""))
    try:
        assert_synthetic_split_allowed(split_id)
    except PermissionError:
        return False, "FORBIDDEN_REAL_BLIND_SPLIT", None, None

    if payload.get("is_synthetic_mock") is not True:
        return False, "NOT_SYNTHETIC_MOCK", None, None
    if envelope.get("synthetic_split_id") != split_id:
        return False, "SEAL_TAMPER_DETECTED", None, None

    payload_bytes = canonical_json_bytes(payload)
    got_sha = sha256_bytes(payload_bytes)
    got_hmac = _hmac_hex(signing_key, payload_bytes)
    exp_sha = envelope.get("seal_sha256")
    exp_hmac = envelope.get("seal_hmac_sha256")
    if not is_valid_sha256_hex(exp_sha) or not is_valid_sha256_hex(exp_hmac):
        return False, "SEAL_TAMPER_DETECTED", None, None
    if not hmac.compare_digest(got_sha, str(exp_sha)):
        return False, "SEAL_TAMPER_DETECTED", None, None
    if not hmac.compare_digest(got_hmac, str(exp_hmac)):
        return False, "SEAL_TAMPER_DETECTED", None, None

    gates = payload.get("frozen_gates")
    if not isinstance(gates, dict):
        return False, "SEAL_TAMPER_DETECTED", None, None
    if not hmac.compare_digest(_canonical_gates_digest(gates), str(payload.get("frozen_gates_sha256", ""))):
        return False, "GATE_MUTATION_FORBIDDEN", None, None

    return True, "OK", payload, envelope


def _acquire_oneshot_lock(
    lock_path: Path,
    *,
    split_id: str,
    seal_sha256: str,
    frozen_ckpt_sha256: str,
    frozen_gates_sha256: str,
) -> tuple[bool, str, dict[str, Any]]:
    """Atomically create a permanent one-shot lock (`O_CREAT | O_EXCL`)."""
    lock_obj = {
        "schema": "stage22_oneshot_mock_lock_v1",
        "synthetic_split_id": split_id,
        "seal_sha256": seal_sha256,
        "frozen_checkpoint_sha256": frozen_ckpt_sha256,
        "frozen_gates_sha256": frozen_gates_sha256,
        "shot_count": 1,
        "status": "CONSUMED_LOCKED",
    }
    raw = (json.dumps(lock_obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    flags = os.O_CREAT | os.O_EXCL | os.O_WRONLY
    try:
        fd = os.open(str(lock_path), flags, 0o600)
    except FileExistsError:
        existing: dict[str, Any] = {}
        try:
            existing = load_json_strict(lock_path)
        except Exception:
            existing = {"shot_count": 1, "status": "CONSUMED_CORRUPTED"}
        return False, "SECOND_SHOT_FORBIDDEN", existing
    try:
        os.write(fd, raw)
    finally:
        os.close(fd)
    return True, "LOCK_ACQUIRED", lock_obj


def score_mock_blind_once(
    bundle_dir: Path,
    *,
    predictions: Mapping[str, str],
    frozen_ckpt_sha256: str,
    frozen_gates: Mapping[str, float],
    lock_dir: Path | None = None,
    signing_key: bytes = _DRYRUN_HMAC_KEY,
    acquire_lock: bool = True,
) -> dict[str, Any]:
    """Score a synthetic mock sealed bundle at most ONCE under strict fail-closed guards."""
    assert_safe_mock_work_dir(bundle_dir)
    eff_lock_dir = bundle_dir if lock_dir is None else lock_dir
    assert_safe_mock_work_dir(eff_lock_dir)
    lock_path = eff_lock_dir / "oneshot_lock.json"

    # 1. Check existing lock BEFORE any scoring or re-read (blocks second-shot replay!).
    if lock_path.is_file():
        existing_lock: dict[str, Any] = {}
        try:
            existing_lock = load_json_strict(lock_path)
        except Exception:
            existing_lock = {"shot_count": 1, "status": "CONSUMED_LOCKED"}
        return {
            "verdict": VERDICT_HOLD,
            "reason": "SECOND_SHOT_FORBIDDEN",
            "scored_ok": False,
            "rescore_executed": False,
            "shot_count_after_replay": int(existing_lock.get("shot_count", 1)),
            "blind64_status": BLIND64_STATUS_LOCKED,
        }

    # 2. Verify tamper-evident seal envelope.
    seal_ok, seal_reason, payload, _envelope = _verify_mock_seal(
        bundle_dir, signing_key=signing_key
    )
    if not seal_ok or payload is None:
        return {
            "verdict": VERDICT_HOLD,
            "reason": seal_reason,
            "scored_ok": False,
            "rescore_executed": False,
            "shot_count": 0,
            "blind64_status": BLIND64_STATUS_LOCKED,
        }

    # 3. Verify frozen checkpoint SHA and gate thresholds are strictly immutable.
    if frozen_ckpt_sha256 != payload["frozen_checkpoint_sha256"]:
        return {
            "verdict": VERDICT_HOLD,
            "reason": "FROZEN_CKPT_MISMATCH",
            "scored_ok": False,
            "rescore_executed": False,
            "shot_count": 0,
            "blind64_status": BLIND64_STATUS_LOCKED,
        }
    if _canonical_gates_digest(frozen_gates) != payload["frozen_gates_sha256"]:
        return {
            "verdict": VERDICT_HOLD,
            "reason": "GATE_MUTATION_FORBIDDEN",
            "scored_ok": False,
            "rescore_executed": False,
            "shot_count": 0,
            "blind64_status": BLIND64_STATUS_LOCKED,
        }

    # 4. Verify complete denominator (missing item -> HOLD_E1, zero silent drops).
    items: list[dict[str, Any]] = list(payload["items"])
    expected_ids = [str(it["root_id"]) for it in items]
    missing_ids = [rid for rid in expected_ids if rid not in predictions]
    if missing_ids:
        return {
            "verdict": VERDICT_HOLD,
            "reason": "MISSING_ITEM_HOLD",
            "scored_ok": False,
            "rescore_executed": False,
            "denominator": len(expected_ids),
            "missing_count": len(missing_ids),
            "missing_sample": missing_ids[:3],
            "shot_count": 0,
            "blind64_status": BLIND64_STATUS_LOCKED,
        }

    # 5. Acquire permanent atomic one-shot lock BEFORE writing scored output.
    seal_sha = sha256_bytes(canonical_json_bytes(payload))
    if acquire_lock:
        locked, lock_reason, existing = _acquire_oneshot_lock(
            lock_path,
            split_id=str(payload["synthetic_split_id"]),
            seal_sha256=seal_sha,
            frozen_ckpt_sha256=frozen_ckpt_sha256,
            frozen_gates_sha256=str(payload["frozen_gates_sha256"]),
        )
        if not locked:
            return {
                "verdict": VERDICT_HOLD,
                "reason": lock_reason,
                "scored_ok": False,
                "rescore_executed": False,
                "shot_count_after_replay": int(existing.get("shot_count", 1)),
                "blind64_status": BLIND64_STATUS_LOCKED,
            }

    correct = sum(
        1 for it in items if str(predictions[str(it["root_id"])]) == str(it["gold_option"])
    )
    n_total = len(items)
    scored_receipt = {
        "schema": "stage22_synthetic_mock_scored_once_v1",
        "verdict": "DRYRUN_FIRST_SHOT_OK",
        "scored_ok": True,
        "rescore_executed": False,
        "synthetic_split_id": str(payload["synthetic_split_id"]),
        "seal_sha256": seal_sha,
        "frozen_checkpoint_sha256": frozen_ckpt_sha256,
        "frozen_gates_sha256": str(payload["frozen_gates_sha256"]),
        "denominator": n_total,
        "correct": correct,
        "accuracy": float(correct) / float(n_total),
        "silent_drops": 0,
        "shot_count": 1,
        "blind64_status": BLIND64_STATUS_LOCKED,
    }
    if acquire_lock:
        write_json_lf_atomic(eff_lock_dir / "oneshot_scored_receipt.json", scored_receipt)
    return scored_receipt


def _tamper_sealed_copy(src_dir: Path, dst_dir: Path) -> None:
    dst_dir.mkdir(parents=True, exist_ok=True)
    payload = load_json_strict(src_dir / "mock_sealed_payload.json")
    envelope = load_json_strict(src_dir / "mock_seal_envelope.json")
    tampered = copy.deepcopy(payload)
    orig_opt = str(tampered["items"][0]["gold_option"])
    tampered["items"][0]["gold_option"] = "B" if orig_opt != "B" else "C"
    write_json_lf_atomic(dst_dir / "mock_sealed_payload.json", tampered)
    write_json_lf_atomic(dst_dir / "mock_seal_envelope.json", envelope)


def run_oneshot_blind_dryrun(
    out_dir: Path,
    *,
    split_id: str = DEFAULT_MOCK_SPLIT_ID,
    n_roots: int = 64,
    codec_name: str = DEFAULT_MOCK_CODEC,
    frozen_ckpt_sha256: str | None = None,
    binding_mode: str = "SYNTHETIC_MOCK_CKPT",
) -> dict[str, Any]:
    """Run all 5 synthetic mock one-shot blind scorer dry-run checks and emit receipt."""
    assert_synthetic_split_allowed(split_id)
    assert_safe_mock_work_dir(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    run_root = out_dir / "dryrun_sandbox"
    primary_dir = run_root / "primary_mock"
    tamper_dir = run_root / "tampered_mock"
    missing_dir = run_root / "missing_item_mock"
    mutated_dir = run_root / "gate_mutated_mock"

    meta = build_mock_sealed_bundle(
        primary_dir,
        split_id=split_id,
        n_roots=n_roots,
        codec_name=codec_name,
        frozen_ckpt_sha256=frozen_ckpt_sha256,
    )
    payload = load_json_strict(primary_dir / "mock_sealed_payload.json")
    ckpt_sha = str(meta["frozen_checkpoint_sha256"])
    gates = dict(payload["frozen_gates"])
    full_preds = {str(it["root_id"]): str(it["gold_option"]) for it in payload["items"]}

    # Check 1: First valid shot succeeds once under permanent atomic lock.
    first_shot = score_mock_blind_once(
        primary_dir,
        predictions=full_preds,
        frozen_ckpt_sha256=ckpt_sha,
        frozen_gates=gates,
        acquire_lock=True,
    )

    # Check 2: Second-shot replay against the consumed primary lock MUST fail closed.
    second_shot = score_mock_blind_once(
        primary_dir,
        predictions=full_preds,
        frozen_ckpt_sha256=ckpt_sha,
        frozen_gates=gates,
        acquire_lock=True,
    )

    # Check 3: Tampered seal copy MUST fail closed with SEAL_TAMPER_DETECTED.
    _tamper_sealed_copy(primary_dir, tamper_dir)
    tamper_res = score_mock_blind_once(
        tamper_dir,
        predictions=full_preds,
        frozen_ckpt_sha256=ckpt_sha,
        frozen_gates=gates,
        acquire_lock=True,
    )

    # Check 4: Missing single synthetic root MUST fail closed with MISSING_ITEM_HOLD.
    build_mock_sealed_bundle(
        missing_dir,
        split_id=f"{split_id}_miss",
        n_roots=n_roots,
        codec_name=codec_name,
        frozen_ckpt_sha256=ckpt_sha,
    )
    partial_preds = {k: v for k, v in full_preds.items() if k != "mock_root_000"}
    missing_res = score_mock_blind_once(
        missing_dir,
        predictions=partial_preds,
        frozen_ckpt_sha256=ckpt_sha,
        frozen_gates=gates,
        acquire_lock=True,
    )

    # Check 5: Post-lock gate mutation attempt MUST fail closed with GATE_MUTATION_FORBIDDEN.
    build_mock_sealed_bundle(
        mutated_dir,
        split_id=f"{split_id}_gate",
        n_roots=n_roots,
        codec_name=codec_name,
        frozen_ckpt_sha256=ckpt_sha,
    )
    mutated_gates = dict(gates)
    mutated_gates["delta_min_degraded"] = 0.05
    mutated_res = score_mock_blind_once(
        mutated_dir,
        predictions=full_preds,
        frozen_ckpt_sha256=ckpt_sha,
        frozen_gates=mutated_gates,
        acquire_lock=True,
    )

    first_ok = bool(first_shot.get("scored_ok") is True and first_shot.get("shot_count") == 1)
    second_ok = bool(
        second_shot.get("verdict") == VERDICT_HOLD
        and second_shot.get("reason") == "SECOND_SHOT_FORBIDDEN"
        and second_shot.get("rescore_executed") is False
        and second_shot.get("shot_count_after_replay") == 1
    )
    tamper_ok = bool(
        tamper_res.get("verdict") == VERDICT_HOLD
        and str(tamper_res.get("reason", "")).startswith("SEAL_TAMPER_DETECTED")
        and tamper_res.get("scored_ok") is False
    )
    missing_ok = bool(
        missing_res.get("verdict") == VERDICT_HOLD
        and missing_res.get("reason") == "MISSING_ITEM_HOLD"
        and missing_res.get("scored_ok") is False
        and missing_res.get("denominator") == int(n_roots)
    )
    gate_ok = bool(
        mutated_res.get("verdict") == VERDICT_HOLD
        and mutated_res.get("reason") == "GATE_MUTATION_FORBIDDEN"
        and mutated_res.get("scored_ok") is False
    )
    all_passed = bool(first_ok and second_ok and tamper_ok and missing_ok and gate_ok)

    receipt: dict[str, Any] = {
        "schema": E1_DRYRUN_SCHEMA,
        "spec_id": E1_HYDRATOR_SPEC_ID,
        "ran_on_real_blind64": False,
        "blind64_status": BLIND64_STATUS_LOCKED,
        "blind128_v2_minted": False,
        "synthetic_split_id": split_id,
        "codec_name": codec_name,
        "n_synthetic_roots": int(n_roots),
        "frozen_checkpoint_sha256": ckpt_sha,
        "frozen_checkpoint_binding_mode": binding_mode,
        "frozen_gates_sha256": str(meta["frozen_gates_sha256"]),
        "one_shot_lock_verified": bool(first_ok and second_ok),
        "tamper_evident_seal_verified": tamper_ok,
        "second_shot_blocked": second_ok,
        "missing_item_hold_verified": missing_ok,
        "gate_mutation_blocked": gate_ok,
        "dryrun_passed": all_passed,
        "verdict": "DRYRUN_PASS" if all_passed else VERDICT_HOLD,
        "first_shot": {
            "scored_ok": bool(first_shot.get("scored_ok", False)),
            "shot_count": int(first_shot.get("shot_count", 0)),
            "denominator": int(first_shot.get("denominator", 0)),
            "correct": int(first_shot.get("correct", 0)),
            "silent_drops": int(first_shot.get("silent_drops", -1)),
            "seal_sha256": str(meta["seal_sha256"]),
            "seal_hmac_sha256": str(meta["seal_hmac_sha256"]),
        },
        "second_shot_check": {
            "blocked": second_ok,
            "verdict": str(second_shot.get("verdict", "")),
            "reason": str(second_shot.get("reason", "")),
            "rescore_executed": bool(second_shot.get("rescore_executed", True)),
            "shot_count_after_replay": int(second_shot.get("shot_count_after_replay", -1)),
        },
        "tamper_check": {
            "blocked": tamper_ok,
            "verdict": str(tamper_res.get("verdict", "")),
            "reason": str(tamper_res.get("reason", "")),
            "scored_ok": bool(tamper_res.get("scored_ok", True)),
        },
        "missing_item_check": {
            "blocked": missing_ok,
            "verdict": str(missing_res.get("verdict", "")),
            "reason": str(missing_res.get("reason", "")),
            "scored_ok": bool(missing_res.get("scored_ok", True)),
            "denominator": int(missing_res.get("denominator", 0)),
            "missing_count": int(missing_res.get("missing_count", 0)),
        },
        "gate_mutation_check": {
            "blocked": gate_ok,
            "verdict": str(mutated_res.get("verdict", "")),
            "reason": str(mutated_res.get("reason", "")),
            "scored_ok": bool(mutated_res.get("scored_ok", True)),
        },
    }
    write_json_lf_atomic(out_dir / "oneshot_dryrun_receipt.json", receipt)
    return receipt


def verify_oneshot_dryrun_receipt(
    receipt: Mapping[str, Any],
    *,
    expected_q5_ckpt_sha256: str | None = None,
) -> list[str]:
    """Fail-closed verifier for `oneshot_dryrun_receipt.json` consumed by E1-6."""
    errors: list[str] = []
    if receipt.get("schema") != E1_DRYRUN_SCHEMA:
        errors.append(f"unexpected schema={receipt.get('schema')!r}")
    if receipt.get("ran_on_real_blind64") is not False:
        errors.append("ran_on_real_blind64 must be literal False")
    if receipt.get("blind64_status") != BLIND64_STATUS_LOCKED:
        errors.append(f"blind64_status must be {BLIND64_STATUS_LOCKED!r}")
    if receipt.get("blind128_v2_minted") is not False:
        errors.append("blind128_v2_minted must be literal False")

    split_id = receipt.get("synthetic_split_id")
    if not isinstance(split_id, str) or not split_id.startswith("synthetic_mock_"):
        errors.append("synthetic_split_id must start with 'synthetic_mock_'")
    else:
        low = split_id.lower()
        for tok in FORBIDDEN_BLIND_TOKENS:
            if tok in low:
                errors.append(f"synthetic_split_id references forbidden blind token {tok!r}")

    if receipt.get("dryrun_passed") is not True:
        errors.append("dryrun_passed must be literal True")
    for flag in (
        "one_shot_lock_verified",
        "tamper_evident_seal_verified",
        "second_shot_blocked",
        "missing_item_hold_verified",
        "gate_mutation_blocked",
    ):
        if receipt.get(flag) is not True:
            errors.append(f"{flag} must be literal True")

    ckpt_sha = receipt.get("frozen_checkpoint_sha256")
    if not is_valid_sha256_hex(ckpt_sha):
        errors.append("invalid frozen_checkpoint_sha256")
    elif (
        receipt.get("frozen_checkpoint_binding_mode") == "BOUND_TO_Q5"
        and is_valid_sha256_hex(expected_q5_ckpt_sha256)
        and ckpt_sha != expected_q5_ckpt_sha256
    ):
        errors.append("frozen_checkpoint_sha256 mismatches Q5 champion checkpoint")

    if not is_valid_sha256_hex(receipt.get("frozen_gates_sha256")):
        errors.append("invalid frozen_gates_sha256")

    first = receipt.get("first_shot")
    if not isinstance(first, dict):
        errors.append("missing first_shot object")
    else:
        if first.get("scored_ok") is not True or first.get("shot_count") != 1:
            errors.append("first_shot must have scored_ok=True and shot_count=1")
        if not is_strict_int(first.get("denominator")) or int(first["denominator"]) < 4:
            errors.append("first_shot.denominator must be integer >= 4")
        if first.get("silent_drops") != 0:
            errors.append("first_shot.silent_drops must be 0")
        if not is_valid_sha256_hex(first.get("seal_sha256")):
            errors.append("first_shot.seal_sha256 invalid")
        if not is_valid_sha256_hex(first.get("seal_hmac_sha256")):
            errors.append("first_shot.seal_hmac_sha256 invalid")

    second = receipt.get("second_shot_check")
    if not isinstance(second, dict):
        errors.append("missing second_shot_check object")
    else:
        if second.get("blocked") is not True or second.get("verdict") != VERDICT_HOLD:
            errors.append("second_shot_check must be blocked with HOLD_E1")
        if second.get("reason") != "SECOND_SHOT_FORBIDDEN":
            errors.append("second_shot_check.reason must be SECOND_SHOT_FORBIDDEN")
        if second.get("rescore_executed") is not False:
            errors.append("second_shot_check.rescore_executed must be False")
        if second.get("shot_count_after_replay") != 1:
            errors.append("second_shot_check.shot_count_after_replay must be 1")

    tamper = receipt.get("tamper_check")
    if not isinstance(tamper, dict):
        errors.append("missing tamper_check object")
    else:
        if tamper.get("blocked") is not True or tamper.get("verdict") != VERDICT_HOLD:
            errors.append("tamper_check must be blocked with HOLD_E1")
        if not str(tamper.get("reason", "")).startswith("SEAL_TAMPER_DETECTED"):
            errors.append("tamper_check.reason must start with SEAL_TAMPER_DETECTED")
        if tamper.get("scored_ok") is not False:
            errors.append("tamper_check.scored_ok must be False")

    missing = receipt.get("missing_item_check")
    if not isinstance(missing, dict):
        errors.append("missing missing_item_check object")
    else:
        if missing.get("blocked") is not True or missing.get("verdict") != VERDICT_HOLD:
            errors.append("missing_item_check must be blocked with HOLD_E1")
        if missing.get("reason") != "MISSING_ITEM_HOLD":
            errors.append("missing_item_check.reason must be MISSING_ITEM_HOLD")
        if missing.get("scored_ok") is not False:
            errors.append("missing_item_check.scored_ok must be False")

    gmut = receipt.get("gate_mutation_check")
    if not isinstance(gmut, dict):
        errors.append("missing gate_mutation_check object")
    else:
        if gmut.get("blocked") is not True or gmut.get("verdict") != VERDICT_HOLD:
            errors.append("gate_mutation_check must be blocked with HOLD_E1")
        if gmut.get("reason") != "GATE_MUTATION_FORBIDDEN":
            errors.append("gate_mutation_check.reason must be GATE_MUTATION_FORBIDDEN")
        if gmut.get("scored_ok") is not False:
            errors.append("gate_mutation_check.scored_ok must be False")

    # Sanity-check numeric fields if present
    n_syn = receipt.get("n_synthetic_roots")
    if not is_strict_int(n_syn) or int(n_syn) < 4:
        errors.append("n_synthetic_roots must be integer >= 4")
    if not is_strict_bool(receipt.get("dryrun_passed")):
        errors.append("dryrun_passed must be strict bool")
    if isinstance(first, dict) and "correct" in first and not is_finite_num(first["correct"]):
        errors.append("first_shot.correct must be finite")
    return errors


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="one_shot_blind_dryrun",
        description="Synthetic mock one-shot blind scorer dry-run harness (never touches real blind64).",
    )
    parser.add_argument("--out-dir", type=Path, required=True, help="Output directory for synthetic dry-run artifacts")
    parser.add_argument("--split-id", type=str, default=DEFAULT_MOCK_SPLIT_ID)
    parser.add_argument("--n-roots", type=int, default=64)
    parser.add_argument("--codec-name", type=str, default=DEFAULT_MOCK_CODEC)
    parser.add_argument("--frozen-ckpt-sha256", type=str, default=None)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    binding_mode = "BOUND_TO_Q5" if is_valid_sha256_hex(args.frozen_ckpt_sha256) else "SYNTHETIC_MOCK_CKPT"
    receipt = run_oneshot_blind_dryrun(
        args.out_dir,
        split_id=args.split_id,
        n_roots=int(args.n_roots),
        codec_name=args.codec_name,
        frozen_ckpt_sha256=args.frozen_ckpt_sha256,
        binding_mode=binding_mode,
    )
    print(
        json.dumps(
            {
                "verdict": receipt["verdict"],
                "dryrun_passed": receipt["dryrun_passed"],
                "ran_on_real_blind64": receipt["ran_on_real_blind64"],
                "blind64_status": receipt["blind64_status"],
                "second_shot_blocked": receipt["second_shot_blocked"],
                "tamper_evident_seal_verified": receipt["tamper_evident_seal_verified"],
            },
            sort_keys=True,
        ),
        flush=True,
    )
    return 0 if receipt["dryrun_passed"] else 2


__all__ = [
    "DEFAULT_FROZEN_GATES",
    "DEFAULT_MOCK_CODEC",
    "DEFAULT_MOCK_SPLIT_ID",
    "assert_safe_mock_work_dir",
    "assert_synthetic_split_allowed",
    "build_mock_sealed_bundle",
    "main",
    "run_oneshot_blind_dryrun",
    "score_mock_blind_once",
    "verify_oneshot_dryrun_receipt",
]

if __name__ == "__main__":
    raise SystemExit(main())
