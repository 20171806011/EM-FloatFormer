"""Deterministic builder & validator for dormant `R2_GATE_TICKET_V2_1.json` (Path B Contingency).

Strictly additive & DORMANT:
- Leaves locked active `R2_GATE_TICKET_V2.json` 100% byte-immutable and cryptographically binds
  to its SHA-256 via `parent_ticket_v2_sha256`.
- Pre-registers dormant Path B fallback codec `leadspace_canon_219` (219 tok, 16/16 `(326,' S')`
  match to `EMFF-S22A-SUFFIX-CANON-v1`, bare+`\\n` safe) in case both primary compact codecs
  (`dense_signed_no_delim_155` and `arrow_colon_209`) fail Q4 at 10 dB while `base352 >= 60/64`.
- Pre-registers the `A-S2-v2.1` `35/35/30` Multi-SNR/Off-Axis + full `Fin 4` `delta in {0,1,2,3}`
  dev curriculum and disjoint `a_s2_val64_stress` policy while keeping `stage22_blind64` sealed
  and `stage22_blind128_v2` strictly unminted.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

from research.stage22_codecs_v2 import (
    S22V2_CLASH_CTRL_CODEC,
    S22V2_DORMANT_PATH_B_CODEC,
    S22V2_SUFFIX_CANON_SPEC_ID,
    S22V2_SUFFIX_V1_SPEC_ID,
)
from research.stage22_codecs_v2.codecs_signed_s22r2 import (
    CODEC_REGISTRY,
    QWEN35_KNOWN_MERGED_IDS,
)
from research.stage22_host_1a_v2 import (
    S22A_V2_1_DEFAULT_CURRICULUM,
    S22A_V2_1_DOMAIN_PREFIX,
    S22A_V2_1_OFF_AXIS_MAX_DEG,
    S22A_V2_S2_ROOTS_PER_FLOW,
)

from . import (
    ARCHIVED_NEG_CTRL_CODECS,
    S22_TICKET_V2_1_SCHEMA,
    S22_TICKET_V2_1_SPEC_ID,
    S22_TICKET_V2_SCHEMA,
    V1_ARCHIVED_BASELINE_CODEC,
    V1_BLIND_SPLIT,
    V1_SUFFIX_VERSION,
    V2_1_ALL_CANDIDATE_CODECS,
    V2_1_DORMANT_PATH_B_CODECS,
    V2_BLIND_SPLIT,
    V2_CANDIDATE_CODECS,
    V2_SUFFIX_VERSION,
)
from .build_ticket_v2 import (
    build_ticket_v2,
    compute_ticket_v2_sha256,
    load_json_strict,
)

PKG_DIR = Path(__file__).resolve().parent
DEFAULT_TICKET_V2_1_PATH = PKG_DIR / "R2_GATE_TICKET_V2_1.json"


def _serialize_ticket_v2_1(obj: dict[str, Any]) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n").encode("utf-8")


def _assert_no_null_or_nonfinite(obj: Any, ctx: str = "ticket_v2_1") -> None:
    if obj is None:
        raise ValueError(f"Null value forbidden in dormant Ticket V2.1 at {ctx}")
    if isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_null_or_nonfinite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_no_null_or_nonfinite(v, f"{ctx}[{idx}]")


def build_ticket_v2_1() -> dict[str, Any]:
    """Deterministically build the dormant `R2_GATE_TICKET_V2_1.json` contingency payload."""
    parent_v2 = build_ticket_v2()
    parent_sha = compute_ticket_v2_sha256(parent_v2)
    ls219 = CODEC_REGISTRY[S22V2_DORMANT_PATH_B_CODEC]

    ticket_v2_1: dict[str, Any] = {
        "schema": S22_TICKET_V2_1_SCHEMA,
        "spec_id": S22_TICKET_V2_1_SPEC_ID,
        "status": "DORMANT_PATH_B_CONTINGENCY_NOT_ACTIVE",
        "active_for_launch": False,
        "parent_ticket_v2_schema": S22_TICKET_V2_SCHEMA,
        "parent_ticket_v2_sha256": parent_sha,
        "reject_null_thresholds": True,
        "activation_trigger": {
            "condition": "Q4_BOTH_PRIMARY_COMPACT_CODECS_FAIL_10DB_WHILE_BASE352_GE_60_OF_64",
            "base352_min_10db_of_64": 60,
            "primary_compact_codecs_tested": list(V2_CANDIDATE_CODECS),
            "fallback_codec": S22V2_DORMANT_PATH_B_CODEC,
            "requires_explicit_activation_commit": True,
        },
        "codec_governance_v2_1": {
            "same_card_baseline_codec": V1_ARCHIVED_BASELINE_CODEC,
            "baseline_canonical_aliases": ["base352", "base_352", "legacy_352", "table_352"],
            "primary_v2_candidate_codecs": list(V2_CANDIDATE_CODECS),
            "dormant_path_b_fallback_codecs": list(V2_1_DORMANT_PATH_B_CODECS),
            "all_v2_1_candidate_codecs_when_activated": list(V2_1_ALL_CANDIDATE_CODECS),
            "blocked_from_1bt_and_blind": [
                *ARCHIVED_NEG_CTRL_CODECS,
                S22V2_CLASH_CTRL_CODEC,
            ],
            "suffix_version_v1_ticket": V1_SUFFIX_VERSION,
            "suffix_version_v1_runtime": S22V2_SUFFIX_V1_SPEC_ID,
            "suffix_version_v2_canon": V2_SUFFIX_VERSION,
            "suffix_version_v2_canon_runtime": S22V2_SUFFIX_CANON_SPEC_ID,
            "leadspace_canon_219_spec": {
                "name": ls219.name,
                "expected_signal_tokens": int(ls219.expected_signal_tokens),
                "slot_row_tokens": 18,
                "pair_row_tokens": 23,
                "pair_row_stride_dp": int(ls219.pair_row_stride_dp or 24),
                "canonical_space_s_token_id": int(QWEN35_KNOWN_MERGED_IDS[" S"]),
                "canonical_space_eq_token_id": int(QWEN35_KNOWN_MERGED_IDS[" ="]),
                "canonical_space_s_matches_canon_v1": 16,
                "gt_s_merges": 0,
                "colon_s_merges": 0,
                "pipe_minus_merges": 0,
                "bare_prefix_splice_merges": 0,
                "requires_newline_wrap": bool(ls219.requires_newline_wrap),
                "allow_for_1bt": bool(ls219.allow_for_1bt),
                "allow_for_blind64": bool(ls219.allow_for_blind64),
                "allow_for_blind128_v2": bool(ls219.allow_for_blind128_v2),
            },
        },
        "a_s2_v2_1_curriculum_policy": {
            "curriculum_mode": S22A_V2_1_DEFAULT_CURRICULUM,
            "domain_prefix": S22A_V2_1_DOMAIN_PREFIX,
            "train_split": "a_s2_v2_1_fit",
            "stress_val_split": "a_s2_val64_stress",
            "stress_val_role": "DEV_ONLY",
            "delta_domain": "fin4",
            "delta_values": [0, 1, 2, 3],
            "b2_comp_combo_count": 64,
            "n_per_flow": int(S22A_V2_S2_ROOTS_PER_FLOW),
            "curriculum_mixture_pct": {
                "clean_anchor_10db_half_jitter": 35,
                "multisnr_onaxis_0_20db": 35,
                "dipolar_offaxis_pm35deg_hetero50": 30,
            },
            "snr_range_db": [0.0, 20.0],
            "amp_range": [0.7, 2.2],
            "off_axis_max_deg": float(S22A_V2_1_OFF_AXIS_MAX_DEG),
            "stress_val_gate": {
                "denominator": 64,
                "min_total_comp_strict": 58,
                "hol_a_smoke_slice_denom": 16,
                "hol_a_smoke_min_comp_strict": 14,
            },
        },
        "blind_domain_isolation_v2_1": {
            "v1_blind_split": V1_BLIND_SPLIT,
            "v1_allowed_codecs": [V1_ARCHIVED_BASELINE_CODEC],
            "v1_allowed_suffix": V1_SUFFIX_VERSION,
            "v1_minted_status": "SEALED_DO_NOT_TOUCH",
            "v2_blind_split": V2_BLIND_SPLIT,
            "v2_allowed_codecs_when_activated": list(V2_1_ALL_CANDIDATE_CODECS),
            "v2_allowed_suffix": V2_SUFFIX_VERSION,
            "v2_minted_status": "UNMINTED_POLICY_RESERVATION_ONLY_DO_NOT_MINT",
            "allow_v1_blind64_reuse": False,
            "allow_v1_escrow_key_reuse": False,
        },
    }
    validate_ticket_v2_1_obj(ticket_v2_1)
    return ticket_v2_1


def validate_ticket_v2_1_obj(obj: Any) -> dict[str, Any]:
    """Fail-closed validation of dormant `R2_GATE_TICKET_V2_1.json`."""
    if not isinstance(obj, dict):
        raise ValueError("Ticket V2.1 must be a JSON object")
    _assert_no_null_or_nonfinite(obj)
    if obj.get("schema") != S22_TICKET_V2_1_SCHEMA:
        raise ValueError(f"Expected schema={S22_TICKET_V2_1_SCHEMA!r}, got {obj.get('schema')!r}")
    if obj.get("spec_id") != S22_TICKET_V2_1_SPEC_ID:
        raise ValueError(f"Expected spec_id={S22_TICKET_V2_1_SPEC_ID!r}, got {obj.get('spec_id')!r}")
    if obj.get("status") != "DORMANT_PATH_B_CONTINGENCY_NOT_ACTIVE":
        raise ValueError(f"Dormant Ticket V2.1 status mismatch: {obj.get('status')!r}")
    if obj.get("active_for_launch") is not False:
        raise ValueError("Dormant Ticket V2.1 MUST have active_for_launch=False")
    exp_parent_sha = compute_ticket_v2_sha256(build_ticket_v2())
    if obj.get("parent_ticket_v2_sha256") != exp_parent_sha:
        raise ValueError("Dormant Ticket V2.1 parent_ticket_v2_sha256 drifted from active R2_GATE_TICKET_V2.json")
    iso = obj.get("blind_domain_isolation_v2_1", {})
    if iso.get("v1_allowed_codecs") != [V1_ARCHIVED_BASELINE_CODEC]:
        raise ValueError("V1 blind64 must remain strictly locked to table_352")
    if iso.get("v2_minted_status") != "UNMINTED_POLICY_RESERVATION_ONLY_DO_NOT_MINT":
        raise ValueError("stage22_blind128_v2 must remain unminted in dormant Ticket V2.1")
    if iso.get("allow_v1_blind64_reuse") is not False or iso.get("allow_v1_escrow_key_reuse") is not False:
        raise ValueError("V1 blind64/escrow reuse must remain prohibited")
    cur = obj.get("a_s2_v2_1_curriculum_policy", {})
    if cur.get("delta_values") != [0, 1, 2, 3] or cur.get("b2_comp_combo_count") != 64:
        raise ValueError("A-S2-v2.1 curriculum policy must specify full Fin 4 delta in [0, 1, 2, 3] (64 combos)")
    return obj


def compute_ticket_v2_1_sha256(obj: dict[str, Any] | None = None) -> str:
    payload = build_ticket_v2_1() if obj is None else obj
    return hashlib.sha256(_serialize_ticket_v2_1(payload)).hexdigest()


def write_ticket_v2_1(path: Path = DEFAULT_TICKET_V2_1_PATH) -> tuple[dict[str, Any], str]:
    obj = build_ticket_v2_1()
    raw = _serialize_ticket_v2_1(obj)
    assert b"\r\n" not in raw
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)
    return obj, hashlib.sha256(raw).hexdigest()


def check_ticket_v2_1(path: Path = DEFAULT_TICKET_V2_1_PATH) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Missing dormant ticket V2.1 file: {path}")
    on_disk = load_json_strict(path)
    validate_ticket_v2_1_obj(on_disk)
    rebuilt = build_ticket_v2_1()
    if path.read_bytes() != _serialize_ticket_v2_1(rebuilt):
        raise ValueError(f"Dormant ticket V2.1 on disk drifted from deterministic builder: {path.name}")
    return on_disk


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build or check dormant Stage 22 R2_GATE_TICKET_V2_1.json")
    parser.add_argument("--out", type=Path, default=DEFAULT_TICKET_V2_1_PATH)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    if args.check:
        obj = check_ticket_v2_1(args.out)
        print(f"OK {args.out.name} sha256={compute_ticket_v2_1_sha256(obj)} status={obj['status']}")
        return 0
    obj, digest = write_ticket_v2_1(args.out)
    print(f"WROTE {args.out.name} sha256={digest} status={obj['status']}")
    return 0


__all__ = [
    "DEFAULT_TICKET_V2_1_PATH",
    "build_ticket_v2_1",
    "check_ticket_v2_1",
    "compute_ticket_v2_1_sha256",
    "main",
    "validate_ticket_v2_1_obj",
    "write_ticket_v2_1",
]

if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
