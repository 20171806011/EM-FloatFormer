"""Deterministic builder for `research/stage22_r2_audit/SPLIT_REGISTRY_V2.json`.

Preserves all 35 legacy Stage 15-22 splits verbatim (verifying the frozen
`research/stage22_evidence/SPLIT_REGISTRY.json` SHA-256 lock) without ever
reading `blind64` data or private escrow keys, and registers the four new
cryptographically disjoint Round-2 splits/reservations:
  1. `stage22_1bt_pub128` (`n=128` primary + `ctrl_n=128` control roots)
  2. `stage22_r2_atomic_confirm128` (`32`/class x 4 classes = `128`, 8 balanced parity/loc strata)
  3. `a_s2_val64` (`n=64` blind WSD branch-selection split disjoint from `dev_gate64` & `blind64`)
  4. `stage22_blind128_v2` (policy reservation ONLY: `MINT_ONLY_IF_V2_SUPERSEDES_V1`, unminted)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_r2_audit"

from . import (
    LEGACY_EXPECTED_SPLIT_COUNT,
    LEGACY_SPLIT_REGISTRY_RELPATH,
    LEGACY_SPLIT_REGISTRY_SHA256,
    S22_R2_AUDIT_SPEC_ID,
    V2_1BT_SHARED_BASE_SPLIT,
    V2_AS2_VAL64_DOMAIN_PREFIX,
    V2_BLIND128_POLICY_PREFIX,
    V2_CONFIRM128_DOMAIN_PREFIX,
    V2_PUB128_DOMAIN_PREFIX,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUT_PATH = Path(__file__).resolve().parent / "SPLIT_REGISTRY_V2.json"

CONFIRM128_CLASSES: tuple[str, ...] = (
    "SIGN",
    "AXIS_IM_PURE",
    "PHASE_IM_PURE",
    "JUMP_LOC",
)
CONFIRM128_PARITIES: tuple[str, ...] = ("P0_U_LT_V", "P1_U_GT_V")
CONFIRM128_LOC_BINS: tuple[str, ...] = ("L0", "L1", "L2", "L3")
AS2_VAL64_FLOWS: tuple[str, ...] = ("B1", "B_ABST", "B2-jump", "B2-comp")
AS2_VAL64_OP_TYPES: tuple[str, ...] = ("T1", "T2", "T1_AND_T2")

LEGACY_CANONICAL_STATE_OVERRIDES: dict[str, str] = {
    "stage22_blind64": "SEALED_UNTOUCHED",
    "stage22_atomic_confirm32": "SPENT",
}


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_finite_json(obj: Any, context: str = "json") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise ValueError(f"Non-string JSON key in {context}: {k!r}")
            check_finite_json(v, f"{context}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            check_finite_json(v, f"{context}[{i}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float in {context}: {obj!r}")


def write_json_lf(path: Path, obj: Any) -> str:
    check_finite_json(obj, path.name)
    text = json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    data = text.encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return sha256_hex(data)


def derive_root_id(prefix: str, tag: str, index: int, short_label: str) -> str:
    """Derive a collision-resistant deterministic root ID from SHA-256."""
    if "\n" in prefix or "|" in prefix or "\n" in tag or "|" in tag:
        raise ValueError("Delimiter forbidden in root ID derivation inputs")
    if index < 0:
        raise ValueError(f"index must be >= 0, got {index}")
    digest = sha256_hex(f"{prefix}|{tag}|r{index:06d}".encode("utf-8"))[:16]
    return f"{short_label}_{digest}"


def compute_manifest_sha256(root_ids: list[str]) -> str:
    return sha256_hex(canonical_json_bytes(sorted(root_ids)))


def build_stage22_1bt_pub128_entry() -> dict[str, Any]:
    primary_ids = [
        derive_root_id(V2_PUB128_DOMAIN_PREFIX, "primary", i, "s22r2_1bt_pub128")
        for i in range(128)
    ]
    ctrl_ids = [
        derive_root_id(V2_PUB128_DOMAIN_PREFIX, "ctrl", i, "s22r2_1bt_ctrl128")
        for i in range(128)
    ]
    ctrl_records = [
        {
            "control_panel_pairing": "POWER_68_AND_NULL_68",
            "index": i,
            "paired_primary_root_id": primary_ids[i],
            "root_id": ctrl_ids[i],
        }
        for i in range(128)
    ]
    return {
        "base_split": V2_1BT_SHARED_BASE_SPLIT,
        "canonical_state": "REGISTERED_PENDING_EVAL",
        "ctrl_manifest_sha256": compute_manifest_sha256(ctrl_ids),
        "ctrl_n": 128,
        "ctrl_one_sided_95_cp_ub_at_zero": 0.023134,
        "ctrl_records": ctrl_records,
        "ctrl_root_ids": ctrl_ids,
        "domain_prefix": V2_PUB128_DOMAIN_PREFIX,
        "holm_family": {
            "delta_min_root": 0.20,
            "delta_ni_clean": -0.05,
            "endpoints": ["B2_NONDEG64", "B2_COMP"],
            "fwer_alpha_one_sided": 0.05,
            "k": 2,
            "worst_rank_alpha_one_sided": 0.025,
        },
        "is_blind": False,
        "lifecycle_status": "REGISTERED_PENDING",
        "manifest_sha256": compute_manifest_sha256(primary_ids),
        "n_units": 128,
        "notes": (
            "Primary high-power public 1B-T paired evaluation split shared identically "
            "across (g=0,10dB), (g=4,5dB), and (g=4,0dB) with full ctrl_n=128 control "
            "coverage (0/128 -> 2.31% 1s-95% CP UB). Strictly disjoint from dev_gate64 "
            "and sealed blind64."
        ),
        "reusable_in_stage22_confirmatory": False,
        "role": "ROUND2_HIGH_POWER_PUBLIC_1BT",
        "root_ids": primary_ids,
        "shared_conditions": [
            {"g_rad": 0.0, "snr_db": 10.0},
            {"g_rad": 4.0, "snr_db": 5.0},
            {"g_rad": 4.0, "snr_db": 0.0},
        ],
        "split_id": "stage22_1bt_pub128",
        "stage": "Stage 22B Round-2",
        "unit": "independent_paired_roots_plus_128_controls",
    }


def build_stage22_r2_atomic_confirm128_entry() -> dict[str, Any]:
    root_ids: list[str] = []
    records: list[dict[str, Any]] = []
    stratum_counts: dict[str, int] = {}
    idx = 0
    for cls in CONFIRM128_CLASSES:
        for p_idx, parity_tag in enumerate(CONFIRM128_PARITIES):
            stratum_id = f"{cls}:{parity_tag}"
            stratum_counts[stratum_id] = 0
            for rep in range(16):
                loc_bin = CONFIRM128_LOC_BINS[rep % 4]
                k_mod2 = (rep // 4) % 2
                option_rot = rep % 4
                tag = f"class={cls};stratum={stratum_id};loc={loc_bin};k2={k_mod2};opt={option_rot}"
                rid = derive_root_id(V2_CONFIRM128_DOMAIN_PREFIX, tag, idx, "s22r2_c128")
                root_ids.append(rid)
                records.append(
                    {
                        "class_name": cls,
                        "index": idx,
                        "k_mod2": k_mod2,
                        "loc_bin": loc_bin,
                        "option_rot": option_rot,
                        "parity_bin": p_idx,
                        "parity_tag": parity_tag,
                        "root_id": rid,
                        "stratum_id": stratum_id,
                    }
                )
                stratum_counts[stratum_id] += 1
                idx += 1
    return {
        "canonical_state": "REGISTERED_PENDING_EVAL",
        "class_counts": {cls: 32 for cls in CONFIRM128_CLASSES},
        "classes": list(CONFIRM128_CLASSES),
        "domain_prefix": V2_CONFIRM128_DOMAIN_PREFIX,
        "is_blind": False,
        "lifecycle_status": "REGISTERED_PENDING",
        "loc_bin_counts": {lb: 32 for lb in CONFIRM128_LOC_BINS},
        "manifest_sha256": compute_manifest_sha256(root_ids),
        "n_strata": len(stratum_counts),
        "n_units": 128,
        "notes": (
            "Fresh Round-2 Track 1C confirmatory split (32/class x 4 classes = 128, "
            "8 balanced parity/loc strata x 16 roots each, k_mod2 and option_rot "
            "balanced within every stratum). Replaces spent stage22_atomic_confirm32."
        ),
        "parity_counts": {p: 64 for p in CONFIRM128_PARITIES},
        "replaces_spent_split": "stage22_atomic_confirm32",
        "reusable_in_stage22_confirmatory": True,
        "role": "ROUND2_TRACK1C_CONFIRMATORY",
        "root_ids": root_ids,
        "root_records": records,
        "shuffle_protocol": "K16_stratified_net0_mod2_balanced",
        "split_id": "stage22_r2_atomic_confirm128",
        "stage": "Stage 22C Round-2",
        "stratum_counts": stratum_counts,
        "unit": "paired_atomic_roots_4x32_8strata",
    }


def build_a_s2_val64_entry() -> dict[str, Any]:
    root_ids: list[str] = []
    records: list[dict[str, Any]] = []
    idx = 0
    for flow in AS2_VAL64_FLOWS:
        for rep in range(16):
            op_type = AS2_VAL64_OP_TYPES[rep % 3] if flow == "B2-comp" else "NONE"
            tag = f"flow={flow};op={op_type}"
            rid = derive_root_id(V2_AS2_VAL64_DOMAIN_PREFIX, tag, idx, "s22r2_as2v64")
            root_ids.append(rid)
            records.append(
                {
                    "flow": flow,
                    "index": idx,
                    "op_type": op_type,
                    "root_id": rid,
                }
            )
            idx += 1
    return {
        "canonical_state": "REGISTERED_PENDING_EVAL",
        "disjoint_from": [
            "stage22_dev_gate64",
            "stage22_blind64",
            "stage22_a_s1_val40",
            "stage22_d0r_fit16",
            "stage22_b2_nondeg64",
            "stage22_cf64",
        ],
        "domain_prefix": V2_AS2_VAL64_DOMAIN_PREFIX,
        "flow_counts": {flow: 16 for flow in AS2_VAL64_FLOWS},
        "is_blind": False,
        "lifecycle_status": "REGISTERED_PENDING",
        "manifest_sha256": compute_manifest_sha256(root_ids),
        "n_units": 64,
        "notes": (
            "Blind WSD branch-selection split (S=204/307/410 -> T=256/384/512) used "
            "exclusively to select the A-S2 checkpoint before one-shot evaluation on "
            "dev_gate64. Strictly disjoint from dev_gate64 and sealed blind64."
        ),
        "reusable_in_stage22_confirmatory": False,
        "role": "ROUND2_WSD_BRANCH_SELECTION_VAL",
        "root_ids": root_ids,
        "root_records": records,
        "split_id": "a_s2_val64",
        "stage": "Stage 22A Round-2",
        "unit": "independent_wsd_selection_roots_4x16",
    }


def build_stage22_blind128_v2_policy_entry() -> dict[str, Any]:
    return {
        "canonical_state": "MINT_ONLY_IF_V2_SUPERSEDES_V1",
        "disjoint_from": ["stage22_blind64", "stage22_1bt_pub128", "stage22_dev_gate64", "a_s2_val64"],
        "domain_prefix": V2_BLIND128_POLICY_PREFIX,
        "forbidden_legacy_prefixes": ["EMFF_STAGE22_V1"],
        "is_blind": True,
        "lifecycle_status": "RESERVED_POLICY_ONLY_NOT_MINTED",
        "manifest_sha256": None,
        "mint_policy": {
            "allow_v1_blind64_reuse": False,
            "allow_v1_escrow_key_reuse": False,
            "delta_ni_clean": -0.05,
            "one_sided_95_cp_ub_at_zero": 0.023134,
            "required_prereqs": [
                "P0-1_poison_pill_8_of_8",
                "P0-2_eval_1bt_v2_and_glrt_gate",
                "P0-3_lean_unwrap_cloud_ci_green",
                "Dot2API_58_joint_signoff",
            ],
            "trigger": "MINT_ONLY_IF_V2_CODEC_OR_SUFFIX_CANON_SUPERSEDES_V1",
        },
        "minted": False,
        "n_units": 128,
        "notes": (
            "Policy reservation ONLY. Do NOT mint roots or escrow keys unless a V2 "
            "codec/architecture (e.g., colon209/dense155 + EMFF-S22A-SUFFIX-CANON-v1) "
            "formally supersedes V1. Strictly disjoint from untouched V1 stage22_blind64."
        ),
        "reusable_in_stage22_confirmatory": True,
        "role": "RESERVED_BLIND_V2_POLICY_ONLY",
        "root_ids": [],
        "split_id": "stage22_blind128_v2",
        "stage": "Stage 22/23 V2 Reservation",
        "unit": "independent_sealed_roots_reserved_not_minted",
    }


def load_legacy_registry(repo_root: Path = REPO_ROOT) -> tuple[dict[str, Any], str]:
    path = repo_root / LEGACY_SPLIT_REGISTRY_RELPATH
    raw = path.read_bytes()
    actual_sha = sha256_hex(raw)
    if actual_sha != LEGACY_SPLIT_REGISTRY_SHA256:
        raise ValueError(
            f"Legacy SPLIT_REGISTRY.json SHA-256 mismatch: expected "
            f"{LEGACY_SPLIT_REGISTRY_SHA256}, got {actual_sha}"
        )
    data = json.loads(raw.decode("utf-8"))
    if data.get("split_count") != LEGACY_EXPECTED_SPLIT_COUNT or len(data.get("splits", [])) != LEGACY_EXPECTED_SPLIT_COUNT:
        raise ValueError(
            f"Unexpected legacy split count: split_count={data.get('split_count')}, "
            f"len={len(data.get('splits', []))}"
        )
    return data, actual_sha


def build_registry_v2(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    legacy_data, legacy_sha = load_legacy_registry(repo_root)
    preserved_legacy: list[dict[str, Any]] = []
    for entry in legacy_data["splits"]:
        sid = str(entry["split_id"])
        rec = dict(entry)
        rec["legacy_entry_sha256"] = sha256_hex(canonical_json_bytes(entry))
        rec["legacy_lifecycle_status"] = entry["lifecycle_status"]
        rec["canonical_state"] = LEGACY_CANONICAL_STATE_OVERRIDES.get(sid, str(entry["lifecycle_status"]))
        rec["registry_origin"] = "LEGACY_V1_FROZEN"
        preserved_legacy.append(rec)

    new_splits = [
        build_stage22_1bt_pub128_entry(),
        build_stage22_r2_atomic_confirm128_entry(),
        build_a_s2_val64_entry(),
        build_stage22_blind128_v2_policy_entry(),
    ]
    for rec in new_splits:
        rec["registry_origin"] = "NEW_V2_ROUND2"

    return {
        "audit_spec_id": S22_R2_AUDIT_SPEC_ID,
        "blind64_mde_banner": {
            "n_units": 64,
            "one_sided_95_cp_ub_at_zero": 0.045724,
            "delta_ni_clean": -0.08,
            "power_80pct_min_delta_p01_0p00": 0.15,
            "power_80pct_min_delta_p01_0p02": 0.20,
            "status": "SEALED_UNTOUCHED",
        },
        "governance_rules": list(legacy_data["governance_rules"])
        + [
            "Legacy research/stage22_evidence/SPLIT_REGISTRY.json is strictly immutable and hash-locked.",
            "stage22_blind64 remains SEALED_UNTOUCHED for one-shot V1 confirmation only.",
            "stage22_atomic_confirm32 is permanently SPENT and replaced by stage22_r2_atomic_confirm128.",
            "stage22_1bt_pub128 shares one constant base_split (s22_1bt_pub128_v1) across all (g, SNR) cells with ctrl_n=128.",
            "a_s2_val64 is strictly disjoint from dev_gate64 and blind64 and used solely for blind WSD branch selection.",
            "stage22_blind128_v2 is a policy reservation only (MINT_ONLY_IF_V2_SUPERSEDES_V1) and may never reuse V1 blind64 keys or roots.",
        ],
        "legacy_base_commit": legacy_data["base_commit"],
        "legacy_split_count": len(preserved_legacy),
        "legacy_split_registry_relpath": LEGACY_SPLIT_REGISTRY_RELPATH,
        "legacy_split_registry_sha256": legacy_sha,
        "legacy_splits": preserved_legacy,
        "new_split_count": len(new_splits),
        "new_splits": new_splits,
        "schema_version": "stage22_split_registry_v2",
        "total_split_count": len(preserved_legacy) + len(new_splits),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build Stage 22 R2 Disjoint Split Registry v2.")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT_PATH)
    parser.add_argument("--write", action="store_true", help="Write SPLIT_REGISTRY_V2.json.")
    parser.add_argument("--check", action="store_true", help="Verify existing file matches deterministic build.")
    args = parser.parse_args(argv)

    registry = build_registry_v2(REPO_ROOT)
    expected_bytes = (
        json.dumps(registry, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    ).encode("utf-8")

    if args.check:
        if not args.out.exists():
            print(f"MISSING: {args.out}", file=sys.stderr)
            return 1
        actual_bytes = args.out.read_bytes()
        if actual_bytes != expected_bytes:
            print(f"MISMATCH: {args.out} differs from deterministic rebuild", file=sys.stderr)
            return 1
        print(f"OK: {args.out.name} matches deterministic rebuild ({sha256_hex(actual_bytes)})")
        return 0

    if args.write:
        digest = write_json_lf(args.out, registry)
        print(f"WROTE: {args.out.name} sha256={digest} splits={registry['total_split_count']}")
        return 0

    parser.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
