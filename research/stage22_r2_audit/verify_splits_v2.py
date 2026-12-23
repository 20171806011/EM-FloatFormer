"""Fail-closed verifier for `research/stage22_r2_audit/SPLIT_REGISTRY_V2.json`.

Checks:
1. Frozen legacy `research/stage22_evidence/SPLIT_REGISTRY.json` SHA-256 lock and
   verbatim preservation of all 35 legacy entries (including `legacy_entry_sha256`).
2. Canonical locked legacy states: `stage22_blind64 == SEALED_UNTOUCHED` (untouched)
   and `stage22_atomic_confirm32 == SPENT` (`reusable_in_stage22_confirmatory == False`).
3. Domain-prefix disjointness across ALL legacy and new splits (including no reuse
   of `EMFF_STAGE22_V1` by `stage22_blind128_v2`).
4. Exact cryptographic re-derivation of every root ID and `manifest_sha256` in
   `stage22_1bt_pub128`, `stage22_r2_atomic_confirm128`, and `a_s2_val64`, plus
   exact stratum/class/parity/loc balance checks.
5. `stage22_blind128_v2` remains strictly unminted policy reservation only
   (`MINT_ONLY_IF_V2_SUPERSEDES_V1`, `minted == False`, `root_ids == []`).
6. Zero pairwise root-ID overlap across ALL dev, val, pub, confirm, ctrl, and
   blind namespace sets (never opening `blind64` data or private escrow keys).
"""
from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_r2_audit"

from . import (
    LEGACY_EXPECTED_SPLIT_COUNT,
    LEGACY_SPLIT_REGISTRY_SHA256,
    V2_1BT_SHARED_BASE_SPLIT,
    V2_AS2_VAL64_DOMAIN_PREFIX,
    V2_BLIND128_POLICY_PREFIX,
    V2_CONFIRM128_DOMAIN_PREFIX,
    V2_PUB128_DOMAIN_PREFIX,
)
from .build_split_registry_v2 import (
    AS2_VAL64_FLOWS,
    AS2_VAL64_OP_TYPES,
    CONFIRM128_CLASSES,
    CONFIRM128_LOC_BINS,
    CONFIRM128_PARITIES,
    REPO_ROOT,
    canonical_json_bytes,
    check_finite_json,
    compute_manifest_sha256,
    derive_root_id,
    load_legacy_registry,
    sha256_hex,
)

DEFAULT_REGISTRY_V2_PATH = Path(__file__).resolve().parent / "SPLIT_REGISTRY_V2.json"


class SplitRegistryVerificationError(AssertionError):
    """Raised on any split registry integrity, overlap, or policy violation."""


def _materialize_legacy_namespace_ids(legacy_entry: Mapping[str, Any]) -> list[str]:
    """Build synthetic namespace reservation tokens for legacy splits (zero blind64 access)."""
    sid = str(legacy_entry["split_id"])
    prefix = str(legacy_entry["domain_prefix"])
    n_units = legacy_entry.get("n_units")
    # Never generate blind64 secret roots; only reserve deterministic public namespace tags.
    cap = 0 if legacy_entry.get("is_blind") else min(int(n_units or 0), 256)
    ids = [f"LEGACY_NS|{prefix}|{sid}"]
    if not legacy_entry.get("is_blind"):
        # Also include legacy Stage 22A/22C style deterministic tag keys for collision testing.
        for i in range(cap):
            ids.append(f"{prefix}|{sid}|r{i:06d}")
    return ids


def verify_no_pairwise_overlap(split_id_map: Mapping[str, Sequence[str]]) -> dict[str, Any]:
    """Assert within-split uniqueness and zero pairwise root-ID overlap across ALL splits."""
    sets: dict[str, frozenset[str]] = {}
    for split_name, raw_ids in split_id_map.items():
        seen: set[str] = set()
        dups: list[str] = []
        for rid in raw_ids:
            if not isinstance(rid, str) or not rid:
                raise SplitRegistryVerificationError(f"Invalid empty/non-str root_id in {split_name}: {rid!r}")
            if rid in seen:
                dups.append(rid)
            seen.add(rid)
        if dups:
            raise SplitRegistryVerificationError(
                f"Duplicate root_ids within split {split_name!r}: {dups[:5]}"
            )
        sets[split_name] = frozenset(seen)

    pair_checks = 0
    for name_a, name_b in itertools.combinations(sorted(sets.keys()), 2):
        pair_checks += 1
        overlap = sets[name_a] & sets[name_b]
        if overlap:
            sample = sorted(overlap)[:5]
            raise SplitRegistryVerificationError(
                f"Root-ID overlap detected between {name_a!r} and {name_b!r}: "
                f"count={len(overlap)}, sample={sample}"
            )
    return {
        "n_splits_checked": len(sets),
        "n_pairwise_checks": pair_checks,
        "total_unique_ids": sum(len(v) for v in sets.values()),
        "overlap_count": 0,
    }


def verify_split_registry_v2(
    registry_v2: Mapping[str, Any],
    *,
    repo_root: Path = REPO_ROOT,
) -> dict[str, Any]:
    """Run all fail-closed checks on `SPLIT_REGISTRY_V2.json`."""
    check_finite_json(registry_v2, "SPLIT_REGISTRY_V2")

    if registry_v2.get("schema_version") != "stage22_split_registry_v2":
        raise SplitRegistryVerificationError(
            f"Unexpected schema_version: {registry_v2.get('schema_version')!r}"
        )

    # 1. Verify frozen legacy file hash and verbatim preservation
    legacy_disk, legacy_sha = load_legacy_registry(repo_root)
    if registry_v2.get("legacy_split_registry_sha256") != LEGACY_SPLIT_REGISTRY_SHA256:
        raise SplitRegistryVerificationError("Locked legacy SHA-256 constant mismatch")
    if legacy_sha != registry_v2.get("legacy_split_registry_sha256"):
        raise SplitRegistryVerificationError("Disk legacy registry SHA-256 mismatch")

    legacy_list = registry_v2.get("legacy_splits")
    if not isinstance(legacy_list, list) or len(legacy_list) != LEGACY_EXPECTED_SPLIT_COUNT:
        raise SplitRegistryVerificationError(
            f"Expected {LEGACY_EXPECTED_SPLIT_COUNT} legacy splits, got "
            f"{len(legacy_list) if isinstance(legacy_list, list) else type(legacy_list)}"
        )

    disk_by_id = {e["split_id"]: e for e in legacy_disk["splits"]}
    legacy_by_id: dict[str, Mapping[str, Any]] = {}
    legacy_prefixes: set[str] = set()
    split_id_map: dict[str, list[str]] = {}

    for rec in legacy_list:
        sid = str(rec.get("split_id", ""))
        if sid not in disk_by_id:
            raise SplitRegistryVerificationError(f"Unknown legacy split_id: {sid!r}")
        if sid in legacy_by_id:
            raise SplitRegistryVerificationError(f"Duplicate legacy split_id: {sid!r}")
        orig = disk_by_id[sid]
        expected_entry_sha = sha256_hex(canonical_json_bytes(orig))
        if rec.get("legacy_entry_sha256") != expected_entry_sha:
            raise SplitRegistryVerificationError(f"Legacy entry hash tampered for {sid!r}")
        for key in ("domain_prefix", "lifecycle_status", "n_units", "is_blind", "role", "stage", "reusable_in_stage22_confirmatory"):
            if rec.get(key) != orig.get(key):
                raise SplitRegistryVerificationError(
                    f"Legacy field mismatch for {sid!r}.{key}: {rec.get(key)!r} != {orig.get(key)!r}"
                )
        legacy_by_id[sid] = rec
        legacy_prefixes.add(str(orig["domain_prefix"]))
        split_id_map[f"legacy::{sid}"] = _materialize_legacy_namespace_ids(orig)

    # 2. Check critical legacy canonical states
    blind64 = legacy_by_id["stage22_blind64"]
    if blind64.get("canonical_state") != "SEALED_UNTOUCHED" or blind64.get("lifecycle_status") != "SEALED_PENDING":
        raise SplitRegistryVerificationError(
            f"stage22_blind64 state violated: {blind64.get('canonical_state')!r} / {blind64.get('lifecycle_status')!r}"
        )
    if not blind64.get("is_blind") or not blind64.get("reusable_in_stage22_confirmatory"):
        raise SplitRegistryVerificationError("stage22_blind64 blind/reusable flags violated")

    confirm32 = legacy_by_id["stage22_atomic_confirm32"]
    if confirm32.get("canonical_state") != "SPENT" or confirm32.get("reusable_in_stage22_confirmatory") is not False:
        raise SplitRegistryVerificationError("stage22_atomic_confirm32 must be permanently SPENT and non-reusable")

    # 3. Validate new V2 splits & domain prefix disjointness
    new_list = registry_v2.get("new_splits")
    if not isinstance(new_list, list) or len(new_list) != 4:
        raise SplitRegistryVerificationError(f"Expected exactly 4 new splits, got {len(new_list) if isinstance(new_list, list) else type(new_list)}")
    if registry_v2.get("total_split_count") != len(legacy_list) + len(new_list):
        raise SplitRegistryVerificationError("total_split_count mismatch")

    new_by_id: dict[str, Mapping[str, Any]] = {}
    new_prefixes: set[str] = set()
    for rec in new_list:
        sid = str(rec.get("split_id", ""))
        prefix = str(rec.get("domain_prefix", ""))
        if sid in new_by_id or sid in legacy_by_id:
            raise SplitRegistryVerificationError(f"Duplicate or colliding split_id: {sid!r}")
        if not prefix or prefix in legacy_prefixes or prefix in new_prefixes:
            raise SplitRegistryVerificationError(f"Non-disjoint domain_prefix for {sid!r}: {prefix!r}")
        new_by_id[sid] = rec
        new_prefixes.add(prefix)

    required_new_ids = {
        "stage22_1bt_pub128",
        "stage22_r2_atomic_confirm128",
        "a_s2_val64",
        "stage22_blind128_v2",
    }
    if set(new_by_id.keys()) != required_new_ids:
        raise SplitRegistryVerificationError(
            f"Missing/extra new splits: got {sorted(new_by_id.keys())}, expected {sorted(required_new_ids)}"
        )

    # 4a. stage22_1bt_pub128
    pub128 = new_by_id["stage22_1bt_pub128"]
    if pub128.get("domain_prefix") != V2_PUB128_DOMAIN_PREFIX:
        raise SplitRegistryVerificationError("stage22_1bt_pub128 domain_prefix mismatch")
    if pub128.get("base_split") != V2_1BT_SHARED_BASE_SPLIT:
        raise SplitRegistryVerificationError("stage22_1bt_pub128 base_split mismatch")
    if pub128.get("n_units") != 128 or pub128.get("ctrl_n") != 128:
        raise SplitRegistryVerificationError("stage22_1bt_pub128 must have n_units=128 and ctrl_n=128")
    exp_pub_ids = [derive_root_id(V2_PUB128_DOMAIN_PREFIX, "primary", i, "s22r2_1bt_pub128") for i in range(128)]
    exp_ctrl_ids = [derive_root_id(V2_PUB128_DOMAIN_PREFIX, "ctrl", i, "s22r2_1bt_ctrl128") for i in range(128)]
    if pub128.get("root_ids") != exp_pub_ids:
        raise SplitRegistryVerificationError("stage22_1bt_pub128 root_ids failed deterministic re-derivation")
    if pub128.get("ctrl_root_ids") != exp_ctrl_ids:
        raise SplitRegistryVerificationError("stage22_1bt_pub128 ctrl_root_ids failed deterministic re-derivation")
    if pub128.get("manifest_sha256") != compute_manifest_sha256(exp_pub_ids):
        raise SplitRegistryVerificationError("stage22_1bt_pub128 manifest_sha256 mismatch")
    if pub128.get("ctrl_manifest_sha256") != compute_manifest_sha256(exp_ctrl_ids):
        raise SplitRegistryVerificationError("stage22_1bt_pub128 ctrl_manifest_sha256 mismatch")
    split_id_map["v2::stage22_1bt_pub128"] = list(pub128["root_ids"])
    split_id_map["v2::stage22_1bt_pub128_ctrl"] = list(pub128["ctrl_root_ids"])

    # 4b. stage22_r2_atomic_confirm128
    c128 = new_by_id["stage22_r2_atomic_confirm128"]
    if c128.get("domain_prefix") != V2_CONFIRM128_DOMAIN_PREFIX:
        raise SplitRegistryVerificationError("stage22_r2_atomic_confirm128 domain_prefix mismatch")
    if c128.get("n_units") != 128 or c128.get("n_strata") != 8:
        raise SplitRegistryVerificationError("stage22_r2_atomic_confirm128 must have n_units=128 and n_strata=8")
    exp_c128_ids: list[str] = []
    class_counts = {c: 0 for c in CONFIRM128_CLASSES}
    stratum_counts: dict[str, int] = {}
    parity_counts = {p: 0 for p in CONFIRM128_PARITIES}
    loc_counts = {lb: 0 for lb in CONFIRM128_LOC_BINS}
    idx = 0
    for cls in CONFIRM128_CLASSES:
        for parity_tag in CONFIRM128_PARITIES:
            stratum_id = f"{cls}:{parity_tag}"
            stratum_counts[stratum_id] = 0
            for rep in range(16):
                loc_bin = CONFIRM128_LOC_BINS[rep % 4]
                k_mod2 = (rep // 4) % 2
                option_rot = rep % 4
                tag = f"class={cls};stratum={stratum_id};loc={loc_bin};k2={k_mod2};opt={option_rot}"
                exp_c128_ids.append(derive_root_id(V2_CONFIRM128_DOMAIN_PREFIX, tag, idx, "s22r2_c128"))
                class_counts[cls] += 1
                stratum_counts[stratum_id] += 1
                parity_counts[parity_tag] += 1
                loc_counts[loc_bin] += 1
                idx += 1
    if c128.get("root_ids") != exp_c128_ids:
        raise SplitRegistryVerificationError("stage22_r2_atomic_confirm128 root_ids failed re-derivation")
    if c128.get("manifest_sha256") != compute_manifest_sha256(exp_c128_ids):
        raise SplitRegistryVerificationError("stage22_r2_atomic_confirm128 manifest_sha256 mismatch")
    if c128.get("class_counts") != class_counts or any(v != 32 for v in class_counts.values()):
        raise SplitRegistryVerificationError("stage22_r2_atomic_confirm128 class balance violated")
    if c128.get("stratum_counts") != stratum_counts or len(stratum_counts) != 8 or any(v != 16 for v in stratum_counts.values()):
        raise SplitRegistryVerificationError("stage22_r2_atomic_confirm128 8-stratum balance violated")
    if c128.get("parity_counts") != parity_counts or any(v != 64 for v in parity_counts.values()):
        raise SplitRegistryVerificationError("stage22_r2_atomic_confirm128 parity balance violated")
    if c128.get("loc_bin_counts") != loc_counts or any(v != 32 for v in loc_counts.values()):
        raise SplitRegistryVerificationError("stage22_r2_atomic_confirm128 loc_bin balance violated")
    split_id_map["v2::stage22_r2_atomic_confirm128"] = list(c128["root_ids"])

    # 4c. a_s2_val64
    val64 = new_by_id["a_s2_val64"]
    if val64.get("domain_prefix") != V2_AS2_VAL64_DOMAIN_PREFIX:
        raise SplitRegistryVerificationError("a_s2_val64 domain_prefix mismatch")
    if val64.get("n_units") != 64:
        raise SplitRegistryVerificationError("a_s2_val64 must have n_units=64")
    exp_val64_ids: list[str] = []
    idx = 0
    for flow in AS2_VAL64_FLOWS:
        for rep in range(16):
            op_type = AS2_VAL64_OP_TYPES[rep % 3] if flow == "B2-comp" else "NONE"
            exp_val64_ids.append(derive_root_id(V2_AS2_VAL64_DOMAIN_PREFIX, f"flow={flow};op={op_type}", idx, "s22r2_as2v64"))
            idx += 1
    if val64.get("root_ids") != exp_val64_ids:
        raise SplitRegistryVerificationError("a_s2_val64 root_ids failed re-derivation")
    if val64.get("manifest_sha256") != compute_manifest_sha256(exp_val64_ids):
        raise SplitRegistryVerificationError("a_s2_val64 manifest_sha256 mismatch")
    if val64.get("flow_counts") != {f: 16 for f in AS2_VAL64_FLOWS}:
        raise SplitRegistryVerificationError("a_s2_val64 flow balance violated")
    split_id_map["v2::a_s2_val64"] = list(val64["root_ids"])

    # 5. stage22_blind128_v2 policy reservation ONLY
    b128 = new_by_id["stage22_blind128_v2"]
    if b128.get("domain_prefix") != V2_BLIND128_POLICY_PREFIX:
        raise SplitRegistryVerificationError("stage22_blind128_v2 domain_prefix mismatch")
    if b128.get("canonical_state") != "MINT_ONLY_IF_V2_SUPERSEDES_V1":
        raise SplitRegistryVerificationError("stage22_blind128_v2 canonical_state violated")
    if b128.get("minted") is not False or b128.get("root_ids") != [] or b128.get("manifest_sha256") is not None:
        raise SplitRegistryVerificationError("stage22_blind128_v2 must remain strictly unminted policy reservation only")
    if b128.get("domain_prefix") == blind64.get("domain_prefix"):
        raise SplitRegistryVerificationError("stage22_blind128_v2 must never share V1 blind64 domain prefix")
    mint_policy = b128.get("mint_policy", {})
    if mint_policy.get("allow_v1_blind64_reuse") is not False or mint_policy.get("allow_v1_escrow_key_reuse") is not False:
        raise SplitRegistryVerificationError("stage22_blind128_v2 must prohibit V1 blind64/escrow reuse")
    split_id_map["v2::stage22_blind128_v2_policy_ns"] = [f"RESERVED_NS|{V2_BLIND128_POLICY_PREFIX}|stage22_blind128_v2"]

    # 6. Zero pairwise root-ID overlap across ALL splits
    overlap_report = verify_no_pairwise_overlap(split_id_map)

    return {
        "passed": True,
        "legacy_split_count": len(legacy_list),
        "new_split_count": len(new_list),
        "legacy_sha256": legacy_sha,
        "blind64_state": blind64["canonical_state"],
        "confirm32_state": confirm32["canonical_state"],
        "blind128_v2_state": b128["canonical_state"],
        "blind128_v2_minted": b128["minted"],
        "overlap_report": overlap_report,
    }


def verify_external_roots_disjoint_from_registry_v2(
    external_root_groups: dict[str, list[str]],
    registry_path: Path = DEFAULT_REGISTRY_V2_PATH,
) -> dict[str, Any]:
    """Verify external dev/train splits (e.g., `A-S2-v2.1`) have ZERO overlap with ALL `SPLIT_REGISTRY_V2.json` splits.

    Read-only audit: leaves `stage22_blind64` untouched and asserts `stage22_blind128_v2` stays unminted.
    """
    raw_bytes = registry_path.read_bytes()
    if b"\r" in raw_bytes or raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise SplitRegistryVerificationError(f"Non-LF or BOM detected in {registry_path.name}")
    reg = json.loads(raw_bytes.decode("utf-8"))
    check_finite_json(reg, registry_path.name)
    base_report = verify_split_registry_v2(reg)

    split_id_map: dict[str, list[str]] = {}
    for entry in reg["legacy_splits"]:
        key = f"legacy::{entry['split_id']}"
        ids = entry.get("root_ids")
        if isinstance(ids, list) and ids:
            split_id_map[key] = [str(x) for x in ids]
        else:
            split_id_map[key] = [
                f"LEGACY_REF|{entry['domain_prefix']}|{entry['split_id']}|{entry.get('manifest_sha256') or 'UNHASHED'}"
            ]
    for entry in reg["new_splits"]:
        sid = str(entry["split_id"])
        ids = entry.get("root_ids")
        if isinstance(ids, list) and ids:
            split_id_map[f"v2::{sid}"] = [str(x) for x in ids]
        ctrl_ids = entry.get("ctrl_root_ids")
        if isinstance(ctrl_ids, list) and ctrl_ids:
            split_id_map[f"v2::{sid}_ctrl"] = [str(x) for x in ctrl_ids]
        if sid == "stage22_blind128_v2":
            if entry.get("minted") is not False:
                raise SplitRegistryVerificationError("stage22_blind128_v2 must remain unminted!")
            split_id_map["v2::stage22_blind128_v2_policy_ns"] = [
                f"RESERVED_NS|{entry['domain_prefix']}|stage22_blind128_v2"
            ]

    for gname, gids in sorted(external_root_groups.items()):
        if not gids:
            raise SplitRegistryVerificationError(f"External root group {gname!r} must be non-empty")
        split_id_map[f"external::{gname}"] = [str(x) for x in gids]

    overlap_report = verify_no_pairwise_overlap(split_id_map)
    return {
        "passed": True,
        "registry_verified": bool(base_report["passed"]),
        "blind128_v2_minted": bool(base_report["blind128_v2_minted"]),
        "external_groups_checked": sorted(external_root_groups.keys()),
        "overlap_report": overlap_report,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Stage 22 R2 Disjoint Split Registry v2.")
    parser.add_argument("--registry", type=Path, default=DEFAULT_REGISTRY_V2_PATH)
    args = parser.parse_args(argv)

    try:
        data = json.loads(args.registry.read_text(encoding="utf-8"))
        report = verify_split_registry_v2(data, repo_root=REPO_ROOT)
    except Exception as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1

    print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
