"""Deterministic generator for the Stage 22 canonical evidence ledger and audit manifests.

Reads archived repository JSONs (Stages 9A, 15, 16, 17, 18, 19, 20A/B, 20C, 21-O) and
statically parses all repository ``.lean`` files (strictly without invoking ``lean``,
``lake``, or ``elan``) to emit:
  - ``research/stage22_evidence/evidence.jsonl``
  - ``research/stage22_evidence/BASELINE_MANIFEST.json``
  - ``research/stage22_evidence/SPLIT_REGISTRY.json``
  - ``research/stage22_evidence/FORMAL_THEOREM_MAP.json``
  - ``research/stage22_evidence/SHA256SUMS`` (when ``--write-sha256sums`` is given)

All generated artifacts use pure LF line endings, UTF-8 without BOM, finite JSON numbers
only, and strictly repo-relative forward-slash paths.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
from fractions import Fraction
from pathlib import Path
from typing import Any

try:
    from research.stage22_evidence import (
        BASE_COMMIT,
        BASE_COMMIT_FULL,
        FROZEN_HOST_REPO,
        FROZEN_HOST_REV,
        FROZEN_HOST_REV_SHORT,
        REQUIRED_RECORD_FIELDS,
        SPEC_ID,
        VALID_STATUSES,
    )
except ImportError:  # pragma: no cover - direct script execution fallback
    import sys

    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from research.stage22_evidence import (
        BASE_COMMIT,
        BASE_COMMIT_FULL,
        FROZEN_HOST_REPO,
        FROZEN_HOST_REV,
        FROZEN_HOST_REV_SHORT,
        REQUIRED_RECORD_FIELDS,
        SPEC_ID,
        VALID_STATUSES,
    )


def sha256_file(path: Path) -> str:
    raw = path.read_bytes()
    if path.suffix.lower() not in {".png", ".npz", ".npy", ".pt", ".pth", ".pdf", ".gz"}:
        raw = raw.replace(b"\r\n", b"\n")
    return hashlib.sha256(raw).hexdigest()


def check_finite(obj: Any, context: str = "json") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_finite(v, f"{context}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            check_finite(v, f"{context}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float detected at {context}: {obj!r}")


def write_lf_utf8(path: Path, text: str) -> None:
    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    if not normalized.endswith("\n"):
        normalized += "\n"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(normalized.encode("utf-8"))


def dump_json_canonical(obj: Any) -> str:
    check_finite(obj)
    return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"


def dump_jsonl_canonical(records: list[dict[str, Any]]) -> str:
    lines: list[str] = []
    seen_ids: set[str] = set()
    for idx, rec in enumerate(records):
        missing = [f for f in REQUIRED_RECORD_FIELDS if f not in rec]
        extra = [k for k in rec if k not in REQUIRED_RECORD_FIELDS]
        if missing or extra:
            raise ValueError(f"Record {idx} schema mismatch: missing={missing}, extra={extra}")
        cid = rec["claim_id"]
        if cid in seen_ids:
            raise ValueError(f"Duplicate claim_id: {cid}")
        seen_ids.add(cid)
        if rec["status"] not in VALID_STATUSES:
            raise ValueError(f"Invalid status {rec['status']!r} for {cid}")
        check_finite(rec, f"record[{cid}]")
        ordered = {k: rec[k] for k in REQUIRED_RECORD_FIELDS}
        lines.append(json.dumps(ordered, ensure_ascii=False, allow_nan=False))
    return "\n".join(lines) + "\n"


def exact_pgf_stage20b_tail(k_obs: int = 9) -> dict[str, Any]:
    """Exact rational probability generating function for Stage 20B atomic_val (n=32).

    4 balanced classes x 8 independent paired roots each under independent uniform null:
      - SIGN (2-way paired): p = (1/2)^2 = 1/4
      - AXIS (3-way paired): p = (1/3)^2 = 1/9
      - PHASE (4-way paired): p = (1/4)^2 = 1/16
      - JUMP (5-way paired): p = (1/5)^2 = 1/25
    """
    probs = (
        [Fraction(1, 4)] * 8
        + [Fraction(1, 9)] * 8
        + [Fraction(1, 16)] * 8
        + [Fraction(1, 25)] * 8
    )
    dist: list[Fraction] = [Fraction(1)]
    for pr in probs:
        nxt = [Fraction(0)] * (len(dist) + 1)
        one_minus = Fraction(1) - pr
        for k, mass in enumerate(dist):
            nxt[k] += mass * one_minus
            nxt[k + 1] += mass * pr
        dist = nxt
    tail_frac = sum(dist[k_obs:], Fraction(0))
    null_mean_frac = sum(probs, Fraction(0))
    return {
        "k_obs": k_obs,
        "n_total": 32,
        "null_expected_fraction": f"{null_mean_frac.numerator}/{null_mean_frac.denominator}",
        "null_expected_float": float(null_mean_frac),
        "p_tail_fraction": f"{tail_frac.numerator}/{tail_frac.denominator}",
        "p_tail_float": float(tail_frac),
    }


def exact_two_sided_sign_test(k_pos: int, k_neg: int) -> Fraction:
    n = k_pos + k_neg
    k_min = min(k_pos, k_neg)
    tail = Fraction(0)
    for j in range(k_min + 1):
        tail += Fraction(math.comb(n, j), 1 << n)
    return min(Fraction(1), Fraction(2) * tail)


class RepoArchiveLoader:
    """Caches parsed JSON files and their exact SHA-256 digests."""

    def __init__(self, repo_root: Path) -> None:
        self.repo_root = repo_root.resolve()
        self._json_cache: dict[str, Any] = {}
        self._sha_cache: dict[str, str] = {}

    def sha256(self, rel_path: str) -> str:
        if rel_path not in self._sha_cache:
            path = self.repo_root / rel_path
            if not path.is_file():
                raise FileNotFoundError(f"Missing archived artifact: {rel_path}")
            self._sha_cache[rel_path] = sha256_file(path)
        return self._sha_cache[rel_path]

    def load_json(self, rel_path: str) -> Any:
        if rel_path not in self._json_cache:
            path = self.repo_root / rel_path
            raw = path.read_bytes().replace(b"\r\n", b"\n")
            self._sha_cache[rel_path] = hashlib.sha256(raw).hexdigest()
            self._json_cache[rel_path] = json.loads(raw.decode("utf-8"))
        return self._json_cache[rel_path]


def scan_formal_lean_files(repo_root: Path) -> dict[str, Any]:
    """Statically parse every `.lean` file in the repository (zero Lean invocation).

    Strips nested/flat block comments ``/- ... -/`` and line comments ``-- ...`` before
    counting top-level ``theorem`` and ``lemma`` declarations and checking for ``sorry``.
    """
    lean_paths = sorted(
        p for p in repo_root.rglob("*.lean") if p.is_file() and ".git" not in p.parts
    )

    workflow_map = [
        (
            "research/stage20_rcg_rnd/formal/",
            "stage20_21_locked_lv5",
            ".github/workflows/stage20-21-lean.yml",
            50237236911,
            "109ed6611a2f5e4f8b92e6f22915f7c0942e9285",
            "FORMAL_OK",
        ),
        (
            "research/stage19_routec_bcont/formal/",
            "stage19_20_em",
            ".github/workflows/stage19-em-lean.yml",
            50074071574,
            "b46171b4c2f72254ff0e89d78a652817f17ccca6",
            "FORMAL_OK",
        ),
        (
            "research/stage12_math/formal/",
            "stage12_math_c1_c5",
            ".github/workflows/stage12-math-lean.yml",
            47431585826,
            "f4a5ed8ccd600c6291027b78af9cf9ae9eb8e63a",
            "FORMAL_OK",
        ),
        (
            "research/stage10/formal/",
            "stage10_operator",
            ".github/workflows/stage10-lean-and-audit.yml",
            50266044723,
            BASE_COMMIT_FULL,
            "FORMAL_OK",
        ),
        (
            "research/stage14_open_signal/",
            "stage14_v2j_c_auxiliary",
            "historical_v2j_c_lean_packages",
            None,
            None,
            "ARCHIVED_STANDALONE_LEAN_PACKAGE",
        ),
        (
            "research/stage8_math_optimal/",
            "stage8_math_optimal",
            ".github/workflows/lean-and-audit.yml",
            46768239682,
            "9a5e05c5da2464c98fa47371024408b27bb398bc",
            "FORMAL_OK",
        ),
        (
            "research/stage9a/",
            "stage9a_shared_routing",
            ".github/workflows/lean-and-audit.yml",
            46768239682,
            "9a5e05c5da2464c98fa47371024408b27bb398bc",
            "FORMAL_OK",
        ),
        (
            "research/observation_to_operator/",
            "stage9_obs_to_operator",
            ".github/workflows/lean-and-audit.yml",
            46768239682,
            "9a5e05c5da2464c98fa47371024408b27bb398bc",
            "FORMAL_OK",
        ),
        (
            "research/m2_m3_exact_frontier/",
            "stage8_q1_q3_core",
            ".github/workflows/lean-and-audit.yml",
            46768239682,
            "9a5e05c5da2464c98fa47371024408b27bb398bc",
            "FORMAL_OK",
        ),
        (
            "research/one_bit_evidence_routing/",
            "stage8_q1_q3_core",
            ".github/workflows/lean-and-audit.yml",
            46768239682,
            "9a5e05c5da2464c98fa47371024408b27bb398bc",
            "FORMAL_OK",
        ),
        (
            "research/prefix_routing_dynamics/",
            "stage8_q1_q3_core",
            ".github/workflows/lean-and-audit.yml",
            46768239682,
            "9a5e05c5da2464c98fa47371024408b27bb398bc",
            "FORMAL_OK",
        ),
        (
            "research/u1_shared_evidence/",
            "stage8_q1_q3_core",
            ".github/workflows/lean-and-audit.yml",
            46768239682,
            "9a5e05c5da2464c98fa47371024408b27bb398bc",
            "FORMAL_OK",
        ),
    ]

    decl_re = re.compile(r"^\s*(?:private\s+|protected\s+)?(theorem|lemma)\s+([A-Za-z0-9_'\.]+)")
    sorry_re = re.compile(r"\bsorry\b")

    files_out: list[dict[str, Any]] = []
    stage_agg: dict[str, dict[str, Any]] = {}

    for path in lean_paths:
        rel = path.relative_to(repo_root).as_posix()
        raw = path.read_bytes().replace(b"\r\n", b"\n")
        text = raw.decode("utf-8")
        lines = text.splitlines()
        total_loc = len(lines)
        non_empty_loc = sum(1 for ln in lines if ln.strip())

        # Strip block comments (non-greedy) and line comments cleanly for declaration scanning.
        no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
        clean_lines = [re.sub(r"--.*$", "", ln) for ln in no_block.splitlines()]

        theorems: list[str] = []
        lemmas: list[str] = []
        sorry_hits = 0
        for cl in clean_lines:
            m = decl_re.match(cl)
            if m:
                if m.group(1) == "theorem":
                    theorems.append(m.group(2))
                else:
                    lemmas.append(m.group(2))
            if sorry_re.search(cl):
                sorry_hits += 1

        stage_group = "unmapped"
        ci_workflow = None
        ci_run_id = None
        ci_commit = None
        ci_status = "UNMAPPED"
        for prefix, sg, wf, rid, csha, st in workflow_map:
            if rel.startswith(prefix):
                stage_group = sg
                ci_workflow = wf
                ci_run_id = rid
                ci_commit = csha
                ci_status = st
                break

        entry = {
            "file_path": rel,
            "sha256": hashlib.sha256(raw).hexdigest(),
            "total_loc": total_loc,
            "non_empty_loc": non_empty_loc,
            "theorem_count": len(theorems),
            "lemma_count": len(lemmas),
            "total_declarations": len(theorems) + len(lemmas),
            "theorem_names": theorems,
            "lemma_names": lemmas,
            "static_sorry_hits": sorry_hits,
            "stage_group": stage_group,
            "ci_workflow": ci_workflow,
            "verified_cloud_ci_run_id": ci_run_id,
            "verified_commit": ci_commit,
            "ci_status": ci_status,
        }
        files_out.append(entry)

        grp = stage_agg.setdefault(
            stage_group,
            {
                "stage_group": stage_group,
                "ci_workflow": ci_workflow,
                "verified_cloud_ci_run_id": ci_run_id,
                "verified_commit": ci_commit,
                "ci_status": ci_status,
                "file_count": 0,
                "total_loc": 0,
                "non_empty_loc": 0,
                "theorem_count": 0,
                "lemma_count": 0,
                "total_declarations": 0,
                "static_sorry_hits": 0,
                "files": [],
            },
        )
        grp["file_count"] += 1
        grp["total_loc"] += total_loc
        grp["non_empty_loc"] += non_empty_loc
        grp["theorem_count"] += len(theorems)
        grp["lemma_count"] += len(lemmas)
        grp["total_declarations"] += len(theorems) + len(lemmas)
        grp["static_sorry_hits"] += sorry_hits
        grp["files"].append(rel)

    return {
        "schema_version": "stage22_formal_theorem_map_v1",
        "base_commit": BASE_COMMIT,
        "base_commit_full": BASE_COMMIT_FULL,
        "scan_method": "static_text_parse_zero_local_lean_execution",
        "lean_toolchain_cloud": "leanprover/lean4:v4.36.0",
        "mathlib4_pinned_commit": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
        "axiom_whitelist": ["propext", "Classical.choice", "Quot.sound"],
        "accounting_rule": (
            "Total lines of code (total_loc), helper lemma counts (lemma_count), and "
            "headline theorem counts (theorem_count) are strictly separated and never conflated."
        ),
        "totals": {
            "lean_file_count": len(files_out),
            "total_loc": sum(x["total_loc"] for x in files_out),
            "non_empty_loc": sum(x["non_empty_loc"] for x in files_out),
            "theorem_count": sum(x["theorem_count"] for x in files_out),
            "lemma_count": sum(x["lemma_count"] for x in files_out),
            "total_declarations": sum(x["total_declarations"] for x in files_out),
            "static_sorry_hits": sum(x["static_sorry_hits"] for x in files_out),
        },
        "by_stage_group": [stage_agg[k] for k in sorted(stage_agg)],
        "files": files_out,
    }


def build_baseline_manifest(repo_root: Path, loader: RepoArchiveLoader) -> dict[str, Any]:
    package_manifests = [
        "research/stage8_math_optimal/MANIFEST.sha256",
        "research/stage8_experiments/MANIFEST.sha256",
        "research/stage9a/SHA256SUMS",
        "research/stage9a/inputs.json",
        "research/stage9b_4b_dissection/SHA256SUMS",
        "research/stage9b_sdr_soft_routing/SHA256SUMS",
        "research/stage15_track_ca/SHA256SUMS",
        "research/stage16_three_tracks/SHA256SUMS",
        "research/stage17_route_ab/SHA256SUMS",
        "research/stage18_operator_host/SHA256SUMS",
        "research/stage19_routec_bcont/SHA256SUMS",
        "research/stage20_rcg_rnd/SHA256SUMS",
        "research/stage20_pairformer_cpu/SHA256SUMS",
        "research/stage21_realrf_archive/SHA256SUMS",
    ]

    pkg_roots: list[dict[str, Any]] = []
    for rel in package_manifests:
        p = repo_root / rel
        raw = p.read_bytes().replace(b"\r\n", b"\n")
        entry_count = (
            len(json.loads(raw.decode("utf-8")).get("files", []))
            if rel.endswith(".json")
            else len([ln for ln in raw.decode("utf-8").splitlines() if ln.strip()])
        )
        pkg_roots.append(
            {
                "path": rel,
                "bytes": len(raw),
                "entry_count": entry_count,
                "sha256": hashlib.sha256(raw).hexdigest(),
            }
        )

    inputs_s9a = loader.load_json("research/stage9a/inputs.json")
    s16_colc = loader.load_json(
        "research/stage16_three_tracks/results/colab_bf16/track2_stage3b_colC_bf16.json"
    )["columns"]["C"]["host_lock"]
    s19_b = loader.load_json("research/stage19_routec_bcont/results/colab_bf16/s19_track19b_diag.json")
    s20_sum = loader.load_json("research/stage20_rcg_rnd/results/colab_bf16/stage20_summary.json")
    s21 = loader.load_json("research/stage21_realrf_archive/results/stage21_o_results.json")

    return {
        "schema_version": "stage22_baseline_manifest_v1",
        "spec_id": SPEC_ID,
        "git_baseline": {
            "base_commit_short": BASE_COMMIT,
            "base_commit_full": BASE_COMMIT_FULL,
            "source_branch": "research/stage10-obs-to-operator-v2",
            "worktree_branch": "stage22/ledger",
            "stage9a_frozen_tree_oid": "3ea7965fe6fc6add59525401cccd5c1f39ff05e5",
        },
        "frozen_host": {
            "repo_id": FROZEN_HOST_REPO,
            "revision": FROZEN_HOST_REV,
            "revision_short": FROZEN_HOST_REV_SHORT,
            "arch": s16_colc["arch"],
            "dtype": "bfloat16",
            "tf32_enabled": False,
            "enable_thinking": False,
            "hidden_size": s16_colc["hidden_size"],
            "num_layers": s16_colc["num_layers"],
            "full_attention_layers": [3, 7, 11, 15, 19, 23, 27, 31],
            "deltanet_linear_attention_layers": 24,
            "param_fingerprint_sha256": s16_colc["param_fingerprint_before"],
            "measured_embed_row_l2_rms_c": s19_b["measured_embed_c"],
            "measured_embed_entry_rms": s16_colc["embed_rms"],
            "stage20_signal_table_token_len": s20_sum["smoke_l4"]["signal_table_token_len"],
        },
        "sdr_archive_corpus_lock": {
            "manifest_path": "research/stage9a/inputs.json",
            "manifest_sha256": loader.sha256("research/stage9a/inputs.json"),
            "file_count": len(inputs_s9a["files"]),
            "exact_total_bytes": sum(f["bytes"] for f in inputs_s9a["files"]),
            "sources": inputs_s9a["sources"],
            "complex_entries_pluto_complex128": s21["part1_archive_intake_sec7"]["fixture_checks"][
                "exact_complex_entry_counts"
            ]["pluto_complex128_entries"],
            "complex_entries_cttc_complex64": s21["part1_archive_intake_sec7"]["fixture_checks"][
                "exact_complex_entry_counts"
            ]["cttc_total_complex64_entries"],
            "complex_entries_combined": s21["part1_archive_intake_sec7"]["fixture_checks"][
                "exact_complex_entry_counts"
            ]["combined_total_complex_entries"],
            "provenance_lock": s21["PROVENANCE"],
            "fresh_bench_status": s21["FRESH_BENCH_STATUS"],
            "gate_status": s21["STAGE21_GATE_STATUS"],
        },
        "archived_package_sha256_roots": pkg_roots,
        "cloud_ci_runs": [
            {
                "run_id": 50266044723,
                "workflow_name": "Stage 10 Lean 4.36.0 & Audit CI",
                "workflow_file": ".github/workflows/stage10-lean-and-audit.yml",
                "head_sha": "dad4d52cc301e2cb288dadebe894aa4a3dbc91d2",
                "conclusion": "success",
                "created_at_utc": "2026-12-18T09:25:34Z",
                "scope": "Stage 20A/B L4 BF16 archival closure + repo hygiene + Stage 9A immutability",
            },
            {
                "run_id": 50237236911,
                "workflow_name": "Stage 20-21 Locked & LV5 Lean 4.36.0 Verification",
                "workflow_file": ".github/workflows/stage20-21-lean.yml",
                "head_sha": "109ed6611a2f5e4f8b92e6f22915f7c0942e9285",
                "conclusion": "success",
                "created_at_utc": "2026-12-18T06:05:56Z",
                "scope": "FORMAL_OK: 12 headline theorems (Stage20_Locked 7 + Stage21_LV5 5), strict 3-axiom whitelist, -DwarningAsError=true",
            },
            {
                "run_id": 50232253697,
                "workflow_name": "Stage 10 Lean 4.36.0 & Audit CI",
                "workflow_file": ".github/workflows/stage10-lean-and-audit.yml",
                "head_sha": "6c3d28ac6c1e12f3262a1b20c03d7fba410482fb",
                "conclusion": "success",
                "created_at_utc": "2026-12-18T05:26:30Z",
                "scope": "Stage 20C 3,456-root CPU physical operator pre-audit (C_READY) hygiene & CI gate",
            },
            {
                "run_id": 50232398323,
                "workflow_name": "Stage 10 Lean 4.36.0 & Audit CI",
                "workflow_file": ".github/workflows/stage10-lean-and-audit.yml",
                "head_sha": "00ef62a40e66543fa687d73da653cc1c2b531a19",
                "conclusion": "success",
                "created_at_utc": "2026-12-18T05:27:42Z",
                "scope": "Stage 21-O historical offline PlutoSDR/CTTC USRP X310 archive audit hygiene & CI gate",
            },
            {
                "run_id": 50158766356,
                "workflow_name": "Stage 10 Lean 4.36.0 & Audit CI",
                "workflow_file": ".github/workflows/stage10-lean-and-audit.yml",
                "head_sha": "65d31e4b7e9071fab8dfb942f483ac53508186f6",
                "conclusion": "success",
                "created_at_utc": "2026-12-17T21:12:07Z",
                "scope": "Stage 19 Route C (19A) & pure continuous B-Cont (19B) L4 BF16 closure hygiene & CI gate",
            },
            {
                "run_id": 50074071574,
                "workflow_name": "Stage 19-20 EM Theorems Lean 4.36.0 Verification",
                "workflow_file": ".github/workflows/stage19-em-lean.yml",
                "head_sha": "b46171b4c2f72254ff0e89d78a652817f17ccca6",
                "conclusion": "success",
                "created_at_utc": "2026-12-17T14:19:26Z",
                "scope": "FORMAL_OK: Stage19_20_EMTheorems.lean (7 headline theorems + 9 lemmas)",
            },
            {
                "run_id": 47431585826,
                "workflow_name": "Stage 12 Math Conjectures (C1-C5) Lean 4.36.0 Verification",
                "workflow_file": ".github/workflows/stage12-math-lean.yml",
                "head_sha": "f4a5ed8ccd600c6291027b78af9cf9ae9eb8e63a",
                "conclusion": "success",
                "created_at_utc": "2026-12-04T21:44:48Z",
                "scope": "FORMAL_OK: Stage 12 C1-C5 Lean 4.36.0 theorem suite",
            },
            {
                "run_id": 46768239682,
                "workflow_name": "Lean 4.36.0 & Audit CI",
                "workflow_file": ".github/workflows/lean-and-audit.yml",
                "head_sha": "9a5e05c5da2464c98fa47371024408b27bb398bc",
                "conclusion": "success",
                "created_at_utc": "2026-12-01T23:16:58Z",
                "scope": "FORMAL_OK: Stage 8/9A Lean packages & Stage 9A immutability anchor",
            },
        ],
    }


def build_split_registry() -> dict[str, Any]:
    splits = [
        # Stage 15
        {
            "split_id": "stage15_c5_blind32",
            "stage": "Stage 15",
            "domain_prefix": "stage15_track_ca_c5",
            "role": "CONFIRMATORY_HISTORICAL",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 32,
            "unit": "independent_roots",
            "is_blind": True,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Frozen Qwen2.5-0.5B-Instruct C5 byte-equal power blind test (rectified verdict UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE).",
        },
        {
            "split_id": "stage15_8db_edit2_32",
            "stage": "Stage 15",
            "domain_prefix": "stage15_track_ca_8db",
            "role": "DIAGNOSTIC_COMPARATOR_BENCH",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 32,
            "unit": "edit2_roots_x_3_panels",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Same-input 8 dB comparator contrast (Panels A/B sps=4 vs Panel C sps=1).",
        },
        {
            "split_id": "stage15_lv5_sealed_12000",
            "stage": "Stage 15",
            "domain_prefix": "stage15_lv5_sealed",
            "role": "SIMULATION_SEALED_BENCH",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 12000,
            "unit": "episodes_per_regime",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Strict SHA-256 sealed-bit 2b vs 2b+1 vs 3b Monte Carlo bench (soft MRC quarantined).",
        },
        # Stage 16
        {
            "split_id": "stage16_track1_3col_blind32",
            "stage": "Stage 16",
            "domain_prefix": "STAGE16_TRACK1_SEED_1663000",
            "role": "CONFIRMATORY_HISTORICAL",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 32,
            "unit": "independent_roots_x_3_hosts",
            "is_blind": True,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Frozen 0.5B / 3B / Qwen3.5-4B A100 BF16 blind C5 contrast (0/32 across all 3 columns).",
        },
        {
            "split_id": "stage16_track2_stage3b_blind64",
            "stage": "Stage 16",
            "domain_prefix": "STAGE16_TRACK2_RAW_ONLY",
            "role": "CONFIRMATORY_HISTORICAL",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 64,
            "unit": "independent_roots_x_3_hosts",
            "is_blind": True,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Frozen host per-token 307D Rank-32 bridge L4 BF16 blind test (0/64 across 0.5B / 3B / 4B).",
        },
        {
            "split_id": "stage16_track3_lv5_4proc_4000",
            "stage": "Stage 16",
            "domain_prefix": "STAGE16_TRACK3_OS_ISOLATED",
            "role": "OS_ISOLATED_SIMULATION_BENCH",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 4000,
            "unit": "episodes_per_regime",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Four-process OS-isolated LV5 bench (is_hardware_rf=false; NO_HARDWARE_SDR_ATTACHED).",
        },
        # Stage 17
        {
            "split_id": "stage17_route_b_blind64",
            "stage": "Stage 17",
            "domain_prefix": "STAGE17_ROUTE_AB",
            "role": "CONFIRMATORY_HISTORICAL",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 64,
            "unit": "independent_roots_x_3_panels",
            "is_blind": True,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Frozen Qwen3.5-4B on B0 physical operator outputs (B1, B_ABST, B2).",
        },
        {
            "split_id": "stage17_route_a_a1_blind64",
            "stage": "Stage 17",
            "domain_prefix": "STAGE17_ROUTE_AB",
            "role": "CONFIRMATORY_HISTORICAL",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 64,
            "unit": "independent_roots",
            "is_blind": True,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Unlocked 8L Full-Attn LoRA on raw 68-token IQ (13/64 FAIL; A2 stopped NOT_RUN).",
        },
        # Stage 18
        {
            "split_id": "stage18_bdiag1_fit16",
            "stage": "Stage 18",
            "domain_prefix": "STAGE18_OPERATOR_HOST",
            "role": "EARLY_CAPACITY_GATE",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 16,
            "unit": "roots_96_queries",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Route B early capacity gate (3/16 < 15/16; halted before production).",
        },
        {
            "split_id": "stage18_route_a_smoke8",
            "stage": "Stage 18",
            "domain_prefix": "STAGE18_OPERATOR_HOST",
            "role": "THINK_SMOKE_GATE",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 8,
            "unit": "roots_per_panel_136_queries",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Route A thinking<=128 smoke (136/136 truncated; halted NOT_RUN_THINK_TRUNCATION_STOP).",
        },
        {
            "split_id": "stage18_posthoc_dev16",
            "stage": "Stage 18",
            "domain_prefix": "STAGE18_POSTHOC_EXPLORATORY",
            "role": "EXPLORATORY_NON_CONFIRMATORY",
            "lifecycle_status": "HISTORICAL_EXPLORATORY_ONLY",
            "n_units": 16,
            "unit": "disjoint_spacing_roots",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Post-hoc Test X (B-Struct + 3.15M 8L LoRA = 16/16) vs Test Y (B-Cont 32L 30.47M = 0/16).",
        },
        # Stage 19 (explicit retirements & ENG-8 marking)
        {
            "split_id": "stage19_dev_gate64",
            "stage": "Stage 19",
            "domain_prefix": "EMFF_STAGE19_ROUTEC_BCONT_V1",
            "role": "DEV_EARLY_GATE",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 64,
            "unit": "roots_x_3_panels",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Stage 19A Diag2 gate (B1=64/64, B_ABST=64/64, B2-jump=63/64, B2-comp=3/64 Attn / 4/64 AttnMLP).",
        },
        {
            "split_id": "stage19_blind64",
            "stage": "Stage 19",
            "domain_prefix": "EMFF_STAGE19_ROUTEC_BCONT_V1",
            "role": "RETIRED_BLIND",
            "lifecycle_status": "RETIRED_UNTOUCHED",
            "n_units": 64,
            "unit": "independent_roots",
            "is_blind": True,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Never evaluated in Stage 19; permanently retired (not reused in Stage 22) due to B2 edge 0->3 single-edge parity leak.",
        },
        {
            "split_id": "stage19_dir64",
            "stage": "Stage 19",
            "domain_prefix": "EMFF_STAGE19_ROUTEC_BCONT_V1",
            "role": "RETIRED_DIR",
            "lifecycle_status": "RETIRED_UNTOUCHED",
            "n_units": 64,
            "unit": "independent_roots",
            "is_blind": True,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Never evaluated in Stage 19; permanently retired with Stage 19 domain.",
        },
        {
            "split_id": "stage19_eng8",
            "stage": "Stage 19",
            "domain_prefix": "EMFF_STAGE19_ROUTEC_BCONT_V1",
            "role": "REGRESSION_ONLY_STRESS_SET",
            "lifecycle_status": "RETIRED_FROM_CONFIRMATORY_REGRESSION_ONLY",
            "n_units": 8,
            "unit": "orthogonal_2x2_selective_roots",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "ENG-8 (Stage 19A Attn 4/8, AttnMLP 1/8). Permanently classified as regression-only stress set, never an inferential primary endpoint.",
        },
        # Stage 20A/B
        {
            "split_id": "stage20_d0_fit16",
            "stage": "Stage 20A",
            "domain_prefix": "EMFF_STAGE20_RCG_RND_V1",
            "role": "CAPACITY_GATE",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 16,
            "unit": "roots_x_3_panels",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Arm 20A D0 capacity gate stopped at step 256 (AB=16/16, B1=7/16, B2=0/16).",
        },
        {
            "split_id": "stage20_atomic_val32",
            "stage": "Stage 20B",
            "domain_prefix": "EMFF_STAGE20_RCG_RND_V1",
            "role": "HISTORICAL_REGRESSION_ONLY",
            "lifecycle_status": "HISTORICAL_REGRESSION_FROZEN",
            "n_units": 32,
            "unit": "paired_atomic_roots_4x8",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Exposed once to Stage 20B S1 (9/32 = 28.125%, exact PGF p=0.006637). Permanently frozen as historical regression only; Stage 22C must use fresh atomic_dev32 and atomic_confirm32.",
        },
        {
            "split_id": "stage20_blind64",
            "stage": "Stage 20A/B",
            "domain_prefix": "EMFF_STAGE20_RCG_RND_V1",
            "role": "RETIRED_SEALED_BLIND",
            "lifecycle_status": "RETIRED_UNTOUCHED",
            "n_units": 64,
            "unit": "independent_roots",
            "is_blind": True,
            "reusable_in_stage22_confirmatory": False,
            "notes": "100% untouched (blind_instantiated=false, sealed_keys_released=false); retired cleanly upon transition to Stage 22 domain.",
        },
        # Stage 20C
        {
            "split_id": "stage20c_grid_18x3x64",
            "stage": "Stage 20C",
            "domain_prefix": "EMFF_STAGE20_PAIR_CPU_V1",
            "role": "SYNTHETIC_CPU_OPERATOR_PREAUDIT",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 3456,
            "unit": "synthetic_roots_18_cells_x_3_panels_x_64",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Locked 3,456-root CPU physical operator pre-audit (C_READY; 54/54 ceiling ties EM2=SINGER=EDGE=64/64).",
        },
        {
            "split_id": "stage20c_neg_suites_1_to_5",
            "stage": "Stage 20C",
            "domain_prefix": "EMFF_STAGE20_PAIR_CPU_V1",
            "role": "ADVERSARIAL_NEGATIVE_AND_STRESS",
            "lifecycle_status": "CLOSED_EVALUATED",
            "n_units": 64,
            "unit": "roots_per_suite_case",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Suites 1-4 hard pass gates; Suite 5 explicitly marked no-gate honest stress map.",
        },
        # Stage 21-O
        {
            "split_id": "stage21_o_cttc_9fold_cyclic_loco",
            "stage": "Stage 21-O",
            "domain_prefix": "HISTORICAL_OFFLINE_ARCHIVE_CTTC_X310",
            "role": "ARCHIVE_REPLAY_NONBLIND",
            "lifecycle_status": "CLOSED_ARCHIVE_REPLAY",
            "n_units": 2124,
            "unit": "test_packet_pairs_9_captures",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "CTTC USRP X310 9-fold cyclic LOCO (disjoint TX slices, non-reused loop pairs, offline 16-sym ref).",
        },
        {
            "split_id": "stage21_o_pluto_natural_2040",
            "stage": "Stage 21-O",
            "domain_prefix": "HISTORICAL_OFFLINE_ARCHIVE_PLUTO_850",
            "role": "ARCHIVE_REPLAY_NONBLIND",
            "lifecycle_status": "CLOSED_ARCHIVE_REPLAY",
            "n_units": 2040,
            "unit": "test_columns_102_batches_x_20",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Natural unmodified PlutoSDR test split [5040,7080); SER=0%, FER=0%, AUROC strictly NA.",
        },
        {
            "split_id": "stage21_o_pluto_stress_2040",
            "stage": "Stage 21-O",
            "domain_prefix": "HISTORICAL_OFFLINE_ARCHIVE_PLUTO_850",
            "role": "ARCHIVE_REPLAY_NONBLIND",
            "lifecycle_status": "CLOSED_ARCHIVE_REPLAY",
            "n_units": 2040,
            "unit": "test_columns_102_batches_x_20",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Calibrated physical stress PlutoSDR test split [5040,7080), strictly separated from natural.",
        },
        {
            "split_id": "stage21_fresh_shielded_ota_8_4_8",
            "stage": "Stage 21-Fresh",
            "domain_prefix": "FRESH_SHIELDED_OTA_PENDING",
            "role": "FUTURE_PROSPECTIVE_HARDWARE",
            "lifecycle_status": "PENDING",
            "n_units": None,
            "unit": "shielded_ota_sessions",
            "is_blind": True,
            "reusable_in_stage22_confirmatory": True,
            "notes": "FRESH_SHIELDED_OTA_8_4_8_PENDING; BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS.",
        },
        # Stage 22 NEW splits
        {
            "split_id": "stage22_b2_nondeg64",
            "stage": "Stage 22A",
            "domain_prefix": "EMFF_STAGE22_V1",
            "role": "NEW_NONDEG_DIAGNOSTIC_GATE",
            "lifecycle_status": "PENDING",
            "n_units": 64,
            "unit": "independent_nondeg_roots",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "New Stage 22 B2_NONDEG64 split eliminating single-edge parity shortcut; disjoint from Stages 15-20.",
        },
        {
            "split_id": "stage22_cf64",
            "stage": "Stage 22A",
            "domain_prefix": "EMFF_STAGE22_V1",
            "role": "NEW_COUNTERFACTUAL_GATE",
            "lifecycle_status": "PENDING",
            "n_units": 64,
            "unit": "independent_cf_roots",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "New Stage 22 counterfactual intervention split paired with B2/nondeg evaluation.",
        },
        {
            "split_id": "stage22_eng8_regression",
            "stage": "Stage 22A",
            "domain_prefix": "EMFF_STAGE22_V1",
            "role": "REGRESSION_ONLY_STRESS_SET",
            "lifecycle_status": "PENDING",
            "n_units": 8,
            "unit": "orthogonal_2x2_selective_roots",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "ENG-8 selective invariance stress set explicitly designated regression-only (never standalone confirmatory power claim).",
        },
        {
            "split_id": "stage22_atomic_dev32",
            "stage": "Stage 22C",
            "domain_prefix": "EMFF_STAGE22_V1",
            "role": "NEW_DEV_SPLIT",
            "lifecycle_status": "PENDING",
            "n_units": 32,
            "unit": "paired_atomic_roots_4x8",
            "is_blind": False,
            "reusable_in_stage22_confirmatory": False,
            "notes": "Fresh Stage 22C continuous-interface atomic development split; strictly disjoint from frozen stage20_atomic_val32 and stage22_atomic_confirm32.",
        },
        {
            "split_id": "stage22_atomic_confirm32",
            "stage": "Stage 22C",
            "domain_prefix": "EMFF_STAGE22_V1",
            "role": "NEW_CONFIRMATORY_ATOMIC",
            "lifecycle_status": "PENDING",
            "n_units": 32,
            "unit": "paired_atomic_roots_4x8",
            "is_blind": True,
            "reusable_in_stage22_confirmatory": True,
            "notes": "Fresh one-shot confirmatory atomic split for Stage 22C; zero overlap with stage20_atomic_val32 or stage22_atomic_dev32.",
        },
        {
            "split_id": "stage22_blind64",
            "stage": "Stage 22A/B/C",
            "domain_prefix": "EMFF_STAGE22_V1",
            "role": "SEALED_CONFIRMATORY_BLIND",
            "lifecycle_status": "SEALED_PENDING",
            "n_units": 64,
            "unit": "independent_sealed_roots",
            "is_blind": True,
            "reusable_in_stage22_confirmatory": True,
            "notes": "Freshly minted Stage 22 HMAC-escrowed sealed blind64 split; strictly one-shot, zero overlap with Stages 15-20.",
        },
    ]

    return {
        "schema_version": "stage22_split_registry_v1",
        "base_commit": BASE_COMMIT,
        "governance_rules": [
            "Stage 19 blind64 and dir64 are permanently retired untouched and never reused in Stage 22.",
            "ENG-8 is permanently classified as a regression-only stress set, never an inferential primary endpoint.",
            "Stage 20B atomic_val32 (9/32) is permanently frozen as a historical regression split.",
            "Stage 22 introduces strictly fresh disjoint domains: B2_NONDEG64, CF64, atomic_dev32, atomic_confirm32, and sealed blind64.",
            "Stage 21-O archive splits are strictly non-blind HISTORICAL_OFFLINE_ARCHIVE / ARCHIVE_REPLAY and never authorize fresh OTA claims.",
        ],
        "split_count": len(splits),
        "splits": splits,
    }


def build_evidence_records(
    repo_root: Path,
    loader: RepoArchiveLoader,
    formal_map: dict[str, Any],
) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []

    def add(
        claim_id: str,
        status: str,
        source_artifact: str | None,
        split: str,
        unit: str,
        numerator: int | float | None,
        denominator: int | float | None,
        value: int | float | None,
        metric: str,
        scope: str,
        notes: str,
    ) -> None:
        src_sha = loader.sha256(source_artifact) if source_artifact is not None else None
        records.append(
            {
                "claim_id": claim_id,
                "status": status,
                "base_commit": BASE_COMMIT,
                "source_artifact": source_artifact,
                "source_sha256": src_sha,
                "split": split,
                "unit": unit,
                "numerator": numerator,
                "denominator": denominator,
                "value": value,
                "metric": metric,
                "scope": scope,
                "notes": notes,
            }
        )

    # ------------------------------------------------------------------
    # 0. Stage 9A Immutable SDR Archive Manifest
    # ------------------------------------------------------------------
    p_s9a = "research/stage9a/inputs.json"
    s9a = loader.load_json(p_s9a)
    s9a_bytes = sum(int(f["bytes"]) for f in s9a["files"])
    add(
        "S9A_SDR_CORPUS_FILE_COUNT",
        "OBSERVED",
        p_s9a,
        "stage9a_immutable_manifest",
        "files",
        len(s9a["files"]),
        30,
        len(s9a["files"]),
        "verified_manifest_files",
        "Historical offline PlutoSDR, CTTC USRP X310, and quarantined OFDM manifest lock",
        f"Exact byte sum across all 30 files is {s9a_bytes} bytes; OFDM file strictly excluded from QPSK streams.",
    )
    add(
        "S9A_SDR_CORPUS_EXACT_BYTES",
        "OBSERVED",
        p_s9a,
        "stage9a_immutable_manifest",
        "bytes",
        s9a_bytes,
        None,
        s9a_bytes,
        "total_corpus_bytes",
        "Exact cryptographic byte sum of 30 Stage 9A corpus files",
        "Matches stage21_o_results.json total_verified_bytes (4,019,724,575 B); reconciles +225 B rounded prose string (4,019,724,800 B) in Stage 21 README.",
    )

    # ------------------------------------------------------------------
    # 1. Stage 15 Track C + Reduced A (Zero-GPU / Zero New Training)
    # ------------------------------------------------------------------
    p_s15_c5 = "research/stage15_track_ca/results/c5_first_round_0p5b_blind.json"
    d15_c5 = loader.load_json(p_s15_c5)
    g0a_15 = d15_c5["gate0_text_controls"]["text_direct_physical_relation"]
    g0b_15 = d15_c5["gate0_text_controls"]["text_numeric_cross_corr_im"]
    g2_15 = d15_c5["gate2_projection_witness_and_layer_survival"]
    g3_15 = d15_c5["gate3_frozen_0p5b_blind"]

    add(
        "S15_C5_0P5B_GATE0A_TEXT_DIRECT",
        "OBSERVED",
        p_s15_c5,
        "stage15_c5_blind32",
        "strict_roots",
        g0a_15["strict_free_roots"],
        g0a_15["n_independent_roots"],
        g0a_15["strict_free_roots"] / g0a_15["n_independent_roots"],
        "strict_root_pass_rate",
        "Frozen Qwen2.5-0.5B-Instruct direct physical relation text control",
        f"32/32 strict roots; median directional logit delta = +{g0a_15['paired_directional_logit_delta_stats']['median']:.4f}.",
    )
    add(
        "S15_C5_0P5B_GATE0B_TEXT_NUMERIC",
        "OBSERVED",
        p_s15_c5,
        "stage15_c5_blind32",
        "strict_roots",
        g0b_15["strict_free_roots"],
        g0b_15["n_independent_roots"],
        g0b_15["strict_free_roots"] / g0b_15["n_independent_roots"],
        "strict_root_pass_rate",
        "Frozen Qwen2.5-0.5B-Instruct numeric Im text control",
        f"0/32 strict roots ({g0b_15['paired_directional_logit_delta_stats']['positive_count']}/64 positive logit shift); rectified verdict = {d15_c5['contract_decision']['verdict']}.",
    )
    add(
        "S15_C5_0P5B_GATE2_L23_SURVIVAL",
        "OBSERVED",
        p_s15_c5,
        "stage15_c5_blind32",
        "l2_norm",
        None,
        None,
        g2_15["frozen_host_prelocked_layer_diff_clues_only"]["layer_23"]["full_l2_diff_min_median_max"][1],
        "median_hidden_state_l2_diff_layer23",
        "Frozen Qwen2.5-0.5B-Instruct final-layer twin L2 survival clue",
        "Non-collision survival clue only (power_only L2 diff = 0.0 across all layers); NOT proof of sign legibility.",
    )
    add(
        "S15_C5_0P5B_GATE3_ZEROSHOT",
        "OBSERVED",
        p_s15_c5,
        "stage15_c5_blind32",
        "strict_roots",
        g3_15["primary_zero_shot_full_iq"]["strict_free_roots"],
        g3_15["primary_zero_shot_full_iq"]["n_independent_roots"],
        g3_15["primary_zero_shot_full_iq"]["strict_free_roots"] / g3_15["primary_zero_shot_full_iq"]["n_independent_roots"],
        "strict_root_pass_rate",
        "Frozen Qwen2.5-0.5B-Instruct unaligned continuous I/Q zero-shot blind",
        "0/32 strict roots; power_only control 0/32 (64/64 byte-identical input tensors).",
    )

    p_s15_8db = "research/stage15_track_ca/results/same_input_8db_comparison.json"
    d15_8db = loader.load_json(p_s15_8db)
    for cname, cid in [
        ("coherent_c4_likelihood", "S15_8DB_SPS1_COHERENT_C4_AUROC"),
        ("top2_sparse_mse_c4", "S15_8DB_SPS1_TOP2_SPARSE_MSE_AUROC"),
        ("mean_mse_c4", "S15_8DB_SPS1_MEAN_MSE_AUROC"),
        ("hard_hamming_c4", "S15_8DB_SPS1_HARD_HAMMING_AUROC"),
    ]:
        val = d15_8db["panels"]["panel_C_symbol8db_sps1_hard_noise"]["comparators"][cname][
            "exact_auroc_pos_vs_edit2_near"
        ]
        add(
            cid,
            "OBSERVED",
            p_s15_8db,
            "stage15_8db_edit2_32",
            "auroc",
            None,
            None,
            val,
            "exact_auroc_pos_vs_edit2_near",
            "Same-input true 8 dB symbol SNR (sps=1) comparator contrast",
            f"Panel C (sps=1) {cname} AUROC={val:.6f}; at sps=4 (Panels A/B), hard_hamming and top2_sparse_mse also reach AUROC=1.0.",
        )

    p_s15_lv5 = "research/stage15_track_ca/results/lv5_sealed_bench.json"
    d15_lv5 = loader.load_json(p_s15_lv5)
    q002 = d15_lv5["regimes"]["q0p02_fresh_cleaner_than_old"]["arms"]
    add(
        "S15_LV5_Q002_STRICT_2BP1_J",
        "OBSERVED",
        p_s15_lv5,
        "stage15_lv5_sealed_12000",
        "joint_accuracy",
        None,
        12000,
        q002["strict_2bit_plus_1_fresh_read_s"]["J_emp"],
        "joint_success_rate_J",
        "Strict SHA-256 sealed 2-bit + 1 fresh read (p_old=0.10, q=0.02)",
        f"Exceeds strict 3-bit R=0 ({q002['strict_3bit_R0_store_abs']['J_emp']:.6f}) and strict 2-bit R=0 ({q002['strict_2bit_R0_store_as']['J_emp']:.6f}); soft MRC quarantined.",
    )
    add(
        "S15_LV5_Q002_STRICT_3B_R0_J",
        "OBSERVED",
        p_s15_lv5,
        "stage15_lv5_sealed_12000",
        "joint_accuracy",
        None,
        12000,
        q002["strict_3bit_R0_store_abs"]["J_emp"],
        "joint_success_rate_J",
        "Strict SHA-256 sealed 3-bit R=0 baseline (p_old=0.10, q=0.02)",
        "Exact rational theory = 729/1000 = 0.729.",
    )

    # ------------------------------------------------------------------
    # 2. Stage 16 Three Tracks (A100/L4 BF16 + 4-Process OS-Isolated LV5)
    # ------------------------------------------------------------------
    p_s16_t1 = "research/stage16_three_tracks/results/colab_bf16/track1_3col_bf16.json"
    d16_t1 = loader.load_json(p_s16_t1)
    for col_id, tag in [("A", "0P5B"), ("B", "3B"), ("C", "4B")]:
        c = d16_t1["columns"][col_id]
        g0b_v = c["gate0_text_controls"]["gate0b_text_numeric_im"]["strict_free_roots"]
        g3_0 = c["gate3_frozen_blind"]["primary_zero_shot_full_iq"]["strict_free_roots"]
        g3_icl = c["gate3_frozen_blind"]["separate_2shot_continuous_icl"]["full_iq"]["strict_free_roots"]
        add(
            f"S16_T1_{tag}_GATE0B_NUMERIC",
            "OBSERVED",
            p_s16_t1,
            "stage16_track1_3col_blind32",
            "strict_roots",
            g0b_v,
            32,
            g0b_v / 32.0,
            "strict_root_pass_rate",
            f"Frozen {c['host_lock']['repo_id']} Gate 0b text numeric Im (A100 BF16)",
            f"Gate 0a={c['gate0_text_controls']['gate0a_direct_physical_relation']['strict_free_roots']}/32, Gate 0b={g0b_v}/32, admitted={d16_t1['paired_verdict']['column_admissions'][col_id]['text_and_interface_admitted']}.",
        )
        add(
            f"S16_T1_{tag}_ZEROSHOT_BLIND",
            "OBSERVED",
            p_s16_t1,
            "stage16_track1_3col_blind32",
            "strict_roots",
            g3_0,
            32,
            g3_0 / 32.0,
            "strict_root_pass_rate",
            f"Frozen {c['host_lock']['repo_id']} unaligned continuous I/Q zero-shot blind (A100 BF16)",
            f"Zero-shot={g3_0}/32, separate 2-shot ICL={g3_icl}/32, power_only=0/32; verdict={d16_t1['paired_verdict']['verdict']}.",
        )

    for col_id, tag in [("A", "0P5B"), ("B", "3B"), ("C", "4B")]:
        p_s16_t2 = f"research/stage16_three_tracks/results/colab_bf16/track2_stage3b_col{col_id}_bf16.json"
        d16_t2 = loader.load_json(p_s16_t2)
        c = d16_t2["columns"][col_id]
        br = c["arms"]["bridge"]
        be = br["blind_eval"]
        tr = br["training"]
        last_cal = tr["history"][-1]["mean_calib_loss"]
        add(
            f"S16_T2_{tag}_BRIDGE_BLIND64",
            "OBSERVED",
            p_s16_t2,
            "stage16_track2_stage3b_blind64",
            "strict_roots",
            be["strict_free_roots"],
            be["n_roots"],
            be["strict_free_roots"] / be["n_roots"],
            "strict_root_pass_rate",
            f"Frozen {c['host_lock']['repo_id']} + per-token 307D Rank-32 bridge (L4 BF16)",
            (
                f"0/64 strict blind ({be['query_free_correct']}/{be['total_queries']} queries = "
                f"{100.0 * be['query_free_correct'] / be['total_queries']:.2f}%); "
                f"selected best_calib_loss={tr['best_calib_loss']:.6f}, epoch4_calib_loss={last_cal:.6f}, "
                f"nonzero_grad_steps={tr['nonzero_grad_steps']}/{tr['optimizer_steps']}, "
                f"param_delta={tr['param_l2_delta_total']:.4f}, pure_text_bypass={c['controls']['pure_text_bypass']['max_abs_diff']}, "
                f"isolated_oracle={c['controls']['isolated_nonlocal_oracle']['strict_roots']}/64."
            ),
        )

    p_s16_t3 = "research/stage16_three_tracks/results/track3_lv5_isolated_bench.json"
    d16_t3 = loader.load_json(p_s16_t3)
    s2_t3 = d16_t3["stage2_formal_bench"]
    add(
        "S16_T3_LV5_Q002_2BP1_VS_3B_DELTA",
        "OBSERVED",
        p_s16_t3,
        "stage16_track3_lv5_4proc_4000",
        "joint_accuracy_diff",
        None,
        4000,
        s2_t3["holm_adjusted_directional_tests"]["q0p02_2bp1_gt_3b"]["delta_mean"],
        "paired_delta_2bp1_minus_3b",
        "4-process OS-isolated LV5 bench at q=0.02 (N=4,000, non-hardware simulation)",
        f"2b+1 ({s2_t3['holm_adjusted_directional_tests']['q0p02_2bp1_gt_3b']['mean_a']:.4f}) > 3b ({s2_t3['holm_adjusted_directional_tests']['q0p02_2bp1_gt_3b']['mean_b']:.4f}), p_holm={s2_t3['holm_adjusted_directional_tests']['q0p02_2bp1_gt_3b']['p_value_holm']:.3e}; is_hardware_rf={d16_t3['is_hardware_rf']}.",
    )
    add(
        "S16_T3_LV5_Q025_2BP1_VS_3B_DELTA",
        "OBSERVED",
        p_s16_t3,
        "stage16_track3_lv5_4proc_4000",
        "joint_accuracy_diff",
        None,
        4000,
        s2_t3["holm_adjusted_directional_tests"]["q0p25_3b_gt_2bp1"]["delta_mean"],
        "paired_delta_2bp1_minus_3b",
        "4-process OS-isolated LV5 bench at q=0.25 (N=4,000, non-hardware simulation)",
        f"3b ({s2_t3['holm_adjusted_directional_tests']['q0p25_3b_gt_2bp1']['mean_b']:.4f}) > 2b+1 ({s2_t3['holm_adjusted_directional_tests']['q0p25_3b_gt_2bp1']['mean_a']:.4f}), p_holm={s2_t3['holm_adjusted_directional_tests']['q0p25_3b_gt_2bp1']['p_value_holm']:.3e}; q=0.10 TOST equivalent={s2_t3['q0p10_tost_equivalence']['equivalent_declared']}.",
    )

    # ------------------------------------------------------------------
    # 3. Stage 17 Route B (B0 Operator + Frozen 4B) vs Route A (LoRA Raw IQ)
    # ------------------------------------------------------------------
    p_s17_b = "research/stage17_route_ab/results/colab_bf16/stage17_route_b_bf16.json"
    d17_b = loader.load_json(p_s17_b)
    for arm_key, cid_prefix in [
        ("b_struct_full", "S17_RB_BSTRUCT_FROZEN"),
        ("b_cont_frozen", "S17_RB_BCONT_FROZEN"),
        ("b_cont_bridge_full", "S17_RB_BCONT_BRIDGE"),
    ]:
        arm = d17_b["arms"][arm_key]
        for panel in ("B1", "B_ABST", "B2"):
            k = arm[panel]["strict_roots"]
            n = arm[panel]["n_roots"]
            add(
                f"{cid_prefix}_{panel}",
                "OBSERVED",
                p_s17_b,
                "stage17_route_b_blind64",
                "strict_roots",
                k,
                n,
                k / n,
                "strict_root_pass_rate",
                f"Stage 17 Route B {arm_key} on {panel} (frozen Qwen3.5-4B, enable_thinking=False)",
                f"{k}/{n} strict roots ({arm[panel]['query_correct']}/{arm[panel]['query_total']} queries); failure_localization={d17_b['failure_localization'][panel]}; POWER_68/NULL_68=0/64.",
            )

    p_s17_a = "research/stage17_route_ab/results/colab_bf16/stage17_route_a_bf16.json"
    d17_a = loader.load_json(p_s17_a)
    a1_be = d17_a["arms"]["a1_full_attn_lora"]["blind_eval"]
    a1_n = a1_be["n_roots"]
    a1_n2 = a1_be["strict_roots"]
    a1_qok = (
        a1_be["by_subfamily"]["tied_pilot"]["q_ok"]
        + a1_be["by_subfamily"]["distributed_agg"]["q_ok"]
    )
    a1_n0 = a1_n2 - (a1_qok - a1_n)
    a1_n1 = a1_n - a1_n2 - a1_n0
    a1_sign_p = float(exact_two_sided_sign_test(a1_n2, a1_n0))
    add(
        "S17_RA_A1_STRICT64",
        "OBSERVED",
        p_s17_a,
        "stage17_route_a_a1_blind64",
        "strict_roots",
        a1_n2,
        a1_n,
        a1_n2 / a1_n,
        "strict_root_pass_rate",
        "Stage 17 Route A A1 (3.15M 8L Full-Attn Prefix-Latched LoRA on raw 68-token IQ)",
        (
            f"13/64 FAIL (tied_pilot {a1_be['by_subfamily']['tied_pilot']['strict_ok']}/32, "
            f"distributed_agg {a1_be['by_subfamily']['distributed_agg']['strict_ok']}/32, "
            f"queries {a1_qok}/128); POWER_68=0/64, NULL_68=0/64; A2=NOT_RUN."
        ),
    )
    add(
        "S17_RA_A1_DECOMP_13_11_40",
        "DERIVED",
        p_s17_a,
        "stage17_route_a_a1_blind64",
        "two_sided_sign_p",
        a1_n2,
        a1_n2 + a1_n0,
        a1_sign_p,
        "exact_two_sided_sign_test_p_N2_vs_N0",
        "Exact algebraic twin decomposition of Stage 17A A1 (N2:N0:N1 = 13:11:40)",
        (
            f"Exact identity N2 - N0 = q_ok - N gives N2={a1_n2}, N0={a1_n0}, N1={a1_n1}; "
            f"exact two-sided sign test on {a1_n2}:{a1_n0} is p={a1_sign_p:.6f}. "
            "Mandatory Astra 6.3 sec 2.3 downgrade: compatible with first-order linear sign-flip response "
            "(v -> -v) without learned cross-burst bilinear phase comparison; NOT unique circuit identification."
        ),
    )

    # ------------------------------------------------------------------
    # 4. Stage 18 Operator x Unlocked Host + Exploratory Test X / Test Y
    # ------------------------------------------------------------------
    p_s18_b = "research/stage18_operator_host/results/colab_bf16/stage18_route_b_early_bf16.json"
    d18_b = loader.load_json(p_s18_b)
    b18_ev = d18_b["b_diag1_16root_overfit"]["eval"]
    b18_last_loss = d18_b["b_diag1_16root_overfit"]["train"]["history"][-1]["mean_fit_ce"]
    add(
        "S18_RB_BDIAG1_STRICT16",
        "OBSERVED",
        p_s18_b,
        "stage18_bdiag1_fit16",
        "strict_roots",
        b18_ev["strict_roots"],
        b18_ev["n_roots"],
        b18_ev["strict_roots"] / b18_ev["n_roots"],
        "strict_root_pass_rate",
        "Stage 18 Route B B-Diag-1 early capacity gate (B-Cont + 3.15M 8L LoRA)",
        f"3/16 < 15/16 ({b18_ev['query_correct']}/{b18_ev['query_total']} queries, final_ce={b18_last_loss:.6f}); triggered NOT_RUN_EARLY_GATE.",
    )

    p_s18_a = "research/stage18_operator_host/results/colab_bf16/stage18_route_a_smoke_bf16.json"
    d18_a = loader.load_json(p_s18_a)
    think_total = (
        d18_a["think_smoke"]["B1"]["query_total"]
        + d18_a["think_smoke"]["B_ABST"]["query_total"]
        + d18_a["think_smoke"]["B2"]["query_total"]
    )
    think_legal = (
        d18_a["think_smoke"]["B1"]["query_legal"]
        + d18_a["think_smoke"]["B_ABST"]["query_legal"]
        + d18_a["think_smoke"]["B2"]["query_legal"]
    )
    add(
        "S18_RA_THINK128_TRUNCATION",
        "OBSERVED",
        p_s18_a,
        "stage18_route_a_smoke8",
        "queries",
        think_total - think_legal,
        think_total,
        (think_total - think_legal) / think_total,
        "think_128_truncation_rate",
        "Stage 18 Route A frozen Qwen3.5-4B think<=128 smoke truncation",
        "136/136 (100.0%) truncated before </think> at 128-token budget; halted NOT_RUN_THINK_TRUNCATION_STOP.",
    )

    p_s18_p = "research/stage18_operator_host/results/colab_bf16/stage18_posthoc_diag_probes.json"
    d18_p = loader.load_json(p_s18_p)
    tx = d18_p["probe1_route_b_bdiag1_ablations_16fit"]["test_X_bstruct_8L_3p15M_lora_nothink"]
    ty = d18_p["probe1_route_b_bdiag1_ablations_16fit"]["test_Y_bcont_norm10p5x_32L_30p47M_lora"]
    add(
        "S18_COLAB_L4_NET_CU",
        "OBSERVED",
        "research/stage18_operator_host/results/colab_bf16/stage18_summary.json",
        "stage18_session_accounting",
        "compute_units",
        None,
        None,
        loader.load_json("research/stage18_operator_host/results/colab_bf16/stage18_summary.json")[
            "cu_accounting"
        ]["net_stage18_spend_cu"],
        "net_stage18_spend_cu",
        "Stage 18 Colab L4 BF16 session CU spend",
        "2475.14 -> 2470.14 = 5.00 CU net; active_assignments_after_stop=0.",
    )
    add(
        "S18_POSTHOC_TESTX_BSTRUCT_DEV16",
        "OBSERVED",
        p_s18_p,
        "stage18_posthoc_dev16",
        "strict_roots",
        tx["dev16_strict"],
        16,
        tx["dev16_strict"] / 16.0,
        "strict_root_pass_rate",
        "Exploratory post-hoc Test X (B-Struct + 3.15M 8L LoRA, non-confirmatory)",
        f"fit16={tx['fit16_strict']}/16, dev16={tx['dev16_strict']}/16 ({tx['dev16_q']}/96 queries), POWER_68={tx['pow16_strict']}/16, loss={tx['last_loss']}. Strictly exploratory/non-confirmatory.",
    )
    add(
        "S18_POSTHOC_TESTY_BCONT32L_DEV16",
        "OBSERVED",
        p_s18_p,
        "stage18_posthoc_dev16",
        "strict_roots",
        ty["dev16_strict"],
        16,
        ty["dev16_strict"] / 16.0,
        "strict_root_pass_rate",
        "Exploratory post-hoc Test Y (B-Cont 10.5x norm + 30.47M 32L LoRA, non-confirmatory)",
        f"fit16={ty['fit16_strict']}/16, dev16={ty['dev16_strict']}/16 ({ty['dev16_q']}/96 queries), POWER_68={ty['pow16_strict']}/16, loss={ty['last_loss']}.",
    )

    # ------------------------------------------------------------------
    # 5. Stage 19 Route C (19A) & Zero-Teacher Pure Continuous B-Cont (19B)
    # ------------------------------------------------------------------
    p_s19_a = "research/stage19_routec_bcont/results/colab_bf16/s19_track19a_diag.json"
    d19_a = loader.load_json(p_s19_a)
    for var_key, tag in [("attn", "ATTN"), ("attn_mlp", "ATTNMLP")]:
        att = d19_a["attempts"][var_key]
        df = att["diag2"]["dev_full"]
        eng = att["diag2"]["eng_8"]
        loss_d2 = att["diag2"]["train"]["mean_final_loss"]
        add(
            f"S19A_{tag}_DEV64_B1",
            "OBSERVED",
            p_s19_a,
            "stage19_dev_gate64",
            "strict_roots",
            df["B1"]["strict_roots"],
            df["B1"]["n_roots"],
            df["B1"]["strict_roots"] / df["B1"]["n_roots"],
            "strict_root_pass_rate",
            f"Stage 19A Track 19A {var_key} Diag2 dev_gate64 B1",
            f"64/64 strict ({df['B1']['query_correct']}/{df['B1']['query_total']} queries); POWER_68=0/64, NULL_68=0/64.",
        )
        add(
            f"S19A_{tag}_DEV64_B_ABST",
            "OBSERVED",
            p_s19_a,
            "stage19_dev_gate64",
            "strict_roots",
            df["B_ABST"]["strict_roots"],
            df["B_ABST"]["n_roots"],
            df["B_ABST"]["strict_roots"] / df["B_ABST"]["n_roots"],
            "strict_root_pass_rate",
            f"Stage 19A Track 19A {var_key} Diag2 dev_gate64 B_ABST",
            f"64/64 strict ({df['B_ABST']['query_correct']}/{df['B_ABST']['query_total']} queries); all 4 phases 64/64.",
        )
        add(
            f"S19A_{tag}_DEV64_B2_JUMP",
            "OBSERVED",
            p_s19_a,
            "stage19_dev_gate64",
            "strict_roots",
            df["B2"]["jump_5page_strict_roots"],
            df["B2"]["n_roots"],
            df["B2"]["jump_5page_strict_roots"] / df["B2"]["n_roots"],
            "strict_root_pass_rate",
            f"Stage 19A Track 19A {var_key} Diag2 dev_gate64 B2 5-page jump",
            f"{df['B2']['jump_5page_strict_roots']}/64 strict on 5-page jump.",
        )
        add(
            f"S19A_{tag}_DEV64_B2_COMP",
            "OBSERVED",
            p_s19_a,
            "stage19_dev_gate64",
            "strict_roots",
            df["B2"]["comp_2part_strict_roots"],
            df["B2"]["n_roots"],
            df["B2"]["comp_2part_strict_roots"] / df["B2"]["n_roots"],
            "strict_root_pass_rate",
            f"Stage 19A Track 19A {var_key} Diag2 dev_gate64 B2 2-hop composition",
            f"{df['B2']['comp_2part_strict_roots']}/64 strict (B2 overall strict={df['B2']['strict_roots']}/64, queries={df['B2']['query_correct']}/{df['B2']['query_total']}); triggered NOT_RUN_EARLY_GATE.",
        )
        add(
            f"S19A_{tag}_ENG8_STRICT",
            "OBSERVED",
            p_s19_a,
            "stage19_eng8",
            "strict_roots",
            eng["strict_2x2_selective_roots"],
            eng["n_roots"],
            eng["strict_2x2_selective_roots"] / eng["n_roots"],
            "strict_2x2_selective_rate",
            f"Stage 19A Track 19A {var_key} ENG-8 regression-only stress set",
            f"{eng['strict_2x2_selective_roots']}/8 strict 2x2 selective (row_perm={eng['row_permutation_invariant_ok']}/8, uncertain_abst={eng['recalculated_uncertain_abstain_ok']}/8).",
        )
        add(
            f"S19A_{tag}_DIAG2_FINAL_LOSS",
            "OBSERVED",
            p_s19_a,
            "stage19_dev_gate64",
            "nats",
            None,
            None,
            loss_d2,
            "mean_final_train_loss",
            f"Stage 19A Track 19A {var_key} Diag2 final training loss",
            f"Observed={loss_d2:.6f} vs ln(4)/12={math.log(4.0)/12.0:.6f} (delta={loss_d2 - math.log(4.0)/12.0:+.6f}).",
        )

    ln4_over_12 = math.log(4.0) / 12.0
    add(
        "S19A_RECON_LOSS_VS_LN4_OVER_12",
        "DERIVED",
        p_s19_a,
        "stage19_dev_gate64",
        "nats",
        None,
        None,
        ln4_over_12,
        "theoretical_b2_comp_uniform_plateau_ln4_over_12",
        "Arithmetic reconciliation of Stage 19A Diag2 loss against ln(4)/12",
        (
            f"ln(4)/12 = {ln4_over_12:.8f}; Attn delta = {d19_a['attempts']['attn']['diag2']['train']['mean_final_loss'] - ln4_over_12:+.6f}, "
            f"AttnMLP delta = {d19_a['attempts']['attn_mlp']['diag2']['train']['mean_final_loss'] - ln4_over_12:+.6f}. "
            "Mandatory Astra 6.3 sec 2.3 downgrade: numerically consistent with B2-comp uniform plateau, NOT a formal uniqueness proof."
        ),
    )

    p_s19_b = "research/stage19_routec_bcont/results/colab_bf16/s19_track19b_diag.json"
    d19_b = loader.load_json(p_s19_b)
    rnd_loss = float(d19_b["attempts"]["rnd"]["stage1_atomic"]["train"]["mean_final_loss"])
    svd_loss = float(d19_b["attempts"]["svd"]["stage1_atomic"]["train"]["mean_final_loss"])
    exact_svd_rnd = svd_loss / rnd_loss
    rounded_svd_rnd = round(svd_loss, 4) / round(rnd_loss, 4)
    rnd_gate = d19_b["attempts"]["rnd"]["stage1_atomic"]["gate"]
    svd_gate = d19_b["attempts"]["svd"]["stage1_atomic"]["gate"]

    add(
        "S19B_RND_STAGE1_LOSS",
        "OBSERVED",
        p_s19_b,
        "stage19_atomic_fit_diag",
        "nats",
        None,
        None,
        rnd_loss,
        "stage1_mean_final_loss",
        "Stage 19B pure continuous RND Stage-1 atomic training loss (192 steps)",
        f"Exact unrounded={rnd_loss:.6f}; fit16 atomic flip gate failed (B1={rnd_gate['B1_atomic_flip_ok']}/16, B_ABST={rnd_gate['B_ABST_atomic_flip_ok']}/16, B2={rnd_gate['B2_atomic_flip_ok']}/16).",
    )
    add(
        "S19B_SVD_STAGE1_LOSS",
        "OBSERVED",
        p_s19_b,
        "stage19_atomic_fit_diag",
        "nats",
        None,
        None,
        svd_loss,
        "stage1_mean_final_loss",
        "Stage 19B pure continuous SVD Stage-1 atomic training loss (192 steps)",
        f"Exact unrounded={svd_loss:.6f}; fit16 atomic flip gate failed (B1={svd_gate['B1_atomic_flip_ok']}/16, B_ABST={svd_gate['B_ABST_atomic_flip_ok']}/16, B2={svd_gate['B2_atomic_flip_ok']}/16).",
    )
    add(
        "S19B_RECON_SVD_OVER_RND_EXACT_VS_ROUNDED",
        "DERIVED",
        p_s19_b,
        "stage19_atomic_fit_diag",
        "ratio",
        svd_loss,
        rnd_loss,
        exact_svd_rnd,
        "svd_to_rnd_stage1_loss_ratio_exact",
        "Mandatory arithmetic reconciliation: Stage 19B SVD/RND unrounded vs 4-dp displayed ratio",
        (
            f"Exact unrounded: {svd_loss:.6f} / {rnd_loss:.6f} = {exact_svd_rnd:.6f}x (10.6377x); "
            f"4-decimal displayed ratio: {round(svd_loss, 4):.4f} / {round(rnd_loss, 4):.4f} = {rounded_svd_rnd:.6f}x (10.6195x); "
            f"discrepancy = {exact_svd_rnd - rounded_svd_rnd:+.6f}x. "
            "Mandatory Astra 6.3 sec 2.3 downgrade: geometric + training co-occurrence only; both failed Stage-1 flip gate."
        ),
    )

    p_s19_sum = "research/stage19_routec_bcont/results/colab_bf16/stage19_summary.json"
    d19_sum = loader.load_json(p_s19_sum)
    add(
        "S19_COLAB_L4_NET_CU",
        "OBSERVED",
        p_s19_sum,
        "stage19_session_accounting",
        "compute_units",
        None,
        None,
        d19_sum["cu_accounting"]["net_session_spend_cu"],
        "net_session_cu_spent",
        "Stage 19 Colab L4 BF16 session CU spend",
        f"Session {d19_sum['cu_accounting']['balance_before_session_cu']:.2f} -> {d19_sum['cu_accounting']['balance_after_cu']:.2f} = {d19_sum['cu_accounting']['net_session_spend_cu']:.2f} CU (since Stage 18: {d19_sum['cu_accounting']['net_since_stage18_cu']:.2f} CU); blind untouched.",
    )

    # ------------------------------------------------------------------
    # 6. Stage 20A/B Live L4 BF16 Outcomes (Zero Blind Leakage)
    # ------------------------------------------------------------------
    p_s20_d0 = "research/stage20_rcg_rnd/results/colab_bf16/arm_A/d0_receipt.json"
    d20_d0 = loader.load_json(p_s20_d0)
    c256 = d20_d0["checks"]["256"]
    for panel in ("AB", "B1", "B2"):
        add(
            f"S20A_D0_STEP256_{panel}",
            "OBSERVED",
            p_s20_d0,
            "stage20_d0_fit16",
            "strict_roots",
            c256[panel],
            16,
            c256[panel] / 16.0,
            "strict_root_pass_rate",
            f"Stage 20A Arm A D0 capacity gate step 256 ({panel})",
            f"{c256[panel]}/16 (threshold >= 15/16); status={d20_d0['status']}; step128=(AB:{d20_d0['checks']['128']['AB']}, B1:{d20_d0['checks']['128']['B1']}, B2:{d20_d0['checks']['128']['B2']}); blind untouched.",
        )

    p_s20_b = "research/stage20_rcg_rnd/results/colab_bf16/arm_B/diag_receipt.json"
    d20_b = loader.load_json(p_s20_b)
    b_full = d20_b["atomic_val_full"]
    b_k = d20_b["atomic_val_correct"]
    b_n = d20_b["atomic_val_total"]
    add(
        "S20B_ATOMIC_VAL32_STRICT",
        "OBSERVED",
        p_s20_b,
        "stage20_atomic_val32",
        "strict_paired_roots",
        b_k,
        b_n,
        b_k / b_n,
        "strict_paired_pass_rate",
        "Stage 20B frozen-RND S1 held-out in-distribution atomic_val (n=32)",
        (
            f"{b_k}/{b_n} = {100.0 * b_k / b_n:.3f}% (SIGN={b_full['per_class_pass']['SIGN']}/8, "
            f"PHASE={b_full['per_class_pass']['PHASE']}/8, JUMP={b_full['per_class_pass']['JUMP']}/8, "
            f"AXIS={b_full['per_class_pass']['AXIS']}/8; required >= 29/32 -> STOP_ATOMIC_ID); "
            f"POWER_68={d20_b['atomic_val_power_68']['strict_pass']}/32, NULL_68={d20_b['atomic_val_null_68']['strict_pass']}/32, "
            f"bypass={d20_b['bypass_s1']['max_abs_diff']}. Split permanently frozen as historical regression."
        ),
    )
    for cls in ("SIGN", "PHASE", "JUMP", "AXIS"):
        k_cls = b_full["per_class_pass"][cls]
        n_cls = b_full["per_class_total"][cls]
        add(
            f"S20B_ATOMIC_VAL32_{cls}",
            "OBSERVED",
            p_s20_b,
            "stage20_atomic_val32",
            "strict_paired_roots",
            k_cls,
            n_cls,
            k_cls / n_cls,
            "strict_paired_pass_rate",
            f"Stage 20B atomic_val32 per-class breakdown ({cls})",
            f"{k_cls}/{n_cls} strict paired passes on {cls}.",
        )

    pgf_20b = exact_pgf_stage20b_tail(b_k)
    add(
        "S20B_RECON_ATOMIC_VAL32_EXACT_PGF_P",
        "DERIVED",
        p_s20_b,
        "stage20_atomic_val32",
        "p_value",
        b_k,
        b_n,
        pgf_20b["p_tail_float"],
        "exact_pgf_upper_tail_p_independent_uniform_null",
        "Mandatory arithmetic reconciliation: exact PGF p-value for Stage 20B 9/32 = 28.125%",
        (
            f"9/32 = 28.125% vs independent uniform paired null (8x1/4 SIGN, 8x1/9 AXIS, 8x1/16 PHASE, 8x1/25 JUMP): "
            f"E[X] = {pgf_20b['null_expected_fraction']} = {pgf_20b['null_expected_float']:.6f}/32; "
            f"exact P(X >= 9) = {pgf_20b['p_tail_float']:.10f} (6dp: {pgf_20b['p_tail_float']:.6f}). "
            "Mandatory Astra 6.3 sec 2.3 downgrade: non-trivial vs independent uniform null, yet NOT stable decoding (9/32 < 29/32)."
        ),
    )

    p_s20_gpu = "research/stage20_rcg_rnd/results/colab_bf16/gpu_release_receipt.json"
    d20_gpu = loader.load_json(p_s20_gpu)
    cu_start = float(d20_gpu["cu_balance_start"])
    cu_end = float(d20_gpu["cu_balance_end"])
    cu_net = float(d20_gpu["cu_consumed_net"])
    cu_exact_diff = round(cu_start - cu_end, 6)
    add(
        "S20_RECON_COLAB_L4_CU_NET",
        "DERIVED",
        p_s20_gpu,
        "stage20_session_accounting",
        "compute_units",
        None,
        None,
        cu_exact_diff,
        "net_cu_reconciled_start_minus_end",
        "Mandatory arithmetic reconciliation: Stage 20A/B Colab L4 net CU spend",
        (
            f"Exact: {cu_start:.2f} - {cu_end:.2f} = {cu_exact_diff:.2f} CU (reported cu_consumed_net={cu_net:.2f} CU); "
            "plus 0.04 CU prior bootstrap retry = 5.72 CU total; active_sessions=0, zero_billing_verified=true."
        ),
    )

    p_s20_smoke = "research/stage20_rcg_rnd/results/colab_bf16/smoke_l4_receipt.json"
    d20_smoke = loader.load_json(p_s20_smoke)
    add(
        "S20_SMOKE_RND_BLIND_ANCHOR_ERR",
        "OBSERVED",
        p_s20_smoke,
        "stage20_l4_smoke",
        "max_abs_error",
        None,
        None,
        d20_smoke["rnd_frontend_audit"]["blind_anchor_u24_recovery_max_err"],
        "bf16_blind_anchor_u24_recovery_max_abs_err",
        "Stage 20 L4 BF16 smoke RND blind-anchor recovery audit",
        f"Max abs err={d20_smoke['rnd_frontend_audit']['blind_anchor_u24_recovery_max_err']:.6f} <= 0.05; deceptive_bypass={d20_smoke['deceptive_bypass']['max_abs_diff']}.",
    )
    add(
        "S20B_ATOMIC_VAL32_POWER68_CONTROL",
        "OBSERVED",
        p_s20_b,
        "stage20_atomic_val32",
        "strict_paired_roots",
        d20_b["atomic_val_power_68"]["strict_pass"],
        d20_b["atomic_val_power_68"]["n_roots"],
        d20_b["atomic_val_power_68"]["strict_pass"] / d20_b["atomic_val_power_68"]["n_roots"],
        "power_68_negative_control_pass_rate",
        "Stage 20B POWER_68 hard negative control on atomic_val32",
        "0/32 strict passes (NULL_68=0/32, ctrl_twin_identical_all=true). Mandatory Astra 6.3 sec 2.3 downgrade: necessary negative control, NOT sufficient causal attribution.",
    )

    # ------------------------------------------------------------------
    # 7. Stage 20C Locked 3,456-Root CPU Physical Operator Pre-Audit
    # ------------------------------------------------------------------
    p_s20c = "research/stage20_pairformer_cpu/results/stage20c_results.json"
    d20c = loader.load_json(p_s20c)
    s20c_sum = d20c["summary"]
    add(
        "S20C_EM2_MIN_JOINT_STRICT",
        "OBSERVED",
        p_s20c,
        "stage20c_grid_18x3x64",
        "strict_roots",
        s20c_sum["primary_F_MF_EM2_min_joint_disc_strict"],
        64,
        s20c_sum["primary_F_MF_EM2_min_joint_disc_strict"] / 64.0,
        "min_strict_root_pass_rate_across_54_cells",
        "Stage 20C F/MF/EM2 across all 54 (grid, panel) cells + 18 C2 CF cells (3,456 synthetic CPU roots)",
        (
            f"Min loc={s20c_sum['primary_F_MF_EM2_min_loc_strict']}/64, min joint={s20c_sum['primary_F_MF_EM2_min_joint_disc_strict']}/64, "
            f"min C2 CF={s20c_sum['primary_F_MF_EM2_min_c2_cf_strict']}/64 (verdict={d20c['verdict']}). "
            "Mandatory Astra 6.3 sec 2.3 downgrade: exact 54/54 ceiling tie with SINGER and EDGE ([0,0,0,64], p=1.0); "
            "superiority holds ONLY over RAW (g=4 C2), LAG1, Q4 (0 dB), LOOP_ONLY, and B0_phys."
        ),
    )
    add(
        "S20C_EM2_VS_SINGER_CEILING_TIES",
        "OBSERVED",
        p_s20c,
        "stage20c_grid_18x3x64",
        "cell_panels",
        s20c_sum["em2_vs_singer_across_54_cell_panels"]["ceiling_tie"],
        54,
        s20c_sum["em2_vs_singer_across_54_cell_panels"]["ceiling_tie"] / 54.0,
        "ceiling_tie_fraction",
        "Stage 20C F/MF/EM2 vs F/MF/SINGER across 54 (grid, panel) cells",
        "54/54 exact ceiling ties (em2_higher=0, singer_higher=0, total_net_diff=0); identical 54/54 tie vs EDGE.",
    )
    g4_20db = [
        c for c in d20c["grid_cells"] if abs(c["g_rad"] - 4.0) < 1e-9 and c["snr_db"] == 20
    ][0]
    raw_mc = g4_20db["panels"]["C2"]["paired_mcnemar"]["F_MF_EM2_vs_RAW_EM2"]
    add(
        "S20C_MF_VS_RAW_C2_G4_20DB_MCNEMAR_P",
        "OBSERVED",
        p_s20c,
        "stage20c_grid_18x3x64",
        "p_value",
        raw_mc["proposed_k"],
        raw_mc["n"],
        raw_mc["exact_mcnemar_p"],
        "exact_mcnemar_p_mf_vs_raw",
        "Stage 20C cross-derotator separation on C2 at g=4.0 rad, SNR=20 dB",
        f"F/MF/EM2={raw_mc['proposed_k']}/64 vs F/RAW/EM2={raw_mc['baseline_k']}/64 (and B0_phys={g4_20db['panels']['C2']['references']['B0_phys_F_joint_strict']}/64); exact McNemar p={raw_mc['exact_mcnemar_p']:.4e}.",
    )
    add(
        "S20C_F_MF_EM2_LATENCY_P50_MS",
        "OBSERVED",
        p_s20c,
        "stage20c_grid_18x3x64",
        "milliseconds_per_page",
        None,
        64,
        d20c["runtime_environment"]["single_thread_latency"]["F_MF_EM2_p50_ms"],
        "single_thread_batch1_cpu_latency_p50_ms",
        "Stage 20C single-thread CPU latency (batch=1, 64 C2 pages, 0.0 GPU CU)",
        f"p50={d20c['runtime_environment']['single_thread_latency']['F_MF_EM2_p50_ms']:.2f} ms, p95={d20c['runtime_environment']['single_thread_latency']['F_MF_EM2_p95_ms']:.2f} ms, mean={d20c['runtime_environment']['single_thread_latency']['F_MF_EM2_mean_ms']:.2f} ms.",
    )
    neg_20c = d20c["negatives_stress_invariance_and_host_audit"]
    add(
        "S20C_SUITE2_EDGE_DEFECT_DETECTED",
        "OBSERVED",
        p_s20c,
        "stage20c_neg_suites_1_to_5",
        "paired_roots",
        neg_20c["suite2_edge_defect_01i"]["paired_clean_and_defect_detected"],
        neg_20c["suite2_edge_defect_01i"]["n_roots"],
        neg_20c["suite2_edge_defect_01i"]["paired_clean_and_defect_detected"]
        / neg_20c["suite2_edge_defect_01i"]["n_roots"],
        "edge_defect_loop_only_detection_rate",
        "Stage 20C Suite 2 edge-space (0,1)*i non-IQ defect control",
        "64/64 paired clean-vs-defect detection by LOOP_ONLY; affected |1-W|=1.4142, unaffected=0.0.",
    )
    add(
        "S20C_HOST_ADAPTER_BF16_RECOVERY_ERR",
        "OBSERVED",
        p_s20c,
        "stage20c_neg_suites_1_to_5",
        "max_abs_error",
        None,
        neg_20c["host_adapter_tensor_audit"]["n_roots_audited"],
        neg_20c["host_adapter_tensor_audit"]["max_bf16_recovery_abs_err"],
        "frozen_12row_host_adapter_bf16_recovery_err",
        "Stage 20C frozen 12-row 307->2560 BF16 host adapter tensor audit (0 trainable params)",
        f"max_bf16_recovery_abs_err={neg_20c['host_adapter_tensor_audit']['max_bf16_recovery_abs_err']:.6f} <= 0.05; global U(1) diff=0.0; POWER0/POWERR/NULL 16/16 byte-identical.",
    )
    add(
        "S20C_SUITE5_SINGLE_SLOT_FADING_HONEST_ABSTAIN",
        "OBSERVED",
        p_s20c,
        "stage20c_neg_suites_1_to_5",
        "strict_roots",
        neg_20c["suite5_stress_map_no_gate"]["single_slot_fading"]["F_MF_EM2_clean_and_faded_jump_joint"],
        neg_20c["suite5_stress_map_no_gate"]["single_slot_fading"]["n_roots"],
        neg_20c["suite5_stress_map_no_gate"]["single_slot_fading"]["F_MF_EM2_clean_and_faded_jump_joint"]
        / neg_20c["suite5_stress_map_no_gate"]["single_slot_fading"]["n_roots"],
        "single_slot_fading_strict_pass_rate",
        "Stage 20C Suite 5 no-gate honest stress map: single-slot fading (amp 0.25..0.60)",
        "F/MF/EM2=0/64 (0 false accepts; explicit psi>=0.20*max_psi gate rejects faded slot) vs K/MF/EM2=64/64; gap=0/1 stress F/MF/EM2=64/64 vs B0_phys=0/64.",
    )

    # ------------------------------------------------------------------
    # 8. Stage 21-O Historical Offline PlutoSDR / CTTC USRP X310 Archive Audit
    # ------------------------------------------------------------------
    p_s21 = "research/stage21_realrf_archive/results/stage21_o_results.json"
    d21 = loader.load_json(p_s21)
    p1_counts = d21["part1_archive_intake_sec7"]["fixture_checks"]["exact_complex_entry_counts"]
    cttc_oc = d21["part2_o_tables_and_antishortcut_sec7_sec82"]["o_corrected_sec7"][
        "cttc_x310_9fold_cyclic_loco"
    ]
    pluto_oc = d21["part2_o_tables_and_antishortcut_sec7_sec82"]["o_corrected_sec7"][
        "pluto_850_20col_clustered"
    ]
    p_stress = pluto_oc["calibrated_stress_table"]
    p_arms = p_stress["matched_k_billing_controls"]["arms"]
    anti_cttc = d21["part2_o_tables_and_antishortcut_sec7_sec82"]["two_level_anti_shortcut_audit_sec82"][
        "cttc_x310"
    ]["ser_ge_0p05"]
    p3_s21 = d21["part3_lv5_identifiability_and_frechet_sec91_sec92"]

    add(
        "S21O_COMPLEX_ENTRIES_COMBINED",
        "OBSERVED",
        p_s21,
        "stage21_o_archive_intake",
        "complex_entries",
        p1_counts["combined_total_complex_entries"],
        None,
        p1_counts["combined_total_complex_entries"],
        "archive_complex_entry_count",
        "HISTORICAL_OFFLINE_ARCHIVE PlutoSDR + CTTC USRP X310 complex entry count",
        f"Pluto complex128={p1_counts['pluto_complex128_entries']} + CTTC complex64={p1_counts['cttc_total_complex64_entries']}; oversampled/filtered archive entries, NOT independent samples.",
    )
    add(
        "S21O_CTTC_POOLED_R_AUROC_SER05",
        "OBSERVED",
        p_s21,
        "stage21_o_cttc_9fold_cyclic_loco",
        "auroc",
        None,
        cttc_oc["protocol_geometry"]["n_test_packets_total"],
        cttc_oc["pooled_and_per_freq_metrics"]["r"]["overall_auroc_ser_ge_0p05"],
        "pooled_auroc_ser_ge_0p05",
        "HISTORICAL_OFFLINE_ARCHIVE CTTC USRP X310 9-fold cyclic LOCO r (dd_unit)",
        (
            f"AUROC(SER>=0.05)={cttc_oc['pooled_and_per_freq_metrics']['r']['overall_auroc_ser_ge_0p05']:.6f}, "
            f"AUROC(FER)={cttc_oc['pooled_and_per_freq_metrics']['r']['overall_auroc_fer']:.6f}, "
            f"ECE={cttc_oc['pooled_and_per_freq_metrics']['r']['overall_ece_10bin_ser_ge_0p05']:.6f} "
            f"(vs dd_evm ECE={cttc_oc['pooled_and_per_freq_metrics']['dd_evm']['overall_ece_10bin_ser_ge_0p05']:.6f}), "
            f"effective_coverage={cttc_oc['protocol_geometry']['effective_coverage_p1']:.4f}. Non-blind ARCHIVE_REPLAY."
        ),
    )
    cttc_f4 = [
        f for f in cttc_oc["per_fold_9capture_loco"] if f["test_capture_id"] == "f708_snr10_QPSK"
    ][0]
    add(
        "S21O_CTTC_F708_SNR10_FER_AUROC",
        "OBSERVED",
        p_s21,
        "stage21_o_cttc_9fold_cyclic_loco",
        "auroc",
        None,
        cttc_f4["n_test"],
        cttc_f4["scores"]["r"]["auroc_fer"],
        "within_capture_fer_auroc",
        "HISTORICAL_OFFLINE_ARCHIVE CTTC f708_snr10 within-capture USRP beat-spur FER AUROC",
        f"r FER AUROC={cttc_f4['scores']['r']['auroc_fer']:.6f} vs dd_evm={cttc_f4['scores']['dd_evm']['auroc_fer']:.6f} (+{(cttc_f4['scores']['r']['auroc_fer'] - cttc_f4['scores']['dd_evm']['auroc_fer']) * 100.0:.2f} pp).",
    )
    add(
        "S21O_CTTC_MATCHED_K_SER_SATURATED",
        "OBSERVED",
        p_s21,
        "stage21_o_cttc_9fold_cyclic_loco",
        "ser",
        cttc_oc["matched_k_billing_controls"]["total_billed_reads_k"],
        cttc_oc["matched_k_billing_controls"]["n_total_items"],
        cttc_oc["matched_k_billing_controls"]["arms"]["WILSON_REPLAY"]["ser"],
        "matched_k_pooled_ser",
        "HISTORICAL_OFFLINE_ARCHIVE CTTC single-capture cyclic LOCO matched-k honest finding",
        "Under single-capture cyclic calibration, 6/9 captures trigger 100% and 3/9 trigger 0% (1416/2124=66.67%), so WILSON_REPLAY = FIXED_FIRST_K = RANDOM_WOR_1024 = HINDSIGHT = 0.134212 (vs NO_READ 0.173982).",
    )
    p_nat = pluto_oc["natural_unmodified_table"]
    add(
        "S21O_PLUTO_NATURAL_SER_P1",
        "OBSERVED",
        p_s21,
        "stage21_o_pluto_natural_2040",
        "ser",
        0,
        p_nat["n_test"],
        p_nat["test_ser_p1"],
        "natural_unmodified_ser_p1",
        "HISTORICAL_OFFLINE_ARCHIVE PlutoSDR natural unmodified test split [5040,7080)",
        f"SER=0.0, FER=0.0, coverage=1.0; SER>=0.05 and FER AUROC strictly NA; separate top-25% EVM diagnostic AUROC={p_nat['test_top25pct_evm_diagnostic_auroc']:.6f}.",
    )
    add(
        "S21O_PLUTO_STRESS_R_AUROC_SER05",
        "OBSERVED",
        p_s21,
        "stage21_o_pluto_stress_2040",
        "auroc",
        None,
        p_stress["n_test"],
        p_stress["scores"]["r"]["auroc_ser_ge_0p05"],
        "auroc_ser_ge_0p05",
        "HISTORICAL_OFFLINE_ARCHIVE PlutoSDR calibrated stress (2,040 cols, 102 batches)",
        f"r AUROC(SER>=0.05)={p_stress['scores']['r']['auroc_ser_ge_0p05']:.6f}, FER={p_stress['scores']['r']['auroc_fer']:.6f}, ECE={p_stress['scores']['r']['ece_10bin_ser_ge_0p05']:.6f} (vs dd_evm ECE={p_stress['scores']['dd_evm']['ece_10bin_ser_ge_0p05']:.6f}).",
    )
    w_ser = float(p_arms["WILSON_REPLAY"]["ser"])
    r_ser = float(p_arms["RANDOM_WOR_1024"]["ser_mean"])
    pluto_exact_diff = r_ser - w_ser
    pluto_6dp_diff = round(r_ser, 6) - round(w_ser, 6)
    add(
        "S21O_PLUTO_STRESS_WILSON_REPLAY_SER",
        "OBSERVED",
        p_s21,
        "stage21_o_pluto_stress_2040",
        "ser",
        p_arms["WILSON_REPLAY"]["total_billed_reads"],
        p_stress["n_test"],
        w_ser,
        "matched_k_wilson_replay_ser",
        "HISTORICAL_OFFLINE_ARCHIVE PlutoSDR calibrated stress matched-k WILSON_REPLAY",
        f"Exact SER={w_ser:.12f} (6dp: {w_ser:.6f}) at k=474/2040 (23.24%); NO_READ={p_arms['NO_READ']['ser']:.6f}, FIXED_FIRST_K={p_arms['FIXED_FIRST_K']['ser']:.6f}, HINDSIGHT={p_arms['HINDSIGHT_TRUE_GAIN_UPPER_BOUND']['ser_upper_bound']:.6f}.",
    )
    add(
        "S21O_PLUTO_STRESS_RANDOM_WOR_SER",
        "OBSERVED",
        p_s21,
        "stage21_o_pluto_stress_2040",
        "ser",
        p_arms["RANDOM_WOR_1024"]["total_billed_reads"],
        p_stress["n_test"],
        r_ser,
        "matched_k_random_wor_1024_ser_mean",
        "HISTORICAL_OFFLINE_ARCHIVE PlutoSDR calibrated stress matched-k RANDOM_WOR_1024",
        f"Exact SER mean={r_ser:.12f} (6dp: {r_ser:.6f}), 95% interval [{p_arms['RANDOM_WOR_1024']['ser_q025_q975'][0]:.6f}, {p_arms['RANDOM_WOR_1024']['ser_q025_q975'][1]:.6f}].",
    )
    add(
        "S21O_RECON_PLUTO_RANDOM_MINUS_WILSON_PP",
        "DERIVED",
        p_s21,
        "stage21_o_pluto_stress_2040",
        "ser_reduction",
        None,
        p_stress["n_test"],
        pluto_exact_diff,
        "random_wor_minus_wilson_replay_ser",
        "Mandatory arithmetic reconciliation: Pluto calibrated stress RANDOM_WOR_1024 - WILSON_REPLAY",
        (
            f"Exact float64: {r_ser:.12f} - {w_ser:.12f} = {pluto_exact_diff:.12f} ({pluto_exact_diff * 100.0:.6f} pp); "
            f"6dp rounded display: 0.181838 - 0.166814 = {pluto_6dp_diff:.6f} ({pluto_6dp_diff * 100.0:.4f} pp); "
            "2dp prose display = 1.50 pp. ARCHIVE_REPLAY only; zero fresh OTA claim."
        ),
    )
    add(
        "S21O_CTTC_LEVEL1_ZERO_PHASE_AUROC",
        "OBSERVED",
        p_s21,
        "stage21_o_cttc_9fold_cyclic_loco",
        "auroc",
        None,
        2124,
        anti_cttc["level1_fixed_window_operator_entry"]["zero_phase_dd_unit"]["auroc"],
        "level1_zero_phase_dd_unit_auroc",
        "Stage 21-O sec 8.2 Two-Level Anti-Shortcut Audit (CTTC SER>=0.05)",
        (
            f"Level 1 ZERO_PHASE=0.500000 (PASS); Level 2 literal sec 8.2 ZERO_PHASE={anti_cttc['level2_raw_iq_full_sec82_receiver']['zero_phase_dd_unit']['auroc']:.6f} "
            f"(cov={anti_cttc['level2_raw_iq_full_sec82_receiver']['zero_phase_effective_coverage']:.4f}, FAIL-CLOSED due to complex LS dc0 + header gate); "
            "Level 2 phase-pure diagnostic restores exact 0.500000 at 100% coverage."
        ),
    )
    add(
        "S21O_LV5_R26_CERT_ALPHA_0P025_D015",
        "OBSERVED",
        p_s21,
        "stage21_o_lv5_exact_certificates",
        "sample_size_N",
        p3_s21["sec_9_1_r22_r26_exact"]["r26_frechet_and_bh_certificates"]["alpha_0p025"]["d_0p15"][
            "contract_N"
        ],
        None,
        p3_s21["sec_9_1_r22_r26_exact"]["r26_frechet_and_bh_certificates"]["alpha_0p025"]["d_0p15"][
            "contract_N"
        ],
        "r26_certified_sample_size_N",
        "Stage 21-O sec 9.1 R26 Frechet/BH certificate at alpha=0.025, d=0.15",
        "Verified N=2,703 (d=0.15) and N=8,689 (d=0.50) at alpha=0.025; N=3,630 and N=11,746 at alpha=1/600.",
    )
    add(
        "S21O_LV5_R27_REAL_USRP_3W_CHI2_P",
        "OBSERVED",
        p_s21,
        "stage21_o_cttc_usrp_lv5",
        "p_value",
        None,
        None,
        p3_s21["real_usrp_x310_lv5_verification"]["r27_real_usrp_matched_2w_vs_3w"][
            "three_witness_chi2_p"
        ],
        "three_witness_chi2_p_value",
        "Stage 21-O sec 9.2 real USRP X310 3-witness vs 2-witness separation",
        (
            f"3-witness chi2 p={p3_s21['real_usrp_x310_lv5_verification']['r27_real_usrp_matched_2w_vs_3w']['three_witness_chi2_p']:.6f} "
            f"vs 2-witness chi2 p={p3_s21['real_usrp_x310_lv5_verification']['r27_real_usrp_matched_2w_vs_3w']['two_witness_chi2_p']:.6f}; "
            "common-fault 3-copy fails closed (MODEL_UNKNOWN) even at 100% agreement."
        ),
    )

    # ------------------------------------------------------------------
    # 9. Formally Proved Cloud Lean 4.36.0 Milestones (Static Scan + CI Anchors)
    # ------------------------------------------------------------------
    s20_lean = [f for f in formal_map["files"] if f["file_path"] == "research/stage20_rcg_rnd/formal/Stage20_Locked.lean"][0]
    s21_lean = [f for f in formal_map["files"] if f["file_path"] == "research/stage20_rcg_rnd/formal/Stage21_LV5.lean"][0]
    s19_lean = [f for f in formal_map["files"] if f["file_path"] == "research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean"][0]

    add(
        "FORMAL_STAGE20_LOCKED_THEOREMS",
        "FORMALLY_PROVED",
        s20_lean["file_path"],
        "cloud_ci_run_50237236911",
        "theorems",
        s20_lean["theorem_count"],
        s20_lean["theorem_count"],
        s20_lean["theorem_count"],
        "headline_theorem_count",
        "Cloud Lean 4.36.0 Run 50237236911 (109ed661) Stage20_Locked.lean",
        f"7 headline theorems + {s20_lean['lemma_count']} helper lemmas ({s20_lean['total_loc']} LOC), 0 sorry, strict 3-axiom whitelist.",
    )
    add(
        "FORMAL_STAGE21_LV5_THEOREMS",
        "FORMALLY_PROVED",
        s21_lean["file_path"],
        "cloud_ci_run_50237236911",
        "theorems",
        s21_lean["theorem_count"],
        s21_lean["theorem_count"],
        s21_lean["theorem_count"],
        "headline_theorem_count",
        "Cloud Lean 4.36.0 Run 50237236911 (109ed661) Stage21_LV5.lean",
        f"5 headline theorems + {s21_lean['lemma_count']} helper lemmas ({s21_lean['total_loc']} LOC), 0 sorry, strict 3-axiom whitelist; combined with Stage20_Locked = 12 FORMAL_OK theorems.",
    )
    add(
        "FORMAL_STAGE19_20_EM_THEOREMS",
        "FORMALLY_PROVED",
        s19_lean["file_path"],
        "cloud_ci_run_50074071574",
        "theorems",
        s19_lean["theorem_count"],
        s19_lean["theorem_count"],
        s19_lean["theorem_count"],
        "headline_theorem_count",
        "Cloud Lean 4.36.0 Run 50074071574 (b46171b4) Stage19_20_EMTheorems.lean",
        f"7 headline theorems + {s19_lean['lemma_count']} helper lemmas ({s19_lean['total_loc']} LOC), 0 sorry, strict 3-axiom whitelist.",
    )

    # ------------------------------------------------------------------
    # 10. Explicit PENDING Placeholders for All 10 Stage 22 Endpoints
    # ------------------------------------------------------------------
    pending_specs = [
        (
            "Stage22A_D0R",
            "stage22_d0r_fit16",
            "strict_roots",
            16,
            "d0r_repaired_capacity_gate_strict_pass_rate",
            "Stage 22A Fleet-A repaired D0-R capacity gate (B-Struct staged S1->S2 / teacher-forced SUM)",
            "PENDING execution on Stage 22A GPU track; zero observed data.",
        ),
        (
            "Stage22A_B2_COMP",
            "stage22_dev_gate64",
            "strict_roots",
            64,
            "b2_comp_2hop_strict_pass_rate",
            "Stage 22A Fleet-A 2-hop modular phase composition gate (B2-comp)",
            "PENDING execution; supersedes Stage 19A 3/64 (Attn) and 4/64 (AttnMLP) bottleneck.",
        ),
        (
            "Stage22A_NONDEG64",
            "stage22_b2_nondeg64",
            "strict_roots",
            64,
            "b2_nondeg64_strict_pass_rate",
            "Stage 22A Fleet-A new non-degenerate 4-slot composition split (zero edge 0->3 parity leak)",
            "PENDING execution; fresh Stage 22 split disjoint from Stages 15-20.",
        ),
        (
            "Stage22A_CF64",
            "stage22_cf64",
            "strict_roots",
            64,
            "cf64_counterfactual_strict_pass_rate",
            "Stage 22A Fleet-A counterfactual intervention gate (CF64)",
            "PENDING execution; paired counterfactual intervention veto.",
        ),
        (
            "Stage22A_ENG8",
            "stage22_eng8_regression",
            "strict_roots",
            8,
            "eng8_regression_stress_strict_rate",
            "Stage 22A Fleet-A ENG-8 selective 2x2 invariance regression-only stress set",
            "PENDING execution; explicitly classified regression-only stress set (not standalone inferential primary).",
        ),
        (
            "Stage22A_BLIND64",
            "stage22_blind64",
            "strict_roots",
            64,
            "sealed_blind64_strict_pass_rate",
            "Stage 22A Fleet-A one-shot sealed blind64 confirmatory evaluation",
            "PENDING execution; sealed HMAC keys strictly withheld until all pre-gates pass.",
        ),
        (
            "Stage22B_PHYS_HOST",
            "stage22_blind64",
            "strict_roots",
            64,
            "em2_physical_operator_to_host_strict_pass_rate",
            "Stage 22B Fleet-B Stage 20C EM2/MF physical operator coupled to frozen/adapted Qwen3.5-4B host",
            "PENDING execution; bridges C_READY CPU physical operator to end-to-end host inference.",
        ),
        (
            "Stage22C_C1_C2",
            "stage22_atomic_dev32",
            "strict_paired_roots",
            32,
            "continuous_c1_c2_atomic_dev32_pass_rate",
            "Stage 22C Fleet-C continuous interface C1/C2 development gate on fresh atomic_dev32",
            "PENDING execution; strictly disjoint from frozen historical stage20_atomic_val32.",
        ),
        (
            "Stage22C_ATOMIC_CONFIRM",
            "stage22_atomic_confirm32",
            "strict_paired_roots",
            32,
            "continuous_atomic_confirm32_pass_rate",
            "Stage 22C Fleet-C one-shot confirmatory atomic decoding on fresh atomic_confirm32",
            "PENDING execution; zero overlap with stage20_atomic_val32 or stage22_atomic_dev32.",
        ),
        (
            "Stage22C_COMPOSITION",
            "stage22_b2_nondeg64",
            "strict_roots",
            64,
            "continuous_interface_composition_pass_rate",
            "Stage 22C Fleet-C continuous interface multi-hop composition evaluation",
            "PENDING execution; gated behind Stage22C_ATOMIC_CONFIRM.",
        ),
    ]
    for cid, split, unit, denom, metric, scope, notes in pending_specs:
        add(cid, "PENDING", None, split, unit, None, denom, None, metric, scope, notes)

    return records


def write_sha256sums(evidence_dir: Path) -> Path:
    manifest_path = evidence_dir / "SHA256SUMS"
    files = sorted(
        (
            p
            for p in evidence_dir.rglob("*")
            if p.is_file()
            and p.name != "SHA256SUMS"
            and "__pycache__" not in p.parts
            and p.suffix != ".pyc"
        ),
        key=lambda p: p.relative_to(evidence_dir).as_posix(),
    )
    lines = [
        f"{sha256_file(p)}  {p.relative_to(evidence_dir).as_posix()}"
        for p in files
    ]
    write_lf_utf8(manifest_path, "\n".join(lines) + "\n")
    return manifest_path


def render_historical_evidence_markdown_tables(records: list[dict[str, Any]]) -> str:
    """Auto-generate publication-ready Markdown summary tables strictly from evidence.jsonl."""
    by_id = {r["claim_id"]: r for r in records}

    def fmt_frac(cid: str) -> str:
        r = by_id[cid]
        if r["numerator"] is not None and r["denominator"] is not None:
            pct = 100.0 * float(r["numerator"]) / float(r["denominator"])
            pct_str = f"{pct:.2f}%" if abs(pct * 100.0 - round(pct * 100.0)) < 1e-6 else f"{pct:.3f}%"
            return f"`{int(r['numerator'])}/{int(r['denominator'])}` ({pct_str})"
        return f"`{r['value']}`"

    def fmt_thm_count(cid: str) -> str:
        r = by_id[cid]
        return f"`{int(r['numerator'])}/{int(r['denominator'])}` theorems (`FORMAL_OK`)"

    def fmt_num(cid: str, digits: int = 6) -> str:
        r = by_id[cid]
        return f"`{float(r['value']):.{digits}f}`"

    lines = [
        "### Table H1 — Host & Continuous-Interface Empirical Progression (Stages 15–20B, Auto-Generated from `evidence.jsonl`)",
        "",
        "| Claim ID | Stage / Arm | Split | Metric | Exact Observed Value | Status | Source SHA-256 (12) |",
        "| :--- | :--- | :--- | :--- | :--- | :--- | :--- |",
    ]
    h1_rows = [
        ("S15_C5_0P5B_GATE0A_TEXT_DIRECT", "Stage 15 · Frozen 0.5B Gate 0a (Text Direct)", fmt_frac),
        ("S15_C5_0P5B_GATE0B_TEXT_NUMERIC", "Stage 15 · Frozen 0.5B Gate 0b (Text Im)", fmt_frac),
        ("S15_C5_0P5B_GATE3_ZEROSHOT", "Stage 15 · Frozen 0.5B Zero-Shot I/Q", fmt_frac),
        ("S16_T1_4B_GATE0B_NUMERIC", "Stage 16 T1 · Frozen Qwen3.5-4B Gate 0b", fmt_frac),
        ("S16_T1_4B_ZEROSHOT_BLIND", "Stage 16 T1 · Frozen Qwen3.5-4B Zero-Shot I/Q", fmt_frac),
        ("S16_T2_4B_BRIDGE_BLIND64", "Stage 16 T2 · Frozen 4B + 307D Per-Token Bridge", fmt_frac),
        ("S17_RB_BSTRUCT_FROZEN_B1", "Stage 17 RB · B0 B-Struct + Frozen 4B (B1)", fmt_frac),
        ("S17_RA_A1_STRICT64", "Stage 17 RA · Raw IQ + 3.15M 8L LoRA (A1)", fmt_frac),
        ("S18_RB_BDIAG1_STRICT16", "Stage 18 RB · B-Cont + 3.15M 8L LoRA (B-Diag-1)", fmt_frac),
        ("S18_POSTHOC_TESTX_BSTRUCT_DEV16", "Stage 18 Post-Hoc Test X · B-Struct + 3.15M 8L LoRA", fmt_frac),
        ("S19A_ATTN_DEV64_B1", "Stage 19A · B-Struct Attn 3.15M (B1)", fmt_frac),
        ("S19A_ATTN_DEV64_B_ABST", "Stage 19A · B-Struct Attn 3.15M (B_ABST)", fmt_frac),
        ("S19A_ATTN_DEV64_B2_JUMP", "Stage 19A · B-Struct Attn 3.15M (B2-jump)", fmt_frac),
        ("S19A_ATTN_DEV64_B2_COMP", "Stage 19A · B-Struct Attn 3.15M (B2-comp)", fmt_frac),
        ("S19A_ATTNMLP_DEV64_B2_COMP", "Stage 19A · B-Struct AttnMLP 7.67M (B2-comp)", fmt_frac),
        ("S19A_ATTN_ENG8_STRICT", "Stage 19A · B-Struct Attn ENG-8 (Regression Stress)", fmt_frac),
        ("S19B_RND_STAGE1_LOSS", "Stage 19B · Pure Continuous RND Stage-1 Loss", lambda c: fmt_num(c, 6)),
        ("S19B_SVD_STAGE1_LOSS", "Stage 19B · Pure Continuous SVD Stage-1 Loss", lambda c: fmt_num(c, 6)),
        ("S20A_D0_STEP256_AB", "Stage 20A · 10-ID SUM D0 step 256 (AB)", fmt_frac),
        ("S20A_D0_STEP256_B1", "Stage 20A · 10-ID SUM D0 step 256 (B1)", fmt_frac),
        ("S20A_D0_STEP256_B2", "Stage 20A · 10-ID SUM D0 step 256 (B2)", fmt_frac),
        ("S20B_ATOMIC_VAL32_STRICT", "Stage 20B · Frozen RND atomic_val32 (4x8)", fmt_frac),
    ]
    for cid, label, fn in h1_rows:
        r = by_id[cid]
        sha12 = (r["source_sha256"] or "null")[:12]
        lines.append(
            f"| `{cid}` | {label} | `{r['split']}` | `{r['metric']}` | {fn(cid)} | `{r['status']}` | `{sha12}` |"
        )

    lines.extend(
        [
            "",
            "### Table H2 — Physical Operator CPU Pre-Audit, Offline RF Archive & Exact Reconciliations (Stages 20C–21O, Auto-Generated from `evidence.jsonl`)",
            "",
            "| Claim ID | Domain / Audit | Split | Exact Value | Status | Source SHA-256 (12) |",
            "| :--- | :--- | :--- | :--- | :--- | :--- |",
        ]
    )
    h2_rows = [
        ("S20C_EM2_MIN_JOINT_STRICT", "Stage 20C · F/MF/EM2 min joint strict (54 cells; 54/54 tie w/ SINGER & EDGE)", fmt_frac),
        ("S20C_MF_VS_RAW_C2_G4_20DB_MCNEMAR_P", "Stage 20C · F/MF/EM2 vs F/RAW/EM2 at g=4.0 C2 (exact McNemar p)", lambda c: f"`{float(by_id[c]['value']):.4e}`"),
        ("S20C_F_MF_EM2_LATENCY_P50_MS", "Stage 20C · F/MF/EM2 CPU single-thread p50 latency (ms/page)", lambda c: fmt_num(c, 2)),
        ("S21O_COMPLEX_ENTRIES_COMBINED", "Stage 21-O · Verified Pluto + CTTC archive complex entries (non-i.i.d.)", lambda c: f"`{int(by_id[c]['value']):,}`"),
        ("S21O_CTTC_POOLED_R_AUROC_SER05", "Stage 21-O · CTTC USRP X310 9-fold LOCO r AUROC (SER>=0.05)", lambda c: fmt_num(c, 6)),
        ("S21O_CTTC_F708_SNR10_FER_AUROC", "Stage 21-O · CTTC f708_snr10 within-capture beat-spur FER AUROC", lambda c: fmt_num(c, 6)),
        ("S21O_PLUTO_STRESS_R_AUROC_SER05", "Stage 21-O · PlutoSDR calibrated stress r AUROC (SER>=0.05)", lambda c: fmt_num(c, 6)),
        ("S21O_PLUTO_STRESS_WILSON_REPLAY_SER", "Stage 21-O · PlutoSDR calibrated stress WILSON_REPLAY SER", lambda c: fmt_num(c, 6)),
        ("S21O_PLUTO_STRESS_RANDOM_WOR_SER", "Stage 21-O · PlutoSDR calibrated stress RANDOM_WOR_1024 SER", lambda c: fmt_num(c, 6)),
        ("S21O_RECON_PLUTO_RANDOM_MINUS_WILSON_PP", "Reconciliation · Pluto RANDOM - WILSON (exact vs 6dp 1.5024 pp)", lambda c: f"`{float(by_id[c]['value']):.6f}` (`{float(by_id[c]['value']) * 100.0:.4f} pp`)"),
        ("S19B_RECON_SVD_OVER_RND_EXACT_VS_ROUNDED", "Reconciliation · Stage 19B SVD/RND exact vs rounded (10.6377x vs 10.6195x)", lambda c: f"`{float(by_id[c]['value']):.4f}x`"),
        ("S20B_RECON_ATOMIC_VAL32_EXACT_PGF_P", "Reconciliation · Stage 20B 9/32 exact PGF p-value", lambda c: fmt_num(c, 6)),
        ("S20_RECON_COLAB_L4_CU_NET", "Reconciliation · Stage 20A/B Colab L4 net CU (2458.79 - 2453.11)", lambda c: f"`{float(by_id[c]['value']):.2f} CU`"),
        ("FORMAL_STAGE20_LOCKED_THEOREMS", "Cloud Lean 4.36.0 Run 50237236911 · Stage20_Locked.lean", fmt_thm_count),
        ("FORMAL_STAGE21_LV5_THEOREMS", "Cloud Lean 4.36.0 Run 50237236911 · Stage21_LV5.lean", fmt_thm_count),
    ]
    for cid, label, fn in h2_rows:
        r = by_id[cid]
        sha12 = (r["source_sha256"] or "null")[:12]
        lines.append(
            f"| `{cid}` | {label} | `{r['split']}` | {fn(cid)} | `{r['status']}` | `{sha12}` |"
        )
    return "\n".join(lines) + "\n"


PAPER_BEGIN_MARKER = "<!-- BEGIN AUTO-GENERATED EVIDENCE TABLES -->"
PAPER_END_MARKER = "<!-- END AUTO-GENERATED EVIDENCE TABLES -->"


def sync_paper_skeleton_tables(repo_root: Path, records: list[dict[str, Any]]) -> Path:
    paper_path = repo_root / "publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md"
    text = paper_path.read_text(encoding="utf-8")
    if PAPER_BEGIN_MARKER not in text or PAPER_END_MARKER not in text:
        raise ValueError(f"Auto-generated table markers missing in {paper_path}")
    before, rest = text.split(PAPER_BEGIN_MARKER, 1)
    _, after = rest.split(PAPER_END_MARKER, 1)
    tables_md = render_historical_evidence_markdown_tables(records).rstrip("\n")
    updated = f"{before}{PAPER_BEGIN_MARKER}\n{tables_md}\n{PAPER_END_MARKER}{after}"
    write_lf_utf8(paper_path, updated)
    return paper_path


def generate_all(
    repo_root: Path,
    *,
    write_sums: bool = False,
    sync_paper: bool = False,
) -> dict[str, Any]:
    repo_root = repo_root.resolve()
    out_dir = repo_root / "research/stage22_evidence"
    loader = RepoArchiveLoader(repo_root)

    formal_map = scan_formal_lean_files(repo_root)
    baseline_manifest = build_baseline_manifest(repo_root, loader)
    split_registry = build_split_registry()
    records = build_evidence_records(repo_root, loader, formal_map)

    write_lf_utf8(out_dir / "evidence.jsonl", dump_jsonl_canonical(records))
    write_lf_utf8(out_dir / "BASELINE_MANIFEST.json", dump_json_canonical(baseline_manifest))
    write_lf_utf8(out_dir / "SPLIT_REGISTRY.json", dump_json_canonical(split_registry))
    write_lf_utf8(out_dir / "FORMAL_THEOREM_MAP.json", dump_json_canonical(formal_map))

    if sync_paper:
        sync_paper_skeleton_tables(repo_root, records)
    if write_sums:
        write_sha256sums(out_dir)

    return {
        "evidence_records": len(records),
        "observed_records": sum(1 for r in records if r["status"] == "OBSERVED"),
        "derived_records": sum(1 for r in records if r["status"] == "DERIVED"),
        "formally_proved_records": sum(1 for r in records if r["status"] == "FORMALLY_PROVED"),
        "pending_records": sum(1 for r in records if r["status"] == "PENDING"),
        "lean_files_scanned": formal_map["totals"]["lean_file_count"],
        "lean_theorems_total": formal_map["totals"]["theorem_count"],
        "lean_lemmas_total": formal_map["totals"]["lemma_count"],
        "lean_loc_total": formal_map["totals"]["total_loc"],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
    )
    parser.add_argument(
        "--write-sha256sums",
        action="store_true",
        help="Regenerate research/stage22_evidence/SHA256SUMS after writing artifacts.",
    )
    parser.add_argument(
        "--sync-paper",
        action="store_true",
        help="Synchronize auto-generated Historical Evidence Tables in EM_FLOATFORMER_MAIN_PAPER_SKELETON.md.",
    )
    args = parser.parse_args()
    summary = generate_all(
        args.repo_root,
        write_sums=args.write_sha256sums,
        sync_paper=args.sync_paper,
    )
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
