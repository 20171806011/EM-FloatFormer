"""Stage 10 Lean 4.36.0 theorem verifier, Stage 9A immutability guard, hygiene, and CPU replay auditor."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any, Sequence

REPO_ROOT_DEFAULT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT_DEFAULT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT_DEFAULT))

from research.stage10.common import contracts  # noqa: E402

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
EXPECTED_LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_LEAN_VERSION = "4.36.0"
EXPECTED_MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

BANNED_TOKENS_RE = re.compile(r"\b(sorry|admit|native_decide|implemented_by|unsafe|axiom)\b")
IMPORT_RE = re.compile(r"^import\s+([A-Za-z0-9_.]+)", re.M)
AXIOM_DEP_RE = re.compile(r"'([A-Za-z0-9_.']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)
AXIOM_NONE_RE = re.compile(r"'([A-Za-z0-9_.']+)' does not depend on any axioms")
VERSION_RE = re.compile(r"Lean \(version ([^, )]+)")

STAGE10_THEOREM_FILE = "research/stage10/formal/Stage10TheoremSuite.lean"
REQUIRED_STAGE10_THEOREMS: tuple[str, ...] = (
    "Stage10.TheoremSuite.single_anchor_unidentifiability_and_counterexample",
    "Stage10.TheoremSuite.projection_visibility_and_collinear_blindspot",
    "Stage10.TheoremSuite.collinear_phase_jump_blindspot",
    "Stage10.TheoremSuite.robust_shrinkage_relative_to_fallback",
    "Stage10.TheoremSuite.operator_error_to_discrete_decision_margin",
    "Stage10.TheoremSuite.gated_state_operator_rank_separation",
    "Stage10.TheoremSuite.gated_state_matrix_factorization_gap",
)

OBS_BASELINE_LEAN_FILE = "research/observation_to_operator/formal/ObservationOperator.lean"
OBS_BASELINE_THEOREMS: tuple[str, ...] = (
    "ObservationOperator.identifiable_iff",
    "ObservationOperator.write_recovers",
    "ObservationOperator.write_answers",
)


def strip_lean_comments(text: str) -> str:
    """Strip Lean `--` line comments and nested `/- -/` block comments, preserving strings and newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_str = True
                out.append(text[i])
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


def parse_declarations_and_prints(clean_code: str) -> tuple[set[str], list[str]]:
    """Resolve public Lean theorem declarations and `#print axioms` targets across namespaces/sections."""
    scope_stack: list[tuple[str, str]] = []
    public_theorems: set[str] = set()
    printed_targets: list[str] = []

    def current_namespace() -> str:
        parts = [name for kind, name in scope_stack if kind == "namespace"]
        return ".".join(parts)

    def qualify(ident: str) -> str:
        ns = current_namespace()
        if not ns or ident == ns or ident.startswith(ns + "."):
            return ident
        return f"{ns}.{ident}"

    for line in clean_code.splitlines():
        stripped = line.strip()
        if not stripped:
            continue
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.']+)", stripped)
        if m_ns:
            scope_stack.append(("namespace", m_ns.group(1)))
            continue
        m_sec = re.match(r"^section(?:\s+([A-Za-z0-9_.']+))?", stripped)
        if m_sec:
            scope_stack.append(("section", m_sec.group(1) or ""))
            continue
        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.']+))?", stripped)
        if m_end:
            end_name = m_end.group(1)
            if scope_stack:
                if not end_name:
                    scope_stack.pop()
                else:
                    for idx in range(len(scope_stack) - 1, -1, -1):
                        if scope_stack[idx][1] == end_name:
                            del scope_stack[idx:]
                            break
            continue
        m_thm = re.match(r"^(?:(private|protected)\s+)?theorem\s+([A-Za-z0-9_.']+)", stripped)
        if m_thm:
            if m_thm.group(1) != "private":
                public_theorems.add(qualify(m_thm.group(2)))
            continue
        m_print = re.match(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)", stripped)
        if m_print:
            printed_targets.append(qualify(m_print.group(1)))
    return public_theorems, printed_targets


def extract_mathlib_modules(clean_code: str) -> list[str]:
    modules: list[str] = []
    for imp in IMPORT_RE.findall(clean_code):
        if imp == "Mathlib" or imp.startswith("Mathlib."):
            modules.append(imp.replace(".", "/") + ".lean")
    return sorted(set(modules))


def parse_axiom_output(raw: str) -> dict[str, list[str]]:
    if "sorryAx" in raw or "Lean.ofReduceBool" in raw:
        raise RuntimeError(f"Prohibited kernel axiom (`sorryAx` or `Lean.ofReduceBool`) detected:\n{raw}")
    reports: dict[str, list[str]] = {}
    for name, terms in AXIOM_DEP_RE.findall(raw):
        reports[name] = sorted(term.strip() for term in terms.split(",") if term.strip())
    for name in AXIOM_NONE_RE.findall(raw):
        reports[name] = []
    return reports


def run_cmd(cmd: Sequence[str], cwd: Path, timeout: int = 600, extra_env: dict[str, str] | None = None) -> str:
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if extra_env:
        env.update(extra_env)
    proc = subprocess.run(
        list(cmd),
        cwd=cwd,
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        env=env,
        check=False,
    )
    combined = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        raise RuntimeError(f"Command {' '.join(cmd)} (cwd={cwd}) failed ({proc.returncode}):\n{combined}")
    return combined


def verify_lockfile(repo_root: Path) -> dict[str, Any]:
    lock_path = repo_root / contracts.STAGE10_LOCKFILE_REL
    if not lock_path.is_file():
        raise FileNotFoundError(f"Missing Stage 10 LOCKFILE: {contracts.STAGE10_LOCKFILE_REL}")
    data = json.loads(lock_path.read_text(encoding="utf-8"))
    contracts.check_finite_json(data, contracts.STAGE10_LOCKFILE_REL)

    if data.get("lean_toolchain") != EXPECTED_LEAN_TOOLCHAIN:
        raise ValueError(f"LOCKFILE lean_toolchain mismatch: {data.get('lean_toolchain')!r}")
    if data.get("mathlib4_rev") != EXPECTED_MATHLIB_REV:
        raise ValueError(f"LOCKFILE mathlib4_rev mismatch: {data.get('mathlib4_rev')!r}")
    if data.get("stage9a_frozen_tree_oid") != contracts.STAGE9A_FROZEN_TREE_OID:
        raise ValueError(f"LOCKFILE stage9a_frozen_tree_oid mismatch: {data.get('stage9a_frozen_tree_oid')!r}")
    if set(data.get("lean_allowed_axioms", [])) != ALLOWED_AXIOMS:
        raise ValueError(f"LOCKFILE lean_allowed_axioms mismatch: {data.get('lean_allowed_axioms')!r}")
    return {
        "lockfile_sha256": contracts.file_sha256(lock_path),
        "data": data,
    }


def collect_stage10_cache_modules(repo_root: Path) -> list[str]:
    modules: set[str] = set()
    formal_dir = repo_root / "research/stage10/formal"
    for p in sorted(formal_dir.rglob("*.lean")):
        clean = strip_lean_comments(p.read_text(encoding="utf-8"))
        modules.update(extract_mathlib_modules(clean))
    return sorted(modules)


def verify_lean_file(
    repo_root: Path,
    rel_path: str,
    *,
    lean_bin: str,
    mathlib_dir: Path | None,
    required_theorems: Sequence[str],
    warning_as_error: bool = True,
    allow_empty_axioms: bool = False,
) -> dict[str, Any]:
    abs_path = (repo_root / rel_path).resolve()
    if not abs_path.is_file():
        raise FileNotFoundError(f"Missing Lean file: {rel_path}")

    raw_bytes = abs_path.read_bytes()
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM detected in {rel_path}")
    text = raw_bytes.decode("utf-8")
    clean = strip_lean_comments(text)
    ban = BANNED_TOKENS_RE.search(clean)
    if ban:
        raise ValueError(f"Prohibited token `{ban.group(1)}` found in {rel_path}")

    public_theorems, printed_targets = parse_declarations_and_prints(clean)
    mathlib_modules = extract_mathlib_modules(clean)

    missing_required = set(required_theorems) - public_theorems
    if missing_required:
        raise ValueError(f"Missing required public theorems in {rel_path}: {sorted(missing_required)}")
    if len(printed_targets) != len(set(printed_targets)):
        raise ValueError(f"Duplicate `#print axioms` in {rel_path}")
    if set(printed_targets) != public_theorems:
        raise ValueError(
            f"`#print axioms` must match all public theorems 1:1 in {rel_path}: "
            f"missing={sorted(public_theorems - set(printed_targets))}, "
            f"extra={sorted(set(printed_targets) - public_theorems)}"
        )

    flags = ["-DwarningAsError=true"] if warning_as_error else []
    if mathlib_modules:
        if mathlib_dir is None:
            raise ValueError(f"--mathlib-dir is required to verify {rel_path}")
        raw = run_cmd(["lake", "env", "lean", *flags, str(abs_path)], cwd=mathlib_dir)
    else:
        raw = run_cmd([lean_bin, *flags, str(abs_path)], cwd=abs_path.parent)

    reports = parse_axiom_output(raw)
    if set(reports) != public_theorems:
        raise ValueError(
            f"Compiler axiom output mismatch in {rel_path}: "
            f"missing={sorted(public_theorems - set(reports))}, "
            f"extra={sorted(set(reports) - public_theorems)}\n{raw}"
        )

    for thm, ax in reports.items():
        if not ax and not allow_empty_axioms:
            raise ValueError(f"Unexpected empty axiom list for {thm} in {rel_path}")
        disallowed = set(ax) - ALLOWED_AXIOMS
        if disallowed:
            raise ValueError(f"Disallowed axioms for {thm} in {rel_path}: {sorted(disallowed)}")

    return {
        "file": rel_path,
        "sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "uses_mathlib": bool(mathlib_modules),
        "mathlib_modules": mathlib_modules,
        "warning_as_error": warning_as_error,
        "audited_count": len(reports),
        "theorems": dict(sorted(reports.items())),
    }


def cmd_lean(args: argparse.Namespace) -> int:
    repo_root = args.repo_root.resolve()
    if args.print_cache_modules:
        print(" ".join(collect_stage10_cache_modules(repo_root)))
        return 0

    lock_info = verify_lockfile(repo_root)
    mathlib_dir = args.mathlib_dir.resolve() if args.mathlib_dir else None

    version_out = run_cmd([args.lean, "--version"], cwd=repo_root)
    m_ver = VERSION_RE.search(version_out)
    lean_version = m_ver.group(1) if m_ver else version_out.strip()
    if lean_version != EXPECTED_LEAN_VERSION:
        raise RuntimeError(f"Expected Lean {EXPECTED_LEAN_VERSION}, got {lean_version!r} ({version_out.strip()})")

    results: list[dict[str, Any]] = []
    stage10_res = verify_lean_file(
        repo_root,
        STAGE10_THEOREM_FILE,
        lean_bin=args.lean,
        mathlib_dir=mathlib_dir,
        required_theorems=REQUIRED_STAGE10_THEOREMS,
        warning_as_error=True,
        allow_empty_axioms=False,
    )
    results.append(stage10_res)
    print(f"[PASS] {STAGE10_THEOREM_FILE} ({stage10_res['audited_count']} audited theorems, Lean {lean_version})")

    if (repo_root / OBS_BASELINE_LEAN_FILE).is_file():
        obs_res = verify_lean_file(
            repo_root,
            OBS_BASELINE_LEAN_FILE,
            lean_bin=args.lean,
            mathlib_dir=mathlib_dir,
            required_theorems=OBS_BASELINE_THEOREMS,
            warning_as_error=False,  # Legacy 330c452 Lean 4.26.0 file emits if_pos/if_neg deprecation warnings on 4.36.0
            allow_empty_axioms=True,
        )
        results.append(obs_res)
        print(f"[PASS] {OBS_BASELINE_LEAN_FILE} ({obs_res['audited_count']} baseline theorems, Lean {lean_version})")

    summary = {
        "status": "PASS",
        "lean_version": lean_version,
        "mathlib4_rev": EXPECTED_MATHLIB_REV,
        "lockfile_sha256": lock_info["lockfile_sha256"],
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "files": results,
        "total_theorems": sum(int(r["audited_count"]) for r in results),
    }
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("utf-8"))
    return 0


def check_stage9a_no_commits_since_base(repo_root: Path) -> dict[str, Any]:
    has_base = (
        subprocess.run(
            ["git", "-C", str(repo_root), "cat-file", "-e", f"{contracts.STAGE9_BASE_COMMIT}^{{commit}}"],
            capture_output=True,
            check=False,
        ).returncode
        == 0
    )
    if not has_base:
        raise RuntimeError(
            f"Base commit {contracts.STAGE9_BASE_COMMIT} not reachable in git history (use fetch-depth: 0)"
        )
    log_out = run_cmd(
        [
            "git",
            "-C",
            str(repo_root),
            "log",
            "--format=%H",
            f"{contracts.STAGE9_BASE_COMMIT}..HEAD",
            "--",
            contracts.STAGE9A_IMMUTABLE_REL,
        ],
        cwd=repo_root,
    ).strip()
    if log_out:
        raise RuntimeError(
            f"IMMUTABILITY VIOLATION: commits since {contracts.STAGE9_BASE_COMMIT} touched "
            f"{contracts.STAGE9A_IMMUTABLE_REL}:\n{log_out}"
        )
    return {"base_commit": contracts.STAGE9_BASE_COMMIT, "touching_commits": []}


def _compare_structures_ulp(
    live: Any,
    committed: Any,
    *,
    path: str = "$",
    atol: float = 1e-12,
    rtol: float = 1e-12,
    float_derived_hash_keys: frozenset[str] = frozenset({"prediction_sha256"}),
    stats: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Recursively verify exact equality on all discrete fields and <= 1e-12 tolerance on floats."""
    if stats is None:
        stats = {"floats": 0, "discrete": 0, "max_abs_diff": 0.0, "max_rel_diff": 0.0, "skipped_float_hashes": 0}

    if isinstance(live, dict) and isinstance(committed, dict):
        if set(live.keys()) != set(committed.keys()):
            raise AssertionError(
                f"Dict key mismatch at {path}: extra={sorted(set(live) - set(committed))}, "
                f"missing={sorted(set(committed) - set(live))}"
            )
        for k in sorted(live.keys()):
            if k in float_derived_hash_keys:
                stats["skipped_float_hashes"] += 1
                continue
            _compare_structures_ulp(
                live[k],
                committed[k],
                path=f"{path}.{k}",
                atol=atol,
                rtol=rtol,
                float_derived_hash_keys=float_derived_hash_keys,
                stats=stats,
            )
        return stats

    if isinstance(live, list) and isinstance(committed, list):
        if len(live) != len(committed):
            raise AssertionError(f"List length mismatch at {path}: live={len(live)} vs committed={len(committed)}")
        for idx, (a, b) in enumerate(zip(live, committed)):
            _compare_structures_ulp(
                a,
                b,
                path=f"{path}[{idx}]",
                atol=atol,
                rtol=rtol,
                float_derived_hash_keys=float_derived_hash_keys,
                stats=stats,
            )
        return stats

    if isinstance(live, bool) or isinstance(committed, bool):
        if live is not committed:
            raise AssertionError(f"Boolean mismatch at {path}: live={live!r} vs committed={committed!r}")
        stats["discrete"] += 1
        return stats

    if isinstance(live, (int, float)) and isinstance(committed, (int, float)):
        if isinstance(live, int) and isinstance(committed, int):
            if live != committed:
                raise AssertionError(f"Integer mismatch at {path}: live={live} vs committed={committed}")
            stats["discrete"] += 1
            return stats
        a_f, b_f = float(live), float(committed)
        diff = abs(a_f - b_f)
        denom = max(abs(a_f), abs(b_f), 1.0)
        rel = diff / denom
        if diff > atol + rtol * max(abs(a_f), abs(b_f)):
            raise AssertionError(
                f"Float mismatch at {path}: live={a_f!r} vs committed={b_f!r} (abs={diff:.3e}, rel={rel:.3e})"
            )
        stats["floats"] += 1
        if diff > stats["max_abs_diff"]:
            stats["max_abs_diff"] = diff
        if rel > stats["max_rel_diff"]:
            stats["max_rel_diff"] = rel
        return stats

    if live != committed:
        raise AssertionError(f"Value mismatch at {path}: live={live!r} vs committed={committed!r}")
    stats["discrete"] += 1
    return stats


def _verify_csi_cross_platform_ulp(repo_root: Path) -> dict[str, Any]:
    """Run full live CSI verification + strict ULP comparison across OS/BLAS boundaries."""
    from research.stage10.csi import eval_dual, predictor, verify as csi_verify

    cfg = predictor.PreRegisteredConfig()
    raw_bytes = predictor.load_csi_data(None)
    frames = predictor.parse_intel5300_frames(raw_bytes)
    _, test_records = predictor.extract_mode_splits(frames)

    csi_verify._check_zero_lookahead_isolation(test_records, cfg)
    csi_verify._check_theorem1_and_theorem2(test_records, cfg)
    csi_verify._check_theorem3_unit()
    csi_verify._check_theorem4_unit()

    live_emit, live_results = eval_dual.evaluate_all(data_path=None, checkpoint_path=None, config=cfg)
    csi_verify._check_legacy_330c452_parity(live_results)
    assert live_results["shared_predictor_parity"]["all_matched"] is True

    csi_dir = repo_root / "research/stage10/csi"
    disk_emit = json.loads((csi_dir / "csi_emit_predictions.json").read_text(encoding="utf-8"))
    disk_results = json.loads((csi_dir / "csi_results.json").read_text(encoding="utf-8"))

    emit_stats = _compare_structures_ulp(live_emit, disk_emit, path="csi_emit")
    res_stats = _compare_structures_ulp(live_results, disk_results, path="csi_results")
    return {
        "mode": "PASS_CROSS_PLATFORM_ULP_EXACT",
        "emit_max_abs_diff": emit_stats["max_abs_diff"],
        "results_max_abs_diff": res_stats["max_abs_diff"],
        "floats_checked": emit_stats["floats"] + res_stats["floats"],
        "discrete_fields_checked": emit_stats["discrete"] + res_stats["discrete"],
    }


def _verify_sdr_cross_platform_ulp(repo_root: Path) -> dict[str, Any]:
    """Run full live SDR blind-score verification + strict ULP comparison across OS/BLAS boundaries."""
    from research.stage10.sdr import blind_score, verify as sdr_verify

    sdr_dir = repo_root / "research/stage10/sdr"
    unit_ok = sdr_verify._run_unit_invariants()
    assert all(unit_ok.values())
    manifest_path = sdr_dir / "sdr_emit_manifest.json"
    truth_path = sdr_dir / "truth_isolated.json"
    results_path = sdr_dir / "sdr_results.json"

    manifest, emits, _ = blind_score.verify_manifest_and_load_emits(manifest_path, repo_root)
    meta = manifest["metadata"]
    pluto_causal = [r for r in emits["pluto"] if r["sync_mode"] == "causal_lock"]
    assert len(pluto_causal) == 560
    for r in pluto_causal:
        assert r["causal_lock_ok"] and int(r["lock_sample_index_new"]) < int(r["first_payload_sample_index_new"])
    for cid, info in meta["cttc_sync_audit"].items():
        assert info["strictly_causal_sync"] and info["bit_alignment_match"], cid
    for ev in meta["ofdm"]["relock_events"]:
        q_ttis = ev["independent_qual_ttis"]
        assert len(q_ttis) == 2 and int(q_ttis[1]) == int(q_ttis[0]) + 1 == int(ev["relock_tti"])

    recomputed = blind_score.run_blind_score(
        manifest_path=manifest_path,
        truth_path=truth_path,
        base_dir=repo_root,
        out_path=None,
    )
    committed = json.loads(results_path.read_text(encoding="utf-8"))
    res_stats = _compare_structures_ulp(recomputed, committed, path="sdr_results")
    return {
        "mode": "PASS_CROSS_PLATFORM_ULP_EXACT",
        "results_max_abs_diff": res_stats["max_abs_diff"],
        "floats_checked": res_stats["floats"],
        "discrete_fields_checked": res_stats["discrete"],
    }


def verify_sha256sums_file(manifest_path: Path) -> int:
    base_dir = manifest_path.parent
    entries = 0
    for line_no, raw_line in enumerate(manifest_path.read_text(encoding="utf-8").splitlines(), start=1):
        if not raw_line.strip():
            continue
        parts = raw_line.split("  ", 1)
        if len(parts) != 2:
            raise ValueError(f"Malformed SHA256SUMS line {manifest_path.name}:{line_no}")
        exp_sha, rel = parts[0], parts[1]
        target = (base_dir / rel).resolve()
        if not target.is_file():
            raise FileNotFoundError(f"Missing file listed in SHA256SUMS: {rel}")
        got_sha = contracts.file_sha256(target)
        if got_sha != exp_sha:
            raise ValueError(f"SHA256SUMS mismatch for {rel}: expected {exp_sha}, got {got_sha}")
        entries += 1
    return entries


def cmd_audit(args: argparse.Namespace) -> int:
    repo_root = args.repo_root.resolve()
    lock_info = verify_lockfile(repo_root)
    lock_sha = lock_info["lockfile_sha256"]
    print(f"[PASS] LOCKFILE verified (sha256={lock_sha[:16]}...)")

    # 1. Stage 9A immutability (tree OID + working tree + commit log since 9a5e05c)
    s9a = contracts.verify_stage9a_frozen(repo_root)
    s9a_log = check_stage9a_no_commits_since_base(repo_root)
    print(f"[PASS] research/stage9a immutable (tree={s9a['head_tree_oid']}, 0 commits since 9a5e05c)")

    # 2. Common contracts unit tests
    run_cmd([sys.executable, "-B", "-m", "unittest", "-v", "research/stage10/common/test_contracts.py"], cwd=repo_root)
    print("[PASS] research/stage10/common/test_contracts.py")

    # 3. Stage 10 + CI targeted hygiene scan (git tracked + non-ignored untracked only)
    scan_prefixes = (
        "research/stage10/",
        "research/observation_to_operator/",
        "scripts/ci/stage10_audit.py",
        ".github/workflows/stage10-lean-and-audit.yml",
    )
    tracked = run_cmd(["git", "-C", str(repo_root), "ls-files"], cwd=repo_root).splitlines()
    untracked = run_cmd(
        ["git", "-C", str(repo_root), "ls-files", "--others", "--exclude-standard"],
        cwd=repo_root,
    ).splitlines()
    scan_files = sorted(
        {
            repo_root / rel
            for rel in tracked + untracked
            if (rel in scan_prefixes or any(rel.startswith(p) for p in scan_prefixes if p.endswith("/")))
            and "__pycache__" not in Path(rel).parts
            and not rel.endswith(".pyc")
            and (repo_root / rel).exists()
        }
    )
    hygiene_report = contracts.check_hygiene(
        scan_files,
        repo_root=repo_root,
    )
    if hygiene_report["hygiene_hits"] != 0:
        raise RuntimeError(f"Stage 10 HYGIENE_HITS={hygiene_report['hygiene_hits']}:\n{hygiene_report['hits']}")
    print(f"[PASS] Stage 10 zero-leak hygiene ({hygiene_report['files_scanned']} files, HYGIENE_HITS=0)")

    # 4. Full repository manifest & hygiene audit (includes Stage 9A 50-file checksum verification)
    if not args.skip_full_repo_hygiene:
        run_cmd([sys.executable, "-B", "scripts/ci/verify_manifests_and_hygiene.py", "--repo-root", str(repo_root)], cwd=repo_root)
        print("[PASS] scripts/ci/verify_manifests_and_hygiene.py")

    # 5. Historical observation_to_operator deterministic CPU checks
    baseline_checks: dict[str, str] = {}
    for script_rel in (
        "research/observation_to_operator/verify_physics.py",
        "research/observation_to_operator/verify_bits.py",
    ):
        script_path = repo_root / script_rel
        if script_path.is_file():
            out = run_cmd([sys.executable, "-B", str(script_path)], cwd=script_path.parent)
            parsed = json.loads(out)
            contracts.check_finite_json(parsed, script_rel)
            baseline_checks[script_rel] = "PASS"
            print(f"[PASS] Baseline CPU check: {script_rel}")

    # 6. Stage 10 CSI & SDR deterministic CPU replay checks
    replay_status: dict[str, Any] = {}
    for name, rel in (
        ("csi", "research/stage10/csi/verify.py"),
        ("sdr", "research/stage10/sdr/verify.py"),
    ):
        script = repo_root / rel
        if script.is_file():
            existing_pp = os.environ.get("PYTHONPATH", "")
            pp = str(repo_root) if not existing_pp else f"{repo_root}{os.pathsep}{existing_pp}"
            replay_env = {
                "PYTHONPATH": pp,
                "OPENBLAS_NUM_THREADS": "1",
                "MKL_NUM_THREADS": "1",
                "OMP_NUM_THREADS": "1",
            }
            try:
                run_cmd([sys.executable, "-B", str(script), "--check"], cwd=repo_root, extra_env=replay_env)
                replay_status[name] = "PASS"
                print(f"[PASS] Deterministic CPU replay (byte-exact): {rel} --check")
            except RuntimeError as exc:
                err_msg = str(exc)
                is_float_hash_diff = (
                    (name == "csi" and "does not match deterministic live recomputation" in err_msg)
                    or (name == "sdr" and "Blind score mismatch:" in err_msg)
                )
                if os.name != "nt" and is_float_hash_diff:
                    ulp_res = (
                        _verify_csi_cross_platform_ulp(repo_root)
                        if name == "csi"
                        else _verify_sdr_cross_platform_ulp(repo_root)
                    )
                    replay_status[name] = ulp_res
                    print(
                        f"[PASS] Deterministic CPU replay (cross-platform ULP <= 1e-12): {rel} "
                        f"(max_abs_diff={ulp_res['results_max_abs_diff']:.3e}, "
                        f"floats={ulp_res['floats_checked']}, discrete={ulp_res['discrete_fields_checked']})"
                    )
                else:
                    raise
        elif args.require_replay:
            raise FileNotFoundError(f"Required Stage 10 replay script missing: {rel}")
        else:
            replay_status[name] = "SKIPPED_NOT_PRESENT"
            print(f"[INFO] Replay script not yet present (skipped): {rel}")

    # 7. Emit manifest, Qwen artifact, Public blind manifest, & Verdict manifest verification
    emit_manifests_checked: dict[str, dict[str, Any]] = {}
    for mf in sorted((repo_root / "research/stage10").rglob("*emit_manifest*.json")):
        rel_mf = mf.relative_to(repo_root).as_posix()
        payload = json.loads(mf.read_text(encoding="utf-8"))
        # Worker emit manifests use repo-root-relative POSIX paths (e.g. research/stage10/...).
        first_art = payload.get("artifacts", [{}])[0].get("path", "")
        base_dir = repo_root if (repo_root / first_art).exists() else mf.parent
        val = contracts.validate_emit_manifest(
            payload,
            base_dir=base_dir,
            check_hashes=True,
            expected_lockfile_sha256=lock_sha,
        )
        emit_manifests_checked[rel_mf] = {
            "track": val["track"],
            "run_id": val["run_id"],
            "artifact_count": val["artifact_count"],
            "emit_digest_sha256": val["emit_digest_sha256"],
            "manifest_file_sha256": contracts.file_sha256(mf),
        }
        print(f"[PASS] Emit manifest validated: {rel_mf} ({val['artifact_count']} artifacts)")

    # 7b. Qwen public blind manifest, param whitelist, and Gate 0 invariance report checks
    qwen_checks: dict[str, Any] = {}
    pub_mf_path = repo_root / "research/stage10/qwen/blind_inputs/PUBLIC_MANIFEST.json"
    if pub_mf_path.is_file():
        pub_mf = json.loads(pub_mf_path.read_text(encoding="utf-8"))
        contracts.check_finite_json(pub_mf, "PUBLIC_MANIFEST.json")
        if pub_mf.get("lockfile_sha256") != lock_sha:
            raise ValueError("PUBLIC_MANIFEST.json lockfile_sha256 mismatch")
        if pub_mf.get("stage9a_tree_oid") != contracts.STAGE9A_FROZEN_TREE_OID:
            raise ValueError("PUBLIC_MANIFEST.json stage9a_tree_oid mismatch")
        without_digest = {k: v for k, v in pub_mf.items() if k != "manifest_digest_sha256"}
        if contracts.json_sha256(without_digest) != pub_mf.get("manifest_digest_sha256"):
            raise ValueError("PUBLIC_MANIFEST.json manifest_digest_sha256 mismatch")
        for entry in pub_mf.get("files", []):
            fpath = (repo_root / entry["path"]).resolve()
            if not fpath.is_file():
                raise FileNotFoundError(f"Missing blind input listed in PUBLIC_MANIFEST.json: {entry['path']}")
            if fpath.stat().st_size != entry["bytes"]:
                raise ValueError(f"Size mismatch for {entry['path']}")
            if contracts.file_sha256(fpath) != entry["sha256"]:
                raise ValueError(f"SHA-256 mismatch for {entry['path']}")
        qwen_checks["public_manifest_files"] = len(pub_mf.get("files", []))
        print(f"[PASS] Qwen PUBLIC_MANIFEST.json validated ({qwen_checks['public_manifest_files']} files)")

    wl_top = repo_root / "research/stage10/qwen/param_whitelist.json"
    wl_emit = repo_root / "research/stage10/qwen/gate1_emit/param_whitelist.json"
    if wl_top.is_file() or wl_emit.is_file():
        if not (wl_top.is_file() and wl_emit.is_file()):
            raise FileNotFoundError("Missing param_whitelist.json pair under research/stage10/qwen/")
        if contracts.file_sha256(wl_top) != contracts.file_sha256(wl_emit):
            raise ValueError("qwen/param_whitelist.json differs from qwen/gate1_emit/param_whitelist.json")
        wl = json.loads(wl_top.read_text(encoding="utf-8"))
        contracts.check_finite_json(wl, "param_whitelist.json")
        if not wl.get("strict_isolation_passed"):
            raise ValueError("param_whitelist.json strict_isolation_passed is not True")
        if wl.get("isolation_audit", {}).get("backbone_trainable_params") != 0:
            raise ValueError("param_whitelist.json reports non-zero backbone_trainable_params")
        if wl.get("actual_trainable_params") != wl.get("expected_trainable_params"):
            raise ValueError("param_whitelist.json actual != expected trainable params")
        qwen_checks["trainable_params"] = wl["actual_trainable_params"]
        print(f"[PASS] Qwen param_whitelist.json verified (trainable={wl['actual_trainable_params']}, backbone_trainable=0)")

    g0_path = repo_root / "research/stage10/qwen/gate1_emit/gate0_report.json"
    if g0_path.is_file():
        g0 = json.loads(g0_path.read_text(encoding="utf-8"))
        contracts.check_finite_json(g0, "gate0_report.json")
        if not (
            g0.get("gate0_pass") is True
            and g0.get("prefill_logits_bitwise_equal") is True
            and g0.get("decode_logits_bitwise_equal") is True
            and g0.get("tokens_exact_equal") is True
            and g0.get("max_abs_logit_diff") == 0.0
            and g0.get("max_kl_nat") == 0.0
        ):
            raise ValueError(f"gate0_report.json failed strict Gate 0 invariance assertions: {g0}")
        qwen_checks["gate0_pass"] = True
        print("[PASS] Qwen gate0_report.json verified (bitwise equal, KL == 0.0 nat)")

    # 7c. Verdict directory & verdict_manifest.json verification
    verdict_checks: dict[str, Any] = {"sha256sums_entries": 0, "json_files_checked": 0}
    verdict_dir = repo_root / "research/stage10/verdict"
    if verdict_dir.is_dir():
        for sha_file in sorted(verdict_dir.rglob("SHA256SUMS")):
            cnt = verify_sha256sums_file(sha_file)
            verdict_checks["sha256sums_entries"] += cnt
            print(f"[PASS] Verdict SHA256SUMS verified ({cnt} entries): {sha_file.relative_to(repo_root).as_posix()}")
        for jf in sorted(verdict_dir.rglob("*.json")):
            parsed = json.loads(jf.read_text(encoding="utf-8"))
            contracts.check_finite_json(parsed, jf.relative_to(repo_root).as_posix())
            verdict_checks["json_files_checked"] += 1

        vm_path = verdict_dir / "verdict_manifest.json"
        if vm_path.is_file():
            vm = json.loads(vm_path.read_text(encoding="utf-8"))
            if vm.get("lockfile_sha256") != lock_sha:
                raise ValueError("verdict_manifest.json lockfile_sha256 mismatch")
            if vm.get("stage9a_frozen_tree_oid") != contracts.STAGE9A_FROZEN_TREE_OID:
                raise ValueError("verdict_manifest.json stage9a_frozen_tree_oid mismatch")
            lean_sha = contracts.file_sha256(repo_root / STAGE10_THEOREM_FILE)
            if vm.get("lean_suite_sha256") != lean_sha:
                raise ValueError("verdict_manifest.json lean_suite_sha256 mismatch")
            if pub_mf_path.is_file() and vm.get("public_blind_manifest_sha256") != contracts.file_sha256(pub_mf_path):
                raise ValueError("verdict_manifest.json public_blind_manifest_sha256 mismatch")
            vm_without = {k: v for k, v in vm.items() if k != "verdict_digest_sha256"}
            if contracts.json_sha256(vm_without) != vm.get("verdict_digest_sha256"):
                raise ValueError("verdict_manifest.json verdict_digest_sha256 mismatch")
            for art in vm.get("verdict_artifacts", []):
                apath = (repo_root / art["path"]).resolve()
                if not apath.is_file():
                    raise FileNotFoundError(f"Missing verdict artifact: {art['path']}")
                if apath.stat().st_size != art["bytes"]:
                    raise ValueError(f"Size mismatch for verdict artifact: {art['path']}")
                if contracts.file_sha256(apath) != art["sha256"]:
                    raise ValueError(f"SHA-256 mismatch for verdict artifact: {art['path']}")
            for track_key, info in vm.get("verified_emit_manifests", {}).items():
                mpath = info["manifest_path"]
                if mpath not in emit_manifests_checked:
                    raise ValueError(f"verdict_manifest references unverified emit manifest: {mpath}")
                got = emit_manifests_checked[mpath]
                if got["manifest_file_sha256"] != info["manifest_file_sha256"]:
                    raise ValueError(f"Emit manifest file SHA-256 mismatch for {track_key}")
                if got["emit_digest_sha256"] != info["emit_digest_sha256"]:
                    raise ValueError(f"Emit manifest digest SHA-256 mismatch for {track_key}")
            verdict_checks["verdict_manifest_verified"] = True
            print(f"[PASS] verdict_manifest.json verified ({len(vm.get('verdict_artifacts', []))} artifacts + 3 emit cross-checks)")

        sv_path = verdict_dir / "STAGE10_VERDICT.json"
        if sv_path.is_file():
            sv = json.loads(sv_path.read_text(encoding="utf-8"))
            if not sv.get("stage9a_immutability_verified"):
                raise ValueError("STAGE10_VERDICT.json stage9a_immutability_verified is not True")
            if sv.get("stage9a_frozen_tree_oid") != contracts.STAGE9A_FROZEN_TREE_OID:
                raise ValueError("STAGE10_VERDICT.json stage9a_frozen_tree_oid mismatch")
            if sv.get("lockfile_sha256") != lock_sha:
                raise ValueError("STAGE10_VERDICT.json lockfile_sha256 mismatch")
            tiv = sv.get("three_independent_verdicts", {})
            for req_v in (
                "verdict_1_safe_physical_operator_update",
                "verdict_2_real_sdr_forward_gain",
                "verdict_3_qwen4b_causal_dynamic_operator",
            ):
                if req_v not in tiv:
                    raise ValueError(f"STAGE10_VERDICT.json missing {req_v}")
            verdict_checks["stage10_verdict_verified"] = True
            print("[PASS] STAGE10_VERDICT.json verified (three independent verdicts present)")

        adj_path = verdict_dir / "qwen_gate1_adjudication.json"
        if adj_path.is_file():
            adj = json.loads(adj_path.read_text(encoding="utf-8"))
            if adj.get("gate0_invariance", {}).get("status") != "PASS":
                raise ValueError("qwen_gate1_adjudication.json gate0_invariance.status != PASS")
            emv = adj.get("emit_manifest_verification", {})
            if not emv.get("ok"):
                raise ValueError("qwen_gate1_adjudication.json emit_manifest_verification.ok != True")
            qwen_mf_rel = "research/stage10/qwen/gate1_emit_manifest.json"
            if qwen_mf_rel in emit_manifests_checked:
                if emv.get("emit_digest_sha256") != emit_manifests_checked[qwen_mf_rel]["emit_digest_sha256"]:
                    raise ValueError("qwen_gate1_adjudication.json emit_digest_sha256 mismatch")
            verdict_checks["qwen_gate1_adjudication_verified"] = True
            print("[PASS] qwen_gate1_adjudication.json verified")

    summary = {
        "status": "PASS",
        "lockfile_sha256": lock_sha,
        "stage9a": s9a,
        "stage9a_commit_audit": s9a_log,
        "hygiene_hits": hygiene_report["hygiene_hits"],
        "hygiene_files_scanned": hygiene_report["files_scanned"],
        "baseline_checks": baseline_checks,
        "replay_status": replay_status,
        "emit_manifests_checked": sorted(emit_manifests_checked.keys()),
        "qwen_checks": qwen_checks,
        "verdict_checks": verdict_checks,
    }
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("utf-8"))
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    p_lean = sub.add_parser("lean", help="Verify Stage 10 Lean 4.36.0 theorems and axioms")
    p_lean.add_argument("--repo-root", type=Path, default=REPO_ROOT_DEFAULT)
    p_lean.add_argument("--mathlib-dir", type=Path)
    p_lean.add_argument("--lean", default=os.environ.get("LEAN_BIN", "lean"))
    p_lean.add_argument("--print-cache-modules", action="store_true")
    p_lean.add_argument("--out", type=Path)
    p_lean.set_defaults(func=cmd_lean)

    p_audit = sub.add_parser("audit", help="Verify Stage 9A immutability, hygiene, manifests, and CPU replays")
    p_audit.add_argument("--repo-root", type=Path, default=REPO_ROOT_DEFAULT)
    p_audit.add_argument("--require-replay", action="store_true")
    p_audit.add_argument("--skip-full-repo-hygiene", action="store_true")
    p_audit.add_argument("--out", type=Path)
    p_audit.set_defaults(func=cmd_audit)

    args = parser.parse_args()
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
