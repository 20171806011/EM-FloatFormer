"""Read-only V2-J A preflight. Emit JSON to stdout. No model or dataset imports.

Exit 0 = all four files verified, 2 = checkpoint prerequisite unmet,
1 = invalid or unavailable archive. None of these codes authorizes training.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

BASE = "1619bded35762e98aa66f8712908e0dc6be211cf"
RESULTS = "results_phase2_v2"
ARCHIVES = {
    "screen": ("phase2_v2i_s3_s4_screen_cpu_audit.json",
               "f714e93a7762abb3f15f81c2f05e22d926b87daef9c75b14537880eedffdf93a"),
    "confirm5": ("phase2_v2i_5seed_confirm_cpu_audit.json",
                 "44155c05ea3b26ec5fdb4dee61ac702c6051d281f37f5f06fc20a9d1824a6090"),
    "H": ("phase2_v2h_s1_s2_full116_cpu_audit.json",
          "7890532838c56d207d2f499adc708a58b60a82732a45ba8ddf2c71ce749dc923"),
    "F": ("phase2_v2f_4ep_role_cpu_audit.json",
          "d2a68cb5bc7c35f35c3b793a2b544912237acc3cce30c691eceedba2e99c6673"),
    "E": ("phase2_v2e_116tok_4ep_cpu_audit.json",
          "50bf0a0529436bf11f0ccdd5a9d3599d67022a754fbf59a488e72bf32451ad02"),
}
# phase2_v2a_cpu_ablation.load_source and phase2_cpu_forensics.ARM_CKPT_FILENAMES
FILES = {
    "stage14b": "checkpoints/stage14b/stage14b_full_final.pt",
    "qr_rho0": "checkpoints/phase2_ssl/phase2_qr_rho0_s24101_exported.pt",
    "global_recon_only": "checkpoints/phase2_ssl/phase2_global_recon_only_s24101_exported.pt",
    "const_nuisance": "checkpoints/phase2_ssl/phase2_const_nuisance_s24101_exported.pt",
}
T, F = "onset_and_offset", "open_signed_frequency"
P, ID, H = "phase2_promotion", "in_dist_same_regime", "phase2_heldout_tpl"
E, C25, S1, S2, S3 = "v2e_unified", "v2f_ext_c_g025", "v2h_s1", "v2h_s2", "v2i_s3"
SEED = 2241900
N = 512


def require(ok, label):
    if not ok:
        raise ValueError(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_archive(stage, name, expected):
    """Prefer fixed Git blobs, including sparse checkouts. SHA-pinned fallback."""
    try:
        data = subprocess.run(
            ["git", "-C", str(stage), "cat-file", "blob",
             f"{BASE}:research/stage14_open_signal/{RESULTS}/{name}"],
            env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1"),
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True,
        ).stdout
    except (OSError, subprocess.CalledProcessError):
        data = (stage / RESULTS / name).read_bytes().replace(b"\r\n", b"\n")
    require(sha(data) == expected, f"archive SHA-256 mismatch: {name}")
    record = json.loads(data)
    require(record["status"] == "COMPLETE" and record["protocol"]["fit_seed"] == SEED, name)
    return record, {"file": name, "git_lf_sha256": expected,
                    "crlf_sha256": sha(data.replace(b"\n", b"\r\n"))}


def checkpoint_status(stage, hashes):
    require(hashes.keys() == FILES.keys(), "unexpected checkpoint inventory")
    value = os.environ.get("STAGE14_PUBLIC_CACHE_DIR", "").strip()
    root = (Path(value).expanduser() if value else
            Path(tempfile.gettempdir()) / "em_floatformer_stage14_cache").resolve()
    repo = next((p for p in (stage, *stage.parents) if (p / ".git").exists()), stage)
    checks = {}
    for arm, filename in FILES.items():
        path = root / filename
        row = checks[arm] = {"path": filename, "expected_sha256": hashes[arm],
                             "actual_sha256": None}
        try:
            if path.resolve() != path or path.is_relative_to(repo):
                row["status"] = "UNSAFE_PATH"
            elif not stat.S_ISREG(path.stat().st_mode):
                row["status"] = "NOT_REGULAR"
            else:
                digest = hashlib.sha256()
                with path.open("rb") as f:
                    for chunk in iter(lambda: f.read(1024 * 1024), b""):
                        digest.update(chunk)
                row["actual_sha256"] = digest.hexdigest()
                row["status"] = "VERIFIED" if digest.hexdigest() == hashes[arm] else "MISMATCH"
        except FileNotFoundError:
            row["status"] = "MISSING"
        except (OSError, RuntimeError):
            row["status"] = "UNREADABLE"
    return {"cache_source": "STAGE14_PUBLIC_CACHE_DIR" if value else "default_temp_cache",
            "files": checks, "verified_count": sum(r["status"] == "VERIFIED" for r in checks.values())}


def bits(ep, record, targets):
    """Re-score all 1,024 member predictions before checking the 512 pair bits."""
    require(len(targets) == len(record["outputs"]) == 2 * N, "member count")
    passed = []
    for pred, target in zip(record["outputs"], targets, strict=True):
        if ep == T:
            require(len(pred) == len(target) == 2, "timing width")
            passed.append(all(abs(v * 8192 - t) <= 128 for v, t in zip(pred, target, strict=True)))
        else:
            x, = pred
            passed.append(x * target > 0 and abs(x - target) <= 1 / 64)
    result = [int(passed[i] and passed[N+i]) for i in range(N)]
    require(record["pair_count"] == N and record["pair_pass"] == result
            and record["member_count"] == sum(passed)
            and record["both_correct_count"] == sum(result), "member or pair score mismatch")
    return result


def compare(a, b):
    wins = sum(x > y for x, y in zip(a, b, strict=True))
    losses = sum(x < y for x, y in zip(a, b, strict=True))
    return dict(n=N, candidate=sum(a), reference=sum(b), won=wins, lost=losses, delta=wins-losses)


def audit_cells(d):
    archive = d["confirm5"]["v2i_go_nogo_summary"]["timing_frequency"]
    rows = {}
    for ep, view in ((T, "direct"), (T, "full116"), (F, "full116")):
        i, h, f, e = (d[k]["endpoints"][ep] for k in ("screen", "H", "F", "E"))
        if view == "direct":
            arms = {S3: i[view][S3], S1: h[view][S1], S2: h[view][S2],
                    E: f["part_a"][E], C25: f["part_a"][C25]}
        else:
            arms = {k: source[view][f"full116_qr_plus_{k}_s{SEED}"]
                    for k, source in ((S3, i), (S1, h), (S2, h))}
            arms[E] = e["arms"]["full116_qr_plus_v2e"]
            arms[C25] = f["part_b"][f"full116_qr_plus_{C25}_B"]
        require(all(row.get("seed", SEED) == SEED for row in arms.values()), "fit seed")
        for split in ((P, ID, H) if ep == T else (P,)):
            sl = i["slices"][split]
            for past in (h, f, e):
                require(all(sl[key] == past["slices"][split][key] for key in
                            ("sha256_x", "coord_sha256", "targets", "pairs", "seed")), "slice mismatch")
            for q in ("fp32", "bf16"):
                key = "/".join((ep, view, split, q))
                vectors = {k: bits(ep, row["scores"][split][q], sl["targets"]) for k, row in arms.items()}
                y = vectors.pop(S3)
                comps = {k: compare(y, v) for k, v in vectors.items()}
                top = sorted(comps, key=lambda k: (-comps[k]["reference"], k))[:2]
                margin = (2 * N) // 100 if ep == T else 0
                floor = max(comps[k]["reference"] for k in top) - margin
                historical = dict(comparisons=comps, strongest_two=top, passed=sum(y) >= floor)
                require(historical == archive[key], f"historical comparison mismatch: {key}")
                rows[key] = dict(minimum_pairs=floor, max_net_loss=margin, strongest_two=top,
                                 reference_pairs={k: sum(v) for k, v in vectors.items()},
                                 historical_s3_pairs=sum(y), historical_s3_passed=sum(y) >= floor)
    require(len(rows) == 14 and rows.keys() == archive.keys(), "incomplete cell set")
    return rows


def run(stage):
    data, sources = {}, {}
    for key, (name, digest) in ARCHIVES.items():
        data[key], sources[key] = read_archive(stage, name, digest)
    s, c = data["screen"], data["confirm5"]
    require(c["screen_sha256"] == sources["screen"]["git_lf_sha256"], "screen link")
    require(s["screen_winner"] == c["W_ARM"] == S3, "screen winner")
    for field in ("head", "checkpoint_sha256", "reference_sha256", "source_sha256", "U_sha256", "beta_r"):
        require(s[field] == c[field], field)
    for k in ("H", "F", "E"):
        require(s["reference_sha256"][sources[k]["file"]] == sources[k]["crlf_sha256"], k)
    checks = checkpoint_status(stage, s["checkpoint_sha256"])
    rows = audit_cells(data)
    return dict(schema="phase2_v2j_preflight_v1", classification="DIAGNOSTIC_HISTORY_ONLY",
                selected_arm=None, phase3a_admitted=False, gpu_spend_usd=0.0,
                independent_parent_confirmation=False, base_commit=BASE, archives=sources,
                checkpoint_audit=checks, checkpoint_prerequisite_met=checks["verified_count"] == len(FILES),
                historical_fit_seed=SEED, pairs_per_cell=N, historical_comparisons_matched=len(rows)*4,
                historical_s3_failures=sum(not row["historical_s3_passed"] for row in rows.values()),
                timing_frequency=rows, new_fits=0, torch_imported="torch" in sys.modules)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage-dir", type=Path, default=Path(__file__).resolve().parent.parent)
    args = parser.parse_args()
    try:
        report = run(args.stage_dir.resolve())
    except (OSError, KeyError, ValueError, TypeError) as exc:
        print(f"Preflight failed: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(report, indent=2, allow_nan=False))
    return 0 if report["checkpoint_prerequisite_met"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
