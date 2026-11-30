"""Rebuild every Stage 9A measurement in a fresh directory and compare results."""
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from time import perf_counter


HERE = Path(__file__).resolve().parent
HISTORICAL = {
    "realdata_cttc_qpsk": ("1887aee6de9649bc0dd8a4f05fe3c4542f3f6d77",
                           ("__init__.py", "adapter.py", "evaluator.py")),
    "realdata_ofdm_stress_and_theory": ("5f88a5be984493bcb6aa164d84253b6f29876eef",
                                        ("ofdm_data.py",)),
}
TIMINGS = {"wall_seconds", "ms_per_Msample", "speedup", "load_seconds"}


def hydrate_readers(dest):
    for folder, (revision, names) in HISTORICAL.items():
        parent = dest / folder
        parent.mkdir()
        for name in names:
            spec = f"{revision}:research/{folder}/{name}"
            source = subprocess.check_output(["git", "show", spec], cwd=HERE)
            (parent / name).write_bytes(source)


def remove_timings(obj):
    if isinstance(obj, dict):
        return {k: remove_timings(v) for k, v in obj.items() if k not in TIMINGS}
    if isinstance(obj, list):
        return [remove_timings(v) for v in obj]
    return obj


def load_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def run_replay(data, work, groups):
    env = os.environ.copy()
    env.update(CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1",
               OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
               PYTHONIOENCODING="utf-8")
    for source in HERE.iterdir():
        if source.is_file() and source.suffix in {".py", ".lean", ".md"}:
            shutil.copyfile(source, work / source.name)
    for name in ("inputs.json", "routing_anchors.json", "sync_judge.json", "recovery_inputs.json"):
        shutil.copyfile(HERE / name, work / name)
    (work / "results").mkdir()
    timings = {}

    def run(label, *args, stdout=None):
        start = perf_counter()
        subprocess.run([sys.executable, *map(str, args)], cwd=work, env=env,
                       stdout=stdout, check=True)
        timings[label] = round(perf_counter() - start, 3)

    def same(path, variable_time=False, expected=None):
        ref = load_json(HERE / (expected or path))
        new = load_json(work / path)
        if variable_time:
            ref, new = remove_timings(ref), remove_timings(new)
        if new != ref:
            raise ValueError(f"cold output differs: {path}")
        print(f"Reproduced {path}", flush=True)

    if "inputs" in groups:
        run("inputs", "verify_inputs.py", data)
    if "lean" in groups:
        run("lean", "check_lean.py", "--out", "results/lean.json")
        same("results/lean.json")
    if "theory" in groups:
        with (work / "results/theory.json").open("wb") as out:
            run("theory", "check_theory.py", stdout=out)
        same("results/theory.json")
    if "sync" in groups:
        run("sync", "sync_raw.py", "--data", data, "--output", "results/sync.json")
        same("results/sync.json", variable_time=True)
    if "reference" in groups:
        run("reference", "reference_provenance.py", "--cttc-data", data / "cttc/work/data",
            "--output", "reference_results.json")
        same("reference_results.json")
        run("reference_reserve", "reference_reserve.py", "--cttc-data", data / "cttc/work/data",
            "--output", "reference_reserve_results.json")
        same("reference_reserve_results.json")
    if "routing" in groups or "host" in groups:
        run("routing", "routing.py", "--data-cache", data, "--output", "results")
        for name in ("routing_results.json", "routing_host.json", "routing_truth.json"):
            same("results/" + name, expected=name)
        run("attribution", "check_attribution.py", "results/routing_results.json", "results/attribution.json")
        same("results/attribution.json")
    if "recovery" in groups:
        hydrate_readers(work)
        run("recovery", "recovery.py", "--data-root", data, "--cttc-code", work / "realdata_cttc_qpsk",
            "--ofdm-code", work / "realdata_ofdm_stress_and_theory", "--output", "results/recovery.json")
        same("results/recovery.json")
    if "host" in groups:
        run("host", "host_replay.py", "smoke", "--public", "results/routing_host.json",
            "--truth", "results/routing_truth.json", "--out", "results/host_smoke.json")
        same("results/host_smoke.json")
    return timings


def main():
    all_groups = ("inputs", "lean", "theory", "sync", "reference", "routing", "recovery", "host")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data_root", type=Path)
    parser.add_argument("--only", nargs="+", choices=all_groups, default=all_groups)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        measured = run_replay(args.data_root.resolve(), Path(directory), args.only)
    receipt = {"groups_passed": list(args.only), "elapsed_seconds_by_command": measured,
               "sync_json_excluded_timing_keys": sorted(TIMINGS)}
    print(json.dumps(receipt, indent=2))
    if args.receipt:
        args.receipt.write_bytes((json.dumps(receipt, indent=2) + "\n").encode())


if __name__ == "__main__":
    main()
