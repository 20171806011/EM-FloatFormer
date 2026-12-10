"""Roll out sequential workers and lock the transcript before adjudication."""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

POLICIES = {"scoped": "scoped", "transaction": "transaction",
            "carry": "carry", "sign_erased": "scoped"}

def read(path):
    return json.loads(path.read_text(encoding="utf-8"))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def dump(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n"

def main(stage, out):
    out.mkdir()
    freeze = read(stage / "frozen.json")
    for name in ("wire.json", "delivery.json"):
        assert digest(stage / name) == freeze[name]
    wires, episodes = (read(stage / x) for x in ("wire.json", "delivery.json"))
    hashes = {}
    for name, implementation in POLICIES.items():
        with (out / (name + ".jsonl")).open("w", encoding="utf-8") as log:
            with tempfile.TemporaryDirectory() as clean:
                shutil.copy(Path(__file__).with_name("worker.py"), clean)
                cmd = [sys.executable, "-I", "-B", "-S", "worker.py", implementation]
                with subprocess.Popen(cmd, cwd=clean, env={"PATH": os.defpath},
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                      text=True, encoding="utf-8") as process:
                    for idx, (old, packets) in enumerate(episodes):
                        rendered = wires[old] | 3 if name == "sign_erased" else wires[old]
                        for tick in range(len(packets)+1):
                            request = {"begin": rendered} if tick == 0 else {"receipt": packets[tick-1]}
                            assert process.stdin is not None and process.stdout is not None
                            process.stdin.write(dump(request))
                            process.stdin.flush()
                            reply = json.loads(process.stdout.readline())
                            # Score-side indices are added by controller only, never by the worker.
                            log.write(dump([idx, tick, request, reply]))
                    process.stdin.close()
                    assert process.wait(timeout=5) == 0
        hashes[name] = digest(out / (name + ".jsonl"))
    (out / "COMMIT.json").write_text(dump({"sealed_fixture_sha": digest(stage / "frozen.json"),
                                           "logs": hashes}), encoding="utf-8")

if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
