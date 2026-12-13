"""Archived CPU fixture only. Never accept arbitrary pairs or regrade a new run."""
import hashlib, json, sys, types
from pathlib import Path
SEAL = "0ec122c097e76579e440e96c2f24a2452d50d11e56c85dc317fc67d39fb8ca30"

def need(ok):
    if not ok: raise ValueError("not the frozen C fixture or unexpected evidence")

def witness():
    need(len(sys.argv) == 2 and sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode)
    root = Path(sys.argv[1]).resolve(strict=True)
    manifest = (root / "SHA256SUMS").read_bytes()
    need(hashlib.sha256(manifest).hexdigest() == SEAL)
    pins = {name: h for h, name in (s.split("  ") for s in manifest.decode("ascii").splitlines())}
    need(len(pins) == 22 and not any(p.is_symlink() for p in root.rglob("*")))
    need({str(p.relative_to(root)) for p in root.rglob("*") if p.is_file()} == {*pins, "SHA256SUMS"})
    data = {k: (root / k).read_bytes() for k in pins}
    need({k: hashlib.sha256(v).hexdigest() for k, v in data.items()} == pins)
    # Consume the same authenticated in-memory bytes; never import model code or .pyc.
    module = types.ModuleType("sealed_c_verifier")
    exec(compile(data["verify.py"], "verify.py", "exec"), module.__dict__)
    return module.verify, json.loads(data["cpu.json"]), json.loads(data["partition.json"])

if __name__ == "__main__":
    verify, cpu, diag = witness()
    print(json.dumps(dict(scope="PINNED_SYNTHETIC_CPU_ONLY", sha256sums=SEAL, **verify(cpu, diag))))

