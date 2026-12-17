"""Compile every local module, replay it, audit its axioms and reproduce the panels."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|sorryAx|axiom|unsafe)\b")
IMPORT = re.compile(r"^(?:(?:public|private|meta|all) )*import (\S+)", re.M)


def execute(args, env=None):
    proc = subprocess.run(args, cwd=HERE, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8")
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    return proc.stdout


def modules():
    sources = {p.stem: p.read_text(encoding="utf-8") for p in sorted(HERE.glob("*.lean"))}
    order = []
    while sources:
        count = len(sources)
        for name, src in list(sources.items()):
            if not sources.keys().isdisjoint(IMPORT.findall(src)):
                continue
            if bad := FORBIDDEN.search(src):
                raise ValueError(f"{name}.lean contains forbidden token {bad[0]}")
            order.append((name, src))
            del sources[name]
        if len(sources) == count:
            raise ValueError(f"cyclic imports in {list(sources)}")
    return order


def check(record):
    lean = os.environ.get("LEAN", "lean")
    checker = os.environ.get("LEANCHECKER", "leanchecker")
    version = execute([lean, "--version"]).strip()
    if execute([lean, "--short-version"]).strip() != "4.36.0":
        raise ValueError("Lean 4.36.0 required")
    transcript = [version, "Compile: lean --trust=0 -DwarningAsError=true",
                  "Replay: leanchecker -v MODULE"]
    errors = []
    with tempfile.TemporaryDirectory() as temp:
        lp = os.environ.get("MATHLIB_LP") or os.environ.get("LEAN_PATH", "")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, (temp, lp))))
        for name, src in modules():
            print(f"::group::{name}", flush=True)
            try:
                output = execute([lean, "--trust=0", "-DwarningAsError=true", "-o",
                                  str(Path(temp)/f"{name}.olean"), f"{name}.lean"], env)
                reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
                if not reports or len(reports) != len(re.findall(r"^#print axioms ", src, re.M)):
                    raise ValueError(f"{name}: incomplete axiom transcript")
                for decl, deps in reports:
                    extra = {w.strip() for w in deps.split(",") if w.strip()} - ALLOWED
                    if extra:
                        raise ValueError(f"{decl} uses {extra}")
                replay = execute([checker, "-v", name], env).strip()
                if f"replaying {name}" not in replay.splitlines():
                    raise ValueError(f"{name}: replay missing")
                transcript.append(f"{name} | {len(reports)} axiom reports | {replay}")
                ax = HERE / f"{name}.axioms.txt"
                if record:
                    ax.write_text(output, encoding="utf-8", newline="\n")
                elif ax.read_text(encoding="utf-8") != output:
                    raise ValueError(f"{ax.name} differs")
            except (subprocess.CalledProcessError, ValueError, OSError) as exc:
                errors.append(f"{name}: {exc}")
            finally:
                print("::endgroup::", flush=True)
    if errors:
        raise SystemExit("\n".join(errors))
    for file in ("check_assignment", "check_exchange", "check_shared", "check_full120_joint"):
        transcript.append(execute([sys.executable, "-B", file+".py", "--check"]).strip())
    report = "\n".join(transcript) + "\n"
    log = HERE / "verification.txt"
    if record:
        repo = os.environ.get("GITHUB_REPOSITORY")
        run = os.environ.get("GITHUB_RUN_ID")
        source = f"Cloud run: https://github.com/{repo}/actions/runs/{run}\n" if repo and run else ""
        log.write_text(report + source, encoding="utf-8", newline="\n")
    else:
        saved = log.read_text(encoding="utf-8")
        body = re.sub(r"^Cloud run: https://github\.com/20171806011/EM-FloatFormer/actions/runs/[0-9]+\n\Z",
                      "", saved, flags=re.M)
        if body != report:
            raise ValueError("verification.txt differs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="update kernel transcripts")
    args = parser.parse_args()
    check(args.record)
