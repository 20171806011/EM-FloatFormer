"""Sequential Lean 4.36.0 replay against an existing precompiled Mathlib."""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from contextlib import ExitStack, nullcontext
from pathlib import Path


ROOT = Path(__file__).resolve().parent
WINDOWS = os.name == "nt"
TOOLCHAIN = Path("C:/lean4/elan/toolchains/leanprover--lean4---v4.36.0/bin")
PACKAGES = ("aesop", "batteries", "importGraph", "LeanSearchClient", "mathlib",
            "plausible", "proofwidgets", "Qq")


def executable(variable, name):
    explicit = os.environ.get(variable)
    if explicit:
        return explicit
    local = TOOLCHAIN / (name + ".exe")
    if WINDOWS and local.is_file():
        return str(local)
    found = shutil.which(name)
    if found:
        return found
    raise SystemExit(f"Set {variable} to the Lean 4.36.0 {name} executable")


def search_path():
    if os.environ.get("MATHLIB_LEAN_PATH"):
        return os.environ["MATHLIB_LEAN_PATH"]
    mathlab = Path("C:/lean4/math_lab/.lake")
    if WINDOWS and mathlab.is_dir():
        paths = [mathlab / "build/lib/lean"]
        paths.extend(mathlab / "packages" / name / ".lake/build/lib/lean" for name in PACKAGES)
        return os.pathsep.join(map(str, paths))
    if os.environ.get("LEAN_PATH"):
        return os.environ["LEAN_PATH"]
    raise SystemExit("Set MATHLIB_LEAN_PATH to the precompiled v4.36.0 libraries")


def modules():
    sources = {p.stem: p.read_text(encoding="utf-8") for p in ROOT.glob("*.lean")}
    order = []
    for name, source in sources.items():
        if re.search(r"\b(sorry|sorryAx|admit|native_decide|implemented_by|axiom)\b", source):
            raise ValueError(f"{name}: forbidden declaration or proof token")
        if re.search(r"^import (Mathlib|Mathlib\.Tactic)\s*$", source, re.M):
            raise ValueError(f"{name}: umbrella import")
        public = set(re.findall(r"^(?:public\s+)?(?:theorem|lemma)\s+([^\s({:]+)", source, re.M))
        printed = set(re.findall(r"^#print axioms\s+(\S+)", source, re.M))
        missing = public - {p.rsplit(".", 1)[-1] for p in printed}
        if missing:
            raise ValueError(f"{name}: missing axiom report for {sorted(missing)}")
    pending = dict(sorted(sources.items()))
    while pending:
        for name, source in list(pending.items()):
            deps = {m for line in re.findall(r"^import (.+)$", source, re.M) for m in line.split()}
            if not deps.intersection(pending):
                order.append(name)
                del pending[name]
                break
        else:
            raise ValueError("cyclic local Lean imports")
    return order


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--log", type=Path, help="also save the complete verification output")
    args.add_argument("--compile", metavar="MODULE", nargs="+",
                      help="development build in the persistent private directory, in specified order")
    args.add_argument("--lean-only", action="store_true", help="skip independent Python certificates")
    options = args.parse_args()
    if not sys.dont_write_bytecode:
        raise SystemExit("Invoke with python -B")
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1")
    if WINDOWS:
        env.setdefault("ELAN_HOME", "C:/lean4/elan")
    lean, checker = executable("LEAN", "lean"), executable("LEANCHECKER", "leanchecker")
    with ExitStack() as ctx:
        log = ctx.enter_context(options.log.open("w", encoding="utf-8", newline="\n")
                                if options.log else nullcontext())

        def emit(line):
            print(line, flush=True)
            if log:
                print(line, file=log, flush=True)

        def run(command, cwd=ROOT):
            emit("$ " + subprocess.list2cmdline(list(map(str, command))))
            result = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, encoding="utf-8", errors="strict")
            for line in result.stdout.splitlines():
                emit(line)
            emit(f"[exit {result.returncode}]")
            if result.returncode:
                raise SystemExit(result.returncode)
            return result.stdout

        if os.environ.get("M2_BUILD_DIR"):
            build = Path(os.environ["M2_BUILD_DIR"])
            build.mkdir(parents=True, exist_ok=True)
        elif options.compile or WINDOWS:
            build = (Path("C:/lean4/tmp/m2_olean") if WINDOWS
                     else Path(tempfile.gettempdir()) / "m2_olean")
            build.mkdir(parents=True, exist_ok=True)
        else:
            build = Path(ctx.enter_context(tempfile.TemporaryDirectory(prefix="m2_olean_")))
        env["LEAN_PATH"] = os.pathsep.join([str(build), search_path()])
        if not options.compile and WINDOWS:
            # Delete only outputs of this verifier, even if a run fails.
            def cleanup():
                for source in ROOT.glob("*.lean"):
                    for suffix in (".olean", ".olean.server", ".olean.private", ".ir", ".ilean"):
                        (build / (source.stem + suffix)).unlink(missing_ok=True)
                if not any(build.iterdir()):
                    build.rmdir()
            ctx.callback(cleanup)
        if not options.compile:
            if "version 4.36.0," not in run([lean, "--version"]):
                raise SystemExit("Lean 4.36.0 is required")
        order = options.compile or modules()
        failed = []
        for name in order:
            if not name.isidentifier() or not (ROOT / (name + ".lean")).is_file():
                raise ValueError(f"unknown module {name}")
            try:
                out = run([lean, "-j", "2", "-DwarningAsError=true", "-o", str(build / (name + ".olean")),
                           name + ".lean"])
                for deps in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out):
                    extra = {s.strip() for s in deps.split(",")} - {"propext", "Quot.sound", "Classical.choice"}
                    if extra:
                        raise ValueError(f"{name}: unexpected axioms {sorted(extra)}")
                if not options.compile:
                    run([checker, "-v", name])
            except (SystemExit, ValueError) as exc:
                if options.compile:
                    raise
                failed.append(f"{name} ({exc})")
        if options.compile:
            return
        if not options.lean_only:
            for script in ("shell_certificate.py", "flat_certificate.py", "quadrature_nodes.py"):
                try:
                    run([sys.executable, "-B", script])
                except SystemExit as exc:
                    failed.append(f"{script} ({exc})")
        if failed:
            raise SystemExit("FAIL before the generated certificates: " + ", ".join(failed))
        generated = build / "VariationNodes.lean"
        generated_files = [generated]
        extra_count = 0
        try:
            run([sys.executable, "-B", "variation_certificate.py", "--emit-lean", str(generated)])
            inner_args = ["--pilot"] if env.get("M2_INNER_PILOT") == "1" else []
            run([sys.executable, "-B", "inner_certificate.py", "--emit-dir", str(build), *inner_args])
            generated_files.extend(sorted(build.glob("InnerData*.lean")))
            for src in generated_files:
                source = src.read_text(encoding="utf-8")
                if re.search(r"\b(sorry|sorryAx|admit|native_decide|implemented_by|axiom)\b", source):
                    raise ValueError("forbidden proof token in generated source")
                names = re.findall(r"^theorem (\w+)", source, re.M)
                if set(names) != set(re.findall(r"^#print axioms (\w+)", source, re.M)) or not names:
                    raise ValueError("missing generated axiom report")
                out = run([lean, "-j", "2", "-DwarningAsError=true", "-o", str(src.with_suffix(".olean")),
                           src.name], cwd=build)
                for deps in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out):
                    if {v.strip() for v in deps.split(",")} - {"propext", "Quot.sound", "Classical.choice"}:
                        raise ValueError("unexpected axiom in generated certificate")
                run([checker, "-v", src.stem], cwd=build)
                extra_count += 1
        except (SystemExit, ValueError) as exc:
            failed.append(f"generated certificates ({exc})")
        finally:
            for src in generated_files:
                src.unlink(missing_ok=True)
                src.with_suffix(".olean").unlink(missing_ok=True)
        if failed:
            raise SystemExit("FAIL: " + ", ".join(failed))
        emit(f"PASS: {len(order)} tracked and {extra_count} generated modules compiled sequentially and replayed")


if __name__ == "__main__":
    main()
