"""Check source-to-axiom coverage and kernel replay in an empty build tree."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
VERSION = "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)"
PATTERN = re.compile(r"(?m)^theorem\s+(\w+)")
PRINT = re.compile(r"(?m)^#print axioms Spectral\.(\w+)$")


def replay():
    modules = [line.split()[1] for line in (ROOT/"Replay.lean").read_text().splitlines()
               if line.startswith("import ")] + ["Replay"]
    if set(modules) != {p.stem for p in ROOT.glob("*.lean")} or len(modules) != len(set(modules)):
        raise ValueError("Module list incomplete or duplicated")
    commands = []
    all_names = set()
    env = os.environ.copy()
    deps = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    if not deps:
        raise ValueError("Please set LEAN_PATH to built dependencies.")
    with tempfile.TemporaryDirectory(prefix="spectral-proof-") as run:
        env["LEAN_PATH"] = os.pathsep.join([run] + deps)

        def execute(*cmd):
            cmdline = "+ " + " ".join(cmd)
            print(cmdline, file=sys.stderr, flush=True)
            result = subprocess.run(cmd, cwd=run, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            if result.returncode != 0:
                raise RuntimeError(f"{cmdline} exited {result.returncode}\n{result.stdout}")
            commands.extend([cmdline, result.stdout.rstrip(), "exit 0"])
            return result.stdout.rstrip()

        if execute("lean", "--version") != VERSION:
            raise RuntimeError("Unexpected Lean build. Re-run on the recorded toolchain.")
        for mod in modules:
            src = mod + ".lean"
            shutil.copyfile(ROOT/src, Path(run)/src)
            code = (Path(run)/src).read_text()
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|extern)\b",code):
                raise ValueError(f"Disabled construct in {src}")
            names = PATTERN.findall(code)
            if names != PRINT.findall(code) or set(names) & all_names or len(set(names)) != len(names):
                raise ValueError(f"Incomplete or duplicate axiom reports in {src}")
            all_names.update(names)
            output = execute("lean","-j2","--trust=0","-DwarningAsError=true",
                             "-o",mod+".olean",src)
            if len(names) != len(output.splitlines()):
                raise ValueError(f"Unexpected transcript for {src}\n{output}")
            for name, line in zip(names, output.splitlines()):
                start = "'Spectral." + name + "' "
                if not line.startswith(start):
                    raise ValueError(line)
                proof = line[len(start):]
                if proof == "does not depend on any axioms":
                    continue
                match = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", proof)
                if not match or not set(match[1].split(", ")) <= ALLOWED:
                    raise ValueError(line)
            execute("leanchecker", "-v", mod)
        execute("leanchecker","--fresh","-v","Replay")
    commands.append(f"PASS {len(modules)-1} proof modules, {len(all_names)} named theorems, full fresh replay")
    return "\n".join(commands)+"\n"


if __name__ == "__main__":
    result = replay()
    if sys.argv[1:] == ["--print"]:
        sys.stdout.write(result)
    elif sys.argv[1:]:
        raise ValueError("Use no arguments or --print")
    elif result.encode() != (ROOT/"records"/"lean.txt").read_bytes():
        raise ValueError("Fresh kernel transcript differs")
    else:
        print(result.splitlines()[-1])
