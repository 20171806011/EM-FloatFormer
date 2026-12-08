#!/usr/bin/env bash
# Rebuild every proof and replay the algorithms. Default mode checks the archive.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
mode=${1:---check}
case "$mode" in --check|--record) ;; *) echo "Usage: $0 [--check|--record]" >&2; exit 2;; esac
lean_bin=${LEAN:-lean}
version=$("$lean_bin" --version)
case "$version" in *'version 4.19.0,'*'commit 6caaee842e94'*) ;; *)
    echo "Select leanprover/lean4:v4.19.0, got $version" >&2; exit 2;;
esac
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir "$build/out"
export LEAN_PATH="$build"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
kernel="$build/out/kernel.txt"
compile() {
    local directory=$1 module=$2
    echo "Checking $module.lean"
    echo "== $module.lean ==" >> "$kernel"
    if ! (cd "$directory" && "$lean_bin" -DwarningAsError=true -o "$build/$module.olean" "$module.lean") > "$build/current.log" 2>&1; then
        cat "$build/current.log" >&2
        return 1
    fi
    cat "$build/current.log" >> "$kernel"
}
for m in Boundary GridRisk LateQueries Threshold Hall; do compile "$here/../m5_fold_memory" "$m"; done
for m in OneBit SCC Obstructions Blocks Structure Examples Product RiskBridge StructuredRisk ExampleRisk ProductRisk HardColors HardGeometry Hardness FourColors FourGeometry FourHardness HardMenus; do
    compile "$here" "$m"
done
"$lean_bin" -DwarningAsError=true Run.lean > "$build/out/lean-run.txt"
python3 check.py > "$build/out/examples.json"
python3 direct_risk.py > "$build/out/direct-risk.json"
python3 one_bit.py --self-check > "$build/out/one-bit.json"
python3 cluster_solver.py --self-check > "$build/out/cluster.json"
python3 block_solver.py --self-check > "$build/out/blocks.json"
python3 hardness_check.py --self-check > "$build/out/hardness.json"
python3 - "$kernel" <<'PY'
import pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text()
old, new = text.split("== OneBit.lean ==")
records = re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(records) != len(re.findall(r"^'", text, re.M)):
    raise SystemExit("Unrecognized Lean axiom record")
for name, axioms in records:
    unexpected = set(axioms.replace("\n", " ").split(", ")) - allowed - {""}
    if unexpected:
        raise SystemExit(f"{name}: unexpected axioms {unexpected}")
built = set(re.findall(r"^== (\w+)\.lean ==", text, re.M))
for path in pathlib.Path(".").glob("*.lean"):
    if path.stem != "Run" and path.stem not in built:
        raise SystemExit(f"Missing module in build: {path.name}")
    src = path.read_text()
    uncommented = re.sub(r"/\-.*?\-/", "", src, flags=re.S)
    uncommented = re.sub(r"--[^\n]*", "", uncommented)
    if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", uncommented):
        raise SystemExit(f"Unexpected proof primitive in {path.name}")
    reports = [n.split(".")[-1] for n in re.findall(r"^#print axioms ([\w.]+)", src, re.M)]
    declarations = re.findall(r"^(?:private )?(?:theorem|lemma) (\w+)", src, re.M)
    if set(reports) != set(declarations) or len(reports) != len(declarations):
        raise SystemExit(f"Incomplete axiom ledger in {path.name}")
count = lambda part: len(re.findall(r"^'", part, re.M))
print(f"{count(old)} dependency and {count(new)} new axiom reports")
PY
if [[ "$mode" == --record ]]; then
    mkdir -p evidence
    cp "$build/out/"* evidence/
else
    for output in "$build/out/"*; do diff -u "evidence/${output##*/}" "$output"; done
fi
echo "Complete: kernel, executable encoders, and independent Python checks."
