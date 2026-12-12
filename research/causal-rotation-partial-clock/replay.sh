#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
mode=${1:-verify}
case "$mode" in
  verify|--fresh) sha256sum -c SHA256SUMS ;;
  --record) ;;
  *) echo "usage: bash replay.sh [--fresh|--record]" >&2; exit 2 ;;
esac
# Keep the pinned dependencies immutable even when regenerating records.
sha256sum --quiet -c - <<'PINNED'
1bb35dd815a446e2863faaa48b3567ef2ebf770a4b0768ddd1c92271c52a3ef6  RotatingLower.lean
e3f4a582fae85cbecd7c0bc1ff7d3b8862e61145ab4774ff50e7b43dedb1c0c9  ClockMass.lean
aaf61e788943256f96db8e33db2ae335e2c342492c862b4080c2071bc0457265  JointStream.lean
ba64c75594ccee7863e8a365141bc016eec9577e73c021e92f8f059ea79c1653  Annuli.lean
PINNED
mods=(Period Rates Annuli Geometry Growth Network JoinPaths Closure Angles RotatingLower ClockMass
      Experiment Capacity PhysicalLower JointStream PeriodicRotation Charges RecordWidths Certificates Signal
      Decision Costs Two Lag LagRecords
      Affine Five Obstruction Promise Exhaustive AllResults)
tmp=$(mktemp -d "$PWD/.phase-replay.XXXXXXXX")
cleanup() {
  for mod in "${mods[@]}"; do rm -f "$tmp/$mod.olean"; done
  rm -f "$tmp"/{CHECK.json,FINITE.json,ORACLE.json,STRUCTURAL.json,LEAN.txt,CHECKER.txt,FRESH.txt}
  rmdir "$tmp"
}
trap cleanup EXIT
# No user-site imports. The raw-table solver reads Solver A's output only
# for its final additional witness checks.
python3 -I check.py > "$tmp/CHECK.json"
python3 -I finite.py > "$tmp/FINITE.json"
(cd "$tmp" && python3 -I ../oracle.py > ORACLE.json)
python3 -I structural.py > "$tmp/STRUCTURAL.json"
export LEAN_PATH="$tmp:$LEAN_PATH"
lean --version > "$tmp/CHECKER.txt"
lean --githash >> "$tmp/CHECKER.txt"
for mod in "${mods[@]}"; do
  printf 'Checking %s\n' "$mod"
  if ! lean --trust=0 -j2 -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" >> "$tmp/LEAN.txt"; then
    tail -n 50 "$tmp/LEAN.txt" >&2
    exit 1
  fi
  if ! (
    cd "$tmp" || exit 1
    LEAN_PATH=".:$LEAN_PATH" leanchecker --verbose "$mod" || exit 1
    echo "leanchecker $mod exit 0"
  ) >> "$tmp/CHECKER.txt" 2>&1; then
    tail -n 40 "$tmp/CHECKER.txt" >&2
    exit 1
  fi
done
python3 -I - "$tmp/LEAN.txt" "${mods[@]}" <<'PY'
import re, sys, pathlib
mods = {f.stem for f in pathlib.Path('.').glob('*.lean')}
assert mods == set(sys.argv[2:])
seen = set()
def imported_by(m):
    if m in seen: return
    seen.add(m)
    for name in re.findall(r"^import (\S+)", pathlib.Path(m+'.lean').read_text(), re.M):
        if name in mods: imported_by(name)
imported_by('AllResults')
assert mods == seen, mods-seen
reports = pathlib.Path(sys.argv[1]).read_text()
lines = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                   reports, re.M)
sources = [pathlib.Path(mod+'.lean').read_text() for mod in sys.argv[2:]]
for path in sys.argv[2:]:
    src = pathlib.Path(path + ".lean").read_text()
    assert not re.search(r"\b(?:sorry|sorryAx|admit|native_decide|unsafe|axiom)\b", src), path
    declared = re.findall(r"^(?:theorem|lemma) (\S+)", src, re.M)
    reported = re.findall(r"^#print axioms (\S+)", src, re.M)
    assert all(any(name == r or r.endswith('.'+name) for r in reported) for name in declared), path
assert len(lines) == sum(src.count('#print axioms ') for src in sources)
assert len(set(n for n, _ in lines)) == len(lines)
used = {a.strip() for _, group in lines for a in group.split(',') if a.strip()}
assert used == {'propext', 'Classical.choice', 'Quot.sound'}, used
assert 'sorryAx' not in reports
required = {'PhaseCost.Rotation.certified','PhaseCost.Rotation.on_records','PhaseCost.Rotation.main',
            'PhaseCost.Rotation.physical_optimum','PhaseCost.Rotation.public_optimum',
            'PhaseCost.Rotation.skip_iff','PhaseCost.Rotation.unbounded',
            'PhaseCost.Rotation.late_width','PhaseCost.Signal.rotation_signal',
            'PhaseCost.Five.all_periods','PhaseCost.Lag.matched_pair'}
assert required <= {n for n, _ in lines}
print(f"{len(lines)} axiom reports. Axioms used: {sorted(used)}")
PY
artifacts=(CHECK.json FINITE.json ORACLE.json STRUCTURAL.json LEAN.txt CHECKER.txt)
if [[ "$mode" == --record || "$mode" == --fresh ]]; then
  echo 'Replaying AllResults and all transitive imports from an empty kernel environment.'
  if ! (
    cd "$tmp" || exit 1
    export LEAN_NUM_THREADS=2
    LEAN_PATH=".:$LEAN_PATH" leanchecker --fresh --verbose AllResults || exit 1
    echo "leanchecker --fresh AllResults exit 0"
  ) > "$tmp/FRESH.txt" 2>&1; then
    tail -n 60 "$tmp/FRESH.txt" >&2
    exit 1
  fi
  artifacts+=(FRESH.txt)
fi
if [[ "$mode" == --record ]]; then
  for f in "${artifacts[@]}"; do cp "$tmp/$f" "$f"; done
  sha256sum *.md *.lean *.py *.sh "${artifacts[@]}" > SHA256SUMS
else
  for f in "${artifacts[@]}"; do cmp "$tmp/$f" "$f"; done
fi
echo 'Exact decisions, arithmetic checks, Lean elaboration and module replays passed.'
