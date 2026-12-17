#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
umask 077
here=$(cd "$(dirname "$0")" && pwd -P)
witness=$(cd "${1:-$here/../causal-ebq-witness}" && pwd -P)
mode=${2:---cpu}
[[ $# -le 2 && ( "$mode" == --cpu || "$mode" == --lean ) ]] || exit 2
cd "$here"
sha256sum -c SHA256SUMS
sha256sum -c PREREG.sha256
sha256sum -c FIRST.sha256
tmp=$(mktemp -d)
tmp=$(cd "$tmp" && pwd -P)
cleanup() {
  rm -f -- "$tmp"/{first.json,residue.json,PanelResidue.lean,PanelResidue.olean,axioms.txt}
  rmdir "$tmp"
}
trap cleanup EXIT
python3 -I -B -S exercise.py "$witness" > "$tmp/first.json"
cmp expected.json "$tmp/first.json"
python3 -I -B -S residue.py "$witness" > "$tmp/residue.json"
cmp residue.json "$tmp/residue.json"
echo 'PASS: frozen synthetic faults, joint counts, and separate residue interpretation'
if [[ "$mode" == --cpu ]]; then exit 0; fi

if [[ -n "${LEAN_BIN_DIR:-}" ]]; then export PATH="$LEAN_BIN_DIR:$PATH"; fi
export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=4096 MALLOC_ARENA_MAX=1
export MIMALLOC_ARENA_EAGER_COMMIT=0 MIMALLOC_RESERVE_OS_MEMORY=0
export MIMALLOC_ALLOW_LARGE_OS_PAGES=0 MIMALLOC_ARENA_RESERVE=64M
unset LEAN_SYSROOT LEAN_PATH
cpu=$(awk '/^Cpus_allowed_list:/ {split($2,c,/[-,]/); print c[1]}' /proc/self/status)
limited() { nice -n 19 prlimit --as=2999984128 -- taskset -c "$cpu" "$@"; }
cp PanelResidue.lean "$tmp"
cd "$tmp"
root=$(limited lean --print-prefix)
export LEAN_SYSROOT="$root" LEAN_PATH="$tmp"
version=$(limited "$root/bin/lean" --version)
[[ "$version" == *"version 4.36.0,"* && "$version" == *"commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,"* ]]
echo "$version"
[[ "$(grep '^import ' PanelResidue.lean)" == 'import Init' ]]
if grep -En '\<(sorry|admit|axiom|unsafe|native_decide|extern|run_tac|set_option)\>' PanelResidue.lean; then
  exit 1
fi
limited "$root/bin/lean" -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o PanelResidue.olean PanelResidue.lean > axioms.txt
cmp "$here/AXIOMS.txt" axioms.txt
cat axioms.txt
limited "$root/bin/leanchecker" --fresh -v PanelResidue
echo 'PASS: Init-only residue core and fresh replay'
