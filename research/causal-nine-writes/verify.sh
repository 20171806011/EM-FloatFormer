#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
umask 077
mode=${1:---fresh}
[[ $# -le 1 && ( $mode == --fresh || $mode == --quick ) ]] || exit 2
here=$(cd "$(dirname "$0")" && pwd -P)
base=$(cd "${ROLLING_DIR:-$here/../causal-rolling-width}" && pwd -P) || {
  echo "Set ROLLING_DIR to the pinned causal-rolling-width directory." >&2
  exit 1
}
scalar=$(cd "${SCALAR_DIR:-$here/../causal-fixed-scalar}" && pwd -P) || {
  echo "Set SCALAR_DIR to the pinned causal-fixed-scalar directory." >&2
  exit 1
}
alphabet=$(cd "${ALPHABET_DIR:-$here/../causal-alphabet-compiler}" && pwd -P) || {
  echo "Set ALPHABET_DIR to the pinned causal-alphabet-compiler directory." >&2
  exit 1
}
average=$(cd "${AVERAGE_DIR:-$here/../causal-average-width}" && pwd -P) || {
  echo "Set AVERAGE_DIR to the pinned causal-average-width directory." >&2
  exit 1
}
exchange=$(cd "${EXCHANGE_DIR:-$here/../causal-write-exchange}" && pwd -P) || {
  echo "Set EXCHANGE_DIR to the pinned causal-write-exchange directory." >&2
  exit 1
}
cd "$here"
sha256sum -c SHA256SUMS
sha256sum -c PREREG.sha256
(
  cd "$base"
  echo '7dab8538bd779f898a82daab0f6d996059f5410bff6391343286d8767d9d217c  SHA256SUMS' | sha256sum -c -
  sha256sum -c SHA256SUMS
)
(
  cd "$scalar"
  echo '9395cd23d7997369cd6936f439191cd3852abafdd85be61afef715550883631f  SHA256SUMS' | sha256sum -c -
  sha256sum -c SHA256SUMS
)
(
  cd "$alphabet"
  echo 'f035924be61325f84ef552e7a00e48f27452c45ee67d07239b085eb512e02dfb  SHA256SUMS' | sha256sum -c -
  sha256sum -c SHA256SUMS
)
(
  cd "$average"
  echo '515fbf3ec98712baf22c828196ef571c24c7b4ca72178d0f1af5f5846f476d07  SHA256SUMS' | sha256sum -c -
  sha256sum -c SHA256SUMS
)
(
  cd "$exchange"
  echo 'c68472248e39bc69ebfa7caca260c6afab306ce49c4c10d5ccac4c1faa4b57cb  SHA256SUMS' | sha256sum -c -
  sha256sum -c SHA256SUMS
)
[[ "$(cat lean-toolchain)" == 'leanprover/lean4:v4.36.0' ]]
cmp lean-toolchain "$base/lean-toolchain"
cmp lean-toolchain "$scalar/lean-toolchain"
cmp lean-toolchain "$alphabet/lean-toolchain"
cmp lean-toolchain "$average/lean-toolchain"
if [[ -n "${LEAN_BIN_DIR:-}" ]]; then export PATH="$LEAN_BIN_DIR:$PATH"; fi
cmp lean-toolchain "$exchange/lean-toolchain"
old=(Pigeon:3 Register:9 Arithmetic:11 Source:15 Reach:5 Model:6 Star:6 Cube:6 Lower:10 Bank:15 Counting:11 Edges:10 Persistence:6 Result:3)
inherited=(Ribbon:12 Columns:12 BeaconLaw:13 Tape:13 Recover:8 Relabel:6 Rotating:7 Cofinal:3 Transit:11 Isometry:8 Horizon:2 Fixed:4 Boundary:3 FiniteCase:3)
alpha=(Pack:6 Slots:5 Block:6 Swap:3 Compiler:5 Sandwich:7 Orbit:9 Digits:8 Three:9 Frame:4 Rows:3 Pentagon:9 PentOrbit:7 Parity:7 Separate:6 Weighted:4 Eight:5)
avg=(ArithmeticLaws:4 TensorMean:6 IntegralJensen:3 RateCut:5 WeightedFibres:3 ObservationPack:5 TiltLaw:7 WindowWords:7 SuffixWord:4 FrameBits:3 ConditionalLower:2 CostModels:5 ScoredWindow:3 AverageRate:4 LegacyLaw:4 AtDisagreement:5 LightHistory:2 ExactBall:3 TailMass:2 HeavyMass:4 HeavyTime:4 LegacyWindow:4 PairedRates:4)
nine=(LocalOverlap:5 BridgeWords:3 ElevenSteps:2 TestPair:3 ChargedWords:3 ClipAtEight:3 RatSums:6 SplitExpectation:5 SuffixCosts:5 ExpensiveBill:3 EightFails:4 LastCell:2 NineWriter:4 StoredProxy:4 MistakeUnits:5 EveryReport:3 ExactBills:4 WitnessRisk:5 NineResults:4)
new=(Decay:4 WeightedMean:2 TwoWeights:2 Distances:7 WritePack:3 SlopeFacts:6 WriteRate:3 OnlineWrite:4 PaidCut:3 BurstLoss:1 MeanExchange:5 BurstInject:5 AdaptiveOctet:6 TripleCell:6 PrefixReplay:3 CapWriter:4 PostBurst:6 PrefixMass:4 FeeMoments:5 TailCut:6 Outcome:7 HardBudget:3 BudgetSides:6 BurstResults:5)
tmp=$(mktemp -d)
tmp=$(cd "$tmp" && pwd -P)
cleanup() {
  rm -f -- "$tmp/exact.json"
  for spec in "${old[@]}" "${inherited[@]}" "${alpha[@]}" "${avg[@]}" "${new[@]}" "${nine[@]}"; do
    mod=${spec%:*}
    rm -f -- "$tmp/$mod.olean" "$tmp/$mod.lean" "$tmp/$mod.txt"
  done
  rmdir -- "$tmp"
}
trap cleanup EXIT
cpu=$(awk '/^Cpus_allowed_list:/ {split($2,c,/[-,]/); print c[1]}' /proc/self/status)
[[ "$cpu" =~ ^[0-9]+$ ]]
nice -n 19 prlimit --as=134217728 -- taskset -c "$cpu" python3 -I -B exact.py > "$tmp/exact.json"
cmp "$tmp/exact.json" exact.json
echo "PASS: exact.json reproduced"
limited() { nice -n 19 prlimit --as=2999984128 -- taskset -c "$cpu" "$@"; }
export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=4096 MALLOC_ARENA_MAX=1
export MIMALLOC_ARENA_EAGER_COMMIT=0 MIMALLOC_RESERVE_OS_MEMORY=0
export MIMALLOC_ALLOW_LARGE_OS_PAGES=0 MIMALLOC_ARENA_RESERVE=64M
unset LEAN_SYSROOT LEAN_PATH
root=$(limited lean --print-prefix)
export LEAN_SYSROOT="$root" PATH="$root/bin:$PATH" LEAN_PATH="$tmp"
version=$(limited "$root/bin/lean" --version)
[[ "$version" == *"version 4.36.0,"* ]]
[[ "$version" == *"commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,"* ]]
[[ -x "$root/bin/leanchecker" ]]
echo "$version"
cd "$tmp"
prev=Init
check() {
  local src=$1 ns=$2 spec mod n
  shift 2
  for spec in "$@"; do
    mod=${spec%:*}
    n=${spec#*:}
    # No input object code or checkout-local tooling is loaded.
    cp -- "$src/$mod.lean" "$mod.lean"
    grep -E "  $mod[.]lean$" "$src/SHA256SUMS" | sha256sum -c -
    if grep -En '\<(sorry|admit|axiom|unsafe|native_decide|extern|run_tac|set_option)\>' "$mod.lean"; then
      echo "Unapproved proof shortcut or option" >&2
      exit 1
    fi
    if [[ "$mod" == Orbit ]]; then
      [[ "$prev" == Sandwich && "$(grep '^import ' "$mod.lean")" == $'import Sandwich\nimport FiniteCase' ]]
    else
      [[ "$(grep '^import ' "$mod.lean")" == "import $prev" ]]
    fi
    [[ "$(grep -c '^theorem ' "$mod.lean")" == "$n" ]]
    cmp <(awk '/^theorem / {print $2}' "$mod.lean") <(grep "^#print axioms $ns[.]" "$mod.lean" | awk -F. '{print $NF}')
    limited "$root/bin/lean" -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" > "$tmp/$mod.txt"
    cmp "$src/AXIOMS_$mod.txt" "$tmp/$mod.txt"
    [[ "$(wc -l < "$tmp/$mod.txt")" -eq "$n" ]]
    if grep -Ev "^'$ns\\.[A-Za-z_.0-9]+' (does not depend on any axioms|depends on axioms: \\[(propext|Quot\\.sound|Classical\\.choice)(, (propext|Quot\\.sound|Classical\\.choice))*\\])$" "$tmp/$mod.txt"; then
      echo "Unexpected axiom report: $mod" >&2
      exit 1
    fi
    echo "PASS: $mod -t0, $n named theorem reports match"
    limited "$root/bin/leanchecker" -v "$mod"
    prev=$mod
  done
}
check "$base" Rolling "${old[@]}"
check "$scalar" Beacon "${inherited[@]}"
prev=Result
check "$alphabet" Bridge "${alpha[@]}"
check "$average" Window "${avg[@]}"
check "$exchange" Switching "${new[@]}"
check "$here" Nine "${nine[@]}"
if [[ $mode == --fresh ]]; then
  limited "$root/bin/leanchecker" --fresh -v NineResults
fi
echo "PASS: exact nine writes $mode"
