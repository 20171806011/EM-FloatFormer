#!/bin/bash
# Optional network step. Use a new directory. No push, checkout of the user's
# main branch, credentials, model download, or V42 activity.
set -euo pipefail
if [[ "$#" -ne 1 || -e "$1" ]]; then
  printf '%s\n' 'usage: bash code/get_public.sh NEW_EMPTY_PATH (must not exist)' >&2
  exit 2
fi
mkdir -p "$1"
cd "$1"
git init --quiet
git remote add origin https://github.com/20171806011/EM-FloatFormer.git
git config remote.origin.promisor true
git config remote.origin.partialclonefilter blob:none
T=83e20cbf7efd1f1ae64e90532674d671cd24decc
N=00c7d0cefd079d0273605ebf3b72db4c67e6a3d8
P=research/stage14_open_signal
git fetch --no-tags --depth=1 --filter=blob:none origin "$T" "$N"
git restore --source="$T" --worktree -- research/lv5-reverse-frontier-dec14
git restore --source="$N" --worktree -- "$P/v38-domain-gate-dec15" "$P/v39-clock-soft-host-dec15" \
 "$P/v40-text-measurability-dec15" "$P/v41-orthogonal-text-dec15" \
 "$P/native_iq_0p5b_verified/rounds-v07-v21/emf-native-iq-v17.zip" \
 "$P/native_iq_0p5b_verified/rounds-v07-v21/emf-native-iq-v20.zip" \
 "$P/native_iq_0p5b_verified/rounds-v07-v21/PACKAGES.json"
