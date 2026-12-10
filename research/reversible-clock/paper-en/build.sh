#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=./build
if [ "$#" -gt 0 ]; then out="$1"; fi
mkdir -p "$out"
if [ -z "${SOURCE_DATE_EPOCH:-}" ]; then export SOURCE_DATE_EPOCH=1796932800; fi
export FORCE_SOURCE_DATE=1
for _ in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory="$out" retention-recomputation.tex
done
