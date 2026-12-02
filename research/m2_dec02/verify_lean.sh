#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
case "$(lean --version)" in
  *"version 4.36.0,"*) ;;
  *) echo "Lean 4.36.0 is required for this replay" >&2; exit 1 ;;
esac
check_dir=$(mktemp -d)
trap 'rm -rf "$check_dir"' EXIT
for module in Geometry FlatEnergy ShellWeight Shell FlatTent Packing Signature
do
  echo "building $module"
  lean -DwarningAsError=true -o "$check_dir/$module.olean" "$module.lean"
  LEAN_PATH="$check_dir" leanchecker -v "$module"
done
echo "PASS: all seven modules built and replayed"
