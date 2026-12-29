#!/usr/bin/env bash
# Run from a Lean project with the pinned toolchain on PATH.
# Example in cubes/lean after lake env bash verify.sh --export
#   lake env bash ../../verification/recheck.sh
set -euo pipefail

guide="$(cd "$(dirname "$0")" && pwd)"
if [[ ! -s .verification/all.ndjson ]]; then
  echo "Run this in cubes/lean or hypercubes/lean after 'lake env bash verify.sh --export'." >&2
  exit 1
fi

export LEAN_NUM_THREADS=1
cd .verification
if [[ $# -eq 0 ]]; then
  set -- leanchecker-paranoid lean4lean nanoda_bin con-ron con-leche
fi
for name in "$@"; do
  echo "Rechecking all.ndjson with $name"
  case "$name" in
    leanchecker-paranoid) leanchecker-paranoid --from-export all.ndjson ;;
    lean4lean) lean4lean --import all.ndjson ;;
    nanoda_bin) nanoda_bin "$guide/nanoda.json" ;;
    con-ron) con-ron --verified --jobs=1 all.ndjson ;;
    con-leche) con-leche --verified --jobs=1 all.ndjson ;;
    *) echo "Unknown checker $name" >&2; exit 2 ;;
  esac
done
echo "All requested checks passed."
