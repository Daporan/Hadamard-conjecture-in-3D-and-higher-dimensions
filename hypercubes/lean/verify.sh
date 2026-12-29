#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="$PWD/.verification"
mkdir -p "$out"
export LEAN_PATH="$out:${LEAN_PATH:-}"
checker=leanchecker
if command -v leanchecker-paranoid >/dev/null; then
  checker=leanchecker-paranoid
fi
export LEAN_NUM_THREADS=1
lean --version
for module in Hyperplanes Check; do
  echo "Elaborating $module.lean"
  lean -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
  echo "Replaying $module with $checker"
  "$checker" -v "$module"
done
echo "Both files passed elaboration and kernel replay."

if [[ "${1:-}" == "--export" ]]; then
  echo "Exporting the main declarations and their dependencies."
  leanexport Check -- all_orders_and_dimensions at_four half_agreements \
    FourSpace.classification > "$out/all.ndjson"
  echo "Rechecking the export with Lean."
  leanchecker --from-export "$out/all.ndjson"
fi
