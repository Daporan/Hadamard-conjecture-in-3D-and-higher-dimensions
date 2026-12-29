#!/usr/bin/env bash
# Run under lake env, or with a matching Mathlib already on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
out="$PWD/.verification"
mkdir -p "$out"
export LEAN_PATH="$out:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
checker=leanchecker
if command -v leanchecker-paranoid >/dev/null; then
  checker=leanchecker-paranoid
fi
lean --version
while read -r module; do
  file=${module//.//}
  echo "Elaborating $file.lean"
  mkdir -p "$out/$(dirname "$file")"
  lean -DwarningAsError=true -o "$out/$file.olean" "$file.lean"
  # The root file contains only an import and axiom reports. Passing the
  # root prefix to the checker would rerun all the earlier replays.
  if [[ "$module" != Hadamard ]]; then
    echo "Replaying $module with $checker"
    "$checker" -v "$module"
  fi
done < modules
echo "All files elaborated and all proof modules replayed."

if [[ "${1:-}" == "--export" ]]; then
  echo "Exporting the three principal declarations and their dependencies."
  leanexport Hadamard -- hadamard_cube_conjecture \
    ProjectiveCube.all_orders_and_dimensions ProjectiveCube.half_agreements \
    > "$out/all.ndjson"
  echo "Rechecking the export with Lean."
  leanchecker --from-export "$out/all.ndjson"
fi
