#!/usr/bin/env bash
# Independent specification for the three claims, using only Mathlib.
# Run in cubes/lean after lake env bash verify.sh --export.
# The separate input below names the obligations for the comparator.
# It is never imported or used as an assumption by the proof.
set -euo pipefail

if [[ ! -s .verification/all.ndjson || ! -e Hadamard.lean ]]; then
  echo "Run this from cubes/lean after 'lake env bash verify.sh --export'." >&2
  exit 1
fi

export LEAN_NUM_THREADS=1
mkdir -p .verification/targets
cd .verification/targets
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
cat > Targets.lean <<'END_TARGETS'
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

open Finset

axiom hadamard_cube_conjecture : ∀ s : ℕ, 0 < s → Even s →
  ∃ A : Fin s → Fin s → Fin s → ℤ,
    (∀ x y z, A x y z = 1 ∨ A x y z = -1) ∧
    (∀ i j, i ≠ j → (∑ y, ∑ z, A i y z * A j y z) = 0) ∧
    (∀ i j, i ≠ j → (∑ x, ∑ z, A x i z * A x j z) = 0) ∧
    (∀ i j, i ≠ j → (∑ x, ∑ y, A x y i * A x y j) = 0)

axiom ProjectiveCube.all_orders_and_dimensions {s k : ℕ} : 1 < s → 2 ≤ k →
  ((∃ A : (Fin (k+1) → Fin s) → ℤ, (∀ x, A x = 1 ∨ A x = -1) ∧
    ∀ (i : Fin (k+1)) (a b : Fin s), a ≠ b →
      (∑ t : Fin k → Fin s, A (i.insertNth a t) * A (i.insertNth b t)) = 0)
     ↔ Even s)

axiom ProjectiveCube.half_agreements {s k : ℕ} : 1 < s → 2 ≤ k →
  ((∃ A : (Fin (k+1) → Fin s) → ℤ, (∀ x, A x = 1 ∨ A x = -1) ∧
    ∀ (i : Fin (k+1)) (a b : Fin s), a ≠ b →
      2 * #{t : Fin k → Fin s | A (i.insertNth a t) = A (i.insertNth b t)} = s^k)
     ↔ Even s)
END_TARGETS
lean -DwarningAsError=true -o Targets.olean Targets.lean
leanexport Targets -- hadamard_cube_conjecture ProjectiveCube.all_orders_and_dimensions \
  ProjectiveCube.half_agreements > targets.ndjson

# First check the actual proof and then test that it discharges all three claims.
con-leche --verified --jobs=1 --compare targets.ndjson ../all.ndjson
