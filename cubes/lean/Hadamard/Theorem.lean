module

public import Hadamard.Classification

@[expose] public section

/-!
# Hadamard cubes of all positive even orders

The sign condition and all three inner products are expanded in the public
statement below. The dimension is three. The two free indices in each
inner product range independently over the full side of the cube.
-/

namespace ProjectiveCube

theorem all_even (v : ℕ) (hv : 0 < v) (he : Even v) : HasCube v :=
   Atlas.Bridge.Cover.every_even hv he

theorem classification {v : ℕ} (hv : 1 < v) : HasCube v ↔ Even v :=
   ⟨fun h => even_of_cube h hv, all_even v (by omega)⟩

end ProjectiveCube

/-- For every positive even side there is a sign cube with pairwise
orthogonal parallel coordinate planes in each of the three directions. -/
theorem hadamard_cube_conjecture (v : ℕ) (hv : 0 < v) (he : Even v) :
    ∃ H : Fin v → Fin v → Fin v → ℤ,
      (∀ i j k, H i j k = 1 ∨ H i j k = -1) ∧
      (∀ a b, a ≠ b → ∑ j, ∑ k, H a j k * H b j k = 0) ∧
      (∀ a b, a ≠ b → ∑ i, ∑ k, H i a k * H i b k = 0) ∧
      (∀ a b, a ≠ b → ∑ i, ∑ j, H i j a * H i j b = 0) :=
   ProjectiveCube.all_even v hv he

#print axioms ProjectiveCube.all_even
#print axioms ProjectiveCube.classification
#print axioms hadamard_cube_conjecture
#print hadamard_cube_conjecture
