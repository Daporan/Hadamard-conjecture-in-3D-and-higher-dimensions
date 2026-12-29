module

public import Hadamard.Cyclic

@[expose] public section

/-!
# A balanced cyclic table of side 21
-/

/-! A cyclic certificate. Bit 21x+y is one for a negative entry. -/
namespace CyclicCube
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def bits21 : ℕ :=
  0xf32621a2eb43f03a14cf589cac4b5b4164b692937598b2c873e145e259caaa8d72a4be1195ae41bf283022fe8307ba3b3263c638800000

def t21 : SignTable 21 := fromBits 21 bits21

theorem step21_1 : Triple t21 1 :=
  Packed.checked (x:=bits21) (by decide) (by decide +kernel)
theorem step21_2 : Triple t21 2 :=
  Packed.checked (x:=bits21) (by decide) (by decide +kernel)
theorem step21_3 : Triple t21 3 :=
  Packed.checked (x:=bits21) (by decide) (by decide +kernel)
theorem step21_7 : Triple t21 7 :=
  Packed.checked (x:=bits21) (by decide) (by decide +kernel)

theorem balanced21 : Balanced t21 := by
  let reps : List (Z 21) := [1, 2, 3, 7]
  have hr : ∀ x ∈ reps, Triple t21 x := by
    intro x hx
    simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact step21_1
    · exact step21_2
    · exact step21_3
    · exact step21_7
  have hc : ∀ h : Z 21, h ≠ 0 → covered 4 reps 3 h = true := by
    unfold reps; decide +kernel
  have ha : IsUnit (4 : Z 21) := ⟨⟨4, 16, by decide, by decide⟩, rfl⟩
  have h₁ : ∀ x y, t21 (4*x) (4*y) = t21 x y :=
    Packed.scale (by decide +kernel)
  have H (h : Z 21) (hh : h ≠ 0) : Triple t21 h :=
    triple_of_cover ha h₁ hr (hc h hh)
  unfold t21
  refine of_bits ?_ ?_ (fun h hh => (H h hh).1) (fun h hh => (H h hh).2.1)
    (fun h hh => (H h hh).2.2)
  · decide +kernel
  · simp only [Packed.sum_row _ (by decide : 21 ≤ 512) (by decide : Packed.row bits21 (0:Z 21) = 0)]
    decide +kernel

end CyclicCube
