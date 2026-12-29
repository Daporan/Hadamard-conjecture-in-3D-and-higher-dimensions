module

public import Hadamard.Cyclic

@[expose] public section

/-!
# A balanced cyclic table of side 33
-/

/-! A cyclic certificate. Bit 33x+y is one for a negative entry. -/
namespace CyclicCube
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def bits33 : ℕ :=
  0xac30e79638be60ba43c790e3a351e877145e98d2a491e563d0eb246f9293eeca80aab2a764c623764e6a80e6c7ae100aefd6a4878bc193be570496cec66369226c9d457630e66b169d510c3ee7c0bd8e83960dfa12c9865b2c92d26759a138163af9a55a9b942623e43daa7f03f40932aa55e1477e6056868c4e76929c2bc6e3cbd8858800000000

def t33 : SignTable 33 := fromBits 33 bits33

theorem step33_1 : Triple t33 1 :=
  Packed.checked (x:=bits33) (by decide) (by decide +kernel)
theorem step33_3 : Triple t33 3 :=
  Packed.checked (x:=bits33) (by decide) (by decide +kernel)
theorem step33_5 : Triple t33 5 :=
  Packed.checked (x:=bits33) (by decide) (by decide +kernel)
theorem step33_11 : Triple t33 11 :=
  Packed.checked (x:=bits33) (by decide) (by decide +kernel)

theorem balanced33 : Balanced t33 := by
  let reps : List (Z 33) := [1, 3, 5, 11]
  have hr : ∀ x ∈ reps, Triple t33 x := by
    intro x hx
    simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact step33_1
    · exact step33_3
    · exact step33_5
    · exact step33_11
  have hc : ∀ h : Z 33, h ≠ 0 → covered 4 reps 5 h = true := by
    unfold reps; decide +kernel
  have ha : IsUnit (4 : Z 33) := ⟨⟨4, 25, by decide, by decide⟩, rfl⟩
  have h₁ : ∀ x y, t33 (4*x) (4*y) = t33 x y :=
    Packed.scale (by decide +kernel)
  have H (h : Z 33) (hh : h ≠ 0) : Triple t33 h :=
    triple_of_cover ha h₁ hr (hc h hh)
  unfold t33
  refine of_bits ?_ ?_ (fun h hh => (H h hh).1) (fun h hh => (H h hh).2.1)
    (fun h hh => (H h hh).2.2)
  · decide +kernel
  · simp only [Packed.sum_row _ (by decide : 33 ≤ 512) (by decide : Packed.row bits33 (0:Z 33) = 0)]
    decide +kernel

end CyclicCube
