module

public import Hadamard.Cyclic

@[expose] public section

/-!
# A balanced cyclic table of side 35
-/

/-! A cyclic certificate. Bit 35x+y is one for a negative entry. -/
namespace CyclicCube
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024

def bits35 : ℕ :=
  0x3463367982db0be0f2591f486e22ef147a860e5e38f2c9341a3f5a5694a560c84fe7717c9b01b32b42a56b949eddc98045a612fb947c05f4a99c6319ce74e0cbc70aaf0e8b85792c8cae1155a696d48c9cd78a4cdb22e4cc631ce639ac35e5152eaa26f901833ee3e132e4e89b19abdd2222aa6e26f094b5a96a5fd78202d173ad4a857dd700a2ce6467f00da436ff00b17c326f0000000000

def t35 : SignTable 35 := fromBits 35 bits35

theorem step35_1 : Triple t35 1 :=
  Packed.checked (x:=bits35) (by decide) (by decide +kernel)
theorem step35_5 : Triple t35 5 :=
  Packed.checked (x:=bits35) (by decide) (by decide +kernel)
theorem step35_7 : Triple t35 7 :=
  Packed.checked (x:=bits35) (by decide) (by decide +kernel)

theorem balanced35 : Balanced t35 := by
  let reps : List (Z 35) := [1, 5, 7]
  have hr : ∀ x ∈ reps, Triple t35 x := by
    intro x hx
    simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact step35_1
    · exact step35_5
    · exact step35_7
  have hc : ∀ h : Z 35, h ≠ 0 → covered 2 reps 12 h = true := by
    unfold reps; decide +kernel
  have ha : IsUnit (2 : Z 35) := ⟨⟨2, 18, by decide, by decide⟩, rfl⟩
  have h₁ : ∀ x y, t35 (2*x) (2*y) = t35 x y :=
    Packed.scale (by decide +kernel)
  have H (h : Z 35) (hh : h ≠ 0) : Triple t35 h :=
    triple_of_cover ha h₁ hr (hc h hh)
  unfold t35
  refine of_bits ?_ ?_ (fun h hh => (H h hh).1) (fun h hh => (H h hh).2.1)
    (fun h hh => (H h hh).2.2)
  · decide +kernel
  · simp only [Packed.sum_row _ (by decide : 35 ≤ 512) (by decide : Packed.row bits35 (0:Z 35) = 0)]
    decide +kernel

end CyclicCube
