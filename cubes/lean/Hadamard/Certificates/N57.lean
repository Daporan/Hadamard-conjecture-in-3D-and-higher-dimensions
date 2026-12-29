module

public import Hadamard.Cyclic

@[expose] public section

/-!
# A balanced cyclic table of side 57
-/

/-! A cyclic certificate. Bit 57x+y is one for a negative entry. -/
namespace CyclicCube
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def bits57 : ℕ :=
  0xd958c58cb9caca1217b82af885ef4f0b037909f97a21568f433d0e97543869098ded3e61bbef20abec2282afb9c813f6330189a5bbf30227a598c9d5ca58aad8138d960ea3e793534c2fcdc2625e2e106467aa1bd9dd90308a2977de6e942e17b98a5e25174aef2b178453f2039dbc3e24605e1628498edbd61d238b92fa2d8b4f50c9ea1b3d433da4833a7751a31a7468f6063bf20bfc0117b69b485388ee2db2a57921818fc957d3455453d0d602ae15feb6e4493b9d51981dc5c46b9d1a3308d269db75d4515712adc621386f6e881f761861e796c2e8be8a9873511e49b2ea86c9e9ad29af2812276ecf670e8629785a43fdc603c314b9874b8e5a396e894a0d3ad3ea5632a0ce8b7467b5e14179b3726168d27319a72b4ce11375d67ed306504a5a6c92b17b649f81004b5a56dfee4c141790ecafaa5580261745f6fe722136e01fc69ba1e2c2ba4da2fca13b5be769230ca2388b9d62e519ba0eb35e3871c2b919573e883ee8354926ef2562b611b28ea2fcd5302eb2269fcbfc016036a271a360f93a71e3c5f9e2370c0b8800000000000000

def t57 : SignTable 57 := fromBits 57 bits57

theorem step57_1 : Triple t57 1 :=
  Packed.checked (x:=bits57) (by decide) (by decide +kernel)
theorem step57_3 : Triple t57 3 :=
  Packed.checked (x:=bits57) (by decide) (by decide +kernel)
theorem step57_5 : Triple t57 5 :=
  Packed.checked (x:=bits57) (by decide) (by decide +kernel)
theorem step57_19 : Triple t57 19 :=
  Packed.checked (x:=bits57) (by decide) (by decide +kernel)

theorem balanced57 : Balanced t57 := by
  let reps : List (Z 57) := [1, 3, 5, 19]
  have hr : ∀ x ∈ reps, Triple t57 x := by
    intro x hx
    simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact step57_1
    · exact step57_3
    · exact step57_5
    · exact step57_19
  have hc : ∀ h : Z 57, h ≠ 0 → covered 4 reps 9 h = true := by
    unfold reps; decide +kernel
  have ha : IsUnit (4 : Z 57) := ⟨⟨4, 43, by decide, by decide⟩, rfl⟩
  have h₁ : ∀ x y, t57 (4*x) (4*y) = t57 x y :=
    Packed.scale (by decide +kernel)
  have H (h : Z 57) (hh : h ≠ 0) : Triple t57 h :=
    triple_of_cover ha h₁ hr (hc h hh)
  unfold t57
  refine of_bits ?_ ?_ (fun h hh => (H h hh).1) (fun h hh => (H h hh).2.1)
    (fun h hh => (H h hh).2.2)
  · decide +kernel
  · simp only [Packed.sum_row _ (by decide : 57 ≤ 512) (by decide : Packed.row bits57 (0:Z 57) = 0)]
    decide +kernel

end CyclicCube
