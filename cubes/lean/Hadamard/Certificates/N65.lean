module

public import Hadamard.Cyclic

@[expose] public section

/-!
# A balanced cyclic table of side 65
-/

/-! A cyclic certificate. Bit 65x+y is one for a negative entry. -/
namespace CyclicCube
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024

def bits65 : ℕ :=
  0x25a7b2f4fc7230e02e5aa7c80d7a991d64553149dfd1097d08346c80faf0d97dce2a3b434a9f54f0a4247f7de0c15295e4cd0d79cd2c73b8201a7ae3fdf0406c99f44c5f6924f405d8b495e62b1471a9cd6746887549f1e18ea26b1e85009bddf341ec7ab1a6b199e30407b9c6be63c899a63d23699e44b8675130a8978bee549f50cde2fa366a45e26052592c77655cd82b6a798b5fc518805b88d6d293b597ac295624de38b450775ca9b03aaaf188d9eaa3db4944a45c1bcf92ee16db624c43f861866c1669f90dd84efac2be97294862365aa72881517598df8f7ee8a8a5da4c0583c44dfa647233c66d03ec1722eb83f8341f2332653f53a70adbcb56184302f3e8be7a0610c3569eda872e57e5326627c160fe0eba2741be05b31e627132fd911e0d0192dd28a8bbf78fd8cd745408a72ad3623094a74bea1afb90dd84fcb341b30c30fe119236db43ba4f9ec1d1291496de2abcd88c7aaae06ca9d7705168e3d92354a1af4d6e4a5b588ed008c51fd68cf2b6a0d9d53771a4d250323d12b362fa3d9857c953be8f48a8645730e913ccb625e32cc89e33eb1cef01063ccc6b2c6af1bc167ddec8050bc6b22b8c3c7c95708b17359cac7146a33d4968dd017924b7d1917cc9b0107dfe3af2c020ee71a59cf585993d4a54183df7f121287957ca9616e2a39df4d87af809b16085f4845fdc94655135c4caf5809f2ad3a0386271f97a6f2d200000000000000000

def t65 : SignTable 65 := fromBits 65 bits65

theorem step65_1 : Triple t65 1 :=
  Packed.checked (x:=bits65) (by decide) (by decide +kernel)
theorem step65_2 : Triple t65 2 :=
  Packed.checked (x:=bits65) (by decide) (by decide +kernel)
theorem step65_4 : Triple t65 4 :=
  Packed.checked (x:=bits65) (by decide) (by decide +kernel)
theorem step65_5 : Triple t65 5 :=
  Packed.checked (x:=bits65) (by decide) (by decide +kernel)
theorem step65_10 : Triple t65 10 :=
  Packed.checked (x:=bits65) (by decide) (by decide +kernel)
theorem step65_13 : Triple t65 13 :=
  Packed.checked (x:=bits65) (by decide) (by decide +kernel)
theorem step65_20 : Triple t65 20 :=
  Packed.checked (x:=bits65) (by decide) (by decide +kernel)

theorem balanced65 : Balanced t65 := by
  let reps : List (Z 65) := [1, 2, 4, 5, 10, 13, 20]
  have hr : ∀ x ∈ reps, Triple t65 x := by
    intro x hx
    simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step65_1
    · exact step65_2
    · exact step65_4
    · exact step65_5
    · exact step65_10
    · exact step65_13
    · exact step65_20
  have hc : ∀ h : Z 65, h ≠ 0 → coveredTwice 8 27 reps 4 4 h = true := by
    unfold reps; decide +kernel
  have ha : IsUnit (8 : Z 65) := ⟨⟨8, 57, by decide, by decide⟩, rfl⟩
  have hb : IsUnit (27 : Z 65) := ⟨⟨27, 53, by decide, by decide⟩, rfl⟩
  have h₁ : ∀ x y, t65 (8*x) (8*y) = t65 x y :=
    Packed.scale (by decide +kernel)
  have h₂ : ∀ x y, t65 (27*x) (27*y) = t65 x y :=
    Packed.scale (by decide +kernel)
  have H (h : Z 65) (hh : h ≠ 0) : Triple t65 h :=
    triple_of_coverTwice ha hb h₁ h₂ hr (hc h hh)
  unfold t65
  refine of_bits ?_ ?_ (fun h hh => (H h hh).1) (fun h hh => (H h hh).2.1)
    (fun h hh => (H h hh).2.2)
  · decide +kernel
  · simp only [Packed.sum_row _ (by decide : 65 ≤ 512) (by decide : Packed.row bits65 (0:Z 65) = 0)]
    decide +kernel

end CyclicCube
