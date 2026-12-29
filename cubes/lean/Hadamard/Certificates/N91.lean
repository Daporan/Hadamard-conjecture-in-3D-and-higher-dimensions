module

public import Hadamard.Cyclic

@[expose] public section

/-!
# A balanced cyclic table of side 91
-/

/-! A cyclic certificate. Bit 91x+y is one for a negative entry. -/
namespace CyclicCube
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def bits91 : ℕ :=
  0xcdaab0af7425e885795526878ca552cfa2ba0cb55ace34a687bae75827ca31443d3c8b55d3a7d769a45068d156863fdaec67ec1e40ce4520992473afa195dc4567a0a33d70d38b544ce23719baa5ce8e06132c27ff07c006f2cfe52c15b2664c807f66ccd9aba1ca7e78871233b71ee1a1a0ae7a3e81b96632c4fd0f4283ce25a5c696565a716b6e1c7021cbd1635c29cba1e3d913acf9e6672751b199a60c455c100376866333d22ffee0a5ecdb502ef99822ff493051d65297da6a8754d28b5a8748eb0617b64d4d92379f200afe4379ba598ccb4cc27a7d88209e519261e6dbd61bd6f424c3af0df94b02f851e1ae452b569f60659fb06952762b90ca781b8237ccfc3580463bebfd7a5f8b8368500841e1f65fdcf4de42e862028dac526c422166ccb97bbdc484cdec068226b4ad377d3e5e2370aea9bd65ab6509aa0a50bd6a284e5629dcac6f596e52c4a047cab1e72ac1df307f01f256f0696b2d3e12a8ec4b91c4286d7f50527af46022efe6b47e1e87c3c0e91fc2c5e0200c1b333727cff758fa0e502489fcc9a0ddb614c6939ae0af2a8e3bac2bc607b487e693f6c295ec81b1ef3b1184263c30dc4f7c3931274d1b72ad9d652b2ac9409da0f48defba8719c7b881e4f9e18360ebfe993340942f22391dd84fa6f096f09e00b8343d3e2e1c05ea50bfae85d0a95e8bce4193a8d9f70aa3f15c0eaaa63389719cda07f287580fe506f6c909f5754830f3ed588518d29cebc3fff54aa00261d218b9ed1de52cae2b2de01fc564ae039b7528975aa92431555573d3e181fc07ef823f2ea516068b6abc385725cf9b9658981945f3cb0c97585df2c5822a89330b17b9b74eb4ec8d284c5590ccfe55ccdb643b248d643788de27b28eda2ae9209b53ff6480d49a35125ba9a9d953b4b1ab234b21e87b24671639ae39719cd894adc85d3b806b3fc468ad9cab191853b629dae48d78b0193f929c88ada72577634660cf994cd2a6df149ab4cca0a95f4b47358a4bdca63a41ed521c552ef2e2e6c22d56ed64a4397857b3c1b0af0b017711777f89bd157526e0107ce182c5699676323acd2b83f2c0c9066b8dc713ca67da6a1d4af481ac1c63e73f68484cde0dae9c0dcc4fd68a4efb840ddec66b38c653b90882556d26c5a61c2f1e6d726cbc6130d6af7e2c5c0874a787cc177bcf40485edfd1c210926cf18b3b94c99ac46dce04ab4910f9f56e6254187dda9c33d83137e6874c09bbf200cf193f354cff00cd531366f80366e904428d7bbed1b264b5ad9c18bcaaab0b9f1d28b11f6e778aabc155708c682aa3cbe02329ea86b3bf83c20e6f862eb3518ea65173c92d07a2da8a83cb0faba92ec6c221eb0ab2a13d5957943fc54d02c3e6e74d18983cbf5c27844f617760f222f21bbca8b860b0f334574cc3cbe78e39ed051090694fb7bafa43200000000000000000000000

def t91 : SignTable 91 := fromBits 91 bits91

theorem step91_1 : Triple t91 1 :=
  Packed.checked (x:=bits91) (by decide) (by decide +kernel)
theorem step91_2 : Triple t91 2 :=
  Packed.checked (x:=bits91) (by decide) (by decide +kernel)
theorem step91_3 : Triple t91 3 :=
  Packed.checked (x:=bits91) (by decide) (by decide +kernel)
theorem step91_5 : Triple t91 5 :=
  Packed.checked (x:=bits91) (by decide) (by decide +kernel)
theorem step91_7 : Triple t91 7 :=
  Packed.checked (x:=bits91) (by decide) (by decide +kernel)
theorem step91_13 : Triple t91 13 :=
  Packed.checked (x:=bits91) (by decide) (by decide +kernel)
theorem step91_14 : Triple t91 14 :=
  Packed.checked (x:=bits91) (by decide) (by decide +kernel)

theorem balanced91 : Balanced t91 := by
  let reps : List (Z 91) := [1, 2, 3, 5, 7, 13, 14]
  have hr : ∀ x ∈ reps, Triple t91 x := by
    intro x hx
    simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step91_1
    · exact step91_2
    · exact step91_3
    · exact step91_5
    · exact step91_7
    · exact step91_13
    · exact step91_14
  have hc : ∀ h : Z 91, h ≠ 0 → coveredTwice 9 16 reps 3 3 h = true := by
    unfold reps; decide +kernel
  have ha : IsUnit (9 : Z 91) := ⟨⟨9, 81, by decide, by decide⟩, rfl⟩
  have hb : IsUnit (16 : Z 91) := ⟨⟨16, 74, by decide, by decide⟩, rfl⟩
  have h₁ : ∀ x y, t91 (9*x) (9*y) = t91 x y :=
    Packed.scale (by decide +kernel)
  have h₂ : ∀ x y, t91 (16*x) (16*y) = t91 x y :=
    Packed.scale (by decide +kernel)
  have H (h : Z 91) (hh : h ≠ 0) : Triple t91 h :=
    triple_of_coverTwice ha hb h₁ h₂ hr (hc h hh)
  unfold t91
  refine of_bits ?_ ?_ (fun h hh => (H h hh).1) (fun h hh => (H h hh).2.1)
    (fun h hh => (H h hh).2.2)
  · decide +kernel
  · simp only [Packed.sum_row _ (by decide : 91 ≤ 512) (by decide : Packed.row bits91 (0:Z 91) = 0)]
    decide +kernel

end CyclicCube
