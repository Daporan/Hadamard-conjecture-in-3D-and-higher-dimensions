module

public import Hadamard.Cyclic

@[expose] public section

/-!
# A balanced cyclic table of side 77
-/

/-! A cyclic certificate. Bit 77x+y is one for a negative entry. -/
namespace CyclicCube
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024

def bits77 : ℕ :=
  0xbba8aa9d8d5c26f94a1ad9d54a5fe716424d1410623fabf68ce30aae82293a7a7c5b56c8e1e8e47b5a0d3255923f1f0c17318a67b35bd1d6144aeb5923a554ae14d2bb9195e0d35c2e5295ce9f61075249ea98e09facb38916cabafc793891153c5a50d9f5e2173a12b61989aca9382d7ba8e9edc621da22ea1015ff81c63c4798f31663ec39064e8625fb709cf3e2c03811ebb85852bfa9f44ab065d1fc8319bc847e7d0d01dfd53b121e34346dbe7ccae135d0209b01ee7a36101fe6f24d85d232c758ab9c63a875853a13abce9216edab9018cea01eb0adc79d69a9de231a1e35cd13de981e6ede0a5d0cd25311d875669e0ead42251337b13db84c0a5d965cf0f51e12d07a4749e97d26a5407d22edab4848f5bd8e8d50f7a4385d25c48f236c7788a86ed4bca721fc42070bb7c03eb4a5c45c3f666de3a2cd43189c2432793df4d7d220b46c8f91723e43c0e93f1dc5e5876a33a429338c8128f1c24ff2d6ffa80368f9c01431e9157dfc5e6c3417505ded9e5811e3fd19f44a195b0c9a1b15df17a8031c0b3f589372664de9b93624e0d6bfd58135ba78294e443694b3756c818e04f8f9908fed667fab220dc02365a30e886da6ef294b45f712ea5aa4fc305a8a65bf6828a5493e7831dc2f05f2ba17c2d81f0aa822bb4be589b909db506aefbd8840581736f70d4753cfa7ee2a36680126e4366f2e8da7007b4c6fb65cb2a635341236770d162b1acd1217e99932a774aa9c51aa754e8d4c4c347b092e85ebe67607201769ffa6986c65a63ae93152a1287377b299366a2580fdfac91933e1bc88771987a305ed12463b05f173c93cf13a6748e18d13e674cc9ba8287cda2bab071197c5d852ccad09eb798a1e1f789df8e0a3589628b14bbc0aef134d7898d622c8e1d046998abfe33c37f847f065e38cca68867a8b58692965acb59677e667754a42f0a122981667fd85ba8adc85a29d18e49311978d1ec7aa091cbad2859eeeb42b97358c6ee68645edcca00488bcc15cb45b7c7ec80000000000000000000

def t77 : SignTable 77 := fromBits 77 bits77

theorem step77_1 : Triple t77 1 :=
  Packed.checked (x:=bits77) (by decide) (by decide +kernel)
theorem step77_7 : Triple t77 7 :=
  Packed.checked (x:=bits77) (by decide) (by decide +kernel)
theorem step77_11 : Triple t77 11 :=
  Packed.checked (x:=bits77) (by decide) (by decide +kernel)

theorem balanced77 : Balanced t77 := by
  let reps : List (Z 77) := [1, 7, 11]
  have hr : ∀ x ∈ reps, Triple t77 x := by
    intro x hx
    simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact step77_1
    · exact step77_7
    · exact step77_11
  have hc : ∀ h : Z 77, h ≠ 0 → covered 3 reps 30 h = true := by
    unfold reps; decide +kernel
  have ha : IsUnit (3 : Z 77) := ⟨⟨3, 26, by decide, by decide⟩, rfl⟩
  have h₁ : ∀ x y, t77 (3*x) (3*y) = t77 x y :=
    Packed.scale (by decide +kernel)
  have H (h : Z 77) (hh : h ≠ 0) : Triple t77 h :=
    triple_of_cover ha h₁ hr (hc h hh)
  unfold t77
  refine of_bits ?_ ?_ (fun h hh => (H h hh).1) (fun h hh => (H h hh).2.1)
    (fun h hh => (H h hh).2.2)
  · decide +kernel
  · simp only [Packed.sum_row _ (by decide : 77 ≤ 512) (by decide : Packed.row bits77 (0:Z 77) = 0)]
    decide +kernel

end CyclicCube
