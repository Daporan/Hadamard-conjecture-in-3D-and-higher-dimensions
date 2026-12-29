module

public import Hadamard.Cyclic

@[expose] public section

/-!
# A balanced cyclic table of side 93
-/

/-! A cyclic certificate. Bit 93x+y is one for a negative entry. -/
namespace CyclicCube
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def bits93 : ℕ :=
  0xa729b97df0a35e082c4d63631502fd8b946758b902fd5e46c4285ec1a52d3e42f5ee6a3d0da9df78acae1046a4f614dfaef9ab58e1ca54c114284811e6a95596a5955aa61ff167749efc0054affe0436a8988d5b8363f2e8b0393e274dd0f7ed02e5658b2b17e9220e42619aa512fa82dd6a9be64cc622c58cb2c659672e7dcb4a3afda5ea33533a85a60a1d50705af616d0e92f216be2c4e3983401384778dff6f987550c6a663bd81f211ced4e152a9e5ed9f80aafe066858441f601a7b7c798c382634fed70a3d753c887a87bb2d45050af421b43eb9b13143e93dbf8c00df1c4f4fc0d0fc704dc5970309fdbe962d0680de6c94b62339977ae6286598ce7471d0a964077a1d0afecb512d296812b18492b6fe72b7c1e1e1ed44c43983ce7b9ba8c5d22e02469870d3e79a76f0a3a3ae076c90fc627b648f989e0dc9afd73575353140a42c15f2e46c9d14e3ae8d93aac6c4e5128c5fb17c8173ad6da69a48b6d369b69349a49315632ae189740eae8fd16e4e6fa82622ea50af895eb5169a4b16d30899e9e2f1a19bb0fc555c0e2b1e8652ef439596f72621295ecd25c5f4c855d1907d9d0d68e3827cf1d28324f906d9ae43ff0bc10f6234add44ad2cebeb790961463fd692d2802e1a772b11e789ccf6e24330623072363ef72a524f06dad35705dd117d540b76bc2912e6294ca566b7caf9064b3ec123fe21a7b8079d98cf433990b962bc8572ccfc21a4d3de03ff2ab8aac017366ce8c99324c783c1f0e68c79e3870c3b8cd5969654cc19a332cce9be848e3871dbc1a66ec644cf3843be5608f767c4ea5a8de18e923a51db414fc0c0f9fa1a83667a1993cc056d475277f26567a432b2031f3b491a39f8e64ea36634d9a6f550ba64c150349faba663aa69374733364c33cd9092f7faaaa042dadcf89c188939c8352bf631b3026566fc4019a37a33a67fc9cd31a631f6e04ae35bf120bcc2abcc1cdbc4917db709303fb8c406249a4d26da6d36da49a69b603ca3e36d383ac3ebb0c791086ad8f29e1c953dbbdcc421f845e73e1c617780f209f60cc2607f9320fcde62d155d2589ae9a9c6e68a6e45a13d291bd0a318cef5e84ebbba2217143070b8bd7cf5c44a635aeab48e8718f67695417e6051ec902ec55c8ff6c86cd9260e69db5e7830ac8d31b455d0274bbf56d25418b46eaa95433d17762e45c8aba19976450a5b23d0d54f43f25aebd211504bb2bf0e0564dbeaa1a791d078d6f59425397d1c1c8ef7e633c4a4d6e19ec0804b70416d28d68e94eb4d7de8970f6efffd112ee80019218aac162e327012dfc6ce3e5ec983cb1a4072a558fed3b6182f097eefbf77a110208856e529fe5201c15c8af8ff6b80aa842cb8766826fa6478b3f6e08f2ccd7ad91b250a665a7264aaa1da43fd403da47aaec1b750bc33d8e31c86785eaa0c262a055ea6aa6a157eae7e87e55d0a47ef040ed7a2ac292bbebea7371c7131a82822e3c7f3f23a4ee11b47606038800000000000000000000000

def t93 : SignTable 93 := fromBits 93 bits93

theorem step93_1 : Triple t93 1 :=
  Packed.checked (x:=bits93) (by decide) (by decide +kernel)
theorem step93_2 : Triple t93 2 :=
  Packed.checked (x:=bits93) (by decide) (by decide +kernel)
theorem step93_3 : Triple t93 3 :=
  Packed.checked (x:=bits93) (by decide) (by decide +kernel)
theorem step93_31 : Triple t93 31 :=
  Packed.checked (x:=bits93) (by decide) (by decide +kernel)

theorem balanced93 : Balanced t93 := by
  let reps : List (Z 93) := [1, 2, 3, 31]
  have hr : ∀ x ∈ reps, Triple t93 x := by
    intro x hx
    simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact step93_1
    · exact step93_2
    · exact step93_3
    · exact step93_31
  have hc : ∀ h : Z 93, h ≠ 0 → covered 7 reps 15 h = true := by
    unfold reps; decide +kernel
  have ha : IsUnit (7 : Z 93) := ⟨⟨7, 40, by decide, by decide⟩, rfl⟩
  have h₁ : ∀ x y, t93 (7*x) (7*y) = t93 x y :=
    Packed.scale (by decide +kernel)
  have H (h : Z 93) (hh : h ≠ 0) : Triple t93 h :=
    triple_of_cover ha h₁ hr (hc h hh)
  unfold t93
  refine of_bits ?_ ?_ (fun h hh => (H h hh).1) (fun h hh => (H h hh).2.1)
    (fun h hh => (H h hh).2.2)
  · decide +kernel
  · simp only [Packed.sum_row _ (by decide : 93 ≤ 512) (by decide : Packed.row bits93 (0:Z 93) = 0)]
    decide +kernel

end CyclicCube
