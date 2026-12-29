module

public import Hadamard.Theorem

@[expose] public section

/-!
# Classification in all dimensions at least three
-/

/-! A direct corollary for every dimension at least three. -/

namespace ProjectiveCube

open Finset in
theorem sign_dot_agreements {α : Type} [Fintype α] (f g : α → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hg : ∀ i, g i = 1 ∨ g i = -1) :
    (∑ i, f i * g i) = 0 ↔
    2 * #{i : α | f i = g i} = Fintype.card α := by
  have he : (∑ i, f i * g i) =
      2 * (#{i : α | f i = g i} : ℤ) - Fintype.card α := by
    calc
      _ = ∑ i, ((if f i = g i then (2 : ℤ) else 0) - 1) := by
        apply sum_congr rfl
        intro i _
        rcases hf i with h|h <;> rcases hg i with h'|h' <;> rw [h,h'] <;> decide
      _ = _ := by
        rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,card_univ]
        simp [mul_comm]
  rw [he,sub_eq_zero]
  exact_mod_cast Iff.rfl

theorem all_orders_and_dimensions {v d : ℕ} (hv : 1 < v) (hd : 2 ≤ d) :
    (∃ h : (Fin (d + 1) → Fin v) → ℤ,
       (∀ x, h x = 1 ∨ h x = -1) ∧
       ∀ (i : Fin (d + 1)) (a b : Fin v), a ≠ b →
        (∑ x : Fin d → Fin v, h (i.insertNth a x) * h (i.insertNth b x)) = 0)
     ↔ Even v := by
   let : NeZero v := ⟨by omega⟩
   refine ⟨?_,fun he => (all_even v (by omega) he).higher (d:=d+1) (by omega)⟩
   rintro ⟨h,hs,hh⟩
   let a : Fin v := ⟨0,by omega⟩
   let b : Fin v := ⟨1,hv⟩
   let i : Fin (d+1) := 0
   have ht := (sign_dot_agreements (fun x : Fin d → Fin v => h (i.insertNth a x))
      (fun x => h (i.insertNth b x)) (fun _ => hs _) (fun _ => hs _)).mp
      (hh i a b (by simp [a,b]))
   rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at ht
   exact (Nat.even_pow.mp (even_iff_two_dvd.mpr ⟨_,ht.symm⟩)).1

#print axioms all_orders_and_dimensions

open Finset in
/-- There is a sign array with exactly half of each pair of parallel
hyperplanes agreeing entry by entry if and only if the side is even. -/
theorem half_agreements {v d : ℕ} (hv : 1 < v) (hd : 2 ≤ d) :
    (∃ h : (Fin (d + 1) → Fin v) → ℤ,
       (∀ x, h x = 1 ∨ h x = -1) ∧
       ∀ (i : Fin (d + 1)) (a b : Fin v), a ≠ b →
        2 * #{x : Fin d → Fin v | h (i.insertNth a x) = h (i.insertNth b x)} = v ^ d)
        ↔ Even v := by
  rw [← all_orders_and_dimensions hv hd]
  refine exists_congr fun h => ?_
  refine and_congr_right fun hs => ?_
  refine forall_congr' fun i => forall_congr' fun a => forall_congr' fun b => ?_
  refine imp_congr_right fun _ => ?_
  simpa only [Fintype.card_fun,Fintype.card_fin] using
    (sign_dot_agreements (fun x : Fin d → Fin v => h (i.insertNth a x))
      (fun x => h (i.insertNth b x)) (fun _ => hs _) (fun _ => hs _)).symm

#print axioms half_agreements

end ProjectiveCube
