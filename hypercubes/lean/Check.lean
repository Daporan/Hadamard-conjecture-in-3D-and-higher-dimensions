module

public import Hyperplanes

@[expose] public section

/- This file spells out the desired property independently of the bundled predicate. -/

theorem all_orders_and_dimensions {v d : ℕ} (hv : 1 < v) (hd : 3 ≤ d) :
    (∃ h : (Fin (d + 1) → Fin v) → ℤ,
       (∀ x, h x = 1 ∨ h x = -1) ∧
       ∀ (i : Fin (d + 1)) (a b : Fin v), a ≠ b →
        (∑ x : Fin d → Fin v, h (i.insertNth a x) * h (i.insertNth b x)) = 0)
     ↔ Even v :=
  FourSpace.classification (d := d + 1) hv (by omega)

theorem at_four {v : ℕ} (hv : 0 < v) (he : Even v) :
    ∃ h : Fin v → Fin v → Fin v → Fin v → ℤ,
      (∀ a b c e, h a b c e = 1 ∨ h a b c e = -1) ∧
      ∀ a b, a ≠ b →
       (∑ x, ∑ y, ∑ z, h a x y z * h b x y z) = 0 ∧
       (∑ x, ∑ y, ∑ z, h x a y z * h x b y z) = 0 ∧
       (∑ x, ∑ y, ∑ z, h x y a z * h x y b z) = 0 ∧
       (∑ x, ∑ y, ∑ z, h x y z a * h x y z b) = 0 := by
  obtain ⟨H,hs,hh⟩ := FourSpace.explicit_sections (d := 3) hv he (by decide)
  let f (a b c d : Fin v) := H (Fin.cons a (Fin.cons b (Fin.cons c
    (Fin.cons d (fun i : Fin 0 => i.elim0)))))
  refine ⟨f, fun _ _ _ _ => hs _, fun a b hab => ?_⟩
  have ht (i : Fin 4) := hh i a b hab
  simp only [FourSpace.grid_three] at ht
  simpa only [f,Fin.insertNth_zero',Fin.insertNth_succ_cons] using
    And.intro (ht 0) (And.intro (ht (Fin.succ 0))
      (And.intro (ht (Fin.succ (Fin.succ 0))) (ht (Fin.succ (Fin.succ (Fin.succ 0))))))

#print axioms all_orders_and_dimensions
#print axioms at_four

/- An inner product of sign arrays is the number of agreements minus the
number of disagreements. We use 2 * agreements = total so there is no
rounding in the statement, even for an odd side length. -/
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

open Finset in
/-- There is a sign array with exactly half of each pair of parallel
hyperplanes agreeing entry by entry if and only if the side is even. -/
theorem half_agreements {v d : ℕ} (hv : 1 < v) (hd : 3 ≤ d) :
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
