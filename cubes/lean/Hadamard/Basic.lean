module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sign cubes, tensor products and parity
-/

section

/-! ## Coordinate planes and the first sign block -/

set_option maxHeartbeats 1000000

namespace ProjectiveCube

abbrev Cube (X : Type) := X → X → X → ℤ
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The mask encodes the negative entries. A bit triple (a,b,c)
selects position a + 2b + 4c. -/
def entry (m : ℕ) (a b c : Bool) : ℤ :=
  if Nat.testBit m (a.toNat + 2 * b.toNat + 4 * c.toNat) then -1 else 1

def V : Cube Bool := entry 96

/-- A numbering of the affine slopes that fixes the first two points. -/
structure Numbering (F : Type) [Field F] [Fintype F] where
  e : F ≃ Fin (Fintype.card F)
  zero : (e 0).val = 0
  one : (e 1).val = 1

omit [DecidableEq F] in
theorem numbering (hc : 5 ≤ Fintype.card F) : Nonempty (Numbering F) := by
  let e := Fintype.equivFin F
  let i : Fin (Fintype.card F) := ⟨0, by omega⟩
  let j : Fin (Fintype.card F) := ⟨1, by omega⟩
  let f := e.trans (Equiv.swap (e 0) i)
  have hf : f 0 = i := Equiv.swap_apply_left _ _
  let g := f.trans (Equiv.swap (f 1) j)
  have hg : g 0 = i := by
    exact (Equiv.swap_apply_of_ne_of_ne (f.injective.ne zero_ne_one)
      (by rw [hf]; exact fun h => absurd (congrArg Fin.val h) (by decide : (0 : ℕ) ≠ 1))).trans hf
  have hj : g 1 = j := Equiv.swap_apply_left _ _
  exact ⟨g, congrArg Fin.val hg, congrArg Fin.val hj⟩

variable {X : Type}
def second (g : Cube X) : Cube X := fun x y z => g y x z
def third (g : Cube X) : Cube X := fun x y z => g y z x

/-- Distinct first-coordinate planes have zero scalar product. -/
def Off [Fintype X] (g : Cube X) : Prop :=
  ∀ r s, r ≠ s → ∑ y, ∑ z, g r y z * g s y z = 0

/-- The (v,3,2) condition, where v is the number of elements of X. -/
def HadamardCube [Fintype X] (g : Cube X) : Prop :=
  (∀ x y z, g x y z = 1 ∨ g x y z = -1) ∧ Off g ∧ Off (second g) ∧ Off (third g)

def pull {Y : Type} (e : Y ≃ X) (g : Cube X) : Cube Y :=
  fun x y z => g (e x) (e y) (e z)

theorem Off.pullback [Fintype X] {Y : Type} [Fintype Y] (e : Y ≃ X) {g : Cube X}
    (h : Off g) : Off (pull e g) := by
  intro r s hrs
  refine Eq.trans ?_ (h (e r) (e s) (e.injective.ne hrs))
  apply Fintype.sum_equiv e
  intro y
  apply Fintype.sum_equiv e
  intro z
  rfl

theorem exchange {X Y : Type} [Fintype X] [Fintype Y] (f : X → X → Y → Y → ℤ) :
    (∑ r, ∑ s, ∑ y, ∑ z, f r s y z) = ∑ y, ∑ z, ∑ r, ∑ s, f r s y z := by
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun rs : X × X => fun yz : Y × Y => f rs.1 rs.2 yz.1 yz.2)
  simpa only [Fintype.sum_prod_type] using h

omit [Field F] in
theorem sum_pairs (f : F → F → ℤ) (x y : ℤ)
    (h : ∀ r s, f r s = if r = s then x else y) :
    (∑ r, ∑ s, f r s) = (Fintype.card F : ℤ) * (x + (Fintype.card F - 1 : ℤ) * y) := by
  have hh (r s : F) : f r s = (if r = s then x - y else 0) + y := by
    rw [h]
    split <;> ring
  simp only [hh, Finset.sum_add_distrib, Fintype.sum_ite_eq, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

end ProjectiveCube

end

section

/-!
# Multiplication of Hadamard cube orders

For each axis the inner products of parallel planes factor under tensor
product. In particular doubling reduces the all-even existence question
to orders twice an odd integer.
-/

namespace ProjectiveCube

variable {X Y : Type}

/-- The tensor product, with like coordinates paired. -/
def tensor (g : Cube X) (h : Cube Y) : Cube (X × Y) :=
  fun x y z => g x.1 y.1 z.1 * h x.2 y.2 z.2

variable [Fintype X] [Fintype Y]

theorem tensor_inner (g : Cube X) (h : Cube Y) (r s : X × Y) :
    (∑ y, ∑ z, tensor g h r y z * tensor g h s y z) =
    (∑ y, ∑ z, g r.1 y z * g s.1 y z) * (∑ y, ∑ z, h r.2 y z * h s.2 y z) := by
  simp only [Fintype.sum_prod_type, tensor, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem Off.tensor {g : Cube X} {h : Cube Y} (hg : Off g) (hh : Off h) :
    Off (tensor g h) := by
  intro r s hrs
  rw [tensor_inner]
  by_cases hx : r.1 = s.1
  · have hy : r.2 ≠ s.2 := fun hy => hrs (Prod.ext hx hy)
    rw [hh _ _ hy, mul_zero]
  · rw [hg _ _ hx, zero_mul]

theorem HadamardCube.tensor {g : Cube X} {h : Cube Y}
    (hg : HadamardCube g) (hh : HadamardCube h) : HadamardCube (tensor g h) := by
  obtain ⟨sg,g₁,g₂,g₃⟩ := hg
  obtain ⟨sh,h₁,h₂,h₃⟩ := hh
  refine ⟨?_, g₁.tensor h₁, g₂.tensor h₂, g₃.tensor h₃⟩
  intro x y z
  unfold ProjectiveCube.tensor
  rcases sg x.1 y.1 z.1 with hx|hx <;>
    rcases sh x.2 y.2 z.2 with hy|hy <;> rw [hx,hy] <;> decide

theorem HadamardCube.pullback (e : Y ≃ X) {g : Cube X} (hg : HadamardCube g) :
    HadamardCube (pull e g) := by
  obtain ⟨sg,g₁,g₂,g₃⟩ := hg
  exact ⟨fun x y z => sg (e x) (e y) (e z), g₁.pullback e, g₂.pullback e, g₃.pullback e⟩

/-- Existence of a sign cube of order n having pairwise orthogonal
parallel planes in all three directions. -/
abbrev HasCube (n : ℕ) : Prop := ∃ g : Cube (Fin n), HadamardCube g

theorem HasCube.mul {m n : ℕ} (hm : HasCube m) (hn : HasCube n) : HasCube (m*n) := by
  obtain ⟨g,hg⟩ := hm
  obtain ⟨h,hh⟩ := hn
  exact ⟨_, (hg.tensor hh).pullback finProdFinEquiv.symm⟩

theorem cube2 : HasCube 2 := by
  have h : HadamardCube V := by
    unfold HadamardCube Off
    decide +kernel
  exact ⟨_, h.pullback (Fintype.equivOfCardEq (by simp))⟩

theorem HasCube.two_pow_mul {n : ℕ} (hn : HasCube n) (a : ℕ) : HasCube (2^a*n) := by
  induction a with
  | zero => simpa
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    exact cube2.mul ih

/-- The order-two block handles all extra factors of two. -/
theorem all_even_of_twice_odd (h : ∀ m : ℕ, Odd m → HasCube (2*m))
    {n : ℕ} (hn : 0 < n) (he : Even n) : HasCube n := by
  obtain ⟨u,hu⟩ := (even_iff_two_dvd.mp he)
  have hu' : u ≠ 0 := by omega
  obtain ⟨a,m,hm,hu''⟩ := Nat.exists_eq_two_pow_mul_odd hu'
  rw [hu, hu'', mul_left_comm]
  exact (h m hm).two_pow_mul a

theorem all_even_iff_twice_odd :
    (∀ n : ℕ, 0 < n → Even n → HasCube n) ↔ (∀ m : ℕ, Odd m → HasCube (2*m)) := by
  refine ⟨fun h m hm => h _ ?_ (even_two_mul _), fun h _ => all_even_of_twice_odd h⟩
  rw [Nat.odd_iff] at hm
  omega

end ProjectiveCube

end

section

/-! ## Necessity of an even side -/

namespace ProjectiveCube

/-- Two distinct parallel planes have an even number of entries. -/
theorem even_of_cube {v : ℕ} (h : HasCube v) (hv : 1 < v) : Even v := by
   obtain ⟨H,hs,h₁,_⟩ := h
   let f := Int.castRingHom (ZMod 2)
   have bit (x y z : Fin v) : f (H x y z) = 1 := by
     rcases hs x y z with h|h
     · rw [h,map_one]
     rw [h,map_neg,map_one]
     decide
   have h := congrArg f (h₁ ⟨0,by omega⟩ ⟨1,hv⟩ (by simp))
   simp only [map_sum,map_mul,map_zero,bit,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one] at h
   exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff v 2).mp (mul_self_eq_zero.mp h))

end ProjectiveCube

end

section

/-!
# Raising the dimension of a Hadamard cube

This formalizes Theorem 1.2 in Krčadinac, Pavčević and Tabak (2023).
The axis of length n that is split into two axes uses addition modulo n.
-/

namespace ProjectiveCube

abbrev Grid (n d : ℕ) := Fin d → Fin n

/-- A sign array in dimension d+1 whose parallel d-dimensional sections
are mutually orthogonal, in each of the d+1 coordinate directions. -/
def Sections {n d : ℕ} (H : Grid n (d+1) → ℤ) : Prop :=
  (∀ x, H x = 1 ∨ H x = -1) ∧
  ∀ (i : Fin (d+1)) (a b : Fin n), a ≠ b →
    ∑ x : Grid n d, H (i.insertNth a x) * H (i.insertNth b x) = 0

def HasHypercube (n : ℕ) : ℕ → Prop
  | 0 => False
  | d+1 => ∃ H : Grid n (d+1) → ℤ, Sections H

variable {n d : ℕ}

private theorem split_grid (f : Grid n (d+1) → ℤ) :
    (∑ x, f x) = ∑ a, ∑ x : Grid n d, f (Fin.cons a x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Fin n)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem grid_two (f : Grid n 2 → ℤ) :
    (∑ x, f x) = ∑ a, ∑ b, f (Fin.cons a (Fin.cons b (fun i : Fin 0 => i.elim0))) := by
  simp only [split_grid]
  simp
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 3

theorem HasCube.three (h : HasCube n) : HasHypercube n 3 := by
  obtain ⟨g,sg,g₁,g₂,g₃⟩ := h
  let f (x : Grid n 3) := g (x 0) (x (Fin.succ 0)) (x (Fin.succ (Fin.succ 0)))
  refine ⟨f, fun x => sg _ _ _, ?_⟩
  intro i a b hab
  rw [grid_two]
  cases i using Fin.cases with
  | zero =>
    simpa only [f,Fin.insertNth_zero',Fin.cons_zero,Fin.cons_succ] using g₁ a b hab
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      simpa only [f,Fin.insertNth_succ_cons,Fin.insertNth_zero',Fin.cons_zero,Fin.cons_succ,
        second] using g₂ a b hab
    | succ i =>
      have h0 : i = 0 := Subsingleton.elim _ _
      subst i
      simpa only [f,Fin.insertNth_succ_cons,Fin.insertNth_zero',Fin.cons_zero,Fin.cons_succ,
        third] using g₃ a b hab

variable [NeZero n]

def grow (H : Grid n (d+1) → ℤ) (x : Grid n (d+2)) : ℤ :=
  H (Fin.cons (x 0 + x (Fin.succ 0)) (Fin.tail (Fin.tail x)))

omit [NeZero n] in
private theorem grow_cons (H : Grid n (d+1) → ℤ) (a b : Fin n) (x : Grid n d) :
    grow H (Fin.cons a (Fin.cons b x)) = H (Fin.cons (a+b) x) := by
  simp [grow]

theorem Sections.grow_one {H : Grid n (d+1) → ℤ} (h : Sections H) :
    Sections (grow H) := by
  refine ⟨fun _ => h.1 _, ?_⟩
  intro i a b hab
  rw [split_grid]
  cases i using Fin.cases with
  | zero =>
    apply Finset.sum_eq_zero
    intro c _
    simpa only [Fin.insertNth_zero',grow_cons] using
      h.2 0 (a+c) (b+c) (by exact fun e => hab (add_right_cancel e))
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      apply Finset.sum_eq_zero
      intro c _
      simpa only [Fin.insertNth_succ_cons,Fin.insertNth_zero',grow_cons] using
        h.2 0 (c+a) (c+b) (by exact fun e => hab (add_left_cancel e))
    | succ i =>
      cases d with
      | zero => exact Fin.elim0 i
      | succ d =>
        apply Finset.sum_eq_zero
        intro c _
        have hp := h.2 i.succ a b hab
        rw [split_grid] at hp
        rw [split_grid]
        refine Eq.trans ?_ hp
        apply Fintype.sum_equiv (Equiv.addLeft c)
        intro w
        apply Finset.sum_congr rfl
        intro z _
        simp only [Fin.insertNth_succ_cons,grow_cons]
        rfl

/-- Every Hadamard cube gives all higher dimensions of the same order. -/
theorem HasCube.higher (h : HasCube n) (hd : 3 ≤ d) : HasHypercube n d := by
  induction d, hd using Nat.le_induction with
  | base => exact h.three
  | succ d hd ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨H,hH⟩ := ih
      exact ⟨grow H,hH.grow_one⟩

end ProjectiveCube

end
