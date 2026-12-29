module

public import Hadamard.Basic

@[expose] public section

/-!
# A table criterion and real conference matrices
-/

section

/-! The three two-by-two-by-two blocks and their exact mixed products. -/
namespace CyclicCube
abbrev Cube (X : Type) := X → X → X → ℤ
abbrev BitCube := Cube Bool

/-- Bits set in the mask mark negative entries at positions a + 2b + 4c. -/
def entry (m : ℕ) (a b c : Bool) : ℤ :=
  if Nat.testBit m (a.toNat + 2 * b.toNat + 4 * c.toNat) then -1 else 1

def V : BitCube := entry 96
def A : BitCube := entry 40
def B : BitCube := entry 72

variable {X : Type}
def second (g : Cube X) : Cube X := fun x y z => g y x z
def third (g : Cube X) : Cube X := fun x y z => g y z x

def Off [Fintype X] (g : Cube X) : Prop :=
  ∀ r s, r ≠ s → ∑ y, ∑ z, g r y z * g s y z = 0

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

def d (a b : Bool) : ℤ := if a = b then 4 else 0
def dot (v t : BitCube) (a b : Bool) : ℤ :=
  ∑ i : Bool, ∑ j : Bool, v a i j * t b i j

def Good (v : BitCube) : Prop := ∀ a b, dot v v a b = d a b
def Compatible (v t : BitCube) : Prop :=
  ∀ a b, dot v t a b + dot t v a b = d a b

def scale (r : ℤ) (a : BitCube) : BitCube := fun x y z => r * a x y z

theorem scale_left (r : ℤ) (u v : BitCube) (a b : Bool) :
    dot (scale r u) v a b = r * dot u v a b := by
  simp only [scale, dot, mul_assoc, Finset.mul_sum]

theorem scale_right (r : ℤ) (u v : BitCube) (a b : Bool) :
    dot u (scale r v) a b = r * dot u v a b := by
  simp only [scale, dot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem blocks_first : Good V ∧ Good A ∧ Good B ∧ Compatible V A := by
  simp only [Good, Compatible, dot, Fintype.sum_bool]
  decide +kernel

theorem blocks_second : Good (second V) ∧ Good (second A) ∧ Good (second B) ∧
    Compatible (second V) (second B) := by
  simp only [Good, Compatible, dot, Fintype.sum_bool]
  decide +kernel

theorem blocks_third : Good (third V) ∧ Good (third A) ∧ Good (third B) ∧
    Compatible (third V) (third A) := by
  simp only [Good, Compatible, dot, Fintype.sum_bool]
  decide +kernel

end CyclicCube

end

section

/-! ## Translation-invariant sign tables -/

namespace AbelianTable
open CyclicCube

set_option maxHeartbeats 1500000
abbrev Table (G : Type) := G → G → ℤ
abbrev Labels (G : Type) := G × Bool
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Periodic scalar autocorrelation. -/
def ac (t : Table G) (h k : G) : ℤ :=
  ∑ u, ∑ w, t u w * t (u+h) (w+k)

/-- The entries are signs, with the three distinguished lines positive.
The noncentral rows have sum one. All nontrivial autocorrelations along
the three distinguished directions are one. -/
structure Balanced (t : Table G) : Prop where
  sign : ∀ u w, t u w = 1 ∨ t u w = -1
  axes : ∀ u, t 0 u = 1 ∧ t u 0 = 1 ∧ t u u = 1
  row : ∀ u, u ≠ 0 → ∑ w, t u w = 1
  along : ∀ h, h ≠ 0 → ac t h 0 = 1
  across : ∀ h, h ≠ 0 → ac t 0 h = 1
  diag : ∀ h, h ≠ 0 → ac t h h = 1

def plane (g : Cube (Labels G)) (r s : G) (a b : Bool) : ℤ :=
  ∑ y, ∑ z, g (r,a) y z * g (s,b) y z

omit [AddCommGroup G] [DecidableEq G] in
/-- Convert a plane product to a sum indexed by residue differences
and bits. -/
theorem reindex (g : Cube (Labels G)) (r s : G) (a b : Bool)
    (e : G × G ≃ G × G) (f : G → G → ℤ)
    (hf : ∀ y z : G,
      (∑ i : Bool, ∑ j : Bool, g (r,a) (y,i) (z,j) * g (s,b) (y,i) (z,j)) =
      f (e (y,z)).1 (e (y,z)).2) :
    plane g r s a b = ∑ u, ∑ w, f u w := by
  have hh := Fintype.sum_equiv e
    (fun yz => ∑ i : Bool, ∑ j : Bool,
      g (r,a) (yz.1,i) (yz.2,j) * g (s,b) (yz.1,i) (yz.2,j))
    (fun uw => f uw.1 uw.2) (fun yz => hf yz.1 yz.2)
  simp only [Fintype.sum_prod_type] at hh
  refine Eq.trans ?_ hh
  simp only [plane, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]

end AbelianTable

end

section

/-! ## A table in three variables -/

namespace Cone
open Finset CyclicCube
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {X : Type} [Fintype X] [DecidableEq X] {i j k l r s : X} {a b : Bool}

def gram (S : Cube X) (i j : X) := ∑ k, ∑ l, S i k l*S j k l

def swap (S : Cube X) : Cube X := fun k i j => S i k j
def front (S : Cube X) : Cube X := fun j i k => S i k j

def pieces (S : Cube X) (v u w : BitCube) (i k j : X) :=
  if i=k then (if j=k then v else w) else scale (S i k j) u

structure Outer (S : Cube X) : Prop where
  diag : ∀ i j, S i i j=1
  edge : ∀ i k, S i k k=1
  row : ∀ i k, i≠k → ∑ j, S i k j=1
  off : ∀ i j, i≠j → gram S i j=1

structure Table (S : Cube X) : Prop where
  sign : ∀ i k j, S i k j=1 ∨ S i k j= -1
  fst : Outer S
  snd : Outer (swap S)
  off : ∀ i j, i≠j → gram (front S) i j=1

variable {S : Cube X} {v u w : BitCube}

def lines (S : Cube X) (v u w : BitCube) (i j : X) (a b : Bool) :=
  ∑ k, ∑ l, dot (pieces S v u w i k l) (pieces S v u w j k l) a b

def columns (S : Cube X) (v u w : BitCube) (i j : X) (a b : Bool) :=
  ∑ k, ∑ l, dot (pieces S v u w k l i) (pieces S v u w k l j) a b

omit [Fintype X] in
theorem diagonal (hv : Good v) (hu : Good u) (hw : Good w) (hab : a≠b)
    (S : Cube X) (i k j : X) : dot (pieces S v u w i k j) (pieces S v u w i k j) a b=0 := by
  unfold pieces
  split_ifs <;> simp [hv a b,hu a b,hw a b,scale_left,scale_right,d,hab]

omit [DecidableEq X] in
theorem outer_same (hs : Outer S) (h : i ≠ j) :
    ∑ l, S i i l*S j i l=1 := by
  simp only [hs.diag,one_mul]
  exact hs.row _ _ h.symm

theorem single_row (hs : Outer S) (h : i ≠ j) (v u w : BitCube) (a b : Bool) :
    ∑ l, dot (pieces S v u w i i l) (pieces S v u w j i l) a b = dot v u a b := by
  have hh (l : X) : dot (pieces S v u w i i l) (pieces S v u w j i l) a b=
      S j i l*dot w u a b + (if l=i then dot v u a b-dot w u a b else 0) := by
    by_cases he : l=i
    · simp [pieces,h.symm,he,hs.edge,scale_right]
    simp [pieces,h.symm,he,scale_right]
  simp only [hh,sum_add_distrib,←sum_mul,hs.row _ _ h.symm,sum_ite_eq',
    mem_univ,ite_true,one_mul]
  ring

theorem single_col (hs : Outer S) (h : i ≠ j) (v u w : BitCube) (a b : Bool) :
    ∑ l, dot (pieces S v u w i j l) (pieces S v u w j j l) a b = dot u v a b := by
  have ht (x y : BitCube) : dot x y a b=dot y x b a := by simp only [dot,mul_comm]
  simp only [ht]
  exact single_row hs h.symm v u w b a

end
end Cone

end

section

/-! ## Plane products along the two outside indices -/

namespace Cone
open Finset CyclicCube
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {X : Type} [Fintype X] [DecidableEq X] {i j k l r s : X} {a b : Bool}

variable {S : Cube X} {v u w : BitCube}

theorem line (hs : Outer S) (hu : Good u) (i j : X) (h : i ≠ j) (v w : BitCube)
    (a b : Bool) (k : X) :
    ∑ l, dot (pieces S v u w i k l) (pieces S v u w j k l) a b =
      (∑ l, S i k l * S j k l)*d a b +
        (if k=i then dot v u a b-d a b else 0) +
        (if k=j then dot u v a b-d a b else 0) := by
  by_cases h₁ : k=i
  · subst k
    rw [single_row hs h,outer_same hs h,ite_eq_left rfl,ite_eq_right h]
    ring
  by_cases h₂ : k=j
  · subst k
    have hh : ∑ l, S i j l*S j j l=1 := by
      simp only [hs.diag,mul_one];exact hs.row i j h
    rw [single_col hs h,hh,ite_eq_right h₁,ite_eq_left rfl]
    ring
  simp only [pieces,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right (Ne.symm h₁),
    ite_eq_right (Ne.symm h₂),scale_left,scale_right,hu a b,add_zero,sum_mul,mul_assoc,mul_left_comm]

theorem outside (hs : Outer S) (hv : Good v) (hu : Good u) (hw : Good w) (hc : Compatible v u)
    (h : (i,a) ≠ (j,b)) : lines S v u w i j a b=0 := by
  by_cases h₁ : i=j
  · subst j
    have hab : a≠b := fun e => h (by rw [e])
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => diagonal hv hu hw hab _ _ _ _
  have hx := hs.off i j h₁
  unfold gram at hx
  simp only [lines,line hs hu i j h₁,sum_add_distrib,←sum_mul,hx,sum_ite_eq',
    mem_univ,ite_true,one_mul]
  rw [←hc a b];ring

theorem inside (hs : Table S) (hv : Good v) (hu : Good u) (hw : Good w) (hc : Compatible v w)
    (h : (i,a) ≠ (j,b)) : columns S v u w i j a b=0 := by
  by_cases h₁ : i=j
  · subst j
    have hab : a≠b := fun e => h (by rw [e])
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => diagonal hv hu hw hab _ _ _ _
  have hh (k l : X) : dot (pieces S v u w k l i) (pieces S v u w k l j) a b =
      S k l i * S k l j * d a b +
        (if l=k then ((if k=i then dot v w a b-d a b else 0) +
          (if k=j then dot w v a b-d a b else 0)) else 0) := by
    by_cases h₂ : l=k
    · subst l
      by_cases h₃ : k=i
      · subst k;simp [pieces,h₁,Ne.symm h₁,hs.fst.diag]
      by_cases h₄ : k=j
      · subst k;simp [pieces,h₁,Ne.symm h₁,hs.fst.diag]
      simp [pieces,h₃,h₄,Ne.symm h₃,Ne.symm h₄,hs.fst.diag,hw a b]
    simp [pieces,h₂,Ne.symm h₂,scale_left,scale_right,hu a b,mul_assoc,mul_left_comm]
  have hx := hs.off i j h₁
  unfold gram front at hx
  simp only [columns,hh,sum_add_distrib,← sum_mul,hx,sum_ite_eq',mem_univ,ite_true,one_mul]
  rw [←hc a b];ring

end
end Cone

end

section

/-! ## The three masks give a sign cube -/

namespace Cone
open Finset CyclicCube
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {X : Type} [Fintype X] [DecidableEq X] {i j k l r s : X} {a b : Bool}

variable {S : Cube X} {v u w : BitCube}

def cube (S : Cube X) : Cube (X × Bool) :=
  fun x y z => pieces S V A B x.1 z.1 y.1 x.2 y.2 z.2

theorem cube_first (S : Cube X) (i j : X) (a b : Bool) :
    AbelianTable.plane (cube S) i j a b=lines S V A B i j a b := by
  apply AbelianTable.reindex _ _ _ _ _ (Equiv.prodComm _ _)
  intro k l
  rfl

theorem cube_second (S : Cube X) (i j : X) (a b : Bool) :
    AbelianTable.plane (second (cube S)) i j a b=columns S (second V) (second A) (second B)
      i j a b := by
  apply AbelianTable.reindex _ _ _ _ _ (Equiv.refl _)
  intro k l
  simp only [Equiv.refl_apply,dot,second,cube]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  unfold pieces
  split_ifs <;> rfl

theorem cube_third (S : Cube X) (i j : X) (a b : Bool) :
    AbelianTable.plane (third (cube S)) i j a b=lines (swap S) (third V) (third A) (third B)
      i j a b := by
  apply AbelianTable.reindex _ _ _ _ _ (Equiv.refl _)
  intro k l
  simp only [Equiv.refl_apply,dot,third,cube]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  by_cases hk : k=i <;> by_cases hj : k=j
  · subst k;subst j
    simp only [pieces,ite_true]
    split <;> rfl
  · subst k
    simp only [pieces,ite_true,ite_eq_right hj,ite_eq_right (Ne.symm hj)]
    split <;> rfl
  · subst k
    simp only [pieces,ite_true,ite_eq_right hk,ite_eq_right (Ne.symm hk)]
    split <;> rfl
  simp only [pieces,ite_eq_right hk,ite_eq_right (Ne.symm hk),ite_eq_right hj,
    ite_eq_right (Ne.symm hj)]
  rfl

theorem lift (hs : Table S) : ProjectiveCube.HadamardCube (cube S) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y z
    rcases hs.sign x.1 z.1 y.1 with h|h <;>
      simp only [cube,pieces,V,B,A,h] <;> split_ifs <;>
      simp only [scale,entry] <;> split <;> decide
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    change AbelianTable.plane (cube S) i j a b=0
    rw [cube_first]
    obtain ⟨v,u,w,c⟩ := blocks_first
    exact outside hs.fst v u w c h
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    change AbelianTable.plane (second (cube S)) i j a b=0
    rw [cube_second]
    obtain ⟨v,u,w,c⟩ := blocks_second
    exact inside hs v u w c h
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change AbelianTable.plane (third (cube S)) i j a b=0
  rw [cube_third]
  obtain ⟨v,u,w,c⟩ := blocks_third
  exact outside hs.snd v u w c h

theorem Table.cube_exists (hs : Table S) : ProjectiveCube.HasCube (2*Fintype.card X) := by
  let e : Fin (2*Fintype.card X) ≃ X × Bool := (Fintype.equivFinOfCardEq (by
    simp [Nat.mul_comm])).symm
  exact ⟨_,(lift hs).pullback e⟩

end
end Cone

end

section

/-! ## A table built from a conference core -/

namespace Cone
open Finset CyclicCube
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {X : Type} [Fintype X] [DecidableEq X] {i j k l r s : X} {a b : Bool}

structure Core (P : X → X → ℤ) : Prop where
  diag : ∀ i, P i i=0
  sign : ∀ i j, i≠j → P i j=1 ∨ P i j= -1
  sums : ∀ i, ∑ k, P i k=0
  rows : ∀ i j, i≠j → ∑ k, P i k * P j k= -1
  cols : ∀ i j, i≠j → ∑ k, P k i * P k j= -1

def star (P : X → X → ℤ) : Cube X := fun i k j =>
  if i=k then 1 else (if i=j then 1 else 0)+P i k*P i j

variable {P : X → X → ℤ}

omit [DecidableEq X] in
theorem Core.sq (hp : Core P) (h : i≠j) : P i j*P i j=1 := by
  rcases hp.sign i j h with hh|hh <;> rw [hh] <;> decide

theorem Core.norm (hp : Core P) (i : X) : ∑ l, P i l*P i l=(Fintype.card X:ℤ)-1 := by
  have hh (l : X) : P i l*P i l=1-(if i=l then 1 else 0) := by
    by_cases h : i=l
    · simp [h,hp.diag]
    simp [h,hp.sq h]
  simp [hh,sum_sub_distrib]

omit [Fintype X] in
theorem star_diag (P : X → X → ℤ) (i j : X) : star P i i j=1 := by simp [star]

theorem star_op (hp : Core P) (i k : X) : star P i k i=1 := by simp [star,hp.diag]

theorem star_edge (hp : Core P) (i k : X) : star P i k k=1 := by
  by_cases h : i=k
  · simp [star,h]
  simp [star,h,hp.sq h]

theorem star_flip (hp : Core P) (i k j : X) : star P i k j=star P i j k := by
  by_cases h : i=k
  · subst k;rw [star_diag,star_op hp]
  by_cases h' : i=j
  · subst j;rw [star_diag,star_op hp]
  simp [star,h,h',mul_comm]

theorem star_sign (hp : Core P) (i k j : X) : star P i k j=1 ∨ star P i k j= -1 := by
  by_cases h : i=k
  · subst k;exact Or.inl (star_diag ..)
  by_cases h' : i=j
  · subst j;exact Or.inl (star_op hp ..)
  rcases hp.sign i k h with u|u <;> rcases hp.sign i j h' with v|v <;> simp [star,h,h',u,v]

theorem star_sum (hp : Core P) (h : i≠k) : ∑ j, star P i k j=1 := by
  simp only [star,ite_eq_right h,sum_add_distrib,←mul_sum,hp.sums,
    sum_ite_eq,mem_univ,ite_true,mul_zero,add_zero]

end
end Cone

end

section

/-! ## Plane products of the conference construction -/

namespace Cone
open Finset CyclicCube
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {X : Type} [Fintype X] [DecidableEq X] {i j k l r s : X} {a b : Bool}

variable {P : X → X → ℤ}

theorem row_splice (hp : Core P) (h : i ≠ j) (k : X) :
    ∑ l, star P i k l * star P j k l =
      P i k * P i j + P j k * P j i - P i k * P j k := by
  by_cases h₁ : k=i
  · subst k
    simp only [star_diag,one_mul,star_sum hp h.symm,hp.diag,zero_mul,zero_add,sub_zero,hp.sq h.symm]
  by_cases h₂ : k=j
  · subst k
    simp only [star_diag,mul_one,star_sum hp h,hp.diag,zero_mul,mul_zero,add_zero,sub_zero,hp.sq h]
  have hh (l : X) : star P i k l * star P j k l =
      (if j=l then P i k * P i j else 0) + (if i=l then P j k * P j i else 0) +
      (P i k * P j k)*(P i l * P j l) := by
    by_cases h₃ : l=i
    · subst l;simp [star,h.symm,hp.diag,Ne.symm h₁,Ne.symm h₂]
    by_cases h₄ : l=j
    · subst l;simp [star,h,hp.diag,Ne.symm h₁,Ne.symm h₂]
    simp only [star,ite_eq_right (Ne.symm h₁),ite_eq_right (Ne.symm h₂),
      ite_eq_right (Ne.symm h₃),ite_eq_right (Ne.symm h₄)]
    ring
  simp only [hh,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,hp.rows i j h]
  ring

theorem col_splice (hp : Core P) (h : i ≠ j) (k : X) :
    ∑ l, star P k i l * star P k j l =
      1 + ((Fintype.card X:ℤ)-1)*(P k i * P k j) := by
  by_cases h₁ : k=i
  · subst k;simp only [star_diag,one_mul,star_sum hp h,hp.diag,zero_mul,mul_zero,add_zero]
  by_cases h₂ : k=j
  · subst k;simp only [star_diag,mul_one,star_sum hp h.symm,hp.diag,mul_zero,add_zero]
  have hh (l : X) : star P k i l * star P k j l =
      (if k=l then 1 else 0) + (P k i * P k j)*(P k l * P k l) := by
    by_cases h₃ : k=l
    · subst l;simp [star_op hp,hp.diag]
    simp only [star,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃]
    ring
  simp only [hh,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,hp.norm]
  ring

theorem center_off (hp : Core P) (h : i ≠ j) : gram (star P) i j=1 := by
  simp only [gram,row_splice hp h,sum_sub_distrib,sum_add_distrib,←sum_mul,hp.sums,hp.rows i j h]
  ring

theorem outer_off (hp : Core P) (h : i ≠ j) : gram (swap (star P)) i j=1 := by
  simp only [gram,swap,col_splice hp h,sum_add_distrib,←mul_sum,hp.cols i j h,
    sum_const,card_univ,nsmul_eq_mul]
  ring

theorem Core.table (hp : Core P) : Table (star P) := by
  refine ⟨star_sign hp,⟨star_diag _,star_edge hp,fun _ _ h => star_sum hp h,
    fun _ _ h => center_off hp h⟩,
    ⟨star_diag _,fun i k => star_op hp k i,fun _ _ h => star_sum hp h.symm,
      fun _ _ h => outer_off hp h⟩,?_⟩
  have he : front (star P)=swap (star P) := funext fun _ => funext fun _ =>
    funext fun _ => star_flip hp _ _ _
  rw [he]
  exact fun _ _ h => outer_off hp h

theorem Core.cube (hp : Core P) : ProjectiveCube.HasCube (2*Fintype.card X) :=
  hp.table.cube_exists

end
end Cone

end

section

/-! ## Normalizing a conference matrix at a chosen point -/

namespace Cone
open Finset CyclicCube
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {X : Type} [Fintype X] [DecidableEq X] {i j k l r s : X} {a b : Bool}

/-- Conference matrix with a distinguished index. Orthogonality is specified in both directions. -/
structure Conference (M : X → X → ℤ) : Prop where
  diag : ∀ i, M i i=0
  sign : ∀ i j, i≠j → M i j=1 ∨ M i j= -1
  rows : ∀ i j, i≠j → ∑ k, M i k*M j k=0
  cols : ∀ i j, i≠j → ∑ k, M k i*M k j=0

def minor (M : Option X → Option X → ℤ) (i j : X) :=
  M (some i) none * M (some i) (some j) * M none (some j)

variable {M : Option X → Option X → ℤ}

theorem Conference.sq {Y : Type} [Fintype Y] {N : Y → Y → ℤ} (h : Conference N)
    {i j : Y} (hi : i≠j) : N i j*N i j=1 := by
  rcases h.sign i j hi with hh|hh <;> rw [hh] <;> decide

omit [DecidableEq X] in
theorem Conference.core (hc : Conference M) : Core (minor M) := by
  have h₁ (i : X) : M (some i) none * M (some i) none = 1 := hc.sq (by simp)
  have h₂ (i : X) : M none (some i) * M none (some i) = 1 := hc.sq (by simp)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    rw [minor,hc.diag,mul_zero,zero_mul]
  · intro i j h
    rcases hc.sign (some i) none (by simp) with h1|h1 <;>
      rcases hc.sign (some i) (some j) (by simpa) with h2|h2 <;>
      rcases hc.sign none (some j) (by simp) with h3|h3 <;> rw [minor,h1,h2,h3] <;> decide
  · intro i
    have hh := hc.rows (some i) none (by simp)
    rw [Fintype.sum_option,hc.diag none,mul_zero,zero_add] at hh
    simp only [minor,mul_assoc,←mul_sum,hh,mul_zero]
  · intro i j h
    have hh := hc.rows (some i) (some j) (by simpa)
    rw [Fintype.sum_option] at hh
    have hw (k : X) : minor M i k * minor M j k =
        (M (some i) none*M (some j) none) * (M (some i) (some k)*M (some j) (some k)) := by
      unfold minor
      rw [mul_mul_mul_comm _ (M none _),h₂,mul_one]
      ring
    simp only [hw,←mul_sum,eq_neg_of_add_eq_zero_right hh]
    rw [mul_neg,mul_mul_mul_comm,h₁,h₁,one_mul]
  intro i j h
  have hh := hc.cols (some i) (some j) (by simpa)
  rw [Fintype.sum_option] at hh
  have hw (k : X) : minor M k i * minor M k j =
      (M none (some i)*M none (some j)) * (M (some k) (some i)*M (some k) (some j)) := by
    unfold minor
    rw [mul_mul_mul_comm,mul_mul_mul_comm (M (some k) none) _ (M (some k) none),h₁,one_mul]
    ring
  simp only [hw,←mul_sum,eq_neg_of_add_eq_zero_right hh]
  rw [mul_neg,mul_mul_mul_comm,h₂,h₂,one_mul]

theorem Conference.twice (hc : Conference M) : ProjectiveCube.HasCube (2*Fintype.card X) :=
  hc.core.cube

end
end Cone

end

section

/-! ## Doubling a skew conference matrix -/

namespace Cone
open Finset CyclicCube
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {X : Type} [Fintype X] [DecidableEq X] {i j k l r s : X} {a b : Bool}

structure Skew (P : X → X → ℤ) : Prop where
  antisymm : ∀ i j, P i j= -P j i
  diag : ∀ i, P i i=0
  sign : ∀ i j, i ≠ j → P i j=1 ∨ P i j= -1
  off : ∀ i j, i ≠ j → ∑ k, P i k*P j k=0

variable {P : X → X → ℤ}

omit [DecidableEq X] in
theorem Skew.conf (hp : Skew P) : Conference P := by
  refine ⟨hp.diag,hp.sign,hp.off,?_⟩
  intro i j h
  refine Eq.trans ?_ (hp.off i j h)
  exact sum_congr rfl fun k _ => by rw [hp.antisymm k i,hp.antisymm k j,neg_mul_neg]

omit [DecidableEq X] in
theorem Conference.pull {Y : Type} [Fintype Y] (hp : Conference P) (e : Y ≃ X) :
    Conference (fun i j => P (e i) (e j)) := by
  refine ⟨fun i => hp.diag _,fun i j h => hp.sign _ _ (e.injective.ne h),?_,?_⟩
  · intro i j h
    exact (e.sum_comp fun k => P (e i) k*P (e j) k).trans (hp.rows _ _ (e.injective.ne h))
  intro i j h
  exact (e.sum_comp fun k => P k (e i)*P k (e j)).trans (hp.cols _ _ (e.injective.ne h))

omit [DecidableEq X] in
theorem Conference.cone {n : ℕ} (hp : Conference P) (hn : Fintype.card X=n+1) :
    ProjectiveCube.HasCube (2*n) := by
  let e : Option (Fin n) ≃ X := Fintype.equivOfCardEq (by simp [hn])
  simpa only [Fintype.card_fin] using (hp.pull e).twice

def grow (P : X → X → ℤ) (x y : X × Bool) :=
  match x.2, y.2 with
  | false, false => P x.1 y.1
  | true, true => -P x.1 y.1
  | false, true => P x.1 y.1 + (if x.1=y.1 then 1 else 0)
  | true, false => P x.1 y.1 - (if x.1=y.1 then 1 else 0)

theorem Skew.grow (hp : Skew P) : Skew (Cone.grow P) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨i,_|_⟩ ⟨j,_|_⟩ <;> simp only [Cone.grow] <;> rw [hp.antisymm i j] <;>
      simp only [eq_comm (a:=j)] <;> ring
  · rintro ⟨i,_|_⟩ <;> simp [Cone.grow,hp.diag]
  · rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h <;> by_cases he : i=j
    all_goals try (subst j;first | exact False.elim (h rfl) | simp [Cone.grow,hp.diag])
    all_goals rcases hp.sign i j he with h'|h' <;> simp [Cone.grow,he,h']
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h
  all_goals
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Cone.grow,add_mul,mul_add,sub_mul,mul_sub,
      neg_mul,mul_neg,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
      sum_add_distrib,sum_sub_distrib,sum_neg_distrib,sum_ite_eq,mem_univ,ite_true]
  all_goals by_cases he : i=j
  all_goals try (subst j;first | exact False.elim (h rfl) | simp [hp.diag])
  all_goals rw [hp.off i j he,hp.antisymm i j] ;simp [he]

end
end Cone

end

section

/-! ## Starting at an odd prime power congruent to three modulo four -/

namespace Cone
open Finset CyclicCube
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {X : Type} [Fintype X] [DecidableEq X] {i j k l r s : X} {a b : Bool}

/-- Start with a skew conference matrix of order m. -/
theorem amplify (t : ℕ) {Y : Type} [Fintype Y] [DecidableEq Y] {U : Y → Y → ℤ}
    (hu : Skew U) {n : ℕ} (hn : 2^t*Fintype.card Y=n+1) :
    ProjectiveCube.HasCube (2*n) := by
  induction t generalizing Y with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact hu.conf.cone hn
  | succ t ih =>
    apply ih hu.grow
    rw [Fintype.card_prod,Fintype.card_bool,← hn,pow_succ]
    ring

namespace Finite

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def mat : Option F → Option F → ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some x, some y => quadraticChar F (x-y)

theorem char_pair (hc : ringChar F ≠ 2) {x y : F} (h : x ≠ y) :
    (∑ z, quadraticChar F (x-z) * quadraticChar F (y-z)) = -1 := by
  classical
  let e : F ≃ F := ((Equiv.subLeft y).trans (Equiv.inv F)).trans
    ((Equiv.mulLeft₀ (x-y) (sub_ne_zero.mpr h)).trans (Equiv.addLeft 1))
  have he (z : F) : e z = 1 + (x-y)*(y-z)⁻¹ := rfl
  have t (z : F) : quadraticChar F (x-z) * quadraticChar F (y-z) =
      quadraticChar F (e z) - if y = z then 1 else 0 := by
    by_cases h' : y = z
    · subst z
      simp [he]
    rw [ite_eq_right h', sub_zero]
    have hn := sub_ne_zero.mpr h'
    have hm : x-z = e z * (y-z) := by
      rw [he,add_mul,mul_assoc,inv_mul_cancel₀ hn]
      ring
    rw [hm, map_mul, mul_assoc, ← sq, quadraticChar_sq_one hn, mul_one]
  simp_rw [t]
  rw [Finset.sum_sub_distrib, e.sum_comp (quadraticChar F),
    quadraticChar_sum_zero hc]
  simp

theorem char_line (hc : ringChar F ≠ 2) (x : F) :
    (∑ z, quadraticChar F (x-z)) = 0 :=
  ((Equiv.subLeft x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hc)

theorem matrix (h : Fintype.card F % 4=3) : Skew (mat (F:=F)) := by
  have hc : ringChar F ≠ 2 := fun hh => by
    have := FiniteField.even_card_of_char_two hh
    omega
  have hu : quadraticChar F (-1)= -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (by rw [FiniteField.isSquare_neg_one_iff];exact not_not.mpr h)
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> try rfl
    rename_i x y
    rw [mat,mat,show x-y= -1*(y-x) by ring,map_mul,hu,neg_one_mul]
  · intro i
    cases i
    · rfl
    simp [mat]
  · intro i j hij
    cases i <;> cases j
    · contradiction
    · exact Or.inl rfl
    · exact Or.inr rfl
    exact quadraticChar_dichotomy (sub_ne_zero.mpr (fun e => hij (congrArg some e)))
  intro i j hij
  rw [Fintype.sum_option]
  cases i <;> cases j
  · contradiction
  · simp only [mat,one_mul,char_line hc,zero_mul,zero_add]
  · simp only [mat,mul_one,char_line hc,mul_zero,zero_add]
  rename_i x y
  have xy : x ≠ y := fun h => hij (congrArg some h)
  simp only [mat,char_pair hc xy]
  decide

end Finite

theorem dyadic {q n : ℕ} (hq : IsPrimePow q) (hc : q % 4=3) (t : ℕ)
    (hn : 2^t*(q+1)=n+1) : ProjectiveCube.HasCube (2*n) := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have hf : Fintype.card F = p^k :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p k hk.ne')
  exact amplify t (Finite.matrix (F:=F) (by rwa [hf])) (by rwa [Fintype.card_option,hf])

end
end Cone

end
