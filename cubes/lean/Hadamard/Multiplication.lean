module

public import Hadamard.Cyclic
public import Hadamard.LengthSets

@[expose] public section

/-!
# Eighteen directions suffice for a field extension
-/

section

/-! ## Six triples of masks -/

namespace Atlas.SixPack
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
open Axis
variable {S : Arr X} {i j : X} {a b : Bool}

def label : Axis → Shapes
 | x => template 78 78 202
 | y => template 29 92 29
 | z => template 114 58 58

def tail : Axis → Shapes
 | x => template 249 249 125
 | y => template 163 163 163
 | z => template 228 197 228

def six := [label x,label y,label z,tail x,tail y,tail z]
def target := orig-uniformMask 0
def deficit (f : Shapes) (d : Axis) :=
   Cone.loss (onaxis d f x) (onaxis d f (lineKind d))

theorem regular (f) (hf : f∈six) (d t : Axis) : CyclicCube.Good (onaxis d f t) := by
   simp only [six,List.mem_cons,List.not_mem_nil,or_false] at hf
   rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> cases d <;> cases t <;>
      simp only [CyclicCube.Good,CyclicCube.dot,Fintype.sum_bool] <;> decide +kernel

theorem transverse (f) (hf : f∈six) (d : Axis) (h : a≠b) : deficit f d a b=0 := by
   simp only [six,List.mem_cons,List.not_mem_nil,or_false] at hf
   rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> cases d <;> revert a b <;> decide +kernel

theorem own (d : Axis) (a b : Bool) : deficit (label d) d a b=0 := by
   cases d <;> revert a b <;> decide +kernel

theorem total : six.sum=target := by
   funext d a b c
   cases d <;> revert a b c <;> decide +kernel

theorem measured (d : Axis) (a b : Bool) :
    (six.map (fun f => deficit f d a b)).sum = if a=b then (12:ℤ) else 0 := by
   cases d <;> revert a b <;> decide +kernel

set_option maxHeartbeats 6000000 in
theorem mixed (d i j : Axis) (a b : Bool) :
    CyclicCube.dot (onaxis d (orig-label d) i) (onaxis d (orig-label d) j) a b =
    CyclicCube.dot (onaxis d (target-label d) i) (onaxis d (target-label d) j) a b := by
  cases d <;> cases i <;> cases j <;> cases a <;> cases b <;>
    simp only [CyclicCube.dot,Fintype.sum_bool] <;> decide +kernel

end
end Atlas.SixPack

end

section

/-! ## Total off-diagonal contribution of the six blocks -/

namespace Atlas.SixPack
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
open Axis
variable {S : Arr X} {i j : X} {a b : Bool}

variable [Fintype X] [DecidableEq X]
theorem safe (hs : Cone.Table S) (f : Shapes) (hf : f∈six) : Signed (stamp S f) := by
   simp only [six,List.mem_cons,List.not_mem_nil,or_false] at hf
   rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> exact stamp_safe hs _ _ _

theorem cost (hs : Cone.Table S) (f : Shapes) (hf : f∈six)
    (d : Axis) (h : (i,a)≠(j,b)) :
    gram d (i,a) (j,b) (stamp S f)=deficit f d a b := by
   cases d
   · rw [stamp_x hs]
     exact Cone.outside_cost hs.fst (regular f hf x x) (regular f hf x z) (regular f hf x y)
       (fun g => transverse f hf x g) h
   · rw [stamp_y hs]
     exact Cone.inside_cost hs (regular f hf y x) (regular f hf y z) (regular f hf y y)
       (fun g => transverse f hf y g) h
   rw [stamp_z hs]
   exact Cone.outside_cost hs.snd (regular f hf z x) (regular f hf z z) (regular f hf z y)
      (fun g => transverse f hf z g) h

theorem member (d : Axis) : label d∈six := by cases d <;> simp [six]

theorem good (hs : Cone.Table S) (d : Axis) :
    Good (view d (stamp S (label d))) := by
   refine Lift.good_of_off ((safe hs _ (member d)).see d) ?_
   rintro ⟨i,a⟩ ⟨j,b⟩ h
   exact (cost hs _ (member d) d h).trans (own d a b)

theorem agree (hs : Cone.Table S) (d : Axis) :
    Compatible (view d (stamp S orig)) (view d (stamp S (label d))) (view d (stamp S target)) := by
  refine from_gram (view_good (by rw [stamp_orig hs];exact Cone.lift hs) d) (good hs d) ?_
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [←view_sub,←view_sub,←stamp_sub,←stamp_sub]
  change gram d _ _ _=gram d _ _ _
  rw [gram_stamp,gram_stamp]
  simp only [mixed]

theorem clear_six (hs : Cone.Table S) (d : Axis) (h : (i,a)≠(j,b)) :
    net (six.map (stamp S)) d (i,a) (j,b) = if a=b then (12:ℤ) else 0 := by
   unfold net
   rw [List.map_map,←measured d a b]
   exact congrArg List.sum (List.map_congr_left fun f hf => cost hs _ hf d h)

omit [Fintype X] in
theorem total_sum (S : Arr X) :
    (six.map (stamp S)).sum = stamp S target := by
   rw [←total]
   have hh (L : List Shapes) : (L.map (stamp S)).sum = stamp S L.sum := by
     induction L with
     | nil => funext i j k; simp [stamp]
     | cons f L ih => rw [List.map_cons,List.sum_cons,ih,List.sum_cons,stamp_add]
   exact hh six

end
end Atlas.SixPack

end

section

/-! ## Twelve further blocks and the product theorem -/

namespace Atlas.SixPack
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
open Axis
variable {S : Arr X} {i j : X} {a b : Bool}

variable [Fintype X] [DecidableEq X]

theorem extend (hs : Cone.Table S) {Z : Cube X D} (hz : flat Z)
    (B : Book (D ⊕ Bool) 12)
    (hq : IsPrimePow q) (ho : Odd q) (hc : 17≤q) :
    HasCube (2*Fintype.card X*q) := by
   have hv : HadamardCube (stamp S orig) := by rw [stamp_orig hs]; exact Cone.lift hs
   have ht : Tip (stamp S orig) (phys S) := by
     rw [stamp_orig hs]
     exact cone_tip _ hs.fst.diag
   let L := B.batch (tips hv.1 Z)
   let R := [tail x,tail y,tail z].map (stamp S) ++ L
   have he : six.map (stamp S)++L=
       stamp S (label x)::stamp S (label y)::stamp S (label z)::R := rfl
   have hl : R.length=15 := by simp [R,L,B.count]
   have hh : Safe (six.map (stamp S)) := by
      intro A h
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      exact safe hs f hf
   have hg : clear (six.map (stamp S)++L) := by
      refine ⟨hh.join (B.safe _),?_⟩
      rintro d ⟨i,a⟩ ⟨j,b⟩ n
      rw [net_join,clear_six hs d n,tip_net B hv ht hz d _ _ _ _ n]
      by_cases hw : a=b
      · have ij : i≠j := fun e => n (Prod.ext e hw)
        simp [hw,phys_gram hs d ij]
      simp [hw]
   have hf : Frame (stamp S orig) (stamp S (label x)) (stamp S (label y))
       (stamp S (label z)) (stamp S target) R := by
      refine ⟨hv,he ▸ hg,?_,agree hs x,agree hs y,agree hs z⟩
      have hh := congrArg List.sum he
      rw [List.sum_append,total_sum,B.zero,List.sum_cons,List.sum_cons,List.sum_cons] at hh
      rw [add_zero] at hh
      rw [hh];abel
   have hw := hf.extend hq ho (by rw [hl];decide) (by omega) (by omega)
   rwa [Fintype.card_prod,Fintype.card_bool,mul_comm (Fintype.card X)] at hw

theorem bounded [Nonempty X] (hs : Cone.Table S) (hn : Fintype.card X<500000)
    (hq : IsPrimePow q) (ho : Odd q) (hc : 17≤q) :
    HasCube (2*Fintype.card X*q) := by
   obtain ⟨Z,hz⟩ := (Bridge.Yang.words500 hn).general
   obtain ⟨B⟩ := from_field (D:=Fin 9 ⊕ Bool) (p:=11) (by decide) (by decide) (by simp)
   exact extend hs hz B hq ho hc

end
end Atlas.SixPack

end

section

/-! ## Cyclic tables as starting points -/

namespace Atlas.SixPack
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
open Axis
variable {S : Arr X} {i j : X} {a b : Bool}

def Seed (n : ℕ) := ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X), Fintype.card X=n ∧
   ∃ S : Arr X, Cone.Table S

theorem Seed.use (h : Seed n) (hn : 0<n) (he : n<500000)
    (hq : IsPrimePow q) (ho : Odd q) (hc : 17≤q) : HasCube (2*(n*q)) := by
   obtain ⟨X,fx,dx,rfl,T,g⟩ := h
   have : Nonempty X := Fintype.card_pos_iff.mp hn
   rw [←mul_assoc]
   exact bounded g he hq ho hc

section
variable [Fintype X] [DecidableEq X] [AddCommGroup X]

def cone (t : AbelianTable.Table X) (i k j : X) := t (i-k) (j-k)

omit [DecidableEq X] in
theorem table (t : AbelianTable.Table X) (h : AbelianTable.Balanced t) : Cone.Table (cone t) := by
   have row (i k : X) (he : i≠k) : ∑ j, t (i-k) (j-k)=1 :=
     (Equiv.sum_comp (Equiv.subRight k) (t (i-k))).trans (h.row _ (sub_ne_zero.mpr he))
   refine ⟨fun _ _ _ => h.sign _ _,
     ⟨fun i j => by simp [cone,(h.axes _).1],
      fun i k => by simp [cone,(h.axes _).2.1],row,?_⟩,
     ⟨fun i j => by simp [Cone.swap,cone,(h.axes _).1],
      fun k i => (h.axes _).2.2,fun k i he => row _ _ he.symm,?_⟩,?_⟩
   · intro i j ij
     refine Eq.trans ?_ (h.along _ (sub_ne_zero.mpr ij.symm))
     apply Fintype.sum_equiv (Equiv.subLeft i)
     intro k
     apply Fintype.sum_equiv (Equiv.subRight k)
     intro l
     simp only [cone,Equiv.subLeft_apply,Equiv.subRight_apply,add_zero]
     rw [show i-k+(j-i)=j-k by abel]
   · intro i j ij
     refine Eq.trans ?_ (h.diag _ (sub_ne_zero.mpr ij))
     apply Fintype.sum_equiv (Equiv.subRight i)
     intro k
     apply Fintype.sum_equiv (Equiv.subRight i)
     intro l
     simp only [Cone.swap,cone,Equiv.subRight_apply]
     rw [show k-i+(i-j)=k-j by abel,show l-i+(i-j)=l-j by abel]
   intro i j ij
   refine Eq.trans ?_ (h.across _ (sub_ne_zero.mpr ij.symm))
   unfold Cone.gram
   rw [sum_comm]
   unfold AbelianTable.ac
   rw [sum_comm (f:=fun a b => t a b*t (a+0) (b+(j-i)))]
   apply Fintype.sum_equiv (Equiv.subLeft i)
   intro k
   apply Fintype.sum_equiv (Equiv.subRight k)
   intro l
   simp only [Cone.front,cone,Equiv.subLeft_apply,Equiv.subRight_apply,add_zero]
   rw [show i-k+(j-i)=j-k by abel]

theorem abelian {t : AbelianTable.Table X} (ht : AbelianTable.Balanced t) :
    Seed (Fintype.card X) := ⟨X,inferInstance,inferInstance,rfl,_,table t ht⟩

end
theorem cyclic [NeZero n] {t : CyclicCube.SignTable n} (ht : CyclicCube.Balanced t) :
    Seed n := by
   have hu : AbelianTable.Balanced t := ⟨ht.sign,ht.axes,ht.row,ht.along,ht.across,ht.diag⟩
   simpa only [ZMod.card] using abelian hu

end
end Atlas.SixPack

end

section

/-! ## Starting tables from prime powers -/

namespace Atlas.SixPack
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
open Axis
variable {S : Arr X} {i j : X} {a b : Bool}

theorem Seed.cube (h : Seed n) : HasCube (2*n) := by
   obtain ⟨X,fx,dx,rfl,T,g⟩ := h
   exact g.cube_exists

theorem conf [Fintype X] {T : X → X → ℤ}
    (h : Cone.Conference T) (he : Fintype.card X=n+1) : Seed n := by
   let e : Option (Fin n) ≃ X := Fintype.equivOfCardEq (by simp [he])
   exact ⟨Fin n,inferInstance,inferInstance,Fintype.card_fin _,_,(h.pull e).core.table⟩

theorem from_skew [Fintype X] [DecidableEq X] {T : X → X → ℤ}
    (h : Cone.Skew T) (k : ℕ) (he : 2^k*Fintype.card X=n+1) : Seed n := by
   induction k generalizing X with
   | zero =>
     rw [pow_zero,one_mul] at he
     exact conf h.conf he
   | succ k ih =>
     apply ih h.grow
     rw [Fintype.card_prod,Fintype.card_bool,←he,pow_succ]
     ring

theorem dyadic (hq : IsPrimePow q) (hc : q%4=3) (k : ℕ)
    (he : 2^k*(q+1)=n+1) : Seed n := by
   obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff q).mp hq
   let : Fact p.Prime := ⟨hp⟩
   let F := GaloisField p j
   let : Fintype F := Fintype.ofFinite F
   have hf : Fintype.card F = p^j :=
     Nat.card_eq_fintype_card.symm.trans (GaloisField.card p j hj.ne')
   exact from_skew (Cone.Finite.matrix (F:=F) (by rwa [hf])) k (by rwa [Fintype.card_option,hf])

theorem field (hq : IsPrimePow q) (ho : Odd q) : Seed q := by
   by_cases e : q%4=3
   · exact dyadic hq e 0 (by simp)
   obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff q).mp hq
   let : Fact p.Prime := ⟨hp⟩
   let F := GaloisField p j
   let : Fintype F := Fintype.ofFinite F
   have hf : Fintype.card F = p^j :=
     Nat.card_eq_fintype_card.symm.trans (GaloisField.card p j hj.ne')
   rw [Nat.odd_iff] at ho
   exact conf (Bridge.Sym.conf (F:=F) (by rw [hf];omega)).1 (by rw [Fintype.card_option,hf])

end
end Atlas.SixPack

end

section

/-!
# Hadamard cubes from symmetric conference matrices

This is the symmetric case of Bahmanian and Suda, *Hadamard Hypercubes*
(arXiv:2605.16722), Theorem A, with the signs of the Paley construction.
The proof separates the product on triples from its diagonal correction
and computes their plane inner products.
-/

open ProjectiveCube (Cube HadamardCube HasCube Off)

namespace Conference

variable {X : Type} [Fintype X]

structure Conf (C : X → X → ℤ) : Prop where
  symm : ∀ i j, C i j = C j i
  diag : ∀ i, C i i = 0
  sign : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1
  off : ∀ i j, i ≠ j → ∑ k, C i k * C j k = 0

def T (C : X → X → ℤ) : Cube X := fun i y z => C i y * C i z * C y z

variable [DecidableEq X] {C : X → X → ℤ}

def δ (i j : X) : ℤ := if i = j then 1 else 0

def D (i y z : X) : ℤ := δ i y + δ i z + δ y z - 4 * δ i y * δ i z

def H (C : X → X → ℤ) : Cube X := fun i y z => T C i y z + D i y z

omit [Fintype X] in
theorem delta_symm (i j : X) : δ i j = δ j i := by
  simp only [δ, eq_comm]

omit [Fintype X] in
theorem delta_cross {i s : X} (his : i ≠ s) (z : X) : δ i z * δ s z = 0 := by
  by_cases hz : i = z
  · subst z
    simp [δ, his.symm]
  · simp [δ,hz]

theorem square (h : Conf C) (i j : X) : C i j ^ 2 = 1 - δ i j := by
  by_cases hij : i = j
  · subst j
    simp [δ,h.diag]
  · rcases h.sign i j hij with e|e <;> simp [e,δ,hij]

theorem sum_delta (i : X) (f : X → ℤ) : (∑ j, f j * δ i j) = f i := by
  simp [δ]

theorem sum_single (i : X) : ∑ j, δ i j = 1 := by simp [δ]

/-- Pair a plane of the diagonal correction with any matrix. -/
theorem correction (f : X → X → ℤ) (s : X) :
    (∑ y, ∑ z, f y z * D s y z) =
    (∑ z, f s z) + (∑ y, f y s) + (∑ y, f y y) - 4 * f s s := by
  have expand (y z : X) : f y z * D s y z =
      f y z * δ s y + f y z * δ s z + f y z * δ y z -
        (4 * f y z * δ s y) * δ s z := by
    unfold D
    ring
  simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.sum_mul]
  simp only [sum_delta]

theorem dd {i s : X} (his : i ≠ s) :
    (∑ y, ∑ z, D i y z * D s y z) = (Fintype.card X : ℤ) - 2 := by
  have h₁ (z : X) : D i s z = δ i z + δ s z := by
    simp [D,δ,his]
  have h₂ (y : X) : D i y s = δ i y + δ s y := by
    simp [D, δ, his, eq_comm]
  have ht (y : X) : D i y y = 1 - 2 * δ i y := by
    by_cases h : i = y <;> simp [D,δ,h]
  have hs : D i s s = 1 := by simp [D,δ,his]
  rw [correction,hs]
  simp only [h₁,h₂,ht,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,sum_single,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem td (h : Conf C) {i s : X} (his : i ≠ s) :
    (∑ y, ∑ z, T C i y z * D s y z) = 0 := by
  have h₁ (z : X) : T C i s z = C i s * (C i z * C s z) := by
    simp [T,mul_assoc]
  have h₂ (y : X) : T C i y s = C i s * (C i y * C s y) := by
    unfold T
    rw [h.symm y s]
    ring
  have ht (y : X) : T C i y y = 0 := by simp [T,h.diag]
  rw [correction,ht]
  simp only [h₁,h₂,ht,← Finset.mul_sum,h.off i s his,Finset.sum_const_zero,mul_zero,
    add_zero,sub_zero]

theorem tt (h : Conf C) {i s : X} (his : i ≠ s) :
    (∑ y, ∑ z, T C i y z * T C s y z) = -((Fintype.card X : ℤ) - 2) := by
  let u := fun y => C i y * C s y
  have hu : ∑ y, u y = 0 := h.off i s his
  have expand (y z : X) : T C i y z * T C s y z =
      u y * u z - (u y * u z) * δ y z := by
    calc
      _ = u y * u z * C y z ^ 2 := by unfold T u; ring
      _ = _ := by rw [square h]; ring
  have sq (y : X) : u y * u y = 1 - δ i y - δ s y := by
    calc
      _ = C i y ^ 2 * C s y ^ 2 := by unfold u; ring
      _ = 1 - δ i y - δ s y + δ i y * δ s y := by rw [square h,square h]; ring
      _ = _ := by rw [delta_cross his,add_zero]
  simp only [expand,Finset.sum_sub_distrib,sum_delta,← Finset.mul_sum,hu,
    mul_zero,Finset.sum_const_zero,sq,sum_single,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem off (h : Conf C) : Off (H C) := by
  intro i s his
  have dt : (∑ y, ∑ z, D i y z * T C s y z) = 0 := by
    simpa only [mul_comm] using td h his.symm
  simp only [H, add_mul, mul_add, Finset.sum_add_distrib, tt h his, td h his, dt, dd his]
  ring

theorem signs (h : Conf C) (i y z : X) : H C i y z = 1 ∨ H C i y z = -1 := by
  by_cases hiy : i = y
  · subst y
    by_cases hiz : i = z <;> simp [H,T,D,δ,h.diag,hiz]
  by_cases hiz : i = z
  · subst z
    simp [H,T,D,δ,h.diag,hiy,Ne.symm hiy]
  by_cases hyz : y = z
  · subst z
    simp [H,T,D,δ,h.diag,hiy]
  rcases h.sign i y hiy with e|e <;> rcases h.sign i z hiz with f|f <;>
    rcases h.sign y z hyz with g|g <;> simp [H,T,D,δ,hiy,hiz,hyz,e,f,g]

theorem hadamard (h : Conf C) : HadamardCube (H C) := by
  have h₂ : ProjectiveCube.second (H C) = H C := by
    funext x y z
    unfold ProjectiveCube.second H T D
    rw [h.symm y x, delta_symm y x]
    by_cases hxy : x = y
    · subst y; ring
    · rw [show δ x y = 0 by simp [δ,hxy]]; ring
  have h₃ : ProjectiveCube.third (H C) = H C := by
    funext x y z
    unfold ProjectiveCube.third H T D
    rw [h.symm y x, h.symm z x, delta_symm y x, delta_symm z x]
    by_cases hxy : x = y
    · subst y; ring
    · rw [show δ x y = 0 by simp [δ,hxy]]; ring
  exact ⟨signs h, off h, h₂.symm ▸ off h, h₃.symm ▸ off h⟩

omit [DecidableEq X] in
theorem exists_cube (h : Conf C) : HasCube (Fintype.card X) := by
  classical
  exact ⟨_, (hadamard h).pullback (Fintype.equivFin X).symm⟩

end Conference

end

section

/-!
The known symmetric Paley family (Krčadinac, Pavčević and Tabak,
Theorem 2.3) is used for the small-order coverage theorem. The character
sum is proved by changing variables on the underlying field.
-/

namespace Paley
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def mat : Option F → Option F → ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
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

theorem symm (hc : Fintype.card F % 4 = 1) (i j : Option F) : mat i j = mat j i := by
  cases i with
  | none => cases j <;> rfl
  | some x =>
    cases j with
    | none => rfl
    | some y =>
      have h : quadraticChar F (-1) = 1 :=
        (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
          (FiniteField.isSquare_neg_one_iff.mpr (by omega))
      change quadraticChar F (x-y) = quadraticChar F (y-x)
      rw [show x-y = -1*(y-x) by ring, map_mul, h, one_mul]

theorem off (hc : Fintype.card F % 4 = 1) (i j : Option F) (ne : i ≠ j) :
    ∑ k, mat i k * mat j k = 0 := by
  have hh : ringChar F ≠ 2 := fun h => by
    have := FiniteField.even_card_of_char_two h
    omega
  rw [Fintype.sum_option]
  cases i <;> cases j
  · contradiction
  · simp only [mat, one_mul, mul_one, char_line hh, add_zero]
  · simp only [mat, mul_zero, mul_one, char_line hh, add_zero]
  · rename_i x y
    have xy : x ≠ y := fun h => ne (congrArg some h)
    simp only [mat, one_mul, char_pair hh xy]
    decide

theorem conference (hc : Fintype.card F % 4 = 1) :
    Conference.Conf (mat (F:=F)) := by
  refine ⟨symm hc, ?_, ?_, off hc⟩
  · intro x
    cases x
    · rfl
    · simp only [mat, sub_self, quadraticChar_zero]
  · intro x y h
    cases x <;> cases y
    · contradiction
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact quadraticChar_dichotomy (sub_ne_zero.mpr (fun e => h (congrArg some e)))

/-- The classical Paley construction, here used to fill the small gaps. -/
theorem one_more {q : ℕ} (hq : IsPrimePow q) (hc : q % 4 = 1) :
    ProjectiveCube.HasCube (q+1) := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have hf : Fintype.card F = p^k :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p k hk.ne')
  simpa only [Fintype.card_option, hf] using
    (Conference.exists_cube (conference (F:=F) (by rwa [hf])))

end Paley

end
