module

public import Hadamard.Basic

@[expose] public section

/-!
# Signed basis vectors and complementary sequences
-/

section

/-! ## Signed basis vectors -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

structure Atom (D : Type) where
  col : D
  s : ℤ
  unit : s=1 ∨ s= -1

def dot (u v : Atom D) : ℤ := if u.col=v.col then u.s*v.s else 0

def Atom.map (f : D → E) (u : Atom D) : Atom E := ⟨f u.col,u.s,u.unit⟩
def Atom.scale (u : Atom D) (x : ℤ) (hx : x=1 ∨ x= -1) : Atom D :=
  ⟨u.col,x*u.s,by rcases hx with rfl|rfl <;> rcases u.unit with h|h <;> simp [h]⟩

theorem Atom.square (u : Atom D) : u.s*u.s=1 := by rcases u.unit with h|h <;> simp [h]

@[simp] theorem dot_self (u : Atom D) : dot u u=1 := by simp [dot,u.square]

theorem dot_flip (u v : Atom D) : dot u v=dot v u := by simp [dot,eq_comm,mul_comm]

theorem map_dot {f : D → E} (hf : Function.Injective f) (u v : Atom D) :
    dot (u.map f) (v.map f) = dot u v := by
  simp [dot,Atom.map,hf.eq_iff]

def Code [Fintype Y] (C : X → Y → Atom D) :=
    ∀ i j, i ≠ j → ∑ t, dot (C i t) (C j t) = 0

end
end Atlas

end

section

/-! ## Representing a sign by a bit -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

def pm (b : Bool) : ℤ := if b then -1 else 1

theorem pm_unit (b : Bool) : pm b=1 ∨ pm b= -1 := by cases b <;> decide

end
end Atlas

end

section

/-! ## Vector-valued cubes and their plane products -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

abbrev Cube (X D : Type) := X → X → X → Atom D

def plane [Fintype X] (S : Cube X D) (i j : X) :=
  ∑ k, ∑ l, dot (S i k l) (S j k l)

def rot (S : Cube X D) : Cube X D := fun j k i => S i j k

def flat [Fintype X] (S : Cube X D) :=
    ∀ i j, i ≠ j → plane S i j=0 ∧ plane (rot S) i j=0 ∧ plane (rot (rot S)) i j=0

variable [Fintype X]

theorem reindex [Fintype Y] (e : Y ≃ X) (S : Cube X D) (i j : Y) :
    plane (fun a b c => S (e a) (e b) (e c)) i j=plane S (e i) (e j) := by
  unfold plane
  apply Fintype.sum_equiv e
  intro l
  exact e.sum_comp (fun t => dot (S (e i) (e l) t) (S (e j) (e l) t))

theorem flat.pull [Fintype Y] {S : Cube X D} (hs : flat S) (e : Y ≃ X) :
    flat (fun a b c => S (e a) (e b) (e c)) := by
  intro i j h
  obtain ⟨h₁,h₂,h₃⟩ := hs (e i) (e j) (e.injective.ne h)
  exact ⟨(reindex e S i j).trans h₁,(reindex e (rot S) i j).trans h₂,
    (reindex e (rot (rot S)) i j).trans h₃⟩

end
end Atlas

end

section

/-! ## Aperiodic moments and Golay pairs -/

namespace FourSpace
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {X Y D I J : Type} {n m k r t p q : ℕ}

abbrev Word (n : ℕ) := Fin n → ℤ

def unit (a : Word n) := ∀ i, a i=1 ∨ a i= -1

def moment (a : Word n) (f : ℤ → ℤ) := ∑ i, ∑ j, a i*a j*f ((i.val:ℤ)-j.val)

structure Pair (a b : Word n) : Prop where
  left : unit a
  right : unit b
  test : ∀ f : ℤ → ℤ, moment a f+moment b f=2*n*f 0

def HasPair (n : ℕ) := ∃ a b : Word n, Pair a b

variable {a b : Word n}

theorem append_unit (ha : unit a) (hb : unit b) : unit (Fin.append a b) := by
  intro i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left];exact ha _
  | right i => rw [Fin.append_right];exact hb _

theorem flip_unit (hb : unit b) : unit (-b) := by
  intro i
  rcases hb i with h|h <;> simp [h]

theorem sum_append (a b : Word n) (f : ℤ → ℤ) :
    moment (Fin.append a b) f+moment (Fin.append a (-b)) f=
    2*(moment a f+moment b f) := by
  simp only [moment,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Fin.val_castAdd,
    Fin.val_natAdd,Int.natCast_add,Pi.neg_apply,mul_neg,neg_mul,sum_neg_distrib,
    sum_add_distrib,add_sub_add_left_eq_sub]
  ring

theorem HasPair.twice (h : HasPair n) : HasPair (2*n) := by
  rw [two_mul]
  obtain ⟨a,b,h⟩ := h
  refine ⟨Fin.append a b, Fin.append a (-b), append_unit h.left h.right,
    append_unit h.left (flip_unit h.right),fun f => ?_⟩
  rw [sum_append,h.test]
  push_cast
  ring

theorem HasPair.times (h : HasPair n) (k : ℕ) : HasPair (2^k*n) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ',mul_assoc];exact ih.twice

end
end FourSpace

end

section

/-! ## Decomposition by displacement -/

namespace FourSpace
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {X Y D I J : Type} {n m k r t p q : ℕ}

def packet (a b : Word n) (i j : Fin n) := a i*a j+b i*b j

def lag (a b : Word n) (d : Fin n) :=
  ∑ i : Fin n, if h : i.val+d.val<n then packet a b i ⟨i.val+d.val,h⟩ else 0

def upper (a b : Word n) (f : ℤ → ℤ) :=
  ∑ i, ∑ j, if i<j then packet a b i j*f ((j.val:ℤ)-i.val) else 0

variable {a b : Word n}

theorem lag_zero (h : ∀ d : Fin n, d.val≠0 → lag a b d=0) (f : ℤ → ℤ) :
    upper a b f=0 := by
  let R (i d : Fin n) := if d.val=0 then (0:ℤ) else
    (if h : i.val+d.val<n then packet a b i ⟨i.val+d.val,h⟩ else 0)*f d.val
  have help (i : Fin n) : (∑ j, if i<j then packet a b i j*f ((j.val:ℤ)-i.val) else 0)=
      ∑ d, R i d := by
    rw [←sum_filter]
    have hr : (∑ d, R i d) = ∑ d ∈ univ.filter (fun d : Fin n => d.val≠0 ∧ i.val+d.val<n), R i d := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro d _ hd
      simp only [mem_filter,mem_univ,true_and] at hd
      unfold R
      split_ifs <;> first | rfl | omega
    rw [hr]
    refine sum_bij (fun j _ => (⟨j.val-i.val,by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter,mem_univ,true_and] at hj ⊢
      omega
    · intro j hj l hl he
      simp only [mem_filter,mem_univ,true_and] at hj hl
      have := congrArg Fin.val he
      simp only at this
      omega
    · intro d hd
      simp only [mem_filter,mem_univ,true_and] at hd
      refine ⟨⟨i.val+d.val,hd.2⟩,?_,?_⟩
      · simp only [mem_filter,mem_univ,true_and,Fin.lt_def];omega
      exact Fin.ext (by simp)
    intro j hj
    simp only [mem_filter,mem_univ,true_and] at hj
    simp only [R,ite_eq_right (show j.val-i.val≠0 by omega),Nat.add_sub_of_le
      (show i.val≤j.val by omega),Int.natCast_sub (show i.val≤j.val by omega)]
    split
    · congr
    omega
  unfold upper
  simp only [help]
  rw [sum_comm]
  refine sum_eq_zero fun d _ => ?_
  by_cases hd : d.val=0
  · simp [R,hd]
  simp only [R,ite_eq_right hd,←sum_mul]
  rw [←lag,h d hd,zero_mul]

theorem of_lag (ha : unit a) (hb : unit b) (h : ∀ d : Fin n, d.val≠0 → lag a b d=0) :
    Pair a b := by
  refine ⟨ha,hb,fun f => ?_⟩
  have he (i j : Fin n) : a i*a j*f ((i.val:ℤ)-j.val)+b i*b j*f ((i.val:ℤ)-j.val)=
      (if i=j then 2*f 0 else 0)+
      (if i<j then packet a b i j*f (-((j.val:ℤ)-i.val)) else 0)+
      (if j < i then packet a b j i*f ((i.val:ℤ)-j.val) else 0) := by
    rcases lt_trichotomy i j with hij|hij|hij
    · simp only [ite_eq_right hij.ne,ite_eq_left hij,ite_eq_right (not_lt_of_ge hij.le),
        neg_sub,packet];ring
    · subst j
      rcases ha i with ha|ha <;> rcases hb i with hb|hb <;> simp [ha,hb] <;> ring
    simp only [ite_eq_right hij.ne',ite_eq_left hij,ite_eq_right (not_lt_of_ge hij.le),packet]
    ring
  unfold moment
  rw [←sum_add_distrib]
  simp only [←sum_add_distrib]
  simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have h₁ := lag_zero h (fun u => f (-u))
  have h₂ := lag_zero h f
  unfold upper at h₁ h₂
  rw [h₁,add_zero, sum_comm (f:=fun i j =>
    if j < i then packet a b j i*f ((i.val:ℤ)-j.val) else 0),h₂]
  ring

end
end FourSpace

end

section

/-! ## Small Golay pairs checked at every lag -/

namespace FourSpace
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {X Y D I J : Type} {n m k r t p q : ℕ}

def signs (n a : ℕ) : Word n := fun i => if a.testBit i.val then -1 else 1

theorem signs_unit (n a : ℕ) : unit (signs n a) := by
  intro i
  unfold signs
  split <;> decide

theorem seed (n a b : ℕ) (h : ∀ i : Fin n, i.val≠0 → lag (signs n a) (signs n b) i=0) :
    HasPair n := ⟨_,_,of_lag (signs_unit n a) (signs_unit n b) h⟩

theorem one : HasPair 1 := seed 1 0 0 (by decide +kernel)

theorem ten : HasPair 10 := seed 10 172 772 (by decide +kernel)

theorem twentysix : HasPair 26 := seed 26 2534680 60622224 (by decide +kernel)

end
end FourSpace

end

section

/-! ## Concatenation with disjoint basis directions -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (HasPair)

def Perfect (n r : ℕ) := ∃ v : Fin n → Atom (Fin r), ∀ f : ℤ → ℤ,
  ∑ i, ∑ j, dot (v i) (v j) * f ((i.val:ℤ)-j.val) = (n:ℤ)*f 0

theorem Perfect.more (h : Perfect n r) (ht : r≤t) : Perfect n t := by
  obtain ⟨v,hv⟩ := h
  refine ⟨fun i => (v i).map (Fin.castLE ht), fun f => ?_⟩
  simp only [map_dot (Fin.castLE_injective ht)]
  exact hv f

theorem Perfect.join (h : Perfect n r) (g : Perfect m t) : Perfect (n+m) (r+t) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := g
  let a := fun i => (v i).map (Fin.castAdd t)
  let b := fun i => (w i).map (Fin.natAdd r)
  have he (i j) : dot (a i) (b j)=0 := by
    have hh : Fin.castAdd t (v i).col ≠ Fin.natAdd r (w j).col := by
      intro hl
      have := congrArg Fin.val hl
      simp only [Fin.val_castAdd,Fin.val_natAdd] at this
      omega
    simp [a,b,dot,Atom.map,hh]
  have he' (i j) : dot (b j) (a i)=0 := (dot_flip _ _).trans (he _ _)
  have hu (i j) : dot (a i) (a j)=dot (v i) (v j) :=
    map_dot (Fin.castAdd_injective r t) _ _
  have hw' (i j) : dot (b i) (b j)=dot (w i) (w j) :=
    map_dot (Fin.natAdd_injective t r) _ _
  refine ⟨Fin.append a b, fun f => ?_⟩
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,
    Int.natCast_add,add_sub_add_left_eq_sub,he,he',hu,hw',zero_mul,sum_const_zero,add_zero,zero_add,hv,hw]
  ring

theorem Perfect.empty : Perfect 0 0 := by
  exact ⟨fun i => Fin.elim0 i, by simp⟩

theorem Perfect.single : Perfect 1 1 := by
  exact ⟨fun _ => ⟨0,1,Or.inl rfl⟩, by simp⟩

theorem Perfect.pair (h : HasPair n) : Perfect (2*n) 2 := by
  obtain ⟨a,b,h⟩ := h
  let A : Fin n → Atom (Fin 2) := fun i => ⟨0, a i, h.left i⟩
  let B : Fin n → Atom (Fin 2) := fun i => ⟨1, b i, h.right i⟩
  rw [two_mul]
  refine ⟨Fin.append A B, fun f => ?_⟩
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,
    Int.natCast_add,add_sub_add_left_eq_sub,dot,A,B,Fin.zero_ne_one,one_ne_zero,↓reduceIte,
    zero_mul,sum_const_zero,add_zero,zero_add]
  rw [←two_mul]
  exact h.test f

theorem Perfect.dyadic (k : ℕ) : Perfect (2^(k+1)) 2 := by
  rw [pow_succ']
  apply Perfect.pair
  simpa only [mul_one] using FourSpace.one.times k

theorem Perfect.bound (hn : n<2^(k+1)) : Perfect n (1+2*k) := by
  induction k generalizing n with
  | zero =>
    have : n=0 ∨ n=1 := by norm_num at hn; omega
    rcases this with rfl|rfl
    · exact Perfect.empty.more (by omega)
    exact Perfect.single
  | succ k ih =>
    rw [pow_succ'] at hn
    by_cases h : n<2^(k+1)
    · exact (ih h).more (by omega)
    have hu := (Perfect.dyadic k).join (ih (n:=n-2^(k+1)) (by omega))
    rw [Nat.add_sub_of_le (by omega)] at hu
    exact hu.more (by omega)

end
end Atlas

end

section

/-! ## Reindexing the word identity -/

namespace FourSpace
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {X Y D I J : Type} {n m k r t p q : ℕ}

variable [NeZero m]

def difference (h : ZMod m) (t : ℤ) : ℤ := if (t:ZMod m)=h then 1 else 0

end
end FourSpace

end

section

/-! ## Periodization and substitution into a cube -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

variable [NeZero n]

def residue (n : ℕ) [NeZero n] : Fin n ≃ ZMod n :=
  ⟨fun i => (i.val:ZMod n),fun x => ⟨x.val,x.val_lt⟩,
    fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt),fun x => ZMod.natCast_zmod_val x⟩

theorem Perfect.wrap (h : Perfect n r) :
    ∃ U : ZMod n → Atom (Fin r), ∀ a : ZMod n, a≠0 →
    ∑ i, dot (U i) (U (i-a))=0 := by
  obtain ⟨v,hv⟩ := h
  let e := residue n
  let U := fun i => v (e.symm i)
  refine ⟨U,fun a ha => ?_⟩
  have he (i j : Fin n) : (((i.val:ℤ)-j.val:ℤ):ZMod n)=a ↔ e j=e i-a := by
    push_cast
    change e i-e j=a ↔ _
    rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm, eq_comm]
  have hc := hv (FourSpace.difference a)
  simp only [FourSpace.difference,he,Int.cast_zero,Ne.symm ha,ite_false,mul_zero] at hc
  suffices hh : (∑ i, dot (U i) (U (i-a))) =
      ∑ i, ∑ j, dot (v i) (v j)*(if e j=e i-a then 1 else 0) by exact hh.trans hc
  rw [←e.sum_comp (fun i => dot (U i) (U (i-a)))]
  simp [U,← Equiv.eq_symm_apply]

theorem Perfect.tensor (h : Perfect n r) : ∃ Z : Cube (ZMod n) (Fin r), flat Z := by
  obtain ⟨U,hu⟩ := h.wrap
  let Z : Cube (ZMod n) (Fin r) := fun i j k => U (i+j+k)
  have he : rot Z=Z := by
    funext i j k
    simp only [rot,Z]
    congr 1; abel
  refine ⟨Z,fun i j h => ?_⟩
  have hn : plane Z i j=0 := by
    refine sum_eq_zero fun k _ => ?_
    have ht := Equiv.sum_comp (Equiv.addLeft (i+k)) (fun t => dot (U t) (U (t-(i-j))))
    simp only [Equiv.coe_addLeft,show ∀ l, i+k+l-(i-j)=j+k+l by intro l; abel] at ht
    exact ht.trans (hu _ (sub_ne_zero.mpr h))
  rw [he,he]
  exact ⟨hn,hn,hn⟩

omit [NeZero n] in
theorem Perfect.general [Fintype X] [Nonempty X] (h : Perfect (Fintype.card X) r) :
    ∃ Z : Cube X (Fin r), flat Z := by
  let m := Fintype.card X
  have : NeZero m := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨Z,hz⟩ := h.tensor
  let e : X ≃ ZMod m := Fintype.equivOfCardEq (by rw [ZMod.card])
  exact ⟨_,hz.pull e⟩

end
end Atlas

end
