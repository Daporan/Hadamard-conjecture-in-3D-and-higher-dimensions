module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orthogonal parallel hyperplanes at every positive even order

The public statements are `FourSpace.every_even`, `FourSpace.explicit_sections` and
`FourSpace.classification` at the bottom of the file. The last theorem characterizes
all orders greater than one in dimension at least four. All sums use integers.

The dimension raising operation is Yang's, as stated by Krcadinac, Pavcevic
and Tabak (2023), Theorem 1.2. The remaining proof constructs dimension four
directly from signed coordinate vectors, complementary pairs and matchings.
-/

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-! ## The section condition and raising the dimension -/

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

end ProjectiveCube

/-! ## Signed coordinate vectors and words -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

structure Atom (D : Type) where
  col : D
  s : ℤ
  unit : s=1 ∨ s= -1

def dot (u v : Atom D) : ℤ := if u.col=v.col then u.s*v.s else 0

theorem Atom.square (u : Atom D) : u.s*u.s=1 := by rcases u.unit with h|h <;> simp [h]

@[simp] theorem dot_self (u : Atom D) : dot u u=1 := by simp [dot,u.square]

def Code [Fintype Y] (C : X → Y → Atom D) :=
    ∀ i j, i ≠ j → ∑ t, dot (C i t) (C j t) = 0

def Available (D : Type) (n r : ℕ) :=
    ∃ C : Fin r → Fin n → Atom D, Code C

theorem Code.relabel [Fintype Y] [Fintype K] {C : X → Y → Atom D}
    (hc : Code C) (f : J ↪ X) (e : K ≃ Y) : Code (fun i j => C (f i) (e j)) := by
  intro i j h
  exact (e.sum_comp fun t => dot (C (f i) t) (C (f j) t)).trans (hc _ _ (f.injective.ne h))

variable [Fintype X] [Fintype I]

def fiber (f : X → I) (C : I → X → Atom D) : Prop :=
  ∀ i j, i ≠ j → ∀ w : I → ℤ, ∑ x, dot (C i x) (C j x)*w (f x)=0

end
end Atlas

namespace FourSpace
open Finset
noncomputable section
open scoped Classical
variable {X Y D I J : Type} {n m k r t p q : ℕ}

/-! ## Complementary pairs and doubling -/
section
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

/-! ## Checking aperiodic lags -/
section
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

/-! ## Three initial pairs -/
section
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

/-! ## Embedding into a cyclic group -/
section
variable [NeZero m]

def band (a : Word n) (k : ℕ) (u : ZMod m) :=
  if h : k≤u.val ∧ u.val<k+n then a ⟨u.val-k,by omega⟩ else 0

def impulse (u : ZMod m) (k : ℕ) := if u.val=k then (1:ℤ) else 0

theorem band_sum (a : Word n) (hk : k+n≤m) (f : ZMod m → ℤ) :
    (∑ u, band a k u*f u) = ∑ i, a i*f ((k+i.val:ℕ):ZMod m) := by
  let s := univ.filter (fun u : ZMod m => k≤u.val ∧ u.val<k+n)
  have he : (∑ u∈s, band a k u*f u) = (∑ u, band a k u*f u) := by
    refine sum_subset (filter_subset _ _) ?_
    intro u _ hu
    simp only [s,mem_filter,mem_univ,true_and] at hu
    simp [band,hu]
  rw [←he]
  symm
  have hc (i : Fin n) : (((k+i.val:ℕ):ZMod m)).val=k+i.val :=
    ZMod.val_natCast_of_lt (by omega)
  refine sum_bij (fun i _ => ((k+i.val:ℕ):ZMod m)) ?_ ?_ ?_ ?_
  · intro i _
    simp only [s,mem_filter,mem_univ,true_and,hc];omega
  · intro i _ j _ h
    have hu := congrArg ZMod.val h
    rw [hc,hc] at hu
    omega
  · intro u hu
    simp only [s,mem_filter,mem_univ,true_and] at hu
    refine ⟨⟨u.val-k,by omega⟩,mem_univ _,?_⟩
    rw [show k+(⟨u.val-k,by omega⟩:Fin n).val=u.val by simp [Nat.add_sub_of_le hu.1]]
    exact ZMod.natCast_zmod_val u
  intro i _
  unfold band
  simp only [hc]
  rw [dite_eq_left (by omega)]
  congr
  exact Fin.ext (by simp)

theorem band_single (a : Word n) (hk : k+n≤m) (u : ZMod m) :
    band a k u=∑ i, a i*(if ((k+i.val:ℕ):ZMod m)=u then 1 else 0) := by
  rw [←band_sum a hk (fun t => if t=u then 1 else 0)]
  simp

def difference (h : ZMod m) (t : ℤ) : ℤ := if (t:ZMod m)=h then 1 else 0

theorem band_ac (a : Word n) (hk : k+n≤m) (h : ZMod m) :
    (∑ u, band a k u * band a k (u-h)) = moment a (difference h) := by
  rw [band_sum a hk (fun u => band a k (u-h))]
  unfold moment
  refine sum_congr rfl fun i _ => ?_
  rw [band_single a hk,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : ((k+j.val:ℕ):ZMod m)=((k+i.val:ℕ):ZMod m)-h ↔
      (((i.val:ℤ)-j.val:ℤ):ZMod m)=h := by
    push_cast
    rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add]
    rw [add_assoc,add_right_inj,add_comm (j.val:ZMod m)]
    exact eq_comm
  simp only [he,difference,mul_assoc]

theorem impulse_ac (k : ℕ) (h : ZMod m) (hh : h≠0) :
    (∑ u : ZMod m, impulse u k * impulse (u-h) k) = 0 := by
  refine sum_eq_zero fun u _ => ?_
  unfold impulse
  split_ifs with h₁ h₂ <;> simp
  have he : u=u-h := ZMod.val_injective m (h₁.trans h₂.symm)
  exact (hh (by exact (sub_right_inj.mp ((sub_zero u).trans he)).symm)).elim

end

/-! ## Packing signed letters -/
section
def single (a b c : ℤ) := ((a=1 ∨ a= -1) ∧ b=0 ∧ c=0) ∨
    (a=0 ∧ (b=1 ∨ b= -1) ∧ c=0) ∨ (a=0 ∧ b=0 ∧ c=1)

structure Signals (m : ℕ) [NeZero m] where
  a : ZMod m → ℤ
  b : ZMod m → ℤ
  c : ZMod m → ℤ
  one : ∀ i, single (a i) (b i) (c i)
  zero : ∀ h : ZMod m, h≠0 →
    ∑ i, (a i*a (i-h)+b i*b (i-h)+c i*c (i-h))=0

variable [NeZero m] {a b : Word n}

theorem band_slot (h : Pair a b) (h₁ : 2*n≤m) (h₂ : m≤2*n+1) (u : ZMod m) :
    single (band a 0 u) (band b n u) (impulse u (2*n)) := by
  have := u.val_lt
  unfold band impulse
  by_cases hu : u.val<n
  · rw [dite_eq_left (by omega),dite_eq_right (by omega),ite_eq_right (by omega)]
    exact Or.inl ⟨h.left _,rfl,rfl⟩
  by_cases hv : u.val<2*n
  · rw [dite_eq_right (by omega),dite_eq_left (by omega),ite_eq_right (by omega)]
    exact Or.inr (Or.inl ⟨rfl,h.right _,rfl⟩)
  rw [dite_eq_right (by omega),dite_eq_right (by omega),ite_eq_left (by omega)]
  exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)

def toSignals (h : Pair a b) (h₁ : 2*n≤m) (h₂ : m≤2*n+1) : Signals m where
  a := band a 0
  b := band b n
  c := fun u => impulse u (2*n)
  one := band_slot h h₁ h₂
  zero := by
    intro u hu
    rw [sum_add_distrib,sum_add_distrib,band_ac a (by omega),band_ac b (by omega),h.test,
      impulse_ac _ u hu]
    simp [difference,Ne.symm hu]

abbrev Hue := Bool × Bool

structure Values where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def inner (f g : Values) := f.a*g.a+f.b*g.b+f.c*g.c+f.d*g.d

def value (u : Atlas.Atom Hue) : Values :=
  ⟨if u.col=(false,false) then u.s else 0, if u.col=(false,true) then u.s else 0,
    if u.col=(true,false) then u.s else 0,if u.col=(true,true) then u.s else 0⟩

theorem coord_dot (u v : Atlas.Atom Hue) : Atlas.dot u v=inner (value u) (value v) := by
  rcases u with ⟨⟨a,b⟩,s,_⟩; rcases v with ⟨⟨c,d⟩,t,_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [value,inner,Atlas.dot]

def first (S : Signals m) (u : ZMod m) : Values := ⟨S.a u,S.b u,S.c u,0⟩
def last (S : Signals m) (u : ZMod m) : Values := ⟨S.b u,-S.a u,0,S.c u⟩

theorem first_atom (S : Signals m) (u : ZMod m) : ∃ v, value v=first S u := by
  rcases S.one u with ⟨h,hb,hc⟩|⟨ha,h,hc⟩|⟨ha,hb,hc⟩
  · exact ⟨⟨(false,false),_,h⟩,by simp [value,first,hb,hc]⟩
  · exact ⟨⟨(false,true),_,h⟩,by simp [value,first,ha,hc]⟩
  exact ⟨⟨(true,false),1,Or.inl rfl⟩,by simp [value,first,ha,hb,hc]⟩

theorem last_atom (S : Signals m) (u : ZMod m) : ∃ v, value v=last S u := by
  rcases S.one u with ⟨h,hb,hc⟩|⟨ha,h,hc⟩|⟨ha,hb,hc⟩
  · have hs : -S.a u=1 ∨ -S.a u= -1 := by rcases h with ha|ha <;> simp [ha]
    exact ⟨⟨(false,true),_,hs⟩,by simp [value,last,hb,hc]⟩
  · exact ⟨⟨(false,false),_,h⟩,by simp [value,last,ha,hc]⟩
  exact ⟨⟨(true,true),1,Or.inl rfl⟩,by simp [value,last,ha,hb,hc]⟩

end

/-! ## Two sets of orthogonal shifts -/
section
open Atlas (Code Available Atom)
variable [NeZero m] (S : Signals m)

def family (i : ZMod m × Bool) (x : ZMod m) :=
  if i.2 then last S (i.1-x) else first S (x-i.1)

theorem right_cross (i j : ZMod m) :
    ∑ x, inner (first S (x-i)) (last S (j-x))=0 := by
  let f (x : ZMod m) := S.a (x-i)*S.b (j-x)
  let g (x : ZMod m) := S.b (x-i)*S.a (j-x)
  have he (x : ZMod m) : inner (first S (x-i)) (last S (j-x))=f x-g x := by
    unfold f g first last inner
    simp;ring
  simp only [he,sum_sub_distrib]
  apply sub_eq_zero.mpr
  apply Fintype.sum_equiv (Equiv.subLeft (i+j))
  intro x
  simp only [f,g,Equiv.subLeft_apply]
  rw [show i+j-x-i=j-x by abel,show j-(i+j-x)=x-i by abel,mul_comm]

theorem first_ortho (i j : ZMod m) (h : i≠j) :
    ∑ x, inner (first S (x-i)) (first S (x-j))=0 := by
  refine Eq.trans ?_ (S.zero (j-i) (sub_ne_zero.mpr (Ne.symm h)))
  apply Fintype.sum_equiv (Equiv.subRight i)
  intro x
  simp [inner,first,show x-i-(j-i)=x-j by abel]

theorem last_ortho (i j : ZMod m) (h : i≠j) :
    ∑ x, inner (last S (i-x)) (last S (j-x))=0 := by
  refine Eq.trans ?_ (S.zero (i-j) (sub_ne_zero.mpr h))
  apply Fintype.sum_equiv (Equiv.subLeft i)
  intro x
  simp [inner,last,show i-x-(i-j)=j-x by abel,add_comm]

include S in
theorem family_code :
    ∃ U : (ZMod m × Bool) → ZMod m → Atom Hue, Code U := by
  have he (i : ZMod m × Bool) (k : ZMod m) : ∃ v, value v=family S i k := by
    unfold family
    split
    · exact last_atom S _
    exact first_atom S _
  choose U hu using he
  refine ⟨U,?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  simp only [coord_dot,hu]
  cases a <;> cases b
  · exact first_ortho S i j (fun g => h (by rw [g]))
  · exact right_cross S i j
  · have hs (u v : Values) : inner u v=inner v u := by simp only [inner,mul_comm]
    exact (sum_congr rfl fun k _ => hs (family S (i,true) k) (family S (j,false) k)).trans (right_cross S j i)
  exact last_ortho S i j (fun g => h (by rw [g]))

theorem doubled_code (h : HasPair n) (h₁ : 2*n≤m) (h₂ : m≤2*n+1) (hr : r≤2*m) :
    Available Hue m r := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨U,hU⟩ := family_code (toSignals h h₁ h₂)
  obtain ⟨e⟩ : Nonempty (Fin r ↪ ZMod m × Bool) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,Fintype.card_prod,ZMod.card,Fintype.card_bool,mul_comm]
      exact hr)
  let g : Fin m ≃ ZMod m := Fintype.equivOfCardEq (by simp [ZMod.card])
  exact ⟨_,hU.relabel e g⟩

end

/-! ## An ordering of the square grid -/
section
variable [NeZero n]

def tour (u : Fin (n*n)) : ZMod n × ZMod n :=
  (u.val, (u.val : ZMod n) + (u.val/n:ℕ))

theorem tour_injective : Function.Injective (tour (n:=n)) := by
  intro u v h
  have h₁ : (u.val:ZMod n)=v.val := congrArg Prod.fst h
  have h₂ : (u.val:ZMod n)+(u.val/n:ℕ)=(v.val:ZMod n)+(v.val/n:ℕ) := congrArg Prod.snd h
  rw [h₁] at h₂
  have hu : u.val/n<n := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr u.isLt
  have hv : v.val/n<n := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr v.isLt
  have he := congrArg ZMod.val (add_left_cancel h₂)
  rw [ZMod.val_natCast_of_lt hu,ZMod.val_natCast_of_lt hv] at he
  have hh := congrArg ZMod.val h₁
  rw [ZMod.val_natCast,ZMod.val_natCast] at hh
  apply Fin.ext
  exact (Nat.mod_add_div u.val n).symm.trans (by rw [he,hh,Nat.mod_add_div])

def walk (n : ℕ) [NeZero n] : Fin (n*n) ≃ ZMod n × ZMod n :=
  Equiv.ofBijective tour ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨tour_injective,by simp [ZMod.card]⟩)

omit [NeZero n] in
theorem local_unique {u v : ℕ} (h : u≤v) (hd : v<u+n) (he : (u:ZMod n)=v) : u=v := by
  have hz : ((v-u:ℕ):ZMod n)=0 := by rw [Nat.cast_sub h,he,sub_self]
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hv
  omega

theorem step_unique {u v : Fin (n*n)} (h : u.val≤v.val) (hd : v.val+2≤u.val+n)
    (he : (walk n u).1=(walk n v).1 ∨ (walk n u).2=(walk n v).2) : u=v := by
  apply Fin.ext
  rcases he with he | he
  · exact local_unique h (by omega) (show (u.val:ZMod n)=v.val from he)
  have he' : ((u.val+u.val/n:ℕ):ZMod n)=((v.val+v.val/n:ℕ):ZMod n) := by
    rw [Nat.cast_add,Nat.cast_add];exact he
  have h₁ := Nat.div_le_div_right (c:=n) h
  have h₂ := Nat.div_le_div_right (c:=n) (show v.val≤u.val+n by omega)
  rw [Nat.add_div_right _ (NeZero.pos n)] at h₂
  have := local_unique (by omega) (by omega) he'
  omega

theorem close_unique {u v : Fin (n*n)} (hd : v.val+2≤u.val+n) (hd' : u.val+2≤v.val+n)
    (he : (walk n u).1=(walk n v).1 ∨ (walk n u).2=(walk n v).2) : u=v := by
  rcases le_total u.val v.val with h|h
  · exact step_unique h hd he
  exact (step_unique h hd' (he.imp Eq.symm Eq.symm)).symm

end

/-! ## Partition into matchings -/
section
open Atlas (Code Atom fiber dot)

structure GridCode (X I : Type) [Fintype X] where
  group : X × X → I
  words : I → X × X → Atom Hue
  matching : ∀ u v, group u=group v → u.1=v.1 ∨ u.2=v.2 → u=v
  across : fiber group words

abbrev Span (p k : ℕ) := Fin p ⊕ Fin k
abbrev Blocks (p k m : ℕ) := (Fin p × Fin (m+1)) ⊕ (Fin k × Fin m)

def label : Blocks p k m → Span p k
  | .inl x => .inl x.1
  | .inr x => .inr x.1

def index (h : p*(m+1)+k*m=n*n) : Blocks p k m ≃ Fin (n*n) :=
  ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv).trans (finCongr h)

theorem index_near (h : p*(m+1)+k*m=n*n) (u v : Blocks p k m) (he : label u=label v) :
    (index h v).val≤(index h u).val+m := by
  rcases u with ⟨i,u⟩|⟨i,u⟩ <;> rcases v with ⟨j,v⟩|⟨j,v⟩ <;>
    simp only [label,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at he <;> subst j
  · change v.val+(m+1)*i.val≤u.val+(m+1)*i.val+m
    omega
  change p*(m+1)+(v.val+m*i.val)≤p*(m+1)+(u.val+m*i.val)+m
  omega

def record (F : Span p k → Fin (m+1) → Atom D) (G : Span p k → Fin m → Atom D)
    (i : Span p k) : Blocks p k m → Atom D
  | .inl t => F i t.2
  | .inr t => G i t.2

theorem group_code {F : Span p k → Fin (m+1) → Atom D} {G : Span p k → Fin m → Atom D}
    (hF : Code F) (hG : Code G) : fiber label (record F G) := by
  intro i j h w
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,record,label,←sum_mul,hF i j h,hG i j h,
    zero_mul,sum_const_zero,add_zero]

theorem pull_fiber [Fintype X] [Fintype Y] [Fintype I] (e : Y ≃ X)
    {g : X → I} {C : I → X → Atom D} (h : fiber g C) :
    fiber (fun x => g (e x)) (fun i x => C i (e x)) :=
  fun i j he w => (e.sum_comp fun x => dot (C i x) (C j x)*w (g x)).trans (h i j he w)

theorem obtain_code [Fintype I] (h : HasPair t) (h₁ : 2*t≤m) (h₂ : m≤2*t+1)
    (hr : Fintype.card I≤2*m) (hm : 0<m) :
    ∃ B : I → Fin m → Atom Hue, Code B := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨B,hB⟩ := doubled_code h h₁ h₂ hr
  exact ⟨_,hB.relabel (Fintype.equivFin I).toEmbedding (Equiv.refl _)⟩

theorem by_groups [NeZero n] (h : p*(m+1)+k*m=n*n) (hm : m+2≤n)
    (ht : HasPair t) (he : m=2*t) (hp : 0<m) (hc : p+k≤2*m) :
    Nonempty (GridCode (ZMod n) (Span p k)) := by
  have hcard : Fintype.card (Span p k)≤2*m := by simpa [Span]
  obtain ⟨G,hG⟩ := obtain_code (I:=Span p k) ht he.ge (by omega) hcard hp
  obtain ⟨F,hF⟩ := obtain_code (I:=Span p k) (m:=m+1) ht (by omega) (by omega) (by omega) (by omega)
  let e := (index h).trans (walk n)
  refine ⟨⟨_,_,?_,pull_fiber e.symm (group_code hF hG)⟩⟩
  intro u v huv hv
  obtain ⟨a,rfl⟩ := e.surjective u
  obtain ⟨b,rfl⟩ := e.surjective v
  simp only [Equiv.symm_apply_apply] at huv
  have h₁ := index_near h a b huv
  have h₂ := index_near h b a huv.symm
  have hh : index h a=index h b := close_unique (by omega) (by omega) hv
  exact congrArg e ((index h).injective hh)

end

/-! ## Choosing the number and sizes of groups -/
section
open Atlas (Code Atom dot)

def Gridded (X : Type) [Fintype X] : Prop := ∃ I : Type, Nonempty (GridCode X I)

theorem latin [NeZero n] (ht : HasPair t) (h₁ : 2*t≤n) (h₂ : n≤2*t+1) :
    Gridded (ZMod n) := by
  obtain ⟨B,hB⟩ := obtain_code (I:=ZMod n) ht h₁ h₂ (by rw [ZMod.card];omega) (NeZero.pos n)
  let e := Fintype.equivFinOfCardEq (ZMod.card n)
  let C := fun i x => B i (e x)
  have hc : Code C := hB.relabel (Function.Embedding.refl _) e
  refine ⟨ZMod n,⟨⟨fun x => x.1+x.2, fun i x => C i x.1, ?_, ?_⟩⟩⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ hv (h|h)
    · change a=c at h
      subst c
      exact Prod.ext rfl (add_left_cancel hv)
    change b=d at h
    subst d
    exact Prod.ext (add_right_cancel hv) rfl
  intro i j h w
  rw [Fintype.sum_prod_type]
  have hw (a : ZMod n) : (∑ b, w (a+b)) = ∑ b, w b := Equiv.sum_comp (Equiv.addLeft a) w
  simp only [← mul_sum,hw,←sum_mul,hc _ _ h,zero_mul]

theorem fill [NeZero n] (ht : HasPair t) (he : m=2*t) (hp : 0<m)
    (hu : m≤n) (hc : n*n<(2*m+1)*m) :
    Gridded (ZMod n) := by
  by_cases hn : n≤m+1
  · exact latin ht (by omega) (by omega)
  let p := n*n%m
  let r := n*n/m
  have hr : r≤2*m := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).2 hc)
  have hr' : m≤r := (Nat.le_div_iff_mul_le hp).2 (Nat.mul_le_mul hu hu)
  have hpt : p<m := Nat.mod_lt _ hp
  have heq : p*(m+1)+(r-p)*m=n*n := by
    calc
      _ = (r-p+p)*m+p := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega)];exact Nat.div_add_mod' _ _
  exact ⟨_,by_groups heq (by omega) ht he hp (by omega)⟩

end

/-! ## Covering every half-order from 32 -/
section
theorem scale (hn : 32≤n) :
    ∃ k : ℕ, 32*2^k≤n ∧ n<64*2^k := by
  let k := Nat.log 2 n-5
  have h : 5≤Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have e : Nat.log 2 n=5+k := by unfold k;omega
  have h₁ := Nat.pow_log_le_self 2 (show n≠0 by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  rw [e,pow_add] at h₁
  rw [pow_succ',e,pow_add,←mul_assoc] at h₂
  exact ⟨k,h₁,h₂⟩

theorem from32 [NeZero n] (hn : 32≤n) : Gridded (ZMod n) := by
  obtain ⟨k,h₁,h₂⟩ := scale hn
  have hp : 0<2^k := by positivity
  by_cases ha : n<40*2^k
  · have ht := Nat.mul_self_lt_mul_self ha
    apply fill (m:=32*2^k) (one.times (k+4)) (by rw [pow_add];ring) (by omega) h₁
    nlinarith
  by_cases hb : n<52*2^k
  · have ht := Nat.mul_self_lt_mul_self hb
    apply fill (m:=40*2^k) (ten.times (k+1)) (by rw [pow_add];ring) (by omega) (by omega)
    nlinarith
  have ht := Nat.mul_self_lt_mul_self h₂
  apply fill (m:=52*2^k) (twentysix.times k) (by ring) (by omega) (by omega)
  nlinarith

end

/-! ## Four order-two masks -/
section
open Atlas (Atom dot)

def mask (x : Hue) (a b : Bool) : ℤ :=
  if ((a && b) ^^ (a && x.1) ^^ (b && x.2)) then -1 else 1

theorem mask_dot (x y : Hue) :
    ∑ a, ∑ b, mask x a b * mask y a b = if x=y then 4 else 0 := by
  simp only [Fintype.sum_bool]
  revert x y
  decide +kernel

theorem mask_x (x : Hue) (a c : Bool) (h : a≠c) :
    ∑ b, mask x a b * mask x c b=0 := by
  simp only [Fintype.sum_bool]
  revert x a c
  decide +kernel

theorem mask_y (x : Hue) (b c : Bool) (h : b≠c) :
    ∑ a, mask x a b * mask x a c=0 := by
  simp only [Fintype.sum_bool]
  revert x b c
  decide +kernel

def block (u : Atom Hue) (a b : Bool) := u.s*mask u.col a b

abbrev IsBitSign (x : ℤ) := x=1 ∨ x= -1

theorem IsBitSign.mul {x y : ℤ} (hx : IsBitSign x) (hy : IsBitSign y) :
    IsBitSign (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

theorem block_unit (u : Atom Hue) (a b : Bool) : IsBitSign (block u a b) := by
  unfold block mask
  apply IsBitSign.mul u.unit
  split <;> decide

theorem block_dot (u v : Atom Hue) :
    ∑ a, ∑ b, block u a b * block v a b = 4*dot u v := by
  unfold block
  simp only [mul_mul_mul_comm u.s _ v.s,←mul_sum,mask_dot,dot]
  split <;> ring

theorem block_x (u : Atom Hue) (a c : Bool) (h : a≠c) :
    ∑ b, block u a b * block u c b=0 := by
  simp only [block,mul_mul_mul_comm u.s _ u.s,←mul_sum,mask_x _ _ _ h,mul_zero]

theorem block_y (u : Atom Hue) (b c : Bool) (h : b≠c) :
    ∑ a, block u a b * block u a c=0 := by
  simp only [block,mul_mul_mul_comm u.s _ u.s,←mul_sum,mask_y _ _ _ h,mul_zero]

end

/-! ## Pair symmetry and the plane product -/
section
open Atlas (Atom dot)
variable [Fintype X] (G : GridCode X I)

abbrev Side (X : Type) := X × Bool

def key (x y : Side X) := G.group (x.1,y.1)

def face (x y : Side X) (i : I) := block (G.words i (x.1,y.1)) x.2 y.2

def array (x y z u : Side X) := face G x y (key G z u)*face G z u (key G x y)

theorem signs_array (x y z u : Side X) : IsBitSign (array G x y z u) :=
  IsBitSign.mul (block_unit _ _ _) (block_unit _ _ _)

theorem symmetry (x y z u : Side X) : array G x y z u=array G z u x y := mul_comm _ _

def gram (x y x' y' : Side X) := ∑ z, ∑ u, array G x y z u * array G x' y' z u

theorem separate (f : Side X → Side X → ℤ) :
    ∑ z, ∑ u, f z u = ∑ q : X × X, ∑ a, ∑ b, f (q.1,a) (q.2,b) := by
  simp only [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

theorem corner (x y x' y' : Side X) (q : X × X) :
    ∑ a, ∑ b, array G x y (q.1,a) (q.2,b)*array G x' y' (q.1,a) (q.2,b) =
     4*(dot (G.words (key G x y) q) (G.words (key G x' y') q)*
         (face G x y (G.group q)*face G x' y' (G.group q))) := by
  let c := face G x y (G.group q)
  let d := face G x' y' (G.group q)
  let u := G.words (key G x y) q
  let v := G.words (key G x' y') q
  change ∑ a, ∑ b, c*block u a b*(d*block v a b) = 4*(dot u v*(c*d))
  simp only [mul_mul_mul_comm c _ d,←mul_sum,block_dot]
  ring

theorem formula (x y x' y' : Side X) : gram G x y x' y' =
    4*∑ q : X × X, dot (G.words (key G x y) q) (G.words (key G x' y') q)*
      (face G x y (G.group q)*face G x' y' (G.group q)) := by
  unfold gram
  rw [separate]
  simp only [corner,←mul_sum]

theorem off (x y x' y' : Side X) (h : key G x y≠key G x' y') :
    gram G x y x' y'=0 := by
  rw [formula, G.across _ _ h (fun i => face G x y i*face G x' y' i),mul_zero]

theorem on (x y x' y' : Side X) (h : key G x y=key G x' y') :
    gram G x y x' y'=4*∑ q, face G x y (G.group q)*face G x' y' (G.group q) := by
  simp only [formula,h,Atlas.dot_self,one_mul]

end

/-! ## All four directions -/
section
structure Orthogonal [Fintype X] (H : X → X → X → X → ℤ) : Prop where
  sign : ∀ i j k l, IsBitSign (H i j k l)
  rows : ∀ a b, a≠b → ∑ j, ∑ k, ∑ l, H a j k l * H b j k l = 0
  cols : ∀ a b, a≠b → ∑ i, ∑ k, ∑ l, H i a k l * H i b k l = 0
  deep : ∀ a b, a≠b → ∑ i, ∑ j, ∑ l, H i j a l * H i j b l = 0
  last : ∀ a b, a≠b → ∑ i, ∑ j, ∑ k, H i j k a * H i j k b = 0

variable [Fintype X] (G : GridCode X I)

theorem rows (x x' : Side X) (h : x≠x') : ∑ y, gram G x y x' y=0 := by
  rcases x with ⟨i,a⟩
  rcases x' with ⟨j,b⟩
  by_cases he : i=j
  · subst j
    have hab : a≠b := fun e => h (by rw [e])
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun j _ => ?_
    have h₁ (c : Bool) : key G (i,a) (j,c)=key G (i,b) (j,c) := rfl
    simp only [on G _ _ _ _ (h₁ _),←mul_sum]
    rw [sum_comm]
    simp only [face,block_x _ _ _ hab,sum_const_zero,mul_zero]
  refine sum_eq_zero fun y _ => off G _ _ _ _ fun e => he ?_
  exact congrArg Prod.fst (G.matching (i,y.1) (j,y.1) e (.inr rfl))

theorem cols (x x' : Side X) (h : x≠x') : ∑ y, gram G y x y x'=0 := by
  rcases x with ⟨i,a⟩
  rcases x' with ⟨j,b⟩
  by_cases he : i=j
  · subst j
    have hab : a≠b := fun e => h (by rw [e])
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun j _ => ?_
    have h₁ (c : Bool) : key G (j,c) (i,a)=key G (j,c) (i,b) := rfl
    simp only [on G _ _ _ _ (h₁ _),←mul_sum]
    rw [sum_comm]
    simp only [face,block_y _ _ _ hab,sum_const_zero,mul_zero]
  refine sum_eq_zero fun y _ => off G _ _ _ _ fun e => he ?_
  exact congrArg Prod.snd (G.matching (y.1,i) (y.1,j) e (.inl rfl))

theorem rotate_sum (f : X → X → X → ℤ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem construct : Orthogonal (array G) := by
  refine ⟨signs_array G,rows G,cols G,?_,?_⟩
  · intro a b h
    rw [rotate_sum]
    refine Eq.trans ?_ (rows G _ _ h)
    unfold gram
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [symmetry G j k a i,symmetry G j k b i]
  intro a b h
  rw [rotate_sum]
  refine Eq.trans ?_ (cols G _ _ h)
  unfold gram
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [symmetry G j k i a,symmetry G j k i b]

end

/-! ## Returning to the section condition -/
section
open ProjectiveCube

theorem thrice [Fintype X] [Fintype Y] (e : Y ≃ X) (f : X → X → X → ℤ) :
    ∑ i, ∑ j, ∑ k, f (e i) (e j) (e k) = ∑ i, ∑ j, ∑ k, f i j k := by
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  exact e.sum_comp _

theorem Orthogonal.cast [Fintype X] [Fintype Y] {H : X → X → X → X → ℤ}
    (h : Orthogonal H) (e : Y ≃ X) : Orthogonal (fun i j k l => H (e i) (e j) (e k) (e l)) := by
  refine ⟨fun _ _ _ _ => h.sign _ _ _ _,?_,?_,?_,?_⟩ <;> intro i j hij
  · exact Eq.trans (thrice e (fun x y z => H (e i) x y z * H (e j) x y z)) (h.rows _ _ (e.injective.ne hij))
  · exact Eq.trans (thrice e (fun x y z => H x (e i) y z * H x (e j) y z)) (h.cols _ _ (e.injective.ne hij))
  · exact Eq.trans (thrice e (fun x y z => H x y (e i) z * H x y (e j) z)) (h.deep _ _ (e.injective.ne hij))
  · exact Eq.trans (thrice e (fun x y z => H x y z (e i) * H x y z (e j))) (h.last _ _ (e.injective.ne hij))

private theorem split_grid (f : Grid n (k+1) → ℤ) :
    (∑ x, f x) = ∑ a, ∑ x : Grid n k, f (Fin.cons a x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Fin n)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem grid_three (f : Grid n 3 → ℤ) :
    (∑ x, f x) = ∑ a, ∑ b, ∑ c, f (Fin.cons a (Fin.cons b (Fin.cons c (fun i : Fin 0 => i.elim0)))) := by
  simp only [split_grid]
  simp
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  congr 4

theorem four {H : Fin n → Fin n → Fin n → Fin n → ℤ} (h : Orthogonal H) :
    HasHypercube n 4 := by
  let f (x : Grid n 4) := H (x 0) (x (Fin.succ 0)) (x (Fin.succ (Fin.succ 0)))
    (x (Fin.succ (Fin.succ (Fin.succ 0))))
  refine ⟨f, fun x => h.sign _ _ _ _, ?_⟩
  intro i a b hab
  rw [grid_three]
  cases i using Fin.cases with
  | zero => simpa only [f,Fin.insertNth_zero',Fin.cons_zero,Fin.cons_succ] using h.rows a b hab
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      simpa only [f,Fin.insertNth_succ_cons,Fin.insertNth_zero',Fin.cons_zero,Fin.cons_succ] using h.cols a b hab
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        simpa only [f,Fin.insertNth_succ_cons,Fin.insertNth_zero',Fin.cons_zero,Fin.cons_succ] using h.deep a b hab
      | succ i =>
        have h0 : i=0 := Subsingleton.elim _ _
        subst i
        simpa only [f,Fin.insertNth_succ_cons,Fin.insertNth_zero',Fin.cons_zero,Fin.cons_succ] using h.last a b hab

theorem from_grid [NeZero n] (h : Gridded (ZMod n)) : HasHypercube (2*n) 4 := by
  obtain ⟨I,⟨G⟩⟩ := h
  let e : Fin (2*n) ≃ Side (ZMod n) := Fintype.equivOfCardEq (by simp [Side,ZMod.card,mul_comm])
  exact four ((construct G).cast e)

end

/-! ## A cyclic construction for the remaining small inputs -/
section
open Atlas (Code Atom dot)
open ProjectiveCube (HasHypercube)

theorem cyclic_grid [NeZero n] {C : Fin n → Fin n → Atom Hue} (hc : Code C) :
    Gridded (Fin n) := by
  refine ⟨Fin n,⟨⟨fun x => x.1+x.2, fun i x => C i x.1, ?_, ?_⟩⟩⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ hv (h|h)
    · change a=c at h
      subst c
      exact Prod.ext rfl (add_left_cancel hv)
    change b=d at h
    subst d
    exact Prod.ext (add_right_cancel hv) rfl
  intro i j h w
  rw [Fintype.sum_prod_type]
  have hw (a : Fin n) : (∑ b, w (a+b)) = ∑ b, w b := Equiv.sum_comp (Equiv.addLeft a) w
  simp only [← mul_sum,hw,←sum_mul,hc _ _ h,zero_mul]


def entry (p q r x : ℕ) : Atom Hue :=
  ⟨(p.testBit x,q.testBit x), if r.testBit x then -1 else 1,by split <;> decide⟩

def cyclic (n p q r h : ℕ) := ∑ x : Fin n,
  dot (entry p q r ((x.val+h)%n)) (entry p q r x.val)

theorem usedot (p q r a b : ℕ) :
    dot (entry p q r a) (entry p q r b) =
      if (p.testBit a,q.testBit a)=(p.testBit b,q.testBit b) then
        (if r.testBit a then (-1:ℤ) else 1)*(if r.testBit b then (-1:ℤ) else 1) else 0 := by
  simp only [dot,entry]
  congr 1

def integer_test (n p q r h : ℕ) := ∑ i : Fin n, let a := (i.val+h)%n
  if (p.testBit a,q.testBit a)=(p.testBit i.val,q.testBit i.val) then
    (if r.testBit a then (-1:ℤ) else 1)*(if r.testBit i.val then (-1:ℤ) else 1) else 0

theorem direct (n p q r : ℕ) [NeZero n]
    (ht : ∀ i : Fin n, i.val≠0 → integer_test n p q r i.val=0) :
    HasHypercube (2*n) 4 := by
  let C (i x : Fin n) := entry p q r (x+i).val
  have hc : Code C := by
    intro i j h
    let d := i-j
    have hh : d.val≠0 := fun e => h (sub_eq_zero.mp (Fin.ext e))
    have hj : ∀ x : Fin n, x+j+d=x+i := by intro x; unfold d;abel
    have hel : (∑ x : Fin n, dot (C i x) (C j x))=cyclic n p q r d.val := by
      unfold cyclic
      apply Fintype.sum_equiv (Equiv.addRight j)
      intro x
      simp only [Equiv.coe_addRight,C,←Fin.val_add,hj]
    rw [hel]
    simpa only [integer_test,cyclic,usedot] using ht d hh
  obtain ⟨I,⟨G⟩⟩ := cyclic_grid hc
  let e : Fin (2*n) ≃ Side (Fin n) := Fintype.equivOfCardEq (by simp [Side,mul_comm])
  exact four ((construct G).cast e)

end

/-! ## Every even order -/
section
open ProjectiveCube

theorem finite_split (n : ℕ) (hn : 0<n) (hu : n<32) :
    n=1 ∨
    n=6 ∨
    n=7 ∨
    n=12 ∨
    n=13 ∨
    n=14 ∨
    n=15 ∨
    n=29 ∨
    n=30 ∨
    n=31 ∨
    (2≤n ∧ n*n<(2*2+1)*2) ∨
    (4≤n ∧ n*n<(2*4+1)*4) ∨
    (8≤n ∧ n*n<(2*8+1)*8) ∨
    (16≤n ∧ n*n<(2*16+1)*16) ∨
    (20≤n ∧ n*n<(2*20+1)*20) := by
  have ht : ∀ i : Fin 32, let n := i.val; 0<n →
    n=1 ∨
    n=6 ∨
    n=7 ∨
    n=12 ∨
    n=13 ∨
    n=14 ∨
    n=15 ∨
    n=29 ∨
    n=30 ∨
    n=31 ∨
    (2≤n ∧ n*n<(2*2+1)*2) ∨
    (4≤n ∧ n*n<(2*4+1)*4) ∨
    (8≤n ∧ n*n<(2*8+1)*8) ∨
    (16≤n ∧ n*n<(2*16+1)*16) ∨
    (20≤n ∧ n*n<(2*20+1)*20) := by decide +kernel
  exact ht ⟨n,hu⟩ hn

theorem from_small [NeZero n] (hu : n<32) : HasHypercube (2*n) 4 := by
  rcases finite_split n (NeZero.pos n) hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    ⟨h,u⟩|⟨h,u⟩|⟨h,u⟩|⟨h,u⟩|⟨h,u⟩
  · exact direct 1 0 0 0 (by decide +kernel)
  · exact direct 6 56 16 17 (by decide +kernel)
  · exact direct 7 112 39 6 (by decide +kernel)
  · exact direct 12 4032 715 142 (by decide +kernel)
  · exact direct 13 8064 3849 1546 (by decide +kernel)
  · exact direct 14 16256 5376 1541 (by decide +kernel)
  · exact direct 15 32512 7205 5638 (by decide +kernel)
  · exact direct 29 536838144 49549989 56463569 (by decide +kernel)
  · exact direct 30 1073709056 237283551 75152318 (by decide +kernel)
  · exact direct 31 2147418112 401891335 551895249 (by decide +kernel)
  · exact from_grid (fill one rfl (by decide) h u)
  · exact from_grid (fill (one.times 1) rfl (by decide) h u)
  · exact from_grid (fill (one.times 2) rfl (by decide) h u)
  · exact from_grid (fill (one.times 3) rfl (by decide) h u)
  · exact from_grid (fill ten rfl (by decide) h u)

theorem dimension_four (hn : 0<n) : HasHypercube (2*n) 4 := by
  have : NeZero n := ⟨hn.ne'⟩
  rcases lt_or_ge n 32 with hu|hu
  · exact from_small hu
  exact from_grid (from32 hu)

/-- Every positive even side, every dimension at least four.
Orthogonality is of parallel hyperplanes with the same coordinate fixed. -/
theorem every_even {v d : ℕ} (hv : 0<v) (h : Even v) (hd : 4≤d) :
    HasHypercube v d := by
  have : NeZero v := ⟨hv.ne'⟩
  induction d, hd using Nat.le_induction with
  | base =>
    obtain ⟨n,h⟩ := h
    rw [←two_mul] at h
    rw [h]
    exact dimension_four (by omega)
  | succ d hd ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨H,hH⟩ := ih
      exact ⟨grow H,hH.grow_one⟩

/-- A version with the entries and all the equations visible. -/
theorem explicit_sections {v d : ℕ} (hv : 0<v) (h : Even v) (hd : 3≤d) :
    ∃ H : (Fin (d+1) → Fin v) → ℤ, (∀ x, H x=1 ∨ H x= -1) ∧
    ∀ (i : Fin (d+1)) (a b : Fin v), a≠b →
      ∑ x : Fin d → Fin v, H (i.insertNth a x)*H (i.insertNth b x)=0 :=
  every_even hv h (d:=d+1) (by omega)

#print axioms every_even
#print axioms explicit_sections

end

/-! ## The converse -/
section
open ProjectiveCube

/-- Two distinct parallel slices have v^d entries, an even number. -/
theorem parity {v d : ℕ} (hv : 1<v) (h : HasHypercube v (d+1)) : Even v := by
  obtain ⟨H,hH⟩ := h
  let a : Fin v := ⟨0,by omega⟩
  let b : Fin v := ⟨1,hv⟩
  let i : Fin (d+1) := 0
  have he := hH.2 i a b (by intro h; have := congrArg Fin.val h; exact Nat.zero_ne_one this)
  have heven : (2:ℤ) ∣ ∑ x : Grid v d, (1-H (i.insertNth a x)*H (i.insertNth b x)) := by
    refine dvd_sum fun x _ => ?_
    rcases hH.1 (i.insertNth a x) with ha|ha <;> rcases hH.1 (i.insertNth b x) with hb|hb <;>
      rw [ha,hb] <;> decide
  rw [sum_sub_distrib,he,sub_zero,sum_const,card_univ,nsmul_eq_mul,mul_one] at heven
  have hp : (2:ℕ) ∣ v^d := by
    simpa [Grid,Fintype.card_fun] using (Int.natCast_dvd_natCast.mp heven)
  exact (Nat.even_pow.mp (even_iff_two_dvd.mpr hp)).1

theorem classification {v d : ℕ} (hv : 1<v) (hd : 4≤d) :
    HasHypercube v d ↔ Even v := by
  refine ⟨fun h => ?_,fun h => every_even (by omega) h hd⟩
  cases d with
  | zero => omega
  | succ d => exact parity hv h

#print axioms classification

end

end
end FourSpace
