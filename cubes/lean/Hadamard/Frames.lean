module

public import Hadamard.Translations

@[expose] public section

/-!
# Rectangular sign arrays and ordinary Hadamard matrices
-/

section

/-! ## Comparisons for rectangular boxes -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

abbrev Box (X Y Z : Type) := X → Y → Z → ℤ

def turn (F : Box X Y Z) : Box Y Z X := fun j k i => F i j k

def unit (z : ℤ) := z=1 ∨ z= -1

theorem unit.mul {a b : ℤ} (ha : unit a) (hb : unit b) : unit (a*b) := by
  rcases ha with h|h <;> rcases hb with g|g <;> simp [unit,h,g]

theorem unit.sq {a : ℤ} (ha : unit a) : a*a=1 := by
  rcases ha with h|h <;> simp [h]

def ip [Fintype Y] [Fintype Z] (A B : Y → Z → ℤ) := ∑ y, ∑ z, A y z * B y z

def Rows [Fintype Y] [Fintype Z] (A : Box X Y Z) := ∀ i j, i ≠ j → ip (A i) (A j) = 0

def Sep [Fintype Y] [Fintype Z] (A : Box X Y Z) (B : Box D Y Z) :=
  ∀ i j, ip (A i) (B j) = 0

structure Good [Fintype X] [Fintype Y] [Fintype Z] (A : Box X Y Z) : Prop where
  sign : ∀ i j k, unit (A i j k)
  one : Rows A
  two : Rows (turn A)
  three : Rows (turn (turn A))

variable [Fintype X] [Fintype Y] [Fintype Z] {A : Box X Y Z}

theorem Good.next (h : Good A) : Good (turn A) :=
  ⟨fun i j k => h.sign k i j,h.two,h.three,h.one⟩

theorem Good.diag (h : Good A) (i : X) :
    ip (A i) (A i) = (Fintype.card Y : ℤ) * Fintype.card Z := by
  simp [ip,fun j k => (h.sign i j k).sq]

theorem Good.eval (h : Good A) (i j : X) :
    ip (A i) (A j) = if i=j then (Fintype.card Y : ℤ) * Fintype.card Z else 0 := by
  split
  · subst j; exact h.diag _
  · exact h.one _ _ ‹_›

theorem Good.pull [Fintype D] [Fintype E] [Fintype I] (h : Good A)
    (e : D ≃ X) (f : E ≃ Y) (g : I ≃ Z) :
    Good (fun i j k => A (e i) (f j) (g k)) := by
  refine ⟨fun i j k => h.sign _ _ _,fun i j n => ?_,fun i j n => ?_,fun i j n => ?_⟩
  · refine Eq.trans ?_ (h.one _ _ (e.injective.ne n))
    exact Fintype.sum_equiv f _ _ fun k => Fintype.sum_equiv g _ _ fun l => rfl
  · refine Eq.trans ?_ (h.two _ _ (f.injective.ne n))
    exact Fintype.sum_equiv g _ _ fun k => Fintype.sum_equiv e _ _ fun l => rfl
  · refine Eq.trans ?_ (h.three _ _ (g.injective.ne n))
    exact Fintype.sum_equiv e _ _ fun k => Fintype.sum_equiv f _ _ fun l => rfl

theorem fromCube {F : Arr X} (h : ProjectiveCube.HadamardCube F) : Good F := by
  refine ⟨h.1,h.2.1,fun i j n => ?_,h.2.2.2⟩
  refine Eq.trans sum_comm (h.2.2.1 i j n)

theorem Good.toCube {F : Arr X} (h : Good F) : ProjectiveCube.HadamardCube F := by
  refine ⟨h.sign,h.one,fun i j n => ?_,h.three⟩
  refine Eq.trans sum_comm (h.two i j n)

theorem ip.flip (A B : Y → Z → ℤ) : ip A B = ip B A := by
  simp [ip,mul_comm]

omit [Fintype X] in
theorem Sep.flip {B : Box D Y Z} (h : Sep A B) : Sep B A :=
  fun i j => (ip.flip _ _).trans (h j i)

variable {R S : Type}

def join (a : Box R R R) (b c d : Box S R R)
    (e f g : Box R S S) (h : Box S S S) : Box (R ⊕ S) (R ⊕ S) (R ⊕ S)
  | .inl i, .inl j, .inl k => a i j k
  | .inr i, .inl j, .inl k => b i j k
  | .inl i, .inr j, .inl k => c j k i
  | .inl i, .inl j, .inr k => d k i j
  | .inl i, .inr j, .inr k => e i j k
  | .inr i, .inl j, .inr k => f j k i
  | .inr i, .inr j, .inl k => g k i j
  | .inr i, .inr j, .inr k => h i j k

variable {a : Box R R R} {b c d : Box S R R} {e f g : Box R S S} {h : Box S S S}

theorem turn_join : turn (join a b c d e f g h)=join (turn a) c d b f g e (turn h) := by
  funext i j k; cases i <;> cases j <;> cases k <;> rfl

end
end Atlas.Bridge

end

section

/-! ## Products of boxes -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

def tensor (A : Box X Y Z) (B : Box D E I) : Box (X × D) (Y × E) (Z × I) :=
   fun x y z => A x.1 y.1 z.1 * B x.2 y.2 z.2

variable [Fintype Y] [Fintype Z] [Fintype E] [Fintype I] {A : Box X Y Z} {B : Box D E I}

theorem tensor_eval {C : Box J Y Z} {D' : Box K E I} (a : X × D) (b : J × K) :
    ip (tensor A B a) (tensor C D' b) = ip (A a.1) (C b.1) * ip (B a.2) (D' b.2) := by
  simp only [ip,Fintype.sum_prod_type,tensor]
  conv_lhs => arg 2; ext; rw [sum_comm]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

theorem Sep.tensor {C : Box J Y Z} {D' : Box K E I} (h : Sep A C) :
    Sep (tensor A B) (tensor C D') := by
  intro i j
  rw [tensor_eval,h _ _,zero_mul]

theorem Rows.tensor (a : Rows A) (b : Rows B) : Rows (tensor A B) := by
  intro i j hij
  rw [tensor_eval]
  by_cases h : i.1=j.1
  · rw [b _ _ (fun g => hij (Prod.ext h g)),mul_zero]
  rw [a _ _ h,zero_mul]

variable [Fintype X] [Fintype D]

theorem Good.tensor (a : Good A) (b : Good B) : Good (tensor A B) :=
   ⟨fun _ _ _ => (a.sign _ _ _).mul (b.sign _ _ _),
    a.one.tensor b.one,a.two.tensor b.two,a.three.tensor b.three⟩

structure Frame (M : X → X → ℤ) : Prop where
  sign : ∀ i j, unit (M i j)
  row : ∀ i j, i ≠ j → ∑ k, M i k*M j k=0
  col : ∀ i j, i ≠ j → ∑ k, M k i*M k j=0

variable {M : X → X → ℤ}

def strip (M : X → X → ℤ) (e : D → X × X) : Box D X X :=
  fun i j k => M j k * M (e i).1 j * M (e i).2 k

theorem Frame.block_good {e : D → X × X} (h : Frame M) (he : Function.Injective e) :
    Good (strip M e) := by
  refine ⟨fun _ _ _ => ((h.sign _ _).mul (h.sign _ _)).mul (h.sign _ _),
    fun i j n => ?_,fun i j n => ?_,fun i j n => ?_⟩
  · have hh (a b) : strip M e i a b * strip M e j a b =
        M (e i).1 a*M (e j).1 a * (M (e i).2 b*M (e j).2 b) := by
      unfold Bridge.strip
      nth_rw 1 [← one_mul (M (e i).1 a*M (e j).1 a * _),← (h.sign a b).sq]
      ring
    simp only [ip,hh,←mul_sum,←sum_mul]
    by_cases ham : (e i).1=(e j).1
    · rw [h.row _ _ (fun g => n (he (Prod.ext ham g))),mul_zero]
    rw [h.row _ _ ham,zero_mul]
  · unfold ip
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    have hh (b) : turn (strip M e) i b a * turn (strip M e) j b a =
        M (e a).1 i*M (e a).1 j * (M i b*M j b) := by
      unfold turn Bridge.strip
      nth_rw 1 [← one_mul (M (e a).1 i*M (e a).1 j * _),← (h.sign (e a).2 b).sq]
      ring
    simp only [hh,←mul_sum,h.row _ _ n,mul_zero]
  · refine sum_eq_zero fun a _ => ?_
    have hh (b) : turn (turn (strip M e)) i a b * turn (turn (strip M e)) j a b =
        M (e a).2 i*M (e a).2 j * (M b i*M b j) := by
      unfold turn Bridge.strip
      nth_rw 1 [← one_mul (M (e a).2 i*M (e a).2 j * _),← (h.sign (e a).1 b).sq]
      ring
    simp only [hh,←mul_sum,h.col _ _ n,mul_zero]

end
end Atlas.Bridge

end

section

/-! ## A rectangular array made from a square Hadamard matrix -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

def Mat (t : ℕ) := ∃ (X : Type) (_ : Fintype X), Fintype.card X=t ∧
  ∃ M : X → X → ℤ, Frame M

theorem Mat.unit : Mat 1 :=
  ⟨Unit,inferInstance,by simp,fun _ _ => 1,
   fun _ _ => Or.inl rfl,fun _ _ h => (h (Subsingleton.elim _ _)).elim,
   fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩

theorem Mat.pair : Mat 2 := by
   let f : Bool → Bool → ℤ := fun i j => if i && j then -1 else 1
   refine ⟨Bool,inferInstance,by simp,f,?_,?_,?_⟩
   · intro i j; unfold f; split <;> simp [Bridge.unit]
   · intro i j;cases i <;> cases j <;> decide
   intro i j;cases i <;> cases j <;> decide

theorem Mat.field (hp : Nat.Prime p) (hc : p%4=3) : Mat (p+1) := by
   let : Fact p.Prime := ⟨hp⟩
   let P := Cone.Finite.mat (F:=ZMod p)
   have h : Cone.Skew P := Cone.Finite.matrix (by rwa [ZMod.card])
   refine ⟨Option (ZMod p),inferInstance,by simp [ZMod.card],matrix P,m_sign h,m_ortho h,?_⟩
   have hv : Cone.Skew (fun i j => P j i) :=
     ⟨fun _ _ => h.antisymm _ _,h.diag,fun _ _ hij => h.sign _ _ hij.symm,h.conf.cols⟩
   intro i j n
   have hu (x y) : matrix P x y = matrix (fun i j => P j i) y x := by
     by_cases h : x=y
     · simp [matrix,h]
     simp [matrix,h,Ne.symm h]
   simp only [hu]
   exact m_ortho hv i j n

theorem Frame.prod [Fintype X] [Fintype Y] {H : X → X → ℤ} {M : Y → Y → ℤ}
    (h : Frame H) (g : Frame M) : Frame (fun i j : X × Y => H i.1 j.1 * M i.2 j.2) := by
  refine ⟨fun _ _ => (h.sign _ _).mul (g.sign _ _),?_,?_⟩
  · intro i j n
    have hc (x y) : H i.1 x * M i.2 y * (H j.1 x * M j.2 y) =
        H i.1 x * H j.1 x * (M i.2 y * M j.2 y) := by ring
    simp only [Fintype.sum_prod_type,hc,← mul_sum,← sum_mul]
    by_cases hw : i.1=j.1
    · rw [g.row _ _ (fun v => n (Prod.ext hw v)),mul_zero]
    rw [h.row _ _ hw,zero_mul]
  intro i j n
  have hc (x y) : H x i.1 * M y i.2 * (H x j.1 * M y j.2) =
      H x i.1 * H x j.1 * (M y i.2 * M y j.2) := by ring
  simp only [Fintype.sum_prod_type,hc,← mul_sum,← sum_mul]
  by_cases hw : i.1=j.1
  · rw [g.col _ _ (fun v => n (Prod.ext hw v)),mul_zero]
  rw [h.col _ _ hw,zero_mul]

theorem Mat.mul (h : Mat m) (g : Mat n) : Mat (m*n) := by
  obtain ⟨X,hx,rfl,H,hH⟩ := h
  obtain ⟨Y,hy,rfl,M,hM⟩ := g
  exact ⟨X × Y,inferInstance,Fintype.card_prod _ _,_,hH.prod hM⟩

theorem Mat.pow (h : Mat m) (k : ℕ) : Mat (m^k) := by
  induction k with
  | zero => rw [pow_zero];exact unit
  | succ k ih => rw [pow_succ];exact ih.mul h

end
end Atlas.Bridge

end

section

/-! ## The two Paley constructions -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

namespace Sym
open Cone.Finite
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def pal : Option F → Option F → ℤ
 | none, none => 0
 | none, some _ => 1
 | some _, none => 1
 | some x, some y => quadraticChar F (x-y)

theorem conf (h : Fintype.card F%4=1) :
    Cone.Conference (pal (F:=F)) ∧ ∀ x y, pal x y = pal (F:=F) y x := by
   have hc : ringChar F≠2 := fun hh => by
     have := FiniteField.even_card_of_char_two hh
     omega
   have hu : quadraticChar F (-1)=1 := (quadraticChar_one_iff_isSquare (by simp)).mpr
      (by rw [FiniteField.isSquare_neg_one_iff];omega)
   have symm (i j : Option F) : pal i j=pal j i := by
     cases i <;> cases j <;> try rfl
     rename_i x y
     rw [pal,pal,show x-y= -1*(y-x) by ring,map_mul,hu,one_mul]
   have rows (i j : Option F) (hij : i≠j) : ∑ k, pal i k * pal j k = 0 := by
     rw [Fintype.sum_option]
     cases i <;> cases j
     · contradiction
     · simp only [pal,one_mul,char_line hc,zero_mul,zero_add]
     · simp only [pal,mul_one,char_line hc,mul_zero,zero_add]
     rename_i x y
     have xy : x≠y := fun e => hij (congrArg some e)
     simp only [pal,char_pair hc xy]
     decide
   refine ⟨⟨?_,?_,rows,?_⟩,symm⟩
   · intro i
     cases i <;> simp [pal]
   · intro i j hij
     cases i <;> cases j
     · contradiction
     · exact Or.inl rfl
     · exact Or.inl rfl
     exact quadraticChar_dichotomy (sub_ne_zero.mpr (fun e => hij (congrArg some e)))
   intro i j hij
   simp_rw [fun k => symm k i,fun k => symm k j]
   exact rows i j hij

def entry (a b : Bool) (x y : ℤ) := if a then (if b then -x-y else x-y)
   else if b then x-y else x+y

def build (M : X → X → ℤ) (i j : X × Bool) :=
  entry i.2 j.2 (M i.1 j.1) (if i.1=j.1 then 1 else 0)

theorem atom (a b : Bool) (x y u v : ℤ) :
    ∑ c, entry a c x y * entry b c u v =
       if a=b then 2*(x*u+y*v)
       else if a then 2*(x*v-y*u) else 2*(y*u-x*v) := by
   cases a <;> cases b <;> simp [entry] <;> ring

theorem form [Fintype X] {M : X → X → ℤ} (h : Cone.Conference M)
    (hs : ∀ i j, M i j=M j i) : Frame (build M) := by
   have symm (i j : X × Bool) : build M i j=build M j i := by
     unfold build
     rw [hs i.1 j.1,eq_comm (a:=i.1)]
     cases i.2 <;> cases j.2 <;> rfl
   have rows (i j : X × Bool) (hij : i≠j) : ∑ k, build M i k*build M j k=0 := by
     rcases i with ⟨x,a⟩
     rcases j with ⟨y,b⟩
     rw [Fintype.sum_prod_type]
     change ∑ k, ∑ c, entry a c (M x k) (if x=k then 1 else 0)*entry b c (M y k) (if y=k then 1 else 0)=0
     simp_rw [atom]
     by_cases e : a=b
     · have hxy : x≠y := fun f => hij (Prod.ext f e)
       simp [e,←mul_sum,sum_add_distrib,h.rows _ _ hxy,hxy]
     cases a <;> simp [e,←mul_sum,sum_sub_distrib,ite_mul,mul_ite,hs x y]
   refine ⟨?_,rows,?_⟩
   · rintro ⟨i,a⟩ ⟨j,b⟩
     by_cases e : i=j
     · cases a <;> cases b <;> simp [unit,build,e,h.diag,entry]
     rcases h.sign i j e with he|he <;> cases a <;> cases b <;> simp [unit,build,e,he,entry]
   intro i j hij
   simp_rw [fun k => symm k i,fun k => symm k j]
   exact rows i j hij
end Sym

theorem Mat.twice (hp : Nat.Prime p) (hc : p%4=1) : Mat (2*(p+1)) := by
   let : Fact p.Prime := ⟨hp⟩
   obtain ⟨h,hs⟩ := Sym.conf (F:=ZMod p) (by rwa [ZMod.card])
   exact ⟨Option (ZMod p) × Bool,inferInstance,by simp [ZMod.card,mul_comm],_,Sym.form h hs⟩

end
end Atlas.Bridge

end
