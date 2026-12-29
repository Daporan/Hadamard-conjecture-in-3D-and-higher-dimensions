module

public import Hadamard.Frames

@[expose] public section

/-!
# Doubling and the half-interval construction for ordinary matrices
-/

section

/-! ## Auxiliary matrices for the doubling recursion -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

/-!
Harshit Verma, arXiv:2612.27940, Lemma 4.1.
Block identities for a family of sign matrices, indexed by a central symbol
and pairs of transposed symbols. We use these for the auxiliary matrix order.
-/
namespace Clifford

abbrev Matx (X : Type) := X → X → ℤ
abbrev Tag (D : Type) := Option (D × Bool)

def bar : Tag D → Tag D
  | none => none
  | some (d,b) => some (d,!b)

theorem twice (s : Tag D) : bar (bar s)=s := by
   rcases s with _ | ⟨i,b⟩ <;> simp [bar]

def raw [Fintype X] (A B : Matx X) (i j : X) := ∑ k, A i k*B k j
def pad [Fintype X] (i j : X) := if i=j then (Fintype.card X : ℤ) else 0
def blk (P : Bool → Bool → Matx X) : Matx (Bool × X) :=
  fun i j => P i.1 j.1 i.2 j.2

def base (i j : Bool) : ℤ := if i && j then -1 else 1
def twin (i j : Bool) : ℤ := if i || j then -1 else 1

def up (A : Matx X) := blk (fun i j => if i && j then -A else A)
def alt (A : Matx X) := blk (fun i j => if i || j then -A else A)
def extra (A B : Matx X) (b : Bool) :=
  blk (fun i j => if i=j then A else if i=b then B else -B)

def expand (T : Tag D → Matx X) (A B : Matx X) : Tag (Option D) → Matx (Bool × X)
  | none => up (T none)
  | some (some d,b) => up (T (some (d,b)))
  | some (none,b) => extra A B b

variable [Fintype X]

structure Relations (T : Tag D → Matx X) (A B : Matx X) : Prop where
  sign : ∀ s i j, unit (T s i j)
  signA : ∀ i j, unit (A i j)
  signB : ∀ i j, unit (B i j)
  tr : ∀ s i j, T (bar s) i j=T s j i
  trA : ∀ i j, A i j=A j i
  trB : ∀ i j, B i j=B j i
  normA : ∀ i j, raw A A i j=pad i j
  normB : ∀ i j, raw B B i j=pad i j
  antic : ∀ i j, raw A B i j= -raw B A i j
  negative : ∀ s i j, raw A (T s) i j= -raw (T s) A i j
  positive : ∀ s i j, raw B (T s) i j=raw (T s) B i j
  pair : ∀ s t i j, raw (T s) (T t) i j+raw (T t) (T s) i j =
    if bar s=t then 2*pad i j else 0

theorem raw_blk (P Q : Bool → Bool → Matx X) (i j : Bool) (x y : X) :
    raw (blk P) (blk Q) (i,x) (j,y) =
      raw (P i true) (Q true j) x y + raw (P i false) (Q false j) x y := by
   simp only [raw,blk,Fintype.sum_prod_type,Fintype.sum_bool]

theorem pad_blk (i j : Bool) (x y : X) :
    pad (i,x) (j,y) = if i=j then 2*pad x y else 0 := by
   by_cases h : i=j <;> by_cases k : x=y <;> simp [pad,h,k]

@[simp] theorem raw_neg (A B : Matx X) (x y : X) :
    raw (-A) B x y= -raw A B x y := by
  simp [raw,sum_neg_distrib]

@[simp] theorem neg_raw (A B : Matx X) (x y : X) :
    raw A (-B) x y= -raw A B x y := by
  simp [raw,sum_neg_distrib]

theorem init : Relations (D:=Empty) (fun _ => base) twin base := by
  constructor
  · intro s i j; unfold unit;cases i <;> cases j <;> decide
  · unfold unit;decide
  · unfold unit;decide
  · intro s i j;cases i <;>cases j <;> decide
  · decide
  · decide
  · intro i j;cases i <;> cases j <;> simp [pad,raw,twin]
  · intro i j;cases i <;> cases j <;> simp [pad,raw,base]
  · decide
  · intro s;decide
  · intro s;decide
  · rintro (_|⟨d,_⟩) (_|⟨e,_⟩) <;> try contradiction
    intro i j;cases i <;> cases j <;> norm_num [bar,pad,raw,base]

end Clifford

end
end Atlas.Bridge

end

section

/-! ## Reflected copies of the word on an odd cycle -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

namespace Clifford

abbrev OddRing (n : ℕ) := ZMod (2*n+1)
def signedIndex (u : Tag (Fin n)) : OddRing n :=
  match u with
  | none => 0
  | some (i,b) => if b then -((i.val:OddRing n)+1) else i.val+1

def degree (u : Tag (Fin n)) : ℕ :=
  match u with
  | none => 0
  | some (i,b) => if b then 2*n-i.val else i.val+1

theorem degree_lt (u : Tag (Fin n)) : degree u < 2*n+1 := by
   rcases u with _|⟨i,b⟩
   · simp [degree]
   cases b <;> simp [degree];omega

theorem index_cast (u : Tag (Fin n)) : (degree u : OddRing n) = signedIndex u := by
   rcases u with _|⟨i,b⟩
   · simp [degree,signedIndex]
   cases b
   · simp [degree,signedIndex]
   have hh : (2*n-i.val)+(i.val+1)=2*n+1 := by omega
   simp only [degree,signedIndex,ite_true]
   rw [eq_neg_iff_add_eq_zero]
   have he := congrArg (fun z : ℕ => (z:OddRing n)) hh
   simpa only [ZMod.natCast_self,OddRing,Nat.cast_add (2*n-i.val),Nat.cast_add i.val,Nat.cast_one]
     using he

theorem index_inj : Function.Injective (signedIndex (n:=n)) := by
   intro i j h
   rw [←index_cast,←index_cast] at h
   have hu := congrArg ZMod.val h
   rw [ZMod.val_natCast_of_lt (degree_lt i),ZMod.val_natCast_of_lt (degree_lt j)] at hu
   rcases i with _|⟨k,_|_⟩ <;> rcases j with _|⟨l,_|_⟩ <;>
     simp [degree] at hu ⊢ <;> omega

def oddEquiv (n : ℕ) : Tag (Fin n) ≃ OddRing n :=
  Equiv.ofBijective signedIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨index_inj,by simp [Tag,OddRing,ZMod.card];omega⟩)

theorem index_bar (u : Tag (Fin n)) : oddEquiv n (bar u)= -oddEquiv n u := by
  change signedIndex (bar u)= -signedIndex u
  rcases u with _ | ⟨i,_|_⟩ <;> simp [signedIndex,bar]

def half (A : Fin n → Atom D) : Tag (Fin n) → Atom (Tag D)
  | none => ⟨none,1,Or.inl rfl⟩
  | some (i,b) => (A i).map (fun c => some (c,b))

def whole (A : Fin n → Atom D) (x : OddRing n) := half A ((oddEquiv n).symm x)

theorem whole_bar (A : Fin n → Atom D) (x : OddRing n) :
    (whole A (-x)).col=bar (whole A x).col ∧ (whole A (-x)).s=(whole A x).s := by
  obtain ⟨u,rfl⟩ := (oddEquiv n).surjective x
  simp only [← index_bar,whole,Equiv.symm_apply_apply]
  rcases u with _ | ⟨i,b⟩ <;> exact ⟨rfl,rfl⟩

def exactWord (A : Fin n → Atom D) :=
    ∀ f : ℤ → ℤ, ∑ i, ∑ j, dot (A i) (A j)*f ((i.val:ℤ)-j.val)=(n:ℤ)*f 0

theorem half_dot (A : Fin n → Atom D) (i j : Fin n) (b c : Bool) :
    dot (half A (some (i,b))) (half A (some (j,c))) =
      if b=c then dot (A i) (A j) else 0 := by
   by_cases h : b=c <;> simp [dot,half,Atom.map,h]

end Clifford

end
end Atlas.Bridge

end

section

/-! ## Periodic autocorrelation on the two halves -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

namespace Clifford
variable {A : Fin n → Atom D}

theorem first_dot (A : Fin n → Atom D) (p : Fin n × Bool) :
    dot (half A none) (half A (some p))=0 := by
   simp [dot,half,Atom.map]

theorem last_dot (A : Fin n → Atom D) (p : Fin n × Bool) :
    dot (half A (some p)) (half A none)=0 := (dot_flip _ _).trans (first_dot A p)

theorem index_diff (i j : Fin n) (b : Bool) :
   oddEquiv n (some (i,b))-oddEquiv n (some (j,b))=
     if b then -(((i.val:ℤ)-j.val:ℤ):OddRing n) else (((i.val:ℤ)-j.val:ℤ):OddRing n) := by
   change signedIndex (some (i,b)) - signedIndex (some (j,b)) = _
   cases b <;> simp [signedIndex]; abel

theorem whole_test (h : exactWord A) (f : OddRing n → ℤ) :
    ∑ i, ∑ j, dot (whole A i) (whole A j)*f (i-j) = (2*(n:ℤ)+1)*f 0 := by
   rw [← (oddEquiv n).sum_comp]
   conv_lhs => arg 2;ext;rw [← (oddEquiv n).sum_comp]
   simp only [whole,Equiv.symm_apply_apply,Fintype.sum_option,first_dot,last_dot,
     dot_self,one_mul,zero_mul,sub_self,sum_const_zero,add_zero,zero_add]
   simp only [Fintype.sum_prod_type,Fintype.sum_bool,half_dot,↓reduceIte,
     Bool.true_eq_false,Bool.false_eq_true,zero_mul,index_diff,Finset.sum_add_distrib,sum_const_zero]
   have hh := h (fun i => f i)
   have hg := h (fun i => f (-i:OddRing n))
   simp only [Int.cast_zero,neg_zero] at hh hg
   rw [hh,hg];ring

theorem whole_zero (h : exactWord A) (a : OddRing n) (ha : a≠0) :
    ∑ i, dot (whole A i) (whole A (i-a))=0 := by
  have hw := whole_test h (fun i => if i=a then 1 else 0)
  have he (i j : OddRing n) : i-j=a ↔ j=i-a := by
    rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add, add_comm,eq_comm]
  simpa [he,Ne.symm ha] using hw

end Clifford

end
end Atlas.Bridge

end

section

/-! ## Anticommutators after one doubling -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

namespace Clifford
variable [Fintype X] {T : Tag D → Matx X} {A B : Matx X}

theorem old_pair (h : Relations T A B) (s t : Tag D) (i j : Bool) (x y : X) :
    raw (up (T s)) (up (T t)) (i,x) (j,y) + raw (up (T t)) (up (T s)) (i,x) (j,y) =
      if bar s=t then 2*pad (i,x) (j,y) else 0 := by
   have hp := h.pair s t x y
   cases i <;> cases j <;> simp [up,raw_blk,pad_blk] <;> split_ifs at * <;> omega

theorem mix_pair (h : Relations T A B) (s : Tag D) (b i j : Bool) (x y : X) :
    raw (up (T s)) (extra A B b) (i,x) (j,y) + raw (extra A B b) (up (T s)) (i,x) (j,y)=0 := by
   cases b <;> cases i <;> cases j <;>
     simp [up,extra,raw_blk,h.negative,h.positive] <;> ring

theorem new_pair (h : Relations T A B) (b c i j : Bool) (x y : X) :
    raw (extra A B b) (extra A B c) (i,x) (j,y)+raw (extra A B c) (extra A B b) (i,x) (j,y)=
      if (!b)=c then 2*pad (i,x) (j,y) else 0 := by
   cases b <;> cases c <;> cases i <;> cases j <;>
     simp [extra,raw_blk,h.antic,h.normA,h.normB,pad_blk] <;> ring

theorem grow_pair (h : Relations T A B) (s t : Tag (Option D)) (i j : Bool × X) :
    raw (expand T A B s) (expand T A B t) i j + raw (expand T A B t) (expand T A B s) i j =
      if bar s=t then 2*pad i j else 0 := by
   obtain ⟨i,x⟩ := i
   obtain ⟨j,y⟩ := j
   rcases s with _ | ⟨_|v,b⟩ <;> rcases t with _ | ⟨_|w,c⟩ <;>
     simp [expand,bar,old_pair h,mix_pair h,new_pair h]
   · rw [add_comm,mix_pair h]
   · rw [add_comm,mix_pair h]

end Clifford

end
end Atlas.Bridge

end

section

/-! ## Iterating the matrix recursion -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

namespace Clifford
variable [Fintype X] {T : Tag D → Matx X} {A B : Matx X}

theorem sign_grow (h : Relations T A B) (s : Tag (Option D)) (i j : Bool × X) :
    unit (expand T A B s i j) := by
   rcases s with _ | ⟨_|v,b⟩
   · simp only [expand,up,blk]
     split
     · rcases h.sign none i.2 j.2 with he|he <;> simp [unit,he]
     exact h.sign _ _ _
   · simp only [expand,extra,blk]
     split
     · exact h.signA _ _
     split
     · exact h.signB _ _
     rcases h.signB i.2 j.2 with he|he <;> simp [unit,he]
   simp only [expand,up,blk]
   split
   · rcases h.sign (some (v,b)) i.2 j.2 with he|he <;> simp [unit,he]
   exact h.sign _ _ _

omit [Fintype X] in
theorem sign_alt (s : ∀ i j, unit (A i j)) (i j : Bool × X) : unit (alt A i j) := by
  simp only [alt,blk];split
  · rcases s i.2 j.2 with he|he <;> simp [unit,he]
  exact s _ _

theorem tr_grow (h : Relations T A B) (s : Tag (Option D)) (i j : Bool × X) :
    expand T A B (bar s) i j=expand T A B s j i := by
   obtain ⟨i,x⟩ := i;obtain ⟨j,y⟩ := j
   rcases s with _ | ⟨_|v,b⟩
   · have hn := h.tr none x y
     simp only [bar] at hn
     cases i <;> cases j <;> simp [expand,up,blk,bar,hn]
   · cases b <;> cases i <;> cases j <;> simp [bar,expand,extra,blk,h.trA x y,h.trB x y]
   have hn := h.tr (some (v,b)) x y
   simp only [bar] at hn
   cases i <;> cases j <;> simp [expand,up,blk,bar,hn]

theorem grow (h : Relations T A B) : Relations (expand T A B) (alt B) (alt A) := by
   refine ⟨sign_grow h,sign_alt h.signB,sign_alt h.signA,tr_grow h,
     ?_,?_,?_,?_,?_,?_,?_,?_⟩
   · rintro ⟨i,x⟩ ⟨j,y⟩; cases i <;> cases j <;> simp [alt,blk,h.trB x y]
   · rintro ⟨i,x⟩ ⟨j,y⟩; cases i <;> cases j <;> simp [alt,blk,h.trA x y]
   · rintro ⟨i,x⟩ ⟨j,y⟩; cases i <;> cases j <;> simp [alt,raw_blk,h.normB,pad_blk] <;> ring
   · rintro ⟨i,x⟩ ⟨j,y⟩; cases i <;> cases j <;> simp [alt,raw_blk,h.normA,pad_blk] <;> ring
   · rintro ⟨i,x⟩ ⟨j,y⟩; cases i <;> cases j <;> simp [alt,raw_blk,h.antic]
   · rintro (_|⟨_|v,b⟩) ⟨i,x⟩ ⟨j,y⟩
     · cases i <;> cases j <;> simp [expand,alt,up,raw_blk,h.positive]
     · cases i <;> cases j <;> cases b <;> simp [expand,alt,extra,raw_blk,h.antic] <;> ring
     cases i <;> cases j <;> simp [expand,alt,up,raw_blk,h.positive]
   case refine_8 =>
     intro s t i j;have hp := grow_pair h s t i j
     by_cases hst : bar s=t
     · simp only [hst,↓reduceIte] at hp ⊢; exact hp
     simp only [hst,↓reduceIte] at hp ⊢; exact hp
   rintro (_|⟨_|v,b⟩) ⟨i,x⟩ ⟨j,y⟩
   · cases i <;> cases j <;> simp [expand,alt,up,raw_blk,h.negative]
   · cases i <;> cases j <;> cases b <;> simp [expand,alt,extra,raw_blk,h.antic] <;> ring
   cases i <;> cases j <;> simp [expand,alt,up,raw_blk,h.negative]

theorem create (n : ℕ) :
    ∃ (D X : Type) (_ : Fintype D) (_ : Fintype X),
    Fintype.card D=n ∧ Fintype.card X=2^(n+1) ∧
    ∃ (T : Tag D → Matx X) (A B : Matx X), Relations T A B := by
  induction n with
  | zero => exact ⟨Empty,Bool,inferInstance,inferInstance,by simp,by simp,_,_,_,init⟩
  | succ n ih =>
     obtain ⟨D,X,fd,fx,hd,hx,T,A,B,h⟩ := ih
     exact ⟨Option D,Bool × X,inferInstance,inferInstance,by simp [hd],
       by rw [Fintype.card_prod,Fintype.card_bool,hx,pow_succ' 2 (n+1)],_,_,_,grow h⟩

end Clifford

end
end Atlas.Bridge

end

section

/-! ## A symmetric block circulant -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

namespace Clifford

variable {T : Tag D → Matx X} {A B : Matx X} {v : Fin n → Atom D}

def entry (T : Tag D → Matx X) (v : Fin n → Atom D) (x : OddRing n) : Matx X :=
  fun i j => (whole v x).s * T (whole v x).col i j

def weave (T : Tag D → Matx X) (v : Fin n → Atom D) : Matx (OddRing n × X) :=
  fun a b => entry T v (a.1-b.1) a.2 b.2

variable [Fintype X]

theorem symmetric (h : Relations T A B) (v : Fin n → Atom D) (a b : OddRing n × X) :
    weave T v a b=weave T v b a := by
   unfold weave entry
   rw [show b.1-a.1 = -(a.1-b.1) by abel,(whole_bar _ _).1,(whole_bar _ _).2,h.tr]

theorem entry_raw (T : Tag D → Matx X) (v : Fin n → Atom D) (a b : OddRing n) (i j : X) :
    raw (entry T v a) (entry T v b) i j =
      (whole v a).s*(whole v b).s * raw (T (whole v a).col) (T (whole v b).col) i j := by
   unfold raw entry
   rw [mul_sum]
   exact sum_congr rfl fun _ _ => by ring

theorem entry_pair (h : Relations T A B) (v : Fin n → Atom D)
    (a b : OddRing n) (i j : X) :
    raw (entry T v a) (entry T v (-b)) i j + raw (entry T v (-b)) (entry T v a) i j =
     dot (whole v a) (whole v b) * (2*pad i j) := by
   simp only [entry_raw,(whole_bar v b).1,(whole_bar v b).2]
   rw [mul_comm (whole v b).s,←mul_add,h.pair]
   have he (s t : Tag D) : bar s=bar t ↔ s=t :=
     ⟨fun g => by simpa only [twice] using congrArg bar g,fun g => congrArg bar g⟩
   by_cases hm : (whole v a).col=(whole v b).col <;> simp [he,dot,hm]

theorem raw_sum (T : Tag D → Matx X) (v : Fin n → Atom D) (a b : OddRing n) (i j : X) :
    raw (weave T v) (weave T v) (a,i) (b,j) =
     ∑ k, raw (entry T v (a-k)) (entry T v (k-b)) i j := by
   simp only [raw,weave,Fintype.sum_prod_type]

theorem raw_twice (h : Relations T A B) (v : Fin n → Atom D)
    (a b : OddRing n) (i j : X) :
    2 * raw (weave T v) (weave T v) (a,i) (b,j) =
     (∑ k, dot (whole v k) (whole v (k-(a-b)))) * (2*pad i j) := by
   let f := fun k => raw (entry T v (a-k)) (entry T v (k-b)) i j
   let g := fun k => dot (whole v k) (whole v (k-(a-b)))
   have hh (k) : f k+f (a+b-k)=g (a-k)*(2*pad i j) := by
     unfold f g
     rw [show a-(a+b-k)=k-b by abel,show a+b-k-b=a-k by abel,
       show a-k-(a-b)=b-k by abel,show k-b= -(b-k) by abel]
     exact entry_pair h v _ _ _ _
   have hw := (Equiv.subLeft (a+b)).sum_comp f
   have ht := (Equiv.subLeft a).sum_comp g
   rw [raw_sum,two_mul]
   change (∑ k, f k)+(∑ k, f k)=(∑ k, g k)*_
   nth_rw 2 [← hw]
   rw [←ht,←sum_add_distrib,sum_mul]
   exact sum_congr rfl (fun k _ => hh k)

theorem frame (h : Relations T A B) (hv : exactWord v) : Frame (weave T v) := by
  have off (i j : OddRing n × X) (hne : i≠j) : raw (weave T v) (weave T v) i j=0 := by
    obtain ⟨a,i⟩ := i; obtain ⟨b,j⟩ := j
    have hh := raw_twice h v a b i j
    by_cases hw : i=j
    · have ha : a-b≠0 := sub_ne_zero.mpr fun g => hne (Prod.ext g hw)
      rw [whole_zero hv _ ha,zero_mul] at hh
      omega
    simp only [pad,hw,↓reduceIte,mul_zero] at hh
    omega
  refine ⟨fun _ _ => unit.mul (Atom.unit _) (h.sign _ _ _),?_,?_⟩
  · intro i j n
    simpa only [raw,symmetric h v j] using off i j n
  intro i j n
  simpa only [raw,symmetric h v i] using off i j n

end Clifford

end
end Atlas.Bridge

end

section

/-! ## The resulting family of matrix orders -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open Clifford

/-- Verma's Theorem 4.2, specialized to a perfect word on a half-interval.
    The extra factor is dyadic. This says nothing about removing all factors of two. -/
theorem Mat.inflate (h : Perfect n k) : Mat (2^(k+1)*(2*n+1)) := by
   obtain ⟨D,X,fd,fx,hd,hx,T,A,B,hT⟩ := create k
   obtain ⟨w,hw⟩ := h
   let f : Fin k ≃ D := Fintype.equivOfCardEq (by simp [hd])
   let v := fun i => (w i).map f
   have hv : exactWord v := by
     intro u
     simp only [v,map_dot f.injective]
     exact hw u
   exact ⟨OddRing n × X,inferInstance,by rw [Fintype.card_prod,hx,ZMod.card,mul_comm],
     _,frame hT hv⟩

theorem Mat.raise (h : Perfect n k) (hm : k+1≤m) : Mat (2^m*(2*n+1)) := by
   have hu := (Mat.pair.pow (m-(k+1))).mul (Mat.inflate h)
   rwa [← mul_assoc,←pow_add,Nat.sub_add_cancel hm] at hu

end
end Atlas.Bridge

end
