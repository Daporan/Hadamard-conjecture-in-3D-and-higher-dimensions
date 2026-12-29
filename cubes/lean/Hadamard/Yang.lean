module

public import Hadamard.Words

@[expose] public section

/-!
# Four-direction words by multiplication of complementary sequences
-/

section

/-! ## Integer pairs for the four directions -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

abbrev Vec := ℤ × ℤ
abbrev Data (X : Type) := X → ℤ × Vec

def sign (x : ℤ) := x=1 ∨ x= -1
def good (v : Vec) := sign v.1 ∧ sign v.2
def inner (u v : Vec) := u.1*v.1 + u.2*v.2
def diag (p q : ℤ) (u : Vec) : Vec := (p*u.1,q*u.2)
def rot (u : Vec) : Vec := (u.2,-u.1)
def rev (f : ℤ → ℤ) (i : ℤ) := f (-i)

theorem sign.mul {x y : ℤ} (h : sign x) (g : sign y) : sign (x*y) := by
   rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> norm_num [sign]
theorem sign.neg {x : ℤ} (h : sign x) : sign (-x) := by
   rcases h with rfl|rfl <;> norm_num [sign]

theorem good.diag {u : Vec} (h : good u) {p q : ℤ} (hp : sign p) (hq : sign q) :
    good (diag p q u) := ⟨hp.mul h.1,hq.mul h.2⟩
theorem good.rot {u : Vec} (h : good u) : good (rot u) := ⟨h.2,h.1.neg⟩

def code (b : Bool) (x : Vec) (hx : good x) : Atom (Bool × Bool) :=
   ⟨(b,decide (x.1=x.2)),x.1,hx.1⟩

theorem code_dot (b d : Bool) (x y : Vec) (hx : good x) (hy : good y) :
    2*dot (code b x hx) (code d y hy) = if b=d then inner x y else 0 := by
   by_cases he : b=d
   · subst d
     rcases x with ⟨x,u⟩; rcases y with ⟨y,v⟩
     obtain ⟨hx,hu⟩ := hx; obtain ⟨hy,hv⟩ := hy
     change sign x at hx; change sign u at hu
     change sign y at hy; change sign v at hv
     rcases hx with rfl|rfl <;> rcases hu with rfl|rfl <;>
       rcases hy with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num [dot,code,inner]
   simp [dot,code,he]

variable [Fintype X] [Fintype Y]

def bil (A : Data X) (B : Data Y) (f : ℤ → ℤ) :=
   ∑ i, ∑ j, inner (A i).2 (B j).2 * f ((A i).1-(B j).1)

theorem bil_flip (A : Data X) (B : Data Y) (f : ℤ → ℤ) :
    bil B A f = bil A B (rev f) := by
   unfold bil
   rw [sum_comm]
   simp [inner,rev,mul_comm]

theorem bil_swap {A : Data X} {B : Data Y} {C : Data I} {D : Data J}
    [Fintype I] [Fintype J] (e : X × Y ≃ I × J)
    (h : ∀ i j, inner (A i).2 (B j).2 =
       -inner (C (e (i,j)).1).2 (D (e (i,j)).2).2)
    (g : ∀ i j, (A i).1-(B j).1=(C (e (i,j)).1).1-(D (e (i,j)).2).1)
    (f : ℤ → ℤ) : bil A B f + bil C D f=0 := by
   unfold bil
   rw [add_eq_zero_iff_eq_neg,← Fintype.sum_prod_type',← Fintype.sum_prod_type',← sum_neg_distrib]
   apply Fintype.sum_equiv e
   rintro ⟨i,j⟩
   simp only [h i j,g i j,neg_mul]

theorem bil_diag {A : Data X} {B : Data Y} (e : X × Y ≃ X × Y)
    (h : ∀ i j, inner (A i).2 (B j).2 =
       -inner (A (e (i,j)).1).2 (B (e (i,j)).2).2)
    (g : ∀ i j, (A i).1-(B j).1=(A (e (i,j)).1).1-(B (e (i,j)).2).1)
    (f : ℤ → ℤ) : bil A B f=0 := by
   have := bil_swap (A:=A) (B:=B) (C:=A) (D:=B) e h g f
   omega

end
end Atlas.Bridge.Yang

end

section

/-! ## Reversal and the matrix identities -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

def reflect (P : Word n) : Word n := fun i => P i.rev

theorem rev_diff (i j : Fin n) : (i.rev.val:ℤ)-j.rev.val = (j.val:ℤ)-i.val := by
   simp only [Fin.val_rev];omega

theorem reflect_moment (P : Word n) (f : ℤ → ℤ) :
    moment (reflect P) f = moment P f := by
   unfold moment
   rw [← Equiv.sum_comp Fin.revPerm]
   conv_lhs => arg 2;ext;rw [← Equiv.sum_comp Fin.revPerm]
   rw [sum_comm]
   exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
     change P j.rev.rev * P i.rev.rev * f ((j.rev.val:ℤ)-i.rev.val)=_
     rw [Fin.rev_rev,Fin.rev_rev,rev_diff,mul_comm (P j)]

def seq (U V : Word n) := fun i => (U i,V i)

def build (P Q : Word a) (U V : Word b) (d r : ℤ) : Data (Fin a × Fin b) :=
   fun i => (d*i.1.val+r+i.2.val,diag (P i.1) (Q i.1) (seq U V i.2))

def endcap (U V : Word b) (r : ℤ) : Data (Fin b) :=
   fun i => (r-i.val,rot (seq U V i))

def combine (P : Word a) (U : Word b) (d : ℤ) (f : ℤ → ℤ) :=
   ∑ i, ∑ j, U i*U j * moment P (fun z => f (d*z+((i.val:ℤ)-j.val)))

theorem build_self (P Q : Word a) (U V : Word b) (d r : ℤ) (f : ℤ → ℤ) :
    bil (build P Q U V d r) (build P Q U V d r) f =
      combine P U d f + combine Q V d f := by
   unfold bil
   simp only [Fintype.sum_prod_type,build,inner,diag,seq]
   rw [sum_comm]
   conv_lhs => arg 2;ext;arg 2;ext;rw [sum_comm]
   conv_lhs => arg 2;ext;rw [sum_comm]
   simp only [combine,moment,mul_sum,←Finset.sum_add_distrib]
   refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
   ring_nf

theorem combine_reflect (P : Word a) (U : Word b) (d : ℤ) (f : ℤ → ℤ) :
    combine (reflect P) U d f = combine P U d f := by simp only [combine,reflect_moment]

theorem combine_neg (P : Word a) (U : Word b) (d : ℤ) (f : ℤ → ℤ) :
    combine (-P) U d f = combine P U d f := by
   simp only [combine,moment,Pi.neg_apply,neg_mul,mul_neg,neg_neg]

end
end Atlas.Bridge.Yang

end

section

/-! ## Mixed products and reversal of the indices -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

def inside (a b c : ℕ) : (Fin a × Fin b) × (Fin a × Fin c) ≃
    (Fin a × Fin b) × (Fin a × Fin c) :=
   let g := fun t : (Fin a × Fin b) × (Fin a × Fin c) =>
     ((t.2.1.rev,t.1.2),(t.1.1.rev,t.2.2))
   have h : Function.Involutive g := by intro t; simp [g]
   ⟨g,g,h,h⟩

theorem inside_apply (t : (Fin a × Fin b) × (Fin a × Fin c)) :
    inside a b c t = ((t.2.1.rev,t.1.2),(t.1.1.rev,t.2.2)) := rfl

def through (a b c : ℕ) : (Fin a × Fin c) × Fin b ≃ (Fin a × Fin b) × Fin c :=
   Equiv.prodAssoc _ _ _ |>.trans
     ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)

variable (P Q : Word a) (U V : Word b) (R S : Word c) (d t l₁ l₂ : ℤ)

theorem across (f : ℤ → ℤ) :
    bil (build P P U V d l₁) (endcap U V l₂) f = 0 := by
   apply bil_diag (through a b b)
   · rintro ⟨i,y⟩ x
     change inner _ _ = -inner (build P P U V d l₁ (i,x)).2 (endcap U V l₂ y).2
     simp only [build,seq,inner,diag,rot,endcap]
     ring
   rintro ⟨i,y⟩ x
   change _ = (build P P U V d l₁ (i,x)).1 - (endcap U V l₂ y).1
   simp only [build,endcap]
   ring

end
end Atlas.Bridge.Yang

end

section

/-! ## Adding the contributions of the four segments -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

abbrev Part (X Y Z : Type) := X ⊕ Y ⊕ Z

def group (A : Data X) (B : Data Y) (C : Data Z) : Data (Part X Y Z) :=
  Sum.elim A (Sum.elim B C)

def blend [Fintype X] [Fintype Y] [Fintype Z] (A : Data X) (B : Data Y) (C : Data Z)
    (f : ℤ → ℤ) := bil A B f + bil A C f + bil B C f

theorem group_self [Fintype X] [Fintype Y] [Fintype Z] (A : Data X) (B : Data Y) (C : Data Z)
    (f : ℤ → ℤ) :
    bil (group A B C) (group A B C) f =
    bil A A f + bil B B f + bil C C f + blend A B C f + blend A B C (rev f) := by
   unfold blend
   rw [←bil_flip A B,←bil_flip A C,←bil_flip B C]
   simp only [bil,Fintype.sum_sum_type,group,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
   ring

abbrev Start (a b c : ℕ) := Part (Fin a × Fin b) (Fin a × Fin c) (Fin b)
abbrev Stop (a b c : ℕ) := Part (Fin a × Fin b) (Fin a × Fin c) (Fin c)

end
end Atlas.Bridge.Yang

end

section

/-! ## Positions of the segments and of the final block -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

abbrev Full (a b c : ℕ) := Start a b c ⊕ Stop a b c

def coordinates : Full a b c → ℕ × ℕ
 | .inl (.inl (i,x)) => (2*i.val,x.val)
 | .inl (.inr (.inl (i,x))) => (2*i.val,b+x.val)
 | .inr (.inl (i,x)) => (2*i.val+1,x.val)
 | .inr (.inr (.inl (i,x))) => (2*i.val+1,b+x.val)
 | .inl (.inr (.inr x)) => (2*a,x.rev.val)
 | .inr (.inr (.inr x)) => (2*a,b+x.rev.val)

theorem coordinates_bound (i : Full a b c) :
    (coordinates i).1 < 2*a+1 ∧ (coordinates i).2 < b+c := by
   rcases i with ((⟨j,x⟩|⟨j,x⟩|x)|(⟨j,x⟩|⟨j,x⟩|x)) <;>
      simp only [coordinates,Fin.val_rev] <;> omega

theorem coordinates_inj : Function.Injective (coordinates (a:=a) (b:=b) (c:=c)) := by
   rintro ((⟨i,x⟩|⟨i,x⟩|x)|(⟨i,x⟩|⟨i,x⟩|x))
     ((⟨j,y⟩|⟨j,y⟩|y)|(⟨j,y⟩|⟨j,y⟩|y)) h <;>
     simp only [coordinates,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,Fin.val_rev,
       Fin.ext_iff] at h ⊢ <;> omega

def place (i : Full a b c) : ℕ := (coordinates i).1*(b+c)+(coordinates i).2

theorem place_bound (i : Full a b c) : place i < (2*a+1)*(b+c) := by
   have h := coordinates_bound i
   refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right (b+c) h.1)
   rw [Nat.succ_mul]
   unfold place;omega

theorem place_inj : Function.Injective (place (a:=a) (b:=b) (c:=c)) := by
   intro i j h
   have hi := coordinates_bound i
   have hj := coordinates_bound j
   unfold place at h
   have he : (coordinates i).1=(coordinates j).1 := by
      rcases lt_trichotomy (coordinates i).1 (coordinates j).1 with he|he|he
      · have : ((coordinates i).1+1)*(b+c) ≤ (coordinates j).1*(b+c) :=
           Nat.mul_le_mul_right _ he
        rw [Nat.succ_mul] at this;omega
      · exact he
      have : ((coordinates j).1+1)*(b+c) ≤ (coordinates i).1*(b+c) :=
           Nat.mul_le_mul_right _ he
      rw [Nat.succ_mul] at this;omega
   rw [he] at h
   exact coordinates_inj (Prod.ext he (Nat.add_left_cancel h))

def placeEquiv (a b c : ℕ) : Full a b c ≃ Fin ((2*a+1)*(b+c)) :=
  Equiv.ofBijective (fun i => ⟨place i,place_bound i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => place_inj (congrArg Fin.val h),
     by simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];ring⟩)

end
end Atlas.Bridge.Yang

end

section

/-! ## Assembling the product word -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

theorem finish [Fintype X] [Fintype Y] (e : X ⊕ Y ≃ Fin n) (A : Data X) (B : Data Y)
    (pa : ∀ i, (A i).1=((e (.inl i)).val:ℤ)) (pb : ∀ i, (B i).1=((e (.inr i)).val:ℤ))
    (ha : ∀ i, good (A i).2) (hb : ∀ i, good (B i).2)
    (h : ∀ f, bil A A f + bil B B f=2*n*f 0) : Perfect n 4 := by
   let f : Bool × Bool ≃ Fin 4 := Fintype.equivOfCardEq (by simp)
   let w := Sum.elim (fun i => code false (A i).2 (ha i)) (fun i => code true (B i).2 (hb i))
   refine ⟨fun i => (w (e.symm i)).map f, fun g => ?_⟩
   rw [←e.sum_comp]
   conv_lhs => arg 2;ext;rw [←e.sum_comp]
   apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
   rw [←mul_assoc, ←h g]
   simp only [Fintype.sum_sum_type,Equiv.symm_apply_apply,w,Sum.elim_inl,Sum.elim_inr,
     map_dot f.injective,mul_add,mul_sum,←mul_assoc,code_dot,Bool.false_eq_true,
     Bool.true_eq_false,↓reduceIte,zero_mul,sum_const_zero,add_zero,zero_add,bil,pa,pb]

theorem rev_int (i : Fin n) : (i.rev.val:ℤ)=(n:ℤ)-1-i.val := by
   simp only [Fin.val_rev];omega

end
end Atlas.Bridge.Yang

end

section

/-! ## Multiplication of Golay pairs -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

def couple (U V : Word n) (b : Bool) : Data (Fin n) :=
  fun i => (i.val, if b then rot (seq U V i.rev) else seq U V i)

variable {U V : Word b}

theorem couple_same (h : Pair U V) (x : Bool) (f : ℤ → ℤ) :
    bil (couple U V x) (couple U V x) f = 2*b*f 0 := by
   cases x
   · simp only [bil,couple,seq,inner,Bool.false_eq_true,↓reduceIte,add_mul,sum_add_distrib]
     exact h.test _
   simp only [bil,couple,rot,seq,inner,↓reduceIte,neg_mul,mul_neg,neg_neg,add_mul,sum_add_distrib]
   change moment (reflect V) f + moment (reflect U) f = _
   rw [reflect_moment,reflect_moment,add_comm,h.test]

theorem couple_cross (U V : Word b) (x : Bool) (f : ℤ → ℤ) :
    bil (couple U V x) (couple U V (!x)) f=0 := by
   let e : (Fin b × Fin b) ≃ _ :=
     (Equiv.prodComm _ _).trans (Equiv.prodCongr Fin.revPerm Fin.revPerm)
   apply bil_diag e
   · intro i j
     change inner _ _ = -inner (couple U V x j.rev).2 (couple U V (!x) i.rev).2
     cases x <;> simp [couple,inner,seq,rot] <;> ring
   intro i j
   exact (rev_diff j i).symm

def product (P Q : Word a) (U V : Word b) (i : Fin a) (j : Fin b) : Vec :=
  let v := (couple U V (decide (P i ≠ Q i)) j).2
  (P i*v.1,P i*v.2)

variable {P Q : Word a}

theorem product_good (g : Pair P Q) (h : Pair U V) (i : Fin a) (j : Fin b) :
    good (product P Q U V i j) := by
   have hv (l : Fin b) : good (seq U V l) := ⟨h.left l,h.right l⟩
   apply good.diag (u:=(couple U V (decide (P i ≠ Q i)) j).2) _ (g.left i) (g.left i)
   simp only [couple]
   cases decide (P i ≠ Q i)
   · exact hv _
   exact (hv j.rev).rot

theorem product_test (g : Pair P Q) (h : Pair U V) (i j : Fin a) (f : ℤ → ℤ) :
    (∑ x, ∑ y, inner (product P Q U V i x) (product P Q U V j y) * f ((x.val:ℤ)-y.val))
      = (P i*P j+Q i*Q j)*(b*f 0) := by
   let e (i : Fin a) := decide (P i≠Q i)
   have hp (i : Fin a) : Q i=if e i then -P i else P i := by
     unfold e
     rcases g.left i with v|v <;> rcases g.right i with w|w <;> rw [v,w] <;> decide
   have he (x y : Fin b) :
     inner (product P Q U V i x) (product P Q U V j y) =
       P i*P j*inner (couple U V (e i) x).2 (couple U V (e j) y).2 := by
     unfold product inner e;ring
   simp only [he,mul_assoc,←mul_sum]
   change P i * (P j * bil (couple U V (e i)) (couple U V (e j)) f) = _
   rw [hp i,hp j]
   cases hi : e i <;> cases hj : e j
   · rw [couple_same h];simp only [Bool.false_eq_true,↓reduceIte];ring
   · have he' := couple_cross U V false f
     change bil (couple U V false) (couple U V (Bool.not false)) f=0 at he'
     simp at he'
     rw [he'];simp
   · have he' := couple_cross U V true f
     change bil (couple U V true) (couple U V (Bool.not true)) f=0 at he'
     simp at he'
     rw [he'];simp
   rw [couple_same h];simp only [↓reduceIte];ring

theorem multiply (ha : HasPair a) (hb : HasPair b) : HasPair (a*b) := by
   obtain ⟨P,Q,g⟩ := ha
   obtain ⟨U,V,h⟩ := hb
   let e : Fin a × Fin b ≃ Fin (a*b) := finProdFinEquiv
   let W := fun i : Fin (a*b) => product P Q U V (e.symm i).1 (e.symm i).2
   have hw (i) : good (W i) := product_good g h _ _
   refine ⟨fun i => (W i).1,fun i => (W i).2,fun i => (hw i).1,fun i => (hw i).2,?_⟩
   intro f
   let s := fun i j : Fin (a*b) => inner (W i) (W j) * f ((i.val:ℤ)-j.val)
   have hl : (∑ i, ∑ j, s i j)=2*(↑(a*b):ℤ)*f 0 := by
     rw [←e.sum_comp]
     conv_lhs => arg 2;ext; rw [←e.sum_comp]
     have ee (i : Fin a) (x : Fin b) : ((e (i,x)).val:ℤ)=x.val+(b:ℤ)*i.val := by
       change ((x.val+b*i.val:ℕ):ℤ)=_
       push_cast;rfl
     simp only [Fintype.sum_prod_type,s,W,Equiv.symm_apply_apply,ee]
     conv_lhs => arg 2;ext;rw [sum_comm]
     let w (d : ℤ) := f (b*d)
     have hh (i j : Fin a) (x y : Fin b) :
         (x.val:ℤ)+b*i.val-(y.val+b*j.val)=b*((i.val:ℤ)-j.val)+(x.val-y.val) := by ring
     have hg (i j : Fin a) := product_test g h i j (fun z => f (b*((i.val:ℤ)-j.val)+z))
     simp only [add_zero] at hg
     simp only [hh]
     calc
       _ = (moment P w + moment Q w)*b := by
         simp only [moment,←sum_add_distrib,sum_mul]
         refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
         convert hg i j using 1
         unfold w
         ring
       _ = _ := by rw [g.test];unfold w;push_cast;rw [mul_zero];ring
   simpa only [s,inner,moment,add_mul,sum_add_distrib] using hl

end
end Atlas.Bridge.Yang

end

section

/-! ## Testing four binary sequences at their positive lags -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

open FourSpace (upper packet signs signs_unit)

def score (a b : Word n) (d : ℕ) :=
  ∑ i : Fin n, if h : i.val+d<n then packet a b i ⟨i.val+d,h⟩ else 0

def nonzero (f : ℤ → ℤ) (i : ℕ) := if i=0 then (0:ℤ) else f i

variable {a b : Word n}

theorem upper_eq (hn : n≤m) (f : ℤ → ℤ) :
    upper a b f=∑ d : Fin m, score a b d.val*nonzero f d.val := by
  let R (i : Fin n) (d : Fin m) := if d.val=0 then (0:ℤ) else
    (if h : i.val+d.val<n then packet a b i ⟨i.val+d.val,h⟩ else 0)*f d.val
  have help (i : Fin n) : (∑ j, if i<j then packet a b i j*f ((j.val:ℤ)-i.val) else 0)=
      ∑ d, R i d := by
    rw [←sum_filter]
    have hr : (∑ d, R i d) = ∑ d ∈ univ.filter (fun d : Fin m => d.val≠0 ∧ i.val+d.val<n), R i d := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro d _ hd
      simp only [mem_filter,mem_univ,true_and] at hd
      unfold R
      split_ifs <;> first | rfl | omega
    rw [hr]
    refine sum_bij (fun j _ => (⟨j.val-i.val,by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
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

  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d.val=0
  · simp [R,nonzero,hd]
  simp only [R,nonzero,ite_eq_right hd,←sum_mul,score]

theorem lag_eq (hn : n≤m) (ha : FourSpace.unit a) (hb : FourSpace.unit b) (f : ℤ → ℤ) :
    moment a f+moment b f = n*(2*f 0) +
       (∑ d : Fin m, score a b d.val*nonzero (rev f) d.val) +
       (∑ d : Fin m, score a b d.val*nonzero f d.val) := by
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

  rw [← upper_eq hn, ← upper_eq hn]
  rw [sum_comm (f:=fun i j => if j < i then packet a b j i*f ((i.val:ℤ)-j.val) else 0)]
  rfl

structure Base (u v : Word n) (r s : Word m) : Prop where
  a : FourSpace.unit u
  b : FourSpace.unit v
  c : FourSpace.unit r
  d : FourSpace.unit s
  test : ∀ f, moment u f+moment v f + (moment r f+moment s f) = 2*(n+m)*f 0

def HasBase (l : ℕ) := ∃ n m, n+m=l ∧ ∃ (u v : Word n) (r s : Word m), Base u v r s

theorem sufficient (u v : Word n) (r s : Word m) (hm : m≤n)
    (hu : FourSpace.unit u) (hv : FourSpace.unit v) (hr : FourSpace.unit r) (hs : FourSpace.unit s)
    (h : ∀ d : Fin n, d.val≠0 → score u v d.val+score r s d.val=0) :
    Base u v r s := by
   refine ⟨hu,hv,hr,hs,fun f => ?_⟩
   have hh (g : ℤ → ℤ) :
       (∑ d : Fin n, score u v d.val*nonzero g d.val) +
       (∑ d : Fin n, score r s d.val*nonzero g d.val)=0 := by
     rw [←sum_add_distrib]
     refine sum_eq_zero fun i _ => ?_
     by_cases hi : i.val=0
     · simp [nonzero,hi]
     rw [←add_mul,h _ hi,zero_mul]
   rw [lag_eq (le_refl n) hu hv,lag_eq hm hr hs]
   linear_combination hh (rev f) + hh f

theorem sample (n i j l k : ℕ)
    (h : ∀ d : Fin (n+1), d.val≠0 →
       score (signs (n+1) i) (signs (n+1) j) d.val + score (signs n l) (signs n k) d.val=0) :
    HasBase (2*n+1) :=
  ⟨n+1,n,by omega,_,_,_,_,sufficient _ _ _ _ (by omega)
    (signs_unit _ _) (signs_unit _ _) (signs_unit _ _) (signs_unit _ _) h⟩

end
end Atlas.Bridge.Yang

end

section

/-! ## The final block of the product -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

theorem single_end (U V : Word b) (r : ℤ) (f : ℤ → ℤ) :
    bil (endcap U V r) (endcap U V r) f = moment U (rev f)+moment V (rev f) := by
   have hh (i j : ℤ) : r-i-(r-j)= -(i-j) := by abel
   simp only [bil,endcap,seq,inner,rot,neg_mul,mul_neg,neg_neg,hh,add_mul,sum_add_distrib,
      moment,rev,add_comm]

end
end Atlas.Bridge.Yang

end

section

/-! ## A normal sequence and two ternary sequences -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

/- Yang's first multiplication for a general normal sequence in ternary
coordinates.  The identity below is a real two by two matrix identity at
each correlation lag, with the second row paired in reverse order. -/
def twisted (Q H : Word a) (U V : Word b) (d r : ℤ) : Data (Fin a × Fin b) :=
   fun i => (d*i.1.val+r+i.2.val,
     (Q i.1*U i.2+H i.1*V i.2,Q i.1.rev*V i.2-H i.1.rev*U i.2))

structure Normal (P Q H : Word a) : Prop where
  left : FourSpace.unit P
  right : ∀ i, sign (Q i) ∧ H i=0 ∨ Q i=0 ∧ sign (H i)
  partner : ∀ i, sign (Q i.rev) ∧ -H i=0 ∨ Q i.rev=0 ∧ sign (-H i)
  test : ∀ f, moment P f + moment Q f + moment H f = 2*a*f 0

def HasNormal (a : ℕ) := ∃ P Q H : Word a, Normal P Q H

theorem normal_pair (g : HasPair a) : HasNormal a := by
   obtain ⟨P,Q,h⟩ := g
   exact ⟨P,Q,0,h.left,fun i => Or.inl ⟨h.right i,rfl⟩,
     fun i => Or.inl ⟨h.right i.rev,by simp⟩,fun f => by
     rw [h.test];simp [moment]⟩

theorem twisted_unit {Q H : Word a} {U V : Word b} (d r : ℤ) (i : Fin a) (x : Fin b)
    (h : ∀ j, sign (Q j) ∧ H j=0 ∨ Q j=0 ∧ sign (H j))
    (hu : FourSpace.unit U) (hv : FourSpace.unit V) :
    good (twisted Q H U V d r (i,x)).2 := by
  constructor
  · rcases h i with ⟨hq,he⟩|⟨he,hq⟩
    · simpa only [twisted,he,zero_mul,add_zero] using hq.mul (hu x)
    simpa only [twisted,he,zero_mul,zero_add] using hq.mul (hv x)
  rcases h i.rev with ⟨hq,he⟩|⟨he,hq⟩
  · simpa only [twisted,he,zero_mul,sub_zero] using hq.mul (hv x)
  simpa only [twisted,he,zero_mul,zero_sub] using (hq.mul (hu x)).neg

theorem shift_pair (F G : Fin a → Fin a → ℤ) :
    (∑ i, ∑ j, (F i j + G i j)) = ∑ i, ∑ j, (F i j + G j.rev i.rev) := by
  simp only [sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm]
  conv_lhs => arg 2;ext;rw [←Equiv.sum_comp Fin.revPerm]
  exact sum_comm

theorem twisted_self (Q H : Word a) (U V : Word b) (d r : ℤ) (f : ℤ → ℤ) :
  bil (twisted Q H U V d r) (twisted Q H U V d r) f =
    (combine Q U d f + combine Q V d f) + (combine H U d f + combine H V d f) := by
  unfold bil
  simp only [Fintype.sum_prod_type,twisted,inner]
  rw [sum_comm]
  conv_lhs => arg 2;ext;arg 2;ext;rw [sum_comm]
  conv_lhs => arg 2;ext;rw [sum_comm]
  simp only [combine,moment,mul_sum,←Finset.sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  conv_lhs => arg 2;ext;arg 2;ext;rw [add_mul]
  let w (i j : Fin a) := f (d*i.val+r+x.val-(d*j.val+r+y.val))
  let C (i : Fin a) (x : Fin b) := Q i*U x+H i*V x
  let D (i : Fin a) (x : Fin b) := Q i.rev*V x-H i.rev*U x
  change (∑ i, ∑ j, (C i x*C j y*w i j+D i x*D j y*w i j))=_
  rw [shift_pair (fun i j => C i x*C j y*w i j) (fun i j => D i x*D j y*w i j)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have eq (i j : Fin a) : w i j=f (d*((i.val:ℤ)-j.val)+((x.val:ℤ)-y.val)) := by
     unfold w;congr 1;ring
  simp only [C,D,eq,Fin.rev_rev,rev_diff]
  ring

theorem normal_blocks {P Q H : Word a} (U V : Word b) (g : Normal P Q H)
    (d : ℤ) (f : ℤ → ℤ) :
    (combine P U d f + combine P V d f) + ((combine Q U d f + combine Q V d f) +
      (combine H U d f + combine H V d f)) = 2*a*(moment U f+moment V f) := by
   have e (W : Word b) :
       combine P W d f+combine Q W d f+combine H W d f=2*a*moment W f := by
     simp only [combine,←sum_add_distrib,←mul_add,g.test,mul_zero,zero_add]
     simp only [moment,mul_sum]
     exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
   linear_combination e U + e V

end
end Atlas.Bridge.Yang

end

section

/-! ## The Yang product with a general base sequence -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

namespace General
variable (P Q H : Word a) (U V : Word b) (R S : Word c) (d t l₁ l₂ : ℤ)
theorem within (f : ℤ → ℤ) :
    bil (build (reflect P) (reflect P) U V d 0)
          (twisted Q H R S d l₁) f +
    bil (twisted (reflect Q) (-H) U V d t) (build (-P) (-P) R S d (t+l₁)) f=0 := by
   apply bil_swap (inside a b c)
   · rintro ⟨i,x⟩ ⟨j,y⟩
     simp only [inside_apply,twisted,build,seq,inner,diag,reflect,Pi.neg_apply,Fin.rev_rev]
     ring
   rintro ⟨i,x⟩ ⟨j,y⟩
   simp only [inside_apply,twisted,build]
   have hh := congrArg (fun z : ℤ => d*z) (rev_diff j i)
   linear_combination -hh

theorem beyond (f : ℤ → ℤ) :
    bil (twisted Q H R S d l₁) (endcap U V (l₂+l₁)) f +
    bil (twisted (reflect Q) (-H) U V d t) (endcap R S (l₂+t)) f=0 := by
   apply bil_swap (through a b c)
   · rintro ⟨i,y⟩ x
     change inner _ _ = -inner (twisted (reflect Q) (-H) U V d t (i,x)).2 (endcap R S (l₂+t) y).2
     simp only [twisted,seq,inner,rot,endcap,reflect,Pi.neg_apply,Fin.rev_rev]
     ring
   rintro ⟨i,y⟩ x
   change _ = (twisted (reflect Q) (-H) U V d t (i,x)).1 - (endcap R S (l₂+t) y).1
   simp only [twisted,endcap]
   ring

def first : Data (Start a b c) :=
   group (build (reflect P) (reflect P) U V d 0)
     (twisted Q H R S d l₁) (endcap U V (l₂+l₁))

def last : Data (Stop a b c) :=
   group (twisted (reflect Q) (-H) U V d t) (build (-P) (-P) R S d (t+l₁)) (endcap R S (l₂+t))

theorem blend_zero (f : ℤ → ℤ) :
   blend (build (reflect P) (reflect P) U V d 0)
     (twisted Q H R S d l₁) (endcap U V (l₂+l₁)) f +
   blend (twisted (reflect Q) (-H) U V d t) (build (-P) (-P) R S d (t+l₁)) (endcap R S (l₂+t)) f = 0 := by
   unfold blend
   rw [across,across]
   linear_combination within P Q H U V R S d t l₁ f + beyond Q H U V R S d t l₁ l₂ f

variable {P Q H U V R S}

theorem full_balance {P Q H : Word a} {U V : Word b} {R S : Word c} (d t l₁ l₂ : ℤ)
    (g : Normal P Q H) (h : Base U V R S) (f : ℤ → ℤ) :
    bil (first P Q H U V R S d l₁ l₂) (first P Q H U V R S d l₁ l₂) f +
    bil (last P Q H U V R S d t l₁ l₂) (last P Q H U V R S d t l₁ l₂) f =
    2*(2*a+1)*(b+c)*f 0 := by
   unfold first last
   rw [group_self,group_self]
   simp only [build_self,twisted_self,combine_reflect,combine_neg,single_end]
   have hh := h.test (rev f)
   rw [show rev f 0=f 0 by simp [rev]] at hh
   linear_combination normal_blocks U V g d f + normal_blocks R S g d f +
     blend_zero P Q H U V R S d t l₁ l₂ f + blend_zero P Q H U V R S d t l₁ l₂ (rev f) +
     2*a*h.test f + hh

theorem product (hp : HasNormal a) (hu : HasBase n) : Perfect ((2*a+1)*n) 4 := by
   obtain ⟨P,Q,H,g⟩ := hp
   obtain ⟨b,c,rfl,U,V,R,S,hb⟩ := hu
   let m : ℤ := (b:ℤ)+c
   let t := 2*m
   let l := t*(a:ℤ)-1
   refine finish (placeEquiv a b c) (first P Q H U V R S t b l) (last P Q H U V R S t m b l)
     ?_ ?_ ?_ ?_ ?_
   · rintro (⟨i,x⟩|⟨i,x⟩|x) <;>
       simp only [placeEquiv,Equiv.ofBijective_apply,place,coordinates,first,group,Sum.elim_inl,
         Sum.elim_inr,endcap,build,twisted,m,t,l,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,rev_int] <;> ring
   · rintro (⟨i,x⟩|⟨i,x⟩|x) <;>
       simp only [placeEquiv,Equiv.ofBijective_apply,place,coordinates,last,group,Sum.elim_inl,
         Sum.elim_inr,endcap,build,twisted,m,t,l,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,rev_int] <;> ring
   · rintro (⟨i,x⟩|⟨i,x⟩|x)
     · exact good.diag (u:=seq U V x) ⟨hb.a x,hb.b x⟩ (g.left i.rev) (g.left i.rev)
     · exact twisted_unit _ _ i x g.right hb.c hb.d
     exact good.rot (u:=seq U V x) ⟨hb.a x,hb.b x⟩
   · rintro (⟨i,x⟩|⟨i,x⟩|x)
     · exact twisted_unit (Q:=reflect Q) (H:= -H) _ _ i x g.partner hb.a hb.b
     · exact good.diag (u:=seq R S x) ⟨hb.c x,hb.d x⟩
         (sign.neg (g.left i)) (sign.neg (g.left i))
     exact good.rot (u:=seq R S x) ⟨hb.c x,hb.d x⟩
   intro f
   rw [full_balance t m _ l g hb]
   push_cast
   ring

theorem bases_of_pairs (hu : HasPair b) (hr : HasPair c) : HasBase (b+c) := by
   obtain ⟨U,V,g⟩ := hu
   obtain ⟨R,S,h⟩ := hr
   refine ⟨b,c,rfl,U,V,R,S,g.left,g.right,h.left,h.right,fun f => ?_⟩
   rw [g.test,h.test];ring

theorem yang (hp : HasPair a) (hu : HasPair b) (hr : HasPair c) :
    Perfect ((2*a+1)*(b+c)) 4 :=
   product (normal_pair hp) (bases_of_pairs hu hr)

end General
end
end Atlas.Bridge.Yang

end

section

/-! ## Normal sequences of lengths three and five -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

theorem normal3 : HasNormal 3 := by
   refine ⟨(fun i => if i.val=2 then -1 else 1),
     (fun i => if i.val=1 then 0 else 1),
     (fun i => if i.val=1 then 1 else 0),
     ?_,?_,?_,fun f => ?_⟩
   · unfold FourSpace.unit; decide
   · unfold sign;decide
   · unfold sign;decide
   norm_num [moment,Fin.sum_univ_succ]
   ring

theorem normal5 : HasNormal 5 := by
   refine ⟨(fun i => if i.val=3 then -1 else 1),
     (fun i => if i.val=0 then 1 else if i.val=4 then -1 else 0),
     (fun i => if i.val=1 ∨ i.val=2 then 1 else if i.val=3 then -1 else 0),
     ?_,?_,?_,fun f => ?_⟩
   · unfold FourSpace.unit; decide
   · unfold sign;decide
   · unfold sign;decide
   norm_num [moment,Fin.sum_univ_succ]
   ring

end
end Atlas.Bridge.Yang

end
