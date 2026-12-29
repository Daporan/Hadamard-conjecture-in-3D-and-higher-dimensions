module

public import Hadamard.Directions
public import Hadamard.Words
public import Hadamard.Tables

@[expose] public section

/-!
# Balanced sign encodings and Gram identities for bit masks
-/

section

/-! ## Replacing signed basis vectors by balanced orthogonal rows -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

structure Book (D : Type) (m : ℕ) where
  T : Type
  [it : Fintype T]
  size : Fintype.card T=m
  word : D → T → ℤ
  sign : ∀ i j, word i j=1 ∨ word i j= -1
  balance : ∀ i, ∑ t, word i t=0
  ortho : ∀ i j, i ≠ j → ∑ t, word i t*word j t=0

attribute [instance] Book.it

def Book.letter (B : Book D m) (t : B.T) (u : Atom D) : ℤ := u.s*B.word u.col t

theorem Book.signed (B : Book D m) (t : B.T) (u : Atom D) :
    B.letter t u=1 ∨ B.letter t u= -1 := by
  rcases u.unit with h|h <;> rcases B.sign u.col t with g|g <;> simp [Book.letter,h,g]

theorem Book.center (B : Book D m) (u : Atom D) : ∑ t, B.letter t u=0 := by
  simp [Book.letter,←mul_sum,B.balance]

theorem Book.cross (B : Book D m) (u v : Atom D) :
    ∑ t, B.letter t u*B.letter t v=(m:ℤ)*dot u v := by
  have he (t : B.T) :
      B.letter t u*B.letter t v=(u.s*v.s)*(B.word u.col t*B.word v.col t) := by
    unfold Book.letter;ring
  simp only [he,←mul_sum,dot]
  by_cases hab : u.col=v.col
  · have hs (t) : B.word v.col t*B.word v.col t=1 := by
      rcases B.sign v.col t with h|h <;> simp [h]
    simp [hab,hs,B.size,mul_comm]
  simp [hab,B.ortho _ _ hab]

def Book.write (B : Book D m) (U : Cube X D) (t : B.T) : Arr X :=
  fun i j k => B.letter t (U i j k)

def Book.batch (B : Book D m) (U : Cube X D) := gather (B.write U)

theorem Book.safe (B : Book D m) (U : Cube X D) : Safe (B.batch U) :=
  gather_safe (fun t _ _ _ => B.signed t _)

theorem Book.zero (B : Book D m) (U : Cube X D) : (B.batch U).sum=0 := by
  rw [Book.batch,gather_sum]
  funext i j k
  rw [Finset.sum_apply,Finset.sum_apply,Finset.sum_apply]
  exact B.center _

theorem Book.count (B : Book D m) (U : Cube X D) : (B.batch U).length=m :=
  (gather_size _).trans B.size

theorem Book.see (B : Book D m) (U : Cube X D) (d : Axis) (t : B.T) (i j k : X) :
    view d (B.write U t) i j k=B.letter t (view d U i j k) := by cases d <;> rfl

theorem Book.effect [Fintype X] (B : Book D m) (U : Cube X D) (d : Axis) (i j : X) :
    net (B.batch U) d i j=(m:ℤ)*plane (view d U) i j := by
  rw [Book.batch,gather_net]
  simp only [gram,Lift.dot,Book.see,plane,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => B.cross _ _

end
end Atlas

end

section

/-! ## The encoding matrix from a skew conference matrix -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

def matrix (P : X → X → ℤ) (i j : X) := P i j+(if i=j then 1 else 0)

theorem m_sign [Fintype X] {P : X → X → ℤ} (h : Cone.Skew P) (i j : X) :
    matrix P i j=1 ∨ matrix P i j= -1 := by
  by_cases he : i=j
  · subst j;simp [matrix,h.diag]
  simpa [matrix,he] using h.sign i j he

theorem m_ortho [Fintype X] {P : X → X → ℤ} (h : Cone.Skew P) (i j : X) (hij : i≠j) :
    ∑ k, matrix P i k*matrix P j k=0 := by
  simp only [matrix,add_mul,mul_add,sum_add_distrib,ite_mul,mul_ite,
    zero_mul,mul_zero,one_mul,mul_one,sum_ite_eq,mem_univ,ite_true,h.off i j hij]
  rw [h.antisymm i j]
  simp [hij]

theorem from_field [Fintype D] (hp : Nat.Prime p) (hc : p%4=3) (hd : Fintype.card D≤p) :
    Nonempty (Book D (p+1)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨f⟩ : Nonempty (D ↪ ZMod p) :=
    Function.Embedding.nonempty_of_card_le (by rwa [ZMod.card])
  let P := Cone.Finite.mat (F:=ZMod p)
  have h : Cone.Skew P := Cone.Finite.matrix (by rwa [ZMod.card])
  refine ⟨⟨Option (ZMod p),by rw [Fintype.card_option,ZMod.card],
    fun i j => matrix P (some (f i)) j,fun i j => m_sign h _ _,?_,?_⟩⟩
  · intro i
    have hu (j : Option (ZMod p)) : matrix P none j=1 := by
      cases j <;> simp [matrix,P,Cone.Finite.mat]
    simpa only [hu,mul_one] using m_ortho h (some (f i)) none (by simp)
  intro i j hij
  exact m_ortho h _ _ (by simpa using f.injective.ne hij)

end
end Atlas

end

section

/-! ## Interchanging axes and subtracting blocks -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
variable {V A B C W : Arr (X × Bool)} {S : Arr X}
  {L R : List (Arr (X × Bool))} {a b c : Bool} {i j : X}

theorem view_sub (e : Axis) (S T : Arr X) : view e (S-T)=view e S-view e T := by cases e <;> rfl

end
end Atlas

end

section

/-! ## Parity of the three bits -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
variable {V A B C W : Arr (X × Bool)} {S : Arr X}
  {L R : List (Arr (X × Bool))} {a b c : Bool} {i j : X}

def wt (a b c : Bool) : ℕ := a.toNat+b.toNat+c.toNat

variable [Fintype X]

theorem merge (f : X → Bool → X → Bool → ℤ) :
    (∑ k, ∑ a, ∑ l, ∑ b, f k a l b)=∑ k, ∑ l, ∑ a, ∑ b, f k a l b := by
  exact sum_congr rfl fun _ _ => sum_comm

end
end Atlas

end

section

/-! ## Orthogonality after interchanging axes -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
variable {V A B C W : Arr (X × Bool)} {S : Arr X}
  {L R : List (Arr (X × Bool))} {a b c : Bool} {i j : X}

variable [Fintype X]

theorem flat.see {Z : Cube X D} (h : flat Z) (d : Axis) (i j : X) (hij : i≠j) :
    plane (view d Z) i j=0 := by
  cases d
  · exact (h i j hij).1
  · rw [← (h i j hij).2.1,plane,plane,sum_comm];rfl
  · exact (h i j hij).2.2

end
end Atlas

end

section

/-! ## The identity between the central and marked blocks -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
variable {V A B C W : Arr (X × Bool)} {S : Arr X}
  {L R : List (Arr (X × Bool))} {a b c : Bool} {i j : X}

variable [Fintype X]

theorem from_gram [DecidableEq X] (hv : Good V) (ht : Good A)
    (hg : ∀ i j, Lift.dot (V-A) (V-A) i j=Lift.dot (W-A) (W-A) i j) :
    Compatible V A W := by
  refine ⟨hv,ht,fun i j => ?_⟩
  have he (k l : X × Bool) :
      V i k l*A j k l+A i k l*V j k l+(W i k l-A i k l)*(W j k l-A j k l)=
      V i k l*V j k l+A i k l*A j k l+(W-A) i k l*(W-A) j k l-(V-A) i k l*(V-A) j k l := by
    simp only [Pi.sub_apply]
    ring
  simp only [he,sum_add_distrib,sum_sub_distrib]
  rw [←Lift.dot,←Lift.dot,←Lift.dot,←Lift.dot,hg,hv i j,ht i j,add_sub_cancel_right]
  unfold Lift.d
  split <;> ring

theorem view_good [DecidableEq X] (hv : HadamardCube V) (e : Axis) : Good (view e V) := by
  obtain ⟨h₁,h₂,h₃⟩ := good_three hv
  cases e
  · exact h₁
  · exact h₂
  · exact h₃

end
end Atlas

end

section

/-! ## The three types of label triples -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
variable {V A B C W : Arr (X × Bool)} {S : Arr X}
  {L R : List (Arr (X × Bool))} {a b c : Bool} {i j : X}

open CyclicCube (BitCube entry)
open Axis
variable [Fintype X] [DecidableEq X]

abbrev Shapes := Axis → BitCube

def kind (i j k : X) := if i=k then (if j=k then x else y) else z

def phys (S : Arr X) : Arr X := fun i j k => S i k j

def stamp (S : Arr X) (f : Shapes) : Arr (X × Bool) :=
  fun i j k => phys S i.1 j.1 k.1*f (kind i.1 j.1 k.1) i.2 j.2 k.2

def template (o w h : ℕ) : Shapes
  | x => entry o
  | y => entry w
  | z => entry h

def orig := template 96 72 40

def onaxis (d : Axis) (f : Shapes) : Shapes := fun g => view d (f g)

omit [DecidableEq X] in
theorem phys_sign (hs : Cone.Table S) : Signed (phys S) := fun i j k => hs.sign i k j

omit [DecidableEq X] in
theorem phys_gram (hs : Cone.Table S) (d : Axis) (h : i≠j) :
    gram d i j (phys S)=1 := by
  cases d
  · rw [gram,Lift.dot,sum_comm]
    exact hs.fst.off i j h
  · exact hs.off i j h
  · exact hs.snd.off i j h

omit [Fintype X] in
theorem stamp_view (d : Axis) (S : Arr X) (f : Shapes) (i j k : X) (a b c : Bool) :
    view d (stamp S f) (i,a) (j,b) (k,c)=
      view d (phys S) i j k * onaxis d f (view d kind i j k) a b c := by cases d <;> rfl

theorem stamp_safe (hs : Cone.Table S) (o w u : ℕ) : Signed (stamp S (template o w u)) := by
  intro i j k
  unfold stamp
  rcases phys_sign hs i.1 j.1 k.1 with h|h <;> rw [h] <;> cases kind i.1 j.1 k.1 <;>
    simp only [template,entry] <;> split <;> decide

theorem stamp_kind (hs : Cone.Table S) (f : Shapes) (i j k : X) :
    CyclicCube.scale (phys S i j k) (f (kind i j k))=
    Cone.pieces S (f x) (f z) (f y) i k j := by
  funext a b c
  unfold Cone.pieces kind
  split_ifs <;> subst_vars <;> simp [phys,CyclicCube.scale,hs.fst.diag]

theorem stamp_orig (hs : Cone.Table S) : stamp S orig=Cone.cube S := by
  funext i j k
  exact congrFun (congrFun (congrFun (stamp_kind hs orig i.1 j.1 k.1) i.2) j.2) k.2

end
end Atlas

end

section

/-! ## Plane sums of the three masks -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
variable {V A B C W : Arr (X × Bool)} {S : Arr X}
  {L R : List (Arr (X × Bool))} {a b c : Bool} {i j : X}

open CyclicCube (BitCube entry)
open Axis
variable [Fintype X] [DecidableEq X]

open CyclicCube (scale d scale_left scale_right)

omit [Fintype X] in
theorem stamp_row (S : Arr X) (f : Shapes) (e : Axis) (i j k : X) (a b c : Bool) :
    view e (stamp S f) (i,a) (j,b) (k,c)=
    (scale (view e (phys S) i j k) (onaxis e f (view e kind i j k))) a b c := by
  exact stamp_view _ _ _ _ _ _ _ _ _

omit [Fintype X] [DecidableEq X] in
theorem see_scale (r : ℤ) (e : Axis) (v : BitCube) :
    scale r (view e v) = view e (scale r v) := by cases e <;> rfl

theorem stamp_piece (hs : Cone.Table S) (f : Shapes) (e : Axis) (i j k : X) :
    scale (phys S i j k) (onaxis e f (kind i j k))=
    Cone.pieces S (onaxis e f x) (onaxis e f z) (onaxis e f y) i k j := by
  rw [onaxis,see_scale,stamp_kind hs]
  simp only [onaxis,Cone.pieces]
  split_ifs <;> first | rfl | exact (see_scale _ _ _).symm

theorem stamp_x (hs : Cone.Table S) (f : Shapes) (i j : X) (a b : Bool) :
    gram x (i,a) (j,b) (stamp S f)=Cone.lines S (f x) (f z) (f y) i j a b := by
  apply AbelianTable.reindex _ _ _ _ _ (Equiv.prodComm _ _)
  intro k l
  simp only [stamp_row,Equiv.prodComm_apply,CyclicCube.dot]
  change (∑ p : Bool, ∑ q : Bool, scale (phys S i k l) (onaxis x f (kind i k l)) a p q*
     scale (phys S j k l) (onaxis x f (kind j k l)) b p q)=_
  rw [stamp_piece hs,stamp_piece hs]
  rfl

theorem stamp_y (hs : Cone.Table S) (f : Shapes) (i j : X) (a b : Bool) :
    gram y (i,a) (j,b) (stamp S f)=Cone.columns S (onaxis y f x) (onaxis y f z)
      (onaxis y f y) i j a b := by
  apply AbelianTable.reindex _ _ _ _ _ (Equiv.refl _)
  intro k l
  simp only [stamp_row,Equiv.refl_apply,CyclicCube.dot]
  change (∑ p : Bool, ∑ q : Bool, scale (phys S k i l) (onaxis y f (kind k i l)) a p q*
     scale (phys S k j l) (onaxis y f (kind k j l)) b p q)=_
  rw [stamp_piece hs,stamp_piece hs]

theorem stamp_z (hs : Cone.Table S) (f : Shapes) (i j : X) (a b : Bool) :
    gram z (i,a) (j,b) (stamp S f)=Cone.lines (Cone.swap S) (onaxis z f x) (onaxis z f z)
      (onaxis z f y) i j a b := by
  apply AbelianTable.reindex _ _ _ _ _ (Equiv.refl _)
  intro k l
  simp only [stamp_row,Equiv.refl_apply,CyclicCube.dot]
  have he (r : X) : scale (view z (phys S) r k l) (onaxis z f (view z kind r k l))=
      Cone.pieces (Cone.swap S) (onaxis z f x) (onaxis z f z) (onaxis z f y) r k l := by
    change scale (phys S k l r) (onaxis z f (kind k l r))=_
    rw [stamp_piece hs]
    unfold Cone.pieces
    by_cases h : k=r
    · subst k;simp only [ite_true]
    simp only [ite_eq_right h,ite_eq_right (Ne.symm h),Cone.swap]
  simp only [he]

end
end Atlas

end

section

/-! ## Contribution of the exceptional lines -/

namespace Cone
open Finset CyclicCube
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {X : Type} [Fintype X] [DecidableEq X] {i j k l r s : X} {a b : Bool}

variable {S : Cube X} {v u w : BitCube}

def loss (v u : BitCube) (a b : Bool) :=
  dot v u a b+dot u v a b-d a b

theorem outside_cost (hs : Outer S) (hv : Good v) (hu : Good u) (hw : Good w)
    (hu' : ∀ {a b : Bool}, a≠b → loss v u a b=0) (h : (i,a) ≠ (j,b)) : lines S v u w i j a b=loss v u a b := by
  by_cases h₁ : i=j
  · subst j
    have hab : a≠b := fun e => h (by rw [e])
    rw [show loss v u a b=0 from hu' hab]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => diagonal hv hu hw hab _ _ _ _
  have hx := hs.off i j h₁
  unfold gram at hx
  simp only [lines,line hs hu i j h₁,sum_add_distrib,←sum_mul,hx,sum_ite_eq',
    mem_univ,ite_true,one_mul]
  unfold loss;ring

theorem inside_cost (hs : Table S) (hv : Good v) (hu : Good u) (hw : Good w)
    (hu' : ∀ {a b : Bool}, a≠b → loss v w a b=0)
    (h : (i,a) ≠ (j,b)) : columns S v u w i j a b=loss v w a b := by
  by_cases h₁ : i=j
  · subst j
    have hab : a≠b := fun e => h (by rw [e])
    rw [show loss v w a b=0 from hu' hab]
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
  unfold loss;ring

end
end Cone

end

section

/-! ## Which mask occurs on the exceptional line -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
variable {V A B C W : Arr (X × Bool)} {S : Arr X}
  {L R : List (Arr (X × Bool))} {a b c : Bool} {i j : X}

open CyclicCube (BitCube entry)
open Axis
variable [Fintype X] [DecidableEq X]

def lineKind (d : Axis) := if d=y then y else z

end
end Atlas

end

section

/-! ## Linearity of the substitution -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
variable {V A B C W : Arr (X × Bool)} {S : Arr X}
  {L R : List (Arr (X × Bool))} {a b c : Bool} {i j : X}

open CyclicCube (BitCube entry)
open Axis
variable [Fintype X] [DecidableEq X]

def uniformMask (w : ℕ) : Shapes := fun _ => entry w

omit [Fintype X] in
theorem stamp_sub (S : Arr X) (f g : Shapes) : stamp S (f-g)=stamp S f-stamp S g := by
  funext i j k
  simp only [Pi.sub_apply,stamp,mul_sub]

omit [Fintype X] in
theorem stamp_add (S : Arr X) (f g : Shapes) : stamp S (f+g)=stamp S f+stamp S g := by
  funext i j k
  simp only [Pi.add_apply,stamp,mul_add]

theorem gram_stamp (S : Arr X) (f : Shapes) (d : Axis) (i j : X) (a b : Bool) :
    gram d (i,a) (j,b) (stamp S f) =
     ∑ k, ∑ l, view d (phys S) i k l*(view d (phys S) j k l *
      CyclicCube.dot (onaxis d f (view d kind i k l)) (onaxis d f (view d kind j k l)) a b) := by
  apply AbelianTable.reindex _ _ _ _ _ (Equiv.refl _)
  intro k l
  simp only [stamp_row,Equiv.refl_apply]
  exact (CyclicCube.scale_left _ _ _ _ _).trans
    (congrArg (_ * ·) (CyclicCube.scale_right _ _ _ _ _))

end
end Atlas

end

section

/-! ## Replacing both constant bit triples -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (Good good_three)
open Loose (Compatible Mix)
variable {V A B C W : Arr (X × Bool)} {S : Arr X}
  {L R : List (Arr (X × Bool))} {a b c : Bool} {i j : X}

def Tip (V : Arr (X × Bool)) (S : Arr X) :=
  ∀ d : Axis, ∀ i j k : X, ∀ a : Bool, view d V (i,a) (j,a) (k,a)=view d S i j k

theorem cone_tip [DecidableEq X] (S : Arr X) (h : ∀ i j, S i i j=1) :
    Tip (Cone.cube S) (fun i j k => S i k j) := by
  intro d i j k a
  cases d <;> cases a <;>
    simp only [view,Cone.cube,Cone.pieces,CyclicCube.V,CyclicCube.A,CyclicCube.B] <;> split_ifs <;>
    subst_vars <;> simp +decide [h,CyclicCube.scale,CyclicCube.entry]

def change (v : ℤ) (hv : v=1 ∨ v= -1) (u : Atom D) (i j k : Bool) : Atom (D ⊕ Bool) :=
  if i=j ∧ i=k then u.map Sum.inl else ⟨Sum.inr (decide (wt i j k%2=0)), v,hv⟩

def tips (h : Signed V) (Z : Cube X D) : Cube (X × Bool) (D ⊕ Bool) :=
  fun i j k => change (V i j k) (h _ _ _) (Z i.1 j.1 k.1) i.2 j.2 k.2

theorem tip_view (h : Signed V) (Z : Cube X D) (d : Axis) (i j k : X × Bool) :
    view d (tips h Z) i j k =
    change (view d V i j k) (h.see d _ _ _) (view d Z i.1 j.1 k.1) i.2 j.2 k.2 := by
  rcases i with ⟨i,a⟩; rcases j with ⟨j,b⟩; rcases k with ⟨k,c⟩
  cases d <;> cases a <;> cases b <;> cases c <;> rfl

theorem change_same {v w : ℤ} (hv : v=1 ∨ v= -1) (hw : w=1 ∨ w= -1)
    (u z : Atom D) (a c g : Bool) :
    dot (change v hv u a c g) (change w hw z a c g)=
      (v*w+(if a=c ∧ a=g then dot u z-v*w else 0)) := by
  by_cases hn : a=c ∧ a=g
  · rw [change,change,ite_eq_left hn,ite_eq_left hn,ite_eq_left hn,
      map_dot (Sum.inl_injective)]
    ring
  simp [hn,dot,change]

theorem change_diff {v w : ℤ} (hv : v=1 ∨ v= -1) (hw : w=1 ∨ w= -1)
    (u z : Atom D) (a b c g : Bool) (h : a≠b) :
    dot (change v hv u a c g) (change w hw z b c g)=0 := by
  cases a <;> cases b <;> cases c <;> cases g <;> simp_all [wt,dot,change,Atom.map]

variable [Fintype X] {Z : Cube X D}

def loss (V : Arr (X × Bool)) (Z : Cube X D) (d : Axis) (i j : X) (a : Bool) :=
  ∑ k : X × Bool, ∑ l : X × Bool, if a=k.2 ∧ a=l.2 then
    dot (view d Z i k.1 l.1) (view d Z j k.1 l.1)-
    view d V (i,a) k l * view d V (j,a) k l else 0

theorem loss_val (hs : Tip V S) (d : Axis) (i j : X) (a : Bool) :
    loss V Z d i j a = plane (view d Z) i j-gram d i j S := by
  unfold loss
  simp only [Fintype.sum_prod_type]
  rw [merge]
  cases a <;> simp [hs d i,hs d j,gram,plane,Lift.dot,sum_sub_distrib]

theorem tip_same (hv : Signed V) (hs : Tip V S) (Z : Cube X D) (d : Axis) (i j : X) (a : Bool) :
    plane (view d (tips hv Z)) (i,a) (j,a)=gram d (i,a) (j,a) V+
      (plane (view d Z) i j-gram d i j S) := by
  rw [← loss_val hs d i j a]
  simp only [plane,tip_view,change_same,sum_add_distrib,gram,Lift.dot,loss]

theorem tip_net (B : Book (D ⊕ Bool) m) (hv : HadamardCube V) (hs : Tip V S)
    (hz : flat Z) (d : Axis) (i j : X) (a b : Bool) (h : (i,a)≠(j,b)) :
    net (B.batch (tips hv.1 Z)) d (i,a) (j,b) = if a=b then -(m:ℤ)*gram d i j S else 0 := by
  rw [B.effect]
  by_cases hab : a=b
  · subst b
    have hij : i≠j := fun e => h (by rw [e])
    have he : gram d (i,a) (j,a) V=0 := by simpa [net] using (singleton hv).2 d _ _ h
    simp [tip_same hv.1 hs,hz.see d i j hij, he]
  rw [ite_eq_right hab]
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
  rw [tip_view hv.1 Z,tip_view hv.1 Z]
  exact change_diff _ _ _ _ a b _ _ hab

end
end Atlas

end
