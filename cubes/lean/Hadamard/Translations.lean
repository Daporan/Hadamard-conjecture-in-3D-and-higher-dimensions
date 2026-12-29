module

public import Hadamard.Encoding

@[expose] public section

/-!
# Perfect binary arrays, translation families and substitution
-/

section

/-! ## Substitution of an orthogonal family -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)

def Deck [Fintype X] (B : D → Arr X) :=
  (∀ t, Signed (B t)) ∧ ∀ (d : Axis) (s t : D) (a b : X), (s,a)≠(t,b) →
    ∑ i, ∑ j, view d (B s) a i j * view d (B t) b i j=0

variable {B : D → Arr X} {U : Cube Y D}

def put (B : D → Arr X) (U : Cube Y D) : Arr (Y × X) :=
  fun i j k => (U i.1 j.1 k.1).s * B (U i.1 j.1 k.1).col i.2 j.2 k.2

theorem put_view (B : D → Arr X) (U : Cube Y D) (d : Axis) (i j k : Y × X) :
    view d (put B U) i j k =
    (view d U i.1 j.1 k.1).s * view d (B (view d U i.1 j.1 k.1).col) i.2 j.2 k.2 := by
  cases d <;> rfl

variable [Fintype X]

theorem Deck.restrict (h : Deck B) (e : E ↪ D) : Deck (fun x => B (e x)) := by
  refine ⟨fun _ => h.1 _,fun d s t i j hst => h.2 _ _ _ _ _ ?_⟩
  exact fun g => hst (Prod.ext (e.injective (congrArg Prod.fst g)) (Prod.mk.inj g).2)

theorem Deck.unit (h : Deck B) (U : Cube Y D) : Signed (put B U) := by
  intro i j k
  rcases (U i.1 j.1 k.1).unit with hu|hu <;>
    rcases h.1 (U i.1 j.1 k.1).col i.2 j.2 k.2 with he|he <;> simp [put,hu,he]

theorem Deck.inner (h : Deck B) (d : Axis) (u v : Atom D) (i j : X) :
    (∑ k, ∑ l, (u.s * view d (B u.col) i k l)*(v.s * view d (B v.col) j k l)) =
      dot u v * (if i=j then (Fintype.card X:ℤ)^2 else 0) := by
  have he (k l : X) :
      (u.s * view d (B u.col) i k l)*(v.s * view d (B v.col) j k l) =
      (u.s*v.s)*(view d (B u.col) i k l * view d (B v.col) j k l) := by ring
  simp only [he,← mul_sum]
  by_cases hh : (u.col,i)=(v.col,j)
  · obtain ⟨hc,hi⟩ := Prod.mk.inj hh
    subst j
    have hu (k l : X) : view d (B v.col) i k l * view d (B v.col) i k l=1 := by
      rcases (h.1 v.col).see d i k l with hh|hh <;> simp [hh]
    simp [hc,dot,hu,pow_two]
  rw [h.2 _ _ _ _ _ hh]
  simp only [Prod.mk.injEq,not_and] at hh
  by_cases hu : u.col=v.col
  · rw [ite_eq_right (hh hu),mul_zero,mul_zero]
  simp [dot,hu]

variable [Fintype Y]

theorem Deck.compute (h : Deck B) (U : Cube Y D) (d : Axis) (i j : Y × X) :
    gram d i j (put B U) = plane (view d U) i.1 j.1 *
      (if i.2=j.2 then (Fintype.card X:ℤ)^2 else 0) := by
  simp only [gram,Lift.dot,Fintype.sum_prod_type,put_view]
  refine Eq.trans (sum_congr rfl fun _ _ => sum_comm) ?_
  simp only [h.inner,←sum_mul,plane]

theorem Deck.cube (h : Deck B) (hu : flat U) : HadamardCube (put B U) := by
  have hv (d : Axis) (i j : Y × X) (hh : i≠j) : gram d i j (put B U)=0 := by
    rw [h.compute]
    by_cases hw : i.2=j.2
    · rw [hu.see d _ _ (fun g => hh (Prod.ext g hw)),zero_mul]
    rw [ite_eq_right hw,mul_zero]
  exact ⟨h.unit _,hv .x,hv .y,hv .z⟩

theorem Deck.exists (h : Deck B) (hu : flat U) : HasCube (Fintype.card X * Fintype.card Y) := by
  let e : Fin (Fintype.card X * Fintype.card Y) ≃ Y × X :=
    Fintype.equivOfCardEq (by simp [mul_comm])
  exact ⟨_,(h.cube hu).pullback e⟩

end
end Atlas

end

section

/-! ## A family obtained by translations -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open Axis

variable [AddCommGroup X]

def offset (g : D → X) (d : Axis) (s : D) (a : X) : X × X :=
  match d with
  | x => (g s+a,-g s)
  | y => (g s,-g s+a)
  | z => (g s+a,-g s+a)

def sideways (X : Type) [AddCommGroup X] (d : Axis) : X × X ≃ X × X :=
  match d with
  | x => ⟨fun t => (t.2,t.1+t.2),fun t => (t.2-t.1,t.1),
      by intro t;simp,by intro t;simp⟩
  | y => ⟨fun t => (t.1+t.2,t.2),fun t => (t.1-t.2,t.2),
      by intro t;simp,by intro t;simp⟩
  | z => Equiv.refl _

def sheets (g : D → X) (A : X × X → ℤ) (s : D) : Arr X :=
  fun i j k => A (g s+i+k, -g s+j+k)

theorem read_sheet (g : D → X) (A : X × X → ℤ) (d : Axis) (s : D) (i j k : X) :
    view d (sheets g A s) i j k=A (offset g d s i+sideways X d (j,k)) := by
  cases d <;> simp only [sheets,view,offset,sideways,Equiv.coe_fn_mk,Equiv.refl_apply,
    Prod.mk_add_mk] <;> congr 2 <;> abel

variable {g : D → X}

theorem distinct_offset (hg : Function.Injective (fun i => g i+g i)) (d : Axis)
    (s t : D) (i j : X) (he : offset g d s i=offset g d t j) : (s,i)=(t,j) := by
  have hi : Function.Injective g := fun a b ha => hg (by simp only [ha])
  cases d <;> simp only [offset,Prod.mk.injEq] at he
  · have hs : s=t := hi (neg_injective he.2)
    subst t;exact Prod.ext rfl (add_left_cancel he.1)
  · have hs := hi he.1
    subst t;exact Prod.ext rfl (add_left_cancel he.2)
  have hs : s=t := by
    apply hg
    calc g s+g s = (g s+i)-(-g s+i) := by abel
         _ = (g t+j)-(-g t+j) := by rw [he.1,he.2]
         _ = g t+g t := by abel
  subst t;exact Prod.ext rfl (add_left_cancel he.1)

variable [Fintype X] {A : X × X → ℤ}

def binary (A : X × X → ℤ) := ∀ p, A p=1 ∨ A p= -1

def autocorr (A : X × X → ℤ) (h : X × X) := ∑ p, A p*A (h+p)

def PBA (A : X × X → ℤ) := binary A ∧ ∀ h, h≠0 → autocorr A h=0

theorem sheet_cross (g : D → X) (A : X × X → ℤ) (d : Axis) (s t : D) (a b : X) :
    (∑ i, ∑ j, view d (sheets g A s) a i j * view d (sheets g A t) b i j)=
    autocorr A (offset g d t b-offset g d s a) := by
  let e := (sideways X d).trans (Equiv.addLeft (offset g d s a))
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  rintro ⟨i,j⟩
  simp only [read_sheet,e,Equiv.trans_apply,Equiv.coe_addLeft]
  rw [←add_assoc,sub_add_cancel]

theorem PBA.deck (ha : PBA A) (hg : Function.Injective (fun i => g i+g i)) : Deck (sheets g A) := by
  refine ⟨fun _ _ _ _ => ha.1 _,fun d s t i j h => ?_⟩
  rw [sheet_cross]
  exact ha.2 _ (sub_ne_zero.mpr (fun e => h (distinct_offset hg _ _ _ _ _ e.symm)))

end
end Atlas

end

section

/-! ## Two binary coordinates and correlations at a shift -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

abbrev Digit := ZMod 2
abbrev Face (X : Type) := X → Digit → Digit → ℤ

variable [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
  {A : Face X} {B : Face Y}

def phase (A : Face X) (h : X) (r i j : Digit) :=
  ∑ x, ∑ b, A x b i * A (h+x) (r+b) j

def normAC (A : Face X) (h : X) (r s : Digit) :=
  ∑ i, phase A h r i (s+i)

structure Reversible (A : Face X) : Prop where
  sign : ∀ x i j, A x i j=1 ∨ A x i j= -1
  even : ∀ x i j, A (-x) i j=A x i j
  zero : ∀ h r s, (h,r,s)≠0 → normAC A h r s=0

theorem two_sum (f : Digit → ℤ) : ∑ i, f i=f 0+f 1 := by
  have he : (univ:Finset Digit)={0,1} := by decide
  rw [he,sum_pair (by decide : (0:Digit)≠1)]

theorem Reversible.symm (ha : Reversible A) (h : X) (r i j : Digit) :
    phase A h r i j=phase A h r j i := by
  refine Fintype.sum_equiv (Equiv.subLeft (-h)) _ _ (fun x => ?_)
  refine Fintype.sum_equiv (Equiv.addLeft r) _ _ (fun b => ?_)
  simp only [Equiv.subLeft_apply,Equiv.coe_addLeft,show -h-x= -(h+x) by abel,
    show h+ -(h+x)= -x by abel, show r+(r+b)=b by revert r b;decide,ha.even,mul_comm]

theorem Reversible.separate (ha : Reversible A) (h : X) (r : Digit) :
    phase A h r 0 1=0 ∧ phase A h r 1 0=0 := by
  have he := ha.zero h r 1 (by intro e;have hh : (1:Digit)=0 := congrArg (fun t => t.2.2) e;revert hh;decide)
  rw [normAC,two_sum,add_zero,show (1:Digit)+1=0 by decide] at he
  have := ha.symm h r 0 1
  omega

theorem face_diag (A : Face X) (h : X) (r : Digit) :
    normAC A h r 0=phase A h r 0 0+phase A h r 1 1 := by
  rw [normAC,two_sum,zero_add,zero_add]

def weld (a b c d : ℤ) := if a=b then a*c else a*d

theorem weld_sign {a b c d : ℤ} (ha : a=1 ∨ a= -1)
    (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1) :
    weld a b c d=1 ∨ weld a b c d= -1 := by
  unfold weld
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    split <;> decide

theorem weld_twice {a b : ℤ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (c d : ℤ) :
    2*weld a b c d=a*c+b*c+a*d-b*d := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [weld] <;> ring

def turyn (A : Face X) (B : Face Y) : Face (X × Y) :=
  fun p i j => weld (A p.1 i 0) (A p.1 i 1) (B p.2 j 0) (B p.2 j 1)

end
end Atlas

end

section

/-! ## Turyn composition -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}
variable [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
  {A : Face X} {B : Face Y}

theorem coupling (hb : Reversible B) (k : Y) (s : Digit)
    {a b c d : ℤ} (ha : a=1 ∨ a= -1) (ha' : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1) :
   (∑ y, ∑ i, 4*(weld a b (B y i 0) (B y i 1)*
      weld c d (B (k+y) (s+i) 0) (B (k+y) (s+i) 1))) =
      (a+b)*(c+d)*phase B k s 0 0 + (a-b)*(c-d)*phase B k s 1 1 := by
  have he (y i) : 4*(weld a b (B y i 0) (B y i 1)*
      weld c d (B (k+y) (s+i) 0) (B (k+y) (s+i) 1))=
      (a+b)*(c+d)*(B y i 0 * B (k+y) (s+i) 0)+
      (a+b)*(c-d)*(B y i 0 * B (k+y) (s+i) 1)+
      (a-b)*(c+d)*(B y i 1 * B (k+y) (s+i) 0)+
      (a-b)*(c-d)*(B y i 1 * B (k+y) (s+i) 1) := by
    rw [show ∀ x y : ℤ, 4*(x*y)=(2*x)*(2*y) by intros;ring,weld_twice ha ha',weld_twice hc hd]
    ring
  simp only [he,sum_add_distrib,←mul_sum]
  obtain ⟨hl,hr⟩ := hb.separate k s
  rw [phase] at hl hr
  rw [hl,hr,mul_zero,mul_zero,add_zero,add_zero]
  rfl

theorem plus_minus (ha : Reversible A) (h : X) (r : Digit) :
    (∑ x, ∑ i, (A x i 0+A x i 1)*(A (h+x) (r+i) 0+A (h+x) (r+i) 1))=normAC A h r 0 ∧
    (∑ x, ∑ i, (A x i 0-A x i 1)*(A (h+x) (r+i) 0-A (h+x) (r+i) 1))=normAC A h r 0 := by
  obtain ⟨hl,hr⟩ := ha.separate h r
  simp only [phase] at hl hr
  simp only [face_diag,phase,add_mul,mul_add,sub_mul,mul_sub,sum_add_distrib,sum_sub_distrib,
    hl,hr,sub_zero,add_zero]
  constructor <;> ring

theorem turyn_norm (ha : Reversible A) (hb : Reversible B) (h : X) (k : Y) (r s : Digit) :
    4*normAC (turyn A B) (h,k) r s=normAC A h r 0 * normAC B k s 0 := by
  conv_lhs => simp only [normAC,phase,turyn,Fintype.sum_prod_type,Prod.mk_add_mk,mul_sum]
  conv_lhs => rw [sum_comm]
  have hw (x : X) : (∑ i, ∑ y, ∑ b, 4*(weld (A x b 0) (A x b 1) (B y i 0) (B y i 1) *
      weld (A (h+x) (r+b) 0) (A (h+x) (r+b) 1) (B (k+y) (s+i) 0) (B (k+y) (s+i) 1))) =
      ∑ b, ((A x b 0+A x b 1)*(A (h+x) (r+b) 0+A (h+x) (r+b) 1)*phase B k s 0 0+
        (A x b 0-A x b 1)*(A (h+x) (r+b) 0-A (h+x) (r+b) 1)*phase B k s 1 1) := by
    rw [sum_comm]
    conv_lhs =>
      arg 2;ext y;rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => coupling hb k s (ha.sign _ _ _) (ha.sign _ _ _)
      (ha.sign _ _ _) (ha.sign _ _ _)
  simp only [hw,sum_add_distrib,← sum_mul]
  rw [(plus_minus ha h r).1,(plus_minus ha h r).2,←mul_add,←face_diag]

end
end Atlas

end

section

/-! ## Preserving symmetry under simultaneous negation -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}
variable [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
  {A : Face X} {B : Face Y}

theorem Reversible.combine (ha : Reversible A) (hb : Reversible B) :
    Reversible (turyn A B) := by
  refine ⟨fun _ _ _ => weld_sign (ha.sign _ _ _) (hb.sign _ _ _) (hb.sign _ _ _),
    fun ⟨x,y⟩ i j => ?_,fun ⟨h,k⟩ r s hh => ?_⟩
  · simp [turyn,ha.even,hb.even]
  have hw := turyn_norm ha hb h k r s
  by_cases hu : (h,r,(0:Digit))=0
  · have hv : (k,s,(0:Digit))≠0 := by
      intro he
      simp only [ne_eq,Prod.mk_eq_zero] at hu he hh
      tauto
    rw [hb.zero _ _ _ hv,mul_zero] at hw
    omega
  rw [ha.zero _ _ _ hu,zero_mul] at hw
  omega

theorem Reversible.pull (ha : Reversible A) (e : Y ≃+ X) :
    Reversible (fun y => A (e y)) := by
  refine ⟨fun _ _ _ => ha.sign _ _ _,by intros;simp [ha.even],fun h r s hh => ?_⟩
  have he : (e h,r,s)≠0 := by simpa [Prod.mk_eq_zero] using hh
  refine Eq.trans ?_ (ha.zero _ _ _ he)
  refine sum_congr rfl fun i _ => Fintype.sum_equiv e.toEquiv _ _ fun y => ?_
  simp only [map_add]
  rfl

def lay (A : Face (X × X)) (p : (X × Digit) × (X × Digit)) :=
   A (p.1.1,p.2.1) p.1.2 p.2.2

theorem sheet_ac (A : Face (X × X)) (h : X × X) (r s : Digit) :
    autocorr (lay A) ((h.1,r),(h.2,s))=normAC A h r s := by
  let e := AddEquiv.prodProdProdComm X Digit X Digit
  have he : autocorr (lay A) ((h.1,r),(h.2,s)) =
    ∑ p : (X × X) × Digit × Digit, A p.1 p.2.1 p.2.2 * A (h+p.1) (r+p.2.1) (s+p.2.2) := by
    refine Fintype.sum_equiv e.toEquiv _ _ ?_
    rintro ⟨⟨x,a⟩,⟨y,b⟩⟩
    rfl
  rw [he,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, normAC, phase]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem Reversible.perfect {A : Face (X × X)} (ha : Reversible A) : PBA (lay A) := by
  refine ⟨fun _ => ha.sign _ _ _,?_⟩
  rintro ⟨⟨i,r⟩,⟨j,s⟩⟩ h
  refine (sheet_ac A (i,j) r s).trans (ha.zero _ _ _ ?_)
  simp only [ne_eq,Prod.mk_eq_zero] at h ⊢
  tauto

end
end Atlas

end

section

/-! ## The ternary construction and its products -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (HasCube)

def Rich (n : ℕ) : Prop :=
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Fintype X), Fintype.card X=n ∧
  Function.Injective (fun i : X => i+i) ∧ ∃ A : Face (X × X), Reversible A

theorem Rich.mul (hm : Rich m) (hn : Rich n) : Rich (m*n) := by
  obtain ⟨X,hx,fx,rfl,hi,A,ha⟩ := hm
  obtain ⟨Y,hy,fy,rfl,hj,B,hb⟩ := hn
  refine ⟨X × Y,inferInstance,inferInstance,Fintype.card_prod X Y,?_,_,
     (ha.combine hb).pull (AddEquiv.prodProdProdComm X Y X Y)⟩
  intro u v h
  exact Prod.ext (hi (congrArg Prod.fst h)) (hj (congrArg Prod.snd h))

theorem Rich.insert [Fintype D] [Fintype Y] (hm : Rich m) (hd : Fintype.card D≤m)
    {U : Cube Y D} (hu : flat U) : HasCube (2*m*Fintype.card Y) := by
  obtain ⟨X,hx,fx,rfl,hi,A,ha⟩ := hm
  let g : X → X × Digit := fun i => (i,0)
  have he : Function.Injective (fun i => g i+g i) := fun _ _ h => hi (congrArg Prod.fst h)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hd
  simpa only [Fintype.card_prod,Digit,ZMod.card,mul_comm (Fintype.card X) 2] using
    ((ha.perfect.deck he).restrict e).exists hu

def tripleFace (p : ZMod 3 × ZMod 3) (a b : Digit) : ℤ :=
   let ons := if a=0 then (if b=0 then p.1=0 else p.2=0)
       else (if b=0 then p.1=p.2 else p.1= -p.2)
   if ons then (if a*b=0 then -1 else 1) else (if a*b=0 then 1 else -1)

theorem tripleGood : Reversible tripleFace := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y⟩ r s
    revert x y r s
    decide +kernel
  · rintro ⟨x,y⟩ r s
    revert x y r s
    decide +kernel
  rintro ⟨x,y⟩ r s
  simp only [normAC,phase,Fintype.sum_prod_type]
  revert x y r s
  decide +kernel

theorem three_rich : Rich 3 := by
  refine ⟨ZMod 3,inferInstance,inferInstance,ZMod.card _,?_,_,tripleGood⟩
  intro i j
  revert i j
  decide

theorem Rich.succ_pow (hm : Rich m) (k : ℕ) : Rich (m^(k+1)) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ];exact ih.mul hm

end
end Atlas

end

section

/-! ## Substituting a word of the required length -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (HasCube)

theorem Rich.words (hm : Rich m) (hn : 0<n) (hw : Perfect n r) (hr : r≤m) :
    HasCube (2*m*n) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨U,hu⟩ := hw.tensor
  simpa only [ZMod.card] using hm.insert (by rwa [Fintype.card_fin]) hu

end
end Atlas

end
