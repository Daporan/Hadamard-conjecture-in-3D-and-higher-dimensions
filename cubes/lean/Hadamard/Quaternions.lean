module

public import Hadamard.Gluing
public import Hadamard.LengthSets

@[expose] public section

/-!
# The remaining boxes, quaternion actions and assembly
-/

section

/-! ## Signed quaternion actions and an exchange of arguments -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

/- Left multiplication by 1, i, j, k, in the real quaternion basis. -/
abbrev Kind := Bool × Bool

def act (a x : Kind) : Kind := (a.1 ^^ x.1, a.2 ^^ x.2)
def sign (a x : Kind) := pm ((a.1 && x.1) ^^ (a.2 && x.2) ^^ (a.2 && x.1))

def metric (a b x y : Kind) := if act a x=act b y then sign a x*sign b y else 0
theorem same (a x y : Kind) : metric a a x y = if x=y then 1 else 0 := by
   revert a x y;decide +kernel

theorem swap (a b x y : Kind) (hn : a≠b) : metric a b x y = -metric a b y x := by
   revert a b x y;decide +kernel

variable [AddCommGroup X]
def signed (a : Bool) (x : X) := if a then -x else x

def involute (a : Bool) : X ≃ X :=
   if a then Equiv.neg X else Equiv.refl X

theorem inv_val (a : Bool) (x : X) : involute a x = signed a x := by
   cases a <;> rfl

theorem signed_inj (a : Bool) : Function.Injective (signed a : X → X) := by
   simpa only [Function.Injective,inv_val] using (involute (X:=X) a).injective

def address (h : X × Kind) (i j : X) := h.1 + signed h.2.1 i + signed h.2.2 j

/- Interchange the two affine forms. This uses no division by two. -/
def reflect (a b : Bool) (d : X) : X ≃ X :=
    if a=b then Equiv.refl X else Equiv.subLeft (signed a d)

def exchange (h g : X × Kind) : X × X ≃ X × X :=
   Equiv.prodCongr (reflect h.2.1 g.2.1 (g.1-h.1))
     (reflect h.2.2 g.2.2 (if h.2.1=g.2.1 then g.1-h.1 else 0))

theorem exchange_addr (h g : X × Kind) (hn : h.2 ≠ g.2) (i j : X) :
    address h (exchange h g (i,j)).1 (exchange h g (i,j)).2 = address g i j ∧
    address g (exchange h g (i,j)).1 (exchange h g (i,j)).2 = address h i j := by
   rcases h with ⟨x,(_|_),(_|_)⟩
   all_goals rcases g with ⟨y,(_|_),(_|_)⟩
   all_goals simp [address,exchange,reflect,signed] at hn ⊢
   all_goals constructor <;> abel

end
end Atlas.Bridge.Quat

end

section

/-! ## The two binary matrices and the side-two cube -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

/- Signed permutations on a group of four symbols, and a binary factor
   whose two rows remain disjoint from the plane space of the inner cube. -/

def sym (t : Tr) : Kind := (decide (t=1), decide (t=2))
theorem sym_inj : Function.Injective sym := by unfold Function.Injective;decide +kernel

def perm (a : Kind) : Kind ≃ Kind := ⟨act a,act a,
   by revert a;decide +kernel,by revert a;decide +kernel⟩

theorem act_same (a b x : Kind) : act a x=act b x → a=b := by
   revert a b x;decide +kernel

theorem act_reverse (a b x : Kind) :
    act b (perm (act a b) x) = act a x ∧ act a (perm (act a b) x)=act b x := by
   revert a b x;decide +kernel

theorem act_opposite (a b x : Kind) (h : a≠b) :
    sign a x*sign b x= -(sign b (perm (act a b) x)*sign a (perm (act a b) x)) := by
   revert a b x;decide +kernel

def tile (b : Digit) (u v : Bool) :=
  pm (u ^^ ((decide (b=1)) && u) ^^ ((u ^^ (decide (b=1))) && v))
def tri (i j k : Bool) := pm ((i && j) ^^ (j && k) ^^ (k && i))

theorem tile_frame (b : Digit) : Frame (tile b) := by
  refine ⟨fun _ _ => pm_unit _,?_,?_⟩ <;> revert b <;> decide +kernel

theorem tile_gap (a b : Digit) (h : a≠b) : ip (tile a) (tile b)=0 := by
   unfold ip;revert a b;decide +kernel

theorem tri_good : Good tri := by
   refine ⟨fun _ _ _ => pm_unit _,?_,?_,?_⟩ <;> unfold Rows ip <;> decide +kernel

theorem tile_away (b : Digit) (i : Bool) : ip (tile b) (tri i)=0 := by
   unfold ip;revert b i;decide +kernel

theorem tri_rot : turn tri=tri := by
   funext i j k
   revert i j k
   decide +kernel

theorem Frame.row_eq [Fintype X] {H : X → X → ℤ} (h : Atlas.Bridge.Frame H) (i j : X) :
   (∑ u, H i u*H j u) = if i=j then (Fintype.card X:ℤ) else 0 := by
   split
   · subst j;simp [fun k => (h.sign i k).sq]
   exact h.row _ _ ‹_›

theorem Frame.col_eq [Fintype X] {H : X → X → ℤ} (h : Atlas.Bridge.Frame H) (i j : X) :
   (∑ u, H u i*H u j) = if i=j then (Fintype.card X:ℤ) else 0 := by
   split
   · subst j;simp [fun k => (h.sign k i).sq]
   exact h.col _ _ ‹_›

end
end Atlas.Bridge.Quat

end

section

/-! ## Acting on four groups of rows -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

abbrev Node (Z : Type) := Kind × Z
abbrev Slot (Z : Type) := Node Z × Z

def action (a : Kind) (i : Node Z) : Node Z := (act a i.1,i.2)
def rect (a : Kind) (Z : Type) := Equiv.prodCongr (perm a) (Equiv.refl Z)
def spin (M : Node Z → Node Z → ℤ) (a : Kind) (i j : Node Z) :=
  sign a i.1 * M (action a i) j

theorem action_inj (a : Kind) : Function.Injective (action a : Node Z → Node Z) :=
  (rect a Z).injective

variable [Fintype Z] {M : Node Z → Node Z → ℤ}

theorem spin_rows (h : Frame M) (a b : Kind) (i j : Node Z) :
   (∑ k, spin M a i k*spin M b j k)=
      ((if i.2=j.2 then (Fintype.card (Node Z):ℤ) else 0)*metric a b i.1 j.1) := by
   have ht (k : Node Z) : spin M a i k*spin M b j k =
       sign a i.1*sign b j.1*(M (action a i) k*M (action b j) k) := by unfold spin;ring
   simp only [ht,←mul_sum,Frame.row_eq h,action,Prod.mk.injEq,metric]
   split_ifs <;> first | ring1 | tauto

theorem spin_columns (h : Frame M) (a : Kind) (i j : Node Z) :
   (∑ k, spin M a k i*spin M a k j) = if i=j then (Fintype.card (Node Z):ℤ) else 0 := by
   have ht (k : Node Z) : spin M a k i*spin M a k j =
       M (rect a Z k) i*M (rect a Z k) j := by
     change sign a k.1*M (action a k) i * (sign a k.1*M (action a k) j) =
       M (action a k) i*M (action a k) j
     have hs : unit (sign a k.1) := pm_unit _
     rcases hs with hh|hh <;> simp only [hh,one_mul,neg_mul,neg_neg,mul_neg]
   simp_rw [ht]
   refine (Equiv.sum_comp (rect a Z) (fun k => M k i*M k j)).trans ?_
   by_cases hu : i=j <;> simp [Frame.col_eq h,hu]

theorem spin_frame (h : Frame M) (a : Kind) : Frame (spin M a) := by
   refine ⟨fun i j => unit.mul (pm_unit _) (h.sign _ _),?_,?_⟩
   · intro i j ij
     rw [spin_rows h,same]
     by_cases h : i.1=j.1
     · simp [show i.2≠j.2 from fun e => ij (Prod.ext h e)]
     simp [h]
   intro i j ij
   rw [spin_columns h,ite_eq_right ij]

theorem spin_skew_row (h : Frame M) {a b : Kind} (hn : a≠b) (i j : Node Z) :
    (∑ k, spin M a i k*spin M b j k) = -(∑ k, spin M b i k*spin M a j k) := by
   rw [spin_rows h,spin_rows h,swap _ _ _ _ hn]
   have he : metric a b j.1 i.1 = metric b a i.1 j.1 := by
     simp [metric,eq_comm,mul_comm]
   rw [he,mul_neg]

theorem spin_skew_col (M : Node Z → Node Z → ℤ) {a b : Kind} (hn : a≠b) (i j : Node Z) :
    (∑ k, spin M a k i*spin M b k j) = -(∑ k, spin M b k i*spin M a k j) := by
   rw [←sum_neg_distrib]
   apply Fintype.sum_equiv (rect (act a b) Z)
   rintro ⟨x,y⟩
   obtain ⟨he,hf⟩ := act_reverse a b x
   have h : rect (act a b) Z (x,y)=(perm (act a b) x,y) := rfl
   simp only [h,spin,action,he,hf]
   linear_combination (M (act a x,y) i*M (act b x,y) j)*act_opposite a b x hn

end
end Atlas.Bridge.Quat

end

section

/-! ## Indexing orthogonal matrices by a row and a shift -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

variable [AddCommGroup Z] [Fintype Z] {M : Node Z → Node Z → ℤ}

def hop (x : Z) := Equiv.prodCongr (Equiv.refl Kind) (Equiv.addLeft x)
def vary (M : Node Z → Node Z → ℤ) (d : Slot Z) (i j : Node Z) :=
    M d.1 i * M (hop d.2 i) j

theorem vary_frame (h : Frame M) (d : Slot Z) : Frame (vary M d) := by
   refine ⟨fun _ _ => unit.mul (h.sign _ _) (h.sign _ _),?_,?_⟩
   · intro i j ij
     have ht (k : Node Z) : vary M d i k*vary M d j k =
         M d.1 i*M d.1 j*(M (hop d.2 i) k*M (hop d.2 j) k) := by unfold vary;ring
     simp only [ht,←mul_sum,h.row _ _ ((hop d.2).injective.ne ij),mul_zero]
   intro i j ij
   have ht (k : Node Z) : vary M d k i*vary M d k j =
       M (hop d.2 k) i*M (hop d.2 k) j := by
      unfold vary
      rcases h.sign d.1 k with u|u <;> simp [u]
   simp_rw [ht]
   exact (Equiv.sum_comp (hop d.2) (fun k => M k i*M k j)).trans (h.col _ _ ij)

def grid (M : Node Z → Node Z → ℤ) (d : Slot Z) (a : Kind) :=
    spin (vary M d) a

theorem grid_frame (h : Frame M) (d : Slot Z) (a : Kind) : Frame (grid M d a) :=
    spin_frame (vary_frame h d) _

theorem grid_row (h : Frame M) (a b : Kind) (d e : Slot Z)
    (n : a≠b ∨ d.2≠e.2) (i : Node Z) :
    (∑ j, grid M d a i j * grid M e b i j)=0 := by
   have hn : hop d.2 (action a i) ≠ hop e.2 (action b i) := by
     intro g
     have ht : a=b := act_same _ _ _ (congrArg Prod.fst g)
     have hu : d.2+i.2=e.2+i.2 := congrArg Prod.snd g
     exact n.elim (fun f => f ht) (fun f => f (add_right_cancel hu))
   have ht (j : Node Z) : grid M d a i j*grid M e b i j=
       sign a i.1*sign b i.1*M d.1 (action a i)*M e.1 (action b i)*
         (M (hop d.2 (action a i)) j * M (hop e.2 (action b i)) j) := by
     unfold grid spin vary;ring
   simp only [ht,←mul_sum,h.row _ _ hn,mul_zero]

theorem grid_sep (h : Frame M) (a b : Kind) (d e : Slot Z)
    (n : (a,d)≠(b,e)) : ip (grid M d a) (grid M e b)=0 := by
   by_cases hu : a≠b ∨ d.2≠e.2
   · exact sum_eq_zero fun i _ => grid_row h _ _ _ _ hu i
   push Not at hu
   obtain ⟨rfl,he⟩ := hu
   have hd : d.1 ≠ e.1 := fun v => n (Prod.ext rfl (Prod.ext v he))
   have ht (i j : Node Z) : grid M d a i j * grid M e a i j =
       M d.1 (rect a Z i) * M e.1 (rect a Z i) := by
     have hs : unit (sign a i.1) := pm_unit _
     have hp : rect a Z i = action a i := rfl
     unfold grid spin vary; rw [he,hp]
     rcases hs with u|u <;> rcases h.sign (hop e.2 (action a i)) j with w|w <;> simp [u,w]
   have hh : ∑ i, M d.1 (rect a Z i)*M e.1 (rect a Z i)=0 :=
     (Equiv.sum_comp (rect a Z) (fun k => M d.1 k*M e.1 k)).trans (h.row _ _ hd)
   unfold ip
   simp_rw [ht]
   rw [sum_comm]
   simp only [hh,sum_const_zero]

end
end Atlas.Bridge.Quat

end

section

/-! ## Selecting three of the four actions -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

variable [AddCommGroup Z] [Fintype Z] {M : Node Z → Node Z → ℤ}

abbrev Strand (Z : Type) := Bool × Node Z
def pick (i : Six) := sym (if i.2 = 1 then -i.1 else i.1)
def move (i : Six) (x : Tr) : Six := (i.1+x,i.2)
def backward (x y : Tr) (i : Six) : Six := (-i.1-x-y,1-i.2)

theorem left_back (x y : Tr) : Function.Involutive (backward x y) := by
   unfold Function.Involutive;revert x y;decide +kernel

theorem swap_back (x y : Tr) (i : Six) :
   pick (move (backward x y i) x) = pick (move i y) ∧
   pick (move (backward x y i) y) = pick (move i x) := by
   revert x y i;decide +kernel

theorem pick_diff (i : Six) {x y : Tr} (n : x≠y) : pick (move i x) ≠ pick (move i y) := by
   revert x y i;decide +kernel

theorem move_unique (i j : Six) (x : Tr) :
    i.2=j.2 → pick (move i x) = pick (move j x) → i=j := by
   revert i j x;decide +kernel

theorem balance (f : Kind → Kind → ℤ) (h : ∀ a b, a≠b → f a b= -f b a)
    {x y : Tr} (n : x≠y) : ∑ i, f (pick (move i x)) (pick (move i y))=0 := by
   let F := fun i => f (pick (move i x)) (pick (move i y))
   have he : ∑ i, F i = -∑ i, F i := by
     rw [←sum_neg_distrib]
     apply Fintype.sum_equiv (left_back x y).toPerm
     intro i
     change F i = -F (backward x y i)
     rw [show F (backward x y i)=f (pick (move i y)) (pick (move i x)) from by
       simp only [F,(swap_back x y i).1,(swap_back x y i).2]]
     exact h _ _ (pick_diff i n)
   change ∑ i, F i=0
   omega

def wheel (M : Node Z → Node Z → ℤ) (d : Slot Z) (i : Six)
    (u v : Strand Z) : ℤ := tile i.2 u.1 v.1 * grid M d (pick i) u.2 v.2

theorem wheel_frame (h : Frame M) (d : Slot Z) (i : Six) :
    Frame (wheel M d i) := (tile_frame i.2).prod (grid_frame h _ _)

omit [AddCommGroup Z] in
theorem split_ip {T : Bool → Bool → ℤ} {B : Node Z → Node Z → ℤ}
    {U : Bool → Bool → ℤ} {D : Node Z → Node Z → ℤ} :
    ip (fun i j : Strand Z => T i.1 j.1*B i.2 j.2)
       (fun i j => U i.1 j.1*D i.2 j.2) = ip T U*ip B D :=
   tensor_eval (A:=fun _ : Unit => T) (B:=fun _ : Unit => B) (C:=fun _ : Unit => U)
      (D':=fun _ : Unit => D) ((),()) ((),())

theorem wheel_sep (h : Frame M) (d e : Slot Z) (i j : Six) (x : Tr)
    (n : (i,d)≠(j,e)) :
    ip (wheel M d (move i x)) (wheel M e (move j x))=0 := by
   unfold wheel
   rw [split_ip]
   by_cases hu : i.2=j.2
   · have hn : (pick (move i x),d)≠(pick (move j x),e) := by
       intro hv
       exact n (Prod.ext (move_unique _ _ _ hu (Prod.mk.inj hv).1) (Prod.mk.inj hv).2)
     rw [grid_sep h _ _ _ _ hn,mul_zero]
   rw [tile_gap _ _ (show (move i x).2≠(move j x).2 from hu),zero_mul]

end
end Atlas.Bridge.Quat

end

section

/-! ## Cancellation of the mixed products -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

variable [AddCommGroup Z] [Fintype Z] {M : Node Z → Node Z → ℤ}

theorem row_factors [Fintype X] [Fintype Y] (f g : X → ℤ) (u v : Y → ℤ) :
    (∑ i : X × Y, f i.1*u i.2 * (g i.1*v i.2)) =
       (∑ a, f a*g a)*(∑ b, u b*v b) := by
   simp only [Fintype.sum_prod_type]
   rw [Finset.sum_mul]
   simp only [Finset.mul_sum]
   exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem row_pair (h : Frame M) (d : Slot Z) (u v : Strand Z)
    {x y : Tr} (n : x≠y ∨ u≠v) :
    (∑ i, ∑ k, wheel M d (move i x) u k * wheel M d (move i y) v k)=0 := by
   by_cases hx : x=y
   · subst y
     exact sum_eq_zero fun _ _ => (wheel_frame h _ _).row _ _ (n.resolve_left (by simp))
   let F := fun a b => ∑ j, grid M d a u.2 j * grid M d b v.2 j
   have hf : ∀ a b, a≠b → F a b= -F b a :=
     fun _ _ ha => spin_skew_row (vary_frame h d) ha _ _
   let R := if u.1=v.1 then (2:ℤ) else 0
   have he (i : Six) :
       (∑ k, wheel M d (move i x) u k * wheel M d (move i y) v k) =
        R*F (pick (move i x)) (pick (move i y)) := by
     refine (row_factors (tile i.2 u.1) (tile i.2 v.1)
       (grid M d (pick (move i x)) u.2) (grid M d (pick (move i y)) v.2)).trans ?_
     by_cases hu : u.1=v.1 <;> simp only [Frame.row_eq (tile_frame i.2),hu,R,F,Fintype.card_bool,Nat.cast_ofNat,↓reduceIte]
   simp_rw [he]
   rw [←mul_sum,balance _ hf hx,mul_zero]

theorem col_pair (h : Frame M) (d : Slot Z) (u v : Strand Z)
    {x y : Tr} (n : x≠y ∨ u≠v) :
    (∑ i, ∑ k, wheel M d (move i x) k u * wheel M d (move i y) k v)=0 := by
   by_cases hx : x=y
   · subst y
     exact sum_eq_zero fun _ _ => (wheel_frame h _ _).col _ _ (n.resolve_left (by simp))
   let F := fun a b => ∑ j, grid M d a j u.2 * grid M d b j v.2
   have hf : ∀ a b, a≠b → F a b= -F b a :=
     fun _ _ ha => spin_skew_col (vary M d) ha _ _
   let R := if u.1=v.1 then (2:ℤ) else 0
   have he (i : Six) :
       (∑ k, wheel M d (move i x) k u * wheel M d (move i y) k v) =
        R*F (pick (move i x)) (pick (move i y)) := by
     refine (row_factors (fun j => tile i.2 j u.1) (fun j => tile i.2 j v.1)
       (fun j => grid M d (pick (move i x)) j u.2) (fun j => grid M d (pick (move i y)) j v.2)).trans ?_
     by_cases hu : u.1=v.1 <;> simp only [Frame.col_eq (tile_frame i.2),hu,R,F,Fintype.card_bool,Nat.cast_ofNat,↓reduceIte]
   simp_rw [he]
   rw [←mul_sum,balance _ hf hx,mul_zero]

end
end Atlas.Bridge.Quat

end

section

/-! ## The RSS formula -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

variable [AddCommGroup Z] [Fintype Z] {M : Node Z → Node Z → ℤ}

abbrev Side (Z : Type) := Bool × Strand Z
def count (s t : Bool) : Tr := (s.toNat : Tr) + (t.toNat : Tr)
def slab (M : Node Z → Node Z → ℤ) (e : D → Slot Z)
    (i : Six × D) (j k : Side Z) :=
  pm (j.1 ^^ k.1) * wheel M (e i.2) (move i.1 (count j.1 k.1)) j.2 k.2

theorem count_one (a b c : Bool) : count a c=count b c → a=b := by
   revert a b c;decide
theorem count_two (a b c : Bool) : count c a=count c b → a=b := by
   revert a b c;decide

variable {e : D ↪ Slot Z}

theorem slab_sign (h : Frame M) (i : Six × D) (j k : Side Z) :
    unit (slab M e i j k) := unit.mul (pm_unit _) ((wheel_frame h _ _).sign _ _)

theorem slab_one (h : Frame M) : Rows (slab M e) := by
   intro i j ij
   have hn : (i.1,e i.2)≠(j.1,e j.2) := by
     rintro hn
     exact ij (Prod.ext (Prod.mk.inj hn).1 (e.injective (Prod.mk.inj hn).2))
   unfold ip
   rw [Fintype.sum_prod_type]
   refine sum_eq_zero fun a _ => ?_
   simp only [Fintype.sum_prod_type (α₁:=Bool) (α₂:=Strand Z)]
   rw [sum_comm]
   refine sum_eq_zero fun b _ => ?_
   refine Eq.trans ?_ (wheel_sep h _ _ _ _ (count a b) hn)
   unfold ip
   refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
   simp only [slab]
   rcases pm_unit (a ^^ b) with h1|h1 <;> simp only [h1,one_mul,neg_mul,mul_neg,neg_neg]

variable [Fintype D]
omit [AddCommGroup Z] in
theorem gather (f : Six × D → Side Z → ℤ)
    (h : ∀ d a, ∑ i, ∑ k, f (i,d) (a,k)=0) :
    (∑ i, ∑ j, f i j)=0 := by
   simp only [Fintype.sum_prod_type (α₁:=Six) (α₂:=D),Fintype.sum_prod_type (α₁:=Bool) (α₂:=Strand Z)]
   rw [sum_comm]
   refine sum_eq_zero fun d _ => ?_
   rw [sum_comm]
   exact sum_eq_zero fun a _ => h d a

theorem slab_two (h : Frame M) : Rows (turn (slab M e)) := by
   rintro ⟨a,u⟩ ⟨b,v⟩ ij
   unfold ip
   rw [sum_comm]
   apply gather
   intro d t
   have hn : count a t≠count b t ∨ u≠v := by
     by_cases hx : count a t=count b t
     · exact Or.inr fun e => ij (Prod.ext (count_one _ _ _ hx) e)
     exact Or.inl hx
   have hh := row_pair h (e d) _ _ hn
   refine Eq.trans ?_ ((congrArg (fun z : ℤ => pm (a ^^ t)*pm (b ^^ t)*z) hh).trans (mul_zero _))
   simp only [turn,slab,Finset.mul_sum]
   exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem slab_three (h : Frame M) : Rows (turn (turn (slab M e))) := by
   rintro ⟨a,u⟩ ⟨b,v⟩ ij
   unfold ip
   apply gather
   intro d t
   have hn : count t a≠count t b ∨ u≠v := by
     by_cases hx : count t a=count t b
     · exact Or.inr fun e => ij (Prod.ext (count_two _ _ _ hx) e)
     exact Or.inl hx
   have hh := col_pair h (e d) _ _ hn
   refine Eq.trans ?_ ((congrArg (fun z : ℤ => pm (t ^^ a)*pm (t ^^ b)*z) hh).trans (mul_zero _))
   simp only [turn,slab,Finset.mul_sum]
   exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem slab_ok (h : Frame M) : Good (slab M e) :=
    ⟨slab_sign h,slab_one h,slab_two h,slab_three h⟩

end
end Atlas.Bridge.Quat

end

section

/-! ## The SSS formula and the negative shift identity -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

def shell (U : Box (Node Z) (Node Z) (Node Z)) := tensor tri (tensor tri U)

theorem shell_rot (U : Box (Node Z) (Node Z) (Node Z)) : turn (shell U)=shell (turn U) := by
   change tensor (turn tri) (tensor (turn tri) (turn U))=_
   rw [tri_rot]; rfl

variable [AddCommGroup Z] {M : Node Z → Node Z → ℤ}
variable {e : D ↪ Slot Z}

theorem advance (x : Six) (b : Bool) :
    move x (count true b) = move (adv x) (count false b) ∧
    move x (count b true) = move (adv x) (count b false) := by
   revert x b;decide +kernel

theorem slab_change (M : Node Z → Node Z → ℤ) (e : D ↪ Slot Z)
    (x : Six) (d : D) (u : Strand Z) (i : Side Z) :
    slab M e (x,d) (true,u) i = -slab M e (adv x,d) (false,u) i ∧
    slab M e (x,d) i (true,u) = -slab M e (adv x,d) i (false,u) := by
   rcases i with ⟨b,v⟩
   simp only [slab,(advance x b).1,(advance x b).2]
   cases b <;> simp [pm]

variable [Fintype Z] [Fintype D]
omit [Fintype D] in
theorem slab_sep (M : Node Z → Node Z → ℤ) (e : D ↪ Slot Z)
    (U : Box (Node Z) (Node Z) (Node Z)) : Sep (slab M e) (shell U) := by
   rintro ⟨i,d⟩ ⟨a,u,w⟩
   unfold ip
   rw [Fintype.sum_prod_type]
   refine sum_eq_zero fun b _ => ?_
   simp only [Fintype.sum_prod_type (α₁:=Bool) (α₂:=Strand Z)]
   rw [sum_comm]
   refine sum_eq_zero fun c _ => ?_
   let j := move i (count b c)
   have hx : ip (wheel M (e d) j) (tensor tri U (u,w))=0 := by
      change ip (fun p q : Strand Z => tile j.2 p.1 q.1*grid M (e d) (pick j) p.2 q.2)
        (fun p q => tri u p.1 q.1*U w p.2 q.2) = 0
      rw [split_ip,tile_away,zero_mul]
   refine Eq.trans ?_ ((congrArg (fun z : ℤ => pm (b ^^ c)*tri a b c*z) hx).trans (mul_zero _))
   simp only [ip,slab,j,shell,tensor,Finset.mul_sum]
   exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end Atlas.Bridge.Quat

end

section

/-! ## Joining the two parts along all axes -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

variable [AddCommGroup Z] [Fintype Z] [Fintype X] [Fintype Y] [Fintype D]
  {π : X ≃ X} {M : Node Z → Node Z → ℤ}
  {a : Box X X X} {b c d : Box (Bool × Y) X X}

theorem close (e : X ≃ Six × D) (s : Y ≃ Strand Z)
    (hp : ∀ i, e (π i)=(adv (e i).1,(e i).2))
    (hm : Frame M) (hcapa : Fintype.card D ≤ Fintype.card (Slot Z))
    (ha : Good a) (hb : Good b) (hc : Good c) (hd : Good d)
    (hab : Sep a b) (hac : Sep (turn a) c) (had : Sep (turn (turn a)) d)
    (ub : Up π b) (uc : Up π c) (ud : Up π d) :
    ProjectiveCube.HasCube (Fintype.card X + 2*Fintype.card Y) := by
   obtain ⟨k⟩ : Nonempty (D ↪ Slot Z) := Function.Embedding.nonempty_of_card_le hcapa
   let f : Bool × Y ≃ Side Z := Equiv.prodCongr (Equiv.refl Bool) s
   let U := strip M (fun x => (x,x))
   let L : Box X (Bool × Y) (Bool × Y) := fun i j l => slab M k (e i) (f j) (f l)
   let big (H : Box (Node Z) (Node Z) (Node Z)) :=
     fun i j l => shell H (f i) (f j) (f l)
   have hg : Good U := hm.block_good (fun _ _ h => congrArg Prod.fst h)
   have hs : Good (big U) := (tri_good.tensor (tri_good.tensor hg)).pull f f f
   have ht : Good L := (slab_ok hm).pull e f f
   have hw (H) : Sep L (big H) := (slab_sep M k H).pull e f f f
   have hr (H) : turn (big H)=big (turn H) := by
     funext i j l
     change turn (shell H) (f i) (f j) (f l)=_
     rw [shell_rot]
   have hn : Down π L := by
     constructor
     · intro i u j
       unfold L
       rw [hp]
       exact (slab_change M k (e i).1 (e i).2 (s u) (f j)).1
     intro i u j
     unfold L
     rw [hp]
     exact (slab_change M k (e i).1 (e i).2 (s u) (f j)).2
   have hu := glue ha hb hc hd ht ht ht hs hab hac had (hw U) (by rw [hr];exact hw _)
      (by rw [hr,hr];exact hw _) ub uc ud hn hn hn
   let t : Fin (Fintype.card X+2*Fintype.card Y) ≃ X ⊕ (Bool × Y) :=
     Fintype.equivOfCardEq (by simp)
   exact ⟨_,(hu.pull t t t).toCube⟩

end
end Atlas.Bridge.Quat

end

section

/-! ## Sizes of the auxiliary index sets -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (HasCube)
variable [AddCommGroup Z] [AddCommGroup X] [Fintype X] [Fintype Y] [Fintype D] [Fintype K] [Fintype J] [Fintype Z]
  {F : Hub (Ext X) → ℤ}
  {M : Letters (Y × Ext X) (Y × Ext X) (Y × Ext X) (Ext X)}
  {W : Letters J Y Y D} {H : Node Z → Node Z → ℤ}

omit [Fintype D] in
theorem plug (h : Full F) (hd : Function.Injective fun i : Ext X => i+i)
    (L : Key (far ((1:Tr),(0:X))) D K)
    (hm : AllScan M) (hw : AllScan W) (hh : Frame H)
    (hs : 2*Fintype.card K * Fintype.card J = 8*Fintype.card Z)
    (ht : 3*Fintype.card X^2*Fintype.card Y ≤ (2*Fintype.card Z)^2) :
    HasCube (2 * ((3*Fintype.card X)^2 * Fintype.card Y + 8*Fintype.card Z)) := by
   let s : J × K × Digit ≃ Strand Z := Fintype.equivOfCardEq (by
     simp only [Strand,Node,Kind,Fintype.card_prod,Fintype.card_bool,Digit,ZMod.card]
     rw [show 2*(2*2*Fintype.card Z)=2*Fintype.card K*Fintype.card J by rw [hs];ring]
     ring)
   have ht' : Fintype.card (Rem X Y) ≤ Fintype.card (Slot Z) := by
     simp only [Rem,Slot,Node,Kind,Tr,Fintype.card_prod,Fintype.card_bool,ZMod.card]
     convert ht using 1 <;> ring
   have hac : Sep (turn (root F .x M)) (arm F L .y W) := by
     rw [turn_root];exact separate h L .y
   have had : Sep (turn (turn (root F .x M))) (arm F L .z W) := by
     rw [turn_root,turn_root];exact separate h L .z
   have hu := close (groupSix X Y) s grouped hh ht' (root_good h hd hm .x)
      (arm_good h hd L .x hw) (arm_good h hd L .y hw) (arm_good h hd L .z hw)
      (separate h L .x) hac had (rise L _) (rise L _) (rise L _)
   convert hu using 1
   simp only [Base,Plain,Pad,Tr,Digit,Fintype.card_prod,ZMod.card,←hs]
   ring

end
end Atlas.Bridge.Quat

end

section

/-! ## A rectangular vector array with up to four times as many planes -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

namespace Wide

abbrev Hue (E : Type) := Atom (E × Kind)
def times (a : Kind) (u : Hue E) :=
   (u.map (fun x => (x.1,act a x.2))).scale (sign a u.col.2) (pm_unit _)

theorem times_dot (a b : Kind) (u v : Hue E) :
    dot (times a u) (times b v)=
    if u.col.1=v.col.1 then metric a b u.col.2 v.col.2*(u.s*v.s) else 0 := by
   simp only [dot,times,Atom.scale,Atom.map,metric,Prod.mk.injEq]
   by_cases e : u.col.1=v.col.1 <;> simp [e]
   split <;> ring

theorem times_self (a : Kind) (u v : Hue E) : dot (times a u) (times a v)=dot u v := by
   rw [times_dot,same]
   simp only [dot,Prod.ext_iff]
   split_ifs <;> first | ring1 | tauto

theorem times_swap {a b : Kind} (hn : a≠b) (u v : Hue E) :
    dot (times a u) (times b v)= -dot (times a v) (times b u) := by
   rw [times_dot,times_dot,swap _ _ _ _ hn]
   by_cases h : u.col.1=v.col.1
   · rw [ite_eq_left h,ite_eq_left h.symm];ring
   rw [ite_eq_right h,ite_eq_right (Ne.symm h),neg_zero]

variable [AddCommGroup X] [Fintype X] {A : X → Hue E}
def sample (A : X → Hue E) (h : X × Kind) (i j : X) := times h.2 (A (address h i j))

def Exact (A : X → Hue E) :=
   ∀ x y, x≠y → ∑ l, dot (A (x+l)) (A (y+l))=0

theorem signed_sum (h : Exact A) (b : Bool) (x y : X) (n : x≠y) :
    ∑ i, dot (A (x+signed b i)) (A (y+signed b i))=0 := by
   simp_rw [←inv_val]
   exact (Equiv.sum_comp (involute b) (fun l => dot (A (x+l)) (A (y+l)))).trans (h _ _ n)

theorem pair_zero (A : X → Hue E) (h g : X × Kind) (hn : h.2≠g.2) :
    ∑ i, ∑ j, dot (sample A h i j) (sample A g i j)=0 := by
   let f : X × X → ℤ := fun t => dot (sample A h t.1 t.2) (sample A g t.1 t.2)
   have he : ∑ t, f t = -∑ t, f t := by
     rw [←sum_neg_distrib]
     apply Fintype.sum_equiv (exchange h g)
     rintro ⟨i,j⟩
     obtain ⟨h1,h2⟩ := exchange_addr h g hn i j
     simp only [f,sample,h1,h2]
     exact times_swap hn _ _
   have hw : ∑ t, f t = 0 := by omega
   rw [Fintype.sum_prod_type] at hw
   exact hw

theorem sample_rows (h : Exact A) (u v : X × Kind) (hne : u≠v) :
    ∑ i, ∑ j, dot (sample A u i j) (sample A v i j) = 0 := by
   by_cases hv : u.2=v.2
   · refine sum_eq_zero fun i _ => ?_
     simp only [sample,address,hv,times_self]
     exact signed_sum h _ _ _ (fun g => hne (Prod.ext (add_right_cancel g) hv))
   exact pair_zero _ _ _ hv

theorem sample_square (h : Exact A) (u : X × Kind) (i j : X) (hi : i≠j) :
    ∑ k, dot (sample A u i k) (sample A u j k)=0 := by
   simp only [sample,times_self,address]
   exact signed_sum h _ _ _ (fun g => hi (signed_inj _ (add_left_cancel g)))

theorem sample_last (h : Exact A) (u : X × Kind) (i j : X) (hi : i≠j) :
    ∑ k, dot (sample A u k i) (sample A u k j)=0 := by
   simp only [sample,times_self,address,add_right_comm u.1 (signed u.2.1 _) (signed u.2.2 i),
       add_right_comm u.1 (signed u.2.1 _) (signed u.2.2 j)]
   exact signed_sum h _ _ _ (fun g => hi (signed_inj _ (add_left_cancel g)))

theorem arm_four (E : Type) [Fintype E] {k : ℕ} (he : k=Fintype.card E*4) [NeZero n] (h : Perfect n k) (hm : m≤4*n) :
    ∃ W : Letters (Fin m) (ZMod n) (ZMod n) (E × Kind), AllScan W := by
   obtain ⟨L,u⟩ := h.wrap
   obtain ⟨f⟩ : Nonempty (Fin m ↪ ZMod n × Kind) :=
     Function.Embedding.nonempty_of_card_le (by
       simpa only [Kind,Fintype.card_fin,Fintype.card_prod,ZMod.card,Fintype.card_bool,
         show 2*2=4 by decide,mul_comm n 4])
   let e : Fin k ≃ E × Kind := Fintype.equivOfCardEq (by simp [Kind,he])
   let B := fun i => (L i).map e
   have hB : Exact B := by
     intro x y he
     have hu := Equiv.sum_comp (Equiv.addLeft x) (fun l => dot (L l) (L (l-(x-y))))
     simp only [Equiv.coe_addLeft,show ∀ l, x+l-(x-y)=y+l by intro l; abel] at hu
     simp only [B,map_dot e.injective]
     exact hu.trans (u _ (sub_ne_zero.mpr he))
   refine ⟨fun i j l => sample B (f i) j l,fun i j he => sample_rows hB _ _ (f.injective.ne he),
     fun i j he => ?_,fun i j he => ?_⟩
   · rw [sum_comm]
     exact sum_eq_zero fun l _ => sample_square hB _ _ _ he
   exact sum_eq_zero fun l _ => sample_last hB _ _ _ he

end Wide
end
end Atlas.Bridge.Quat

end

section

/-! ## Parameters for the additive construction -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (HasCube)

theorem frame_node [NeZero n] (h : Mat (4*n)) :
    ∃ M : Node (ZMod n) → Node (ZMod n) → ℤ, Frame M := by
   obtain ⟨Z,hz,he,M,hm⟩ := h
   let f : Node (ZMod n) ≃ Z := Fintype.equivOfCardEq (by
     simp [Node,Kind,ZMod.card,he])
   refine ⟨fun i j => M (f i) (f j),fun _ _ => hm.sign _ _,?_,?_⟩
   · intro i j ij
     exact (Equiv.sum_comp f (fun k => M (f i) k*M (f j) k)).trans (hm.row _ _ (f.injective.ne ij))
   intro i j ij
   exact (Equiv.sum_comp f (fun k => M k (f i)*M k (f j))).trans (hm.col _ _ (f.injective.ne ij))

theorem realize {u v : ℕ} [AddCommGroup X] [Fintype X] [Fintype K] [Nonempty X]
    [NeZero u] [NeZero t] {A : Face (X × X)} (h : Reversible A)
    (hd : Function.Injective fun i : X => i+i)
    (hk : Key (jump X) D K) {U : Letters (Fin v) (ZMod u) (ZMod u) D}
    (ht : Fintype.card K*v = 4*t)
    (hc : 3*Fintype.card X^2*u ≤ (2*t)^2)
    (hT : Mat (4*t)) (hU : AllScan U)
    (hW : Perfect (u*(3*Fintype.card X)) (3*Fintype.card X)) :
    HasCube (2 * ((3*Fintype.card X)^2 * u + 8*t)) := by
   obtain ⟨N,hn⟩ := frame_node hT
   obtain ⟨F,hF⟩ := pba_ext h
   have hh : Perfect (Fintype.card (ZMod u × Ext X)) (Fintype.card (Ext X)) := by
     simpa only [Ext,Tr,Fintype.card_prod,ZMod.card] using hW
   obtain ⟨M,he⟩ := root_letters hh
   have hp := plug hF (double_ext hd) hk he hU hn
     (by rw [Fintype.card_fin,ZMod.card,mul_assoc,ht];ring)
     (by rwa [ZMod.card,ZMod.card])
   rwa [ZMod.card,ZMod.card] at hp

def relabel [AddCommGroup X] [Fintype K] {a : X} (L : Key a D K) (f : J ≃ D) :
    Key a J K where
   word := fun i j => L.word (f i) j
   sw := fun _ _ => L.sw _ _
   ortho := fun _ _ n => L.ortho _ _ (f.injective.ne n)
   row := L.row
   col := fun i => L.col (f i)
   inj := by
     intro i j u v b c h
     obtain ⟨hu,hv⟩ := L.inj _ _ _ _ _ _ h
     exact ⟨f.injective hu,hv⟩

theorem small {u : ℕ} (h : 0<u) (ht : 0<t) (hv : t≤4*u)
    (hc : 27*u≤(2*t)^2) (hT : Mat (4*t)) (hU : Perfect u 4)
    (hW : Perfect (u*9) 9) :
    HasCube (2*(81*u+8*t)) := by
   let : NeZero u := ⟨h.ne'⟩
   let : NeZero t := ⟨ht.ne'⟩
   have hd : Function.Injective fun i : Tr => i+i := by unfold Function.Injective;decide
   let f : Unit × Kind ≃ BoxFour := Fintype.equivOfCardEq (by simp [BoxFour,Kind])
   obtain ⟨U,hu⟩ := Wide.arm_four Unit (by simp) hU hv
   have hp := realize tripleGood hd (relabel keyFour f)
      (by simp [BoxFour]) (by rw [ZMod.card];exact hc) hT hu (by rw [ZMod.card];exact hW)
   rw [ZMod.card] at hp;exact hp

end
end Atlas.Bridge.Quat

end

section

/-! ## The two additive families used at small orders -/

namespace Atlas.Bridge.Quat
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (HasCube)

theorem medium {u v : ℕ} (hu : 0<u) (hn : u<15000) (hv : 0<v) (hv' : v≤4*u)
    (hc : 243*u≤(8*v)^2) (hV : Mat (16*v)) :
    HasCube (2*(729*u+32*v)) := by
   let : NeZero u := ⟨hu.ne'⟩
   let : NeZero (4*v) := ⟨by omega⟩
   have h := three_rich.succ_pow 1
   obtain ⟨X,hx,fx,he,hd,A,ha⟩ := h
   have : Nonempty X := Fintype.card_pos_iff.mp (by rw [he];decide)
   obtain ⟨K,fk,hk,L,hl⟩ := Mat.pair.pow 4
   obtain ⟨hk'⟩ := make_key (D:=Fin 2 × Kind) (X:=X) hl
      (by rw [he];decide) (by rw [hk];decide) (by rw [hk,he];decide)
   obtain ⟨_,hw⟩ := Wide.arm_four (Fin 2) (by simp) (Yang.words15000 hn) hv'
   have hh := realize ha hd hk' (t:=4*v)
      (by rw [hk];ring) (by rw [he,show 2*(4*v)=8*v by ring];exact hc)
      (by rw [show 4*(4*v)=16*v by ring];exact hV) hw
      (by rw [he];exact Cover.word (by decide) (by decide) (by omega))
   rw [he,show 8*(4*v)=32*v by ring] at hh
   exact hh

theorem lite {u : ℕ} (h : 0<u) (hn : u*9<500000) (ht : 0<t) (hv : t≤4*u)
    (hc : 27*u≤(2*t)^2) (hT : Mat (4*t)) (hU : Perfect u 4) :
    HasCube (2*(81*u+8*t)) :=
  small h ht hv hc hT hU (Yang.words500 hn)

end
end Atlas.Bridge.Quat

end
