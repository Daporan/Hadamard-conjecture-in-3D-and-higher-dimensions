module

public import Hadamard.Frames

@[expose] public section

/-!
# A joining lemma and the boxes with at least two large parts
-/

section

/-! ## Orthogonality after joining the eight boxes -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

variable {R S : Type} [Fintype R] [Fintype S]
  {a : Box R R R} {b c d : Box S R R} {e f g : Box R S S} {h : Box S S S}

theorem quad (A B : R ⊕ S → R ⊕ S → ℤ) :
    ip A B = ip (fun i j : R => A (.inl i) (.inl j)) (fun i j => B (.inl i) (.inl j)) +
      ip (fun (i : R) (j : S) => A (.inl i) (.inr j)) (fun i j => B (.inl i) (.inr j)) +
      ip (fun (i : S) (j : R) => A (.inr i) (.inl j)) (fun i j => B (.inr i) (.inl j)) +
      ip (fun i j : S => A (.inr i) (.inr j)) (fun i j => B (.inr i) (.inr j)) := by
   simp only [ip,Fintype.sum_sum_type, Finset.sum_add_distrib, add_assoc]
   ac_rfl

theorem join_rows (ha : Good a) (hb : Good b) (hc : Good c) (hd : Good d)
    (he : Good e) (hf : Good f) (hg : Good g) (hh : Good h)
    (hab : Sep a b) (hdf : Sep (turn d) (turn (turn f)))
    (hcg : Sep (turn (turn c)) (turn g)) (heh : Sep e h) :
    Rows (join a b c d e f g h) := by
  rintro (i|i) (j|j) n
  · have u : i≠j := fun t => n (t ▸ rfl)
    exact (quad _ _).trans (show ip (a i) (a j) +
      ip (turn d i) (turn d j) + ip (turn (turn c) i) (turn (turn c) j) +
      ip (e i) (e j) = 0 by rw [ha.one _ _ u,hd.two _ _ u,hc.three _ _ u,he.one _ _ u];rfl)
  · exact (quad _ _).trans (show ip (a i) (b j) +
      ip (turn d i) (turn (turn f) j) + ip (turn (turn c) i) (turn g j) +
      ip (e i) (h j) = 0 by rw [hab _ _, hdf _ _, hcg _ _, heh _ _];rfl)
  · exact (ip.flip _ _).trans ((quad _ _).trans (show ip (a j) (b i) +
      ip (turn d j) (turn (turn f) i) + ip (turn (turn c) j) (turn g i) +
      ip (e j) (h i) = 0 by rw [hab _ _, hdf _ _, hcg _ _, heh _ _];rfl))
  · have u : i≠j := fun t => n (t ▸ rfl)
    exact (quad _ _).trans (show ip (b i) (b j) +
      ip (turn (turn f) i) (turn (turn f) j) + ip (turn g i) (turn g j) +
      ip (h i) (h j) = 0 by rw [hb.one _ _ u,hf.three _ _ u,hg.two _ _ u,hh.one _ _ u];rfl)

structure Up (π : R ≃ R) (B : Box (Bool × S) R R) : Prop where
  one : ∀ t i j, B (true,t) i j = B (false,t) (π i) j
  two : ∀ t i j, B (true,t) i j = B (false,t) i (π j)

structure Down (π : R ≃ R) (A : Box R (Bool × S) (Bool × S)) : Prop where
  one : ∀ i t j, A i (true,t) j = -A (π i) (false,t) j
  two : ∀ i t j, A i j (true,t) = -A (π i) j (false,t)

variable {π : R ≃ R} {B : Box (Bool × S) R R} {A : Box R (Bool × S) (Bool × S)}

theorem split_ip (u : Up π B) (w : Down π A) : Sep (turn B) (turn (turn A)) := by
  intro i j
  simp only [ip, turn,Fintype.sum_prod_type,Fintype.sum_bool, u.two,w.one,
    mul_neg,sum_neg_distrib,Finset.sum_add_distrib]
  have h := π.sum_comp (fun a => ∑ y, B (false,y) i a * A a (false,y) j)
  rw [h,neg_add_cancel]

theorem split_ip' (u : Up π B) (w : Down π A) : Sep (turn (turn B)) (turn A) := by
  intro i j
  simp only [ip,turn,Fintype.sum_prod_type,Fintype.sum_bool,u.one,w.two,mul_neg,
    sum_neg_distrib]
  have he (y) := π.sum_comp (fun a => B (false,y) a i * A a j (false,y))
  simp only [he,neg_add_cancel]

theorem glue {b c d : Box (Bool × S) R R} {e f g : Box R (Bool × S) (Bool × S)}
    {h : Box (Bool × S) (Bool × S) (Bool × S)}
    (ha : Good a) (hb : Good b) (hc : Good c) (hd : Good d)
    (he : Good e) (hf : Good f) (hg : Good g) (hh : Good h)
    (hab : Sep a b) (hac : Sep (turn a) c) (had : Sep (turn (turn a)) d)
    (heh : Sep e h) (hfh : Sep f (turn h)) (hgh : Sep g (turn (turn h)))
    (ub : Up π b) (uc : Up π c) (ud : Up π d)
    (we : Down π e) (wf : Down π f) (wg : Down π g) :
    Good (join a b c d e f g h) := by
  refine ⟨?_,join_rows ha hb hc hd he hf hg hh hab (split_ip ud wf) (split_ip' uc wg) heh,?_,?_⟩
  · rintro (i|i) (j|j) (k|k)
    · exact ha.sign _ _ _
    · exact hd.sign _ _ _
    · exact hc.sign _ _ _
    · exact he.sign _ _ _
    · exact hb.sign _ _ _
    · exact hf.sign _ _ _
    · exact hg.sign _ _ _
    · exact hh.sign _ _ _
  · rw [turn_join]
    exact join_rows ha.next hc hd hb hf hg he hh.next hac (split_ip ub wg) (split_ip' ud we) hfh
  rw [turn_join, turn_join]
  exact join_rows ha.next.next hd hb hc hg he hf hh.next.next had (split_ip uc we) (split_ip' ub wf) hgh

end
end Atlas.Bridge

end

section

/-! ## Substitution in a vector-valued box -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

abbrev Letters (I J K D : Type) := I → J → K → Atom D
def change (A : Letters I J K D) : Letters J K I D := fun j k i => A i j k
def flipBox (A : D → Box X Y Z) : D → Box Y Z X := fun c => turn (A c)

def pile (B : D → Box X Y Z) (A : Letters I J K D) : Box (I × X) (J × Y) (K × Z) :=
  fun i j k => (A i.1 j.1 k.1).s * B (A i.1 j.1 k.1).col i.2 j.2 k.2

def Scan [Fintype J] [Fintype K] (A : Letters I J K D) :=
  ∀ i j, i ≠ j → ∑ k, ∑ l, dot (A i k l) (A j k l) = 0

def Bank [Fintype Y] [Fintype Z] (A : D → Box X Y Z) :=
  ∀ (c d : D) (i j : X), (c,i)≠(d,j) → ip (A c i) (A d j)=0

def Signs (A : D → Box X Y Z) := ∀ c i j k, unit (A c i j k)
theorem Signs.rotate {A : D → Box X Y Z} (h : Signs A) : Signs (flipBox A) :=
  fun _ _ _ _ => h _ _ _ _

variable [Fintype Y] [Fintype Z] [Fintype J] [Fintype K]
  {B : D → Box X Y Z} {A : Letters I J K D}

theorem Bank.entry (h : Bank B) (hs : Signs B) (u v : Atom D) (i j : X) :
    (∑ k, ∑ l, (u.s * B u.col i k l) * (v.s * B v.col j k l)) =
    dot u v * (if i=j then (Fintype.card Y : ℤ)*Fintype.card Z else 0) := by
  have he (k l) : (u.s * B u.col i k l) * (v.s * B v.col j k l) =
    (u.s*v.s)*(B u.col i k l*B v.col j k l) := by ring
  simp only [he,←mul_sum]
  by_cases hh : (u.col,i)=(v.col,j)
  · obtain ⟨hc,hi⟩ := Prod.mk.inj hh
    subst j
    simp [hc,dot,fun k l => (hs v.col i k l).sq]
  have hx := h _ _ _ _ hh
  unfold ip at hx
  rw [hx,mul_zero]
  by_cases ho : u.col=v.col
  · rw [ite_eq_right (fun g => hh (Prod.ext ho g)),mul_zero]
  simp [dot,ho]

theorem Bank.rows (h : Bank B) (hs : Signs B) (ha : Scan A) : Rows (pile B A) := by
  intro i j hh
  unfold ip
  simp only [pile,Fintype.sum_prod_type]
  conv_lhs => arg 2; ext; rw [sum_comm]
  simp only [h.entry hs,← sum_mul]
  by_cases u : i.2=j.2
  · rw [ha _ _ (fun g => hh (Prod.ext g u)),zero_mul]
  rw [ite_eq_right u,mul_zero]

variable [Fintype X] [Fintype I]

structure Multi (B : D → Box X Y Z) : Prop where
  sign : Signs B
  one : Bank B
  two : Bank (flipBox B)
  three : Bank (flipBox (flipBox B))

structure AllScan (A : Letters I J K D) : Prop where
  one : Scan A
  two : Scan (change A)
  three : Scan (change (change A))

theorem Multi.fill (h : Multi B) (u : AllScan A) : Good (pile B A) :=
  ⟨fun _ _ _ => unit.mul (Atom.unit _) (h.sign _ _ _ _),h.one.rows h.sign u.one,
   h.two.rows h.sign.rotate u.two,h.three.rows h.sign.rotate.rotate u.three⟩

theorem Multi.pull [Fintype E] {B : D → Box X Y Z} (h : Multi B)
    (e : E ≃ Y) (f : E ≃ Z) :
    Multi (fun d i j k => B d i (e j) (f k)) := by
  refine ⟨fun _ _ _ _ => h.sign _ _ _ _,fun c d i j w => ?_,
    fun c d i j w => ?_,fun c d i j w => ?_⟩
  · refine Eq.trans ?_ (h.one _ _ _ _ w)
    exact Fintype.sum_equiv e _ _ fun k => Fintype.sum_equiv f _ _ fun l => rfl
  · refine Eq.trans ?_ (h.two c d (e i) (e j) ?_)
    · exact Fintype.sum_equiv f _ _ fun k => rfl
    · exact fun g => w (Prod.ext (Prod.mk.inj g).1 (e.injective (Prod.mk.inj g).2))
  refine Eq.trans ?_ (h.three c d (f i) (f j) ?_)
  · exact sum_congr rfl fun _ _ => Fintype.sum_equiv e _ _ fun l => rfl
  · exact fun g => w (Prod.ext (Prod.mk.inj g).1 (f.injective (Prod.mk.inj g).2))

end
end Atlas.Bridge

end

section

/-! ## The inner product of two translates -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

structure Full [AddCommGroup X] [Fintype X] (F : X → ℤ) : Prop where
  sign : ∀ i, unit (F i)
  shift : ∀ i, i≠0 → ∑ j, F j * F (i+j)=0

variable [AddCommGroup X] [Fintype X] {F : X → ℤ}
  [Fintype Y] [Fintype Z]

theorem Full.inner (h : Full F) (e : Y × Z ≃ X) (i j : X) :
    (∑ y, ∑ z, F (i+e (y,z)) * F (j+e (y,z))) =
      if i=j then (Fintype.card X : ℤ) else 0 := by
   suffices hw : (∑ y, ∑ z, F (i+e (y,z)) * F (j+e (y,z))) =
       ∑ x, F x * F (j-i+x) by
     rw [hw]
     split
     · rename_i he; subst j; simp [fun x => (h.sign x).sq]
     · rename_i he; exact h.shift _ (sub_ne_zero.mpr (Ne.symm he))
   rw [← Fintype.sum_prod_type']
   refine Fintype.sum_equiv (e.trans (Equiv.addLeft i)) _ _ ?_
   rintro ⟨y,z⟩
   simp only [Equiv.trans_apply,Equiv.coe_addLeft,←add_assoc,sub_add_cancel]

theorem Full.scaled (h : Full F) (e : Y × Z ≃ X) (i j : X) (s t : ℤ) :
    (∑ y, ∑ z, s * F (i+e (y,z)) * (t * F (j+e (y,z)))) =
      s*t * (if i=j then (Fintype.card X : ℤ) else 0) := by
   rw [← h.inner e, mul_sum]
   refine sum_congr rfl fun _ _ => ?_
   rw [mul_sum]
   exact sum_congr rfl fun _ _ => by ring

theorem Full.cross {A B : Y → Z → ℤ} (h : Full F) (e : Y × Z ≃ X) (i j : X)
    (s t : ℤ) (hi : ∀ y z, A y z=s*F (i+e (y,z))) (hj : ∀ y z, B y z=t*F (j+e (y,z)))
    (hne : i≠j) : ip A B=0 := by
  simp only [ip,hi,hj,h.scaled,ite_eq_right hne,mul_zero]

abbrev Bits := Digit × Digit
abbrev Pad (X : Type) := X × Digit
abbrev Field (X : Type) := X × Bits
def plate (A : Face X) (x : Field X) := A x.1 x.2.1 x.2.2

theorem make_full {A : Face X} (h : Reversible A) : Full (plate A) := by
  refine ⟨fun _ => h.sign _ _ _,?_⟩
  rintro ⟨x,a,b⟩ n
  refine Eq.trans ?_ (h.zero x a b n)
  simp only [plate,Fintype.sum_prod_type,normAC,phase,Prod.mk_add_mk]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]

def phaseBit (d : Axis) (b : Digit) : Bits :=
  match d with
  | .x => (b,0)
  | .y => (0,b)
  | .z => (b,b)

def after : Axis → Axis
  | .x => .y
  | .y => .z
  | .z => .x

def pairbits (d e : Axis) (b : Bits) : Bits := phaseBit d b.1+phaseBit e b.2

theorem bits_bij (d e : Axis) (h : d≠e) : Function.Bijective (pairbits d e) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  unfold Function.Injective
  cases d <;> cases e <;> first | contradiction | decide

def pairEquiv (d e : Axis) (h : d≠e) := Equiv.ofBijective _ (bits_bij d e h)

theorem one_after (d : Axis) : d≠after d := by cases d <;> decide
theorem two_after (d : Axis) : d≠after (after d) := by cases d <;> decide
theorem avoid (d : Axis) (b a : Digit) :
    phaseBit d b ≠ phaseBit d a + phaseBit (after d) 1 := by
  cases d <;> revert b a <;> decide

theorem bit_inj (d : Axis) : Function.Injective (phaseBit d) := by
  unfold Function.Injective; cases d <;> decide

end
end Atlas.Bridge

end

section

/-! ## Encoding a letter, a matrix column and a bit -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

abbrev Port (K : Type) := Bool × K × Digit

variable [AddCommGroup X] [Fintype K]

def delta (a : X) (r : Bool) : X := if r then a else 0

structure Key (a : X) (D K : Type) [Fintype K] where
  word : D → K → ℤ
  sw : ∀ i j, unit (word i j)
  ortho : ∀ i j, i ≠ j → ∑ k, word i k*word j k=0
  col : D → X
  row : K → X
  inj : ∀ c v i j u b, col c + row i + delta a u = col v + row j + delta a b →
    c=v ∧ i=j ∧ u=b

variable {a : X}
def rib (d : Axis) (i : Pad X) : Field X := (i.1,phaseBit d i.2)
def contact (d : Axis) (c : Digit) : Bits := phaseBit d c + phaseBit (after d) 1
def keypoint (L : Key a D K) (d : Axis) (c : D) (s : Port K) : Field X :=
  (L.col c + L.row s.2.1 + delta a s.1, contact d s.2.2)

theorem key_diff (L : Key a D K) (d : Axis) (c v : D) (i j : Port K)
    (h : keypoint L d c i = keypoint L d v j) : (c,i)=(v,j) := by
  obtain ⟨hc,hi,hu⟩ := L.inj _ _ _ _ _ _ (congrArg Prod.fst h)
  have he : i.2.2=j.2.2 := bit_inj d (add_right_cancel
    (show phaseBit d i.2.2+phaseBit (after d) 1=phaseBit d j.2.2+phaseBit (after d) 1 from
     congrArg Prod.snd h))
  exact Prod.ext hc (Prod.ext hu (Prod.ext hi he))

def gate (F : Field X → ℤ) (L : Key a D K) (d : Axis) :
    D → Box (Port K) (Pad X) (Pad X) :=
  fun c s i j => L.word c s.2.1 * F (keypoint L d c s +
    (rib (after d) i + rib (after (after d)) j))

def roll (d e : Axis) (h : d≠e) (X : Type) : Pad X × Digit ≃ Field X :=
   (Equiv.prodAssoc X Digit Digit).trans (Equiv.prodCongr (Equiv.refl X) (pairEquiv d e h))

theorem roll_val (d e : Axis) (h : d≠e) (i : Pad X) (b : Digit) :
    roll d e h X (i,b)=rib d i+(0,phaseBit e b) := by
  change (i.1,phaseBit d i.2+phaseBit e b) = _
  simp [rib]

variable [Fintype X] {F : Field X → ℤ}

theorem gate_sign (h : Full F) (L : Key a D K) (d : Axis) : Signs (gate F L d) :=
  fun _ _ _ _ => unit.mul (L.sw _ _) (h.sign _)

theorem gate_one (h : Full F) (L : Key a D K) (d : Axis) :
    Bank (gate F L d) := by
  intro c v i j n
  unfold ip
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun x _ => ?_
  rw [sum_comm]
  change ip (fun p b => gate F L d c i (x,b) p) (fun p b => gate F L d v j (x,b) p)=0
  let z : Field X := (x,0)
  refine h.cross (roll (after (after d)) (after d) (one_after _).symm X)
    (keypoint L d c i+z) (keypoint L d v j+z)
    (L.word c i.2.1) (L.word v j.2.1) ?_ ?_ (fun g => n (key_diff L d c v i j (add_right_cancel g)))
  all_goals
    intro p b; rw [roll_val]; unfold gate;congr 2
    rw [show ∀ (u : Axis), rib u (x,b)=z+(0,phaseBit u b) by intro u;simp [rib,z]]
    abel

end
end Atlas.Bridge

end

section

/-! ## Complementary directions in a product group -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

abbrev Plain (X : Type) := X × Pad X
abbrev Hub (X : Type) := Field (X × X)

variable [AddCommGroup X]

def stick (d : Axis) (i : X) : X × X :=
  match d with
  | .x => (i,0)
  | .y => (0,i)
  | .z => (i,i)

def spoke (d : Axis) (i : Pad X) : Hub X := (stick d i.1,phaseBit d i.2)
def far (x : X) : X × X := (x,-x)
def post (d : Axis) (i : Plain X) : Hub X := (far i.1,0) + spoke d i.2

theorem post_emb (hd : Function.Injective fun i : X => i+i) (d : Axis) :
    Function.Injective (post (X:=X) d) := by
   rintro ⟨i,x,b⟩ ⟨j,y,c⟩ e
   have h : b=c := bit_inj d (add_left_cancel (Prod.mk.inj e).2)
   have m : offset id d i x = offset id d j y := by
     have hw (z t : X) : offset id d z t = far z + stick d t := by
       cases d <;> simp [offset,far,stick]
     simp only [hw]
     exact (Prod.mk.inj e).1
   have hh : (i,x)=(j,y) := distinct_offset (g:=id) hd _ _ _ _ _ m
   exact Prod.ext (Prod.mk.inj hh).1 (Prod.ext (Prod.mk.inj hh).2 h)

def cover (d : Axis) (p : Pad X × Pad X) : Hub X :=
  spoke (after d) p.1 + spoke (after (after d)) p.2

theorem cover_inj (d : Axis) : Function.Injective (cover (X:=X) d) := by
   rintro ⟨⟨i,a⟩,⟨j,b⟩⟩ ⟨⟨k,c⟩,⟨l,e⟩⟩ h
   have he : (a,b)=(c,e) := (bits_bij _ _ (one_after (after d))).1 (Prod.mk.inj h).2
   have hv : stick (after d) i + stick (after (after d)) j =
       stick (after d) k + stick (after (after d)) l := (Prod.mk.inj h).1
   obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
   cases d <;> simp [after,stick] at hv <;> simp [hv.1,hv.2] at * <;> assumption

variable [Fintype X]

def coord (d : Axis) : Pad X × Pad X ≃ Hub X :=
  Equiv.ofBijective (cover d) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨cover_inj _,by simp only [Pad,Hub,Field,Bits,Fintype.card_prod];ring⟩)

def bankMap (d : Axis) (i : Plain X) : Pad (X × X) :=
  (far i.1 + stick d i.2.1,i.2.2)

def bankEquiv (hd : Function.Injective fun i : X => i+i) (d : Axis) :
    Plain X ≃ Pad (X × X) :=
  Equiv.ofBijective (bankMap d) ((Fintype.bijective_iff_injective_and_card _).mpr
   ⟨by
      intro i j h
      apply post_emb hd d
      have hh := congrArg (rib d) h
      simpa [bankMap,rib,post,spoke] using hh,
    by simp only [Plain,Pad,Fintype.card_prod];ring⟩)

theorem bank_val (hd : Function.Injective fun i : X => i+i) (d : Axis) (j : Plain X) :
    rib d (bankEquiv hd d j) = post d j := by
  change rib d (bankMap d j)=_
  simp [bankMap,rib,post,spoke]

def tri (F : Hub X → ℤ) (d : Axis) (c : X) : Box (Pad X) (Pad X) (Pad X) :=
   fun i j k => F (post d (c,i) + cover d (j,k))

omit [Fintype X] in
theorem tri_turn (F : Hub X → ℤ) (d : Axis) :
    flipBox (tri F d)=tri F (after d) := by
  funext c i j k
  unfold flipBox turn tri cover post
  rw [show after (after (after d))=d by cases d <;> rfl]
  congr 1; abel

theorem tri_bank {F : Hub X → ℤ} (h : Full F)
    (hd : Function.Injective fun i : X => i+i) (d : Axis) : Bank (tri F d) := by
  intro c v i j n
  exact h.cross (coord d) (post d (c,i)) (post d (v,j)) 1 1
    (by intros;rw [one_mul];rfl) (by intros;rw [one_mul];rfl) ((post_emb hd d).ne n)

theorem tri_full {F : Hub X → ℤ} (h : Full F)
    (hd : Function.Injective fun i : X => i+i) (d : Axis) : Multi (tri F d) := by
  refine ⟨fun _ _ _ _ => h.sign _,tri_bank h hd d,?_,?_⟩
  · rw [tri_turn];exact tri_bank h hd _
  rw [tri_turn,tri_turn];exact tri_bank h hd _

end
end Atlas.Bridge

end

section

/-! ## Orthogonality of the boxes with one S index -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

variable [AddCommGroup X] [Fintype X] [Fintype K] {F : Field X → ℤ} {a : X}

theorem run_key (h : Full F) (L : Key a D K) (e : Pad X × Digit ≃ Field X)
    (d : Axis) (f : K → Field X) (c v : D) (i j : Pad X) (n : (c,i)≠(v,j)) :
    (∑ k, ∑ p, ∑ b,
     L.word c k * F (((L.col c,0)+rib d i+f k) + e (p,b)) *
      (L.word v k * F (((L.col v,0)+rib d j+f k) + e (p,b))))=0 := by
   simp only [h.scaled,add_left_inj,←sum_mul]
   by_cases hh : c=v
   · subst v
     have hn : (L.col c,0)+rib d i ≠ (L.col c,0)+rib d j := by
       intro g
       have he := add_left_cancel g
       have hi : i.1=j.1 := (Prod.mk.inj he).1
       have hj : i.2=j.2 := bit_inj d (Prod.mk.inj he).2
       exact n (Prod.ext rfl (Prod.ext hi hj))
     rw [ite_eq_right hn,mul_zero]
   rw [L.ortho _ _ hh,zero_mul]

def slide (L : Key a D K) (d : Axis) (u : Bool) (k : K) : Field X :=
  (L.row k + delta a u,phaseBit (after d) 1)

theorem gate_two (h : Full F) (L : Key a D K) (d : Axis) :
    Bank (flipBox (gate F L d)) := by
  intro c v i j n
  unfold ip
  rw [sum_comm,Fintype.sum_prod_type]
  refine sum_eq_zero fun u _ => ?_
  rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext; rw [sum_comm]
  refine Eq.trans ?_ (run_key h L (roll _ d (two_after d).symm X) (after d)
    (slide L d u) c v i j n)
  refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => sum_congr rfl fun b _ => ?_
  have hi (w : D) (l : Pad X) :
      keypoint L d w (u,k,b) + (rib (after d) l + rib (after (after d)) p) =
      (L.col w,0)+rib (after d) l+slide L d u k+
        roll (after (after d)) d (two_after d).symm X (p,b) := by
    rw [roll_val]; simp only [keypoint,contact,slide]
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel
  simp only [flipBox,turn,gate,hi]

theorem gate_three (h : Full F) (L : Key a D K) (d : Axis) :
    Bank (flipBox (flipBox (gate F L d))) := by
  intro c v i j n
  unfold ip
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun u _ => ?_
  rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext; rw [sum_comm]
  refine Eq.trans ?_ (run_key h L (roll _ d (one_after d).symm X) (after (after d))
    (slide L d u) c v i j n)
  refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => sum_congr rfl fun b _ => ?_
  have hi (w : D) (l : Pad X) :
      keypoint L d w (u,k,b) + (rib (after d) p + rib (after (after d)) l) =
      (L.col w,0)+rib (after (after d)) l+slide L d u k+
        roll (after d) d (one_after d).symm X (p,b) := by
    rw [roll_val]; simp only [keypoint,contact,slide]
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel
  simp only [flipBox,turn,gate,hi]

theorem gate_full (h : Full F) (L : Key a D K) (d : Axis) : Multi (gate F L d) :=
  ⟨gate_sign h _ _,gate_one h _ _,gate_two h _ _,gate_three h _ _⟩
end
end Atlas.Bridge

end

section

/-! ## The RRR and SRR formulas -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

abbrev Base (Y X : Type) := Y × Plain X
abbrev Leaf (J K : Type) := Bool × J × K × Digit

variable [AddCommGroup X] [Fintype K]
  {a : X}

def outer (u : Base Y X) : Y × X := (u.1,u.2.1)

def root (F : Hub X → ℤ) (d : Axis) (M : Letters (Y × X) (Y × X) (Y × X) X) :
    Box (Base Y X) (Base Y X) (Base Y X) :=
  fun i j k => (M (outer i) (outer j) (outer k)).s *
    tri F d (M (outer i) (outer j) (outer k)).col i.2.2 j.2.2 k.2.2

def arm (F : Hub X → ℤ) (L : Key (far a) D K) (d : Axis) (W : Letters J Y Y D) :
    Box (Leaf J K) (Base Y X) (Base Y X) :=
  fun s i j => (W s.2.1 i.1 j.1).s * gate F L d (W s.2.1 i.1 j.1).col (s.1,s.2.2)
    (bankMap (after d) i.2) (bankMap (after (after d)) j.2)

variable {F : Hub X → ℤ} {M : Letters (Y × X) (Y × X) (Y × X) X}
  {W : Letters J Y Y D}

omit [Fintype K] in
theorem turn_root (d : Axis) : turn (root F d M)=root F (after d) (change M) := by
  funext i j k
  unfold root turn change
  rw [←tri_turn];rfl

theorem arm_expand (L : Key (far a) D K) (d : Axis) (W : Letters J Y Y D) (s : Leaf J K)
    (i j : Base Y X) :
    arm F L d W s i j =
      (W s.2.1 i.1 j.1).s * L.word (W s.2.1 i.1 j.1).col s.2.2.1 *
      F (keypoint L d (W s.2.1 i.1 j.1).col (s.1,s.2.2) +
         (post (after d) i.2 + post (after (after d)) j.2)) := by
  have hh (t) (l : Plain X) : rib t (bankMap t l)=post t l := by
    simp [bankMap,rib,post,spoke]
  simp only [arm,gate,hh,mul_assoc]

variable [Fintype X] [Fintype Y]

theorem root_good (h : Full F) (hd : Function.Injective fun i : X => i+i)
    (hm : AllScan M) (d : Axis) : Good (root F d M) := by
  let e := (Equiv.prodAssoc Y X (Pad X)).symm
  exact ((tri_full h hd d).fill hm).pull e e e

theorem arm_good [Fintype J] (h : Full F) (hd : Function.Injective fun i : X => i+i)
    (L : Key (far a) D K) (d : Axis) (hw : AllScan W) : Good (arm F L d W) := by
  have hg := (gate_full h L d).pull (bankEquiv hd (after d)) (bankEquiv hd (after (after d)))
  let e : Leaf J K ≃ J × Port K :=
    ⟨fun p => (p.2.1,p.1,p.2.2),fun q => (q.2.1,q.1,q.2.2),fun _ => rfl,fun _ => rfl⟩
  exact (hg.fill hw).pull e (Equiv.refl _) (Equiv.refl _)

theorem separate (h : Full F) (L : Key (far a) D K) (d : Axis) :
    Sep (root F d M) (arm F L d W) := by
  intro i s
  unfold ip
  let f := (Equiv.prodAssoc Y X (Pad X)).symm
  rw [← f.symm.sum_comp,Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ => ?_
  conv_lhs => arg 2; ext; rw [← f.symm.sum_comp,Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  change ∑ p, ∑ q, root F d M i (j.1,j.2,p) (k.1,k.2,q) *
    arm F L d W s (j.1,j.2,p) (k.1,k.2,q) = 0
  let u := M (outer i) j k
  let v := W s.2.1 j.1 k.1
  let x := post d (u.col,i.2.2)
  let y := keypoint L d v.col (s.1,s.2.2) + ((far j.2,0)+(far k.2,0))
  have ne : x≠y := by
    intro g
    apply avoid d i.2.2.2 s.2.2.2
    simpa [x,y,post,spoke,keypoint,contact] using congrArg Prod.snd g
  refine h.cross (coord d) x y u.s (v.s * L.word v.col s.2.2.1)
     (fun _ _ => rfl) ?_ ne
  intro p q
  rw [arm_expand]
  change v.s * L.word v.col s.2.2.1 *
    F (keypoint L d v.col (s.1,s.2.2) +
       (post (after d) (j.2,p) + post (after (after d)) (k.2,q))) =
       v.s * L.word v.col s.2.2.1 * F (y+cover d (p,q))
  congr 2
  unfold y post cover;abel

end
end Atlas.Bridge

end

section

/-! ## A trit and a bit -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

abbrev Tr := ZMod 3
abbrev Six := Tr × Digit

def adv : Six ≃ Six := Equiv.addRight (1,0)

end
end Atlas.Bridge

end

section

/-! ## Changing the index sets in a comparison -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype E] [Fintype I] [Fintype J]

omit [Fintype X] [Fintype E] in
theorem Sep.pull {A : Box X Y Z} {B : Box D Y Z} (h : Sep A B)
    (e : E ≃ X) (f : K ≃ D) (u : I ≃ Y) (v : J ≃ Z) :
    Sep (fun i j k => A (e i) (u j) (v k)) (fun i j k => B (f i) (u j) (v k)) := by
   intro i j
   refine Eq.trans ?_ (h (e i) (f j))
   exact Fintype.sum_equiv u _ _ fun k => Fintype.sum_equiv v _ _ fun l => rfl

end
end Atlas.Bridge

end

section

/-! ## The positive shift identity -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

variable [AddCommGroup X] [Fintype K]
  {a : X} {F : Hub X → ℤ} {M : Letters (Y × X) (Y × X) (Y × X) X}
  {W : Letters J Y Y D}

def step (a : X) (Y : Type) : Base Y X ≃ Base Y X :=
  Equiv.prodCongr (Equiv.refl Y) (Equiv.prodCongr (Equiv.addLeft a) (Equiv.refl (Pad X)))

theorem post_add (d : Axis) (i : Plain X) :
    post d (a+i.1,i.2) = post d i + (far a,0) := by
   have hh : far (a+i.1) = far a + far i.1 := by simp [far,add_comm]
   unfold post; rw [hh]
   have ht : (far a+far i.1,(0:Bits))=(far a,(0:Bits))+(far i.1,0) := by simp
   rw [ht]; abel

theorem step_apply (i : Y) (x : X) (p : Pad X) : step a Y (i,x,p) = (i,a+x,p) := rfl

theorem rise (L : Key (far a) D K) (d : Axis) : Up (step a Y) (arm F L d W) := by
  constructor
  all_goals
    rintro ⟨v,k,b⟩ ⟨i,x,t⟩ ⟨j,y,s⟩
    simp only [arm_expand,step_apply,show ∀ (u : Axis) z p, post u (a+z,p) = post u (z,p)+(far a,0) from fun u z p => post_add u (z,p),keypoint,delta,Bool.false_eq_true,ite_true,ite_false,add_zero]
    congr 2
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel

abbrev Rem (X Y : Type) := Y × X × (Tr × X)
def groupSix (X Y : Type) : Base Y (Tr × X) ≃ Six × Rem X Y :=
  ⟨fun p => ((p.2.1.1,p.2.2.2),p.1,p.2.1.2,p.2.2.1),
   fun q => (q.2.1,(q.1.1,q.2.2.1),q.2.2.2,q.1.2),
   fun _ => rfl,fun _ => rfl⟩

theorem grouped (i : Base Y (Tr × X)) :
    groupSix X Y (step ((1:Tr),(0:X)) Y i) =
      (adv (groupSix X Y i).1,(groupSix X Y i).2) := by
  simp [step,groupSix,adv,add_comm]

end
end Atlas.Bridge

end

section

/-! ## A distinguished ternary coordinate -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (HasCube)
abbrev Ext (X : Type) := Tr × X

end
end Atlas.Bridge

end

section

/-! ## Offsets for the general construction -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

variable [AddCommGroup X] [Fintype K] {N : K → K → ℤ}

def jump (X : Type) [AddCommGroup X] := far ((1:Tr),(0:X))

def coding (h : Frame N) (e : D ↪ K) (f : D ↪ X) (g : K ↪ Ext X) : Key (jump X) D K where
  word := fun i j => N (e i) j
  sw := fun _ _ => h.sign _ _
  ortho := fun _ _ n => h.row _ _ (e.injective.ne n)
  col := fun i => ((0,f i),0)
  row := fun j => (0,g j)
  inj := by
    intro c v i j u b he
    have hu : u=b := by
      have hh := congrArg (fun p : Ext X × Ext X => p.1.1) he
      cases u <;> cases b <;> simp [delta,jump,far] at hh ⊢
    subst b
    have hw := add_right_cancel he
    simp only [Prod.mk_add_mk,zero_add,add_zero,Prod.mk.injEq] at hw
    exact ⟨f.injective hw.1.2,g.injective hw.2,rfl⟩

theorem make_key [Fintype D] [Fintype X] (h : Frame N)
    (hx : Fintype.card D ≤ Fintype.card X)
    (he : Fintype.card D ≤ Fintype.card K)
    (hg : Fintype.card K ≤ 3 * Fintype.card X) :
    Nonempty (Key (jump X) D K) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hx
  obtain ⟨g⟩ : Nonempty (K ↪ Ext X) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_prod,ZMod.card])
  exact ⟨coding h e f g⟩

theorem double_ext (hd : Function.Injective fun i : X => i+i) :
    Function.Injective fun i : Ext X => i+i := by
  intro i j he
  have hh : Function.Injective fun i : Tr => i+i := by unfold Function.Injective;decide
  exact Prod.ext (hh (congrArg Prod.fst he)) (hd (congrArg Prod.snd he))

theorem pba_ext [Fintype X] {A : Face (X × X)} (h : Reversible A) :
    ∃ B : Hub (Ext X) → ℤ, Full B :=
  ⟨_,make_full ((tripleGood.combine h).pull (AddEquiv.prodProdProdComm Tr X Tr X))⟩

end
end Atlas.Bridge

end

section

/-! ## Vector-valued boxes from words -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

variable [Fintype X] [Fintype Y]

theorem from_flat {A : Cube X D} (h : flat A) : AllScan A :=
  ⟨fun i j n => (h i j n).1,fun i j n => (h i j n).2.1,fun i j n => (h i j n).2.2⟩

theorem map_letters {A : Cube X D} (h : flat A) (f : D ↪ K) :
    AllScan (fun i j k => (A i j k).map f) := by
  apply from_flat
  intro i j n
  simpa only [plane,rot,map_dot f.injective] using h i j n

theorem root_letters [Fintype D] [Nonempty X] (h : Perfect (Fintype.card X) (Fintype.card D)) :
    ∃ U : Letters X X X D, AllScan U := by
  obtain ⟨A,u⟩ := h.general
  obtain ⟨f⟩ : Nonempty (Fin (Fintype.card D) ↪ D) :=
    Function.Embedding.nonempty_of_card_le (by simp)
  exact ⟨_,map_letters u f⟩

theorem arm_letters [NeZero n] (h : Perfect n k) (hm : m≤n) :
    ∃ W : Letters (Fin m) (ZMod n) (ZMod n) (Fin k), AllScan W := by
  obtain ⟨A,u⟩ := h.wrap
  obtain ⟨f⟩ : Nonempty (Fin m ↪ ZMod n) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,ZMod.card])
  let W : Letters (Fin m) (ZMod n) (ZMod n) (Fin k) := fun i j l => A (f i+j+l)
  have he (x y : ZMod n) (hne : x≠y) : ∑ l, dot (A (x+l)) (A (y+l))=0 := by
    have hu := Equiv.sum_comp (Equiv.addLeft x) (fun l => dot (A l) (A (l-(x-y))))
    simp only [Equiv.coe_addLeft,show ∀ l, x+l-(x-y)=y+l by intro l; abel] at hu
    exact hu.trans (u _ (sub_ne_zero.mpr hne))
  refine ⟨W,fun i j hne => ?_,fun i j hne => ?_,fun i j hne => ?_⟩
  · exact sum_eq_zero fun k _ => he _ _ (fun g => hne (f.injective (add_right_cancel g)))
  · rw [sum_comm]
    exact sum_eq_zero fun k _ => he _ _ (fun g => hne (add_left_cancel g))
  unfold change W
  simp only [show ∀ (a b : ZMod n), a+b+i=a+i+b by intros;abel,
    show ∀ (a b : ZMod n), a+b+j=a+j+b by intros;abel]
  exact sum_eq_zero fun k _ => he _ _ (fun g => hne (add_left_cancel g))

end
end Atlas.Bridge

end

section

/-! ## The special four-letter offsets at m = 3 -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

abbrev TrGrid := Ext Tr × Ext Tr
abbrev BoxFour := Fin 2 × Bool

def tetra : BoxFour → TrGrid
  | (0,false) => ((0,0),(0,0))
  | (0,true) => ((0,1),(0,0))
  | (1,false) => ((0,0),(1,0))
  | (1,true) => ((0,0),(0,1))

def extra : BoxFour → TrGrid
  | (0,false) => ((0,0),(0,0))
  | (0,true) => ((0,1),(2,1))
  | (1,false) => ((0,2),(0,2))
  | (1,true) => ((0,1),(1,0))

def keyFour : Key (jump Tr) BoxFour BoxFour where
  word := fun i j => pm (xor (decide (i.1=1 ∧ j.1=1)) (i.2 && j.2))
  sw := fun _ _ => pm_unit _
  ortho := by decide +kernel
  col := tetra
  row := extra
  inj := by decide +kernel

end
end Atlas.Bridge

end
