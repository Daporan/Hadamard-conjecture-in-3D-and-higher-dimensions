module

public import Hadamard.Basic

@[expose] public section

/-!
# Lifting cubes along the directions of a finite affine plane
-/

section

/-! ## Affine invariance of the field coordinates -/

open ProjectiveCube (Cube HadamardCube Off HasCube second third Numbering numbering exchange sum_pairs)

namespace Lift

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (n : Numbering F)
variable {X : Type} (V A B C : Cube X)

def block (g : Cube (F × X)) (r y z : F) : Cube X :=
  fun a b c => g (r,a) (y,b) (z,c)

def affine (m c : F) (x : F × X) : F × X :=
  (m * x.1 + c, x.2)

def Invariant (g : Cube (F × X)) : Prop :=
  ∀ m c : F, m ≠ 0 → ∀ x y z, g (affine m c x) (affine m c y) (affine m c z) = g x y z

variable [Fintype X] [DecidableEq X]

def d (a b : X) : ℤ := if a = b then (Fintype.card X : ℤ)^2 else 0

def dot (v t : Cube X) (a b : X) : ℤ :=
  ∑ i : X, ∑ j : X, v a i j * t b i j

def Good (v : Cube X) : Prop := ∀ a b, dot v v a b = d a b

def GoodBlocks (g : Cube (F × X)) : Prop :=
  ∀ r y z, Good (block g r y z)

omit [DecidableEq X] in
theorem neg_cube {g : Cube X} (h : HadamardCube g) : HadamardCube (-g) := by
  obtain ⟨sg,g₁,g₂,g₃⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    rcases sg x y z with hx|hx <;> simp [hx]
  · simpa only [Off, Pi.neg_apply, neg_mul_neg] using g₁
  · simpa only [Off, second, Pi.neg_apply, neg_mul_neg] using g₂
  · simpa only [Off, third, Pi.neg_apply, neg_mul_neg] using g₃

theorem good_of_off {g : Cube X} (sg : ∀ x y z, g x y z = 1 ∨ g x y z = -1)
    (hg : Off g) : Good g := by
  intro i j
  by_cases hij : i = j
  · subst j
    have sq (y z : X) : g i y z * g i y z = 1 := by
      rcases sg i y z with h|h <;> simp [h]
    simp [dot, sq, d, pow_two]
  · simpa [dot,d,hij] using hg i j hij

theorem good_three {g : Cube X} (h : HadamardCube g) :
    Good g ∧ Good (second g) ∧ Good (third g) := by
  obtain ⟨sg,g₁,g₂,g₃⟩ := h
  exact ⟨good_of_off sg g₁, good_of_off (fun x y z => sg y x z) g₂,
    good_of_off (fun x y z => sg y z x) g₃⟩

/-- Plane correlations at fixed first-coordinate indices a and b. -/
def corr (g : Cube (F × X)) (a b : X) (r s : F) : ℤ :=
  ∑ y, ∑ z, g (r,a) y z * g (s,b) y z

omit [Field F] [DecidableEq F] [DecidableEq X] in
theorem split_sum (f : F × X → F × X → ℤ) :
    (∑ y, ∑ z, f y z) =
    ∑ y : F, ∑ z : F, ∑ i : X, ∑ j : X, f (y,i) (z,j) := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]

omit [Field F] [DecidableEq F] in
theorem corr_diag {g : Cube (F × X)} (hg : GoodBlocks g) (a b : X) (r : F) :
    corr g a b r r = (Fintype.card F : ℤ)^2 * d a b := by
  unfold corr
  rw [split_sum]
  change (∑ y, ∑ z, dot (block g r y z) (block g r y z) a b) = _
  simp [hg _ _ _ a b]
  ring

omit [DecidableEq F] [DecidableEq X] in
theorem corr_other {g : Cube (F × X)} (hi : Invariant g) (a b : X)
    (r s : F) (hrs : r ≠ s) :
    corr g a b r s = corr g a b 0 1 := by
  let m := s - r
  have hm : m ≠ 0 := sub_ne_zero.mpr hrs.symm
  let e : F × X ≃ F × X :=
    ((Equiv.mulLeft₀ m hm).trans (Equiv.addRight r)).prodCongr (Equiv.refl X)
  have he (x : F × X) : e x = affine m r x := rfl
  have h1 : affine m r (0,a) = (r,a) := by simp [affine]
  have h2 : affine m r (1,b) = (s,b) := by simp [affine, m]
  unfold corr
  symm
  apply Fintype.sum_equiv e
  intro y
  apply Fintype.sum_equiv e
  intro z
  rw [he, he, ← h1, ← h2, hi m r hm, hi m r hm]

def aggregate (g : Cube (F × X)) (y z : F) : Cube X :=
  fun a i j => ∑ r : F, g (r,a) (y,i) (z,j)

omit [Field F] [DecidableEq F] [DecidableEq X] in
theorem corr_total (g : Cube (F × X)) (a b : X) :
    (∑ r, ∑ s, corr g a b r s) =
      ∑ y, ∑ z, dot (aggregate g y z) (aggregate g y z) a b := by
  unfold corr
  rw [exchange, split_sum]
  simp only [dot, aggregate, Finset.sum_mul_sum]

end Lift

end

section

/-!
# Projective directions with a prescribed total

The list L gives all initial directions other than the three distinguished
ones. Any further directions are filled by opposite pairs of cubes. On
lines missing the origin, the sum is W minus the parallel block. The
correction in Mix allows an arbitrary total W.
-/

open ProjectiveCube (Cube HadamardCube Off HasCube second third Numbering sum_pairs)
open Lift (Invariant affine dot d Good GoodBlocks neg_cube good_three aggregate corr
  corr_total corr_diag corr_other)

namespace Loose

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (n : Numbering F)
variable {X : Type} (V A B C : Cube X) (L : List (Cube X)) (W : Cube X)

def slope : List (Cube X) → ℕ → Cube X
  | [], t => if t % 2 = 0 then A else -A
  | x :: _, 0 => x
  | _ :: xs, t+1 => slope xs t

def mask (u w : F) : Cube X :=
  if u = 0 then (if w = 0 then V else B)
  else slope A (A :: C :: L) (n.e (w * u⁻¹)).val

def H (x y z : F × X) : ℤ :=
  mask n V A B C L (x.1 - z.1) (y.1 - z.1) x.2 y.2 z.2

/-- Summing a block along its first field coordinate gives the indicated
linear combination of the central and parallel blocks. -/
def Profile (g : Cube (F × X)) (v t w : Cube X) : Prop :=
  ∀ (y z : F) (a b c : X), (∑ r : F, g (r,a) (y,b) (z,c)) =
    if y = z then v a b c + (↑(Fintype.card F) - 1) * t a b c else w a b c - t a b c

theorem invariantH : Invariant (H n V A B C L) := by
  intro m c hm x y z
  have inv (u w : F) : mask n V A B C L (m * u) (m * w) = mask n V A B C L u w := by
    unfold mask
    simp only [mul_eq_zero, hm, false_or, mul_inv_rev, ← mul_assoc]
    have h : m * w * u⁻¹ * m⁻¹ = w * u⁻¹ := by
      calc
        _ = (w * u⁻¹) * (m * m⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hm, mul_one]
    rw [h]
  simp only [H, affine, add_sub_add_right_eq_sub, ← mul_sub, inv]

private theorem slope_sum_range (a b c : X) (k : ℕ) :
    (∑ t ∈ Finset.range (L.length + 2*k), slope A L t a b c) = L.sum a b c := by
  induction L with
  | nil =>
    simp only [List.length_nil, zero_add, List.sum_nil, Pi.zero_apply]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k+1) = 2*k + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp [slope]
  | cons x xs ih =>
    rw [List.length_cons,show xs.length + 1 + 2*k = xs.length + 2*k + 1 by omega,
      Finset.sum_range_succ']
    simp only [slope,ih,List.sum_cons,Pi.add_apply]
    ring

omit [DecidableEq F] in
private theorem slope_sum (hW : W = A + B + C + L.sum) (hlen : Odd L.length)
    (hp : L.length + 2 ≤ Fintype.card F) (ho : Odd (Fintype.card F)) (a b c : X) :
    (∑ t : F, slope A (A :: C :: L) (n.e t).val a b c) = W a b c - B a b c := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Fintype.card F = (A :: C :: L).length + 2*k := by
    refine ⟨(Fintype.card F - (L.length+2))/2, ?_⟩
    rw [Nat.odd_iff] at ho hlen
    simp only [List.length_cons]
    omega
  rw [n.e.sum_comp (fun i => slope A (A :: C :: L) i.val a b c),
    Fin.sum_univ_eq_sum_range (fun i => slope A (A :: C :: L) i a b c), hk,
    slope_sum_range,hW]
  simp only [List.sum_cons,Pi.add_apply]
  ring

private theorem replace_zero (f : F → ℤ) (x : ℤ) :
    (∑ u, if u = 0 then x else f u) = (∑ u, f u) + (x - f 0) := by
  have h (u : F) : (if u = 0 then x else f u) =
      f u + (if u = 0 then x - f 0 else 0) := by
    by_cases h : u = 0 <;> simp [h]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq' 0 (fun _ => x - f 0)]

/-- On a line w = m*u + d the slope m + d/u runs through all finite
directions if d ≠ 0, with m replaced by the vertical direction at u = 0. -/
private theorem line_sum (hW : W = A + B + C + L.sum) (hlen : Odd L.length)
    (hp : L.length + 2 ≤ Fintype.card F) (ho : Odd (Fintype.card F)) (a b c : X) (m d : F)
    (T : Cube X) (hm : slope A (A :: C :: L) (n.e m).val = T) :
    (∑ u : F, mask n V A B C L u (m * u + d) a b c) =
      if d = 0 then V a b c + (↑(Fintype.card F) - 1) * T a b c else W a b c - T a b c := by
  let f (t : F) := slope A (A :: C :: L) (n.e t).val a b c
  have h (u : F) : mask n V A B C L u (m*u+d) a b c =
      if u = 0 then (if d = 0 then V a b c else B a b c)
      else f (m + d*u⁻¹) := by
    by_cases hu : u = 0
    · simp [hu, mask]; split <;> rfl
    · simp [mask, hu, f, add_mul]
  simp_rw [h]
  rw [replace_zero (fun u => f (m + d*u⁻¹))]
  have hf : f m = T a b c := by simp [f, hm]
  by_cases hd : d = 0
  · simp [hd, hf]; ring
  · let e := ((Equiv.inv F).trans (Equiv.mulLeft₀ d hd)).trans (Equiv.addLeft m)
    have hs : (∑ u, f (m + d*u⁻¹)) = W a b c - B a b c :=
      (e.sum_comp f).trans (slope_sum n A B C L W hW hlen hp ho a b c)
    rw [hs]
    simp [hd, hf]

private theorem vertical_sum (hW : W = A + B + C + L.sum) (hlen : Odd L.length)
    (hp : L.length + 2 ≤ Fintype.card F) (ho : Odd (Fintype.card F)) (a b c : X) (u : F) :
    (∑ w : F, mask n V A B C L u w a b c) =
      if u = 0 then V a b c + (↑(Fintype.card F) - 1) * B a b c else W a b c - B a b c := by
  by_cases hu : u = 0
  · have h (w : F) : mask n V A B C L u w a b c =
        if w = 0 then V a b c else B a b c := by
      simp only [mask, hu, ite_true]; split <;> rfl
    simp_rw [h]
    rw [replace_zero (fun _ => B a b c)]
    simp [hu]; ring
  · simp only [mask, hu, ite_false]
    exact (Equiv.sum_comp (Equiv.mulRight₀ u⁻¹ (inv_ne_zero hu))
      (fun t => slope A (A :: C :: L) (n.e t).val a b c)).trans (slope_sum n A B C L W hW hlen hp ho a b c)

theorem profile1 (hW : W = A + B + C + L.sum) (hlen : Odd L.length)
    (hp : L.length + 2 ≤ Fintype.card F) (ho : Odd (Fintype.card F)) : Profile (H n V A B C L) V A W := by
  intro y z a b c
  have h := line_sum n V A B C L W hW hlen hp ho a b c 0 (y-z) A (by simp [n.zero, slope])
  simp only [zero_mul, zero_add, sub_eq_zero] at h
  exact ((Equiv.subRight z).sum_comp (fun u => mask n V A B C L u (y-z) a b c)).trans h

theorem profile2 (hW : W = A + B + C + L.sum) (hlen : Odd L.length)
    (hp : L.length + 2 ≤ Fintype.card F) (ho : Odd (Fintype.card F)) :
    Profile (second (H n V A B C L)) (second V) (second B) (second W) := by
  intro y z a b c
  have h := vertical_sum n V A B C L W hW hlen hp ho b a c (y-z)
  simp only [sub_eq_zero] at h
  exact ((Equiv.subRight z).sum_comp (fun w => mask n V A B C L (y-z) w b a c)).trans h

theorem profile3 (hW : W = A + B + C + L.sum) (hlen : Odd L.length)
    (hp : L.length + 2 ≤ Fintype.card F) (ho : Odd (Fintype.card F)) :
    Profile (third (H n V A B C L)) (third V) (third C) (third W) := by
  intro y z a b c
  have hm : slope A (A :: C :: L) (n.e 1).val = C := by
    rw [n.one]
    rfl
  have h := line_sum n V A B C L W hW hlen hp ho b c a 1 (z-y) C hm
  simp only [sub_eq_zero, @eq_comm _ z y] at h
  refine Eq.trans ?_ h
  apply Fintype.sum_equiv (Equiv.subLeft y)
  intro r
  change mask n V A B C L (y-r) (z-r) b c a = mask n V A B C L (y-r) (1 * (y-r) + (z-y)) b c a
  rw [show (1 : F) * (y-r) + (z-y) = z-r by ring]

variable [Fintype X] [DecidableEq X]

/-- Mixed plane identity allowing a nonzero sum of directions. -/
def Mix (v t w : Cube X) : Prop :=
  ∀ i j, (∑ y, ∑ z, (v i y z * t j y z + t i y z * v j y z +
      (w i y z - t i y z) * (w j y z - t j y z))) =
    if i = j then 2 * (Fintype.card X : ℤ)^2 else 0

def Compatible (v t w : Cube X) : Prop := Good v ∧ Good t ∧ Mix v t w

theorem dot_mix {v t W : Cube X} (hc : Compatible v t W) (m : ℤ) (a b : X) :
    let w : Cube X := fun i j k => v i j k + m * t i j k
    dot w w a b = (1 + m^2) * d a b + m * (2 * d a b - dot (W-t) (W-t) a b) := by
  have h : dot (fun i j k => v i j k + m * t i j k)
      (fun i j k => v i j k + m * t i j k) a b =
      dot v v a b + m * (dot v t a b + dot t v a b) + m^2 * dot t t a b := by
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  dsimp only

  have hh : dot v t a b + dot t v a b + dot (W-t) (W-t) a b = 2 * d a b := by
    have hz := hc.2.2 a b
    simp only [Finset.sum_add_distrib] at hz
    simpa only [dot,Pi.sub_apply,d,mul_ite,mul_zero] using hz
  rw [h, hc.1, hc.2.1, ← hh, add_sub_cancel_right]
  ring

omit [Field F] in
theorem corr_via_profile {g : Cube (F × X)} {v t W : Cube X} (hc : Compatible v t W)
    (hp : Profile g v t W) (a b : X) :
    (∑ r, ∑ s, corr g a b r s) = (Fintype.card F : ℤ)^3 * d a b := by
  rw [corr_total]
  let m := (Fintype.card F : ℤ) - 1
  let x := (1 + m^2) * d a b + m * (2 * d a b - dot (W-t) (W-t) a b)
  refine Eq.trans (sum_pairs _ x (dot (W-t) (W-t) a b) ?_) ?_
  · intro y z
    by_cases h : y = z
    · have hagg : aggregate g y z = (fun i j k => v i j k + m * t i j k) := by
        funext i j k
        exact (hp y z i j k).trans (ite_eq_left h)
      rw [hagg, ite_eq_left h]
      exact dot_mix hc m a b
    · have hagg : aggregate g y z = W - t := by
        funext i j k
        exact (hp y z i j k).trans (ite_eq_right h)
      rw [hagg, ite_eq_right h]

  · dsimp [x, m]
    ring

end Loose

end

section

/-! ## Sums and Gram matrices of a list of blocks -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

abbrev Arr (X : Type) := ProjectiveCube.Cube X

inductive Axis where
| x | y | z
deriving DecidableEq
open Axis

def view (d : Axis) (A : X → X → X → Y) : X → X → X → Y :=
  match d with
  | x => A
  | y => fun i j k => A j i k
  | z => fun i j k => A j k i

def Signed (A : Arr X) := ∀ i j k, A i j k=1 ∨ A i j k= -1

variable {V A B : Arr X} {L R : List (Arr X)}

theorem Signed.neg (h : Signed A) : Signed (-A) := by
  intro i j k;rcases h i j k with g|g <;> simp [g]

theorem Signed.see (h : Signed A) (d : Axis) : Signed (view d A) := by
  intro i j k; cases d
  · exact h i j k
  · exact h j i k
  · exact h j k i

def Safe (L : List (Arr X)) := ∀ A∈L, Signed A

theorem Safe.join (hl : Safe L) (hr : Safe R) : Safe (L++R) := by
  intro A h
  exact Or.elim (List.mem_append.mp h) (hl _) (hr _)

variable [Fintype X]

def gram (d : Axis) (i j : X) (A : Arr X) := Lift.dot (view d A) (view d A) i j

def net (L : List (Arr X)) (d : Axis) (i j : X) := (L.map (gram d i j)).sum

def clear (L : List (Arr X)) := Safe L ∧ ∀ d i j, i ≠ j → net L d i j=0

theorem net_join (L R : List (Arr X)) (d : Axis) (i j : X) :
    net (L++R) d i j=net L d i j+net R d i j := by simp [net]

theorem singleton (ha : ProjectiveCube.HadamardCube A) : clear [A] := by
  refine ⟨by intro C h;rw [List.mem_singleton] at h;exact h.symm ▸ ha.1,fun d i j h => ?_⟩
  simp only [net,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  cases d
  · exact ha.2.1 i j h
  · exact ha.2.2.1 i j h
  · exact ha.2.2.2 i j h

theorem clear.join (hl : clear L) (hr : clear R) : clear (L++R) := by
  refine ⟨hl.1.join hr.1,fun d i j h => ?_⟩
  rw [net_join,hl.2 d i j h,hr.2 d i j h,add_zero]

def gather [Fintype I] (A : I → Arr X) : List (Arr X) := univ.toList.map A

omit [Fintype X] in
theorem gather_safe [Fintype I] {C : I → Arr X} (hs : ∀ t, Signed (C t)) :
    Safe (gather C) := by
  intro A h
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  exact hs t

omit [Fintype X] in
theorem gather_size [Fintype I] (C : I → Arr X) : (gather C).length = Fintype.card I := by
  simp [gather]

omit [Fintype X] in
theorem gather_sum [Fintype I] (C : I → Arr X) : (gather C).sum = ∑ t, C t :=
  Finset.sum_map_toList _ _

theorem gather_net [Fintype I] (C : I → Arr X) (d : Axis) (i j : X) :
    net (gather C) d i j=∑ t, gram d i j (C t) := by
  simp [net,gather,Finset.sum_map_toList]

end
end Atlas

end

section

/-! ## Assigning a block to each direction -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off Numbering HasCube)
open Lift (corr d block Good Invariant good_three corr_other)
open Loose (slope mask H Compatible Mix Profile)
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (u : Numbering F)
variable {V A B C W : Arr X} {L : List (Arr X)}

theorem slope_all {D : Arr X} (hd : Signed D) (hs : Safe L) (j : ℕ) :
    Signed (slope D L j) := by
  induction L generalizing j with
  | nil => rw [slope];split;exact hd;exact hd.neg
  | cons a l ih =>
    cases j
    · exact hs a List.mem_cons_self
    · exact ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) _

theorem mask_safe (hv : Signed V) (hs : Safe (A::B::C::L)) (a b : F) :
    Signed (mask u V A B C L a b) := by
  rw [mask]
  split
  · split
    · exact hv
    · exact hs B (by simp)
  exact slope_all (hs A (by simp)) (by intro D hd; exact hs D (by simp at hd ⊢;tauto)) _

theorem slope_total (A : Arr X) (L : List (Arr X)) (f : Arr X → ℤ) :
    ∑ i∈range L.length, f (slope A L i)=(L.map f).sum := by
  induction L with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,sum_range_succ']
    simp [slope,ih,add_comm]

omit [DecidableEq F] in
theorem finite_total (A : Arr X) (hc : L.length=Fintype.card F) (f : Arr X → ℤ) :
    ∑ t : F, f (slope A L (u.e t).val)=(L.map f).sum := by
  rw [u.e.sum_comp (fun i => f (slope A L i.val)),
    Fin.sum_univ_eq_sum_range (fun i => f (slope A L i)), ← hc,slope_total]

theorem replace_one (f : F → ℤ) (x : ℤ) :
    (∑ t, if t=0 then x else f t) = (∑ t, f t)+x-f 0 := by
  have he (t : F) : (if t=0 then x else f t)=f t+(if t=0 then x-f 0 else 0) := by
    by_cases h : t=0 <;> simp [h]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  ring

theorem mask_total (V A B C : Arr X) (hc : L.length+2=Fintype.card F) (f : Arr X → ℤ) :
    (∑ a : F, ∑ b : F, f (mask u V A B C L a b))=
      f V+((Fintype.card F:ℤ)-1)*((A::B::C::L).map f).sum := by
  let T := ((A::C::L).map f).sum
  have hh (a : F) : (∑ b : F, f (mask u V A B C L a b))=
      if a=0 then (f V+((Fintype.card F:ℤ)-1)*f B) else T := by
    by_cases ha : a=0
    · have h (b : F) : f (mask u V A B C L a b) = if b=0 then f V else f B := by
        by_cases hb : b=0 <;> simp [mask,ha,hb]
      simp only [h,ite_eq_left ha,replace_one (fun _ : F => f B),sum_const,card_univ,nsmul_eq_mul]
      ring
    simp only [mask,ite_eq_right ha]
    let g (t : F) := f (slope A (A::C::L) (u.e t).val)
    exact (Equiv.sum_comp (Equiv.mulRight₀ a⁻¹ (inv_ne_zero ha)) g).trans
      (finite_total u A (by simpa using hc) f)
  simp only [hh]
  rw [replace_one (fun _ : F => T)]
  simp only [sum_const,card_univ,nsmul_eq_mul,T,
    List.map_cons,List.sum_cons]
  ring

end
end Atlas

end

section

/-! ## Comparisons at a common field coordinate -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off Numbering HasCube)
open Lift (corr d block Good Invariant good_three corr_other)
open Loose (slope mask H Compatible Mix Profile)
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (u : Numbering F)
variable {V A B C W : Arr X} {L : List (Arr X)}

omit [DecidableEq F] in
theorem spread (f : F → F → ℤ) (r : F) (e : Axis) :
    (∑ y, ∑ z, view e (fun x y z => f (x-z) (y-z)) r y z)=∑ a, ∑ b, f a b := by
  cases e
  · rw [sum_comm]
    apply Fintype.sum_equiv (Equiv.subLeft r)
    intro z
    exact Equiv.sum_comp (Equiv.subRight z) (f (r-z))
  · rw [sum_comm, sum_comm (f:=f)]
    apply Fintype.sum_equiv (Equiv.subLeft r)
    intro z
    exact Equiv.sum_comp (Equiv.subRight z) (fun u => f u (r-z))
  apply Fintype.sum_equiv (Equiv.subRight r)
  intro z
  exact Equiv.sum_comp (Equiv.subRight r) (f (z-r))

variable [Fintype X]

theorem same (V A B C : Arr X) (hc : L.length+2=Fintype.card F)
    (e : Axis) (i j : X) (r : F) :
    corr (view e (H u V A B C L)) i j r r =
      gram e i j V+((Fintype.card F:ℤ)-1)*net (A::B::C::L) e i j := by
  unfold corr
  rw [Lift.split_sum]
  let f (a b : F) := gram e i j (mask u V A B C L a b)
  refine Eq.trans ?_ ((spread f r e).trans (mask_total u V A B C hc (gram e i j)))
  cases e <;> rfl

variable [DecidableEq X]

theorem same_exact (hv : HadamardCube V) (hs : clear (A::B::C::L)) (hc : L.length+2=Fintype.card F)
    (e : Axis) (i j : X) (r : F) :
    corr (view e (H u V A B C L)) i j r r=(Fintype.card F:ℤ)^2*d i j := by
  by_cases he : i=j
  · subst j
    have hh : Signed (H u V A B C L) := fun x y z =>
      mask_safe u hv.1 hs.1 (x.1-z.1) (y.1-z.1) x.2 y.2 z.2
    have sqr (s t : F × X) :
        view e (H u V A B C L) (r,i) s t * view e (H u V A B C L) (r,i) s t=1 := by
      rcases hh.see e (r,i) s t with h|h <;> simp [h]
    simp [corr,sqr,d,Fintype.card_prod]
    ring
  have hh : gram e i j V=0 := by
    have := (singleton hv).2 e i j he
    simpa [net] using this
  rw [same u V A B C hc,hh,hs.2 e i j he]
  simp [d,he]

end
end Atlas

end

section

/-! ## Comparisons at distinct field coordinates -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off Numbering HasCube)
open Lift (corr d block Good Invariant good_three corr_other)
open Loose (slope mask H Compatible Mix Profile)
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (u : Numbering F)
variable {V A B C W : Arr X} {L : List (Arr X)}

variable [Fintype X] [DecidableEq X]

/-- The whole sum already equals the contribution from equal field
coordinates, so the common off-diagonal correlation is zero. -/
theorem other_zero {g : Arr (F × X)} {v t W : Arr X} (hi : Invariant g) (hg : ∀ i j r, corr g i j r r=(Fintype.card F:ℤ)^2*d i j)
    (hc : Compatible v t W) (hp : Profile g v t W) (a b : X) :
    corr g a b 0 1 = 0 := by
  have h := ProjectiveCube.sum_pairs (corr g a b) ((Fintype.card F : ℤ)^2 * d a b) (corr g a b 0 1) (by
    intro r s
    split
    · subst s; exact hg a b r
    · exact corr_other hi a b r s (by assumption))
  rw [Loose.corr_via_profile hc hp] at h
  have hz : (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) * corr g a b 0 1 = 0 := by
    calc
      _ = (Fintype.card F : ℤ) * ((Fintype.card F : ℤ)^2 * d a b + (Fintype.card F - 1 : ℤ) * corr g a b 0 1) -
        (Fintype.card F : ℤ)^3 * d a b := by ring
      _ = 0 := by rw [← h, sub_self]
  have hlt : 1 < Fintype.card F := Fintype.one_lt_card
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by omega) (by omega))

theorem off_of_profile {g : Arr (F × X)} {v t W : Arr X} (hi : Invariant g)
    (hg : ∀ i j r, corr g i j r r=(Fintype.card F:ℤ)^2*d i j) (hc : Compatible v t W) (hp : Profile g v t W) : Off g := by
  rintro ⟨r,a⟩ ⟨s,b⟩ hne
  change corr g a b r s = 0
  by_cases h : r = s
  · subst s
    have hab : a ≠ b := fun he => hne (by rw [he])
    rw [hg]
    simp [d, hab]
  · rw [corr_other hi a b r s h, other_zero hi hg hc hp]

structure Frame (V A B C W : Arr X) (L : List (Arr X)) : Prop where
  center : HadamardCube V
  entire : clear (A::B::C::L)
  total : W=A+B+C+L.sum
  first : Compatible V A W
  second : Compatible (second V) (second B) (second W)
  third : Compatible (third V) (third C) (third W)

theorem realize (hf : Frame V A B C W L) (hc : L.length+2=Fintype.card F)
    (ho : Odd (Fintype.card F)) : HadamardCube (H u V A B C L) := by
  have hi := Loose.invariantH u V A B C L
  have h₂ : Invariant (second (H u V A B C L)) := fun m c hm x y z => hi m c hm y x z
  have h₃ : Invariant (third (H u V A B C L)) := fun m c hm x y z => hi m c hm y z x
  have hl : Odd L.length := by rw [Nat.odd_iff] at ho ⊢;omega
  have h := same_exact u hf.center hf.entire hc
  exact ⟨fun x y z => mask_safe u hf.center.1 hf.entire.1 (x.1-z.1) (y.1-z.1) x.2 y.2 z.2,
    off_of_profile hi (h .x) hf.first (Loose.profile1 u V A B C L W hf.total hl hc.le ho),
    off_of_profile h₂ (h .y) hf.second (Loose.profile2 u V A B C L W hf.total hl hc.le ho),
    off_of_profile h₃ (h .z) hf.third (Loose.profile3 u V A B C L W hf.total hl hc.le ho)⟩

end
end Atlas

end

section

/-! ## Adding opposite pairs and choosing a finite field -/

namespace Atlas
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (second third HadamardCube Off HasCube)
open Lift (d Good good_three)
open Loose (Compatible Mix)
variable {V A B C W : Arr X} {L R : List (Arr X)}

variable [Fintype X] [DecidableEq X]

theorem Frame.pad (hf : Frame V A B C W L) (n : ℕ) :
    ∃ R : List (Arr X), R.length=L.length+2*n ∧ Frame V A B C W R := by
  induction n with
  | zero => exact ⟨L,by simp,hf⟩
  | succ n ih =>
    obtain ⟨R,hr,h⟩ := ih
    refine ⟨R++[V,-V],by simp [hr];omega,h.center,?_,?_,h.first,h.second,h.third⟩
    · exact h.entire.join ((singleton h.center).join (singleton (Lift.neg_cube h.center)))
    simp [h.total]

theorem Frame.extend (hf : Frame V A B C W L) (hq : IsPrimePow q) (ho : Odd q)
    (hlen : Odd L.length) (hc : L.length+2≤q) (h5 : 5≤q) :
    HasCube (Fintype.card X*q) := by
  obtain ⟨a,ha⟩ : ∃ a : ℕ, L.length+2*a+2=q := by
    refine ⟨(q-(L.length+2))/2,?_⟩
    rw [Nat.odd_iff] at ho hlen
    omega
  obtain ⟨R,hr,h⟩ := hf.pad a
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have he : Fintype.card F = p^k :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p k hk.ne')
  obtain ⟨u⟩ := ProjectiveCube.numbering (F:=F) (by rwa [he])
  have hg := realize u h (by rwa [he,hr]) (by rwa [he])
  let e : Fin (Fintype.card X*p^k) ≃ F × X := (Fintype.equivFinOfCardEq (by
    simp [he, Nat.mul_comm])).symm
  exact ⟨_,hg.pullback e⟩

end
end Atlas

end
