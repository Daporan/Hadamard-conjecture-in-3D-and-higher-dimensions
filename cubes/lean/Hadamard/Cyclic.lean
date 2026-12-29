module

public import Hadamard.Tables

@[expose] public section

/-!
# Cyclic certificates and verification by binary arithmetic
-/

section

/-! ## Autocorrelation tests and multiplier orbits -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace CyclicCube
variable {n : ℕ} [NeZero n]
abbrev Z (n : ℕ) := ZMod n
abbrev SignTable (n : ℕ) := Z n → Z n → ℤ

def loop (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => loop f n + f n

def total (f : Z n → ℤ) : ℤ :=
  loop (fun i => f i) n

theorem total_eq (f : Z n → ℤ) :
    total f = ∑ i, f i := by
  have loop_eq (g : ℕ → ℤ) (m : ℕ) :
      loop g m = ∑ i ∈ Finset.range m, g i := by
    induction m with
    | zero => simp [loop]
    | succ k ih => rw [loop, ih, Finset.sum_range_succ]
  rw [total, loop_eq, Finset.sum_range]
  let e : Fin n ≃ Z n := {
    toFun := fun i => (i.val : Z n)
    invFun := fun z => ⟨z.val, z.val_lt⟩
    left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
    right_inv := fun z => ZMod.natCast_zmod_val z }
  exact e.sum_comp f

def count (t : SignTable n) (h k : Z n) : ℤ :=
  total fun u => total fun w => t u w * t (u+h) (w+k)

def fromBits (n bits : ℕ) (u w : Z n) : ℤ :=
  if Nat.testBit bits (u.val*n + w.val) then -1 else 1

/-- Periodic scalar autocorrelation. -/
def ac (t : SignTable n) (h k : Z n) : ℤ :=
  ∑ u, ∑ w, t u w * t (u+h) (w+k)

/-- The entries are signs, with the three distinguished lines positive.
The noncentral rows have sum one. All nontrivial autocorrelations along
the three distinguished directions are one. -/
structure Balanced (t : SignTable n) : Prop where
  sign : ∀ u w, t u w = 1 ∨ t u w = -1
  axes : ∀ u, t 0 u = 1 ∧ t u 0 = 1 ∧ t u u = 1
  row : ∀ u, u ≠ 0 → ∑ w, t u w = 1
  along : ∀ h, h ≠ 0 → ac t h 0 = 1
  across : ∀ h, h ≠ 0 → ac t 0 h = 1
  diag : ∀ h, h ≠ 0 → ac t h h = 1

theorem count_eq (t : SignTable n) (h k : Z n) : count t h k = ac t h k := by
  simp only [count, ac, total_eq]

theorem of_bits {bits : ℕ}
    (axes : ∀ u : Z n, fromBits n bits 0 u = 1 ∧ fromBits n bits u 0 = 1 ∧ fromBits n bits u u = 1)
    (row : ∀ u : Z n, u ≠ 0 → total (fromBits n bits u) = 1)
    (along : ∀ h : Z n, h ≠ 0 → count (fromBits n bits) h 0 = 1)
    (across : ∀ h : Z n, h ≠ 0 → count (fromBits n bits) 0 h = 1)
    (diag : ∀ h : Z n, h ≠ 0 → count (fromBits n bits) h h = 1) :
    Balanced (fromBits n bits) := by
  refine ⟨?_, axes, ?_, ?_, ?_, ?_⟩
  · intro x y; unfold fromBits; split <;> simp
  · simpa only [total_eq] using row
  · simpa only [count_eq] using along
  · simpa only [count_eq] using across
  · simpa only [count_eq] using diag

theorem ac_neg (t : SignTable n) (h k : Z n) : ac t (-h) (-k) = ac t h k := by
  unfold ac
  symm
  apply Fintype.sum_equiv (Equiv.addRight h)
  intro x
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro y
  change _ = t (x+h) (y+k) * t (x+h+ -h) (y+k+ -k)
  rw [add_neg_cancel_right, add_neg_cancel_right, mul_comm]

theorem ac_scale {t : SignTable n} (m : Z n) (hm : IsUnit m)
    (ht : ∀ x y, t (m*x) (m*y) = t x y) (h k : Z n) :
    ac t (m*h) (m*k) = ac t h k := by
  obtain ⟨u, rfl⟩ := hm
  unfold ac
  symm
  apply Fintype.sum_equiv (Units.mulLeft u)
  intro x
  apply Fintype.sum_equiv (Units.mulLeft u)
  intro y
  change _ = t (u.val*x) (u.val*y) * t (u.val*x+u.val*h) (u.val*y+u.val*k)
  rw [← mul_add, ← mul_add, ht, ht]

def Triple (t : SignTable n) (h : Z n) : Prop :=
  count t h 0 = 1 ∧ count t 0 h = 1 ∧ count t h h = 1

instance decidableTriple (t : SignTable n) (h : Z n) : Decidable (Triple t h) := by
  unfold Triple; infer_instance

theorem triple_neg {t : SignTable n} {h : Z n} (hh : Triple t h) :
    Triple t (-h) := by
  simp only [Triple, count_eq] at *
  have a := ac_neg t h 0
  have b := ac_neg t 0 h
  rw [neg_zero] at a b
  rw [a, b, ac_neg]
  exact hh

theorem triple_scale {t : SignTable n} {m : Z n} (hm : IsUnit m)
    (ht : ∀ x y, t (m*x) (m*y) = t x y) {h : Z n} (hh : Triple t (m*h)) :
    Triple t h := by
  simp only [Triple, count_eq] at *
  have a := ac_scale m hm ht h 0
  have b := ac_scale m hm ht 0 h
  rw [mul_zero] at a b
  rwa [a, b, ac_scale m hm ht] at hh

def covered (m : Z n) (reps : List (Z n)) : ℕ → Z n → Bool
  | 0, _ => false
  | j+1, h => reps.contains h || reps.contains (-h) || covered m reps j (m*h)

theorem triple_of_cover {t : SignTable n} {m : Z n} (hm : IsUnit m)
    (ht : ∀ x y, t (m*x) (m*y) = t x y) {reps : List (Z n)}
    (hr : ∀ x ∈ reps, Triple t x) {j : ℕ} {h : Z n}
    (hc : covered m reps j h = true) : Triple t h := by
  induction j generalizing h with
  | zero => simp [covered] at hc
  | succ j ih =>
    simp only [covered, Bool.or_eq_true, List.contains_iff_mem] at hc
    rcases hc with (h' | h') | h'
    · exact hr _ h'
    · simpa only [neg_neg] using triple_neg (hr _ h')
    · exact triple_scale hm ht (ih h')

/-- For order 130 the scaling group uses two generators. -/
def coveredTwice (m u : Z n) (reps : List (Z n)) (k : ℕ) : ℕ → Z n → Bool
  | 0, _ => false
  | j+1, h => covered m reps k h || coveredTwice m u reps k j (u*h)

theorem triple_of_coverTwice {t : SignTable n} {m u : Z n} (hm : IsUnit m) (hu : IsUnit u)
    (ht : ∀ x y, t (m*x) (m*y) = t x y) (hs : ∀ x y, t (u*x) (u*y) = t x y)
    {reps : List (Z n)} (hr : ∀ x ∈ reps, Triple t x) {k j : ℕ} {h : Z n}
    (hc : coveredTwice m u reps k j h = true) : Triple t h := by
  induction j generalizing h with
  | zero => simp [coveredTwice] at hc
  | succ j ih =>
    simp only [coveredTwice, Bool.or_eq_true] at hc
    rcases hc with h' | h'
    · exact triple_of_cover hm ht hr h'
    · exact triple_scale hu hs (ih h')

end CyclicCube

end

section

/-!
Parallel row tests in the Lean kernel. A bit represents a minus sign.
The Hamming distance of two rows is computed by splitting the XOR into halves.
-/
namespace Packed
open CyclicCube

def weight : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | k+1, x => weight k (x % 2^(2^k)) + weight k (x >>> (2^k))

def bit (x i : ℕ) : ℕ := if x.testBit i then 1 else 0

theorem weight_eq (k x : ℕ) : weight k x = ∑ i ∈ Finset.range (2^k), bit x i := by
  induction k generalizing x with
  | zero =>
    rw [weight,pow_zero,Finset.sum_range_one,bit,Nat.testBit_zero]; simp only [decide_eq_true_eq]
    split <;> omega
  | succ k ih =>
    rw [weight, ih, ih, pow_succ, Nat.mul_two, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [bit,Nat.testBit_mod_two_pow,Finset.mem_range.mp hi]
    · simp [bit,Nat.testBit_shiftRight]

variable {n : ℕ} [NeZero n]

def row (x : ℕ) (u : Z n) := (x >>> (u.val*n)) % 2^n

def rotate (n k r : ℕ) := (r >>> k) ||| (r <<< (n-k))

def dist (x : ℕ) (u v k : Z n) : ℕ :=
  (row x u ^^^ rotate n k.val (row x v)) % 2^n

omit [NeZero n] in
theorem row_bit (x : ℕ) (u : Z n) (i : ℕ) :
    (row x u).testBit i = (decide (i<n) && x.testBit (u.val*n+i)) := by
  rw [row,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem rot_bit (x : ℕ) (u k v : Z n) :
    (rotate n k.val (row x u)).testBit v.val =
    x.testBit (u.val*n+(v+k).val) := by
  rw [rotate,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    row_bit,row_bit,ZMod.val_add]
  have hv := v.val_lt
  have hk := k.val_lt
  by_cases h : v.val + k.val < n
  · simp [Nat.mod_eq_of_lt h,show ¬ v.val ≥ n-k.val by omega,
      show k.val+v.val = v.val+k.val by omega,h]
  · have he : (v.val+k.val)%n = v.val-(n-k.val) := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    simp [show ¬ k.val+v.val<n by omega,show v.val ≥ n-k.val by omega,
      show v.val-(n-k.val)<n by omega,he]

theorem entry_dist (x : ℕ) (u w k v : Z n) :
    fromBits n x u v * fromBits n x w (v+k) =
      1 - 2*(bit (dist x u w k) v.val : ℤ) := by
  simp only [bit, dist, Nat.testBit_mod_two_pow, decide_eq_true v.val_lt, Bool.true_and,
    Nat.testBit_xor, row_bit, rot_bit, fromBits]
  cases x.testBit (u.val*n+v.val) <;> cases x.testBit (w.val*n+(v+k).val) <;> decide

theorem weight_dist (x : ℕ) (u w k : Z n) (d : ℕ) (hn : n ≤ 2^d) :
    (weight d (dist x u w k) : ℤ) = ∑ v : Z n, (bit (dist x u w k) v.val : ℤ) := by
  rw [weight_eq, ← Nat.add_sub_of_le hn, Finset.sum_range_add]
  have hz : (∑ i ∈ Finset.range (2^d - n), bit (dist x u w k) (n+i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [dist,bit,Nat.testBit_mod_two_pow]
  rw [hz,add_zero, Nat.cast_sum]
  let f (v : Z n) := (bit (dist x u w k) v.val : ℤ)
  have he : total f = ∑ i ∈ Finset.range n, (bit (dist x u w k) i : ℤ) := by
    have loop_eq (g : ℕ → ℤ) (m : ℕ) :
        loop g m = ∑ i ∈ Finset.range m, g i := by
      induction m with
      | zero => simp [loop]
      | succ m ih => rw [loop, ih, Finset.sum_range_succ]
    rw [total,loop_eq]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [f, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
  exact he.symm.trans (total_eq f)

def corr (d x : ℕ) (h k : Z n) : ℤ :=
  total fun u => (n : ℤ) - 2*(weight d (dist x u (u+h) k) : ℤ)

theorem corr_eq (d x : ℕ) (h k : Z n) (hn : n ≤ 2^d) :
    corr d x h k = count (fromBits n x) h k := by
  simp only [corr,count,total_eq,entry_dist,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum,weight_dist x _ _ _ d hn]

def Three (d x : ℕ) (h : Z n) : Prop :=
  corr d x h 0 = 1 ∧ corr d x 0 h = 1 ∧ corr d x h h = 1

instance (d x : ℕ) (h : Z n) : Decidable (Three d x h) := by unfold Three; infer_instance

theorem triple {d x : ℕ} {h : Z n} (hn : n ≤ 2^d) (ht : Three d x h) :
    Triple (fromBits n x) h := by
  simpa only [Three,Triple,corr_eq _ _ _ _ hn] using ht

end Packed

end

section

/-!
Project the bits of a row onto eight progressions. A reduction modulo 255
adds the digits of each progression exactly, since each has length 64.
-/
namespace Packed
open CyclicCube

def stripeMask : ℕ → ℕ
 | 0 => 0
 | k+1 => (stripeMask k <<< 8) ||| 1

theorem stripe_step (x k : ℕ) :
    x &&& stripeMask (k+1) = ((x >>> 8 &&& stripeMask k) <<< 8) + x%2 := by
  have ht : x &&& (stripeMask k <<< 8) = ((x >>> 8 &&& stripeMask k) <<< 8) := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
    by_cases h : i ≥ 8
    · simp [h,show 8+(i-8)=i by omega]
    · simp [h]
  rw [stripeMask, Nat.and_or_distrib_left, ht,Nat.and_one_is_mod,
    Nat.shiftLeft_add_eq_or_of_lt (by omega : x%2 < 2^8)]

def column (x k : ℕ) := (x &&& stripeMask k) % 255

theorem column_eq (x k : ℕ) (hk : k < 255) :
    column x k = ∑ i ∈ Finset.range k, bit x (8*i) := by
  induction k generalizing x with
  | zero => simp [column,stripeMask]
  | succ k ih =>
    have e : column x (k+1) = (column (x >>> 8) k + x%2) % 255 := by
      unfold column
      rw [stripe_step,Nat.shiftLeft_eq,Nat.add_mod, Nat.mul_mod]
      rw [show (2^8)%255=1 by decide,Nat.mul_one,Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : x%2 < 255)]
    rw [e,ih _ (by omega)]
    have b : ∑ i ∈ Finset.range k, bit (x >>> 8) (8*i) ≤ k := by
      refine le_trans (Finset.sum_le_sum (g:=fun _ => 1) (fun i _ => ?_)) (by simp)
      unfold bit; split <;> omega
    rw [Nat.mod_eq_of_lt (by omega),Finset.sum_range_succ']
    have h : x%2 = bit x (8*0) := by
      rw [mul_zero,bit,Nat.testBit_zero]
      simp only [decide_eq_true_eq]
      split <;> omega
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [bit,Nat.testBit_shiftRight,show 8+8*i=8*(i+1) by omega]

def pop (x : ℕ) := column x 64 + column (x >>> 1) 64 + column (x >>> 2) 64 +
  column (x >>> 3) 64 + column (x >>> 4) 64 + column (x >>> 5) 64 +
  column (x >>> 6) 64 + column (x >>> 7) 64

theorem flatten (x k : ℕ) :
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range 8, bit x (j+8*i) =
    ∑ v ∈ Finset.range (8*k), bit x v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ,Finset.sum_range_add]
    simp only [add_comm]

theorem pop_eq (x : ℕ) : pop x = weight 9 x := by
  rw [weight_eq, show 2^9 = (8:ℕ)*64 by decide, ← flatten, Finset.sum_comm]
  have h (j : ℕ) : (∑ i ∈ Finset.range 64, bit x (j+8*i)) = column (x >>> j) 64 := by
    rw [column_eq _ _ (by decide)]
    simp only [bit,Nat.testBit_shiftRight]
  simp only [h, show 8 = 0+1+1+1+1+1+1+1+1 by rfl,Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.shiftRight_zero,pop]

variable {n : ℕ} [NeZero n]

def fast (x : ℕ) (h k : Z n) : ℤ :=
  total fun u => (n : ℤ) - 2*(pop (dist x u (u+h) k) : ℤ)

def Check (x : ℕ) (h : Z n) : Prop :=
  fast x h 0 = 1 ∧ fast x 0 h = 1 ∧ fast x h h = 1

instance (x : ℕ) (h : Z n) : Decidable (Check x h) := by unfold Check; infer_instance

theorem checked {x : ℕ} {h : Z n} (hn : n ≤ 512) (ht : Check x h) :
    Triple (fromBits n x) h := by
  apply triple (d:=9) hn
  simpa only [Three, Check, fast, corr, pop_eq] using ht

end Packed

end

section

/-! ## Row sums from a binary encoding -/

namespace Packed
open CyclicCube

def walk (u v m n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (u.testBit k == v.testBit ((m*k)%n)) && walk u v m n k

theorem walk_eq (u v m n k : ℕ) (h : walk u v m n k = true) :
    ∀ i, i < k → u.testBit i = v.testBit ((m*i)%n) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [walk,Bool.and_eq_true,beq_iff_eq] at h
    intro i hi
    by_cases e : i = k
    · exact e.symm ▸ h.1
    · exact ih h.2 i (by omega)

variable {n : ℕ} [NeZero n]

theorem scale {x : ℕ} {m : Z n}
    (h : ∀ u : Z n, walk (row x u) (row x (m*u)) m.val n n = true) :
    ∀ u v, fromBits n x (m*u) (m*v) = fromBits n x u v := by
  intro u v
  have he := walk_eq _ _ _ _ _ (h u) v.val v.val_lt
  rw [← ZMod.val_mul,row_bit,row_bit] at he
  simp only [decide_eq_true v.val_lt,decide_eq_true (m*v).val_lt,Bool.true_and] at he
  simp only [fromBits,he]

theorem sum_row {x : ℕ} (u : Z n) (hn : n ≤ 512) (hz : row x (0:Z n) = 0) :
    total (fromBits n x u) = (n:ℤ) - 2*pop (row x u) := by
  have e : dist x u 0 0 = row x u := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < n
    · simp [dist,hz,rotate,Nat.testBit_mod_two_pow,hi]
    · simp [dist,row_bit,Nat.testBit_mod_two_pow,hi]
  rw [pop_eq, ← e, weight_dist _ _ _ _ _ hn, e,total_eq]
  have line (v : Z n) : fromBits n x u v = 1 - 2*(bit (row x u) v.val : ℤ) := by
    simp only [fromBits,bit,row_bit,decide_eq_true v.val_lt,Bool.true_and]
    split <;> simp
  simp only [line,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,
    nsmul_eq_mul,mul_one,← Finset.mul_sum]

end Packed

end
