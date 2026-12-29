module

public import Hadamard.Circulants
public import Hadamard.BaseSequences
public import Hadamard.LengthSets

@[expose] public section

/-!
# Sieve and finite set of ordinary Hadamard orders
-/

section

/-! ## A prime sieve by bit operations -/

namespace Atlas.Bridge.Cover
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (HasCube)
open Yang
set_option maxRecDepth 24000
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 8000000

theorem gather {g : ℕ → ℕ} {L : List ℕ} (ht : t∈L) (h : (g t).testBit n) :
    (collect g L).testBit n := by
   induction L with
   | nil => simp at ht
   | cons x L ih =>
     rw [collect,Nat.testBit_or,Bool.or_eq_true]
     rcases List.mem_cons.mp ht with rfl|e
     · exact Or.inl h
     exact Or.inr (ih e)

theorem multiple {s i : ℕ} (hi : i<2^t) : (stripe s t).testBit (s*i) := by
   induction t generalizing i with
   | zero =>
     rw [stripe,show (1:ℕ)=2^1-1 from rfl,Nat.testBit_two_pow_sub_one,decide_eq_true_iff]
     rw [show i=0 by omega,mul_zero]
     decide
   | succ t ih =>
     rw [pow_succ] at hi
     rw [stripe,Nat.testBit_or,Bool.or_eq_true]
     by_cases h : i<2^t
     · exact Or.inl (ih h)
     right
     rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff,←Nat.mul_sub]
     exact ⟨Nat.mul_le_mul_left _ (by omega),ih (by omega)⟩

def factors (r d : ℕ) :=
   stripe (r*d) ((262144/(r*d)).log2+1) <<< (r*d*2)
def composite (r : ℕ) := collect (fun i => factors r (i+2)) (List.range 512)

theorem sieve (hr : 0<r) (hn : 2≤n) (hb : r*n≤262144)
   (h : (composite r).testBit (r*n)=false) : n.Prime := by
   by_contra v
   have hle : n≤262144 := le_trans (Nat.le_mul_of_pos_left n hr) hb
   have hm := Nat.minFac_sq_le_self (n:=n) (by omega) v
   let d := n.minFac
   have hd : 2≤d := (Nat.minFac_prime (by omega)).two_le
   have hd' : d<514 := by
     change d^2≤n at hm
     by_contra! hgt
     have := Nat.pow_le_pow_left hgt 2
     omega
   have he : d≤n/d := Nat.minFac_le_div (by omega) v
   have hx : r*d*(n/d)=r*n := by rw [mul_assoc,Nat.mul_div_cancel' (Nat.minFac_dvd n)]
   have hh : r*n=r*d*2+r*d*(n/d-2) := by
     rw [←mul_add,show 2+(n/d-2)=n/d by omega,hx]
   have hw : (composite r).testBit (r*n) := by
     apply gather (t:=d-2) (List.mem_range.mpr (by omega))
     rw [show d-2+2=d by omega,factors,Nat.testBit_shiftLeft,Bool.and_eq_true,
       decide_eq_true_iff,show r*n-r*d*2=r*d*(n/d-2) by omega]
     have hle : n/d≤262144/(r*d) := by
       rw [Nat.le_div_iff_mul_le (by positivity),mul_comm,hx]
       exact hb
     exact ⟨by omega,multiple (lt_of_le_of_lt (by omega : n/d-2≤262144/(r*d)) Nat.lt_log2_self)⟩
   simp [h] at hw

def possible (r : ℕ) := ((2^200001-1) ^^^ (composite r <<< r)) % 2^200001

theorem candidate (hr : 0<r) (hn : 2≤n) (h : (possible r).testBit (r*(n+1))) :
    n.Prime := by
   rw [possible,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_iff,
     Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft] at h
   have hx := h.1
   rw [Nat.mul_succ] at hx h
   apply sieve hr hn (by omega)
   simpa [hx,show r≤r*n+r by omega] using h.2

end
end Atlas.Bridge.Cover

end

section

/-! ## Paley orders and their doublings -/

namespace Atlas.Bridge.Cover
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (HasCube)
open Yang
set_option maxRecDepth 24000
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 8000000

def single := possible 1 &&& (stripe 4 16 <<< 4)
def layers (k : ℕ) :=
   let r := 2^k*2
   possible r &&& (stripe (r*2) (16-k) <<< (r*4))

theorem single_mat : BitsMat 1 single := by
   intro i hi
   rw [single,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,
     Bool.and_eq_true,decide_eq_true_iff] at hi
   obtain ⟨j,_,hj⟩ := stripe_ok hi.2.2
   obtain ⟨h,_,_⟩ := hi
   have e : i=1*(4*j+3+1) := by omega
   rw [e] at h
   rw [one_mul,e,one_mul]
   exact Mat.field (candidate (by decide) (by omega) h) (by omega)

theorem layers_mat (k : ℕ) : BitsMat 1 (layers k) := by
   intro i hi
   let r := 2^k*2
   change (possible r &&& (stripe (r*2) (16-k) <<< (r*4))).testBit i at hi
   rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,
     Bool.and_eq_true,decide_eq_true_iff] at hi
   obtain ⟨j,_,hj⟩ := stripe_ok hi.2.2
   have e : i=r*(2*j+3+1) := by
     rw [show r*(2*j+3+1)=r*2*j+r*4 by ring];omega
   have hp := candidate (n:=2*j+3) (r:=r) (by unfold r;positivity) (by omega) (by rw [←e];exact hi.1)
   have hm : Mat (2*(2*j+3+1)) := by
     by_cases h : (2*j+3)%4=1
     · exact Mat.twice hp h
     exact Mat.pair.mul (Mat.field hp (by omega))
   rw [one_mul,e,show r=2^k*2 from rfl,mul_assoc]
   exact (Mat.pair.pow k).mul hm

def paley := single ||| layers 0 ||| layers 1 ||| layers 2 ||| layers 3

theorem paley_ok : BitsMat 1 paley :=
   (((single_mat.merge (layers_mat 0)).merge (layers_mat 1)).merge
      (layers_mat 2)).merge (layers_mat 3)

end
end Atlas.Bridge.Cover

end

section

/-! ## Four-letter words and their Goethals–Seidel matrices -/

namespace Atlas.Bridge.Cover
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (HasCube)
open Yang
set_option maxRecDepth 24000
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 8000000

def outer := 3::5::catalog 16

theorem outer_ok (a : ℕ) (h : a ∈ outer) : HasNormal a := by
   simp only [outer,List.mem_cons] at h
   rcases h with rfl|rfl|ha
   · exact normal3
   · exact normal5
   exact normal_pair (catalog_pair seeds_pair 16 _ ha)

def liftSet (s : ℕ) :=
   collect (fun a =>
     let j := s*(2*a+1)
     if j≤200000 then Yang.spread (indices) 200000 (j*2) (2^j) else 0) outer

theorem lift_ok (s : ℕ) : supports s (liftSet s) 4 := by
   intro i h
   obtain ⟨a,ha,hh⟩ := member h
   let j := s*(2*a+1)
   change (if j≤200000 then Yang.spread (indices) 200000 (j*2) (2^j) else 0).testBit i = true at hh
   by_cases e : j≤200000
   · rw [ite_eq_left e] at hh
     obtain ⟨b,hb,y,hy,hi⟩ := pick hh
     rw [Nat.testBit_two_pow,decide_eq_true_iff] at hy
     rw [←hy] at hi
     refine ⟨_,?_,General.product (outer_ok _ ha) (bases hb)⟩
     rw [hi];unfold j;ring
   simp [e] at hh

def queue := Yang.four (catalog 16) 200000 4 1 ||| liftSet 4

theorem queue_ok : supports 4 queue 4 := by
   intro i hi
   rw [queue,Nat.testBit_or,Bool.or_eq_true] at hi
   rcases hi with h|h
   · exact supports.add4 (cap:=200000) (catalog_pair seeds_pair 16) (nil_support 4) i h
   exact lift_ok 4 i h

theorem material {A : ℕ} (h : supports (4*2^k) A 4) : BitsMat 1 (A >>> 1 <<< 1) := by
   intro i hi
   rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff,
       Nat.testBit_shiftRight,show 1+(i-1)=i by omega] at hi
   obtain ⟨x,hx,hg⟩ := h _ hi.2
   have hn : 0<x := Nat.pos_of_mul_pos_left (show 0<4*2^k*x by omega)
   rw [one_mul,hx,mul_right_comm]
   exact (Mat.word hg hn).mul (Mat.pair.pow k)

def fromSeq := (queue >>> 1 <<< 1) |||
   (liftSet 8 >>> 1 <<< 1) ||| (liftSet 16 >>> 1 <<< 1) ||| (liftSet 32 >>> 1 <<< 1)

theorem fromSeq_ok : BitsMat 1 fromSeq := by
   unfold fromSeq
   repeat' first | apply BitsMat.merge
   · exact material (k:=0) queue_ok
   · exact material (k:=1) (lift_ok 8)
   · exact material (k:=2) (lift_ok 16)
   · exact material (k:=3) (lift_ok 32)

end
end Atlas.Bridge.Cover

end

section

/-! ## A single set of matrix orders -/

namespace Atlas.Bridge.Cover
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (HasCube)
open Yang
set_option maxRecDepth 24000
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 8000000

def pool := paley ||| fromSeq

theorem pool_ok : BitsMat 1 pool := paley_ok.merge fromSeq_ok

theorem read_matrix (h : pool.testBit n) : Mat n := by
   simpa only [one_mul] using pool_ok _ h

end
end Atlas.Bridge.Cover

end
