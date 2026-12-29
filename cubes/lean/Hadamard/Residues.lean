module

public import Hadamard.MatrixOrders

@[expose] public section

/-!
# Choosing a matrix order in each residue class
-/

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
theorem test_read {A g u v cnt : ℕ} (ha : test A g u v cnt)
    (hg : 0<g) (r : ℕ) :
    ∃ d, u≤d ∧ d≤v ∧ d ≡ r [MOD g] ∧ A.testBit d := by
   let i := (r+(g-1)*u)%g
   have hi : i<g := Nat.mod_lt _ hg
   have hu : i+u ≡ r [MOD g] := by
     have hw : i ≡ r+(g-1)*u [MOD g] := Nat.mod_mod _ _
     exact (hw.add_right u).trans (by
       rw [show r+(g-1)*u+u=r+g*u by rw [add_assoc,←Nat.succ_mul, show (g-1).succ=g by omega]]
       exact Nat.modEq_of_dvd (by simp))
   unfold test at ha
   have hx := congrArg (fun x : ℕ => x.testBit i) ha
   simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,hi,decide_true,
      Bool.true_and] at hx
   obtain ⟨j,_,hj⟩ := member hx
   rw [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_iff] at hj
   refine ⟨_,by omega,by omega,?_,hj.2⟩
   rw [add_comm _ i,←add_assoc]
   exact Nat.ModEq.trans (by exact Nat.modEq_of_dvd (by simp)) hu

def top := pool &&& stripe 16 15

theorem top_ok : test top 729 3840 65536 90 := by
   unfold test
   decide +kernel

theorem choice_top (n : ℕ) :
   ∃ v, 240≤v ∧ v≤4096 ∧ 32*v ≡ n [MOD 729] ∧ Mat (16*v) := by
   obtain ⟨d,hlo,hhi,he,hd⟩ := test_read top_ok (by decide) (365*n)
   rw [top,Nat.testBit_and,Bool.and_eq_true] at hd
   obtain ⟨v,_,rfl⟩ := stripe_ok hd.2
   refine ⟨v,by omega,by omega,?_,read_matrix hd.1⟩
   rw [show 32*v=2*(16*v) by ring]
   apply (he.mul_left 2).trans
   rw [←mul_assoc]
   exact (show 2*365 ≡ 1 [MOD 729] by decide).mul_right n |>.trans (by rw [one_mul])

end
end Atlas.Bridge.Cover
