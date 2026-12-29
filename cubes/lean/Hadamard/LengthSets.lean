module

public import Hadamard.Yang
public import Hadamard.Frames

@[expose] public section

/-!
# Bit sets of attainable lengths
-/

section

/-! ## Unions and shifts of attainable lengths -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

/- A bit at index j asserts existence at j. Only the soundness of these
   finite sets is needed. No completeness of the catalogs is assumed. -/

def collect (g : ℕ → ℕ) : List ℕ → ℕ
 | [] => 0
 | x::xs => g x ||| collect g xs

theorem member {g : ℕ → ℕ} {L : List ℕ} (h : (collect g L).testBit n) :
    ∃ x ∈ L, (g x).testBit n := by
   induction L with
   | nil => simp [collect] at h
   | cons x L ih =>
     rw [collect,Nat.testBit_or,Bool.or_eq_true] at h
     rcases h with h|h
     · exact ⟨x,by simp,h⟩
     obtain ⟨y,hy,u⟩ := ih h
     exact ⟨y,List.mem_cons_of_mem _ hy,u⟩

def spread (L : List ℕ) (cap s A : ℕ) :=
   collect (fun x => if s*x ≤ cap then A <<< (s*x) else 0) L

theorem pick {L : List ℕ} {cap s A : ℕ} (h : (spread L cap s A).testBit n) :
    ∃ x ∈ L, ∃ y, A.testBit y ∧ n=s*x+y := by
   obtain ⟨x,hx,he⟩ := member h
   by_cases hu : s*x ≤ cap
   · rw [ite_eq_left hu, Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff] at he
     exact ⟨x,hx,n-s*x,he.2,by omega⟩
   simp [hu] at he

def pairList (L : List ℕ) := ∀ i ∈ L, HasPair i

theorem null_pair : HasPair 0 := by
   exact ⟨fun _ => 1,fun _ => 1,fun _ => Or.inl rfl,fun _ => Or.inl rfl,by simp [moment]⟩

def seeds := [1,10,26,100,260]

theorem seeds_pair : pairList seeds := by
   intro i h
   simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at h
   have h₁ := FourSpace.ten
   have h₂ := FourSpace.twentysix
   rcases h with rfl|rfl|rfl|rfl|rfl
   · exact FourSpace.one
   · exact h₁
   · exact h₂
   · exact multiply h₁ h₁
   exact multiply h₁ h₂

def catalog (t : ℕ) (extra : List ℕ := seeds) :=
   0::(List.range t).flatMap (fun j => extra.map (fun v => 2^j*v))

theorem catalog_pair {L : List ℕ} (h : pairList L) (t : ℕ) : pairList (catalog t L) := by
   intro i hi
   simp only [catalog,List.mem_cons,List.mem_flatMap,List.mem_map] at hi
   rcases hi with rfl|⟨j,_,v,hv,rfl⟩
   · exact null_pair
   exact (h v hv).times _

def four (L : List ℕ) (cap s A : ℕ) :=
   collect (fun a =>
     let k := s*(2*a+1)
     spread L cap k (spread L cap k A)) L

theorem four_ok {L : List ℕ} {cap s A : ℕ} (g : pairList L)
    (h : (four L cap s A).testBit n) :
    ∃ x y, Perfect x 4 ∧ A.testBit y ∧ n=s*x+y := by
   obtain ⟨a,ha,he⟩ := member h
   obtain ⟨b,hb,i,hi,hu⟩ := pick he
   obtain ⟨c,hc,j,hj,hv⟩ := pick hi
   exact ⟨_,j,General.yang (g a ha) (g b hb) (g c hc),hj,by rw [hu,hv];ring⟩

def supports (s A k : ℕ) := ∀ n : ℕ, A.testBit n → ∃ x, n=s*x ∧ Perfect x k

theorem supports.add4 {L : List ℕ} {cap s A : ℕ} (g : pairList L)
    (t : supports s A k) : supports s (four L cap s A) (4+k) := by
   intro i h
   obtain ⟨x,y,hx,hy,rfl⟩ := four_ok g h
   obtain ⟨z,rfl,hz⟩ := t y hy
   exact ⟨_,(mul_add _ _ _).symm,hx.join hz⟩

theorem supports.all {A : ℕ} (g : supports 1 A k) (h : A % (2^m) = 2^m-1)
   (hn : n<m) : Perfect n k := by
   have hh := congrArg (fun x : ℕ => x.testBit n) h
   simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,hn,decide_true,
      Bool.true_and] at hh
   obtain ⟨i,rfl,he⟩ := g _ hh
   rwa [one_mul]

theorem nil_support (s : ℕ) : supports s 1 0 := by
   intro i h
   have hu : i=0 := by
     rw [show (1:ℕ)=2^1-1 from rfl,Nat.testBit_two_pow_sub_one,decide_eq_true_iff] at h
     omega
   exact ⟨0,by omega,Perfect.empty⟩

theorem dot_support : supports 1 3 1 := by
   intro i h
   have hu : i<2 := by
     rw [show (3:ℕ)=2^2-1 from rfl,Nat.testBit_two_pow_sub_one,decide_eq_true_iff] at h
     exact h
   exact ⟨i,by omega,Perfect.bound (k:=0) hu⟩

end
end Atlas.Bridge.Yang

end

section

/-! ## A list of Golay lengths and a bit set of matrix orders -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

theorem pair_short {x : ℕ} (h : HasPair x) : Perfect x 2 := by
   obtain ⟨U,V,g⟩ := h
   let f : Bool ↪ Fin 2 := (Fintype.equivOfCardEq (by simp : Fintype.card Bool=Fintype.card (Fin 2))).toEmbedding
   let W := fun i => (code false (seq U V i) ⟨g.left i,g.right i⟩).map
      (fun z => f z.2)
   refine ⟨W, fun u => ?_⟩
   have hh (i j) : 2*dot (W i) (W j) = U i*U j + V i*V j := by
      have hh := code_dot false false (seq U V i) (seq U V j)
         ⟨g.left i,g.right i⟩ ⟨g.left j,g.right j⟩
      simpa only [W,dot,code,Atom.map,Prod.mk.injEq,eq_self_iff_true,true_and,
        f.injective.eq_iff,inner,seq,↓reduceIte] using hh
   apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
   simp only [mul_sum,←mul_assoc,hh,add_mul,sum_add_distrib]
   exact g.test _

def BitsMat (w A : ℕ) := ∀ n : ℕ, A.testBit n → Mat (w*n)

theorem BitsMat.merge {w A B : ℕ} (ha : BitsMat w A) (hb : BitsMat w B) :
    BitsMat w (A ||| B) := by
   intro n hn
   rw [Nat.testBit_or,Bool.or_eq_true] at hn
   exact hn.elim (ha n) (hb n)

end
end Atlas.Bridge.Yang

end

section

/-! ## Nine directions below 500,000 -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

set_option maxRecDepth 24000
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
def halfMillion := four (catalog 14) 10400 1 (four (catalog 19) 500000 1 3)

set_option maxHeartbeats 8000000 in
theorem half_full :
    halfMillion % 2^500000 = 2^500000-1 := by decide +kernel

theorem words500 (hn : n<500000) : Perfect n 9 :=
   supports.all (supports.add4 (catalog_pair seeds_pair 14)
     (supports.add4 (catalog_pair seeds_pair 19) dot_support)) half_full hn

end
end Atlas.Bridge.Yang

end

section

/-! ## Testing coverage of an interval -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

def stripe (s : ℕ) : ℕ → ℕ
 | 0 => 1
 | t+1 =>
   let A := stripe s t
   A ||| (A <<< (s*2^t))

theorem stripe_ok {s : ℕ} (h : (stripe s t).testBit n) : ∃ i<2^t, n=s*i := by
   induction t generalizing n with
   | zero =>
     rw [stripe,show (1:ℕ)=2^1-1 from rfl,Nat.testBit_two_pow_sub_one,decide_eq_true_iff] at h
     exact ⟨0,by decide,by omega⟩
   | succ t ih =>
     rw [stripe,Nat.testBit_or,Bool.or_eq_true] at h
     rw [pow_succ]
     rcases h with h|h
     · obtain ⟨i,hi,he⟩ := ih h
       exact ⟨i,by omega,he⟩
     rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff] at h
     obtain ⟨i,hi,he⟩ := ih h.2
     exact ⟨2^t+i,by omega,by rw [mul_add];omega⟩

def test (A g u v cnt : ℕ) :=
   let K := A % 2^(v+1)
   let M := collect (fun j => K >>> (u+g*j)) (List.range cnt)
   M % 2^g = 2^g-1

end
end Atlas.Bridge.Yang

end

section

/-! ## Eight directions below 15,000 -/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open FourSpace (Word Pair HasPair moment)
variable {a b c l : ℕ}

set_option maxRecDepth 24000
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000

def eightMask := four (catalog 14) 15000 1 (four (catalog 14) 15000 1 1)

set_option maxHeartbeats 8000000 in
theorem eight_full : eightMask % 2^15000 = 2^15000-1 := by decide +kernel

theorem words15000 (hn : n<15000) : Perfect n 8 :=
   supports.all (supports.add4 (catalog_pair seeds_pair 14)
     (supports.add4 (catalog_pair seeds_pair 14) (nil_support 1))) eight_full hn

end
end Atlas.Bridge.Yang

end

section

/-! ## Extending the word length by a factor of four -/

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

/- If w ≥ 16, an available binary Golay length in [3w/4,w] leaves
   a remainder at most w/4. The three lengths on the dyadic interval
   starting at 16s are 16s, 20s, 26s. -/
theorem take_pair (h : 16≤n) : ∃ t, t≤n ∧ 3*n≤4*t ∧ Perfect t 2 := by
   let j := Nat.log 2 n
   have hj : 4≤j := Nat.le_log_of_pow_le (by decide) h
   let k := j-4
   have he : j=k+4 := by omega
   have hn : 2^j≤n := Nat.pow_log_le_self _ (by omega)
   have hn' : n<2^(j+1) := Nat.lt_pow_succ_log_self (by decide) n
   rw [he,pow_add] at hn
   rw [he,show k+4+1=k+5 by omega,pow_add] at hn'
   by_cases e : 2^k*26≤n
   · exact ⟨_,e,by omega,pair_short (FourSpace.twentysix.times k)⟩
   by_cases f : 2^k*20≤n
   · refine ⟨_,f,by omega,?_⟩
     have u := pair_short (FourSpace.ten.times (k+1))
     rwa [pow_succ,mul_assoc] at u
   exact ⟨_,hn,by omega,by simpa only [he,pow_add,mul_one] using pair_short (FourSpace.one.times j)⟩

theorem grow_word (k : ℕ) (h : n<2^(18+2*k)) : Perfect n (9+2*k) := by
   induction k generalizing n with
   | zero => exact words500 (by omega)
   | succ k ih =>
     rw [show 18+2*(k+1)=18+2*k+2 by omega,pow_add] at h
     by_cases hn : 16≤n
     · obtain ⟨t,he,hg,hw⟩ := take_pair hn
       have u := hw.join (ih (n:=n-t) (by omega))
       rwa [Nat.add_sub_of_le he,show 2+(9+2*k)=9+2*(k+1) by omega] at u
     exact (words500 (n:=n) (by omega)).more (by omega)

theorem word (h : Odd k) (hk : 9≤k) (hu : n<2^(k+9)) : Perfect n k := by
   rw [Nat.odd_iff] at h
   rw [show k+9=18+2*((k-9)/2) by omega] at hu
   exact (grow_word _ hu).more (by omega)

end
end Atlas.Bridge.Cover

end
