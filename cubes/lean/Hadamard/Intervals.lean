module

public import Hadamard.Quaternions
public import Hadamard.Residues
public import Hadamard.Clifford

@[expose] public section

/-!
# Covering the infinite range by scaled intervals
-/

section

/-! ## Choosing the scale and the residue -/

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

/- A finite supply of ordinary matrices, one per residue. -/
variable {g l b c lo hi : ℕ}

def Grid (g l lo hi : ℕ) := ∀ n : ℕ, ∃ d : ℕ,
   lo≤d ∧ d≤hi ∧ l∣d ∧ d ≡ n [MOD g] ∧ Mat d

theorem progression (hg : Odd g) (p n z : ℕ) :
    ∃ a : ℕ, a<g ∧ z+2^p*a ≡ n [MOD g] := by
   let : NeZero g := ⟨hg.pos.ne'⟩
   have hc : (2^p).Coprime g := (Nat.coprime_two_left.mpr hg).pow_left _
   let x := (((2^p:ℕ):ZMod g)⁻¹)*((n:ZMod g)-z)
   refine ⟨x.val,x.val_lt,?_⟩
   rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
   unfold x
   rw [←mul_assoc,ZMod.coe_mul_inv_eq_one _ hc,one_mul,add_sub_cancel]

theorem Grid.scale (H : Grid g l lo hi) (hg : Odd g)
    (hl : 0<lo) (hh : 0<hi) (hc : 0<c)
    (ht : 8*(c*hi)≤3*lo^2) (hn : c*hi≤n) :
    ∃ t, l∣t ∧ 0<t ∧ 2*t ≡ n [MOD g] ∧ c*t ≤ n ∧ 4*n ≤ 3*t^2 ∧ Mat t := by
   let s := c*hi
   have hs : 0<s := by unfold s;positivity
   let p := Nat.log 2 (n/s)
   have hp : 2^p≤n/s := Nat.pow_log_le_self _ (by
     have : 1≤n/s := by rwa [Nat.le_div_iff_mul_le hs,one_mul]
     omega)
   have hlw := (Nat.le_div_iff_mul_le hs).mp hp
   have hhi : n<2^(p+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_pow_succ_log_self (by decide) _)
   obtain ⟨r,_,he⟩ := progression hg (p+1) n 0
   rw [zero_add,pow_succ'] at he
   obtain ⟨d,h₁,h₂,h₃,h₄,h₅⟩ := H r
   have hd : 0<d := by omega
   refine ⟨2^p*d,dvd_mul_of_dvd_right h₃ _,by positivity,?_,?_,?_,(Mat.pair.pow p).mul h₅⟩
   · rw [←mul_assoc]
     exact (h₄.mul_left _).trans he
   · rw [mul_left_comm]
     exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂)).trans hlw
   calc 4*n ≤ 4*(2^(p+1)*s) := Nat.mul_le_mul_left _ hhi.le
        _ = 2^p*(8*(c*hi)) := by unfold s;ring
        _ ≤ 2^p*(3*lo^2) := Nat.mul_le_mul_left _ ht
        _ ≤ 2^p*(3*d^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
        _ ≤ 2^p*(2^p*(3*d^2)) := Nat.le_mul_of_pos_left _ (by positivity)
        _ = 3*(2^p*d)^2 := by ring

end
end Atlas.Bridge.Cover

end

section

/-! ## Using the chosen parameters in the additive construction -/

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

variable {g l b c lo hi : ℕ}

theorem join {u v s : ℕ} (hm : Rich m) (hm0 : 0 < m)
    (hu : 0 < u) (hv : v ≤ u) (ha : m ≤ l) (hb : l ≤ 3*m)
    (ht : l*v=4*s) (hs : 0<s) (hc : 3*m^2*u ≤ (2*s)^2)
    (hL : Mat l) (hT : Mat (4*s)) (hU : Perfect u m)
    (hW : Perfect (u*(3*m)) (3*m)) :
    HasCube (2 * ((3*m)^2 * u + 8*s)) := by
   obtain ⟨X,hx,fx,rfl,hd,A,h⟩ := hm
   obtain ⟨K,fk,rfl,N,hN⟩ := hL
   let : Nonempty X := Fintype.card_pos_iff.mp hm0
   let : NeZero u := ⟨hu.ne'⟩
   let : NeZero s := ⟨hs.ne'⟩
   obtain ⟨L⟩ := make_key (D:=Fin (Fintype.card X)) (X:=X) hN
       (by simp) (by rwa [Fintype.card_fin]) hb
   obtain ⟨W,hw⟩ := arm_letters hU hv
   exact Quat.realize h hd L ht hc hT hw hW

theorem size_data (hg : 0<g) (hb : g≤l*b) (ht : l∣t) (hp : 0<t)
     (he : 2*t ≡ n [MOD g]) (hn : (2+b)*t ≤ n) :
     ∃ u v, n=g*u+2*t ∧ 0<u ∧ v≤u ∧ l*v=t := by
   rw [add_mul] at hn
   obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : 2*t≤n)).mp he
   obtain ⟨v,hv⟩ := ht
   have h : v≤u := by
     apply Nat.le_of_mul_le_mul_left _ hg
     calc g*v ≤ (l*b)*v := Nat.mul_le_mul_right _ hb
          _ = b*t := by rw [mul_comm l,mul_assoc,←hv]
          _ ≤ g*u := by omega
   have : 0<v := Nat.pos_of_mul_pos_left (show 0<l*v by omega)
   exact ⟨u,v,by omega,by omega,h,hv.symm⟩

theorem Grid.apply (H : Grid ((3*m)^2) l lo hi) (hm : Rich m) (ho : Odd m)
    (ha : m ≤ l) (hb : l ≤ 3*m) (hd : 4∣l) (hL : Mat l)
    (hc : (3*m)^2≤l*b) (hl : 0<lo) (hh : 0<hi)
    (ht : 8*((2+b)*hi)≤3*lo^2) (hn : (2+b)*hi≤n)
    (hU : ∀ u, (3*m)^2 * u ≤ n → Perfect u m)
    (hW : ∀ w, (3*m) * w ≤ n → Perfect w (3*m)) : HasCube (2*n) := by
   have hg : Odd ((3*m)^2) := ((by decide : Odd 3).mul ho).pow
   obtain ⟨t,hl',hp,he,hs,hq,hT⟩ := H.scale hg hl hh (by omega) ht hn
   obtain ⟨u,v,h,hu,hv,ht'⟩ := size_data hg.pos hc hl' hp he hs
   have hi : (3*m)^2*u≤n := by omega
   have hw : 3*m*(u*(3*m))≤n := by rw [show 3*m*(u*(3*m))=(3*m)^2*u by ring];exact hi
   obtain ⟨s,rfl⟩ := hd.trans hl'
   rw [show n=(3*m)^2*u+8*s by omega]
   refine join hm ho.pos hu hv ha hb ht' (by omega) ?_ hL hT (hU _ hi) (hW _ hw)
   rw [show (3*m)^2*u=3*(3*m^2*u) by ring] at hi
   rw [show (4*s)^2=4*(2*s)^2 by ring] at hq
   omega

end
end Atlas.Bridge.Cover

end

section

/-! ## The family of unbounded intervals -/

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

/- A uniformly spaced family of supply intervals. For j ≥ 0 take
   m = 3^(j+3), g = (3m)^2 and e = 4j+10. -/
variable {j g l : ℕ}

theorem power_bound (j : ℕ) : 3^(j+3) ≤ 2^(2*j+6) := by
   rw [show 2*j+6=2*(j+3) by omega,pow_mul]
   exact Nat.pow_le_pow_left (by decide) _

theorem growth (j : ℕ) : 10*j+27 ≤ 3^(j+3) := by
   induction j with
   | zero => decide
   | succ j ih =>
     rw [show j+1+3=j+3+1 by omega,pow_succ]
     omega

theorem supply (hg : Odd g) (ht : g ≤ (3*3^(j+3))^2) (hl : l ∣ 2^(4*j+10)) :
    Grid g l (2*(g*2^(4*j+10))) (4*(g*2^(4*j+10))) := by
   intro i
   let e := 4*j+10
   have gp := hg.pos
   obtain ⟨b,hb,he⟩ := progression hg (e+1) i (2^e*(2*g+1))
   let a := g+b
   have hs : a<2*g := by omega
   have hu : a<2^(4*j+9+9) := by
     have hx := Nat.pow_le_pow_left (power_bound j) 2
     rw [show (3*3^(j+3))^2=9*(3^(j+3))^2 by ring] at ht
     rw [show 4*j+9+9=(2*j+6)*2+6 by omega,pow_add,pow_mul]
     omega
   have hw := word (k:=4*j+9) (by rw [Nat.odd_iff];omega) (by omega) hu
   refine ⟨2^e*(2*a+1),?_,?_,dvd_mul_of_dvd_left hl _,?_,Mat.inflate hw⟩
   · rw [show 2*(g*2^(4*j+10))=2^e*(2*g) by unfold e;ring]
     exact Nat.mul_le_mul_left _ (by omega)
   · rw [show 4*(g*2^(4*j+10))=2^e*(4*g) by unfold e;ring]
     exact Nat.mul_le_mul_left _ (by omega)
   rwa [show 2^e*(2*a+1)=2^e*(2*g+1)+2^(e+1)*b by unfold a;ring]

theorem low (j : ℕ) :
    (2+9*3^(j+3))*(4*((3*3^(j+3))^2*2^(4*j+10))) ≤ 2^(10*j+37) := by
   let m := 3^(j+3)
   have hp : 0<m := by unfold m;positivity
   change (2+9*m)*(4*((3*m)^2*2^(4*j+10))) ≤ _
   calc _ ≤ (11*m)*(4*((3*m)^2*2^(4*j+10))) :=
               Nat.mul_le_mul_right _ (by omega)
        _ = 396*m^3*2^(4*j+10) := by ring
        _ ≤ 2^9*(2^(2*j+6))^3*2^(4*j+10) :=
               Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (power_bound j) _))
        _ = 2^(10*j+37) := by rw [←pow_mul,←pow_add,←pow_add];congr 1;omega

theorem enough (hm : 0<m) (he : 10≤k) :
   8*((2+9*m)*(4*((3*m)^2*2^k))) ≤ 3*(2*((3*m)^2*2^k))^2 := by
   let B := (3*m)^2*2^k
   have hB : m*2^10≤B := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right (by decide) he)
   calc 8*((2+9*m)*(4*B)) = (8*(2+9*m))*(4*B) := by ring
        _ ≤ (3*B)*(4*B) := Nat.mul_le_mul_right _ (by omega)
        _ = 3*(2*B)^2 := by ring

end
end Atlas.Bridge.Cover

end

section

/-! ## Two fixed grids -/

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

theorem grid9 : Grid 729 16 3840 65536 := by
   intro i
   obtain ⟨d,hlo,hhi,he,hd⟩ := test_read top_ok (by decide) i
   rw [top,Nat.testBit_and,Bool.and_eq_true] at hd
   obtain ⟨v,_,rfl⟩ := stripe_ok hd.2
   exact ⟨_,hlo,hhi,dvd_mul_right _ _,he,read_matrix hd.1⟩

theorem grid27 : Grid 6561 64 32000 3392000 := by
   have hm {t : ℕ} (ht : 0<t) (he : t≤6623) : Mat (512*t) := by
     induction t using Nat.strong_induction_on with
     | ind t ih =>
       rcases Nat.even_or_odd t with ⟨a,rfl⟩|⟨a,rfl⟩
       · have hx := (ih a (by omega) (by omega) (by omega)).mul Mat.pair
         rwa [show 512*a*2=512*(a+a) by ring] at hx
       exact Mat.raise (words15000 (n:=a) (by omega)) (m:=9) (by decide)
   intro i
   obtain ⟨a,ha,he⟩ := progression (g:=6561) (by decide) 9 i (512*63)
   rw [show 512*63+2^9*a=512*(63+a) by ring] at he
   exact ⟨_,by omega,by omega,dvd_mul_of_dvd_left (by decide) _,he,hm (by omega) (by omega)⟩

theorem mid27 (hn : 356160000≤n) (hn' : n<2^37) : HasCube (2*n) := by
   refine Grid.apply (m:=27) (b:=103) grid27 (three_rich.succ_pow 2) (by decide)
     (by decide) (by decide) (by decide) (Mat.pair.pow 6)
     (by decide) (by decide) (by decide) (by decide) hn ?_ ?_
   · intro u h; exact word (by decide) (by decide) (by omega)
   intro w h; exact word (by decide) (by decide) (by omega)

theorem mid9 (hn : 3145728≤n) (hn' : n<356160000) : HasCube (2*n) := by
   refine Grid.apply (m:=9) (b:=46) grid9 (three_rich.succ_pow 1) (by decide)
     (by decide) (by decide) (by decide) (Mat.pair.pow 4)
     (by decide) (by decide) (by decide) (by decide) hn ?_ ?_
   · intro u h; exact words500 (by omega)
   intro w h; exact word (by decide) (by decide) (by omega)

end
end Atlas.Bridge.Cover

end

section

/-! ## Every half-order from one million onward -/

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

theorem span {j : ℕ} (hn : 2^(10*j+37)≤n) (hu : n < 2^(10*j+47)) : HasCube (2*n) := by
   let m := 3^(j+3)
   have hm : 10*j+27≤m := growth j
   have hm' : 0<m := by omega
   have ho : Odd m := (by decide : Odd 3).pow
   have hg : Odd ((3*m)^2) := ((by decide : Odd 3).mul ho).pow
   have hr : Rich m := three_rich.succ_pow (j+2)
   let a := Nat.log 2 m
   have hma : m < 2^(a+1) := Nat.lt_pow_succ_log_self (by decide) m
   have ham : 2^a ≤ m := Nat.pow_log_le_self _ hm'.ne'
   have hh : a≤2*j+6 :=
      (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (ham.trans (power_bound j))
   have ha : 1≤a := Nat.le_log_of_pow_le (by decide) (by omega)
   have hd : 4∣2^(a+1) := pow_dvd_pow 2 (show 2≤a+1 by omega)
   have he : 2^(a+1)≤3*m := by rw [pow_succ];omega
   have hv := supply (j:=j) hg le_rfl (l:=2^(a+1)) (pow_dvd_pow _ (by omega))
   refine hv.apply (b:=9*m) hr ho hma.le he hd (Mat.pair.pow _) ?_
     (by positivity) (by positivity) (enough hm' (by omega)) ((low j).trans hn) ?_ ?_
   · rw [show (3*m)^2=m*(9*m) by ring]
     exact Nat.mul_le_mul_right _ hma.le
   · intro u hs
     have hg' : 2^11≤(3*m)^2 := by nlinarith
     apply word ho (by omega)
     apply Nat.lt_of_mul_lt_mul_left (a:=2^11)
     calc 2^11*u ≤ (3*m)^2*u := Nat.mul_le_mul_right _ hg'
          _ ≤ n := hs
          _ < 2^(10*j+47) := hu
          _ ≤ 2^11*2^(m+9) := by
            rw [←pow_add]
            exact Nat.pow_le_pow_right (by decide) (by omega)
   intro w h
   apply word ((by decide : Odd 3).mul ho) (by omega)
   have hw := (Nat.le_mul_of_pos_left w (show 0<3*m by omega)).trans h
   exact (hw.trans_lt hu).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem above (hn : 2^37≤n) : HasCube (2*n) := by
   let t := Nat.log 2 n
   have ht : 37≤t := Nat.le_log_of_pow_le (by decide) hn
   have hl : 2^t≤n := Nat.pow_log_le_self _ (by omega)
   have hh : n<2^(t+1) := Nat.lt_pow_succ_log_self (by decide) _
   refine span (j:=(t-37)/10) ?_ ?_
   · exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hl
   exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem large (hn : 1000000≤n) : HasCube (2*n) := by
   by_cases h : 2^37≤n
   · exact above h
   by_cases e : 356160000≤n
   · exact mid27 e (by omega)
   by_cases l : 3145728≤n
   · exact mid9 l (by omega)
   obtain ⟨v,hv,hv',he,hm⟩ := choice_top n
   obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : 32*v≤n)).mp he
   have h₁ : 0<u := by omega
   have h₂ : u<15000 := by omega
   have h₃ : v≤4*u := by omega
   have h₄ : 243*u≤(8*v)^2 :=
      le_trans (by omega : 243*u≤(8*240)^2) (Nat.pow_le_pow_left (by omega) _)
   rw [show n=729*u+32*v by omega]
   exact Quat.medium h₁ h₂ (by omega) h₃ h₄ hm

end
end Atlas.Bridge.Cover

end
