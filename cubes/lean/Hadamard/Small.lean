module

public import Hadamard.Quaternions
public import Hadamard.MatrixOrders
public import Hadamard.Multiplication

@[expose] public section

/-!
# The finite covering and treatment of the complementary list
-/

section

/-! ## Two additive tests on the finite interval -/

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

def Works (A : ℕ) := ∀ j : ℕ, A.testBit j → HasCube (2*(2*j+1))

theorem Works.merge {A B : ℕ} (a : Works A) (b : Works B) : Works (A ||| B) := by
   intro i h
   rw [Nat.testBit_or,Bool.or_eq_true] at h
   exact h.elim (a i) (b i)

theorem Works.collect {g : ℕ → ℕ} {L : List ℕ} (h : ∀ i ∈ L, Works (g i)) :
    Works (Yang.collect g L) := by
   intro j hj
   obtain ⟨i,hi,he⟩ := member hj
   exact h i hi j he

def sectionMask (A b c x : ℕ) :=
   let l := (b-1).sqrt+1
   ((A % 2^(c+1)) >>> l) <<< (x+l)

theorem cut {A b c x : ℕ} (h : (sectionMask A b c x).testBit n) :
   ∃ i, 0 < i ∧ b ≤ i^2 ∧ i ≤ c ∧ A.testBit i ∧ n=x+i := by
   let l := (b-1).sqrt+1
   change (((A % 2^(c+1)) >>> l) <<< (x+l)).testBit n = true at h
   rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff,Nat.testBit_shiftRight,
     Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_iff] at h
   have h₁ : b-1 < l^2 := Nat.lt_succ_sqrt' _
   have h₂ : 0<l := Nat.succ_pos _
   refine ⟨_,by omega,?_,by omega,h.2.2,by omega⟩
   exact le_trans (by omega : b≤l^2) (Nat.pow_le_pow_left (by omega) _)

theorem mat_pick {A d s : ℕ} (h : BitsMat 1 A) (e : (A &&& stripe d s).testBit n) :
    ∃ t, n=d*t ∧ Mat (d*t) := by
   rw [Nat.testBit_and,Bool.and_eq_true] at e
   obtain ⟨i,_,rfl⟩ := stripe_ok e.2
   exact ⟨i,rfl,by simpa only [one_mul] using h _ e.1⟩

def narrow (A B : ℕ) := collect (fun j =>
  let u := 2*j+1
  if B.testBit (4*u) then
    sectionMask (A &&& stripe 4 16) (108*u) (16*u) (81*j+40)
  else 0) (List.range 6173)

def broad (A : ℕ) := collect (fun j =>
  let u := 2*j+1
  sectionMask (A &&& stripe 16 15) (972*u) (64*u) (729*j+364)) (List.range 686)

theorem narrow_ok {A B : ℕ} (ha : BitsMat 1 A) (hb : supports 4 B 4) :
    Works (narrow A B) := by
   apply Works.collect
   intro j hj i hi
   rw [List.mem_range] at hj
   let u := 2*j+1
   change (if B.testBit (4*u) then sectionMask (A &&& stripe 4 16) (108*u) (16*u)
      (81*j+40) else 0).testBit i = true at hi
   by_cases e : B.testBit (4*u)
   · rw [ite_eq_left e] at hi
     obtain ⟨q,hq,hq',hq'',he,rfl⟩ := cut hi
     obtain ⟨t,rfl,hm⟩ := mat_pick ha he
     obtain ⟨v,hv,hv'⟩ := hb _ e
     have hv : v=u := by omega
     subst v
     rw [show 2*(81*j+40+4*t)+1=81*u+8*t by unfold u;ring]
     refine Quat.lite (by omega) (by omega) (by omega) (by omega) ?_ hm hv'
     rw [show (4*t)^2=4*(2*t)^2 by ring] at hq'
     omega
   simp [e] at hi

theorem broad_ok {A : ℕ} (ha : BitsMat 1 A) : Works (broad A) := by
   apply Works.collect
   intro j hj i hi
   rw [List.mem_range] at hj
   obtain ⟨q,hq,hq',hq'',he,rfl⟩ := cut hi
   obtain ⟨v,rfl,hm⟩ := mat_pick ha he
   rw [show 2*(729*j+364+16*v)+1=729*(2*j+1)+32*v by ring]
   refine Quat.medium (by omega) (by omega) (by omega) (by omega) ?_ hm
   rw [show (16*v)^2=4*(8*v)^2 by ring] at hq'
   omega

end
end Atlas.Bridge.Cover

end

section

/-! ## The complementary list and the coverage calculation -/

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

def gaps : List ℕ := [
   1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,
   31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,
   61,63,65,67,69,71,73,75,77,79,81,83,85,87,89,
   91,93,95,97,99,101,103,107,109,111,115,117,119,121,123,
   125,127,129,131,133,135,137,139,141,143,145,147,149,151,153,
   155,157,159,161,163,165,167,169,171,173,175,177,179,181,183,
   185,187,189,191,193,195,197,199,201,203,205,207,209,211,213,
   215,217,219,221,223,225,227,229,231,233,235,237,239,241,243,
   245,247,249,251,253,255,257,259,261,263,265,267,269,271,273,
   275,277,279,281,285,287,289,293,295,297,301,303,305,309,311,
   313,317,319,321,325,327,329,333,335,337,341,343,345,347,349,
   351,353,355,357,359,361,363,365,367,369,371,373,375,377,379,
   381,383,385,387,389,391,393,395,397,399,401,403,405,407,409,
   411,413,415,417,419,421,423,425,427,429,431,433,435,437,439,
   441,443,445,447,449,451,455,457,459,463,465,467,471,473,475,
   479,481,483,487,489,491,495,497,499,503,505,507,511,513,515,
   519,521,523,527,529,531,535,537,539,543,545,547,551,553,555,
   559,561,563,567,569,571,573,575,577,579,581,583,585,587,589,
   591,593,595,597,599,601,603,605,607,609,611,613,615,617,619,
   621,625,627,629,633,635,637,641,643,645,649,651,653,657,659,
   661,665,667,669,673,675,677,681,683,685,689,691,693,697,699,
   701,705,707,709,713,715,717,721,723,725,729,731,733,737,739,
   741,745,747,749,753,755,757,761,763,765,769,771,773,777,779,
   781,785,787,789,795,797,799,803,805,807,811,813,815,819,821,
   823,827,829,831,835,837,839,843,845,847,851,853,855,859,861,
   863,867,869,871,875,877,879,883,885,887,891,893,895,899,901,
   903,907,909,911,915,917,919,923,925,927,931,933,935,939,941,
   943,947,949,951,955,957,959,965,967,973,975,981,983,989,991,
   997,999,1005,1007,1013,1015,1021,1023,1025,1029,1031,1033,1037,1039,1041,
   1045,1047,1049,1053,1055,1057,1061,1063,1065,1069,1071,1073,1077,1079,1081,
   1085,1087,1089,1093,1095,1097,1101,1103,1105,1109,1111,1113,1117,1119,1121,
   1125,1127,1129,1135,1137,1143,1145,1151,1153,1159,1161,1167,1169,1175,1177,
   1183,1185,1191,1193,1199,1201,1207,1209,1215,1217,1223,1225,1231,1233,1239,
   1241,1247,1249,1251,1255,1257,1259,1263,1265,1267,1271,1273,1275,1279,1281,
   1283,1287,1289,1291,1295,1297,1299,1305,1307,1313,1315,1321,1323,1329,1331,
   1337,1339,1345,1347,1353,1355,1361,1363,1369,1371,1377,1379,1385,1387,1393,
   1395,1401,1403,1409,1411,1417,1419,1425,1427,1433,1435,1441,1443,1449,1451,
   1457,1459,1467,1475,1477,1483,1485,1491,1493,1499,1501,1507,1509,1515,1517,
   1523,1525,1531,1533,1539,1541,1547,1549,1555,1557,1563,1565,1571,1573,1579,
   1581,1587,1589,1595,1597,1603,1605,1611,1613,1619,1621,1627,1629,1637,1645,
   1653,1661,1669,1677,1685,1693,1701,1703,1709,1711,1717,1719,1725,1727,1733,
   1735,1741,1743,1749,1751,1757,1759,1765,1767,1773,1775,1781,1783,1789,1791,
   1799,1807,1815,1823,1831,1839,1847,1855,1863,1871,1879,1887,1895,1903,1911,
   1919,1927,1929,1935,1937,1943,1945,1951,1953,1959,1961,1969,1977,1985,1993,
   2001,2009,2017,2025,2033,2041,2049,2057,2065,2073,2081,2089,2097,2105,2113,
   2121,2155,2163,2171,2179,2187,2195,2203,2211,2219,2227,2235,2243,2251,2259,
   2267,2275,2283,2291,2381,2389,2397,2405,2413,2421,2429,2437,2445,2453,2575,
   2607,2615,2623,2737,2899,3061,3223,3385,3547,3709,3871,4033,4195,4357,4519,
   4681,6295,6311,6407,6439,6527,6535,6551,7111,7223,8083,8265,8273,8345,8425,
   8473,8489,8537,8553,8569,8593,8697,8713,9217,9329,9361,9377,9409,9521,9697,
   9713,9809,9841,9847,9929,9937,9953,10513,10657,14789,15077,15149,15277,15373,16733,
   17317,17797,19109,19429,24779,25739,28379,29339,29531,29587,47987,49163,56555,57635,62237,
   63845,65725,78203,82435,82537,84473,88889,88967,89113,89987,113899,114443,142771,158357,161567,
   169439,175583,176639,200519,205469,222119,225031,230255,231431,233111,237143,283019,369095]

def fill (L : List ℕ) := collect (fun n => 2^(n/2)) L

def complete (A : ℕ) := A % 2^500000 = 2^500000-1

theorem all_bits : complete (narrow pool queue ||| broad pool ||| fill gaps) := by
   unfold complete
   decide +kernel

end
end Atlas.Bridge.Cover

end

section

/-! ## Arithmetic tests on the complementary list -/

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

def stock : List ℕ := [
   15,21,33,35,39,55,57,65,77,91,93,111,119,143,165,253,273,455,767]

def splitOff (n : ℕ) :=
   let p := n.minFac
   let d := p^(n.primeFactorsList.count p)
   (min d (n/d),max d (n/d))

def Two (n p q : ℕ) : Prop :=
   n=p*q ∧ p<500000 ∧ 17≤q ∧ IsPrimePow p ∧ IsPrimePow q

instance (n p q : ℕ) : Decidable (Two n p q) := by unfold Two;infer_instance

def More (s n : ℕ) : Prop :=
   n=s ∨ (s<500000 ∧ n=s*(n/s) ∧ 17≤n/s ∧ IsPrimePow (n/s))

instance (s n : ℕ) : Decidable (More s n) := by unfold More;infer_instance

def Easy (n : ℕ) : Prop :=
   n=1 ∨ (9∣n ∧ n<1000000) ∨ IsPrimePow n ∨
   Two n (splitOff n).1 (splitOff n).2 ∨ IsPrimePow (2*n-1) ∨
   stock.any (fun s => decide (More s n))

instance (n : ℕ) : Decidable (Easy n) := by unfold Easy;infer_instance

def Check (n : ℕ) := n%2=1 ∧ Easy n

instance (n : ℕ) : Decidable (Check n) := by unfold Check;infer_instance

theorem gaps_ok : gaps.all (fun n => decide (Check n)) = true := by decide +kernel

end
end Atlas.Bridge.Cover

end

section

/-! ## Constructing a cube for every successful test -/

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

open SixPack (Seed)

theorem Two.realize (h : Two n p q) (hn : Odd n) : HasCube (2*n) := by
   obtain ⟨rfl,hp,hq,h₁,h₂⟩ := h
   obtain ⟨ho,hu⟩ := Nat.odd_mul.mp hn
   exact (SixPack.field h₁ ho).use ho.pos hp h₂ hu hq

theorem More.realize (h : More p n) (hn : Odd n) (hp : Seed p) : HasCube (2*n) := by
   rcases h with rfl|⟨he,hg,hw,ht⟩
   · exact hp.cube
   obtain ⟨ho,hu⟩ := Nat.odd_mul.mp (show Odd (p*(n/p)) by rw [←hg];exact hn)
   exact hg.symm ▸ (show HasCube (2*(p*(n/p))) from hp.use ho.pos he ht hu hw)

def Stocked := ∀ p ∈ stock, Seed p

theorem Easy.realize (hs : Stocked) (h : Easy n) (hn : Odd n) : HasCube (2*n) := by
   rcases h with rfl|⟨hd,hb⟩|h|h|h|h
   · exact ProjectiveCube.cube2
   · obtain ⟨j,rfl⟩ := hd
     rw [←mul_assoc]
     exact (three_rich.succ_pow 1).words (Nat.odd_mul.mp hn).2.pos (words500 (by omega)) (by decide)
   · exact (SixPack.field h hn).cube
   · exact h.realize hn
   · rw [Nat.odd_iff] at hn
     have hw := Paley.one_more h (by omega)
     rwa [show 2*n-1+1=2*n by omega] at hw
   obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp h
   exact More.realize (of_decide_eq_true ht) hn (hs _ hp)

theorem fill_ok (hs : Stocked) : Works (fill gaps) := by
   intro i h
   obtain ⟨j,hj,hq⟩ := member h
   rw [Nat.testBit_two_pow,decide_eq_true_iff] at hq
   have h := of_decide_eq_true (List.all_eq_true.mp gaps_ok j hj)
   obtain ⟨hx,hy⟩ := h
   rw [show 2*i+1=j by omega]
   exact Easy.realize hs hy (Nat.odd_iff.mpr hx)

theorem finish {B : ℕ} (hw : Works B) (hf : complete B) (hn : Odd n) (hu : n<1000000) :
    HasCube (2*n) := by
   obtain ⟨j,rfl⟩ := hn
   have hj : j<500000 := by omega
   unfold complete at hf
   have hh := congrArg (fun x : ℕ => x.testBit j) hf
   simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,hj,decide_true,
      Bool.true_and] at hh
   exact hw _ hh

end
end Atlas.Bridge.Cover

end
