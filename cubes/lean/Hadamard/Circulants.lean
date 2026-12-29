module

public import Hadamard.Cyclic
public import Hadamard.Frames

@[expose] public section

/-!
# Ordinary matrices from four circulants
-/

section

/-! ## Correlations of circulants and reversed circulants -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

namespace GS
variable [AddCommGroup X] [Fintype X]

abbrev Signal (X : Type) := X → ℤ
abbrev Array (X : Type) := X → X → ℤ

def cross (A B : Array X) (x y : X) := ∑ t, A x t*B y t
def corr (f : Signal X) (a : X) := ∑ x, f x*f (x-a)
def plus (f : Signal X) (x y : X) := f (x+y)
def minus (f : Signal X) (x y : X) := f (-(x+y))
def plain (f : Signal X) (x y : X) := f (x-y)

variable (f g : Signal X) (x y : X)

omit [AddCommGroup X] in
theorem swap (A B : Array X) : cross B A y x=cross A B x y := by
   simp only [cross,mul_comm]

omit [AddCommGroup X] in
theorem neg_first (A B : Array X) : cross (-A) B x y= -cross A B x y := by
   simp [cross,sum_neg_distrib]

omit [AddCommGroup X] in
theorem neg_last (A B : Array X) : cross A (-B) x y= -cross A B x y := by
   simp [cross,sum_neg_distrib]

theorem pr : cross (plus g) (plain f) x y=cross (plain f) (plus g) x y := by
   apply Fintype.sum_equiv (Equiv.addLeft (x-y))
   intro t
   simp only [Equiv.coe_addLeft,plain,plus,show x-(x-y+t)=y-t by abel,
     show y+(x-y+t)=x+t by abel,mul_comm]

theorem pl : cross (minus g) (plain f) x y=cross (plain f) (minus g) x y := by
   apply Fintype.sum_equiv (Equiv.addLeft (x-y))
   intro t
   simp only [Equiv.coe_addLeft,plain,minus,show x-(x-y+t)=y-t by abel,
     show y+(x-y+t)=x+t by abel,mul_comm]

theorem rl : cross (plus g) (minus f) x y=cross (plus f) (minus g) x y := by
   apply Fintype.sum_equiv (Equiv.subLeft (-(x+y)))
   intro t
   simp only [Equiv.subLeft_apply,plus,minus,show x+(-(x+y)-t)=-(y+t) by abel,
     show -(y+(-(x+y)-t))=x+t by abel,mul_comm]

theorem rr : cross (minus g) (minus f) x y=cross (plus f) (plus g) x y := by
   apply Fintype.sum_equiv (Equiv.subLeft (-(x+y)))
   intro t
   simp only [Equiv.subLeft_apply,plus,minus,show x+(-(x+y)-t)=-(y+t) by abel,
     show y+(-(x+y)-t)=-(x+t) by abel,mul_comm]

theorem autoA : cross (plain f) (plain f) x y=corr f (x-y) := by
   apply Fintype.sum_equiv (Equiv.subLeft x)
   intro t
   simp only [Equiv.subLeft_apply,plain,show x-t-(x-y)=y-t by abel]

theorem autoB : cross (plus f) (plus f) x y=corr f (x-y) := by
   apply Fintype.sum_equiv (Equiv.addLeft x)
   intro t
   simp only [Equiv.coe_addLeft,plus,show x+t-(x-y)=y+t by abel]

theorem reverse : corr (fun t => f (-t)) x=corr f x := by
   apply Fintype.sum_equiv (Equiv.subLeft x)
   intro t
   simp only [Equiv.subLeft_apply,show x-t-x= -t by abel,show -(t-x)=x-t by abel,mul_comm]

theorem corr_neg : corr (-f) x=corr f x := by simp [corr]

end GS

end
end Atlas.Bridge

end

section

/-! ## The Goethals–Seidel array -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

/- Goethals–Seidel's array with circulant blocks and a reversing permutation. -/
namespace GS
variable [AddCommGroup X] [Fintype X]

variable (a b c d : Signal X)

def mat : Fin 4 → Fin 4 → Array X
 | 0,0 => plain a
 | 0,1 => plus b
 | 0,2 => plus c
 | 0,3 => plus d
 | 1,0 => -plus b
 | 1,1 => plain a
 | 1,2 => -minus d
 | 1,3 => minus c
 | 2,0 => -plus c
 | 2,1 => minus d
 | 2,2 => plain a
 | 2,3 => -minus b
 | 3,0 => -plus d
 | 3,1 => -minus c
 | 3,2 => minus b
 | 3,3 => plain a

def table (i j : Fin 4 × X) := mat a b c d i.1 j.1 i.2 j.2

omit [Fintype X] in
theorem trans (i j : Fin 4 × X) :
    table a b c d j i = table (fun t => a (-t)) (-b) (-c) (-d) i j := by
   obtain ⟨i,x⟩ := i; obtain ⟨j,y⟩ := j
   fin_cases i <;> fin_cases j <;> simp [table,mat,plain,plus,minus,add_comm]

omit [Fintype X] in
theorem symbols (ha : ∀ i, unit (a i)) (hb : ∀ i, unit (b i)) (hc : ∀ i, unit (c i))
    (hd : ∀ i, unit (d i)) (i j : Fin 4 × X) : unit (table a b c d i j) := by
   have hn {v} (h : unit v) : unit (-v) := by rcases h with rfl|rfl <;> simp [unit]
   obtain ⟨i,x⟩ := i; obtain ⟨j,y⟩ := j
   fin_cases i <;> fin_cases j <;> simp [table,mat,plain,plus,minus] <;>
      first | exact ha _ | exact hb _ | exact hc _ | exact hd _ | exact hn (hb _) |
        exact hn (hc _) | exact hn (hd _)

theorem lr (a b : Signal X) (x y : X) :
   cross (minus a) (plus b) x y=cross (minus b) (plus a) x y := by
   rw [swap y x (plus b),rl,swap x y]

theorem rows (h : ∀ x, x≠0 → corr a x+corr b x+corr c x+corr d x=0)
   (i j : Fin 4 × X) (hne : i≠j) : ∑ k, table a b c d i k*table a b c d j k=0 := by
   obtain ⟨i,x⟩ := i;obtain ⟨j,y⟩ := j
   rw [Fintype.sum_prod_type,Fin.sum_univ_four]
   change cross (mat a b c d i 0) (mat a b c d j 0) x y +
     cross (mat a b c d i 1) (mat a b c d j 1) x y +
     cross (mat a b c d i 2) (mat a b c d j 2) x y +
     cross (mat a b c d i 3) (mat a b c d j 3) x y = 0
   by_cases hh : i=j
   · subst j
     have hw := h (x-y) (sub_ne_zero.mpr (fun e => hne (by rw [e])))
     fin_cases i <;> simp [mat,neg_first,neg_last,rr,autoA,autoB] <;> linear_combination hw
   fin_cases i <;> fin_cases j <;> try contradiction
   all_goals simp [mat,neg_first,neg_last,pr,pl,rr,rl,lr]

theorem furnish (ha : ∀ i, unit (a i)) (hb : ∀ i, unit (b i)) (hc : ∀ i, unit (c i))
    (hd : ∀ i, unit (d i)) (h : ∀ x, x≠0 → corr a x+corr b x+corr c x+corr d x=0) :
    Frame (table a b c d) := by
   refine ⟨symbols _ _ _ _ ha hb hc hd,rows _ _ _ _ h,?_⟩
   intro i j he
   simp only [trans a b c d]
   exact rows _ _ _ _ (by simpa only [reverse,corr_neg] using h) i j he

end GS

end
end Atlas.Bridge

end

section

/-! ## A matrix of order four times the word length -/

namespace Atlas.Bridge
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

namespace GS
def letter (i j : Fin 4) := if i=j then (-1:ℤ) else 1

theorem letter_dot (i j : Fin 4) :
    letter 0 i*letter 0 j + letter 1 i*letter 1 j +
      letter 2 i*letter 2 j + letter 3 i*letter 3 j = if i=j then 4 else 0 := by
   revert i j;decide

def eval (i : Fin 4) (v : Atom (Fin 4)) := v.s * letter i v.col

theorem eval_dot (a b : Atom (Fin 4)) :
    eval 0 a*eval 0 b + eval 1 a*eval 1 b + eval 2 a*eval 2 b + eval 3 a*eval 3 b =
       4*dot a b := by
   have h := letter_dot a.col b.col
   unfold eval dot
   split_ifs at h ⊢ <;> linear_combination a.s*b.s*h

theorem eval_unit (i : Fin 4) (v : Atom (Fin 4)) : unit (eval i v) :=
  unit.mul (Atom.unit _) (by unfold letter;split <;> simp [unit])

theorem four [AddCommGroup X] [Fintype X] (U : X → Atom (Fin 4))
    (h : ∀ a : X, a≠0 → ∑ i, dot (U i) (U (i-a))=0) :
    Mat (4*Fintype.card X) := by
   let f := fun (i : Fin 4) x => eval i (U x)
   have hh (i x) : unit (f i x) := eval_unit _ _
   refine ⟨Fin 4 × X,inferInstance,by simp,_,furnish (f 0) (f 1) (f 2) (f 3)
      (hh 0) (hh 1) (hh 2) (hh 3) ?_⟩
   intro x n
   simp only [corr,f,← sum_add_distrib,eval_dot,←mul_sum,h _ n,mul_zero]
end GS

theorem Mat.word (h : Perfect n 4) (hn : 0<n) : Mat (4*n) := by
   let : NeZero n := ⟨hn.ne'⟩
   obtain ⟨_,u⟩ := h.wrap
   simpa only [ZMod.card] using GS.four _ u

end
end Atlas.Bridge

end
