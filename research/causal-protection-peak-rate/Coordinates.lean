import Radii
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

def fee (Q : Board J) (j : J) (c : Bool) : ℕ :=
  (if (j,c)∈Q then 0 else 1) + (if (j,!c)∈Q then 1 else 0)

theorem physical_cost (Q : Board J) (w : Truth J) :
    dist Q (ideal w)=∑ j, fee Q j (w j) := by
  have cardby (A : Board J) :
      A.card=∑ j : J, ∑ c : Bool, if (j,c)∈A then 1 else 0 := by
    have h := card_filter (fun p => p∈A) (univ : Board J)
    rw [Fintype.sum_prod_type,filter_mem_eq_inter,univ_inter] at h
    exact h
  rw [dist,cardby,cardby,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases h : w j <;>
    simp only [Fintype.sum_bool,mem_sdiff,belongs,h,fee] <;>
    by_cases a : (j,true)∈Q <;> by_cases b : (j,false)∈Q <;> simp [a,b]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def box (x : J → K) := ∀ j, -1≤x j ∧ x j≤1
def three (x : J → K) := ∀ j, x j=(-1) ∨ x j=0 ∨ x j=1
def signBit (c : Bool) : K := if c then 1 else -1

def loss (x : K) (c : Bool) := 1-x*signBit c
def cost (x : J → K) (w : Truth J) := ∑ j, loss (x j) (w j)
def softFits (S : Book J) (x : J → K) (R : K) :=
  box x ∧ ∀ w∈S, cost x w ≤ R

def score (Q : Board J) (j : J) : K :=
  (if (j,true)∈Q then 1 else 0) - (if (j,false)∈Q then 1 else 0)

def liftBoard (x : J → K) : Board J := univ.filter (fun p =>
  if p.2 then 0 < x p.1 else x p.1 < 0)

omit [Fintype J] in
theorem physical_three (Q : Board J) : three (score (K:=K) Q) := by
  intro j
  by_cases a : (j,true)∈Q <;> by_cases b : (j,false)∈Q <;> simp [score,a,b]

theorem lift_three {x : J → K} (h : three x) : score (K:=K) (liftBoard x)=x := by
  funext j
  rcases h j with a|a|a <;> simp [score,liftBoard,a]

omit [Fintype J] [LinearOrder K] [IsStrictOrderedRing K] in
theorem fee_loss (Q : Board J) (j : J) (c : Bool) :
    (fee Q j c : K)=loss (score Q j) c := by
  cases c <;> by_cases a : (j,true)∈Q <;> by_cases b : (j,false)∈Q <;>
    norm_num [fee,loss,score,signBit,a,b]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cost_score (Q : Board J) (w : Truth J) :
    (dist Q (ideal w) : K)=cost (score Q) w := by
  rw [physical_cost,Nat.cast_sum,cost]
  exact sum_congr rfl (fun j _ => fee_loss Q j _)

omit [DecidableEq J] [LinearOrder K] [IsStrictOrderedRing K] in
theorem signed_cost (x : J → K) (w : Truth J) :
    cost x w=(Fintype.card J : K)-∑ j, x j*signBit (w j) := by
  simp [cost,loss,sum_sub_distrib]

theorem ternary_iff (S : Book J) (n : ℕ) (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : radius S≤n ↔
    ∃ x : J → F, three x ∧ ∀ w∈S, (Fintype.card J : F)-∑ j, x j*signBit (w j) ≤ n := by
  constructor
  · intro h
    obtain ⟨Q,g⟩ := center S
    refine ⟨score Q,physical_three Q,?_⟩
    intro w m
    rw [←signed_cost,←cost_score,Nat.cast_le]
    exact (g w m).trans h
  rintro ⟨x,ht,le⟩
  apply optimal (Q:=liftBoard x)
  intro w m
  have z := le w m
  rw [←signed_cost,←lift_three ht,←cost_score,Nat.cast_le] at z
  exact z

theorem projectable (S : Book J) (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∃ x : J → F, softFits S x (radius S : F) := by
  obtain ⟨Q,c⟩ := center S
  refine ⟨score Q,?_,?_⟩
  · intro j
    rcases physical_three (K:=F) Q j with e|e|e <;> rw [e] <;> constructor <;> norm_num
  · intro w m
    rw [←cost_score,Nat.cast_le]
    exact c _ m

#print axioms physical_cost
#print axioms physical_three
#print axioms lift_three
#print axioms fee_loss
#print axioms cost_score
#print axioms signed_cost
#print axioms ternary_iff
#print axioms projectable
end Reveal
