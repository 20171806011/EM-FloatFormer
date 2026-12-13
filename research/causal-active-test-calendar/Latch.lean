import Relax
namespace Reveal
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def RangeOK (a : K) := (1:K)≤2*a ∧ a≤1
def level (a : K) : Option Bool → K
  | none => 0
  | some true => a
  | some false => -a

def clicks (p q : Option Bool) : ℕ :=
  if p=q then 0 else if p=none ∨ q=none then 1 else 2

/-- A sign is installed at threshold a but kept until the input crosses zero. -/
def latch (a x : K) (p : Option Bool) : Option Bool :=
  if a≤x then some true
  else if x≤-a then some false
  else match p with
    | some true => if 0<x then some true else none
    | some false => if x<0 then some false else none
    | none => none

variable {a x : K}
theorem latch_final (h : RangeOK a) (c : Bool) (p : Option Bool) :
    latch a (signBit c) p=some c := by
  rcases h with ⟨lo,hi⟩
  cases c
  · simp [latch,signBit,show ¬a≤-1 by linarith,show (-1:K)≤-a by linarith]
  · simp [latch,signBit,hi]

theorem latch_near (h : RangeOK a) (lo : -1≤x) (hi : x≤1) (p : Option Bool) :
    |x-level a (latch a x p)|≤a := by
  obtain ⟨r,u⟩ := h
  rw [abs_le]
  rcases p with _|(_|_) <;> simp only [latch] <;>
    split_ifs <;> simp only [level] <;> constructor <;> linarith

theorem latch_cost (h : RangeOK a) (x : K) (p : Option Bool) :
    a*(clicks p (latch a x p) : K)+|x-level a (latch a x p)|=|x-level a p| := by
  obtain ⟨r,u⟩ := h
  rcases p with _|(_|_) <;> simp only [latch] <;>
    split_ifs <;> norm_num [level,clicks] <;>
    simp only [abs_eq_max_neg,max_def] <;> split_ifs <;> linarith

variable {J : Type} [Fintype J] [DecidableEq J]
abbrev Modes (J : Type) := J → Option Bool

def panel (p : Modes J) : Board J := univ.filter (fun z => p z.1=some z.2)

theorem panel_steps (p q : Modes J) :
    dist (panel p) (panel q)=∑ j, clicks (p j) (q j) := by
  have cardby (A : Board J) :
      A.card=∑ j : J, ∑ c : Bool, if (j,c)∈A then 1 else 0 := by
    have h := card_filter (fun z => z∈A) (univ : Board J)
    rw [Fintype.sum_prod_type,filter_mem_eq_inter,univ_inter] at h
    exact h
  rw [dist,cardby,cardby,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool,mem_sdiff,panel,mem_filter,mem_univ,true_and]
  rcases p j with _|(_|_) <;> rcases q j with _|(_|_) <;> decide

theorem panel_goal (w : Truth J) : panel (fun j => some (w j))=ideal w := by
  ext ⟨j,c⟩
  simp [panel,belongs]

omit [DecidableEq J] in
theorem panel_empty : panel (fun _ : J => none)=∅ := by simp [panel]

#print axioms latch_final
#print axioms latch_near
#print axioms latch_cost
#print axioms panel_steps
#print axioms panel_goal
#print axioms panel_empty
end Reveal
