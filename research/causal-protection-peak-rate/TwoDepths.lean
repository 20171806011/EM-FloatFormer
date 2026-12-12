import BandEdges
namespace Reveal
open Finset

/-- Number of distinguishable first-departure addresses in L trailing
    pairs, when the r remaining receipts each have one slot. -/
def pairCount (A r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pairCount A r i + A^(r-(2*i+1))

def pairWidth (A p r i : ℕ) := r-2*i+min p (pairCount A r i)

def Crosses (A p r i : ℕ) :=
  2*i≤r ∧ (p≤pairCount A r i ∨ r<2*(i+1)) ∧
  (∀ j, j<i → pairCount A r j<p)

variable {A p r i j c : ℕ}

theorem crossing_exists (A p r : ℕ) : ∃ i, Crosses A p r i := by
  have found : ∃ i, p≤pairCount A r i ∨ r<2*(i+1) :=
    ⟨r/2,Or.inr (by omega)⟩
  let i := Nat.find found
  have le : i≤r/2 := Nat.find_min' found (Or.inr (by omega))
  refine ⟨i,by omega,Nat.find_spec found,?_⟩
  intro j g
  by_contra! no
  exact Nat.not_le_of_lt g (Nat.find_min' found (Or.inl no))

theorem pair_increase (wide : 2≤A) (j : ℕ) (endpt : 2*(j+1)≤r)
    (free : pairCount A r (j+1)≤p) : pairWidth A p r j≤pairWidth A p r (j+1) := by
  have h : 2≤A^(r-(2*j+1)) := by
    apply wide.trans
    simpa using (Nat.pow_le_pow_right (show 0<A by omega)
      (show 1≤r-(2*j+1) by omega))
  unfold pairWidth
  rw [pairCount] at free ⊢
  omega

theorem before_cross (wide : 2≤A) (pivot : Crosses A p r i) (early : j<i) :
    pairWidth A p r j≤pairWidth A p r (i-1) := by
  have last := pivot.1
  have inc (l : ℕ) (e : l<i) (lo : j≤l) : pairWidth A p r j≤pairWidth A p r l := by
    induction l,lo using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih (by omega)).trans (pair_increase wide k (by omega) (pivot.2.2 _ e).le)
  exact inc _ (by omega) (by omega)

theorem after_cross (pivot : Crosses A p r i) (valid : 2*j≤r) (later : i≤j) :
    pairWidth A p r j≤pairWidth A p r i := by
  have h := pivot.2.1
  by_cases e : i=j
  · rw [e]
  unfold pairWidth
  omega

theorem just_two_depths (wide : 2≤A) (pivot : Crosses A p r i) :
    (∀ j, 2*j≤r → pairWidth A p r j≤c) ↔
    max (pairWidth A p r (i-1)) (pairWidth A p r i)≤c := by
  constructor
  · intro h
    have le := pivot.1
    exact max_le (h _ (by omega)) (h _ le)
  intro h j e
  obtain ⟨a,b⟩ := max_le_iff.mp h
  rcases lt_or_ge j i with earlier|later
  · exact (before_cross wide pivot earlier).trans a
  exact (after_cross pivot e later).trans b

theorem middle_example :
    Crosses 2 2488 12 2 ∧
    max (pairWidth 2 2488 12 1) (pairWidth 2 2488 12 2)=2496 ∧
    roundRate (2500-2) 13=193 ∧ roundRate 2496 12=208 := by
  refine ⟨⟨by decide,Or.inl (by decide),?_⟩,by decide⟩
  intro j le
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with e|e <;> subst j <;> decide

#print axioms crossing_exists
#print axioms pair_increase
#print axioms before_cross
#print axioms after_cross
#print axioms just_two_depths
#print axioms middle_example
end Reveal
