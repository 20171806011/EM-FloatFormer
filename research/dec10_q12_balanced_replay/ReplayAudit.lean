import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Q12ReplayAudit
open Finset

/-- Without a declared common random input, marginal event sizes give only the
intersection bound, not the fraction of runs that would pass all three arms. -/
theorem frechet {α : Type*} [Fintype α] [DecidableEq α] (F H S : Finset α) :
    F.card+H.card+S.card-2*Fintype.card α ≤ ((F∩H)∩S).card ∧
      ((F∩H)∩S).card ≤ min F.card (min H.card S.card) := by
  have hℓ := card_union_add_card_inter F H
  have hℓ' := card_union_add_card_inter (F∩H) S
  have b₀ : (F∪H).card ≤ Fintype.card α := card_le_univ _
  have b₁ : ((F∩H)∪S).card ≤ Fintype.card α := card_le_univ _
  constructor
  · omega
  · apply le_min
    · exact card_le_card (inter_subset_left.trans inter_subset_left)
    · apply le_min
      · exact card_le_card (inter_subset_left.trans inter_subset_right)
      · exact card_le_card inter_subset_right

/-- If two joint successes are measured in a common factual stratum but the
triple is not, restrict Fréchet to the measured factual denominator. -/
theorem frechet_with_factual {α : Type*} [DecidableEq α] {F A B : Finset α}
    (ha : A ⊆ F) (hb : B ⊆ F) :
    A.card+B.card-F.card ≤ (A∩B).card ∧ (A∩B).card ≤ min A.card B.card := by
  have h := card_union_add_card_inter A B
  have b : (A∪B).card ≤ F.card := card_le_card (union_subset ha hb)
  exact ⟨by omega,le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)⟩

def emit (truth pass : Bool) : Bool := if pass then truth else !truth

def good (arm : Fin 3) (synchronized : Bool) (u : Fin 5) : Bool :=
  decide (u.val ≠ if synchronized then 0 else arm.val)

def passSet (arm : Fin 3) (synchronized : Bool) : Finset (Fin 5) :=
  univ.filter fun u => good arm synchronized u = true

/-- Same complete one-call binary output law for every arm, either target bit. -/
theorem equal_marginals : ∀ (arm : Fin 3) (truth observed : Bool),
    ((univ : Finset (Fin 5)).filter (fun u => emit truth (good arm true u)=observed)).card =
      ((univ : Finset (Fin 5)).filter (fun u => emit truth (good arm false u)=observed)).card := by
  decide

theorem pass_four_fifths : ∀ (arm : Fin 3) (mode : Bool), (passSet arm mode).card=4 := by
  decide

/-- At 80% accuracy at every isolated arm, the fixed-randomness joint response
certificate may pass 40% or 80%, crossing the majority threshold. -/
theorem different_joint :
    (((passSet 0 true)∩(passSet 1 true))∩passSet 2 true).card=4 ∧
    (((passSet 0 false)∩(passSet 1 false))∩passSet 2 false).card=2 := by decide

/-- All arms are separately fair, yet the model can always or never flip
its label at the same frozen randomness for the different truth. -/
theorem fair_extreme :
    ∀ u : Bool,
      u = (fun (_ : Bool) => u) true ∧
      u ≠ (fun (t : Bool) => if t then !u else u) true := by decide

/-- Six common passing seeds, plus the two three-bit parity supports. -/
def paritySuccess (odd : Bool) (arm : Fin 3) (u : Fin 10) : Bool :=
  if u.val < 6 then true
  else
    let x := decide ((u.val-6)%2=1)
    let y := decide ((u.val-6)/2=1)
    if arm.val=0 then x else if arm.val=1 then y else ((x != y) != odd)

/-- Even all pairwise joint output laws can agree though the triple differs. -/
theorem all_pair_marginals : ∀ (i j : Fin 3) (x y : Bool),
    ((univ : Finset (Fin 10)).filter (fun u =>
      paritySuccess false i u=x ∧ paritySuccess false j u=y)).card =
    ((univ : Finset (Fin 10)).filter (fun u =>
      paritySuccess true i u=x ∧ paritySuccess true j u=y)).card := by decide

theorem parity_triples :
    ((univ : Finset (Fin 10)).filter (fun u =>
       paritySuccess false 0 u ∧ paritySuccess false 1 u ∧ paritySuccess false 2 u)).card=6 ∧
    ((univ : Finset (Fin 10)).filter (fun u =>
       paritySuccess true 0 u ∧ paritySuccess true 1 u ∧ paritySuccess true 2 u)).card=7 := by decide

def credit (truth : Bool) (ans : Option Bool) : ℤ :=
  match ans with
  | none => 0
  | some x => if x=truth then 1 else -1

/-- The single signed score makes correctness and wrongness cancel for a foil
whose entire exposed view matches, even when it selectively abstains. -/
theorem balanced_foil (b : Bool) (answer : Option Bool) :
    credit b answer+credit (!b) answer=0 := by
  cases b <;> cases answer with
  | none => decide
  | some t => cases t <;> decide

theorem balanced_view {α : Type*} (reader : α → Option Bool)
    {z z' : α} (h : z=z') (b : Bool) :
    credit b (reader z)+credit (!b) (reader z')=0 := by
  rw [h]
  exact balanced_foil b (reader z')

/-- Signed accuracy can lower-bound the rate of any answer change under
a named coupling, but does not determine the direction-correct triple. -/
theorem signed_le_changes (b : Bool) (u v : Option Bool) :
    credit b u+credit (!b) v ≤ if u=v then (0:ℤ) else 2 := by
  cases u with
  | none => cases v with
    | none => cases b <;> decide
    | some y => cases y <;> cases b <;> decide
  | some x => cases v with
    | none => cases x <;> cases b <;> decide
    | some y => cases x <;> cases y <;> cases b <;> decide


/-- In one finite nuisance stratum, the count imbalance is the exact
sharp signed advantage bound for any constant view/decision. -/
theorem imbalance (n0 n1 : ℕ) (ans : Option Bool) :
    (n0:ℤ)*credit false ans+n1*credit true ans ≤ |(n0:ℤ)-n1| := by
  cases ans with
  | none =>
    simp [credit, abs_nonneg]
  | some z =>
    cases z
    · simp [credit]; linarith only [le_abs_self ((n0:ℤ)-n1)]
    · simp [credit]; linarith only [neg_le_abs ((n0:ℤ)-n1)]

theorem imbalance_attained (n0 n1 : ℕ) :
    ∃ ans : Option Bool, (n0:ℤ)*credit false ans+n1*credit true ans=|(n0:ℤ)-n1| := by
  by_cases h : (n1:ℤ)≤n0
  · refine ⟨some false, ?_⟩
    simp [credit,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · refine ⟨some true, ?_⟩
    have h' : (n0:ℤ)≤n1 := le_of_lt (not_le.mp h)
    simp [credit,abs_of_nonpos (sub_nonpos.mpr h')]
    ring

end Q12ReplayAudit
#print axioms Q12ReplayAudit.frechet
#print axioms Q12ReplayAudit.frechet_with_factual
#print axioms Q12ReplayAudit.equal_marginals
#print axioms Q12ReplayAudit.pass_four_fifths
#print axioms Q12ReplayAudit.different_joint
#print axioms Q12ReplayAudit.fair_extreme
#print axioms Q12ReplayAudit.all_pair_marginals
#print axioms Q12ReplayAudit.parity_triples
#print axioms Q12ReplayAudit.balanced_foil
#print axioms Q12ReplayAudit.balanced_view
#print axioms Q12ReplayAudit.signed_le_changes
#print axioms Q12ReplayAudit.imbalance
#print axioms Q12ReplayAudit.imbalance_attained
