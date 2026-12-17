import Fiber

/-!
Finite-sample confidence by counting equally likely slots in a nonempty list.
The outcome in a slot supplies the entire vector of readings. No factorization
of its law is used. Query selection may depend on the outcome.
-/
namespace M9.Statistical
variable {Ω I X : Type}

/-- Counting a subset of an event cannot increase its probability. -/
theorem count_event_le (outcomes : List Ω) {p q : Ω → Bool}
    (inc : ∀ o, p o = true → q o = true) :
    outcomes.countP p ≤ outcomes.countP q := by
  induction outcomes with
  | nil => simp
  | cons o os ih =>
    have h := inc o
    cases hp : p o <;> cases hq : q o <;>
      simp_all <;> omega

theorem count_or_le (outcomes : List Ω) (p q : Ω → Bool) :
    outcomes.countP (fun o => p o || q o) ≤ outcomes.countP p + outcomes.countP q := by
  induction outcomes with
  | nil => simp
  | cons o os ih =>
    cases hp : p o <;> cases hq : q o <;>
      simp only [List.countP_cons, hp, hq, Bool.false_or, Bool.true_or,
        Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Finite union bound for an arbitrary joint list of outcomes. -/
theorem count_any_le (outcomes : List Ω) (indices : List I) (bad : I → Ω → Bool) :
    outcomes.countP (fun o => indices.any (fun i => bad i o)) ≤
      (indices.map (fun i => outcomes.countP (bad i))).sum := by
  induction indices with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, List.sum_cons, List.any_cons]
    exact Nat.le_trans (count_or_le outcomes (bad i) _)
      (Nat.add_le_add_left ih _)

def badRead (D : Design X I) (e : Nat) (truth : X → Nat)
    (readout : Ω → I → Nat) (i : I) (o : Ω) : Bool :=
  decide (truth (D.loc i) > readout o i + e ∨ readout o i > truth (D.loc i) + e)

def misses (D : Design X I) (e : Nat) (truth : X → Nat) (readout : Ω → I → Nat)
    (query : Ω → (X → Nat) → Nat) (o : Ω) : Bool :=
  decide (query o truth < query o (fiberLower D e (readout o)) ∨
    query o (fiberUpper D e (readout o)) < query o truth)

/-- Every missed interval requires at least one error larger than the chosen
radius, even if the monotone budget is selected after the readings arrive. -/
theorem miss_implies_bad (D : Design X I) (e : Nat) (truth : X → Nat)
    (htruth : Lipschitz D truth) (readout : Ω → I → Nat) (query : Ω → (X → Nat) → Nat)
    (hquery : ∀ o, BudgetMonotone (query o)) (o : Ω)
    (hm : misses D e truth readout query o = true) :
    D.probes.items.any (fun i => badRead D e truth readout i o) = true := by
  apply Decidable.byContradiction
  intro hnone
  have hf : Fits D e (readout o) truth := by
    refine ⟨htruth, fun i => ?_⟩
    have hgood : badRead D e truth readout i o ≠ true := by
      intro hbad
      exact hnone (List.any_eq_true.mpr ⟨i, D.probes.complete i, hbad⟩)
    simp [badRead] at hgood
    omega
  have h := fiber_budget_bounds D (hquery o) hf
  simp only [misses, decide_eq_true_eq] at hm
  omega

theorem sum_marginal_le (indices : List I) {u v : I → Nat} (h : ∀ i, u i ≤ v i) :
    (indices.map u).sum ≤ (indices.map v).sum := by
  induction indices with
  | nil => simp
  | cons i rest ih => exact Nat.add_le_add (h i) ih

/-- With N equally likely slots, if marginal i has at most caps(i) bad slots,
the miss probability is at most sum(caps)/N. The conclusion is deliberately
in integer counts; positive N is needed only when dividing by N. -/
theorem coverage_count (D : Design X I) (e : Nat) (truth : X → Nat)
    (htruth : Lipschitz D truth) (outcomes : List Ω) (readout : Ω → I → Nat)
    (query : Ω → (X → Nat) → Nat) (hquery : ∀ o, BudgetMonotone (query o))
    (caps : I → Nat) (hmarg : ∀ i, outcomes.countP (badRead D e truth readout i) ≤ caps i) :
    outcomes.countP (misses D e truth readout query) ≤ (D.probes.items.map caps).sum :=
  Nat.le_trans (count_event_le outcomes (miss_implies_bad D e truth htruth readout query hquery))
    (Nat.le_trans (count_any_le outcomes D.probes.items (badRead D e truth readout))
      (sum_marginal_le D.probes.items hmarg))

#print axioms count_event_le
#print axioms count_or_le
#print axioms count_any_le
#print axioms miss_implies_bad
#print axioms sum_marginal_le
#print axioms coverage_count
end M9.Statistical
