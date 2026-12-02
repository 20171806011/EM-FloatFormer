import Envelope

/-! Sharp identified endpoints for one calibration transcript. All quantities are
nonnegative integer counts. Repeated probes can carry different readings. -/
namespace M9

variable {X I : Type} (D : Design X I)

def fiberLower (e : Nat) (y : I → Nat) (x : X) : Nat :=
  D.probes.maximum (fun i => y i - e - D.dist x (D.loc i))

def fiberUpper (e : Nat) (y : I → Nat) (x : X) : Nat :=
  D.probes.minimum (fun i => y i + e + D.dist x (D.loc i))

theorem fiber_sandwich {e : Nat} {y : I → Nat} {f : X → Nat}
    (hf : Fits D e y f) (x : X) :
    fiberLower D e y x ≤ f x ∧ f x ≤ fiberUpper D e y x := by
  rcases hf with ⟨hlip, hobs⟩
  constructor
  · obtain ⟨i, hi⟩ := D.probes.maximum_attained (fun j => y j - e - D.dist x (D.loc j))
    have h := (hobs i).2
    have hl := hlip (D.loc i) x
    rw [D.symm (D.loc i) x] at hl
    unfold fiberLower
    omega
  · obtain ⟨i, hi⟩ := D.probes.minimum_attained (fun j => y j + e + D.dist x (D.loc j))
    have h := (hobs i).1
    have hl := hlip x (D.loc i)
    unfold fiberUpper
    omega

theorem fiber_lower_lipschitz (e : Nat) (y : I → Nat) :
    Lipschitz D (fiberLower D e y) := by
  intro x z
  let cone := fun t (i : I) => y i - e - D.dist t (D.loc i)
  obtain ⟨i, hi⟩ := D.probes.maximum_attained (cone x)
  have hz := D.probes.le_maximum (cone z) i
  have h := D.triangle z x (D.loc i)
  rw [D.symm z x] at h
  change D.probes.maximum (cone x) ≤ D.probes.maximum (cone z) + D.dist x z
  dsimp only [cone] at *
  omega

theorem fiber_upper_lipschitz (e : Nat) (y : I → Nat) :
    Lipschitz D (fiberUpper D e y) := by
  intro x z
  let cone := fun t (i : I) => y i + e + D.dist t (D.loc i)
  obtain ⟨i, hi⟩ := D.probes.minimum_attained (cone z)
  have hx := D.probes.minimum_le (cone x) i
  have h := D.triangle x z (D.loc i)
  change D.probes.minimum (cone x) ≤ D.probes.minimum (cone z) + D.dist x z
  dsimp only [cone] at *
  omega

/-- The transcript is feasible exactly when every pair of observed bands is
compatible with transport between their two locations. This includes conflicts
between repeated probes at the same location. -/
theorem fiber_consistency_iff (e : Nat) (y : I → Nat) :
    (∃ f, Fits D e y f) ↔
      ∀ i j, y i ≤ y j + 2 * e + D.dist (D.loc i) (D.loc j) := by
  constructor
  · rintro ⟨f, hf⟩ i j
    have hi := (hf.2 i).2
    have hj := (hf.2 j).1
    have h := hf.1 (D.loc i) (D.loc j)
    omega
  · intro h
    refine ⟨fiberUpper D e y, fiber_upper_lipschitz D e y, ?_⟩
    intro i
    let cone := fun j => y j + e + D.dist (D.loc i) (D.loc j)
    obtain ⟨j, hj⟩ := D.probes.minimum_attained cone
    have hi := D.probes.minimum_le cone i
    change D.probes.minimum cone ≤ y i + e ∧ y i ≤ D.probes.minimum cone + e
    have hij := h i j
    dsimp only [cone] at *
    rw [D.self (D.loc i)] at hi
    omega

/-- The two coordinatewise extrema are themselves possible target devices. -/
theorem fiber_endpoints_fit {e : Nat} {y : I → Nat}
    (consistent : ∃ f, Fits D e y f) :
    Fits D e y (fiberLower D e y) ∧ Fits D e y (fiberUpper D e y) := by
  obtain ⟨f, hf⟩ := consistent
  constructor
  · refine ⟨fiber_lower_lipschitz D e y, ?_⟩
    intro i
    have hobs := hf.2 i
    have hlo := (fiber_sandwich D hf (D.loc i)).1
    have hself := D.probes.le_maximum
      (fun j => y j - e - D.dist (D.loc i) (D.loc j)) i
    change y i - e - D.dist (D.loc i) (D.loc i) ≤ fiberLower D e y (D.loc i) at hself
    rw [D.self (D.loc i)] at hself
    omega
  · refine ⟨fiber_upper_lipschitz D e y, ?_⟩
    intro i
    have hobs := hf.2 i
    have hhi := (fiber_sandwich D hf (D.loc i)).2
    have hself := D.probes.minimum_le
      (fun j => y j + e + D.dist (D.loc i) (D.loc j)) i
    change fiberUpper D e y (D.loc i) ≤ y i + e + D.dist (D.loc i) (D.loc i) at hself
    rw [D.self (D.loc i)] at hself
    omega

/-- Order preservation suffices, so the same memory also answers late choices
of monotone loss budget, including weighted or coordinate-restricted budgets. -/
def BudgetMonotone (F : (X → Nat) → Nat) : Prop :=
  ∀ f g, (∀ x, f x ≤ g x) → F f ≤ F g

theorem fiber_budget_bounds {e : Nat} {y : I → Nat} {f : X → Nat}
    {F : (X → Nat) → Nat} (hF : BudgetMonotone F) (hf : Fits D e y f) :
    F (fiberLower D e y) ≤ F f ∧ F f ≤ F (fiberUpper D e y) := by
  exact ⟨hF _ _ (fun x => (fiber_sandwich D hf x).1),
    hF _ _ (fun x => (fiber_sandwich D hf x).2)⟩

theorem fiber_threshold {e T : Nat} {y : I → Nat} {F : (X → Nat) → Nat}
    (consistent : ∃ f, Fits D e y f) (hF : BudgetMonotone F) :
    ((∀ f, Fits D e y f → F f < T) ↔ F (fiberUpper D e y) < T) ∧
    ((∀ f, Fits D e y f → T ≤ F f) ↔ T ≤ F (fiberLower D e y)) := by
  have ends := fiber_endpoints_fit D consistent
  constructor
  · exact ⟨fun h => h _ ends.2, fun h f hf =>
      Nat.lt_of_le_of_lt (fiber_budget_bounds D hF hf).2 h⟩
  · exact ⟨fun h => h _ ends.1, fun h f hf =>
      Nat.le_trans h (fiber_budget_bounds D hF hf).1⟩

theorem fiber_peak_monotone : BudgetMonotone (budget D) := by
  intro f g h
  obtain ⟨x, hx⟩ := D.sites.maximum_attained f
  have hxg := D.sites.le_maximum g x
  have hfg := h x
  unfold budget
  omega

/-- Sum over an explicit list of transfer coordinates. A repeated coordinate
counts with its stated multiplicity, including for a repeated design row. -/
def squaredBudget (xs : List X) (f : X → Nat) : Nat :=
  (xs.map (fun x => f x * f x)).sum

theorem squaredBudget_monotone (xs : List X) : BudgetMonotone (squaredBudget xs) := by
  intro f g h
  induction xs with
  | nil => simp [squaredBudget]
  | cons x xs ih =>
    exact Nat.add_le_add (Nat.mul_le_mul (h x) (h x)) ih

#print axioms fiber_sandwich
#print axioms fiber_lower_lipschitz
#print axioms fiber_upper_lipschitz
#print axioms fiber_consistency_iff
#print axioms fiber_endpoints_fit
#print axioms fiber_budget_bounds
#print axioms fiber_threshold
#print axioms fiber_peak_monotone
#print axioms squaredBudget_monotone

end M9
