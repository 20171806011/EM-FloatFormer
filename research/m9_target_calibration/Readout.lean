import Fiber

/-! Readout from the same target reference log. The next observation concerns a
known reference on the same stable target, permitting another bounded error. -/
namespace M9
variable {X I : Type} (D : Design X I)

/-- Indices address the original reference log, including repeated measurements. -/
theorem envelope_evidence (e : Nat) (y : I → Nat) (x : X) :
    (∃ i, y i - e - D.dist x (D.loc i) = fiberLower D e y x) ∧
    (∃ j, y j + e + D.dist x (D.loc j) = fiberUpper D e y x) :=
  ⟨D.probes.maximum_attained _, D.probes.minimum_attained _⟩

def possibleNext (e : Nat) (y : I → Nat) (x : X) (z : Nat) : Prop :=
  ∃ f, Fits D e y f ∧ z ≤ f x + e ∧ f x ≤ z + e

/-- Two sharp endpoints for a new noisy reference readout. -/
theorem next_bounds (e : Nat) (y : I → Nat) (x : X)
    (ok : ∃ f, Fits D e y f) :
    let lo := fiberLower D e y x - e
    let hi := fiberUpper D e y x + e
    possibleNext D e y x lo ∧ possibleNext D e y x hi ∧
      ∀ z, possibleNext D e y x z → lo ≤ z ∧ z ≤ hi := by
  dsimp only
  obtain ⟨lf, uf⟩ := fiber_endpoints_fit D ok
  refine ⟨⟨_, lf, by omega, by omega⟩, ⟨_, uf, by omega, by omega⟩, ?_⟩
  rintro z ⟨f, hf, hz, hfz⟩
  have h := fiber_sandwich D hf x
  omega

/-- Compare the squared radius on any later row list to a rational p/q (q>0
for that interpretation); the arithmetic statement also holds when q=0. -/
theorem energy_gate (e p q : Nat) (y : I → Nat) (rows : List X)
    (ok : ∃ f, Fits D e y f) :
    ((∀ f, Fits D e y f → q * squaredBudget rows f < p) ↔
      q * squaredBudget rows (fiberUpper D e y) < p) ∧
    ((∀ f, Fits D e y f → p ≤ q * squaredBudget rows f) ↔
      p ≤ q * squaredBudget rows (fiberLower D e y)) := by
  apply fiber_threshold D ok (F := fun f => q * squaredBudget rows f)
  intro f g h
  exact Nat.mul_le_mul_left q (squaredBudget_monotone rows f g h)

#print axioms envelope_evidence
#print axioms next_bounds
#print axioms energy_gate
end M9
