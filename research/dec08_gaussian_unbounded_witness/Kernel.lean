import Std

namespace GaussianArity

/-- Two periodically recurring decision phases cannot both agree with
    a common Bayes decision at every sufficiently distant block. -/
theorem tail_incompatibility (b : Bool) (N : Nat) (choice : Nat → Bool → Bool)
    (osc : ∀ n, choice n false ≠ choice n true) :
    ¬ ∀ n ≥ N, ∀ phase, choice n phase = b := by
  intro h
  exact osc N ((h N (Nat.le_refl _) false).trans (h N (Nat.le_refl _) true).symm)

/-- Integer-scaled slack bookkeeping; stronger analytic premise is written. -/
theorem uniform_slack_transfer (u v cap err : Int)
    (bound : v ≤ u + err) (slack : err < cap-u) : v < cap := by omega

/-- Contrapositive of the analytic finite intersection property, not a
    formalization of Banach--Alaoglu or L-infinity. -/
theorem finite_obstruction (finiteFeasible : Nat → Prop) (globalFeasible : Prop)
    (compact : (∀ n, finiteFeasible n) → globalFeasible)
    (fails : ¬ globalFeasible) : ∃ n, ¬ finiteFeasible n := by
  classical
  exact Classical.byContradiction (fun h => fails (compact (fun n =>
    Classical.byContradiction (fun hn => h ⟨n, hn⟩))))

/-- Same finite experiment and risk cap occur at both appearances. -/
theorem obstruction_larger_than_k (n k : Nat) (feasible : Prop)
    (small : n ≤ k → feasible) (bad : ¬ feasible) : k < n := by
  exact Nat.lt_of_not_ge (fun h => bad (small h))

/-- Finite cluster gate: patching contributes at most the misrouting
    probability (all values represented on a common integer scale). -/
theorem cluster_improves (V R leakage achieved : Int)
    (h : achieved ≤ V + leakage) (hgap : leakage < R-V) : achieved < R := by omega

#print axioms tail_incompatibility
#print axioms uniform_slack_transfer
#print axioms finite_obstruction
#print axioms obstruction_larger_than_k
#print axioms cluster_improves
end GaussianArity
