import Paths

/-! Equal zero endpoints on five frequency sites. This class has nine paths.
For every integer cutoff, the two decision models have exactly the same cost. -/
namespace Dec08.ZeroMinimal
open Decision Paths

abbrev ws := paths 3 0 0
abbrev problem (T : Nat) := model 3 0 0 T

/-- Three probes distinguish the low thresholds, one middle probe the upper
nonconstant thresholds. Empty/full predicates need no observations. -/
def cost (T : Nat) : Nat :=
  if T = 0 ∨ 7 ≤ T then 0 else if T ≤ 3 then 3 else 1

theorem maximum_energy : ws.all (fun w => decide (energy 0 0 w ≤ 6)) = true := by decide

theorem high_fixed (T k : Nat) (hT : 7 ≤ T) : fixed (problem T) k ws = true := by
  apply (fixed_iff_plan _ _ _).mpr
  refine ⟨[], by simp, by simp, (empty_decodes_iff _ _).mpr ⟨true, ?_⟩⟩
  intro w hw
  have h : energy 0 0 w ≤ 6 := of_decide_eq_true (List.all_eq_true.mp maximum_energy w hw)
  change decide (energy 0 0 w < T) = true
  exact decide_eq_true (by omega)

theorem all_cutoffs (T k : Nat) :
    (adapt (problem T) k ws = decide (cost T ≤ k)) ∧
    (fixed (problem T) k ws = decide (cost T ≤ k)) := by
  by_cases hlarge : 3 ≤ k
  · have h := census 3 0 0 T k hlarge
    have hc : cost T ≤ k := by unfold cost; split <;> (try split) <;> omega
    rw [decide_eq_true hc]
    exact ⟨fixed_implies_adapt _ _ _ h,h⟩
  by_cases hT : 7 ≤ T
  · have hf := high_fixed T k hT
    simpa [cost, hT] using And.intro (fixed_implies_adapt _ _ _ hf) hf
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have ht : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 4 ∨ T = 5 ∨ T = 6 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;> decide

/-- A strict improvement is witnessed by a single budget, a single threshold
and a single prior record for both protocols. The number n counts internal sites. -/
def Gain (n a b T : Nat) : Prop :=
  ∃ k, adapt (model n a b T) k (paths n a b) = true ∧
       fixed (model n a b T) k (paths n a b) = false

theorem first_gain :
    Gain 3 0 1 7 ∧ ∀ n < 3, ∀ a b T, ¬ Gain n a b T := by
  constructor
  · exact ⟨2, by decide, by decide⟩
  · rintro n hn a b T ⟨k, ha, hf⟩
    have h := (short_paths_no_gap n a b T k (by omega)).mp ha
    simp_all

theorem first_gain_zero_ends :
    Gain 4 0 0 7 ∧ ∀ n < 4, ∀ T, ¬ Gain n 0 0 T := by
  constructor
  · exact ⟨3, both_zero_advantage.2.1, both_zero_advantage.2.2.1⟩
  · rintro n hn T ⟨k, ha, hf⟩
    by_cases hshort : n < 3
    · exact first_gain.2 n hshort 0 0 T ⟨k, ha, hf⟩
    · have he : n = 3 := by omega
      subst n
      have h := all_cutoffs T k
      change adapt (problem T) k ws = true at ha
      change fixed (problem T) k ws = false at hf
      simp_all
      omega

#print axioms maximum_energy
#print axioms high_fixed
#print axioms all_cutoffs
#print axioms first_gain
#print axioms first_gain_zero_ends
end Dec08.ZeroMinimal
