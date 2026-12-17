import Instance
import Coding

/-! Direct collision in the actual five-site experiment, with the same endpoint
prior and the same threshold 7 at every error level. -/
namespace Dec08.Five
open Dec08.Decision

def sensor (p q : Nat) : Model World Site Nat where
  queries := queries
  answers := List.range (2*q+p+1)
  allowed := fun w s z => decide (read w s*q ≤ z+p ∧ z ≤ read w s*q+p)
  label := model.label

def lowWitness := World.mk 0 1 2
def highWitness := World.mk 1 1 2

theorem witness_energies :
    lowWitness ∈ worlds ∧ highWitness ∈ worlds ∧
    energy (read lowWitness) = 6 ∧ energy (read highWitness) = 7 := by decide

theorem sensor_overlap (p q : Nat) (ambiguous : q ≤ 2*p) :
    ∀ s ∈ (sensor p q).queries, Overlap (sensor p q) lowWitness highWitness s := by
  have hclose : M9Noise.Within (2*p) (fun s => read lowWitness s * q)
      (fun s => read highWitness s * q) := by
    intro s
    have h : read lowWitness s ≤ read highWitness s + 1 ∧
        read highWitness s ≤ read lowWitness s + 1 := by
      rcases site_cases s with rfl | rfl | rfl | rfl | rfl <;> decide
    have h₁ := Nat.mul_le_mul_right q h.1
    have h₂ := Nat.mul_le_mul_right q h.2
    simp only [Nat.succ_mul] at h₁ h₂
    dsimp only
    omega
  obtain ⟨r, hl, hh⟩ := (M9Noise.overlap_iff p _ _).mpr hclose
  intro s _
  have h₁ := hl s
  have h₂ := hh s
  change read lowWitness s*q ≤ r s+p ∧ r s ≤ read lowWitness s*q+p at h₁
  obtain ⟨_, hab⟩ := alphabet_complete witness_energies.1 s
  have hbound : read lowWitness s ≤ 2 := by
    have hm := List.mem_range.mp hab
    omega
  refine ⟨r s, List.mem_range.mpr ?_, decide_eq_true h₁, decide_eq_true h₂⟩
  have h := Nat.mul_le_mul_right q hbound
  omega

theorem exact_gate_impossible_at_half_tick (p q k : Nat) (ambiguous : q ≤ 2*p) :
    adapt (sensor p q) k worlds = false ∧ fixed (sensor p q) k worlds = false := by
  have no : ¬ adapt (sensor p q) k worlds = true := by
    intro solved
    obtain ⟨t, ht⟩ := (adapt_iff_tree _ _ _).mp solved
    have eq := tree_cannot_split_overlap _ _ _ t (sensor_overlap p q ambiguous)
      ht.1 (ht.2 _ witness_energies.1) (ht.2 _ witness_energies.2.1)
    have opp : (sensor p q).label lowWitness ≠ (sensor p q).label highWitness := by
      change model.label lowWitness ≠ model.label highWitness
      decide
    exact opp eq
  exact ⟨Bool.eq_false_iff.mpr no, Bool.eq_false_iff.mpr
    (fun h => no (fixed_implies_adapt _ _ _ h))⟩

/-- For this exact prior, characterize both models for *every* noise and budget. -/
theorem noisy_costs (p q k : Nat) :
    (adapt (sensor p q) k worlds = true ↔ 2*p < q ∧ 2 ≤ k) ∧
    (fixed (sensor p q) k worlds = true ↔ 2*p < q ∧ 3 ≤ k) := by
  by_cases hsmall : 2*p < q
  · have hM : ∀ w ∈ worlds, ∀ s ∈ queries, read w s ≤ 2 := by
      intro w hw s hs
      exact Nat.le_of_lt_succ (List.mem_range.mp (alphabet_complete hw s).2)
    have h := Coding.sub_tick_full_menu_iff worlds queries 2 read model.label p q k hsmall hM
    change (adapt model k worlds = true ↔ adapt (sensor p q) k worlds = true) ∧
      (fixed model k worlds = true ↔ fixed (sensor p q) k worlds = true) at h
    rw [← h.1, ← h.2]
    simp only [hsmall, true_and]
    by_cases hbig : 3 ≤ k
    · obtain ⟨qs, hl, hq, hd⟩ := (fixed_iff_plan _ _ _).mp decisions.2.2.2
      have hf := (fixed_iff_plan model k worlds).mpr ⟨qs, by omega, hq, hd⟩
      simp [hf, fixed_implies_adapt _ _ _ hf, hbig, show 2 ≤ k by omega]
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl | rfl <;> decide
  · obtain ⟨ha, hf⟩ := exact_gate_impossible_at_half_tick p q k (by omega)
    simp [ha, hf, hsmall]

#print axioms witness_energies
#print axioms sensor_overlap
#print axioms exact_gate_impossible_at_half_tick
#print axioms noisy_costs
end Dec08.Five
