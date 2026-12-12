import Costs
import Signal
import LagRecords
import Two
import Promise
import Exhaustive

/-! One import target for full replay. The statement below uses physical
costs on the real experiment with literal skipping. It does not assume a
packet lemma, an earlier rate result or the existence of any chosen machine. -/
namespace PhaseCost.Rotation

theorem certified {q p : ℕ} (hq : 0 < q) (record : StrictRecord q) (hp : 0 < p) :
    ∃ P U W : ℕ,
      (∀ n, PeakCap (optional_experiment (2*q)) (2*q) n ↔ P ≤ n) ∧
      (∀ n, UnionCap (optional_experiment (2*q)) (2*q) 1 n ↔ U ≤ n) ∧
      (∀ n, UnionCap (optional_experiment (2*q)) (2*q) p n ↔ W ≤ n) ∧
      (∀ n, Late (optional_experiment (2*q)) (2*q) p n ↔ U ≤ n) ∧
      P ≤ W ∧ W ≤ U ∧ P ≤ 4*(2*q)^4 ∧ (2*q)^5 < 2^96 * U ∧
      U ≤ min p (2*q) * W ∧ min p (2*q) * W < 2^99 * U ∧
      slots (2*q) p * P < 2^99 * W ∧ W ≤ slots (2*q) p * P ∧
      bits (slots (2*q) p) + bits P ≤ bits W + 100 ∧
      bits W ≤ bits (slots (2*q) p) + bits P ∧
      bits (min p (2*q)) + bits W ≤ bits U + 100 ∧
      bits U ≤ bits (min p (2*q)) + bits W := by
  have ht : 0 < 2*q := by omega
  have pub := is_optimal ht 0
  have aut := is_optimal ht 1
  have ph := is_optimal ht p
  have prod := dual_bound hq record hp
  have slot := (on_records hq record hp).2.2
  exact ⟨width (2*q) 0,width (2*q) 1,width (2*q) p,
    fun _ => public_cost ht,fun _ => optional_cost ht,
    fun _ => optional_cost ht,fun _ => terminal_cost ht,
    pub.2 _ (to_public ph.1),ph.2 _ (refinement hp (one_dvd p) aut.1),
    (pub.2 _ (public_register ht)).trans (period_bound (by omega)),
    charged_lower ((strict_iff q).mp record) (finite_union aut.1),
    prod.2,prod.1,slot.1,slot.2,installed_bits hq record hp⟩

#print axioms certified
end PhaseCost.Rotation
